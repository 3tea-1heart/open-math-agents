-- Credit: @longvvy
import OMAReductions.R_brualdi_shen_directed_four_cycle_decomposition_R1

/-!
# The ten-row certificate

View a column as the set of rows where it has value true. In a putative
counterexample, a complementary pair is impossible (Hard.opposite).
The last part of the proof rules out two columns with intersection size
one and then two columns with intersection size two. At that point the
indicator of any column u in the support separates it, since its score
on v is 2 |u ∩ v| - 5. The final record checks all choices of u.

The proof works backwards from configurations of four to seven columns
to smaller forbidden sets. It uses two elementary observations.

* To check a replacement by one column, adjoin its negative. Pair
  opposite entries within each row so that for each column pair the
  two directions occur equally often. The column paired with the
  adjoined column must be the same at both ends of each prescribed
  transition. Transpose the pairs and prescribe those transitions
  using override. Cancellation then gives the required net counts.

* If the known columns form K and the support is contained in L, a
  weight positive somewhere on K and nonnegative on L gives a
  contradiction. For a weight with a negative entry on the support,
  the certificate instead checks a positive sum on three members of K,
  nonnegativity elsewhere, and a marked replacement for the negative
  column. Each undecided column can be added to K in a subproof.
  Once the larger configuration is impossible we can delete the
  column from L, including in later subproofs.

All tables below are data for the accompanying soundness lemmas. In
particular, completeness of a search for replacements, a classification
of permutation orbits, and the method of finding the weights are not
needed. Each use of symmetry carries its own row permutation and sign.
-/

namespace TenCheck
open Finset
open scoped Classical

abbrev Row := Fin 10
abbrev Col := Row → Bool
abbrev Lab := Row → Row

def valid (c : Col) : Prop := 2 * (univ.filter fun i => c i = true).card = 10
def vs (b : Bool) : ℤ := if b then 1 else -1
def tr (c : Col) (f : Lab) : Prop := ∀ x, f (f x) = x ∧ c (f x) = !(c x)
def net (c : Col) (f : Lab) (x y : Row) : ℤ :=
  (if c x = true ∧ f x = y then (1 : ℤ) else 0) -
  (if c y = true ∧ f y = x then (1 : ℤ) else 0)
def score (w : Row → Fin 100001) (c : Col) : ℤ := ∑ i, (w i).val * vs (c i)

def Rule {n : ℕ} (A : Fin n → Col) : Prop :=
  ∃ (b : Fin 2) (B : Fin b.val → Col), (∀ i, valid (B i)) ∧
    (∀ x, ∑ i, vs (A i x) = ∑ i, vs (B i x)) ∧
    ∀ f : Fin b.val → Lab, (∀ i, tr (B i) (f i)) →
      ∃ g : Fin n → Lab, (∀ i, tr (A i) (g i)) ∧
        ∀ x y, ∑ i, net (A i) (g i) x y = ∑ i, net (B i) (f i) x y

def step (s : Finset Col) (d : Option Col) : Prop :=
  ∃ (a : Fin 8) (A : Fin a.val → Col), 2 ≤ a.val ∧
    (∀ c, (univ.filter (fun i => A i = c)).card ≤
      (if c ∈ s then 1 else 0) + (if d = some c then 1 else 0)) ∧ Rule A

lemma vs_not (b : Bool) : vs (!b) = -vs b := by cases b <;> decide

lemma net_eq {c : Col} {f : Lab} (h : tr c f) (x y : Row) :
    net c f x y = if f x = y then vs (c x) else 0 := by
  by_cases e : f x = y
  · subst y
    cases hc : c x <;> simp [net, vs, (h x).1, (h x).2, hc]
  have e' : f y ≠ x := fun he => e (he ▸ (h y).1)
  simp [net, e, e']

variable {n : ℕ}

def Pairs (A : Fin n → Col) (p : Row → Fin n → Fin n) : Prop :=
  (∀ x i, p x (p x i) = i ∧ A (p x i) x = !(A i x)) ∧
  ∀ i j, (univ.filter fun x => A i x = true ∧ p x i = j).card =
    (univ.filter fun x => A j x = true ∧ p x j = i).card

lemma sum_opp {I : Type} [Fintype I] (p : I → I) (g : I → ℤ)
    (h : Function.Involutive p) (neg : ∀ i, g (p i) = -g i) : ∑ i, g i = 0 := by
  have eq : ∑ i, g (p i) = ∑ i, g i := Equiv.sum_comp (h.toPerm p) g
  simp only [neg, sum_neg_distrib] at eq
  omega

lemma Pairs.signs {A : Fin n → Col} {p} (h : Pairs A p) (x : Row) :
    ∑ i, vs (A i x) = 0 := by
  apply sum_opp (p x) _ (fun i => (h.1 x i).1)
  intro i
  rw [(h.1 x i).2, vs_not]

/-- For each unordered pair of columns, pair the rows in one direction
with the rows in the other. The two incident columns use the same mate. -/
lemma Pairs.transpose {A : Fin n → Col} {p} (h : Pairs A p) :
    ∃ g : Fin n → Lab, (∀ i, tr (A i) (g i)) ∧
      (∀ i x, p (g i x) i = p x i) ∧ ∀ i x, g (p x i) x = g i x := by
  obtain ⟨K,back,rev,uniq⟩ := FourCycles.coupled_paths (A := fun x i => A i x) h.1 h.2
  let a (i : Fin n) (x : Row) := if A i x then i else p x i
  let b (i : Fin n) (x : Row) := if A i x then p x i else i
  have loc (i x) : A (a i x) x = true ∧ p x (a i x) = b i x := by
    cases e : A i x <;> simp [a,b,e,(h.1 x i).1,(h.1 x i).2]
  choose g hg using fun i x => (uniq _ _ _ (loc i x)).exists
  have opp (i x) : p (g i x) i = p x i ∧ A i (g i x) = !(A i x) := by
    have hb := back _ _ _ _ (hg i x)
    have ha := FourCycles.pair_endpoints (A := fun y j => A j y) h.1 hb
    cases e : A i x
    · simp only [a,b,e,Bool.false_eq_true,if_false] at hb
      exact ⟨hb.2,hb.1⟩
    · simp only [a,b,e,if_true] at ha
      exact ⟨ha.2,ha.1⟩
  refine ⟨g,?_,fun i x => (opp i x).1,?_⟩
  · intro i x
    refine ⟨?_,(opp i x).2⟩
    have ha : a i (g i x) = b i x := by
      cases e : A i x <;> simp [a,b,e,(opp i x).1,(opp i x).2]
    have hb : b i (g i x) = a i x := by
      cases e : A i x <;> simp [a,b,e,(opp i x).1,(opp i x).2]
    have hh := hg i (g i x)
    rw [ha,hb] at hh
    exact (uniq _ _ _ (back _ _ _ _ (hg i x))).unique hh (rev _ _ _ _ (hg i x))
  · intro i x
    have ha : a (p x i) x = a i x := by
      cases e : A i x <;> simp [a,e,(h.1 x i).1,(h.1 x i).2]
    have hb : b (p x i) x = b i x := by
      cases e : A i x <;> simp [b,e,(h.1 x i).1,(h.1 x i).2]
    have hh := hg (p x i) x
    rw [ha,hb] at hh
    exact (uniq _ _ _ (loc i x)).unique hh (hg i x)

lemma cancel {A : Fin n → Col} {p} (h : Pairs A p) {g : Fin n → Lab}
    (hg : ∀ i, tr (A i) (g i)) (same : ∀ i x, g (p x i) x = g i x) (x y : Row) :
    ∑ i, net (A i) (g i) x y = 0 := by
  apply sum_opp (p x) _ (fun i => (h.1 x i).1)
  intro i
  rw [net_eq (hg _), net_eq (hg i), same, (h.1 x i).2, vs_not]
  split <;> simp

lemma evenRule {A : Fin n → Col} {p} (h : Pairs A p) : Rule A := by
  obtain ⟨g,hg,_,same⟩ := h.transpose
  exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun x => by simpa using h.signs x,
    fun _ _ => ⟨g,hg,fun x y => by simpa using cancel h hg same x y⟩⟩

lemma override {A : Fin n → Col} {p} (h : Pairs A p) (j : Fin n) (f : Lab)
    (hf : tr (A j) f) (he : ∀ x, p (f x) j = p x j) :
    ∃ g : Fin n → Lab, (∀ i, tr (A i) (g i)) ∧ g j = f ∧
      ∀ x y, ∑ i, net (A i) (g i) x y = 0 := by
  obtain ⟨g,hg,stay,same⟩ := h.transpose
  let G (i : Fin n) (x : Row) := if i = j ∨ p x i = j then f x else g i x
  have trG (i) : tr (A i) (G i) := by
    intro x
    by_cases e : i = j
    · subst i
      simp only [G, true_or, if_true]
      exact hf x
    by_cases z : p x i = j
    · have hf' : p (f x) i = j := by
        have t := (h.1 (f x) j).1
        rw [show p (f x) j = i by rw [he,← z,(h.1 x i).1]] at t
        exact t
      have a := (h.1 x i).2
      have b := (h.1 (f x) i).2
      rw [z] at a
      rw [hf',(hf x).2,a,Bool.not_not] at b
      simp only [G,e,z,hf',or_true,if_true,(hf x).1,true_and]
      rw [b,Bool.not_not]
    · simp only [G,e,z,or_self,if_false,stay]
      exact hg i x
  refine ⟨G,trG,by funext x; simp [G],cancel h trG ?_⟩
  intro i x
  simp only [G,(h.1 x i).1,same,or_comm]

def negCol (c : Col) : Col := fun x => !(c x)

lemma tr_neg {c : Col} {f} (h : tr c f) : tr (negCol c) f :=
  fun x => ⟨(h x).1,congrArg Bool.not (h x).2⟩

lemma existsMatch (c : Col) (hv : valid (negCol c)) : ∃ f, tr c f := by
  have vp : (univ.filter fun i => negCol c i = true).card = 5 := by
    change 2 * (univ.filter fun i => negCol c i = true).card = 10 at hv
    omega
  let yes := univ.filter fun i => negCol c i = true
  let no := univ.filter fun i => ¬ negCol c i = true
  have eq : yes.card = no.card := by
    have c := card_filter_add_card_filter_not (s:=univ) (fun i => negCol c i = true)
    rw [card_univ,Fintype.card_fin] at c
    unfold yes no
    omega
  let u := Finset.equivOfCardEq eq
  let f (x : Row) := if e : negCol c x = true then (u ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩).val
    else (u.symm ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩).val
  have hf : tr c f := by
    intro x
    by_cases e : negCol c x = true
    · let z : yes := ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      have ez := (mem_filter.mp (u z).property).2
      change ¬ negCol c (u z).val = true at ez
      rw [show f x = (u z).val by simp [f,e,z]]
      have e' : f (u z).val = x := by simp [f,ez,z]
      simp [negCol] at e ez
      simp [e',e,ez]
    · let z : no := ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      have ez := (mem_filter.mp (u.symm z).property).2
      change negCol c (u.symm z).val = true at ez
      rw [show f x = (u.symm z).val by simp [f,e,z]]
      have e' : f (u.symm z).val = x := by simp [f,ez,z]
      simp [negCol] at e ez
      simp [e',e,ez]
  exact ⟨f,hf⟩

lemma oddRule {A : Fin (n+1) → Col} (hv : valid (negCol (A (Fin.last n))))
    (h : ∀ f, tr (A (Fin.last n)) f →
      ∃ p, Pairs A p ∧ ∀ x, p (f x) (Fin.last n) = p x (Fin.last n)) :
    Rule (fun i : Fin n => A i.castSucc) := by
  let j := Fin.last n
  suffices h₀ : ∀ x, ∑ i : Fin n, vs (A i.castSucc x) = vs (negCol (A j) x) by
    refine ⟨1,fun _ => negCol (A j),fun _ => hv,fun x => by simpa using h₀ x,?_⟩
    change ∀ f : Fin 1 → Lab, (∀ i, tr (negCol (A j)) (f i)) →
      ∃ g : Fin n → Lab, (∀ i, tr (A i.castSucc) (g i)) ∧
        ∀ x y, ∑ i, net (A i.castSucc) (g i) x y = ∑ i, net (negCol (A j)) (f i) x y
    intro f hf
    have ht : tr (A j) (f 0) := by
      exact fun x => ⟨(hf 0 x).1, by simpa [negCol] using (hf 0 x).2⟩
    obtain ⟨p,hp,he⟩ := h _ ht
    obtain ⟨g,hg,hj,tot⟩ := override hp j _ ht he
    refine ⟨fun i => g i.castSucc,fun i => hg _,?_⟩
    intro x y
    have e := tot x y
    rw [Fin.sum_univ_castSucc] at e
    change ∑ i : Fin n, net (A i.castSucc) (g i.castSucc) x y +
      net (A j) (g j) x y = 0 at e
    rw [hj,net_eq ht] at e
    rw [Fin.sum_univ_one,net_eq (hf 0)]
    change ∑ i : Fin n, net (A i.castSucc) (g i.castSucc) x y =
      if f 0 x = y then vs (!(A j x)) else 0
    rw [vs_not]
    split <;> split at e <;> first | contradiction | omega
  obtain ⟨f,hf⟩ := existsMatch (A j) hv
  obtain ⟨p,hp,_⟩ := h f hf
  intro x
  have e := hp.signs x
  rw [Fin.sum_univ_castSucc] at e
  unfold negCol j
  rw [vs_not]
  omega

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/-- A small bounded universal quantifier, used for the closed checks. -/
def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => allN n f && f n

lemma allN_iff {n : ℕ} {f : ℕ → Bool} :
    allN n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    rw [allN,Bool.and_eq_true,ih]
    exact ⟨fun ⟨a,b⟩ i hi => (Nat.lt_or_eq_of_le (by omega : i ≤ n)).elim
      (a i) (fun e => e.symm ▸ b), fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

def fld (b i w : ℕ) := Nat.land (Nat.shiftRight w (Nat.mul b i)) (Nat.sub (Nat.shiftLeft 1 b) 1)
def slot (w i : ℕ) := fld 10 i w
def readCol (w : ℕ) : Col := fun i => w.testBit i.val
def board (w n : ℕ) (i : Fin n) := readCol (slot w i.val)
def singletonBit (x : ℕ) := Nat.shiftLeft 1 x
def below (n : ℕ) := Nat.sub (Nat.shiftLeft 1 n) 1
def subB (s t : ℕ) := Nat.beq (Nat.land s t) s
def diffB (s t : ℕ) := Nat.xor s (Nat.land s t)

lemma bit_single (x i : ℕ) : (singletonBit x).testBit i = decide (x = i) := by
  change (1 <<< x).testBit i = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]

lemma bit_below (n i : ℕ) : (below n).testBit i = decide (i < n) := by
  change ((1 <<< n) - 1).testBit i = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

lemma bit_fld (b i w j : ℕ) : (fld b i w).testBit j =
    (w.testBit (b*i+j) && decide (j < b)) := by
  change ((w >>> (b*i)) &&& below b).testBit j = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,bit_below]

lemma slot_lt (w i : ℕ) : slot w i < 1024 := by
  change ((w >>> (10*i)) &&& ((1 <<< 10) - 1)) < 1024
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

lemma read_inj {a b : ℕ} (ha : a < 1024) (hb : b < 1024) (e : readCol a = readCol b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 10
  · exact congrFun e ⟨i,h⟩
  have l : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 10 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le l),Nat.testBit_lt_two_pow (hb.trans_le l)]

lemma bit_diff (s t i : ℕ) : (diffB s t).testBit i = (s.testBit i && !(t.testBit i)) := by
  change (s ^^^ (s &&& t)).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> decide

lemma subB_iff {s t : ℕ} : subB s t = true ↔ ∀ i, s.testBit i = true → t.testBit i = true := by
  unfold subB
  rw [Nat.beq_eq]
  constructor
  · intro h i hs
    have e : (s &&& t).testBit i = s.testBit i := congrArg (fun z : ℕ => z.testBit i) h
    simpa [Nat.testBit_and,hs] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    change (s &&& t).testBit i = _
    rw [Nat.testBit_and]
    cases e : s.testBit i
    · rfl
    simp [h i e]

def joinBits : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.lor (joinBits n f) (f n)

lemma bit_join {n k : ℕ} {f : ℕ → ℕ} :
    (joinBits n f).testBit k = true ↔ ∃ i, i < n ∧ (f i).testBit k = true := by
  induction n with
  | zero => simp [joinBits]
  | succ n ih =>
    change ((joinBits n f) ||| f n).testBit k = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with lt|rfl
      · exact Or.inl ⟨_,lt,h⟩
      · exact Or.inr h

/-- The bit pattern for those positions that occur exactly once. -/
def overlaps : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.lor (overlaps n f) (Nat.land (joinBits n f) (f n))

def once (n : ℕ) (f : ℕ → ℕ) := diffB (joinBits n f) (overlaps n f)

lemma unique_bit {n k : ℕ} {f : ℕ → ℕ} (e : (once n f).testBit k = true) :
    ∃! i : Fin n, (f i.val).testBit k = true := by
  rw [once,bit_diff,Bool.and_eq_true,Bool.not_eq_true'] at e
  have sep : ∀ a b, a < b → b < n → (f a).testBit k = true → (f b).testBit k = true → False := by
    have h := e.2
    clear e
    induction n with
    | zero => omega
    | succ n ih =>
      change (overlaps n f ||| (joinBits n f &&& f n)).testBit k = false at h
      rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_false_iff] at h
      intro a b hab hb ea eb
      rcases Nat.lt_or_eq_of_le (show b ≤ n by omega) with lt|rfl
      · exact ih h.1 a b hab lt ea eb
      · have ht : (joinBits b f).testBit k = true := bit_join.mpr ⟨a,hab,ea⟩
        simpa [ht,eb] using h.2
  obtain ⟨i,hi,he⟩ := bit_join.mp e.1
  refine ⟨⟨i,hi⟩,he,?_⟩
  intro j hj
  apply Fin.ext
  exact le_antisymm (le_of_not_gt fun h => sep i j.val h j.isLt he hj)
    (le_of_not_gt fun h => sep j.val i h hi hj he)

end TenCheck

namespace TenCheck
open Finset

/-- Bit t of the (i,j) block specifies that permutation t matches i to j+5. -/
def pm (i j : ℕ) := fld 120 (Nat.add (Nat.mul 5 i) j)
  0x5145005145005145005145005145000000140492140492140492140492140492000000492028492028492028492028492028000000a28a00a28a00a28a00a28a00a28a0000000000000000a28a00a28a00a28a00a28a00a28a000000280861280861280861280861280861000000861014861014861014861014861014000000514500514500514500514500514500000000000000030c30030c30030c30030c30030c30000000c0030cc0030cc0030cc0030cc0030c00000030c00330c00330c00330c00330c0030000000c30c00c30c00c30c00c30c00c30c0000000000000fc0000fc0000fc0000fc0000fc000000000003f00003f00003f00003f00003f000000000000fc0000fc0000fc0000fc0000fc000000000003f00003f00003f00003f00003f000000ffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffff000000000000000000000000000000ffffff

set_option maxHeartbeats 10000000 in
lemma covers : ∀ a b c d e : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    (pm 0 a.val &&& pm 1 b.val &&& pm 2 c.val &&& pm 3 d.val &&& pm 4 e.val) ≠ 0 := by
  decide +kernel

def first (i : Fin 5) : Row := ⟨i.val,by omega⟩
def second (i : Fin 5) : Row := ⟨i.val + 5,by omega⟩

lemma binary (x : Row) : readCol 992 x = decide (5 ≤ x.val) := by
  revert x
  decide +kernel

lemma out_valid : valid (negCol (readCol 992)) := by
  unfold valid negCol readCol
  decide +kernel

lemma perm_index {f : Lab} (h : tr (readCol 992) f) :
    ∃ t, t < 120 ∧ ∀ i : Fin 5, ∃ j : Fin 5, f (first i) = second j ∧
      (pm i.val j.val).testBit t = true := by
  have hi (i : Fin 5) : 5 ≤ (f (first i)).val := by
    have z := (h (first i)).2
    rw [binary,binary] at z
    apply of_decide_eq_true
    rw [z]
    simp [first, not_le.mpr i.isLt]
  let g (i : Fin 5) : Fin 5 := ⟨(f (first i)).val - 5,by omega⟩
  have eq (i) : f (first i) = second (g i) := Fin.ext (Nat.sub_add_cancel (hi i)).symm
  have inj : Function.Injective g := by
    intro a b e
    have u : f (first a) = f (first b) := by rw [eq a,eq b,e]
    have v := congrArg f u
    rw [(h _).1,(h _).1] at v
    exact Fin.ext (congrArg (fun x : Row => x.val) v)
  have ne := covers (g 0) (g 1) (g 2) (g 3) (g 4)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  obtain ⟨t,ht⟩ := Nat.exists_testBit_of_ne_zero ne
  simp only [Nat.testBit_and,Bool.and_eq_true] at ht
  refine ⟨t,?_,fun i => ⟨g i,eq i,?_⟩⟩
  · have a := ht.2
    rw [pm,bit_fld,Bool.and_eq_true,decide_eq_true_eq] at a
    exact a.2
  · fin_cases i
    · exact ht.1.1.1.1
    · exact ht.1.1.1.2
    · exact ht.1.1.2
    · exact ht.1.2
    · exact ht.2

/-- The masks in each word are processed together, one bit per matching. -/
def bucket : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, m, _ => if Nat.beq m 0 then below 120 else 0
  | n+1, 0, a => diffB (bucket n 0 a) (a n)
  | n+1, m+1, a => Nat.lor (diffB (bucket n (m+1) a) (a n)) (Nat.land (bucket n m a) (a n))

lemma bucket_count {t : ℕ} (ht : t < 120) (n m : ℕ) (a : ℕ → ℕ) :
    (bucket n m a).testBit t = true ↔ ((range n).filter fun i => (a i).testBit t = true).card = m := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [bucket,bit_below,ht,Nat.beq_eq]
  | succ n ih =>
    rw [range_add_one,filter_insert]
    cases m with
    | zero =>
      rw [bucket,bit_diff]
      cases e : (a n).testBit t <;> simp [e,ih,card_insert_of_notMem]
    | succ m =>
      change (diffB (bucket n (m+1) a) (a n) ||| (bucket n m a &&& a n)).testBit t = true ↔ _
      rw [Nat.testBit_or,bit_diff,Nat.testBit_and]
      cases e : (a n).testBit t <;> simp [e,ih,card_insert_of_notMem]

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/- Each row of a board of width at most eight has at most four entries
of either sign. We store a bijection between the two lists of entries by
conditional swaps. Only the decoded pairs enter the verification. -/
def identity4 := Nat.mul (below 120)
  (Nat.mul (Nat.add 1 (Nat.shiftLeft 1 600)) (Nat.add 1 (Nat.shiftLeft 1 1200)))

def switchRows (m a b z : ℕ) :=
  let d := Nat.mul 480 (Nat.sub b a)
  let r := Nat.shiftLeft (Nat.mul z
    0x1000000000000000000000000000001000000000000000000000000000001000000000000000000000000000001)
    (Nat.mul 480 a)
  let q := Nat.land r (Nat.xor m (Nat.shiftRight m d))
  Nat.xor m (Nat.lor q (Nat.shiftLeft q d))

def unpack (n data x : ℕ) :=
  let u := Nat.mul x (Nat.sub n 3)
  let z := fun i => fld 120 (Nat.add u i) data
  let m := switchRows identity4 0 1 (z 0)
  if Nat.ble n 4 then m else
    if Nat.ble n 6 then switchRows (switchRows m 1 2 (z 1)) 0 1 (z 2)
    else
      let v := switchRows (switchRows m 2 3 (z 1)) 0 2 (z 2)
      switchRows (switchRows v 1 3 (z 3)) 1 2 (z 4)

def signAt (a x i : ℕ) := (slot a i).testBit x

def indexOfSign (a x : ℕ) (sg : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => if signAt a x i == sg then Nat.succ (indexOfSign a x sg i)
      else indexOfSign a x sg i

def arcMask (n a d x i j : ℕ) :=
  if signAt a x i && !signAt a x j then
    fld 120 (Nat.add (Nat.mul 4 (indexOfSign a x true i)) (indexOfSign a x false j)) (unpack n d x)
  else 0

def links (n a d x i j : ℕ) := Nat.lor (arcMask n a d x i j) (arcMask n a d x j i)

/-- Count rows where a positive entry uses the pair or a negative
entry does not use it. With five entries of each sign, getting five
votes is equivalent to equality of the two directed counts. -/
def vote (n a d i j x : ℕ) :=
  let q := links n a d x i j
  if signAt a x i then q else diffB (below 120) q

def pairTest (n a d : ℕ) :=
  allN 10 (fun x => allN n fun i => subB (below 120) (once n (links n a d x i))) &&
  allN n (fun i => allN n fun j => subB (below 120) (bucket 10 5 (vote n a d i j)))

def fixedTest (n a d : ℕ) := allN 5 fun i => allN 5 fun j => allN (Nat.succ n) fun k =>
  subB (Nat.land (pm i j) (links (Nat.succ n) a d i n k))
    (links (Nat.succ n) a d (Nat.add j 5) n k)

lemma five_card {f : ℕ → ℕ} {t : ℕ} (ht : t < 120)
    (e : subB (below 120) (bucket 10 5 f) = true) :
    (univ.filter fun x : Row => (f x.val).testBit t = true).card = 5 := by
  have h := (bucket_count ht 10 5 f).mp (subB_iff.mp e t (by simp [bit_below,ht]))
  rw [card_filter, sum_range] at h
  rw [card_filter]
  exact h

lemma counts_eq (a e : Row → Bool)
    (h₀ : (univ.filter fun x => a x = false).card = 5)
    (h : (univ.filter fun x => (if a x then e x else !(e x)) = true).card = 5) :
    (univ.filter fun x => a x = true ∧ e x = true).card =
    (univ.filter fun x => a x = false ∧ e x = true).card := by
  have eq (x : Row) :
      (if a x = true ∧ e x = true then 1 else 0) + (if a x = false then 1 else 0) =
      (if a x = false ∧ e x = true then 1 else 0) +
      (if (if a x then e x else !(e x)) = true then 1 else 0) := by
    cases a x <;> cases e x <;> decide
  have H := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
  rw [sum_add_distrib,sum_add_distrib] at H
  rw [card_filter] at h₀ h ⊢
  rw [card_filter]
  omega

lemma link_symm (n a d x i j : ℕ) : links n a d x i j = links n a d x j i := by
  exact Nat.or_comm _ _

lemma link_sign {n a d x i j t : ℕ} (h : (links n a d x i j).testBit t = true) :
    signAt a x j = !(signAt a x i) := by
  change (arcMask n a d x i j ||| arcMask n a d x j i).testBit t = true at h
  cases ei : signAt a x i <;> cases ej : signAt a x j <;>
    simp [arcMask,ei,ej] at h ⊢

lemma makePairs {n a d t : ℕ} (ht : t < 120) (h : pairTest n a d = true) :
    ∃ p, Pairs (board a n) p ∧
      ∀ (x : Row) (i j : Fin n), p x i = j ↔ (links n a d x.val i.val j.val).testBit t = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
  have one (x : Row) (i : Fin n) := unique_bit (n := n) (f := links n a d x.val i.val)
    (subB_iff.mp (allN_iff.mp (allN_iff.mp h₁ x.val x.isLt) i.val i.isLt) t (by simp [bit_below,ht]))
  choose p hp using fun x i => (one x i).exists
  have eq (x : Row) (i j : Fin n) : p x i = j ↔
      (links n a d x.val i.val j.val).testBit t = true :=
    ⟨fun e => e ▸ hp x i,fun e => (one x i).unique (hp x i) e⟩
  have flip (x i) : board a n (p x i) x = !(board a n i x) := link_sign (hp x i)
  refine ⟨p,⟨?_,?_⟩,eq⟩
  · intro x i
    exact ⟨(eq _ _ _).mpr (by rw [link_symm]; exact hp x i),flip x i⟩
  intro i j
  have cv (k : Fin n) : (univ.filter fun x : Row =>
      (if board a n i x then decide (p x i = k) else !decide (p x i = k)) = true).card = 5 := by
    have q := five_card ht (allN_iff.mp (allN_iff.mp h₂ i.val i.isLt) k.val k.isLt)
    refine Eq.trans (congrArg card (filter_congr ?_)) q
    intro x _
    simp only [vote,eq]
    change (if signAt a x.val i.val then _ else _) = true ↔ _
    split <;> simp [bit_diff,bit_below,ht]
  have h₀ : (univ.filter fun x : Row => board a n i x = false).card = 5 := by
    have hf (x) : p x i ≠ i := by
      intro e
      have z := flip x i
      rw [e] at z
      cases b : board a n i x <;> simp [b] at z
    simpa [hf] using cv i
  have L := counts_eq (board a n i) (fun x => decide (p x i = j)) h₀ (cv j)
  simp only [decide_eq_true_eq] at L
  rw [L]
  apply congrArg card
  apply filter_congr
  intro x _
  have e : p x j = i ↔ p x i = j := by rw [eq,eq,link_symm n a d x.val j.val]
  rw [e]
  refine and_congr_left fun he => ?_
  have z := flip x i
  rw [he] at z
  simp [z]

def verifyMove (n a d : ℕ) :=
  if Nat.beq n 4 then pairTest n a d
  else Nat.beq (slot a n) 992 && pairTest (Nat.succ n) a d && fixedTest n a d

lemma move_sound {n a d : ℕ} (h : verifyMove n a d = true) : Rule (board a n) := by
  unfold verifyMove at h
  split at h
  · obtain ⟨_,hp,_⟩ := makePairs (t:=0) (by decide) h
    exact evenRule hp
  obtain ⟨⟨ha,hp⟩,hf⟩ := (Bool.and_eq_true _ _).mp h |>.imp_left (Bool.and_eq_true _ _).mp
  have hj : board a (n+1) (Fin.last n) = readCol 992 := by
    change readCol (slot a n) = _
    rw [Nat.beq_eq.mp ha]
  apply oddRule (A := board a (n+1)) (by rw [hj]; exact out_valid)
  intro f htr
  rw [hj] at htr
  obtain ⟨t,ht,hpm⟩ := perm_index htr
  obtain ⟨p,hpair,eq⟩ := makePairs ht hp
  refine ⟨p,hpair,?_⟩
  have he (i : Fin 5) : p (f (first i)) (Fin.last n) = p (first i) (Fin.last n) := by
    obtain ⟨j,hf',hij⟩ := hpm i
    rw [hf',eq]
    let k := p (first i) (Fin.last n)
    have v := allN_iff.mp (allN_iff.mp (allN_iff.mp hf i.val i.isLt) j.val j.isLt) k.val k.isLt
    apply subB_iff.mp v t
    change (pm i.val j.val &&& links (n+1) a d (first i).val (Fin.last n).val k.val).testBit t = true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hij,(eq _ _ _).mp rfl⟩
  intro x
  by_cases l : x.val < 5
  · exact he ⟨x.val,l⟩
  have b := (htr x).2
  rw [binary,binary] at b
  have l' : (f x).val < 5 := by
    by_contra hn
    simp [Nat.le_of_not_gt hn,Nat.le_of_not_gt l] at b
  have h' : p (f (f x)) (Fin.last n) = p (f x) (Fin.last n) := he ⟨(f x).val,l'⟩
  rw [(htr x).1] at h'
  exact h'.symm

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

lemma valid_iff (c : Col) : valid c ↔ ∑ x, vs (c x) = 0 := by
  unfold valid vs
  have h := card_filter_add_card_filter_not (s := univ) (fun x => c x = true)
  rw [card_univ,Fintype.card_fin] at h
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_neg_one]
  omega

/-- A counterexample admits neither a move nor a weight certificate. -/
structure Hard (s : Finset Col) : Prop where
  ne : s.Nonempty
  ok : ∀ c ∈ s, valid c
  nomove : ¬ step s none
  test : ∀ w, 0 < ∑ c ∈ s, score w c →
    (∀ c ∈ s, score w c < 0 → step s (some c)) → False

lemma finish (h : ∀ s, ¬ Hard s) :
    OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1.H1 := by
  intro s hs hv
  by_cases m : step s none
  · obtain ⟨a,A,ha,hA,b,B,hB,eq,hg⟩ := m
    exact Or.inl ⟨a,b,A,B,ha,hA,hB,eq,hg⟩
  right
  by_contra no
  apply h s
  refine ⟨hs,hv,m,?_⟩
  intro w hw hm
  apply no
  refine ⟨w,hw,?_⟩
  intro c hc hn
  obtain ⟨a,A,ha,hA,b,B,hB,eq,hg⟩ := hm c hc hn
  exact ⟨a,b,A,B,ha,hA,hB,eq,hg⟩

/-- Relabelling the rows and optionally reversing every sign. -/
structure View where
  e : Equiv.Perm Row
  b : Bool

namespace View

def act (v : View) (c : Col) : Col := fun x => v.b ^^ c (v.e x)
def inv (v : View) : View := ⟨v.e.symm,v.b⟩
def move (v : View) (f : Lab) : Lab := fun x => v.e.symm (f (v.e x))

lemma back (v : View) (c : Col) : v.inv.act (v.act c) = c := by
  funext i
  simp [inv,act]

lemma forth (v : View) (c : Col) : v.act (v.inv.act c) = c := by
  funext i
  simp [inv,act]

lemma inj (v : View) : Function.Injective v.act :=
  Function.LeftInverse.injective v.back

lemma move_back (v : View) (f : Lab) : v.move (v.inv.move f) = f := by
  funext i
  simp [move,inv]

lemma vs_act (v : View) (c : Col) (x : Row) :
    vs (v.act c x) = (if v.b then -1 else 1) * vs (c (v.e x)) := by
  unfold act
  cases v.b <;> simp [vs_not]

lemma keeps (v : View) {c : Col} (h : valid c) : valid (v.act c) := by
  rw [valid_iff] at h ⊢
  simp only [vs_act, ← mul_sum]
  rw [Equiv.sum_comp v.e (fun x => vs (c x)),h,mul_zero]

lemma carries (v : View) {c : Col} {f} (h : tr c f) : tr (v.act c) (v.move f) := by
  intro x
  constructor
  · simp [move,(h (v.e x)).1]
  · simp only [act,move,Equiv.apply_symm_apply,(h (v.e x)).2]
    cases v.b <;> cases c (v.e x) <;> decide

lemma net_act (v : View) {c : Col} {f} (h : tr c f) (x y : Row) :
    net (v.act c) (v.move f) x y =
    (if v.b then -1 else 1) * net c f (v.e x) (v.e y) := by
  rw [net_eq (v.carries h),net_eq h,vs_act]
  simp only [move,Equiv.symm_apply_eq]
  split <;> simp

lemma transfer (v : View) {n : ℕ} {A : Fin n → Col} (h : Rule A) :
    Rule (fun i => v.act (A i)) := by
  obtain ⟨b,B,hB,hs,hl⟩ := h
  refine ⟨b,fun i => v.act (B i),fun i => v.keeps (hB i),?_,?_⟩
  · intro x
    simp only [vs_act, ← mul_sum,hs]
  intro f hf
  have h' (i) : tr (B i) (v.inv.move (f i)) := by simpa only [back] using v.inv.carries (hf i)
  obtain ⟨g,hg,eq⟩ := hl _ h'
  refine ⟨fun i => v.move (g i),fun i => v.carries (hg i),?_⟩
  intro x y
  have l (i) := v.net_act (hg i) x y
  have r (i) := v.net_act (h' i) x y
  simp only [move_back] at r
  simp only [l,r, ← mul_sum,eq]

lemma apply_step (v : View) {s : Finset Col} {d} (h : step s d) :
    step (s.image v.act) (d.map v.act) := by
  obtain ⟨a,A,ha,hA,hr⟩ := h
  refine ⟨a,fun i => v.act (A i),ha,?_,v.transfer hr⟩
  intro c
  conv => lhs; arg 1; arg 1; ext i; rhs; rw [← v.forth c]
  have hm : c ∈ s.image v.act ↔ v.inv.act c ∈ s := by
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [back]
    exact fun e => ⟨_,e,v.forth c⟩
  have hd : d.map v.act = some c ↔ d = some (v.inv.act c) := by
    cases d with
    | none => simp
    | some x =>
      simp only [Option.map_some,Option.some.injEq]
      exact ⟨fun h => by rw [← h,back],fun h => by rw [h,forth]⟩
  simpa only [v.inj.eq_iff,hm,hd] using hA (v.inv.act c)

def coeff (v : View) (w : Row → Fin 100001) (x : Row) : Fin 100001 :=
  if v.b then ⟨100000 - (w (v.e.symm x)).val,by omega⟩ else w (v.e.symm x)

lemma score_act (v : View) (w : Row → Fin 100001) {c} (h : valid c) :
    score (v.coeff w) c = score w (v.act c) := by
  unfold score
  rw [← Equiv.sum_comp v.e (fun x => ((v.coeff w x).val : ℤ) * vs (c x))]
  simp only [vs_act,coeff,Equiv.symm_apply_apply]
  cases v.b
  · simp
  · have hh : ∑ x, vs (c (v.e x)) = 0 := by
      rw [Equiv.sum_comp v.e (fun x => vs (c x))]
      exact (valid_iff _).mp h
    simp only [if_true,neg_one_mul,mul_neg]
    have e (i) : (((100000 - (w i).val : ℕ)) : ℤ) = 100000 - ((w i).val : ℤ) := by
      rw [Nat.cast_sub (by omega)]
      rfl
    simp only [e,sub_mul,sum_sub_distrib,← mul_sum,hh,mul_zero,zero_sub,sum_neg_distrib]

end View

lemma Hard.view {s : Finset Col} (h : Hard s) (v : View) : Hard (s.image v.act) := by
  have eq : (s.image v.act).image v.inv.act = s := by
    rw [image_image]
    simp [Function.comp_def,View.back]
  refine ⟨h.ne.image _,?_,?_,?_⟩
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    exact v.keeps (h.ok _ hd)
  · intro hm
    have h' := v.inv.apply_step hm
    rw [eq] at h'
    exact h.nomove h'
  · intro w hw hh
    apply h.test (v.coeff w)
    · rw [sum_image v.inj.injOn] at hw
      rwa [sum_congr rfl (fun c hc => v.score_act w (h.ok c hc))]
    intro c hc neg
    rw [v.score_act w (h.ok c hc)] at neg
    have z := v.inv.apply_step (hh _ (mem_image_of_mem _ hc) neg)
    rwa [eq,Option.map_some,View.back] at z

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/-! A bit position is a ten-bit column. Bits outside the first 1024
positions have no bearing on any of the support statements. -/

def universeBits : ℕ :=
  0x100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000010116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000

def digitRow (i : ℕ) : ℕ := fld 1024 i
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def pop (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.add (pop a i) (a.testBit i).toNat

lemma pop_eq (a n : ℕ) : pop a n =
    ((range n).filter fun i => a.testBit i = true).card := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rw [range_add_one,filter_insert]
    cases h : a.testBit n <;> simp [pop,h,ih,card_insert_of_notMem]

lemma encode (c : Col) : ∃ x, x < 1024 ∧ readCol x = c := by
  let f := fun i : Fin 1024 => readCol i.val
  have h : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j e => Fin.ext (read_inj i.isLt j.isLt e),by
      simp [Col,Row]⟩
  obtain ⟨i,hi⟩ := h.surjective c
  exact ⟨i.val,i.isLt,hi⟩

set_option maxHeartbeats 4000000 in
lemma row_bits : allN 10 (fun i => allN 1024 fun x =>
    (digitRow i).testBit x == x.testBit i) = true := by decide +kernel

lemma row_bit {i x : ℕ} (hi : i < 10) (hx : x < 1024) :
    (digitRow i).testBit x = x.testBit i :=
  beq_iff_eq.mp (allN_iff.mp (allN_iff.mp row_bits i hi) x hx)

set_option maxHeartbeats 3000000 in
lemma support_bits : allN 1024 (fun x =>
    (universeBits.testBit x == Nat.beq (pop x 10) 5)) = true := by decide +kernel

lemma in_universe {x : ℕ} (hx : x < 1024) (h : valid (readCol x)) :
    universeBits.testBit x = true := by
  rw [beq_iff_eq.mp (allN_iff.mp support_bits x hx),Nat.beq_eq,pop_eq,card_filter,sum_range]
  rw [valid,card_filter] at h
  change 2 * (∑ i : Row, if x.testBit i.val = true then 1 else 0) = 10 at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : (0 : ℕ) < 2) h

def Known (s : Finset Col) (k : ℕ) : Prop :=
  ∀ x, x < 1024 → k.testBit x = true → readCol x ∈ s

def Live (s : Finset Col) (a : ℕ) : Prop :=
  ∀ x, x < 1024 → readCol x ∈ s → a.testBit x = true

def Excludes (s : Finset Col) (a : ℕ) : Prop :=
  ∀ x, x < 1024 → a.testBit x = true → readCol x ∉ s

def Blocked (k : ℕ) := ∀ s, Hard s → Known s k → False

/-- With the key present, all the indicated columns are forbidden, or in
the marked case each one allows a move using one extra copy. -/
def FactM (k b : ℕ) (extra : Bool) :=
  ∀ s, Hard s → Known s k → ∀ x, x < 1024 → b.testBit x = true →
    if extra then step s (some (readCol x)) else readCol x ∉ s

lemma blocked_iff {k} : Blocked k ↔ FactM k (below 1024) false := by
  refine ⟨fun h s hs hk => (h s hs hk).elim,fun h s hs hk => ?_⟩
  obtain ⟨c,hc⟩ := hs.ne
  obtain ⟨x,hx,rfl⟩ := encode c
  exact h s hs hk x hx (by simp [bit_below,hx]) hc

variable {s : Finset Col} {k a b : ℕ}

lemma Known.mono (h : Known s k) (e : subB a k = true) : Known s a :=
  fun x hx ha => h x hx (subB_iff.mp e x ha)

lemma Known.union (h : Known s k) (h' : Known s a) : Known s (k ||| a) := by
  intro x hx e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (h x hx) (h' x hx)

lemma Known.add (h : Known s k) {i : ℕ} (hi : readCol i ∈ s) : Known s (k ||| singletonBit i) := by
  apply h.union
  intro x _ e
  rw [bit_single,decide_eq_true_eq] at e
  rwa [← e]

lemma Live.remove (h : Live s a) (e : Excludes s b) : Live s (diffB a b) := by
  intro x hx hp
  have ne : b.testBit x ≠ true := fun hh => e x hx hh hp
  simp [bit_diff,h x hx hp,ne]

lemma Live.start (h : Hard s) : Live s universeBits :=
  fun _ hx e => in_universe hx (h.ok _ e)

lemma Hard.opposite (h : Hard s) (c : Col) (hc : c ∈ s) : negCol c ∉ s := by
  intro hn
  have ne : c ≠ negCol c := by
    intro e
    have q : c 0 = !(c 0) := congrFun e 0
    cases b : c 0 <;> simp [b] at q
  apply h.nomove
  let A : Fin 2 → Col := ![c,negCol c]
  refine ⟨2,A,by decide,?_,evenRule (n:=2) (A:=A) (p := fun _ i => 1 - i) ?_⟩
  · intro d
    change (univ.filter (fun i : Fin 2 => A i = d)).card ≤ _
    rw [card_filter,Fin.sum_univ_two]
    change (if c = d then 1 else 0) + (if negCol c = d then 1 else 0) ≤ _
    by_cases e : c = d
    · subst d
      simp [hc,Ne.symm ne]
    by_cases e' : negCol c = d
    · subst d
      simp [hn,ne]
    simp [e,e']
  · constructor
    · intro x i
      fin_cases i
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,(Bool.not_not (c x)).symm⟩
    intro i j
    have bal : (univ.filter fun x => c x = true).card =
        (univ.filter fun x => negCol c x = true).card := by
      have e := h.ok c hc
      have e' := h.ok _ hn
      unfold valid at e e'
      omega
    fin_cases i <;> fin_cases j <;> simp [A,bal]

def opposite (x : ℕ) := Nat.xor x 1023

lemma read_opposite (x : ℕ) : readCol (opposite x) = negCol (readCol x) := by
  funext i
  change (x ^^^ (2^10-1)).testBit i.val = !(x.testBit i.val)
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
  cases x.testBit i.val <;> rfl

lemma complement_bit (h : Hard s) {x} (hx : readCol x ∈ s) :
    Excludes s (singletonBit (opposite x)) := by
  intro y _ e
  rw [bit_single,decide_eq_true_eq] at e
  rw [← e,read_opposite]
  exact h.opposite _ hx

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/-! Action of row permutations on entire sets of columns. Interchanging
rows i and j moves the two affected groups of bits by 2^i - 2^j. -/

/-- Exposing a small numerical index before a table lookup allows the
kernel to share common subexpressions across different references. -/
def atNat {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn v (f 0) (fun n => f (Nat.succ n))

lemma atNat_eq {α : Type} (v : ℕ) (f : ℕ → α) : atNat v f = f v := by
  cases v <;> rfl

def shuffle (d u v m : ℕ) :=
  Nat.lor (diffB m (Nat.lor u v))
    (Nat.lor (Nat.land u (Nat.shiftRight m d)) (Nat.land v (Nat.shiftLeft m d)))

def swapRows (i j m : ℕ) :=
  shuffle (Nat.sub (singletonBit i) (singletonBit j))
    (diffB (digitRow j) (digitRow i)) (diffB (digitRow i) (digitRow j)) m

def reverseN : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m => shuffle (singletonBit n) (diffB (below 1024) (digitRow n))
    (digitRow n) (reverseN n m)

/-- Mixed radix digits select a swap with position n, for n from
one to nine. The least significant digit selects the last swap.
The low bit of the full action is reserved for global negation. -/
def rowPerm : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | n+1, a, m =>
    let j := Nat.mod a (n+2)
    let z := rowPerm n (Nat.div a (n+2)) m
    if Nat.beq j (n+1) then z else atNat j (fun i => swapRows (n+1) i z)

def translate (a m : ℕ) :=
  rowPerm 9 (Nat.shiftRight a 1)
    (if Nat.beq (Nat.land a 1) 0 then m else reverseN 10 m)

lemma bit_shuffle (x d u v m : ℕ) :
    (shuffle d u v m).testBit x =
      ((m.testBit x && !(u.testBit x || v.testBit x)) ||
        ((u.testBit x && m.testBit (d+x)) ||
         (v.testBit x && (decide (x ≥ d) && m.testBit (x-d))))) := by
  change (diffB m (u ||| v) ||| ((u &&& (m >>> d)) ||| (v &&& (m <<< d)))).testBit x = _
  simp only [Nat.testBit_or,Nat.testBit_and,bit_diff,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]

def toggle (i x : ℕ) := x ^^^ singletonBit i

set_option maxHeartbeats 5000000 in
lemma toggle_check : allN 10 (fun i => allN 1024 fun x =>
    Nat.blt (toggle i x) 1024 &&
    (if x.testBit i then Nat.beq (Nat.add (toggle i x) (singletonBit i)) x
     else Nat.beq (toggle i x) (Nat.add (singletonBit i) x))) = true := by decide +kernel

lemma toggle_lt {i x} (hi : i < 10) (hx : x < 1024) : toggle i x < 1024 :=
  Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp (allN_iff.mp (allN_iff.mp toggle_check i hi) x hx)).1

lemma toggle_add {i x} (hi : i < 10) (hx : x < 1024) (e : x.testBit i = false) :
    toggle i x = singletonBit i + x := by
  have h := ((Bool.and_eq_true _ _).mp (allN_iff.mp (allN_iff.mp toggle_check i hi) x hx)).2
  rw [e,if_neg Bool.false_ne_true,Nat.beq_eq] at h
  exact h

lemma toggle_sub {i x} (hi : i < 10) (hx : x < 1024) (e : x.testBit i = true) :
    toggle i x + singletonBit i = x := by
  have h := ((Bool.and_eq_true _ _).mp (allN_iff.mp (allN_iff.mp toggle_check i hi) x hx)).2
  rw [e,if_pos rfl,Nat.beq_eq] at h
  exact h

lemma toggle_bit (i x j : ℕ) : (toggle i x).testBit j = (x.testBit j ^^ decide (i=j)) := by
  rw [toggle,Nat.testBit_xor,bit_single]

def reverseCode : ℕ → ℕ
  | 0 => 0
  | n+1 => singletonBit n ^^^ reverseCode n

lemma bit_reverse {n x : ℕ} (hn : n ≤ 10) (hx : x < 1024) (m : ℕ) :
    (reverseN n m).testBit x = m.testBit (x ^^^ reverseCode n) := by
  induction n generalizing x with
  | zero => simp [reverseN,reverseCode]
  | succ n ih =>
    have h : n < 10 := by omega
    rw [reverseN,bit_shuffle,bit_diff,bit_below,row_bit h hx,reverseCode,← Nat.xor_assoc]
    change _ = m.testBit (toggle n x ^^^ reverseCode n)
    rw [← ih (by omega) (toggle_lt h hx)]
    cases e : x.testBit n
    · simp [hx,toggle_add h hx e]
    · have t := toggle_sub h hx e
      have a : x ≥ singletonBit n := by omega
      have b : toggle n x = x - singletonBit n := by omega
      simp [a,b]

def action (f : ℕ → ℕ) (v : View) : Prop :=
  ∀ x, x < 1024 → ∃ y, y < 1024 ∧ readCol y = v.act (readCol x) ∧
    ∀ m, (f m).testBit x = m.testBit y

lemma reversed : action (reverseN 10) ⟨Equiv.refl _,true⟩ := by
  intro x hx
  have e : reverseCode 10 = 1023 := by decide +kernel
  refine ⟨opposite x,Nat.xor_lt_two_pow (n:=10) hx (by decide),?_,?_⟩
  · rw [read_opposite]
    funext i
    change (!(x.testBit i.val)) = (true ^^ x.testBit i.val)
    cases x.testBit i.val <;> rfl
  intro m
  rw [bit_reverse (by decide) hx,e]
  rfl

lemma swapped (i j : Row) (hj : j < i) : action (swapRows i.val j.val) ⟨Equiv.swap i j,false⟩ := by
  intro x hx
  have ji : j.val ≠ i.val := ne_of_lt hj
  have hd : singletonBit j.val ≤ singletonBit i.val := by
    change 1 <<< j.val ≤ 1 <<< i.val
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
    exact Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_of_lt hj)
  by_cases h : x.testBit i.val = x.testBit j.val
  · refine ⟨x,hx,?_,?_⟩
    · funext r
      change x.testBit r.val = (false ^^ x.testBit (Equiv.swap i j r).val)
      by_cases ri : r = i
      · simp [ri,h]
      by_cases rj : r = j
      · simp [rj,h]
      simp [Equiv.swap_apply_of_ne_of_ne ri rj]
    · intro m
      rw [swapRows,bit_shuffle,bit_diff,bit_diff,row_bit i.isLt hx,row_bit j.isLt hx,h]
      cases x.testBit j.val <;> simp
  let y := toggle j.val (toggle i.val x)
  have u : (toggle i.val x).testBit j.val = x.testBit j.val := by
    rw [toggle_bit]; simp [Ne.symm ji]
  refine ⟨y,toggle_lt j.isLt (toggle_lt i.isLt hx),?_,?_⟩
  · funext r
    change y.testBit r.val = (false ^^ x.testBit (Equiv.swap i j r).val)
    unfold y
    rw [toggle_bit,toggle_bit]
    by_cases ri : r = i
    · simp only [ri, Equiv.swap_apply_left, decide_true]
      cases a : x.testBit i.val <;> cases b : x.testBit j.val <;> simp [ji,a,b] at h ⊢
    by_cases rj : r = j
    · simp only [rj, Equiv.swap_apply_right, decide_true]
      cases a : x.testBit i.val <;> cases b : x.testBit j.val <;> simp [Ne.symm ji,a,b] at h ⊢
    simp [Equiv.swap_apply_of_ne_of_ne ri rj,show i.val ≠ r.val from fun e => ri (Fin.ext e.symm),
      show j.val ≠ r.val from fun e => rj (Fin.ext e.symm)]
  intro m
  rw [swapRows,bit_shuffle,bit_diff,bit_diff,row_bit i.isLt hx,row_bit j.isLt hx]
  cases e : x.testBit i.val
  · have f : x.testBit j.val = true := by cases z : x.testBit j.val <;> simp_all
    have v := toggle_add i.isLt hx e
    have w : y + singletonBit j.val = toggle i.val x :=
      toggle_sub j.isLt (toggle_lt i.isLt hx) (u.trans f)
    have eq : singletonBit i.val - singletonBit j.val + x = y := by omega
    simp [f,eq]
  · have f : x.testBit j.val = false := by cases z : x.testBit j.val <;> simp_all
    have v := toggle_sub i.isLt hx e
    have w : y = singletonBit j.val + toggle i.val x :=
      toggle_add j.isLt (toggle_lt i.isLt hx) (u.trans f)
    have eq : x - (singletonBit i.val - singletonBit j.val) = y := by omega
    have le : singletonBit i.val ≤ x + singletonBit j.val := by omega
    simp [f,eq,le]

lemma FactM.action {k b : ℕ} {r : Bool} (hf : FactM k b r)
    {f : ℕ → ℕ} {v : View} (h : TenCheck.action f v) : FactM (f k) (f b) r := by
  intro s hs hk x hx hb
  have K : Known (s.image v.act) k := by
    intro z hz e
    obtain ⟨u,hu,eu⟩ := encode (v.inv.act (readCol z))
    obtain ⟨w,hw,ew,tw⟩ := h u hu
    have ee := ew.symm
    rw [eu,v.forth] at ew
    have e' := read_inj hw hz ew
    subst w
    exact mem_image.mpr ⟨_,hk u hu ((tw k).trans e),ee⟩
  obtain ⟨y,hy,ey,ty⟩ := h x hx
  rw [ty] at hb
  have use := hf _ (hs.view v) K y hy hb
  rw [ey] at use
  cases r
  · exact fun e => use (mem_image_of_mem _ e)
  · change step (s.image v.act) (some (v.act (readCol x))) at use
    have z := v.inv.apply_step use
    simpa [image_image,Function.comp_def,View.back] using z

lemma FactM.permute {k b : ℕ} {r : Bool} (hf : FactM k b r)
    {n : ℕ} (hn : n < 10) (a : ℕ) : FactM (rowPerm n a k) (rowPerm n a b) r := by
  induction n generalizing a with
  | zero => exact hf
  | succ n ih =>
    have hp := ih (by omega) (Nat.div a (n+2))
    rw [rowPerm,rowPerm]
    split
    · exact hp
    next h =>
      have hj : a % (n+2) < n+1 := by
        rw [Nat.beq_eq] at h
        change a % (n+2) ≠ n+1 at h
        have := Nat.mod_lt a (show 0 < n+2 by omega)
        omega
      simp only [atNat_eq]
      exact hp.action (swapped ⟨n+1,hn⟩ ⟨_,hj.trans hn⟩ hj)

lemma FactM.translate {k b : ℕ} {r : Bool} (hf : FactM k b r) (a : ℕ) :
    FactM (TenCheck.translate a k) (TenCheck.translate a b) r := by
  unfold TenCheck.translate
  split
  · exact hf.permute (by decide) _
  · exact (hf.action reversed).permute (by decide) _

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

def listBits (n w : ℕ) := joinBits n (fun i => singletonBit (slot w i))

lemma listKnown {s : Finset Col} {n w : ℕ} (h : Known s (listBits n w)) (i : Fin n) :
    board w n i ∈ s :=
  h _ (slot_lt w _) (bit_join.mpr ⟨i.val,i.isLt,by simp [bit_single]⟩)

/-- The marker is zero for distinct columns, or one plus the index of
an extra occurrence. The other indices must carry distinct columns. -/
def separate (n a j : ℕ) := allN n fun i => allN i fun l =>
  !(Nat.beq (slot a i) (slot a l)) || Nat.beq (Nat.succ i) j || Nat.beq (Nat.succ l) j

def marked (a j : ℕ) : Option Col :=
  if j = 0 then none else some (readCol (slot a (j-1)))

lemma small_card {I : Type} (t : Finset I) (P : Prop) [Decidable P]
    (h : ∀ x ∈ t, ∀ y ∈ t, x = y) (e : ∀ x ∈ t, P) :
    t.card ≤ if P then 1 else 0 := by
  by_cases hp : P
  · rw [if_pos hp]
    exact card_le_one.mpr h
  rw [if_neg hp]
  have ht : t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hp (e _ hx)
  simp [ht]

lemma realize {s : Finset Col} {n a j : ℕ} (lo : 2 ≤ n) (hi : n < 8)
    (h : Known s (listBits n a)) (e : separate n a j = true) (r : Rule (board a n)) :
    step s (marked a j) := by
  refine ⟨⟨n,hi⟩,board a n,lo,?_,r⟩
  intro c
  let t := univ.filter (fun i : Fin n => board a n i = c)
  let p := fun i : Fin n => i.val+1 ≠ j
  change t.card ≤ _
  rw [← card_filter_add_card_filter_not p]
  have sep (x y : Fin n) (hx : x ∈ t) (hy : y ∈ t) (px : p x) (py : p y)
      (lt : y.val < x.val) : False := by
    have he := allN_iff.mp (allN_iff.mp e x.val x.isLt) y.val lt
    have same : readCol (slot a x.val) = readCol (slot a y.val) :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have eq := read_inj (slot_lt _ _) (slot_lt _ _) same
    unfold p at px py
    simp [eq,px,py,Nat.beq_eq] at he
  apply Nat.add_le_add
  · apply small_card
    · intro x hx y hy
      obtain ⟨h₁,p₁⟩ := mem_filter.mp hx
      obtain ⟨h₂,p₂⟩ := mem_filter.mp hy
      exact Fin.ext (le_antisymm (le_of_not_gt (sep x y h₁ h₂ p₁ p₂))
        (le_of_not_gt (sep y x h₂ h₁ p₂ p₁)))
    · intro x hx
      rw [← (mem_filter.mp (mem_filter.mp hx).1).2]
      exact listKnown h x
  apply small_card
  · intro x hx y hy
    have px := (mem_filter.mp hx).2
    have py := (mem_filter.mp hy).2
    unfold p at px py
    exact Fin.ext (by omega)
  intro x hx
  obtain ⟨ht,hp⟩ := mem_filter.mp hx
  have e' : j = x.val+1 := (not_not.mp hp).symm
  rw [e',marked,if_neg (by omega),Nat.add_sub_cancel]
  exact congrArg some (mem_filter.mp ht).2

/- The key occupies the first eight 10-bit fields of a record. The next
two nibbles are its length and marker. For a derived exclusion, the high
bits locate a list of forbidden columns. -/
structure Book where
  words : ℕ
  data : ℕ

namespace Book

def raw (T : Book) (i : ℕ) := fld 112 i T.words
def len (T : Book) (i : ℕ) := fld 4 20 (T.raw i)
def mark (T : Book) (i : ℕ) := fld 4 21 (T.raw i)
def key (T : Book) (i : ℕ) := listBits (T.len i) (T.raw i)
def extra (T : Book) (i : ℕ) := !(Nat.beq (T.mark i) 0)
def size (T : Book) (i : ℕ) := fld 8 11 (T.raw i)
def body (T : Book) (i : ℕ) :=
  if T.extra i then singletonBit (slot (T.raw i) (Nat.sub (T.mark i) 1))
  else if Nat.beq (T.size i) 0 then below 1024
  else listBits (T.size i) (Nat.shiftRight T.data (Nat.mul 10 (fld 16 6 (T.raw i))))

def Good (T : Book) (n : ℕ) := ∀ i, i < n → FactM (T.key i) (T.body i) (T.extra i)

def checkMove (T : Book) (i d : ℕ) :=
  let n := T.len i
  Nat.ble 2 n && Nat.blt n 8 && separate n (T.raw i) (T.mark i) &&
    verifyMove n (T.raw i) d

lemma move {T : Book} {i d : ℕ} (h : T.checkMove i d = true) :
    FactM (T.key i) (T.body i) (T.extra i) := by
  simp only [checkMove,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  intro s hs hk x _ hx
  have z := realize h.1.1.1 h.1.1.2 hk h.1.2 (move_sound h.2)
  by_cases hh : T.mark i = 0
  · rw [marked,if_pos hh] at z
    exact (hs.nomove z).elim
  have b : T.extra i = true := by
    rw [extra,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]
    exact hh
  rw [body,if_pos b,bit_single,decide_eq_true_eq] at hx
  rw [if_pos b,← hx]
  rw [marked,if_neg hh] at z
  exact z

lemma succ {T : Book} {n : ℕ} (h : T.Good n) (e : FactM (T.key n) (T.body n) (T.extra n)) :
    T.Good (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with l|rfl
  · exact h _ l
  exact e

lemma zero (T : Book) : T.Good 0 := by
  intro i hi
  omega

end Book
end TenCheck

namespace TenCheck
open Finset
open scoped Classical

lemma Blocked.action {k : ℕ} (hf : Blocked k)
    {f : ℕ → ℕ} {v : View} (h : TenCheck.action f v) : Blocked (f k) := by
  intro s hs hk
  obtain ⟨c,hc⟩ := hs.ne
  obtain ⟨x,hx,rfl⟩ := encode c
  obtain ⟨y,hy,_,ty⟩ := h x hx
  exact ((blocked_iff.mp hf).action h) s hs hk x hx
    (by rw [ty]; simp [bit_below,hy]) hc

lemma Blocked.permute {k : ℕ} (hf : Blocked k)
    {n : ℕ} (hn : n < 10) (a : ℕ) : Blocked (rowPerm n a k) := by
  induction n generalizing a with
  | zero => exact hf
  | succ n ih =>
    have hp := ih (by omega) (Nat.div a (n+2))
    rw [rowPerm]
    split
    · exact hp
    next h =>
      have hj : a % (n+2) < n+1 := by
        rw [Nat.beq_eq] at h
        change a % (n+2) ≠ n+1 at h
        have := Nat.mod_lt a (show 0 < n+2 by omega)
        omega
      simp only [atNat_eq]
      exact hp.action (swapped ⟨n+1,hn⟩ ⟨_,hj.trans hn⟩ hj)

lemma Blocked.translate {k : ℕ} (hf : Blocked k) (a : ℕ) :
    Blocked (TenCheck.translate a k) := by
  unfold TenCheck.translate
  split
  · exact hf.permute (by decide) _
  · exact (hf.action reversed).permute (by decide) _

lemma excludes_nil {s} : Excludes s 0 := by intro x _ h; simp at h

lemma Excludes.join {s n} {f : ℕ → ℕ} (h : ∀ i, i < n → Excludes s (f i)) :
    Excludes s (joinBits n f) := by
  intro x hx e
  obtain ⟨i,hi,he⟩ := bit_join.mp e
  exact h i hi x hx he

/-- If all but one element of an impossible configuration are present,
the last one is excluded. -/
def lastBit (k u : ℕ) :=
  let r := diffB u k
  if Nat.beq (Nat.land r (Nat.sub r 1)) 0 then r else 0

lemma Blocked.lastBit {s k u} (hu : Blocked u) (hs : Hard s) (hk : Known s k) :
    Excludes s (TenCheck.lastBit k u) := by
  unfold TenCheck.lastBit
  dsimp only
  split
  · next h =>
      intro x hx e hmem
      have nz : diffB u k ≠ 0 := by
        intro z
        simp [z] at e
      obtain ⟨i,hi⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz).mp (Nat.beq_eq.mp h)
      rw [hi,Nat.testBit_two_pow,decide_eq_true_eq] at e
      apply hu s hs
      intro y hy ey
      by_cases py : k.testBit y = true
      · exact hk y hy py
      have dy : (diffB u k).testBit y = true := by simp [bit_diff,ey,py]
      rw [hi,Nat.testBit_two_pow,decide_eq_true_eq] at dy
      rwa [← dy,e]
  · exact excludes_nil

namespace Book

def index (j : ℕ) := Nat.land j 255
def perm (j : ℕ) := Nat.shiftRight j 8

/-- A reference consists of a previous fact and a row action. The lower
eight bits specify the fact. Only facts strictly earlier in the book
can be used. -/
def removeBy (T : Book) (n k j : ℕ) :=
  atNat (index j) fun i =>
  let p := perm j
  if Nat.blt i n && Nat.beq (T.mark i) 0 then
    let u := translate p (T.key i)
    if Nat.beq (T.size i) 0 then lastBit k u
    else if subB u k then translate p (T.body i) else 0
  else 0

def batch (T : Book) (n k count tape : ℕ) :=
  joinBits count (fun i => T.removeBy n k (fld 31 i tape))

lemma Good.removeBy {T : Book} {n s k} (h : T.Good n) (hs : Hard s) (hk : Known s k)
    (j : ℕ) : Excludes s (T.removeBy n k j) := by
  unfold Book.removeBy
  rw [atNat_eq]
  dsimp only
  split
  · next h' =>
      obtain ⟨hi,hm⟩ := (Bool.and_eq_true _ _).mp h'
      have f := h _ (Nat.blt_eq.mp hi)
      have z : T.extra (index j) = false := by rw [extra,hm]; rfl
      rw [z] at f
      split
      · next sz =>
          rw [body,if_neg (by simp [z]),if_pos sz] at f
          exact ((blocked_iff.mpr f).translate _).lastBit hs hk
      · split
        · next he => exact f.translate _ s hs (hk.mono he)
        · exact excludes_nil
  · exact excludes_nil

lemma Good.batch {T : Book} {n s k} (h : T.Good n) (hs : Hard s) (hk : Known s k)
    (count tape : ℕ) : Excludes s (T.batch n k count tape) :=
  Excludes.join (fun _ _ => h.removeBy hs hk _)

def certifyList (T : Book) (n c a : ℕ) :=
  Nat.beq (T.mark n) 0 && subB (T.body n) (T.batch n (T.key n) c a)

lemma addList {T : Book} {n c a} (h : T.Good n) (hc : T.certifyList n c a = true) :
    T.Good (n+1) := by
  apply succ h
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp hc
  rw [extra,h₁]
  intro s hs hk x hx e
  exact h.batch hs hk c a x hx (subB_iff.mp h₂ x e)

end Book
end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/- A weight is a vector of ten small unsigned coefficients. The masks
for threshold tests are obtained by adding the contribution of one
row at a time. -/
def coeff (s w i : ℕ) := Nat.land (fld s i w) 15

def wgt (s w : ℕ) (i : Row) : Fin 100001 :=
  ⟨coeff s w i.val,by
    have h : coeff s w i.val < 2^4 := by
      exact Nat.and_lt_two_pow _ (by decide : 15 < 2^4)
    omega⟩

def mass (s w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (mass s w n) (coeff s w n)

def countScore (s w x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (countScore s w x n) (if x.testBit n then coeff s w n else 0)

def low (s w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => below 1024
  | n+1, t => atNat t fun t =>
    let z := coeff s w n
    let p := low s w n t
    if Nat.beq z 0 then p else
      let l := diffB p (digitRow n)
      if Nat.ble z t then Nat.lor l (Nat.land (digitRow n) (low s w n (Nat.sub t z))) else l

lemma bit_low (s w : ℕ) {x n : ℕ} (hx : x < 1024) (hn : n ≤ 10) (t : ℕ) :
    (low s w n t).testBit x = true ↔ countScore s w x n ≤ t := by
  induction n generalizing t with
  | zero => simp [low,bit_below,hx,countScore]
  | succ n ih =>
    have hi : n < 10 := by omega
    have ih' := ih hi.le
    change (low s w (n+1) t).testBit x = true ↔ countScore s w x n +
      (if x.testBit n then coeff s w n else 0) ≤ t
    rw [low,atNat_eq]
    simp only [Nat.beq_eq,Nat.ble_eq]
    by_cases hz : coeff s w n = 0
    · simp [hz,ih']
    rw [if_neg hz]
    by_cases ht : coeff s w n ≤ t
    · rw [if_pos ht]
      change (diffB (low s w n t) (digitRow n) |||
        (digitRow n &&& low s w n (t - coeff s w n))).testBit x = true ↔ _
      rw [Nat.testBit_or,bit_diff,Nat.testBit_and,row_bit hi hx]
      cases e : x.testBit n <;> simp [ih']
      omega
    · rw [if_neg ht,bit_diff,row_bit hi hx]
      cases e : x.testBit n <;> simp [ih']
      omega

lemma score_eq (s w x : ℕ) :
    score (wgt s w) (readCol x) = 2 * (countScore s w x 10 : ℤ) - mass s w 10 := by
  have h (n) : (∑ i ∈ range n, (coeff s w i : ℤ) * vs (x.testBit i)) =
      2 * (countScore s w x n : ℤ) - mass s w n := by
    induction n with
    | zero => simp [countScore,mass]
    | succ n ih =>
      rw [sum_range_succ,ih]
      change _ = 2 * ((countScore s w x n +
        (if x.testBit n then coeff s w n else 0) : ℕ) : ℤ) -
        ((mass s w n + coeff s w n : ℕ) : ℤ)
      cases x.testBit n <;> simp only [vs,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg_one] <;> omega
  rw [← h,sum_range]
  rfl

def negMask (s w : ℕ) := low s w 10 (Nat.div (Nat.sub (mass s w 10) 1) 2)
def nonpos (s w : ℕ) := low s w 10 (Nat.div (mass s w 10) 2)

lemma neg_bit {s w x : ℕ} (hx : x < 1024) (h : score (wgt s w) (readCol x) < 0) :
    (negMask s w).testBit x = true := by
  rw [score_eq] at h
  change (low s w 10 ((mass s w 10 - 1) / 2)).testBit x = true
  rw [bit_low s w hx le_rfl]
  omega

def positiveTest (s w k a : ℕ) :=
  atNat s fun s => atNat w fun w =>
  Nat.beq (Nat.land a (negMask s w)) 0 &&
    !(Nat.beq (diffB (Nat.land k (below 1024)) (nonpos s w)) 0)

lemma positive_sound {S : Finset Col} {s w k a} (hs : Hard S) (hk : Known S k)
    (ha : Live S a) (h : positiveTest s w k a = true) : False := by
  unfold positiveTest at h
  simp only [atNat_eq] at h
  rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at h
  have nonneg (c) (hc : c ∈ S) : 0 ≤ score (wgt s w) c := by
    by_contra! hn
    obtain ⟨x,hx,rfl⟩ := encode c
    have hb : (a &&& negMask s w).testBit x = true := by
      rw [Nat.testBit_and,ha x hx hc,neg_bit hx hn]; rfl
    have hh : a &&& negMask s w = 0 := h.1
    simp [hh] at hb
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero h.2
  change (diffB (k &&& below 1024) (nonpos s w)).testBit x = true at hx
  rw [bit_diff,Nat.testBit_and,bit_below,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true] at hx
  have pos : 0 < score (wgt s w) (readCol x) := by
    have q := hx.2
    change ¬ (low s w 10 (mass s w 10 / 2)).testBit x = true at q
    rw [bit_low s w hx.1.2 le_rfl] at q
    rw [score_eq]
    omega
  apply hs.test (wgt s w) (sum_pos' nonneg ⟨_,hk _ hx.1.2 hx.1.1,pos⟩)
  exact fun c hc hn => (not_lt_of_ge (nonneg c hc) hn).elim

end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/-- A positive sum on three known columns suffices if all other
columns have nonnegative weight. -/
def tripleTest (w k a q : ℕ) :=
  let x := slot q 0
  let y := slot q 1
  let z := slot q 2
  subB (listBits 3 q) k && subB (Nat.land a (negMask 4 w)) (listBits 3 q) &&
    separate 3 q 0 &&
    Nat.blt (Nat.mul 3 (mass 4 w 10))
      (Nat.mul 2 (Nat.add (Nat.add (countScore 4 w x 10) (countScore 4 w y 10)) (countScore 4 w z 10)))

lemma triple_pos {S : Finset Col} {w k a q} (hk : Known S k) (ha : Live S a)
    (h : tripleTest w k a q = true) : 0 < ∑ c ∈ S, score (wgt 4 w) c := by
  simp only [tripleTest,Bool.and_eq_true,Nat.blt_eq] at h
  have hm : Known S (listBits 3 q) := hk.mono h.1.1.1
  let f := board q 3
  have hi : Function.Injective f := by
    have hi (x y : Fin 3) (lt : x.val < y.val) (e : f x = f y) : False := by
      have z := allN_iff.mp (allN_iff.mp h.1.2 y.val y.isLt) x.val lt
      have b : slot q y.val = slot q x.val := read_inj (slot_lt _ _) (slot_lt _ _) e.symm
      simp [b] at z
    exact fun x y e => Fin.ext (le_antisymm (le_of_not_gt fun lt => hi y x lt e.symm)
      (le_of_not_gt fun lt => hi x y lt e))
  have sub : univ.image f ⊆ S := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact listKnown hm i
  have le : ∑ c ∈ univ.image f, score (wgt 4 w) c ≤ ∑ c ∈ S, score (wgt 4 w) c := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro c hc hn
    by_contra! neg
    obtain ⟨x,hx,rfl⟩ := encode c
    have e : (a &&& negMask 4 w).testBit x = true := by
      rw [Nat.testBit_and,ha x hx hc,neg_bit hx neg]; rfl
    obtain ⟨i,lt,eq⟩ := bit_join.mp (subB_iff.mp h.1.1.2 _ e)
    rw [bit_single,decide_eq_true_eq] at eq
    apply hn
    exact mem_image.mpr ⟨⟨i,lt⟩,mem_univ _,congrArg readCol eq⟩
  apply lt_of_lt_of_le _ le
  rw [sum_image hi.injOn, Fin.sum_univ_three]
  change 0 < score (wgt 4 w) (readCol (slot q 0)) + score (wgt 4 w) (readCol (slot q 1)) +
    score (wgt 4 w) (readCol (slot q 2))
  have he : 3 * mass 4 w 10 < 2 * (countScore 4 w (slot q 0) 10 +
      countScore 4 w (slot q 1) 10 + countScore 4 w (slot q 2) 10) := h.2
  rw [score_eq, score_eq, score_eq]
  omega

namespace Book

def extraTest (T : Book) (n w k a q j : ℕ) :=
  atNat (index j) fun i =>
  let p := perm j
  Nat.blt i n && T.extra i && subB (translate p (T.key i)) k &&
    subB (Nat.land a (negMask 4 w)) (translate p (T.body i)) && tripleTest w k a q

lemma Good.extraTest {S : Finset Col} {T : Book} {n w k a q j} (g : T.Good n)
    (hs : Hard S) (hk : Known S k) (ha : Live S a)
    (h : T.extraTest n w k a q j = true) : False := by
  simp only [Book.extraTest,atNat_eq,Bool.and_eq_true,Nat.blt_eq] at h
  apply hs.test (wgt 4 w) (triple_pos hk ha h.2)
  intro c hc neg
  obtain ⟨x,hx,rfl⟩ := encode c
  have e : (a &&& negMask 4 w).testBit x = true := by
    rw [Nat.testBit_and,ha x hx hc,neg_bit hx neg]; rfl
  have v := (g _ h.1.1.1.1).translate (perm j) S hs (hk.mono h.1.1.2) x hx
    (subB_iff.mp h.1.2 x e)
  rw [if_pos h.1.1.1.2] at v
  exact v

end Book
end TenCheck

namespace TenCheck
open Finset
open scoped Classical

/-- The live set need only be an upper bound, but the bound must follow
from the known columns alone. This lets us reuse a successful branch
after an arbitrary change of rows. -/
def Bounds (k a : ℕ) := ∀ S, Hard S → Known S k → Live S a

lemma initial (k : ℕ) : Bounds k (diffB universeBits (reverseN 10 k)) := by
  intro S hs hk
  apply (Live.start hs).remove
  intro x hx e hmem
  rw [bit_reverse (by decide) hx,show reverseCode 10 = 1023 by decide +kernel] at e
  have hc := hk (opposite x) (Nat.xor_lt_two_pow (n:=10) hx (by decide)) e
  rw [read_opposite] at hc
  exact hs.opposite _ hmem hc

lemma Bounds.branch {k a x : ℕ} (h : Bounds k a) (hx : x < 1024) :
    Bounds (k ||| singletonBit x) (diffB a (singletonBit (opposite x))) := by
  intro S hs hk
  have hm := hk x hx (by simp [Nat.testBit_or,bit_single])
  exact (h S hs (fun i hi e => hk i hi (by simp [Nat.testBit_or,e]))).remove
    (complement_bit hs hm)

def copies (k x c t : ℕ) := joinBits c fun i =>
  lastBit k (translate (fld 23 i t) (Nat.lor k (singletonBit x)))

lemma Bounds.skip {k a x : ℕ} (h : Bounds k a) (hb : Blocked (k ||| singletonBit x))
    (c t : ℕ) : Bounds k (diffB (diffB a (singletonBit x)) (copies k x c t)) := by
  intro S hs hk
  refine ((h S hs hk).remove ?_).remove
    (Excludes.join fun i _ => (hb.translate (fld 23 i t)).lastBit hs hk)
  intro y _ e hy
  rw [bit_single,decide_eq_true_eq] at e
  exact hb S hs (hk.add (e.symm ▸ hy))

namespace Book

/- The proof stream is read from the low end. A zero result indicates
failure, and a nonzero result is the unconsumed suffix. A successful
top-level check leaves exactly the final one bit.

The low three bits give the instruction.
* 0 applies a batch of earlier exclusions. The next byte is the number
  of 31-bit references.
* 1, 2 and 4 give the bit width of each of ten weight coefficients.
* 3 checks a weight, a triple of known columns and a marked reference.
* 5 and 6 introduce a 10-bit column. The latter also gives a byte
  count and a list of 23-bit row actions. First block the larger key,
  then delete the chosen column and any exclusions obtained by applying
  those actions to the same blocked key. Continue with the smaller key.
-/
def scan (T : Book) (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, k, a, t =>
    let op := Nat.land t 7
    let r := Nat.shiftRight t 3
    if Nat.beq op 0 then
      let c := Nat.land r 255
      let z := Nat.shiftRight r 8
      scan T n d k (diffB a (T.batch n k c z)) (Nat.shiftRight z (Nat.mul 31 c))
    else if Nat.ble 5 op then
      let x := slot r 0
      let v := Nat.shiftRight r 10
      let c := if Nat.beq op 5 then 0 else Nat.land v 255
      let z := if Nat.beq op 5 then v else Nat.shiftRight v 8
      let b := scan T n d (Nat.lor k (singletonBit x))
        (diffB a (singletonBit (opposite x))) (Nat.shiftRight z (Nat.mul 23 c))
      if Nat.beq b 0 then 0 else
        scan T n d k (diffB (diffB a (singletonBit x)) (copies k x c z)) b
    else if Nat.beq op 3 then
      if T.extraTest n (Nat.land r (below 40)) k a (Nat.land (Nat.shiftRight r 40) (below 30))
          (Nat.land (Nat.shiftRight r 70) (below 31)) then Nat.shiftRight r 101 else 0
    else
      let j := Nat.mul 10 op
      if positiveTest op (Nat.land r (below j)) k a then Nat.shiftRight r j else 0

lemma scan_ne {b v : ℕ} (h : (if Nat.beq b 0 then 0 else v) ≠ 0) :
    b ≠ 0 ∧ v ≠ 0 := by
  split at h
  · exact (h rfl).elim
  next e =>
    rw [Nat.beq_eq] at e
    exact ⟨e,h⟩

lemma Good.scan {T : Book} {n} (g : T.Good n) (d : ℕ) {k a t}
    (h : T.scan n d k a t ≠ 0) (u : Bounds k a) : Blocked k := by
  induction d generalizing k a t with
  | zero => exact (h rfl).elim
  | succ d ih =>
    rw [Book.scan] at h
    dsimp only at h
    split at h
    · exact ih h fun S hs hk => (u S hs hk).remove (g.batch hs hk _ _)
    split at h
    · obtain ⟨e,v⟩ := scan_ne h
      exact ih v (u.skip (ih e (u.branch (slot_lt _ _))) _ _)
    split at h
    · split at h
      · next he => exact fun S hs hk => g.extraTest hs hk (u S hs hk) he
      · exact (h rfl).elim
    split at h
    · next he => exact fun S hs hk => positive_sound hs hk (u S hs hk) he
    · exact (h rfl).elim

def certifyTree (T : Book) (n fuel tape : ℕ) :=
  let k := T.key n
  Nat.beq (T.mark n) 0 && Nat.beq (T.size n) 0 &&
    Nat.beq (T.scan n fuel k (diffB universeBits (reverseN 10 k)) tape) 1

lemma addTree {T : Book} {n fuel tape} (g : T.Good n)
    (h : T.certifyTree n fuel tape = true) : T.Good (n+1) := by
  apply succ g
  simp only [certifyTree,Bool.and_eq_true,Nat.beq_eq] at h
  have e : T.extra n = false := by rw [extra,h.1.1]; rfl
  rw [body,e,if_neg Bool.false_ne_true,if_pos (Nat.beq_eq.mpr h.1.2)]
  exact blocked_iff.mp (g.scan fuel (t:=tape) (by rw [h.2]; decide) (initial _))

end Book
end TenCheck


namespace TenCheck
open Finset
open scoped Classical

/- Split the larger trees into independently checkable proofs. Exactly
the same implication as in Good.scan is used at a cut. Both masks are
constructed by the parent, so no initial state is assumed at a cut. -/
structure Posn where
  k : ℕ
  a : ℕ

namespace Posn

def ok (p : Posn) : Prop := Bounds p.k p.a → Blocked p.k

def start (T : Book) (n : ℕ) : Posn :=
  let k := T.key n
  ⟨k,diffB universeBits (reverseN 10 k)⟩

def clean (p : Posn) (T : Book) (n v : ℕ) : Posn :=
  ⟨p.k,diffB p.a (T.batch n p.k (Nat.land v 255) (Nat.shiftRight v 8))⟩

def yes (p : Posn) (v : ℕ) : Posn :=
  let x := slot v 0
  ⟨Nat.lor p.k (singletonBit x),diffB p.a (singletonBit (opposite x))⟩

def no (p : Posn) (v : ℕ) : Posn :=
  let x := slot v 0
  let c := Nat.land (Nat.shiftRight v 10) 255
  ⟨p.k,diffB (diffB p.a (singletonBit x)) (copies p.k x c (Nat.shiftRight v 18))⟩

lemma narrow {T : Book} {n} (g : T.Good n) {p : Posn} (v : ℕ)
    (h : (p.clean T n v).ok) : p.ok := by
  intro u
  exact h fun S hs hk => (u S hs hk).remove (g.batch hs hk _ _)

lemma branch {p : Posn} (v : ℕ) (h : (p.yes v).ok) (r : (p.no v).ok) : p.ok := by
  intro u
  exact r (u.skip (h (u.branch (slot_lt v 0))) _ _)

lemma run {T : Book} {n} (g : T.Good n) {p : Posn} (d t : ℕ)
    (h : Nat.beq (T.scan n d p.k p.a t) 1 = true) : p.ok :=
  g.scan d (t:=t) (by rw [Nat.beq_eq.mp h]; decide)

lemma close {T : Book} {n} (g : T.Good n) (h : (start T n).ok)
    (z : T.mark n = 0 ∧ T.size n = 0) : T.Good (n+1) := by
  apply Book.succ g
  have e : T.extra n = false := by rw [Book.extra,z.1]; rfl
  rw [Book.body,e,if_neg Bool.false_ne_true,if_pos (Nat.beq_eq.mpr z.2)]
  exact blocked_iff.mp (h (initial _))

end Posn
end TenCheck
namespace TenCheck

/-!
## Data and verification

Columns use bit i for row i. The two integers in cert are the array
of 112-bit records and the concatenated exclusion lists described
in Book. Indices in both start at the low end. Record i is checked
in the induction step from good i to good (i + 1).

Records 0 through 88 supply two moves of length four, 41 of length
five and 46 of length seven. The last two groups each include moves
with a marked extra copy. In an odd move the extra slot after the
input is 992, the complement of the output 31. The matching data are
packed in blocks of 120 bits, in row order and then switch order.

The remaining records use only these moves, complementary pairs,
symmetry, and lower bounds on total weight. Positions p below name
the states at which the larger subproofs are split. Their masks are
computed from the root and the preceding branch operations.
-/

def cert : Book := ⟨0x1cdfc0000000000000000000000000000010000000000000000001f0000000200000000000000038c1f0000000300000000000016c38c1f01b419010000000000000000001f000000020000000000000007841f0000000300000000000020f64c7c000000040000000000b61a919c1f000000040000000000e24f819c1f000000040000000000ba19919c1f000000040000000000b49a919c1f000000040000000000e0cf819c1f000000040000000000b89d10bc1f000000040000000000f08f10bc1f019420020000000000000007841f0190040200000000000000019c1f0000000300000000000020f45cf8000000040000000000ec1a919c1f000000040000000000ea0f819c1f000000040000000000f08b919c1f000000040000000000bc1d10bc1f000000040000000000b899919c1f000000040000000000f40ab19c1f017c14040000000000ad16c38c1f016814040000000000e85b819c1f015414040000000000ba1b819c1f014113040000000000ec1a919c1f012e13040000000000b61a919c1f011c12040000000000b49a919c1f011606040000000000ae1a919c1f011006040000000000ac9a919c1f00fd13040000000000ba19919c1f00eb12040000000000b899919c1f00d813040000000000ea0f819c1f00c513040000000000e24f819c1f00b312040000000000e0cf819c1f00ad06040000000000ca4f819c1f009b12040000000000f08b919c1f008714040000000000bc1f00bc1f007413040000000000bc1d10bc1f006212040000000000b89d10bc1f005012040000000000f08f10bc1f000000050000000307a2cd51e93c000000050000000307a2cd54e87c000000050000000307a2d552e87c000000050000000307a2d532f07c000000050000000307c2cd32f07c003818030000000000003a819c1f003305030000000000001b819c1f000000040000000000f21b819c1f00000005000000020f61d531f2b800000005000000020f61d538f0f8001a190300000000000032c38c1f0014060300000000000016c38c1f00080c030000000000003a819c1f000503030000000000001b819c1f000401030000000000001a919c1f000004030000000000001f00bc1f0000000600000d52ac749a919c1f0000000600000e1b526a4f819c1f0000000600000f43a2d24b919c1f0000000600000f1370728b919c1f0000000600000f2338718b919c1f0000000600000f43a1570ab19c1f0000000600000f13c2cc4f10bc1f0000000600000f23c45c8f10bc1f000000040000000000e456c38c1f000000040000000000f05b819c1f000000040000000000f41a919c1f000000040000000000f05f00bc1f00000027f820f45c9b1743ef83e000000007f830732e951e636569ac00000007f830732e95564768e9ac00000007f830732cb31b6566733800000007f830732cb38b6566717800000007f8307a2c73534d68f1b800000007f8307a2c73335968f17800000007f8307a2d532b4763733800000007f8307a2d93334768f17800000007f830731e2b6653a1f2d400000007f8307a1d8b1e47a971b400000007f830731e2b2d59a9717800000007f830731e2b2d71a3717800000007f830731e8b2d53a1f35800000007f830731e8b4d63a3717800000007f8307a1c67564da8f1b800000007f830731e2b8cd9c1f1d800000007f820f61c73c64dc59ab800000007f820f61f131e4dc39b3800000027f820f64c735555aab2ac00000007f820f64c7363556ab27800000007f820fc4cd32b4b65b35800000007f820f64c73534aed52b800000007f820f64c735354ead2b800000007f820f61e534e4ba7327400000007f820f61f13364ba5b27400000007f820f61c735565a6b2b800000007f820f61c73c555a3b2b800000007f820f61d531d47ae32b800000007f820f61c735353aad2d800000007f820f61e534b53a3d2d800000007f820f61d53334ba9d33800000007f820f61c6bc565a3d1b800000007f820f61d478e63a3d1d800000007f820f61e476653a9d0f800000007f820f61d4b1cc7ce52b800000007f820f61d4b1cd3cb52b800000007f820f45c9b3956ab533800000007f820f45c9b394e6d633800000007f820f43cc72e47acd3d000000007f820f43cc72cc7ce637000000007f820f43c8f1cc7cf43b000000007f820f45d8b1e672732b400000007f820f45ccb6666a6d27400000007f820f45ccb356aa5d33800000077f820f83d87965b25d0f80000000500000f830732cb58e95c0000000500000f8307a2c73570bc0000000500000f8307a2c736707c0000000500000f820f64d551eaac0000000500000f820f61d591eab40000000500000f820f61d592ea740000000500000f820f61e594e8f40000000500000f820fc1cd92e9740000000500000f820f64c73572ac0000000500000f820f64d538f0ec0000000500000f820fc4cd32f16c0000000500000f820f61c731f3980000000500000f820f61c73572b80000000500000f820f61c73971b80000000500000f820f61c73c70f80000000500000f820f61e534f0f80000000500000f820fc1cd32f1780000000500000f820f61f131f0f80000000500000f820f45c9b1f3e00000000500000f820f45cd92eb640000000500000f820f45ccb2f3700000000500000f820f45ccb4f2f00000000500000f820f45d8b1f2f00000000500000f820f43cd32f3700000000500000f820f45cd96aa740000000500000f820f45cd9aa9740000000500000f820f45cd939b380000000500000f820f45cd9a99780000000500000f820f45ccb3d3380000000500000f820f45ccb6d2780000000500000f820f45ccbad1780000000500000f820f45d8b3d2780000000500000f820f45e8b3d1780000000500000f820f43cd3ad1780000000500000f820f43cd3cd0f80000000500000f820f43e935d0f80000005500000f820f83d935d0f80000000500000f820f45cc7ae1780000000500000f820f85d875e0f80000000500000f820f45c9b5b2f00000000500000f820f43c973e370000000040000000000f432c38c1f000000040000000000f43a819c1f,
  0x3e0f43c8f13c2f07b0ea3a4e8ba1e6394e4b91e338ae2786e1783dc368d9362d8758d5352d474cd2b49d1b45d0f38cd332cc72ccab29c9b25c8f1cc6b19c5b15c4f0ec370bc1ef0ba2e4b8ae1b62d4b4ad1b32cab26c6b16c3ae2b4acab1ab2aaaa6a6a96a3a729aa6696a5693a3a8da2e879e2749ca719b26a9a666996639725a966569565393a4d92e478f23a8e6368d6338ba2d8ae2787a1d86e1783df07a1e4789e1761d4749d1731ca725c6715c36e1b46c9b16b1aa6a5a6695a36719a66596655936398d62d875e1745c9715b16a5a566595635715a56556555535394d52d474f13a4e5364d5334b92d4ad274791d46d1743cf83d0f23c4ec3a8e9398e538cdc368d9358d534cce334cb31cbc2e8b92d8b52ccae2b4ab29c9e2749b25c8f1f07a1e4761d4731b86d1ac671785d16c5713c3e0f43b0dc2f07fd0f23c4f0bc1ec3a8e93a2e8770da364d8b61bc2e8b92e2b85f07a1e4789e1f43c8f13c2ec3a8e93a2dc368d9362c731ac5b0ebc2e8b92e2a729aa5a8e9725a95a4e8f23a8da2ef43c8ec3a8f43c8f0bc1e6392e478ae2783d6352d474ad2743c6b19c4f0bf43c8f13c2d6354d4b4cd2b46b62d4b4accb2ac69725a95a4ef43c4f0bc1e5392e4786e1783d5352d4746d1743c5b15c4f07f43c8f13c2d6354d4b4cd2b46b62d4b4accb2ac69725a93bd0f13c2ec3a4e8b94e4b86dc364d8b54d4b46cd332c9b16f43c8f13b0ea3a4e538cdc368d9358d534cce334cb31cf43c4f0b54d4b46f43c8f1358d534cf43c4f0bb0e93a2e5392e1b70d9362d5352d1b34ccb26c5bd0f23c4ec3a8e9394e3370da364d6354d3338cd32cc73d0f13c2f0794e4b91e1b85e0f54d4b51d1b45d0f16c5713f43c4f0bb0e93a2e5392e1b70d9362d5352d1b34ccb26c5bd0f23c4ec3a8e9394e3370da364d6354d3338cd32cc73d0f13c2e5392e1bd0f23c4ec3a8e9394e3370da364d6354d3338cd32cc73c8f13c2f078ce2b89e1b85e0f4cd2b49d1b45d0f0ec370bc1fc8f13c2ea3a4e8b8ce2b86da364d8b4cd2b46cb32ac9b0ef23c4ec3a8e9398e538cdc368d9358d534cce334cb31cf23c4ec3a8e9398e538cdc368d9358d534cce334cb31cf43c8f13c2f07b0e5392e4770d6354d4b51bc2d8b52d2b45f0761d4749d1f43c8f13c2f07d0f23c4f0bc1ec398e5392e4770d6354d4b51bc2d8b52d2b45f0761d4749d1f43b0e6394e4b91f43c8ec354d4b51b52d2b45d4749d1f13c2f07d0f23c4f0bc1⟩


lemma Book.extend {T : Book} {n : ℕ} (g : T.Good n) (d : ℕ)
    (h : T.checkMove n d = true) : T.Good (n+1) := Book.succ g (Book.move h)


-- Subproofs for record 107
def p1 := Posn.start cert 107
def p2 := p1.clean cert 107 0x246016b06a0bba1465599c28dd3584535079f05b2b0520bc97ae440a3a248824b58902c9b9d20587f6c20aa33e2483252349032ad5a146e9b1217bab1d42d86c2410374cd514dd578228cac3782cb4d79100952b65fa874acbec522d0a21ae34b3c51e7267939ac8d1108019a23fa0db430913e6a1e
def p3 := p2.yes 0x2a3
def p4 := p2.no 0x2a3
def p5 := p4.yes 0xdd7bf80789
def p6 := p4.no 0xdd7bf80789
def p7 := p6.yes 0x338
def p8 := p6.no 0x338
def p9 := p8.yes 0x398
def p10 := p8.no 0x398
def p11 := p10.yes 0xdd7bf80791
def p12 := p10.no 0xdd7bf80791
def p13 := p12.yes 0xdd7bf805a9
def p14 := p12.no 0xdd7bf805a9
def p15 := p14.yes 0xdd7bf806b1
def p16 := p14.no 0xdd7bf806b1
def p17 := p16.yes 0xdd7bf805b1
def p18 := p16.no 0xdd7bf805b1

-- Subproofs for record 108
def p19 := Posn.start cert 108
def p20 := p19.clean cert 108 0x2ec804316a0bba0b65599c16dd41dc51958108a6a0f3e146560a428dd2a442f253ab1028d2762090fd980b2336301586abc1036a13861dba698c30fdf9c15469869064a7ed20655ab416cabe5453507408a32b0de146e940a17baa3c42cb426b103148b429964132cf12e4c99e46d6033c2e64967651aecd31f4419a23d2adb4355e4e6a22
def p21 := p20.yes 0xdd7bf806a5
def p22 := p20.no 0xdd7bf806a5
def p23 := p22.yes 0x274
def p24 := p22.no 0x274
def p25 := p24.yes 0xdd7bf80725
def p26 := p24.no 0xdd7bf80725
def p27 := p26.yes 0x354
def p28 := p26.no 0x354

-- Subproofs for record 113
def p29 := Posn.start cert 113
def p30 := p29.clean cert 113 0x16e2b1656c1a68d5108b59be1fd6237b558806a05
def v30 : ℕ := 0x367208dba210dd7bf80dc5
def p31 := p30.yes v30
def p32 := p30.no v30

-- Subproofs for record 115
def p33 := Posn.start cert 115
def p34 := p33.clean cert 115 0x6eac7e286460b450a86961b838e5db7153e4d6e718174dd0feb11bcdc249351a9ae26a09
def p35 := p34.yes 0xcaf02806d4
def p36 := p34.no 0xcaf02806d4
def p37 := p36.yes 0xcaf0280791
def p38 := p36.no 0xcaf0280791
def p39 := p38.yes 0xcaf0280794
def p40 := p38.no 0xcaf0280794
def p41 := p40.yes 0xcaf02806b2
def p42 := p40.no 0xcaf02806b2
def p43 := p42.yes 0xcaf02806d2
def p44 := p42.no 0xcaf02806d2

-- Subproofs for record 116
def p45 := Posn.start cert 116
def p46 := p45.clean cert 116 0x29d2d63521692c8c327098df2cf4b3574b126636f238d3183e95a61516db75e5a776e044d34dd0c2081b8c1d5735317cde6a0d
def p47 := p46.yes 0x18747080565
def p48 := p46.no 0x18747080565
def p49 := p48.yes 0x187470805a5
def p50 := p48.no 0x187470805a5
def p51 := p50.yes 0x1ab18b404e5
def p52 := p50.no 0x1ab18b404e5
def p53 := p52.yes 0x1874708056c
def p54 := p52.no 0x1874708056c
def v54 : ℕ := 0x61d1c2dd01fbb766b40cec
def p55 := p54.yes v54
def p56 := p54.no v54

-- Subproofs for record 136
def p57 := Posn.start cert 136
def p58 := p57.clean cert 136 0x1238869be1abf237c7c1186f03
def v58 : ℕ := 0x375efcdd7bf8dd7bf80d2d
def p59 := p58.yes v58
def p60 := p59.clean cert 136 0x19bd41bc7bae237bd45d06f03
def p61 := p60.yes 0x22e
def p62 := p60.no 0x22e
def p63 := p62.yes 0xa61b6da88028086e
def p64 := p62.no 0xa61b6da88028086e
def p65 := p58.no v58
def p66 := p65.yes 0xdd7bf004ad
def p67 := p66.clean cert 136 0xab822d94337b2378f75d86f03
def p68 := p67.yes 0x1baf7f0052b
def p69 := p67.no 0x1baf7f0052b
def p70 := p65.no 0xdd7bf004ad
def p71 := p70.yes 0xdc13f004bc
def p72 := p71.clean cert 136 0x17fdc8792ef8d0f33d2535b9e32a7b7317d7d6a05
def v72 : ℕ := 0x375efcdd7bf8dd7bf80d69
def p73 := p72.yes v72
def p74 := p72.no v72
def p75 := p70.no 0xdc13f004bc
def v75 : ℕ := 0x3704fcdcc7f8dd7bf375efe3704fedcc7fcdd7bf81d8d
def p76 := p75.yes v75
def p77 := p76.clean cert 136 0x5678a579cdb320f223d599b8e7655b71ab90c6a05
def p78 := p77.yes 0x7c
def p79 := p77.no 0x7c
def p80 := p79.yes 0xdc76c40536
def p81 := p79.no 0xdc76c40536
def p82 := p81.yes 0x3d
def p83 := p81.no 0x3d
def p84 := p75.no v75

-- Subproofs for record 137
def p85 := Posn.start cert 137
def p86 := p85.clean cert 137 0x2d5ebe207fa77c40b5d3b881ff4f710d267ea215afbd443494708856b3e111b73079f9f5fb337cc5e066f0b
def p87 := p86.yes 0x7c
def p88 := p86.no 0x7c
def p89 := p88.yes 0xdc9af00578
def p90 := p88.no 0xdc9af00578
def v90 : ℕ := 0x3726bc6c3178d8e9f1b827e6dcc1edd70bdb746f81dac
def p91 := p90.yes v90
def p92 := p91.clean cert 137 0x5cb518797444ef0807cd79ba520a3b7340f9f6a05
def p93 := p92.yes 0x235
def p94 := p92.no 0x235
def p95 := p94.yes 0x24d
def p96 := p94.no 0x24d
def p97 := p96.yes 0x5d
def p98 := p96.no 0x5d
def p99 := p98.yes 0x329
def p100 := p98.no 0x329
def p101 := p100.yes 0x22d
def p102 := p100.no 0x22d
def p103 := p102.yes 0x75
def p104 := p102.no 0x75
def p105 := p104.yes 0x139
def p106 := p104.no 0x139
def p107 := p106.yes 0x239
def p108 := p106.no 0x239
def p109 := p108.yes 0x269
def p110 := p108.no 0x269
def p111 := p110.yes 0x169
def p112 := p110.no 0x169
def p113 := p112.yes 0x3d
def p114 := p112.no 0x3d
def p115 := p114.yes 0x6d
def p116 := p114.no 0x6d
def p117 := p90.no v90
def v117 : ℕ := 0x3726bc6c3179b730780db8
def p118 := p117.yes v117
def p119 := p117.no v117
def v119 : ℕ := 0x3726bc6c74f9b730780de8
def p120 := p119.yes v119
def p121 := p119.no v119
def v121 : ℕ := 0x3726bc6c3179b730780cbc
def p122 := p121.yes v121
def p123 := p122.clean cert 137 0x4c04c0dc0789f9bac0cddb702c3778404
def p124 := p123.yes 0x1b746f8064d
def p125 := p123.no 0x1b746f8064d
def p126 := p125.yes 0x1b746f8054e
def p127 := p125.no 0x1b746f8054e
def p128 := p121.no v121
def p129 := p128.yes 0xf8
def p130 := p129.clean cert 137 0x119d2c3717196e6e02
def v130 : ℕ := 0x3726bcdb983cd862f375c2f363a7cdba37cdc13f01f29
def p131 := p130.yes v130
def p132 := p130.no v130
def p133 := p128.no 0xf8

-- Subproofs for record 138
def p134 := Posn.start cert 138
def p135 := p134.clean cert 138 0x12747162229a42c409384588938ce31114a4c62049678c410699f898db8bf1308fc7e2483474c4c6dba989847cd31241caf626372bec4c2483d89b477d513af12fa27393c944da634a89d7d83d139d3bca26d374544ebf75e89ceb4651339c451972c1653bdeee466f1b
def v135 : ℕ := 0x1960b2a986e56a200acb06fd4c39f81743
def p136 := p135.yes v135
def p137 := p136.clean cert 138 0x322da479937dfaeb928645b9aa54f353571fc6a05
def p138 := p137.yes 0x1a882f80734
def p139 := p137.no 0x1a882f80734
def p140 := p139.yes 0x1a882f80536
def p141 := p139.no 0x1a882f80536
def p142 := p141.yes 0x1a882f80696
def p143 := p141.no 0x1a882f80696
def p144 := p135.no v135
def p145 := p144.yes 0x1960b280770
def p146 := p144.no 0x1960b280770
def p147 := p146.yes 0x1960b280761
def p148 := p146.no 0x1960b280761
def p149 := p148.yes 0xcb05954c37280b23
def p150 := p148.no 0xcb05954c37280b23
def p151 := p150.yes 0x1960b280751
def p152 := p150.no 0x1960b280751
def p153 := p152.yes 0xcb05954c37280b13
def p154 := p152.no 0xcb05954c37280b13
def p155 := p154.yes 0xcb05954c37280b32
def p156 := p154.no 0xcb05954c37280b32

-- Subproofs for record 139
def p157 := Posn.start cert 139
def p158 := p157.clean cert 139 0x128519229c8b4bc56d406889714a3714da0f4a29ace99452578ee8adb97b91284dd0e249afb7c4b9363b8adaadd912e2919e2b5866044dd350089dba30112d268e2215afdc44210fe38926215f12e4686e2b6ab7744b8c0878ad619851374d40a276e8c144b49a108856bf21102c492221a4d1e442b5fbc88dba378f2d9ba2db9f5d5237abef2c6a23
def p159 := p158.yes 0xbc
def p160 := p158.no 0xbc
def p161 := p160.yes 0x1b746f00578
def p162 := p160.no 0x1b746f00578
def v162 : ℕ := 0x6dd1bcdd7bf9b746f80dac
def p163 := p162.yes v162
def p164 := p162.no v162
def v164 : ℕ := 0x6dd1bcdd7bf9b746f80dcc
def p165 := p164.yes v164
def p166 := p165.clean cert 139 0x216badc559ca9a6e5f8544d31a1d7db961efbc20aada58306
def p167 := p166.yes 0x139
def p168 := p166.no 0x139
def p169 := p168.yes 0x329
def p170 := p168.no 0x329
def p171 := p170.yes 0x32a
def p172 := p170.no 0x32a
def p173 := p164.no v164
def p174 := p173.yes 0x1b746f004ec
def p175 := p173.no 0x1b746f004ec
def p176 := p175.yes 0x1b746f005d8
def p177 := p175.no 0x1b746f005d8
def p178 := p177.yes 0xdc
def p179 := p177.no 0xdc

-- Subproofs for record 145
def p180 := Posn.start cert 145
def p181 := p180.clean cert 145 0x6a20087567d0b0d4dab461a978847482ee92c9005
def v181 : ℕ := 0x6a2008dd7a91a882f375efe6a200add7a95a882f81d74
def p182 := p181.yes v181
def p183 := p182.clean cert 145 0x77f6e4eb4f8d163cebc9ab51d57756a04
def p184 := p183.yes 0x1b8
def p185 := p183.no 0x1b8
def p186 := p181.no v181
def p187 := p186.yes 0x1a8802004f4
def p188 := p186.no 0x1a8802004f4

-- Subproofs for record 146
def p189 := Posn.start cert 146
def p190 := p189.clean cert 146 0xdcbd4122c1a35247556d048986a549127fa7b232cd3764594cd04897a2499153dfd323a87f1a4756877c8ebe4799167d02cd52ad935ab399cd482f0fcc9010
def v190 : ℕ := 0x3299a86e6dd0ca6971b9bce6a200add7a95a882f81d74
def p191 := p190.yes v190
def p192 := p191.clean cert 146 0x10389be45d111f48b85c7591c5ce2d074f8d663d36ad1371d51ab6a07
def p193 := p192.yes 0x2b8
def p194 := p192.no 0x2b8
def p195 := p194.yes 0x1a82eac074a
def p196 := p194.no 0x1a82eac074a
def p197 := p196.yes 0x2cc
def p198 := p196.no 0x2cc
def p199 := p198.yes 0x1b8
def p200 := p198.no 0x1b8
def p201 := p200.yes 0x1cc
def p202 := p200.no 0x1cc
def p203 := p190.no v190
def p204 := p203.yes 0xca66a00731
def p205 := p203.no 0xca66a00731
def v205 : ℕ := 0x3299a86e6dd1a880280d36
def p206 := p205.yes v205
def p207 := p206.clean cert 146 0x1997cdb75b73166eb123211f6192423ec3be2c18eb4ef7c06
def p208 := p207.yes 0x1cc
def p209 := p207.no 0x1cc
def p210 := p205.no v205

-- Subproofs for record 147
def p211 := Posn.start cert 147
def p212 := p211.clean cert 147 0x13e19d2552c43a4850c184954d870925dcee5259ccaca484eb0a49549654924aa3bd2388e97a446fff4c8d8c0299110ecd3221e28a644b1221c917106f922b9207245ad4be4a69a3dc895fce3922d835f245b728e48b81f7c94e481b914543612278af4245ab2b848b4c7f09191c4351ed5ffe9a9857433517f65b9020
def v212 : ℕ := 0x37595cdd70b8dd7bf375efe37595edd70bcdd7bf81d35
def p213 := p212.yes v212
def p214 := p213.clean cert 147 0x512dbe92a1be092544b83a440d719c901d59192030d53223ea7423c30c67479dc1726a09
def p215 := p214.yes 0x236
def p216 := p214.no 0x236
def p217 := p216.yes 0x1ba16f806aa
def p218 := p216.no 0x1ba16f806aa
def p219 := p212.no v212
def v219 : ℕ := 0x366e8bdb9b3ad9a3af6e3feb7595c6ebdf8dd65781db4
def p220 := p219.yes v219
def p221 := p219.no v219

-- Subproofs for record 148
def p222 := Posn.start cert 148
def p223 := p222.clean cert 148 0x76baf725b669a248b3369c96e91e4920327d72212c78645c9b3bc93bfafb9271b66f24d0392a45aa4a548bb9f939261bd4d2204772e441b595c8ab5fb693560b6526f21c3e4b6cd37493cb86f9281fff123b21c6247748f7496ce0ec91a41f032373f2924e95b80c8eb07309391c4351eb129a1a95f76a3545f8f39020
def p224 := p223.yes 0x7c
def p225 := p223.no 0x7c
def v225 : ℕ := 0x3726bc6cda39b98ff80dd8
def p226 := p225.yes v225
def p227 := p225.no v225
def p228 := p227.yes 0xd9b47005d4
def p229 := p227.no 0xd9b47005d4
def p230 := p229.yes 0xd9b4700578
def p231 := p229.no 0xd9b4700578
def v231 : ℕ := 0x366d1c6e4d79b98ff80db4
def p232 := p231.yes v231
def p233 := p231.no v231
def v233 : ℕ := 0x3726bcdcc7fcd9b4700cbc
def p234 := p233.yes v233
def p235 := p233.no v233

-- Subproofs for record 155
def p236 := Posn.start cert 155
def p237 := p236.clean cert 155 0x187493a6b0a4784d3c97e59a03
def v237 : ℕ := 0x16aa928063a5379f48458894e6b8a12699539c4a849d3532bc1e6eb2bccb06f82eb4
def p238 := p237.yes v237
def p239 := p237.no v237

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma good159 : cert.Good 159 := by
  have good0 := Book.zero cert

  -- Four inputs, no output.
  have good1 : cert.Good 1 := Book.extend good0 0x0 (by decide +kernel)
  have good2 : cert.Good 2 := Book.extend good1 0x0 (by decide +kernel)

  -- Five inputs, one output.
  have good3 : cert.Good 3 := Book.extend good2 0x140492000082005041016029016029ffffffebfbefebff7da7fffda7fffd00000000f2cb00f24900f3cd00f3cd00008214049214008250202a50202aebfbefffffffffafbef6bffef6bffe00f2cb0000003c08a23c0cf23c0cf21454d31450410000004d15f44d15f4fcfffffcffffffffffffffffffffff140492140492000000492028492028001014001004000014000000000500fdfffff9ffffffffffffffffbfffff7beaeb7feeeb79ea2bffffffeebafc004500004100000500000500000000feffffeeffffffffffbfffffffffffafbaebbfbafbaebae8eebafcffffff1404921404920000004920284920281454d31454d31450c35d75ff5d75ff0000000000001450c310400310400300a28a00a28a28aa2820aae820aae8fcffffe8ffffffffbeb7fffeb7fffe0000000000001450c31040031040033ff8e33ff8e3ffffffcf3ffccf3ffcfffbefffffffffffffffffffffffff000000000000000000000000000000e80aebe80efbebaa28a6b03ca6b03ce8fffffcffffffaffffebffffebfff0355961755961455d750652b50652bffffffffffff000000ffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000 (by decide +kernel)
  have good4 : cert.Good 4 := Book.extend good3 0x8228a20860a10c60a10cfffbefebffff3ffefb77ffff77ffff00000003aeba030eba832eba832eba00000000000028a0002080002080003cf3cfffffff3cacf33fbcf33fbcf3005555000000d4079ed4059ed4059e140cb2000410000000c1002cc1002cfcfffffffffffffffffffcfffffcffe80b6de80b6d000000b6d017b6d01700002480000404001000000010020079ff6ffffbff7dedfbfffffffebfdfcd3ffccf3ffc4f3df8fffffff3cf3b000900400100100400100200000000aefbfdffffefbebef7febfdffffffff2cf3ff3cf3fb3ce37f3cf3bffffff005145000000140492140492140492ebfb6debfb6dfffefbb6dfd7b6dfd7000000000000c0030c40000040000028086128aaeb00028a86329e86329e28fbefffffff3caefbfebffffebfff1408a2000410000208410228410228c0030cc30f3c030c3033cc3333cc33fcf3cfffffff3ffcf33ffcf33ffcf30000000000000000004000004000003c0f7de80bef3cadf777b01b77b01b3cff7dfffbeffcadf7ffbcdfffbcdfd40924c00104d7571c914104914104fffbefffffff000000ffffffffffffffffffffffffffffffffffffffffff000410000000000000400000400000 (by decide +kernel)
  have good5 : cert.Good 5 := Book.extend good4 0xa00000a00000820000820000000000f3cf00f3cf00f3cf00f3cf00008200f2cb00f2cb08f36f08f36fff5d75ff0c30d70410d70410d70410ff5df7ffffffd7069adf07fedf07fe00f38e0000003c0c30383ce0383ce017079e140410c30000790c60790c603f07df3c0ebac3f3cf7dfc7b7dfc7be8f861eb08203c0c3086309086309000000000000000000000000000000079e7e979efab79efab7dffffa6badab6dfd6b6cf93b6cf93ffffff5934ea000000000000000000000000000000aeba5faebafeaebafea6bada7dffff5d75bf5d34fe5d34fe5934eaffffff0051040050411454511055c51055c50051040051451455551075c51075c500514500514514555514451514451500008200a28a00a28a08a26a08a26a2800c328aaaa00a28a0cb2fa0cb2fa3fa2cb3caefbebaaeb2c8a3f2c8a3f3cf0003ffcf33ffcf3033cf0033cf03fff7d3ffefbfffefbf7fffff7ffff030041000000c000000400000400000007dffc0fbefc0fbefc000afc000aff07dffc0fbeff0fbeff0c5aff0c5a14071c000145030145003055003055ffffff0000000000007dffff7dffffffffffffffffc3f3cf7dffff7dffff000000140410000000710c00710c00 (by decide +kernel)
  have good6 : cert.Good 6 := Book.extend good5 0xa28a0ebb8900b28c30f29affffff77ffff5fbfff10befe73ffff00000000f3cf00b3cf00b2ce00f3cf0051470002001c0f91dd65bc3c2692f3df77ffffff5dafdffdeffefca7df00d3470000001c1cd33e1cf33c54d3dff7afdb04205d04307d4d31bf0e30dff7bfdf86beffff7d7defb9ffeeb93c0cf33c0c30000002cf0032cf003071201875c01f4f202c000000708800ffa23bfff23f4f22acef797dffbb428e2cb88e3df40e8026008202f30b3c000000000000000000000000000000aebaffaebaffaebaffaebafeffffff5d34f15d74fa5d30ca5c31daffff7d1404921455550011454910644951651c75ff1c75751c15f75d14f6ff5ff71004301c7575001144411044c0514508002108a2aa00a28a04a29a86a29a8e82338eb2be0eaacf2caafaffa3dbafba7f271a35021a7482387d437d410f3cf00f3cf04f3ffccc3ffcc30f3cffbffffffeff4f3ffcfffffdffff7d000040006000000780100482000000f0003174003a5da00a11e01a70a000f3f23fff823ffda2bffdefbefcae8275307f7d303f4d307dcf717dfdff41ffffffffffff000000000000ffff7dffffffffffffffff7def797dffffff004100008200100082000080000082 (by decide +kernel)
  have good7 : cert.Good 7 := Book.extend good6 0x3ffff03ffff03ffff03ffff00000000f3cf00f3cf00f3cf00f3cf3c55d73c00001400005c30005c30003fffff3ffb6dffafffffbff7ffbff7c0f34dc004923c54d33444fb3444fb000104000000000000100400100400fc0fbeffafff03fb6dfbfeaffbfeafd456dbd405961404106d603b6d603b04001006200c02200c0000004182807defbb7f6fed7b6fedfb5de7ef9affcb3becc93ef8cd3efabe5d77b2cf3f100400118300018300418280000000bebefebf9b7faf9b7fef9afffb5de7e3cb2fe2ce3bf2cebbb2cf3fbe5d770051450051451455d71455d71455d71455d71455d71455d75d75ff5d75ff00000000020800020800000000000000a20800a28a28a2cb20a2eb20a2eb3caeba3fabef2babefebbaefebbaefe8a000eb0c302b5c30025c50025c50c00208c30d34030c30234c33234c33ffffffff5f7dff5f7dffdff7ffdff700000000a28a00a20800a20800a208000baefc0efbfc0efbfc003ffc003f3c0fbeffafffffafffffbebfffbebfd70514005104005104004100004100ffffff000000000000ba5d67ba5d67ffffff3ffb6d03fb6dfb5de7fb5de7000000d7a69ac3a28a51a68851a688 (by decide +kernel)
  have good8 : cert.Good 8 := Book.extend good7 0xab2c009b04009b0400000003ff7d03ffff03dff703dff7030c3000f3cfc0f3cfc0d3c7c0d3c7fc5145fc008214a00014a00014a000fc5145ffffff17f4d317e4f317e4f303ffff000000fc02cbfc16fbfc16fb030cb2000000c00000c80018c80018ffffffff0ffffffdf7ffea3fffea3fd4079ed4059600000079f42b79f42b002000022290081800000000004800fffdffffeebffffbefdffdffffffdf492d68493b68492bf8d7fdf7a28a1f00800001840a204020004800000000fffff7ffbffafffbefffffdfdffdffa28a35a2ca2da28e2fa28a1fd7fdf70051450051451451c71455d71455d71455d71455d71451c75d75ff5d75ff00514500000014010414000414000400000000a20800a2cb0082e30082e3ff5d75ffafffd7f3cfd7e7ffd7e7ffebfb6deba820ffae38b68cd0b68cd0c0030cc30d34030c3033cc3333cc33fcf3cfffffff3ffcf33ffcf33ffcf303082000a208c00000800000800000fc0d75000a2803fbef03e01f03e01ffffdf7ff0ebafffbefffea1fffea1f00a28a030410005410004030004030000000ffffff000000d7fdf7d7fdf7fffffffffffffffdf7dffdffdffdff000000000000280208280208280208 (by decide +kernel)
  have good9 : cert.Good 9 := Book.extend good8 0x5d24ba00208ac06105c06105c0a104fdf7ffa0f3cfc471c5c471c5d4f1c70000000cf3cf0071cd0071cd00f3cf00000a5f2cba13a41213a41203a410a0d34fffffff17b4d217b4d217f4d30efbcf0000003c0ee63c0ee63c0cf31804930800010000004c10cc4c10e8ff07ffff0fff3efdd77ffafffffaffd4779ed4579e00000079e02b79e02b45202c0400044c10cc000000b04a03fdfc3ffffc3f7ffaff3efdd7ffffeb79e1eb79e16b79e02b000000aebac0020800500000b00800b00800000000fffffffffffffebffffebfffffffffa28a3fa28a3fa3ca3fa3ca3ffff5d70051450051451455c71455c71455d75d75ff5d75ff5d75ef5d75efffffff010430000000104117104117c0030c00820a00a28a0020c00020c000a0c3fdd77fffffff56b7de56b7ded7f7df028a0002aa80b2cf17b2cf17000514f0c30ff0c30f30c00330c0033cf0c3fcf3cfffffff3ffcf33ffcf33ffcf3000000000000000000000000000000a0003fa0003fc7b03fc7b03fd7f000a30c3fff0c3fffbaffffbafffffaeb0082055082053c50d43c50d43c50c3fdf7ffffffff000000000000fff5d7ffffffffffff3efdd73efdd7ffffff030c30000000010a28010a28c00a28 (by decide +kernel)
  have good10 : cert.Good 10 := Book.extend good9 0x80000000007c4041387041383041ffdd75fcf3cffc5345bc73c5bc73cd00000203bbee03ffff02fed342ffdf00000000040057449a53641a532412ff5d75fcf7cfd7579ed7679ed7679e03def3020820f48fcffc8fefdc0fff5f54b35c00080000004d0028ce0000fffdb7ff0fdff4ffffdfe03fffe03f340cd2346cf3030000cb29bc492abc10a00a11002668302c20000028c800fbf2affbec2ffff03ff5ffffbffec06de4396df1e979e12b080000e6bbcc054280060800008800088800000000effaefefbff7ffffefbefeeff5ffffb28f3fb2ca37a28a05e38b2dfdffff1404921415d600514549706949716d5d74fb5d35fe5d75ef5d74ebffffff00200000000014002310000330000020080020aacb00020082229400229ceb5825ebafcfd7f79e96e69e97e69e02080000c210020200421b0840100023cc3120c001f0c30fc0030cc433ccfffdf7ffffffffffffdfffffffffff002208000000000000200000000000fc002ffc0037ff5005bf602dbf6000fff2afff0c37ff502fff602fff600015410014e20e54febe50ef9a10ee92ffdd75fcf7cf000000000000f5fffffffffffcf7cff4fffff5fffff5ffff002288030c20030000030000230000 (by decide +kernel)
  have good11 : cert.Good 11 := Book.extend good10 0xa20800a20800a20000a20000000003ffff03ffff03ffff03ffff00000000f3cf00f3cf00f3cf00f3cf00514500000014000014002014002017ffff17ffffffaffffe8ffffe8fff035d75000000d4079ed5079ed5079e00004100a00000a28a040280040280ffaefbfff5d7ebffffed7ffded7ffd2808612802cb00000085b03e85b03e00000000080c02001e0002000200007ff7ff7f7b2fff6fff7f7f7dffbf63861ed48697c4869fd4effdff51451f000000000320010780020000000200bfffdfbfdbecff9fffffbf637f7f7d51453b51611f51653f51451feffdff0000000051c700514501716d01716d0051450051c71455d71575ff1575ff00000000000000000000000000000028086128a2cb00a28a84b29e84b29e3fffff3ff3cfffaffffdbffffdbfff2800002b0c30030820031820031820030c30030c30c30f3cc30f3cc30f3cfffefbff5df7ff5fffef7f7def7f7d00514500082014028a1602821602821406db00030c03afff02800302800317a7dffffb2cffaffffe8fe3fe8fe3c0510400010403551401402001402000000017ffff0000006f7d7d6f7d7dffffff17ffffebffff7f7f7d7f7f7d000000c00208140000100000100000 (by decide +kernel)
  have good12 : cert.Good 12 := Book.extend good11 0x2800002bfbefc3fa69c2f209c2f2093fffff3ffbefd7ffffd2ffffd2ffff000000035d75035d75035d75035d750000000000000000000c00000c000003ffff000000fc079efc0ffefc0ffefcf3cffff71c3ffcb23dccf23dccf214a00014a00000a000000840000840d7f5d7d7fdf7ffffffff7fffff7fff3c02cb3c0efb0000008fb0348fb0348808048908048d0814020000f04800ef792fed3f7efd3fbfffdfffffefca8697c4841f54841794ffdfff514536600120620120720520f04800020000fbdbe4facfbdfecffeffefcaffdfff51611f50453d50451e514536ffdfff1451c71404921404921d24b21d24b21451c71455d71455d71d75f71d75f700000000000000004100004900004900a2cb000861280000ae1874ae1874d7f3cfd4fffffcf79efffffefffffeffae38fcaa2800a000028840028840030c30030820c30f3cc20f3cc20f3ceb5df7eb0db6ff0fffff6fffff6fffe80820ebfb6d2bf86122d84122d8410001043c0f7dd4079ed00002d0000203f924ffff7dfc0fbefc0fcafc0fca000104000082d40555d00009d000093fffff000000000000ffdfffffdfffffffff000000ffffffffdfffffdfff000000000000000000002000002000 (by decide +kernel)
  have good13 : cert.Good 13 := Book.extend good12 0x40020858e28b00e00120a002fdeffff4f3cfdcf3cfd0f3cf30f3cf0000000a71d502d55506f5d7c577dd0210450200001404930c24115d2412a3fffdfff7effd0fbffe2fbfff2fbe035d75000000d4479ed557ded417de51e30a18a00284000054028a84029057f79a5dbffefffbff7feebbefefbfbc0cf7be08e2000000cf30589f305c00000040010858210a00000020800079e32b79ed2b79ed2bfdfbefaebaf0fdecfbfef2dffaf20f020000edf3cca00800b60200820200d20000000000bfffefffffdffbffffffffffffffff51453f51453f55450e51451effffff1404921451c700514549714d09714d5d75ff5c71cf5c75df5d75dfbdf7df0010305d541f48003c40012ca30d200000000828e000800006a09286229c11e78859efea79efab7fefbbaeaabe30820232c803008040c0934c00104133cc3330c003f0c30fc0030ccc33cc7ffffb7ffffffbffffffffffefffff021840020000800000000000000000a0002ff4001fdd000ed2201e332000a3f32ffdbd1ffd0d3ffe2ebfff2fb07000217745085a517bd971612a7c61fdeffffff7ef000000000000fffffffffffffff7effffbfffdfbefffffff801004800010040400000400100000 (by decide +kernel)
  have good14 : cert.Good 14 := Book.extend good13 0x2000412820201dbe98ce30d0c620dffe7efbffeff07ffeb9fffff5ffaff001010035c75135d75435d75035c750050050000001d40f11c44113c0401a0f3cdfdffff3fecf33eccd33c8cf30971cd000000740f9a7c17d69e1efe53ae1a11f20e02a20c4d2a6cccaa4857bfde57f79efbff7d7d6aeffdefffbc0ce2bc0cf1000000cfb02ccf303c01012000000050040850028200028a79eb2b79e32b79ece97f7ff7aebacbfde0ebbdfcff7fe02b008000ffba70a01000b60800034000024000000000bfffffffffeffbffffefffffffffff51453f51453d55453f41453ffffc751455c71404901404925d24ba5d24ba5d75ef1d74fd5d75fb5d75fffffeff0010141c10770010140000000045000028c80000002008002c00448c087411efc851e78a79efeb6defcfacaaff39ce03200000000200031e3002100030c00333cc3333cc21030c300f38707cf3cf7fffff3bfcf13f7cf33ffcf3000000021844021000008200004000a0003fbc002d07e03f9ec03f5c8000a3bb3ffff32fffecfffecafffc8fcb7145203c0023515700536700006000ffe7effdffff000000000000fffc75fffffffdfffffbff7d7f7ff7ffffff80101082000004008e00008a00038a (by decide +kernel)
  have good15 : cert.Good 15 := Book.extend good14 0x50a28a40a20840a20800a208ffffffffffffd7bffed7bffed7ffff000000035d75031d74031d74035d750010450000000c00100c00103c0410a3df75fffffffe8fdffe8fdffc07df035d75000000d4079ed4079ed4079e10c002104202000280512d68002042d4c79ed4c79eff7ffd796fe979e0eb340cd3380cd1000000cfb0368d303c400308408108512d6800028000808179e32b79e32b796fe9ff7ffdaebac3cb302cc73024cfb03600000072cf00a20800f20800d20080d20080000000ffffcfffffcfffbfffffbfffffffff51453f514535514537514537ffffff5d24ba5124b04920204920202baa285d75ff5175f55d35f65d35f63fffff0104305d34ff40000c40000cc0030c00000000000000000000000000000051c70051e78a79afcb79afcb28a2cbffbefaaf1c70830820830820c30820030c30030c30c30f3cc30f3cc30f3cffffffffffffff7ffdff7ffdffffff021840021840000000000000000514a0000ffc0005d68037d68037d40000a0c30ffcc30ffe8ffffe8ffffc00c3f00005fc000fdf601cdf601cfca000ffffffffffff000000000000ffffffffffffffffffff7ffdff7ffdffffff000000000000000080000080000000 (by decide +kernel)
  have good16 : cert.Good 16 := Book.extend good15 0xa000008000008000ffffff00f3cf00f3cf00f3cf00f3cf00000086d3d796f7d714d7df55d5df801044000000961414140410554410cf7dff30ffcfff5fbf3c4fbfff4fbeef8c30000000c3f30cc3d34cc3d34c57349b00208f00200808202c00a208d7779bffefbffbffefffefbfefeabb3888672c1873040010cf307cd7355400000000000000000000000000000079e9eb79ef2b79efabffffffaebaf236d59786d3d796c7970000005535de0e0020860010920400100400000000ffebecbefff8fbffeff7ffd36dfbfff1cf1371cf0351c700d3c70ceffbff10000204515700514549716d417145b0db4724db5714d7d7dff7ff5575d7000800341c54240810280820590524000001288aa300a28286829e86809a51618b38efab79efabffefbfaeaaba7baae80820a804205800304010b64933cc3300c003d0c30f00030cc433ccffeffbfffffffbffff37ffffefffff000000300000240010e00000180400cc0180000300035780004000034012cf79ecffef38ff5faffc4f93ff4ab2b69a44000c0004985403b840107461ffffff30ffcf0000000000006dfbffffffff30ffcffbffefffffff6dfbff080020c70010960410100400100400 (by decide +kernel)
  have good17 : cert.Good 17 := Book.extend good16 0x5c208040200040200003a208ffffff5fffff73ffff73ffff03ffff0000005f0c30730c30730c30030c300030c00000000c00000c0000fc0c300f7dfffffffffcc7bffcc7bffc0fbeaf8e30000000c2db4cc2db4cc3534d15201309009300000001203c002808d7779fffd79fffff7ffde7bf7dedab3c8cf33c2cf3000000cf387c4f327c4804ac04242c01203c00000000822079edeffdef6ffde7bfffff7fbebaf6cf323ccf30bccf387c000000b3cf090c00000c0000000000000000000000ffffc0ffffc0ffff43ffff43fffffff3cf3ff3cf3ff3cfbcf3cfbcffffff5d24ba5d24ba492028492028ebaa28ffffffffffffffffffffffffffffff0f0c30ff3cf0c00000c00000c3030c000005ac000584001484001414000051658ffde78ffde7bffde7bf3caaaaffbef0031c70031840031840c35d75030c30030c30c30f3cc30f3cc30f3cffffffffffffffff7fffff7fffffff0000000000000000000000000000000c00005c000070c00070c0000000000f7dc0ffdf40fcc783fcc783fc0db6febac0ae18408f38408f3840fffd75ffffffffffff000000000000ffffffffffffffffffffff7fffff7fffffff000000000000000080000080000000 (by decide +kernel)
  have good18 : cert.Good 18 := Book.extend good17 0x2000202800230c000308008308fef7ff03ffff03ffff03fffb03ffff000000035d74975d75575d75575d752400410800001400001410101410106c73cf9fffdf3fecf33ffcb33ebcb3ffa282400000ebf34d6bfb696bfb6957249a14008240000a082000482208d7779ed5f79e7bdd7f79e6ab79e6abdc87dfee0fdf0400807fe87b77e87b48202801200801283c000004028e007ffffffdf7befdeeffbffd75febfff861fd4861fd58616d400000051453f0608b0002088900608502608402208a6dbb5b3fffdbfdf6ff3ff7fef7ffffae70a51c70291e78051c780ebd9e71404920455d600514549716941716db6d7d704d7d794d7d75df7fb5575ff0000000400410000000e0800040000063296841014ac0055280821780d2106739e95f79ebdefff79efab78afabd62019410000031828000800054a00c0030cc30f3c030c3033cc3333cc33f4d38ff3fffe3fdc7333fc733ffcf300000130002004008a0000120e06106c0fc000078003e6c003f00002b03f6f7ff5fdf7bdffeeeffff6bffeb6bfe40080000081001104023100017100fef7ff9fffdf000000000000eb59e7ffffff9fffdf7bdd7fbffd75ef7fff080861482008940490140490160410 (by decide +kernel)
  have good19 : cert.Good 19 := Book.extend good18 0x8000054208808200008200028a0009fffdffcf3cfdca3cfd8b3cff8b2cb000000fc8aaafe8492fda69afde79e00002100002020051424051404051403fdfffef7fffc0fbffc0ffffc0ffe4b5f75000000d7f7ced5679ed5e79f94208a00201200000000a020014000d5f79ed7f79efddfff79a9eb79e8ebde0fdefc0bff000000fda23bfda31f4920088c002045a208000000d08200fdf5bffffffe7fbbbbfeffffffdefe861fd4861bd58611d400000051451ba40080000000000000008000000000afdff4f6ffcdfefefbfffedbffffffd1e70bf9c72273c40071c400ffffff1455d71400921404825d24ba5d249a94d7d7b4d3d73685d77db5ff5d34db0000403604d10058008c4a300c403484101486929e06909200a28a51e68a85f59ed6f79e7efebb79eeeb79eeea852008000000c0f20800c20000c200c30f3cc0030cc0030cf0830ff0830fffdffff7fffeffbfffffbfffffdfff002020000000004000006000802000000580fc0bc0dc0180d80000f8001a01f5b4ffffcdfc0bbbfc09dbfc08fe000080a60441040c04800c005005249fffdffef7ff000000000000fffffffffffffef7fffddffffeffffffffff680000090020030000000000800000 (by decide +kernel)
  have good20 : cert.Good 20 := Book.extend good19 0x15061416021416021ffffffffffffa3df75e7fff5c77ff500000003fefb03de7103fffd037ffd00000000000054008a51200a51200afffffffffffff68f9ef7bfded73fde03fefb000000f40b8efc0ffedc0ffe5d74bb5d74bb0000004c15fcce1fc8ffffbfffffbfffffffffffffffffeb1404d21404d200000049202849203c100802100802492028000000208000fbfa2ffbfa2ffbea3fffffffefbfc0eff4fdeff4fdfbe03f000000efbffc054080054080000000000500000000effaedeffaedfffaffffffffffffffb28f3fb28f3fa28f14a28a3cffffff1404921404920000004920284920285d74fb5d74fb5d70eb5d75ffffffff00000000000010400310400300000082b28e82b28ea28a1420aac0412fc0ebfaafebfaaff3ea9ef7ffdec7bfca0008c20008c25d70eb10400330c03f23cc3123cc31f3cf3fc30f3ccf3ffcffffffffffffffffffffffffffffff000000000000000000000000000000fc002dfc002da28014e7b03cc73000fffa2dfffa2dfe8a3fffbfffff3fc01541001541005d75eb51650b71e003ffffffffffff000000000000ffffffffffffffffffffffffffffffffffff000000000000000000000000000000 (by decide +kernel)
  have good21 : cert.Good 21 := Book.extend good20 0xe80000ebfbefebfa28a2f200a2f200fffffffffbeffffffff6fffff6ffff0000000359e7035df7027dff027dff00000000000000000008000008000003ff7d000000fc079efc0fdefc0fde2851c72bfdf717fcf31774b31774b3170000140000000000000800000800d755d7d7fffffffffffffffffffffffcaffffc0efb000000ffb03fffb03f882a14892a34852814028000534800ed7f7fedbffcfdbfbfffffffffcfde8615d4841fd48417d4ffffff51453f608528628d28528520534800028000fadffdfaef3ffeeffeffcfdeffffff51451750453f50451f51453fffffff0051450000001404921404921404921455d71455d71455d75d75ff5d75ff00000000000000000000000000000000a2490008e3280082ae38deae38ded4f75dd4fffffcf79effffdeffffdefca28afcaa2800a041028821028821c30d34c30a28c30f3cf28f3ff28f3feb5df7ebaf3cffafffffcfffffcfff2b08202b5df7035820037800037800000555fc0ffffc079ef4001ef4001e035f7dfffffffc0fbefc0fdefc0fde000514000000d40514500000500000ffffff000000000000ffffffffffffffffff000000ffffffffffffffffff000000000000000000000000000000 (by decide +kernel)
  have good22 : cert.Good 22 := Book.extend good21 0x28a0080e30f80e30f00a30cfdf7ff5fefbf83ffff83ffff03ffff00000003cf3517fffd17fffd17ffff0000050000001c60131c60133ca000a0d345ffffff3eec933eec933ca4920c71c50000005415de5415ded75fff105c121000020000005504ae440480d65fdef69fde7ffdff7de6affde4bffcafdff40fde0000007ff87ffff87f4301684000085504ae0000009000127bf96bfbfa6b7de6af7ffdfffebfd2fff2affbf02b7ff87f000000ffffe1a08200000000024a00024a00000000ffffffffffffffffffffffffffffff51453f51453f514531514531ffffff0051450000001404921404921404925d75ff5d65bf5d75ff5d75ffffffff0000005d65bf000000000000000000021840a29a4004a28c04a28cd4a79e53df40f3ffca7def8f7def8ffca79effaeba5d65bf831a60831a60035861f0c30ff3cf3f33cc3333cc333ffcf3fcf3cfffffff3ffcf33ffcf33ffcf3000000000000000000000000000000a0003f5c003f82e03182e03100a000a2597ffe9a7ffee6bffee6bffca492a0517a5c003f5645ae5645aed4079efdf7ffffffff000000000000ffffffffffffffffff7ffdff7ffdffffffff000000000000000200000200000000 (by decide +kernel)
  have good23 : cert.Good 23 := Book.extend good22 0x168a0200820041aa28402000fff7be7fffff5fbffed7bfeef7ffef000000037ff5039f7403bde6037fed1009450000001404920c00301c0012b3dff7fff7fff68f9ffe8fbfdc07be035df7000000f4479ff56f9fd427be01500011f00200000050078a000780d5579ed7f79effffff79efab79e7ab3c04b23c04f3000000cf302ccf302c50000a44000859202a00000060800059786bdffa2bf9e22b79ffffeebfd0eff6b8fff4fbfbe82b860000efbfe8a28200300800020800d20000000000ffffefffffefffbfffffbfffffffff51453f51453f51453f51451fffffef1404921404920000004920284920285d75ff5d75ff5d35fe5d35feffffff0000715c017f40010c40001cc00014001082863280a0820120a8834027a851d782d7f78af1af8b79afab48a7aad2a30c40010c5f7dfe00404030c843034c3013cc33f3cf3fc30f2ccf3fecdf7fffdfffffffffffffffffffffff020841000840000000860010000014b0002f7c002f5e803fd6801ff40000b1586ffffa2ffe823ffe8fbffc079090002e5c002d5e403e596024f82000fff7befff7ff000000000000ffffeffffffffff7ffffffff79ffffffffff200041200800000000000010040010 (by decide +kernel)
  have good24 : cert.Good 24 := Book.extend good23 0x140082c000004c20084c2008fff3cffcf3cffcf3cffcf3cffcf2cf000800fcfbaefcf3cffcf3dffef3df28004000000000a00006b01006b0107c53cffff3df3fecf33ffcb33fbcb3fff7ce000400fffdf33ffff33ffcfb160482000000000000000300000108d7579ed7f79effffff79efab79efabc0a30cc00b2c00000030c05332c0531100128d000045032c000000500b007bff7edfffbeffefffbfffe7ffbfffcf3ffde63ffdcf3fdc000010f3c73f060880200000800000020308000008effbfcf7fbbeffffffbffffffffffff3c303d9c741f1c700f1c700ffffff49716c40712c5d75df1455d7b6d6d7ebf36dc0f36dfdf7dfb4d7d7b6d6d7000821280061c1041004041006041002129e86b29eaeaaff28aaab79afab43539ed7f39effefff39efab79afab830092000400c0b30c00a30840e308c0030cc0030c00000030c00330c003fcf3ced7ffbe3ffcf33ffcf33ffcf30000000000000000000001000000007c0f40fc0f80ffefc0fff000ffb03f7f5f7cffffbeffefffffffbfffbfbfbc0040ad0000051020061010145800fff3cffff3df000000000000fffffffffffffff3dfffffffbfffe7ffffff000800000400000000420008020010 (by decide +kernel)
  have good25 : cert.Good 25 := Book.extend good24 0xffffffffffffffffffffffffffffff00000003ffff035fff035fff035fff00000000000000a00000a00000a0002bfffffffffffcaffffebffffebfffd7ffff000000ff5ffffd4ffffd4fff000000000000000000000000000000fffffffffffffffffffffffffffffffc0ffffc0fff000000fff03ffff03f0000148400148400140000005000007bfffffffffffdeffffffffffebfffcf3ffccf3ffccf3ffcfffffff3cf3f000500500500500500500000000000affffffffffffebffffebffffffffff3cf3ff3cf3ff3cf3ff3cf3fffffff1455d71455d71455d75d75ff5d75ffffffffffffffffffffffffffffffff00000000000000000000000000000028aaeb28aaeb280aebae1affae1aff2bfffffffffffcaffffebffffebfffd4000000000003f00001e00001e000c30f3cc30f3cc30f3cf3cf3ff3cf3fffffffffffffffffffffffffffffff000000000000000000000000000000280ffffc0ffffcaffffeb03ffeb03f2bfffffffffffcaffffebffffebfffd40514d40514d75514514000514000ffffffffffff000000ffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000 (by decide +kernel)
  have good26 : cert.Good 26 := Book.extend good25 0x3faaa03f20802aa8002aa8000000003ffff03f7df03ffff03ffff030082fc53cfc053cf08f2cf08f2cf00ff3c0000003c0820f00000f0000000ffff0000003c0cf3fc0f9ffc0f9ffc53cf0000821408e33c28933c28931705d7170000c304105c0d005c0d0017a7df3fafffebafff7ffd7f7ffd7fe80b6dfc0f7d000000b7d23fb7d23f080000492828012000020000028a0079e5e9796ce879642b5f3fffa68ac84925e8492de84925e85f7fffa28a1f200000a28a20028000028a00020000aeba57ae9a33ae9ad0a68ac85f3fffa28a17a28a37a28a17a28a1f5f7fff0051450051451451c71450d71450d70051451455551455d71555ff1555ff0051453c000014010414000014000000028a00028a000aeb28aa8b28aa8b00a2cb28aaeb28aaeb2eba9f2eba9f280820000041000000801060801060000f3c030f3c030410f3cf3ff3cf3f3cff7d3f5f3c3f5cf3f7cffff7cfffff00c3ff0a69c300000e9a000e9a0003a5d703acf3000410000d48000d4803a5d7ffacf3fc0410fc0d48fc0d48280f3c000208000e38000720000720000000000000ebafff5f3fff5f3fffffffff000000ebafff5f3fff5f3fff000000000000000000f08000f08000 (by decide +kernel)
  have good27 : cert.Good 27 := Book.extend good26 0x8f0000028003020000000200000003bfff03feff03feff03ffff41044140f2cf4073cf4473cf0473cf014572014d10500504562514cb2000035d7703ffdfd68f96d6af96dfa79e238c32200020e10b24c11bfcc817fc5f75be5d550cdd0000590008f88500df7fffdf57dfdfffdffdec2bfded3f3c8cf33c24f3200020cd30e8cf32fc4124094000034820084100002408206ff57f6ff83fffec3b57ffdfffbfe07ff8be7ff4fcffe03b880020fbbfdc000000000000000000000000000000aebaffaebaf7aebafcaebafcffffffb2cf37b38e37b38e30f38e38ddf7ff1404921414d700504549706d49716d5d24ba5d35ff49706d4970fdebfffd10040010000000401140400100000008086108a2cb00228a84228a84229e0e18770eb2df86aa9a84aa8adda79eaca2faac003028306d2d306deb786123cc3223cc30f3cf37c30f34cb3ffcefffffeffffffffff7fffff7ffffff000400000000002008400000000000000037fc0037fe8030fea038ffa00003757fff5837fe8c3cfeac3cffad20a0e33a01a20b4132df0132d70072c3ffffff03ffdf000000000000ddf7ffffffff03ffdfdfffdf57ffdfffffff010000a00030380420300400eb0820 (by decide +kernel)
  have good28 : cert.Good 28 := Book.extend good27 0x8000008a08008a0000010800000003ffff02ffff03ffff03ffff432ca240d3c7c9f3c3c8f34b88f14bfc514dfc0000150000140000360000fc71cffeffff1f04d21f04d23e0cd303ffff000000fc33ccfc30ccfcffd75044a2500514100c00490c40880040f65cfff70f9696fdf7cfff6ffff27fe08befe00b14200200bef0bfbffcb74b2c3a492028c90128c00000e80200fffcffffefabffff3fcffcfffeffc0fff03fffe02bfff0ff000000feffd3000000000000000000000000000000aebaffaebafeaebafeaebaeeffffffe38e27e2cf07e3cf1be2cb0b9ffdff0051450051451451c11451c11455d34971ef49717d5d71ed1c71edbffff70151c50041015441051c412d14010000208a00828208a2c208a24a28a84ba638ffa6aa8a8eb2de8eb2cefeffdf41002040317c40322c0030fc83ffe4f0c00ff3cf3732cc3303cc333ffcf3fcf0cffffff73ffcf30ffcf33ffcf3000c20002008000000c00000800000fe502703000603001a030f4a020240fe5cffff0fbeff0f3eff0f6efe024019e21841a53c4084244984fc890dec000000feffff96fdf70000009ffdfffffffffeffff96fdf7cffcffffffff4104a2180000780308200200600200 (by decide +kernel)
  have good29 : cert.Good 29 := Book.extend good28 0xeb000000a208c0a30c80a3cc80a3ccfff7df00f3cfd4f3cf90f3cf90f3cf00000000f3cf00fbef00f3cf00f3cfe8f3cfffae383fac303ba8303ba830e8f3cfffffff3facb23facb23facb200ffff0000003c0c307c0c307c0c30e80000d40104000000040000040000fcf7dfd4a5963cf7df7dfb3f7dfb3fe803cfd4030c0008203cf0ff3cf0ff8930200880a84c80a8000000f02302f9f83b79ffbf7df8bf7d77f7ffffcaf9f13b79707f7d707f008000ffdfc162c800202a02b02a02f02302000000eefee0aefffebeffe2ffffca7d77f7eefec4aedfc1bedfc1ffdfc1008000005145005145145555145555145555ebfbeffffb6dffff7dbeff7dbeff7d030820005145c051458d574d8d574d00a28a00a28a28aaaa28aaaa28aaaae8f6db00f79e3cffbe7dffbe7dffbefcfffffc530cd75820925040925040fcf3cffc51c73c50c33cd0c33cd0c3fcf3cffffdf73ffcf33ffcf33ffcf3000000000000000000000000000000e8f00000a000d7a00093ab0093ab00e8f820fcafbeffa8a2ffab0affab0afcfc30fc5186fc528afd77eafd77eafff7dfffffff3cf7df000000000000ffffffffffff3cf7df7d77f77d77f703082000aa28c3aa28820a00820a00 (by decide +kernel)
  have good30 : cert.Good 30 := Book.extend good29 0x30a28830a288fca2800ca28affffff78f3cf78f3cffcf3cfacf3cf00000000eecb00eecb03ffff02baff000100002008fc04d0680820380813237d75fc75dfffa7d6fe8dfefe8dff033d70008a20fc134ce82b6cfd6b6d000400fc04d0002008960010c6002cdc879effa7d6fc75dfff7a3bff7a3fcc078cfc134c008a20b6d093fed597efbfe8ffab28ffab28a28a00fe8a00ffffffffebffffebffffffffffbecfcf303ccf343ccf343c000000f3cf30208a00300802300802ff8e0a000000efbac0ffdffaffdffaffffcafd75ffefbafcffffc5ffffc5ffffc5028a00492028496069496069005145a29a45efbfe8ffea69ffea69a2db45fe9a450000c00040410040410051450c104586101486a29e86a29e00a28a51a68acf3014ffe7deffe7defffffaffbeffdf7feb485068485068005140a05145cf3ffccc13c4cc13c4fc71cff0410fffffffffdff7ffdff7ff7dffff7dff0000000000000000000000000000002080007ba0007ba000fe8a00ae8a00208fc0ffabfaffabfafe8a0afe8a0f30cfc3fc54d2fc54d2fd75fafd75fffffffffc75dffc75df000000000000fffffffc75dffc75dffffffffd75ff00000002aa2802aa28028a00000000 (by decide +kernel)
  have good31 : cert.Good 31 := Book.extend good30 0xa2080ca30e02b28a00ba8cfdf7df7bffffdfffff93ffff83ffff00000003befa03bfff03bffb33ffff20c3c70082003c0c533a3c7318307120d3c7ffdff73cacd33ebcf31cb4f300cfc70020003c0f53fc0eff1c00fd000000dc0400000000040000340000ffefffdca79eff5ffffd6d7fff637fec1bffdc070c000000bc4037ff4c37ef2838ffbfeacfb3ac808100e3cb06ffe83bfffffffff3affffff7effbcecf3038cf303ccf302c000000e3cf0003e800200800fc8200f28e00000000efffe0ef9bcaffbfc0febec87f7ff7efdfccefbbf4f3bff0febec000800049616d4920285d243a140492b68a90efebffffbe68ffbf7fbe9ff3ffdbf50000200000400001000c31c07c33c4868292861014ae1845280861494161efcff3cfb39effbfcffcaeffcfe3fffdf7df4b5c61d35c71914e75b34d71cc13cccf1ffc033cf03f7cf3334c33fcf3cfffdfff3ffcf33f7cf33f7cf300000000000000800000820000800023e00078a000dca00092bd4080b34023e820fcafcafca380febd48fcb34e10f400fc4c413c43047f7fc47c3dc4fdf7dfffdff7ff5fff000000000000ffffffffdff7ff5ffffffff77f7ff7030800000000c08000808208000008 (by decide +kernel)
  have good32 : cert.Good 32 := Book.extend good31 0xc3000003a20803a208008200008200ffffff2bffff2bffffafffffafffff00000003ffff03ffff03ffff03ffffc3030cc3a000ff0d34300200300200c3ff7dfffdf7ffafbef4bf9ef4bf9e03ff7d000000fc0f3cf40f1cf40f1cc30c30ff0d34c3a000c08000c08000ff0fbeffafbefffdf7fbe2ebfbe2ebfc0fbefc0f3c000000fbc023fbc023cf35e84e95e84e95e8000000fffffffff5eb7ff7eb7ff7ebff7dffffffffcf30284f30284f3028000000f3cf00f3ca17b16a17b16a17ffffff000000fffad7bffadfbffadfffffffff7dfff3ca00b3ca00b3ca00f3cf00000000ebaa28ebaa28ebaa28a28a00a28a00ffffffffff7dffff7dffdf75ffdf750000c30000410000410c30f50c30f5d75000175000175000514500514500fffa283ffaaa3ffaaaf3ef8af3ef8affffffeb5d75eb5d75a34d35a34d35c30f3cc30f3cc30f3cf3cf3ff3cf3fffffffffffffffffffffffffffffffc30a28c30820c30820008200008200c300002ba0002ba000acb2c0acb2c0c305d7ffa7dfffa7dffcb2fffcb2ffc305d7ff0555ff0555fc30f5fc30f5fffffffffdf7fffdf7000000000000fffffffffdf7fffdf7ff7dffff7dff00000000a00000a000000000000000 (by decide +kernel)
  have good33 : cert.Good 33 := Book.extend good32 0x14000020000000000002800000003ffff03aebf03aebe03fffffedfedffacbab7fffafffffab7aeb8fcdb45fc55c5340154b405d7140000fdfb7fffffff7da7deb52ffffd2fbf01ffff0000007c035cfe8b7dfedfff157fd71575d25c0000fd74a95d2128fffff7fd7fdefffffffff4abdfe13fe80b6dea8b6d000000b6da03b6ded74b74a8492828dd7021485000a00010eb7eaeebfcbfddf02beadfffbaffd0b65157b6d35794d4a31520005fffc7000000000000000000000000000000a28a2fa28a2fa28a3fa28a1fbffffffff23ffffa0afe8a0a228a08ffffff00514500514514003514001416dfd7a2d345a2db45b6dff736dfd716dfd7ffa4bafc0000e9f7ca480140e8000028086128a8ca00a28a86b28a86a29caaba6faabadeacb2caa6baebbeefbfab8882a800bfe0924f8a806f0af068c00304c30f3c030c3033cc3313cc33e14b36e3cf3f53cf3fb3cf3fdbffffe02e2ce00400084100e00100b00000fc002ffc000afda00afd2008fd2000fffeaffd7caffda03ffd249ffd211049700003f83d032835028eb702def0ffffffffffff000000000000bfffffffffffffffffffffffeadfffbfffff0000004804805c0000000000000000 (by decide +kernel)
  have good34 : cert.Good 34 := Book.extend good33 0x3aebf03a02803aa28d7fa00a3ffffa3aebf5fafff17aebfd7ffff4800004baffa03aeba03feba03aeba00000000000000000000000000000003ffff000000fc0ffffc0ffffc0fff032cba000000e80b6de80b6de80b2c0001540004810004805d21e8d414805da7de5ffffbebffedfff1ffffb4fb48035c480b7b000012b6de17f7ba3b4970214921445d2ea8005492d4403a5df22b5ffffefffea9ebffffffea7b14d4a316d03eb6d157000000dfeec0000000000a00000000028000000000a28a35a28a05a28a3aa28a3efc5fffa3ae8aa00a05e80b7fea8e17fc5b6d00517500003a140492140492d7aebab6dff7b40ebfb40fd7ffaebfdfffff5da68a5c5140e85145e8514528004100208a00a28a28aaeb28aaeb28aaaa0cb2ca0ebaffaebaebaebafffffafb028a3f008000008001000005000145030c30030c30c30f3cc30f3cc30f3c53cf3f53cf3af3cf3df3cf3fffaf7f00000002000002000000000000000001a000a3f0055c003a1401d6d404c001a235ffffc5fc0ebafc01fefc04fb032835012eba5c0ea85c0fe8d40b2ca3ffff000000ebffed000000fc5b6dffffff000000ebffedebfffffc5fff00514000000001249203a49203a492 (by decide +kernel)
  have good35 : cert.Good 35 := Book.extend good34 0x28e92028ea803a02801217affffff83bfff03ffff03aebf03ffff00000003beba03ffff03aebb4bffff0203d5000000d405c437b4934805bf6b7ffdffffffd7affeffbffffe8fbf032eb8000000c00b6ce80b6de80b2d0004001400001400004800005c0000fc0fffdfaffffffb45fffebffffeadffabffec4b6d000028b6d157b7f16dddfd6a4d3fe8297a3b000492fffa40fdfd6b7ffffb7bfebbfffffffffa52b4d007b6d01736d0130000005d74c0200820a28000ea8a00a00a2ca00000fffbe0ffffe8fffb7abfbefefff16ddff7df5d75d75d71457d35c0000e8096829204100000514520000101716d96d7d71415d71455d77d24bf5d75ff680000fbefff03a000dffb6c028000843288061010021870280861794821fd7be95ffffb53fbfabfbefffffaaffffbedb15165fd55701cfc554a5c1533cc3330c003f0c30fc0030ccc334cffffffffffffffff7fffffffffff7d03a00000200800208a03028200828268000083a00003a00003be80028e80680d60ffafe8ffaebaffbebefe8e9233ec20b6c000fecb00e84b6cfd316cfffffffffffffffb45000000000000fffffffffffffffb45fffffffff16d0000000000000004a8000000000012 (by decide +kernel)
  have good36 : cert.Good 36 := Book.extend good35 0xbc08002004a0ee24144e2402000000ff5d7cff7df7ff7d7fffff7b7d04bb035df7035d71035c75035c71680041bc00410020000410100490106873c7bcf3df1cecf315dcb33594b3fea796400400e8fbe3effffb6ff4fb142596002082000000402080402080d7779ed7f79efefdd779ebab79ebabfc86fbfc07ff0100206be47b6be47b51042a1100024001a84020000a2a0a79ff6ffbff7fffebfff7fde3bfbfffcd3bfccf37fccf33fc080008f3cf27040090870880a20a00aa2a08402000effbfcaffbdcfeffefbffffff7f7e7f3cf02f3cf02f2cf00f3cf00bdd3ef1404921455d600514149706d4970695d25be5d75fe4971ef4d75ffeffffb010000020000020c14000d0000050400328682101c8e28f700282b31a72b41738683f39edeefff11efab31a7abd70418c30400c2330c40230842eb08c00208c30f3c030c3023cc3323cc33fcf3cfffffff3ffcf33ffcf33ffcf3200000200000140000500000500000680b40fc0740fce3c0fdd000fd90276b7f7cffff5cfcebeffddbbffd9bbf800040030860031c30021c10025c10ffffffbcf3df000000000000b5d3e7ffffffbcf3dffefdd7f7fde3f7f7e7000000570c20030c30020c10020c14 (by decide +kernel)
  have good37 : cert.Good 37 := Book.extend good36 0x28134cc0f208d0f2cbd0f0cb000000ffffffc3fffff2fffff2ffffff8d34035c75035d35075d75075d740072cb0000007c0020c80028c8000803fbefffffff7c0fbffc0dbffc079fff5c710000005707dcc7451ec70f1c0008202814500000000400000400001c7cf33cbcd3fffdf74f373ccf3a3ceef36d9cfed3000200fbfffef93ffe49002c450128812008004002e2c0096fbefefffbefff7f3fff7ffffffadf4f36fccf33eccf37fc000000f3cf1fa38a00a20a00c38a20e28a20000002ffffdbbfbffefffffefffff7fffdfff3cf00b3cf01f3cf01f3cf00fffdff0050410050451455950455570455544d70695d75ff5d75fd4d757fefff7d561d500050c514508191f0c911f0c00e10758ebacf86b29e02b29ed1f29e5fffffbfbfcfffffbf7fffbffff29fc0020883443003002022c86022cd60030820030c30430f3cc20d3cc20f3c2fb8e23ffcf37f7fffcf3dfccf3ffc9056d3008000b4828a200200c000080076c0fcb3c0c00700f00700f00a1f007edbfcbbfefc0f3efc0737fc0a1f038924271cf0800800800800000520000000fffffffffdf7000000fffdfffffffffffffffffdf7ff7ffffffdff030820400000010208000000000200 (by decide +kernel)
  have good38 : cert.Good 38 := Book.extend good37 0x800000f1861ca082042180042180ffdfffd4f3cfdcf3cf74f3cff4f3cf000000fe9ef2ff7ac3ffdfefff55af002200000000bcacb20400100408102b7f75000000bfeff7d616fed61efed39d3febf7be940396f5eb9ff5e38f0000200008000300008a00240a0020fc0fbff40edbfffffffff03f7ff03bc787dcdbf3ae00000079efabf9e7ab412000102008440008000000508a00fbbd3ffdbfff7feffffffbffffbf3bcf37fccd3bfc4f3cfc000000f38f3b831a20e08a00810300a08204000000effffcfaefa7ffffebffffeffffffff3cf03f2cf00f3cf00f3cf00fffbff0415951000821400925d20ba5d20aa4d75fd5930ea5d74fb5d75ffffffbf0050018457450004100161f00125708232148492962e2af70082ea510deaeb7f35f4ffdf7fefffd7f7fe57bffac37228defb6dc0100800c345a0cb45c30f3cc00208800304f0c20ff0c20fffbffffbaebbbffff7fffefffffe3f20400012c9830200000201a00000e0280500d40bc0dfecc0761000f6103b280d3cfc0fe7ffefebfe102ffe103b000800a00610841704a00000500014ffdfff000000ffffff000000fffbffffffff000000fffffffffbffffffff010000000000010000000400000400 (by decide +kernel)
  have good39 : cert.Good 39 := Book.extend good38 0x48200840230c5ca08208608228a282fffdfb70f3cfdcf3cfe8f3cf78f3cf000000ff9ebaff5b7beaf9c77b7fcf020204000000f68c96cb6830492430d7ff77000000f7cf9fffffffdff7ff034c35861f1cd4079ed4079ef4079e0410100400100f0000040048870c403e1cb33dfcf3ffffcfcf3878cf3c7cfffff36fff790000003bfefa29befe49202800000000208800000000800079eb2b79eaeb79eeabffffffaebaf17be4fb6fb43bfff17f000000efbfcce08a00a09a08000200f08200000000febfdebfff3ffffff3ffffedcffffff3cf21b3cf00f3cf08f3cf00ffffff49602d4920285d24ba140492b68e925d75ff4d34385d75fb1d75ffbfffff00410130c3c700000011411f40000128aa23288aeb200a0b2ab8f30832ff78af2339efeb71ef8bfffffb8eb2ff21c30032c3cb000000e0c34d00004133cc33208003f0c30fc0030ccc33cc3ffcf33ffc33ffffffcf3ffccf3ffc020000124003800000000000000000d6100071f000dfc000ebf8407bfc40d61b1efdfaffffceb3fff86dfffc71841c10a69f140e030015078ec4038efffdfb000000ffffcf000000cfffffffffff000000ffffcfffffffcfffff400000000000010000000000030c00 (by decide +kernel)
  have good40 : cert.Good 40 := Book.extend good39 0x40400003eebaab8218280208292408feffffe7fefeffffff3fbeff3fffff000000e4f3cffcf3cf3cb2cb7cf3cf0140040000002000002810000804084bfffd000000fd2ffeffbffffe8fff870eb08a2abcea1b4cc00b6de94b2d404500100000150400510000d00400fd67fadf9fbebfff657fb8bffbfeab3ff8f30fd8b20000108e7df4cf3ffc514430410120c3630c000000c1820079e7fbfff7fefbeffffffbffefbaf332c813b6d817b2c0170000004d31cc0000200882a880220880000c000200aebaefaa8abdaeba7baebafffff76fbffed0aa8a807ef9c4ffbbc0fff9ef1451d70450d61455d71c34f35d75ffb6dfd7b6ded636ddd7ffbeff5d75ff000000008400000100c0430c000200000290861014aa085400086169082128a2f88ebabeaaaafe2ebaffebbaebaea82f082028001121801044065d5433cc3330c002f0c30fc0030ccc33ccfffffbfbcfbeffff7fffbfffffffff000004e4900440200a000200808200496000e79000fd20003fb8803e8e804967efff97fdfd2ffbffb8bffe8eb3228c2018eaaa848208c0034cd0334cfeffff000000bfff65000000fff16fffffff000000bfff65fffbfffff76f404100000028112498110000000410 (by decide +kernel)
  have good41 : cert.Good 41 := Book.extend good40 0x3ffff03fefb03ffff03ffffff5baeff57dfd75df7bb4fe5bb4fe53ffefb3ff000fcafffec07c0ec07c03fffff3ff7dffcaffffe07defe07de03aefb000000e80fffec07ccec07ccfffd75fca861fff208d69800d69800fffffffcaffffffffffffe3ffffe3ffc0f7dff5fff000000f7f037f7f0377a6a2e7a3020982200a00004b9c43ffffbbffff83ffff23fb9fdffffffff7ff47f7de52bfde42f440000febbc0ad9ba8adc800648008b9c43fa00004ffffeeffffe0ffffc8ffffffb9fdffbfffd1bebad4febbd0febbc04400001404511455d70054d34565e54565e5ffae79ffffffebfefbe7ffe5e7ffe51404511400000000004431c04431c028aaeb280aeb2808e3ae12d4ae12d43fffff3caaebfcabeffeb3defeb3defff28afca28afff9e7282200282200c30f3cc3071cc30f3cf3cf2ff3cf2ffffffffffffffffffffffffffffffffff104fff7dffff0001208001208003ff000fca000fca000fe0e00fe0e00fffbaefca820fff208fffe3ffffe3fc0aa2800a2cbc3f92401f5ff01f5ffffffff3ff7dfffffff000000000000ffffffffffffffffffb9fdffb9fdff030000c00820280208a20204a20204 (by decide +kernel)
  have good42 : cert.Good 42 := Book.extend good41 0x800000002020000000003ffbe03feff03fffb03fffb3fdbfb3ff7fdf7fdf5bfdfffedfdffeb0ffbe80800c007dcfff7ffec070fff5fffffffdfd407defff7fffe079f030ffb000000c007dcfc0fefec070feb0cfbe80861c00008ce5014ee1f44ff5efffc8dffd7fdffef763fffff7fe80a6de8096d000200a6503fb7f0bffb6e6cfb3b60d93208e60000b2c200fffffdfffb7ffff63ffffdfbf7ffc4fff03dfff4bfffe82b000000f7baf0a49b10a48a10268008b3ac00400000ffff56ffffb0ffffc8f7efc459fdfbffff69fffe82fffff7f6abc0a4020049216949712c4974fd1455c3a6df43ebab69ebfb2cebfefdb6dfeba7ff6b48014148400000440014d1c005300086129e86b29c86a0c02882eb79a08bff5ffffffeffd7e7cafeb3ffffb29fff5386fc810cd7f5c038b22b19e00b33cc3133c433f3cf3fc30f3cc53ffcfffe7dfffdbfffffffe76ffff7fffffff004fff10dfc0000004800120dc0ff5000fc8000fc0000fff600fe0f40ff5fd6fc8b70fff608fff604ffff44c00c1022b79043dd0010bdf8017df8ffffffffffdfd7fdff000000000000ffffffffffffd7fdfffffdfb59fdfb210100c00820000208c20204400004 (by decide +kernel)
  have good43 : cert.Good 43 := Book.extend good42 0x1768003452500000000000c7ff7ef037ff5037dff035d7d03dd7d8000108f66b00d6ddf294c79ffdc7f3befc2220000000b1883ffe9002063bbfff7fbffffff6fffdffffffc27ffb8e3c30000003becf10bfcf32830e30808027400000000009eb0200020007e1dff7e0dff000000fff23fdfffbf794d7f5c096d50219abff53ffff07fa616148e1944020000200200d14000fffe3feff97fffbeffbffffffbffd0c61e3c8f3ffcc77fdc400000d7cf1ce7dfefabbffc020008828d32000000ffffffffffffffdf2ff7ffff6fffffafffc0ffbfc0ffffd0febfc0000000b28e12b6ca00a2cb45abea6949706df6cffbbfeebaf3efddebeefbcbfaef1204101448000c11200960495fd26f294d61592fe151658ad6151c86901caffff7ff3ff5ff7dffde1d7dffd57d500808200008000000abe00b2e90004c31cc4f35fc0d1c1035fcf313cc337ffdff6ffdffff9f3ff7ffffdbffff80100490db440260c20a0000000000ba1e00020940036ec003f200002f90fe1e3ffe097ffffeeffff23fffff907637cc00094c00101001e08313c2237ff7effbffff000000bfffff000000ffffffffffff000000bfffff6fffff00000022000000000a600200800000 (by decide +kernel)

  -- Seven inputs, one output.
  have good44 : cert.Good 44 := Book.extend good43 0x10001f20a01f30e02ffce02b2cc00000003ffff03ffff03ffff03f7ff69082001f20a01f30e02ffce02bbcc000000fe1df5fe1cf5fd0031fd4433ff8e7184f28b00f28f80f3cf00fbcaf80e242818005808001c080034002000f1cfa74bf51c0cb31c0cf3340cf200518e720c001c08507c0820b408219fae7187e3ffe3f7feabf7fecbfedf92ef55588400ec8cd3d48e7b78047b23e804200800be1c94860c021000027c0cfb5405f745c3f14df02f6b702f340c51840000040090040002040012ca73ae7bf7efe1e36ffffffdbbfffdd3f79ef60d14b20c00fbce33f944230102000420080021482001025208055966eb79afe979afabebfeedae8a3e698b200020180021082000000208049675dffbdfe7ffdef7dffffdadf7fbe93de8cf2fe84d2fb8140010b28e36000530230914630881c2080d208020eb8acfaffb6aaffbfebecb32fbbffd820200770d80330c80b20c0068802055f1ef8c72eb8c73ef1d71f3fbbffde38a00a3cb95a3cb01b2cb01937fcf10048634c5503440500950644d10610100140040040441104050440011440451450050010455971475d71075de5965ef5d75794d74ff1d5577fbdf73004155004001044493161d5b101552690ceb5d4d61154171d05105861815104000aa0000ae0851ae082180001100a00008a28a4caedb80aeebb0a2fbfffbffa3f3efabfbaf33fbff2bffee00b008438ea24186f300a6dbb2aceb1c50c338b2c338b2c38c60801c2980041804064a82864a008279c25030c0649008c70fb6070e3083ecb33364b3db6fff7bfd7dfbfdff3fdf7fefde7f65b008c5253c0124b801a6b1a3e6b38a012f00802a00816e0082320000058a032020800030815020820004000dea8ff0fc8fd0fc8fd0fc8208fc003f1474cfff7febff7fafff7df3fffff661adc0dc2ec8cc2f88dc0000f8823effffff009000001080d7ffcd0040000000000080800000803c0120688030000000ffcff55fcff1340100b7bfffffffffa76bffe5e3ffc3fedd933fcd200800af4bf5ffcbf1140000ffbffd (by decide +kernel)
  have good45 : cert.Good 45 := Book.extend good44 0x846864086348000242600218a7fabf035d74035974015840035d75400100014b6e014540000060008012a6dabffeaebafeabfaddba8afdfefb400140831f7e539e7c01494201cc77001541800022120420014010200112df597f5d75ded776dfdfb7ffdff6de8413c52000021205402104100540335ff9faddf5fcedfebfdaaffdebfefbfc028a000a000371412bb8610bf06110003e0164120565c29592e0000180bc0fff8c0ff40000006b601efb603b10003e7c0490000000492409cc2000e7fa83d3e16effffff30cfe331cfe16c18f15c18fa00100043ac7d87b07080c24e688c043c8000010800a41a54461570ce1a3c461574000000d1c51e2618f1da0854860a3800000081443539e68925f4873bebfffffffd6e3be16608b17e503e7ed824000000c5c1610140025000405080650001402a2044fdf78dafffef7df5a75bf5fdd5d9bf014040008040508025000142000204ffeffdadffbfab7f0affea3d85dbfbaeb2b2eebad0acb2980ab0c2cbffeb4004024004484000418a406008d04150000044110c40100402000040900c4c00b04c10b840122c43220cc3b028e4d7f7eecef874c5f25df4da9de5f31c0cf81c1c7000920400c004c30034a00206820001800051a800612814402618880200044208200008003148212e08792e1874061004020014f741107fedf38ffffe7fffff5befffcbeffba892f4fe1830a81834320414e605310739b00c22e0cc268cc833c8c00302080140201a2100140002041506101e80030c830f34030d70214802314c33f7fbfdefefffffeabffffffbfdfef388824c831554031c34334d76334c23800008f8002bfe800a58123dac000084008504000402022d841600514021dc0540000a0003756903f20003f01edff7f8fbeebbffffc27bbdfdafffff5c07c8000a0051f74c23e20003f03f0141408000000400800000824016080151400080200400d000108054125ca7fbff7ffffe040080000080f5dbbffffebfdd75defbff7fffff7dc1d9eba7fbff5ffdd4000000000002c15bb9 (by decide +kernel)
  have good46 : cert.Good 46 := Book.extend good45 0x800921000218000410005015004400dffdbb03fa1903b45803df7703fed08009650002180004104873dd00440157f4dbef088bd49282fff3fbff685a200240030d50c30d105b5df9070d7e00d70000000052090020402181c414ab7d75000000dcf7ff9597fe772f9f00550100000071051a020d200114d4ab22baffffffaafae103da416bf869035d75000000d70f9e960f9e5417de2b54b0c403f24090000333022c0000fc03293cf4fe00000079fc258ff7a47ca02e2f08f30000000130648f0c4150879f51030cefffff30442f69dfcdd4a30ad70f9f40000079e06129e862f3658f200006c0f41d8110240384095bf00ed9300779002cca6bfda9dd405f703ec4008644008eb48026f5a482288fe4b1ffeb79ecef26cf538e5b7f58e53a78002334028a348002fc32c2001480083000a23a005d2088022310d3ca3ff1c72ef3cb0fa2cf37fddcef000100000000b20a00000000080008ffe87ff7cfff5dc1ff82ff77ffdcffd7de80f9f700e3eb00fbef88f7fff74021cc5c0412180060494139aa007088014494f413ba12684912700810301451451404921c04f25d24b21d27b2d7fb4dfdf693f79e92ffefb7bdfcf23c701b180081ae14f2157ac3b7148203d88053ff1dc3e512a3c724c6e4905000a680000230020e00002e8f134a2824a1280060080063481064b618052b722b79f7ee79ebe100ffedaefcef282f7d9006629a046ff45a53ec0b3fb0d093b1381371251c438420091cd2ac041462c50042c10d009812220021e30f3820000cc0030cb8c31d50c30cdfef7e55cffffdcfffb3f76f6ddf7deb2ba8e1f26c89e261f0db4d62cb0d5770376d002f34020fdc63fffcc000008008810081ea00e0220000011c40a8000801f001e1f100019c00032780a88ff77cfffe1cfcffdddc37ffefffff711244f09c4df3f059ffd932e380880240ff0fff00000021080000200888020000f0000010002488000a0010dfffbb000000000000fa7bfdf5dce7fffdffff0fffefffffceeffff7dcff7ffcfa0000000000007ee3d9b5fc67 (by decide +kernel)
  have good47 : cert.Good 47 := Book.extend good46 0x81200014501528100c020200034105fb5feb03fefe037dff03befe03eefa81800400d01401ba2c022e015340807e5fffeaaeeafee7d3fdb0fefcaefa008010138cba13aeb2532d3b03be3a00408204e140200800480802080821ff1d75000000d7f79ed7f39ec7f78e00004500000000a330442407540194ffefbcffffffd714cfbfae79f3fefa031d71000000d407bed4079dd407ae40190176070802034106c0061681163dece203dcd3fffcaecf3ff8cb36f82848c002ecc002e0100e1880020830bff6fe95f8d5fdfcbef93ff9e97ec9d5f48007f08600001009efcd51efcd648700e800052e088923007080444a5ddaf3dcffdd5ecfda2fffffddeff0de9214dd1c1f5f1c9833017083f44125e50ba1c3e027e36903fcff2e023edbe02f5ae02959f02e100000aebac18302030a0220408a6000880a8200405d75d455755f1d34995d34f4d3b9bf014808804104800104a20205ae4000bf8fffbebfbbb6be7fff8a7bfff98fff7fe17ffe60fff5a6dfb7c20846401c06888c83834a200029e00b61310d0800040800004810040000000000004911754820085c049a140090848e825d55e34874de5c55df5d34feddeefa535f3bc0200384249aa44098a43fbf02a0238001010249690001748c10c5285ad884eb4002a210ae9a81220930f14fc8fbe7eab32482fffe8b22aa3a55f53055d49f15a6db51247ad1f7caf94dc893fdee391482d33e8b02fe0a2431c02e34500f3cf10f3cf2030c322800003908a00000410000000000007bcc3379c309d0c34fc0c30cdcb3cc97feff96f4d5ffffbeff3ffdef6ffd43c93341d410a9d74fc03f86dd0386000ad4680fdffd0fddfc2434fc0030001000840000010004002401000000fde00003d00003f00403ffc003f6c0ffffff7ffffffffffbfffffffffefeffac0001140402f00403dbcc53f74d01000001008204e30800ff8f7dbdcf05801401008286e0182f0070ae4030fb5febfffffffffcaeae0000ae0000fbffebfffffffffcbe00ff8f51f98ffb5ffffefffdf9fff7f80000ac4000 (by decide +kernel)
  have good48 : cert.Good 48 := Book.extend good47 0xdda7f7d4820058a20cd8220cfffffffffff7fffff7ffffffffffff000000dda7f7d4820058a20cd8220cffffff225808d482009bad301b2d3000000003ffff03ffff03efbf03efbfdda7f700000000d00009f8700b7870fffff7fffffff607dff70fbfd70fbfdda7f7000000ff2fff3508b33788b3225808ffffff205800ea474cc8474c03ffff000000fc27fff83f7ff8bf7f02d82002d820000000001f40001540fd07dffd07dffffffffff0fffff0fffd27dffd27df000000c3107cc31a7cbd22c3bd22c3ffffffffe0bfffeabffc2ffffc2fff000000f7d03ff7da3f259020259020e08500a28a0041050079e0eb79e0ebfff8ebffffffbefaffebaf3cebaf3ce28a08a28a00820a001450031450031145035d75ff4d35c0cb273ccb273c492228000000a28a00196020196020092014410500a28a00aebfd7aebfd7befac3befaffffffff28a51428a514082000820a00a28a005550e05550e04718d44d35c05d75ffe38a28e38a28e38a28a28a00000000a28ae3a28ae3ea8a00a28a3c20003c0000e30000e348000000003c20003c4920eb4920eb49202800003ca28a3cffff3cffff3cfffffff3cf03f3cf030900cb0900cb01202800003c82803c0002c30002c3965d1418407c18407c0007cb0007cb00020800003c00003c28a7d728a7d720a2c3a6babf86babf7df2c37df2c3f7facbffffffdfffff9402c39402c3b400c37d00ff5d00ff3cf0c33cf0c33cf0c30c30c00c30c0000000000000000000000000000000c30f3cc30f3cc30f3cf3cf3ff3cf3fffffffffffffffffffffffffffffffc30f34c30f34c30f3cf3cf3ff3cf3fbd0000bd0000b60000ff00c0df00c0fd20d7fd20d7f65dd7ff40ffdf4afffd0514fd0514fe0000ff00c0ff00c0fd2020fd2020fe0514ff00c0ff0ac0bda2c3bda2c3208a00e3ba3cc33a3c000000000000000000ffffffffffff000000000000000000000000000000ffffffffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000 (by decide +kernel)
  have good49 : cert.Good 49 := Book.extend good48 0x1002080c0042000000400024d01025ffff7f3f7fffff7ffdbfffffefff7f1002080c1042001000800024c01025ef6df7f37fbcdb751468a51b37a51a000000c37fbe037fbd03efbb03ff7b0c8042108209208a69004a580f4a5a3f7fffff7f7edf7596feb5bff7b5bf0c104210020804008297109807009af37fbdef6df6df659e28e5a7e0f7a5c3ffbf008001fc8f7ef80f6ffc0fafd52514d5251449204003006b410000dc05dfdc05df000000df703fdf703ffe0ffefe0ffe820800a3883fe7903f01f08901f0897dffff1c7fc01c7fc33602a23602a2820a00092a2861802838c04938c04830c5030825008a20d44b37e84b37e8cf3afcd75ad7b2cf3fcc0d5ccc0d5c00003c00002bc30f14bdc2d7bdc2d771cfc3ffffd4efb0ffa61020a6102086103f00000071cfc0230294230294c30014010000000500afdf49afdf49f7dfebf6dfebdf7ad7b3e222b3e222fbe5c00005c004102b7d32df7db2df4db03c0d302bdb6f14f3cf94f3cf94f3cf00fbef14000000a68823a68822a280000a2028412028041203040202040a28a8aa2b69aa28140083140082000000092028412028b6ddb6b6ddb6b6d5175b652b5d55eb14000114000000002b092000492ac002128b02828b868ac2aebaff2cf0ab0a30400aa0408ea00a00000082429423dd0023dd00f7d53f504500104fc0d7579fd7579fd75794fff7bf75f52be13d34e1ad344da0c25040c01000800c10400c1040041840041840000000000000000000000888000880000200c30d3cc30d3cc30dbcd34dbfd34f3ffffdfffffdfffffd77df7d7fdf7dff430714430714c30794d34794d345144c005f4c005f45102b96102bc320148c00568c0056451000d65000db60143c07d63c07d6ff7ac0beb000efb03f7df7c97df7c9ff7fffbebfebefbffffc02d6fc02d679eac228a000e7b03f311209311208000000000003db6ad4311289311288000000000003041003ffff7fff7f7f000000d75ad7041000ffff7fff7f7e7dffffffffd7db6fd4fdef77fdef77000000d75afc000080 (by decide +kernel)
  have good50 : cert.Good 50 := Book.extend good49 0x4042c0aeb40f2d00302848880000b0edbb0ffcf3cfb0f3cff8f3cfe053cf420200acf80f2210002a4288102080bdb33f530530315530790db4d30cb0000430fef3cffaf9c3fee90ff4e303aeb40f4040c0402208100220000b28fcf3cfedb90f3e4cf33f6cf3370cd3acfa0f420200a088e3bcb8e32cd8c3530530bdb13f5045e349575ce3d743fcf3cf0206301f7edf9b6c331b4c3fc93020c938200200300000c08200d89646de964ede000000db6f3f79ef3ba08903a08903000000410500000038777f2d777bedffffffbcfac3beffd3c0860ec0860e20800030c00371c02b6610146418140205c810403c41043069a02b6ba02b6fb03b6dbfc3befbc0f04008f24008924208820a00000900865fe7845fe7b2eac37df5ffa697ff23820b21820b618d2b8200008e3ac0e28304e08104124d00c38f00000600aebaf1aebaf1aebaffaebaff3cf2ffb3820bb1880b220800a28a00c30a005cf5f05ef7f01d75fcd555fc3cf5ffe28e08e28e08e38f00e38f00410900a51418a5141841082010c03cc30a20a41012a410120008c810c03c000008aeba30aeba30a28a00b2ca3c000000b3cfcdb3cfcdf7dff3ebaf03db6f33061a10061210a08234924a3c00003400b80002b000a4100c20023c30002c00b80000b8008202f08200fc0041d000baca00baca8aaad38aa8ff000bd3f6e7eff6efef3dfdcbffff3fb6be1b003ff0023ff0dbfaef04a87f14436f4f74f04f74f04d35f45d7ffcc30324404100404100104000104000000c10e0c20fe0c20f2080031040033cf0d3afb7ffafbfff7ffdf37ffffffff3e300430f00430f30c02b1040033cf0fbac0030ac00304c08fc0c203c244000ac0001ac08016c08c32c3003349000fe4001fe4001ff7dc3ff7f00e71f00ff7ff0ff7ff0b2423cfb6ffceb4ffffe4001fe40019375039a5a80ebbf800044c00000000000000000003cf0fc1246f0100030020000000a00000303fdffcffdfdcf0000006dbfc3000003efbb0fedb90fffffff7dffff3cf5fcadb93fadfdff0000006db5eb000803 (by decide +kernel)
  have good51 : cert.Good 51 := Book.extend good50 0x2cb40c28a00c082c0008ac0208afffc30ff0c30ff0c303f0c303f0c30000000fe0000020000020000020000ffffff40fffffcfffffcffdffcffdf000000fd0c30fd0c30ff0c30ff0c30ff4145000104d000c30300f30700f3ff0c30fffc30c3f30cc0f30cc0f30cff80000000c3e00000080000080000007fffffffff1fffbe35ffb635ffb6ff4c300000c3d3f38ecbf3dfcbf3df14480000c80010c000c43014c000143c04f33c04f3000000cf303ccf303c140430960430020000c63014c63014dff7fffff7fffffffffbcff7ffdff7be0430be04f38200004f30144f301486f030083030bc3f3c08004030cf95cf33fcc733fccf3ffcc300bff1cf2aff3c30513c30cd3f3c34ff0030cf0000c3cbbec3cb32c083cb00bf0e30d7ff4030d6c030d2c000043f0034ff00517000a0b0005cb000000f953cd040f38b0fd34b0fe34f3ff1cf2ac300bfff0000860000c20f3c000f00000f0008b2fffdb2ff2db0c23ef0d7ffdfbfff7c3057fc30dff00034ff0034ff00a20638558430818000618a00412000000ebad74e38034000c1002cc1302c5d06ba7d04b241000049200069aa00fff575d477fffc7ffffdffd7fdffd78aa208d7a208abaa28e2a02cc20a2c51cc41514c00714041184541080041000134000175000000c3003cc7103cae0030ae0071820000061014165514ff33fffff3ffcfffbe77ffbe77ffbeae5d45ae5d0496555514501404151400400002c00012c00080001480001400400081c00011c000800014841014034c3001cc30d1cf3cc30f3cc30f3ccbbfffff3fffef3fffffffffffffff00bc30033c302f3f3c430f28430f280803cfbc03cf000fff000002000002080000bc0000000000c100a8c100a8fc0000fc0000fff0003cf0003cf000fff3fffff3ffffffff3cffd73cffd7080000ac0000ffff3c3ef0003ef000000000000000000000c30ffdc300fd0003cf0003cf000082000002000f02fffc30fffc30000000000000000000fffc30fffc30ffffffcb00bdffdfbdfffebafffcf3000000000f00000f00 (by decide +kernel)
  have good52 : cert.Good 52 := Book.extend good51 0x608021a4d18414500200508d145fff9f7ffacb2e7aebaff8ebaf70eba2080009269024000021401420002804b7fff4d063fe4b75ae97f71fcfcf1000000fce182fcb28afc93cafc028a40c105000000a809404029081cd02b035975be7d62c4069cc4079cd4079e00410501000c80000040018814040af7aabfbe7fee5bca6fbbf677ebfb77037d75010000c406bc8406bcd407fe1404838a20112001c0c9123085e2303c8cf3378c73000000cf3bf44f3c34574cb3165453000000cdb6344531b4a8bf4ce1abacffffff3649cb3a0e4bff5cf2345c738000004b34344b31e46b000071645ed0040249514838ce45ce26b8cf1bac8b3fec94e767f3cd1b4a395449092ca406182249d0b0cc23b3c68bb2e6c352c9c7deb6bf0e22ddc8b974ea802886101c020890a2c020180002504120020c000120a6340018b6ff4dbffbddfdfb3ff7ff99c9d3e7908080924980808a08816280022000bcb6ef1dbadd4f3a3a6e797effffffcfb8f2eebce2acba00aebac022280014937d1e0f02e5ce35a00a90d70c10b64a38bc86031100a2168543cb08c35c26ba7c063a010028492020eba8207cb5f75f0c3fbcbf5af97bf3fff471c16689837b51eafb47fd2e270cf7f749004004248300920a808a8a4c02390a4871058001003080040400480ca3a80870ae0861821004021014ca5025beeffab37befdbdb6ffbf7ff37ff5ce61800aa187183014002300483d105400400030c30020410438d3003dc300000002000000108200020800000000738700c30c0cd3bec84328cc0030cbffbffffffffdef61fff7fffff2fff0738708c30c04dbbec84320cc0030cf4069d20429d038df017f01a03f01800000030090050420f140003080043008000ff8102e4020afc0bc2fc0ca3f4b6afffa6ddff8df0fffbfcf7fe5c00800071e800acb2086809c0340e02a0808500000100000096a627cbdbe7b0868d00028c0000000241d0022800fff9f7be7d62000000030140020800fff9f7be7d62ffffffdcb6bffdf7ffdffbffbe7fee000000005008022808 (by decide +kernel)
  have good53 : cert.Good 53 := Book.extend good52 0x28a23028620044620020020034020097f9cd97fdf7ebfdf79f7df7db7df700a00200e03240e800009800132480df5fefdf17c9af17befde7b9ec9b7900020203acb313adf323fdf7073cf70094b200004060038548039e1c0ede03bcb2000000fc03cdc803dedc0fde0096b2008036608bc5695bff1f6effff69e7ffffffcbf45b9e3446c7f30600b2820000522808c12bd8d21d2cd2381021380865280b05000b06865e86d6efffd6f7dafef4fbfde4f97da9799042319002522800012200000528006abfee6aefa956e57efff57dde9b7de01fefe0036c000a04ffca3f3ec6bf721080736068d36000080000128800ff703fff703fdf703f000000f7ff80f29800f3e03af7e00080000013a8000d67ff0c1f850c1fff7ffffffc57ff0f288c0db768c9b038880000fa8d4001000501af0811a05a000050088050fefff2fedff7bedf85ffffaf377eaf52ae4052cf80bac800e428084001080c70370c357e1c30df0010d67fefd6afbac8afbac8efbaa8aeba80c88140a9380aa92028492aa8808a82be8cc24bb62a4baa28ffa1a96211bfbe8eff09300a0920284920a8000092be8cd2e93ca8e92029492be9c9dbffb69ebf01200a0020000820290000219804e1040ad906b0a086b922ac2935820ab58450a0841077801184094186877a0686b086841064e81155080144da4f447eedd77eff89bef65bdff658589dd819a83618c232acc119800104bb264470438f734729134c7239cc71269cb18008808008120000418a00441120048fbcf08c98c4ec93cdce33ccc0430c7f7fff7f77e9df7fbefdffbdee9ffd1fb6321cd244ecdb8c629b88c843488040322415361000050010861008008050006c1f011400006011b9340a04fef000f6f500fbf000de37c8dbffc0fee7f796fabeebffdf9e34d6dbf97f7ea00192e740b9f000beae40cffdc02420108000000810810000007f6fc66c2632800000081185000004481179f7fdddfffffffef7ff000000c8014897f9cdfffffffef4fb7fffff37ee96917bef7dffff5eee7a001000480140 (by decide +kernel)
  have good54 : cert.Good 54 := Book.extend good53 0xa80080a8030c2006040886050cc30517fb5317fdff83fdfdb75de7b3ffe740000c42f96ecef48400048502e3c5fd757ffd06912d077355f768fd142840002c43fcfa4ffdfc031de243aee28802408a706032760026161672059602b7fd0000002c0bfc7c0bcc6c0b4c0282ce0080002c8ac12dcae5600125fc7729ffffff3bf53272351a13f69a00b9cb00d00088d4f19cb4e1300c2129b9312a0c01020230920224441124df37fedcf7befcfcff7decfb5fecfb5f33305d06120100303000204520202836ef28fdcbfcfdff6dfddbdcbc9bdc07fcdf032c0302007cc21fbec31f1500501480a8c08004040000b284006df02f6db02bfdb03b000000eebbc00d00840ef07ac6f0c00810e7afa0e76dffef6ddfe3fddffbffffffee3bff4d302c4f753ccf7030000002e3c302210042200a00400009040018200818fbbfbcfbfbe2fffff4fabfe74e23e7b34000b25a80d258020208001004000930ec0880765c80fa0c10ef6f6befaabac3aabac0aebac1aebac0b0040082b17d82a0282ea2b4148280028200203ffd202a688c29fcfe19c80e8a4849317d4921284d20b4140080a28280dfb5e9dff0686bf3f05c93c8ae824808357d0820280c213454011202821282305182a08b22a8bc06189278b4921db2211d0021010070201040e6134004b08f0410218c107109504062190075b5cc75fbcafdfffa5cafdae8a99a000b0500d023a4d480b024a70e38e7d0053cd38f28038f3c53cf08528f0802024000809600800024002701602728f08328b0c33cb0c30830c20c30c2e8f5ffebffeb3fffff5fffd85ebfd8bdfa83be7a63fe70c3aa30c0ae30c017302c000f7650803208106f000040173010e80f547c80064811484c00c0ff700374ff55dbf003ffffd8b3fcc0ff3fec14f0a283fff8b63ce7b3fcffe9b0101ef500577006b7ee80f7ff800000801480000000700000004f63efe804ac14800000017000000001400877ffdbfffffffcffff00000001501817fb53fffffffcfcffffffff6e2be71ffb77eb7ffffefebf000000000000 (by decide +kernel)
  have good55 : cert.Good 55 := Book.extend good54 0xb40003802024008af0003c01000000fc114fc821cddcd38ffcf3ce000000b60c03a2280401b2801230c2fffdff48f3cc48d3cbdc714fecc34d00001403aef933aaec03b8ef039b6d80fd6181cb3841c00082d0d02b8000027f75000000bc0ffb740fff740fff357f63001000382814200cd3a00050da0014ffffff8bd3cfd7f37fc7fb2c8d62890098143dacf7220c73a1cc73405380632004830b1b3804e3204200b7ac9794dffa000000cbeb3fddadff000c801008200000004a032f400124f5f31f87f38affffffb0ccf09ca7dbc804bcff278fc3130c49f00b52f22b1c902b38e20234c2220080002c2fc44f3ffccf3d3ccf393cff4ffff3ce308c303c0e20800610e0000800300e3b79ef3ffd99acfde9fff2cfcfcccccb892ffcefbf0cfbbf4c000000b0c27320024210402800402824004b008000efdfaaefbfdfffafdffbffc8ffffbf7002820200080a90082a00481080804dfdbd6dbdd77d2dd7d97df0ff7ffff3ef55e38f00f39f00f7cf37ff7fff0015d40401820011015121cc5420a90000001005400101010c05040000040040010001411405d7001517001d561d75ff4d30df5d24de5174bffdf7fe0000000005400401e10141070005060301351f82120392001890531f2092675f00c1bb7cc9ab1ff2c7cfe1c204032340818a18a9eae9b48aefa18a6944761546258a7e3dfb61edfb74aefb02001400825010c2620088201109a70539000420c20420c01030c000200068aaa8289000080005a808008e0000c22e74c80308c81308ecc30ff0830fb6dd37b7aff8b7effb53ffff5f8fffcb25bcc90b0cc9530b58c32f50c32f4cd02831221f3402df0d708c03f300928017b60580b7d1c00e877000093903afc0fedd00fefde0dc0b00fc0df04bfffdfdfd9fc8091ffd7bb8fffffb053fd44dfbe84c2fc8d0090cfc0fcc0000c0fdfffffdefff0030000e84800000c00200000210000100001e04c0fffdff020000021000ff4fffff7fbffffffffdfffffdefffffcffffffffffffd3f000000000000fe8fffe17f3f (by decide +kernel)
  have good56 : cert.Good 56 := Book.extend good55 0xc208001a48a0000000002010000c300000003ffff02ffff02ffff03ffff00000051a68a0802000882010002cbffefbbaf3df7fadd75fa5576efddb60010405cf2cf0cb28f0cb2cf00f28a0c1040000000072290072280000061b134c00000004ff3574f735713f5d7501174012480072210172220c000c3b1f7cffffdff7dfff77d75f73ffdd743df7b032c80f40f24f40f14fc0db6010808008ce000800083322c304e1017fcf335acf3bdadf8cf323ccf31fc010a0002dee702d207a3bffc00301c53d177012128b56dfb144003ccc7e39bfc4919fe80005207cf86d025efc44004020330150320080200000c1230493ffcc92ff84d326cbdbdfdf3cf0f42c40101a958b1adf800520700c30010df7d00cfd2345247b5fdfdf46dcf651fc645afc04d9ef40042021af13f00400000e280504f0040c200000042ffefbaffdf45fbdff7fbdfd7fffe7eb3ce00a0c200f0cf00e0c3000000c20c31ff0c32ff0e32cf1eb4e7effe3ff3cf00f3ef80f3ef00f3ef0000008100000000514500480000c1501051c7001040005045040940048040005410a28a00a2da45a29a05a29a45005000f38e00f3ffc5ebda37ebdb5713f1c7000a04028a05029204a21a850050081c33c5020a010e42403e8c81141308510f38a00231405205f085f0e35e4d51470051e78f51e78a71e78a00b28a51f5fff1effa7defea5ff7afffaf9aa3c400a2a8bbf3ac8a436a0a03f0824e2a84ad154d8892c8a850c304910100d14001248035220015200004418201043a030c30420f34420f34ff0d345df4c50ffdfa7f7ff74f7ff703adf553d77f032cbff7228e772dbefbffbe1020baa00945f80447f8050fec0a001124850c097a000070000030000400b3ffc001afc003f24003720003f1cfb3fffff1affffff24fff7227fff3cfffdf4501aff002525003722003f3d7ffefbb008000480000481005f85e3800000000800008400308500507a047000000fffdffbdadf8bdbdfd000000fffffffffdffbdadf8bdfdfdf85e39000000feddffb5edfbb5fdff000041 (by decide +kernel)
  have good57 : cert.Good 57 := Book.extend good56 0x208002340000001000a2820f00802000000003fddf03fd7f037df5037df5000000002000201200020005080020ffffffdfffdfffafbffdeebbffefab00400814a0ef30f3ca0031c52831cb200204002020020080285822195021d7dd7f000000ffffdfd627dff727de0040840000001300800000031188141fbfffffbfffeef5577e2df4f567e1034f74000000d007bedc0fbed00f9c10000803000040b622000614220435d7d7def4ff9e3fb8bffbe8bf7be8ab10002800002000f06200115ea21361d45f8440f7cf5709dd1feea155e88a3ff0d02bf8e3404740ca3ff44b3dc8000fc402a7f200a0881a2830000081fff03bed302dff703de1d74aeffec000402804302c91201e040084b0c780208bc36188c3e0dfc3fdff7f4eba7fcf37fccc122ccf30361c0085e1cf001410000162004404800064824e0800ebeffffa9fe3bbdb63bebbfda1d775000000500201003101002080002080cb6ffcdab5ff9bf1771e1975ffd775c34f3fd4853fb3e3bf13093d00208a0041404050211004961411d110d7c00000044001210000010055430093544920284c006d497160001145a09b41df7bf9c8d0effff7f65e39f5fdffcb492828dc01cc4971e0000007a0883530a70b730520a04541725555201155c362d08008009b0a08a80a2803460bcf72308cf88edfb83e212080c16c81869d9af4b7cfa6f3df1eabff65e6ea120418534e3088b8360220842223a0e8e3cffc53cd3850c13cf0c33cf0c3100000000000000000000000000000130c30030c10c30f3cc30f3cc30f3cebefffebbffffbff7fffffffffffff13461013c492d387bee32fbe432f89088486280811fc00095d0008fc45000180c6f40811020001a00608010000d7f0bfe3ff3303f0230228bd032880dfdb7f08f0effffff75e28bdff68bfbe50bd4bf42302f0230328b7032880fffffeffbfff2030024600005c00000000010000006031424400045c0000000000000000ffbfffe5d74afddf7ffffffeffbfff3fb8bff9ff7fa3d77500000000000097bfdda1d75ab3d77f (by decide +kernel)
  have good58 : cert.Good 58 := Book.extend good57 0x421a0984104200000000e002bfe5bbffbefbefb7fafefefbb3febf200a60629e09841a420000000ce002df97df9d45b553e4057ef57fff1178400000fc13c1ec1142fd70c9f4f00d08202900000018f06880ca01a00a00fe55d7000000962f965f14badff5bb088001000000112400000002800000f73596fffbbfee007fff1fff5bfffa03f53d000000fd177f504a8bf00fda424000d403bc200b900f2f8180a5b8f00ffef407ff0000007cf007f0e02f600a00f5bfff000000ac304588f02dd7f5be42e009ffffff01dbaa79cfc22088e12ab8730008008d31c4c4302c1a05801018001000138c000104356acf3a7ccf3ffccf2ffc000000f3cf050b701c0018204c3478000000700f9034cfc331c7d3b5cb87ffffff4d30ef2de1bd2f3033fb202f000000f30bd0884003822109028000c15438001000b3bfecbfdf86ffbbffa3ee7f6eeffaa00000a2810002c000b34fb82001001d3ffc1d55ee7d3bfb0c3a6ffe6efe5d75d31d55f15d35c04d7440ff7eff0855340040121400120800029124921800631404920004005800908420000d20a80920b2492028092004ea2a284975fc49307b5d31fa0c7453f6febf1120aa1d40b259242a082000e32a28801282810284045492da10b8283428020840011448018bc020fe4700c10566087c6f1871820884041104d3c105b53df6b6f7ffffa37f2ddeefd92feeee83a0a42b1ea20005a58000a381408130c08918f46d34f9022570834e70900000960446228001890a048060c0c20f1cc0034ca00305f0ca0ff0c14ffff7dff9dbbfddfffe7ff57bffffbb4a8f7c400308800b8475db8f70810f0f702c02238794003b001b85010fc00c800020cb8084000402103a4d0000fc0a42fcdfc0eeffc0fff47abff005ff7ffcfe2feefe2ffbff1b85b3ffef640a409e15c9793bc2eda06abaf007405204000000ffffff000000208181204040000000000000000000200080bfe5bbfffbbf0000000000006f6efaffffbffffbbffffffffffffffeeffedda5b363fbbf0000000000006cef7a (by decide +kernel)
  have good59 : cert.Good 59 := Book.extend good58 0x2020500a007200008a40002241000000fe7dfffe57d7ffff57ff75dd00000020500a005a00008a40002041ffffffdfaff5ffadffff75fff79fbf001020038f7103ad1c031d5d039f351968670154400028302d1022040222016d7f000000580f3fd407bec407bc616aff000000015c720400a2cc42209d1438ffffff17f69783f71cd3f69e4ae18a0150400d58b31c10f1344cf1691d9e1024c01c0084911005f802206b9bff63dfdcbdf7dbf5daaff5c9776979be2004c01c0880911745f0002516864135f20ae1d77f6ca8a20c2fda23d8f323dcd0020000c51efccd0ff4c0a49ac023820851000880a600a8007dfd6d6fbd69ddabbeb93759f2dfaf4aa64855f108a9a7612c00004c88003459277484c91cea87b13759d0d6ff4b3feccb2f684d3fbd020002f2ce3f8bb0c088a081eaa040624819001840e2ca37e28e3fb28a2da3cf37fffeddd28308c3dd41a3d51a3359910019420c38f30c30861c38e58ca0eeffe6bde2f280e38f40bbef123bdfc8000120828140808000a08c0410251604059682810580c141b08902101059041cf1a2d304a28a00b68a923e8a90140490ebe3faebfebcebfe7f77cfbee7cff4204245230a08120a1222aa220404b29add458141bb640380fcac17373cd8686028623c4088201e015788c0c30669609a420c441a0821035720c0002044784f44968a9caaa985e5ae14a7ba9e8f02dfd804f3df7bfa48b808096af2c30de1030db1082230c0233458a300000014800008a000000000408000010c30020c3242071cc30f1cc3a71c7dffff7f3fbd5f7fffffeffff35fff0d0c321fdc7e43df7dc31f3ccbaf7ddc003b38008702a22d03f1370bb6810114447a29b801520000020808400103bdc0fffdc0fc0b80fc0ac0fc096f9f9d73ffdd47feabadfffabfffbfff4a990ce5d4485c0a80f80880f0096e000002feaffb1a28012e4000cc76990000020150045c20a5282000338864ffffff000000bdf7dbb9375b100002fffffffeaffbbdf7dbb93759cc76b9fd7fbc000000bff7dbbb175d100000 (by decide +kernel)
  have good60 : cert.Good 60 := Book.extend good59 0xa00011b00001bcc100044144004dc6fb67fff7baebffefcfbefbfbbefe01a08011b00805bcdb00044160805ec653ffc64257ea0264cfed3edd4105210008fcfb08f8f3cdfcb0c3fc12c4308363000d80344c913d68e10c147003f7f7000000fc0fdf7c09ffdc07fe008363080000340c91bc1ce50e2471fe7264ffffffdffa10337cbdc7f7b864f3cf4d39003d3cf13c38633c0ce104036304406028410a8c0220583026fdaffbfdfefcbdbe91bed5ffbce771741fe74c4df02800408c10203e2ba1a1a81889f22695ffb571fdd741445837fcf73ffdb10000608e1ffc0c2ff00001020080500084818c0040080161fdfcadfd7fafff737a000000e7ff96c48001c53202a13200000000202908305582b8cdc580c5c3ffffff4c1aef33e01130c03b78c00e000000acbac8300a0200003c1208012d4a5811d000ff9bc0ffffc0b7ff80b3de80662bbdf7ea00c7be80fbba00a14a0088004008197f08007a0444bf3c3ede7ffff9f3eb00f3ce1debce00b3ce2189d4400151050000284404980002068680a000711d0000000c04b610029a260ab2a2db45a28a00b68e90b68e921604a0ffdfffffffb8f7fffdbe9a6b9cb4c4a2bb1da20200be0eb4a28810020690844619a4b33dc4bab4440990515695701ae4584d8002494a83fa2f84010271a3a2534d002b4c41bbec670a0060dda383f5f6eebdffd33d4ef9c9e6fa47ed02673c85f93701780748cb5444cc13c8cf36dc073ca0b3dcb330841100000000002000000000000003482033c431304023f0434e40010cc43bacffd7fbfffedff7ffbf7ffdfffcb7dd77e492757121f9734f48214eee3becfc0000b8400083f00001601823f080000000b84018800000321c9c64030901ac80ffff80e80340ce97f9f80756fdadbffdfffafff7fffd65c6fbf77f01ac80cdfdc1e80140cc17f198044e300c00ffffff000100000000000000380c98000000004024000000088040f6ff7f000000bfbeff000000662bbdcffb67ffffffbdbf91ffffff7ffffd665b6700000095be9b000000662bb9 (by decide +kernel)
  have good61 : cert.Good 61 := Book.extend good60 0x812c242224002000021021d00bff7ffefbfffb3bffffbffdffffafe52000842824e73061e000601c39a00acfff7bc48218c40a1fa2080200161400000ecb28efcf28ef8e28bfcf28ac0314c0000821d267010220e24888ef0b3cf0000003dec733ff8712bfc71c1314e4100005d2575103510608f10714828f9cff79d46dc88c6aff759af0331a941a20a5c04da1c04f9a00c395c89115420a0004008900020a490006ec63b5e76be7e1fd76e3f4bba8acbedc035fd6cb0812020098000b3c00053068a53962a3fdfdf673febdbabeb2bf0258b78300120200e9f60c34fc02a3700202020c020207000409080805ff03ffff03ffff03f000000ffffc00a3028a820a8cc2228000200b08a801effd796dff77edfd7ffffffcdf57f4d303ccf3ebccf36bc08860af3cf0a024006801001401001000021033021b3ba69f3efdebfeffeafff9efc8dde928001e0821620c4160040000042000230dd1ee5ea9c33aa0d379effedde5135c65175c11d75c15d75c000600040008044c0304010c00100404003004445575415675005d75c75df1c56de4931694d20285d24fa1c0051a28e104d753b5925fb5d353b54359ebe8ede0d702b0da00a1d25ff0c35ebfe99ebd24d00304d415045005245000010002db2bfcf0022af00232b0000220c4004309c8610148f10548a0061714d213eb2bf9ef7bebeffff2cffebfbefeba33228cb1034ce5854a04861714921200a28060a1c820e3ca28e1fe1893f41000045042001004009000012000014f043b4e1c33ce1c30d71c01c30c010faeb3aeadfbefeffae3ebfedbdff59f543fdf5f73df5d75d35c21e72c220000800400810002800009ec0800021402151c0165c0456000000c08100f2c000ee7000b1e000fbff60fffac0f2cfdcee7fe8f1efe8ffffdefffaff520001beb0c28160027ddfc1a3fa00020848080000008080080000dc95ff520048080000014088080461214800bff7fff9cff77f5fd7080000000000fffffff9cff77e9fd7f7ffffdfe5deaff7f7514df77e1fd7000041015021 (by decide +kernel)
  have good62 : cert.Good 62 := Book.extend good61 0x80d200c0d90c80028080018d000000fffefbd7fffef6befbe7ffff00000280d200c0d90c8002a880018dfffffd7f2dff1724b376fd1777fe13000002038fb4038e3a02edbc030eb8a0d34c00000020081005006014044103ffff000000e80bfcec0b6ddc076d08d74c0000002008110c10601c04413fffefffffff77fd1a9bf7fe9bf7f738d3cf00d00010d0920d00e01c04e1168008040090140662c41228450010f8d75ec2f39cfcf8bffddaa37dc9ba10a008000090140022cd17744d0271fe77d454f78ee8f89db1ea8b30ecaa2ff4e30ff830010400cc1a94cf0fb00a0807200f4116008026c809041000dda02cdff03eedf02dd91776abeb4088310440f01844f03a002000810600348ecb340fc7310fc3fdff7f2af8ffcc700ccf33bccd303e00e000b3cf0041442049100c45158041153442e016feaa9bf6effbfaeae6beeacb9d17c940008050022a4000891480822408a0be2adbb6eff3beea6ebeeacbbd1fffd08b1ff2dd3ff2da3632c83f2008208cd0c9de200ec120a51c0516fe8d003a5e5b68f8d963fbe0e79a61b7dc6d48794d4920284920b8440000b68e00fbf17dcb22a8c920bc8d0220fe8f08af75b447f038d4f01601100051c300845215ae8201a8800f01a0c83019c1fca24c860080800ae4a81a4108034984828e8610148718040a00740b4161fc82ced6f71efcf08e9cf2ea0de1f300519328f9052cf6f131c877b09c62dcf38cd4f3ce28f0c138604338e062000000000000000000058080000020030c30030c30c30f3cc21f3cc30f3dffaffff7efffffeffffb6f7ffbfffe230ce303dc20d3d7bec71fbcc60fbc28880090022203f00813f01613f60016a8809602a2000008980202080100d7f83bfef23bd4002ef40a8be4098028d6dbfefdfbffffe6fffa8bfffdbf10789b38fab314002af40abfe40880fffffdffffff00000040800024089600000200000004000240a0082408b6000000000000ffffffdb9776ff5fdffffffffffffffcf8bffd7f7f9d17e9000000000000e8fffdd99776bd9fe9 (by decide +kernel)
  have good63 : cert.Good 63 := Book.extend good62 0x20000010a28720c00504130e4070aa7cf7d703f6af03feff03ffff03ffffa0080000aa8704c30f0a132e0070ee5dff97fe6540ba0f30754d1c7e001880000013a68a26aeba25aeba09ae9a008708104020082683100492208182bc30ca0000003fecd23b54b32edcf300285801a00008258a14a49220a286b8418fffdfe711c0021f3080165030411efc11a0884c033f18a73ef80ebe1074bb9014f03041008000c28c2082efb7ba43cfb6c65e3fff42addb71e90834be0024bc09e000848080aaeec077c30017d7a4fe1b7f746b2d5111892fb4a407f8a909a0008612cce391c846983a480a60c08330001022811e06dff03fdf303f7f703f000000f7efc067b4baebd1254840380a0000a10e00567fe5fe7fe2729ff9fffdf7b53ef76935bccffe3c4da028020208f2ce08514597504400100038081008541114a7ba68ffbbffeffac7e6abeba9aeebadb2005f020007e201034c1802c000a71268afbbff4ff2c72ea2fbbbeef7fb45bff1c53f41c03f4a032b12400015412d1c00604081080c0028a10018a38efaa88eb7d616cffbdff7ec20f74934e84920284d203a180432b28e924dba7a4b7e3feffa7ff1dd5fabffff58d3175420181924331000024eae02829014284201803a8a642088098d280d3014d0a0ae2a88146482022a6ee200149c8610140c08046c1020784c20ab30bed71b346d72ca8a21adfbdd6957f369254131c61232080061510d0144335c4431d00890c03c60c150002580000009023405a0000a000002400010c00313041b32cc330b1c320d2cd254f34b777dc33a5cf3356cf1153cf1b841035f2e2f37ec3b2b0c320ffed2043016ba04023a0003a020186c008014f680461402820203dd09181000a0bff02903c43f03e007c7dfff02d1c0bfbfe8bbcbff7fefc72b72abeed1f7af16be17c4bd03e2050692fb0af1c0200800fe5f770041c000000850c000a90008018080384c000020a012c0187cf7d7002080de5e3f000000bdeeebfefffffe5f67c65f7ffffdf7abaeff75fff7002090ce533b000028f9aee7 (by decide +kernel)
  have good64 : cert.Good 64 := Book.extend good63 0x81200016d61004c44000860000000f7dfff3ffdd7ffdcffffd5fb000000001200416d41034c44010060ffffffe7b9ef3e929efcb3bbfef79f00000003ac38838eba030fba038eba01a308000200151530d00580800c80fb5df7000000ffe5f7f3f5dffbfcdf010104000000d70f3cf00f80800e80e2fc75ffffff2080a207703f77f83f035c3c000000d40b8ed00bbed002be9e08b2922c54000000891004810024dc07dfdc038e0000007ee03b7ef03bbd00d3bd10a70000000c600004202041f74c5ba798ffffff75effb7bdfdbd617bed40bca000000f8b02ff8e02b004005068202b09002b10000442000c93ff8c937bccd2ef8be6edff3ce3f020010002200820080b00000410000f9befaf97ffd8d6ffb4c7fffbbdefffd17faff1ffc8f2ef8409020fbce3b1014680420b0054000046084000000f2cf2bf2cf2ef3cf3ff3cf3fffffdf110428130c2001400040c104000180eeeb97fcd74ffabffffb9ffbfffffff3ef94f76f01514f00fb4f00ffffff49c16949757d117169005045a2da4100d0000608001c041400040000050014f4961400821c00825820ba5820baff5fffff5bef157bebfe7bfffefaff3f9dfb3c00c31e0086fcb03edc303e98b010803014a45034046001756d0118a0c300228208624924e2400c22403ca0c32faaeb08e0c30e70da0eb0dac85551d8d51cf587ba5707bb77debb20a000373c310a80820b90be0390ba001000012024170a08020a30020230000000060c10000410014400010400c30f7dc0838ae08104f4e10ff4e00fffafbefd536dcb79e7fa99fffad8ff430fbc40038ad00304fce20ffce00f01f82b15a42e0000bd000fff000fc4000114160e00800082000000000000fa07c0f607803feec0fff000fff03bf9fffffdafefffeffdffffffffffffe10af8f00780fcafc4fff004fff03f000000000000ffffffbc6e5f010180000000000000000000420180010180ffffffffffff000000008000ffffdffffffffffffffffffffc7f7fffffffffffffffffff000000f00100bfefdf (by decide +kernel)
  have good65 : cert.Good 65 := Book.extend good64 0x4155082b3190120a8008204080204000000bbbffbfbbeeaff3ffefffefb000000c2b7190120e8002604080600fbffef3bfcf6faddc7affdfff5edfe000042030cb6032ea6032cba03adbe600110000400241c5fba64a25314a99dc3390000005e8d7e35919ff5e49c0001d0003000956cfe300b8351048cfdd36dffffff17a1b015d41da6f4120151f4000080d1618c142d1ec0081c01ce824415820204404f143a4920127c0cbf440182fdfdf3cf703f7ff017940c82f7ab9300864c4f303ac9201273640c578410fd7bffc04fc130cfe8d4145e44252100000040608378c023904023109103b209230181000c20814f37fccf26fc4d36fcde76fff3cf3e0d02280000000810200c1030a0c0006db7fcef6edd2df6ddde7efff3d77a4db7fcfd7ff697eff620080077ddbf028218000c0020c233a0c881000820fabfd3fbbb6dbfbfccffba700f3f4fa28a10b14b23a08200a08b000008c01a05db04309e0a04bffd18b3aff3af5975ec5935c05d75f35d75cff0c03047d26c013d310130a000950062d81b0c65934c40ce0c44525040ce5d27d0144d131400001004005420124c00105545ba0571af59712d5d713bebfb154458e420008040c50c24609bd1301f3e183d158010840a50d021007754047a8f2191220c19b22cf222010613047aed23f94fef79e7a3f12eca0ebbce54151c578192153fd257b09e71e49a0a0a63385ce36a548321ccce0ca8fa20f0c00bbc7c25b4e00d3c70032f342880000000002a8800020000000004ff8f3fd00300fa8b0cf2c30ffcc00f4130fc6f7df14575fd0d7dfff3dc7f434a3c42810c40030ca1c18ff1e30160f02710410e10410c504ffc021fc10300181780331520b15000010000009c0fd0b836e3fa86c0fd9000fde03efc67cbfc0edcfe86fffddff3fffffefd953cc877c26ac740add08cfcd031100500ffcfff0004000c18309f33cf14050000300060060c8c1830a0cc80fbffef000000fdfdf3feffff800c80ffffffffcffffdfdf3de76ff2ff36f6ffaef0000809d7db3de7effb0c0c0 (by decide +kernel)
  have good66 : cert.Good 66 := Book.extend good65 0x5d278000020002af52ffffffffaebaffaebaffaebab7aeba000000000000fd36c50002004aae12fffffffc55d7004780fd636d01517f000000ffafbaff7efdffaebaffae3200d05534500034104134003a1c00c000d355000000b40fdf340a3f5c077f34d855000000344fc3f7ffbf1c007ffcd315ffffff37f14103feba1ff2c514d34060000034487127bca10804e17ff9ed7d24800124808d2000fc0000ebfb6de9fb6dfcd345b6d7d7b6de97ebfb6de92045020032b40485b45145140492157fbaff7b4d4bfffa4baeba7ff87f2bfb6902003296dfd6b69e9637202a17f000c8414cfc0140e001008b202acba017ebb02f000000ebfbc0cb2feaebafffcb300c000000e3f300cb2fea03affac81fceffffffe051bfcb2fc0ea0fbcca103400000041490038086d184a1000ca008e8a5202ae124575124535c75d35ff5975dffd516503f012000102fc01054841520100a8e7fb12e7bfefffbebfbbbed7fd517f57ffff7575d7fd7dff5175bf00008840002d21200001348a101012028212080140485000004000040040b400800971404800285c0030040000b40c001d75ff5d75d75d65ba5d65ff4bffff000140400028000030000000000c005fc5615f7babf3850f548d32cebe1aa28a00a28444a2aa87a37aad4841eda28a00a28014a29a47a00a2d49416dcbc761cb2bbff31d4d748d33cff3f314049214500300d14848014000328080324c832f790e28b02a58f7339c37c40300c4108101144039a445001005b68e92b4d003a0d34fe8034d4833cd00311e43af7faeabbf025abe7bfffe228c92228016a28b0fc80b684963e803f012000002ffa00500000003a140ffffd201afeafc514503fe9afc500503f012fdf007fc003ffc07dfb40e8003ffd2fdffefffaffffc07dfffaebf03f012fd712ffc003ffc05d7b40e8000000003affa0004ba000000010020000000fc500503aa00fc014501003affffff000000fcd345000000fd5165ffffff03affafcd34dfffffffd517fffffff000000fe5145000000fd716d (by decide +kernel)
  have good67 : cert.Good 67 := Book.extend good66 0x480100040141060b45205000015165feeff77baebafbaebadfaebadfaeba480140a002005a9a0040a000950028f79fb6cd7d65a535787707bc68d345000000fbfdf6fbfc90df5f3edfa43a0073850003c0080030940105380c00497eeb000000debfcfe0ffbfcd83fe0072c900000009c802ab01670e70b5495f84ffffff0b261016f6189bf608b6504b000000354c820b0cf20e70b3600901108000000800000020008d40fc0fff9407fc5fd77dbaf017fff03d602d13140080a020820800026aa03e9ff2ed92a0065fd77f630ae9010fe094269e94049ca0208228200179e02b30202011502008400808f040520410795171fff3fb77e8af000000fffffbfd0ea4977c24437778000000738e1c0021680093c21889caffffff5020a2cdaeb4cb2c3cc33778000000e38a0403cc04e200070000b5800209010082f473c01d7bc0ffffc0effdc0b67d7f08404008200007e680a3000000820242b93fae909fa028bf88026bffff7faeb280441a00aeba40aa88c0008200b6a29ab08c90a24a208aaa014920a14905404c03471090206000088001cd4950614d202855a4af2054d2a68a9bfd53f7597dfff73ffadfadbefffff6715c21356029e36f8ac355d7ef9b7e0000360160a31420dd140597cec4960032ba05d36019c80a6307bcde21fc01103a8350301a0808000df4ff00b478495b9223da476fc7c3f82349d62296a284c8015c455575145801485d450141213bcff353e79ad75f1ca76299300d400803c0a028a514502268556586b39ecc13ccac38c53c50c178c163c572edb7fc3f5ff77aebafdfb7ea9986b29e8c101c0e30c528f8c111000001700022700405c600010dd5200fc1028000b48007189140e20209927009480140fd03e4fab880fef001df803b49717f7a23dbffb9ffdcf8eafd8ffb4811405c73c8e7ee80bdf5d669802b002000b7efff00008000004000822049716948100000000a000040008222ffeff70000005fd77f000040b6fffffeefffb7efff5fd77dffffbfff7d7fb6ae970000005dd777000040b6ff7f (by decide +kernel)
  have good68 : cert.Good 68 := Book.extend good67 0xd80f40004082040132810129002c82000000ffffefffeebafffedffffeba200000f941c2055477f5d409016de3ffffff27ffbdfbee880bfef6fd222ad8074002aeaa02abba03ab9a03aeba40a89846201030940c88440960c319bbfff5ff59fda9fb65fd93ffbd296d05ffd7461650609124fe210b3a1909fa0030bbd9af9d3eb601c6e48bfdb6ff517700060093f38c17b39ed5e31640033d0d70812145002405d486d0107c0f7f780f7c000000fff0337ff03f46b33f0800100000002d20304ff03c67f3922fffbeffffffa6effb7edfd7b6fcd2b00450000000c930204b303c080184492184410a411188a8b04053f6fe7bb4f67b24df57ee7d774ff5fcf00028b0682a9c2ad30818600064d40ffe734ddf7b69a5fbee7fbfefbeed60afeb00eeeb608f430000000eb0fcc90ee0a212e9c00a00f01805012028a2c21fa34f16a34f3f23cd3affffff928200ff4a00874a0020080001202822883200843b008a3f81822dffdfff2efc402fefc1aff5c0cfff850000004151ad00f0b848e02818123216da00b02440b00155941ad74cc0e50105e33eac527e0f55a20000cfe825492028f6d73fb27e38b65fd77bbd325ff5ff86da1ee60e00aa0800a3280078000849006a4828ee00608200208880208800004100834000da6d06c21326db53204945214540014500835502029014aefaf0ad7dfa2d7df7a975e96b7dfdfa4e38b84c2d004000e11014cc000006b42320c451b09250c04224853424214e10210412010537e04528090de0e8071ce20f3e020838f3c83b7bce3352cb2f52cf2da2ca3033ca17b7fc3f58015e5a0b6c02083f17a8137aefdb00003208093a4a203f84002800400443f02d08492d5c3ac0844017029014f80f6dfc0f6cfdff40ffd002ffb03cbbfe52fff653fdfffffd9fedfd6ffdb82e604c4f6d29f5c0fdd005ff702f08084000a2400000000810284adfd70808404610420040000818e8b52028ffffffff59ff000000ee7d7f002000ffffffffd9fdffffffee7ff74adfd74fffffff79ff000000ee7d37002000 (by decide +kernel)
  have good69 : cert.Good 69 := Book.extend good68 0x510940020002381018e014088affeffbfbeba9faebb6fafff77efff02400d10940800002f0943ef49c38cadbef6b40c20b00664641000954430000100bf1c30df4d556d4d75f54d5500c2002ab08822ac2248665c18845603bfed000000f80addec0ffdec0bf9028a08000000ad0880680f5c280850fdf6a0ffffffeefe4f1bf6739b746b2c115f2680001ec1f30444b10c00b1200d2d080081a4502d911042c8114bd7e38fd697ea0000006a9bad7beff79001cd9047960000000a543c49416703e61212b07affffff212fc0308e881410d33440760800000a74340220346820e1492ec805262840108010840c96d01796d017b250179bc673497140834009a28020ca800322210c800000596fe95d7fff697fec5bfdf6a3fa3f3fc0331452bf68520d00210ceb7b40210510000b160000840481101556015efbad3efedbfc7f7bfdfb7dcc834c02a922001a1311024014cb33240aa2b4f18f9afce9def67bb7b23ecc93ef0eba7f66badfaebafba8bafd2008a2a3aa08a2dfade0db0960db4d81d2001044001000120000c49110224801451411c71400421000908c14b04c21f516dfd7369e92b40ed77dafff1564ba901f079045420001c04156bc0020bb0606f26c1814001824241800fd4d04d0a008906022aa64004b514a0a00540008090101602d00410a10650a0035d6539d96f6fedaffdf73fbaf6bebbfedb6f7ef0040900071f40c35b40c6140614c63afe01f2c160cbc515145178c5ea18c901890106fa50024e08b28bfce2394d00bf0d3cfe5038cec3bc853edaf5b6fe3ef6e3dcabf5ddb777b33800212400372c3904403880830c0d5a00201682142f20403a03003600029a222100873680b40985673c8114503e02fbe983bfd023b6c0bfdf40fc0d7efedfeb7db9efdfbffabbf7f6fff03e00fef9869d8027ff41bbefc0fc4404101dbefffffffff24a008220ab342490924100000000042a9040402a3efffff0000000000009be673cc83efbffeffdbefffffffffdbdff7cc934cadf7fb0010000000019be777cc83ef (by decide +kernel)
  have good70 : cert.Good 70 := Book.extend good69 0x845280580004001045540a0100168086d292fffebeffbfff57afbbfffffb857280580004a01045540a01481680868293580eac5c1052540a13fe9812000000fca28afcb2cf7ca2cafcf3cb00a02a00000068042903f4108c02d002aeba000000e80b6de80b6de80b6d01a16a012000692029140000880240fcffc7feffff37dfd3ffffff3ffcff02ffdb012008b02be7fc0bef58856fa28012a4402800080000035296d0125ffffffd6b6da92c85fedfd7ff8eb71680bfa4402856587a000352df81524d7fc05bbfd7a9a785fffcad212ead1ff8f32b787152504a861ff4870eb4022038010fc0890024000000600900b69017b6d017b6d0170000005975404b5015482028942496000492d68792ff2ff8ffffffcbffecffffffe3fb3fffd017fef03ff6f49f000492dff7d210089220000403c245000201a53a8ceff76dde75ebff1dba7d7dde5b8552a3d60097d013ab2900e8096c114421cc5b7ff8afeb5c9ebf97fe935aa55ee1473f50c52f530d3fd1451f0040214ba0004824bae94008012028eaaa08b447c09654960219c07d29ab01702bb40e92b6dfd7029b45ebfb6d01716db6d3d7000000b61cd71404925d55f3a40e9236db5510c307ead82501516530000801002004003000000048014002a15a000c204d00351700106a095086b29e861034a61875280861594561cffffffeffdff7bfffffffffdfe7ff86b296871014ab1c45280c61314d6181400100000010200200000004c08004002100228852100a00f002818202328c1330c003b0c307c0030cc8b34c7ebf5fffffffbfdfb7ffffff7b3d7f328c1230e003a0e385c0038cc8334cfc0000b4400303500003f02003d140028c12b6d003a08305e80b4d48200c03f02dfd602bfc203a540fdefc0e80fffffffd6febff5fffffffdfffdebf01702d91a02b5c003a800c92b48e80005000feffff4a9368000000904621b572ad00000008080000000011040086d292010000a92c850000005b8552fffffefeffffa9af85ffffff5ba55e86d292000020ab3cc5000000db8752 (by decide +kernel)
  have good71 : cert.Good 71 := Book.extend good70 0x104004010c836b0c0300c000000334ffffc4bfffffffffffb7f000000020104004010c876b0c0340cffffff33fef7fcbafa1709733f09f30000003c3c30fc0c20ff0c30ff08304381000c000098001c340957340172ffddf70000001bf7beffffdffffdfe4381000000001c001c34097f340372b14effffffff04efc2c8f480c8fc0dfc2c3000000003f300c3f12cc3f20c6e432defc32d0000000105800a075d0c0c520c0cd0e73be2c7303cca003c0c00000c000010c410351033be903e13fcd21bfcd2efbaeace3fc0c12fc090200010000218c41df7f02777f0233e894b310b432008429008410e3056cd36bccf34bccb27bc68c7bef3ce09cc003c030030c420200140003304206dcbcb22fb4130cfd729c7bcf7deb78fb1348f3134cf303c073840f14f2001508200700c104002080002000000feaf49fe8fc3af9fddf7fffd2437fe0080000100000082800007808008817ead49fe8fc32f3dddf4fffd3c7f7fff7ff6fffffcffffe2dffdc0dbc801724bcd3ecb4371cfd7bd1fd71c35d78d10008c3004c7100003c000284000892020cd202049202841e020e84a202f6f772bfff17dffffd53dfff41fff0c34b6c504b88310200b002a838828bc848771848b7d578b68e8401db909cc130c08830080802017178bb302e38e703486d034820034861004534401949edede3cde8bafdeeef854dbec9cfcc859bd4857e5b841271000e77034de33ccdf03c20810dc1c3043100103018000008000040000000780000000000c30000c30800b20c30fbcc3287c2eec732fccf13bffffc73d7cc71dbc239cb1233c31e73b30eb0fbce73e7c83f69b03f49f00079d000ffd000fc9800000c40000000000000000000000fc0024300020fff020fff002fff000ffffc9ffffc3ffffddfffffdfffffff06c52fcccdc7df840fff028fff03c00020000000018401cff37bf2d7f7e00020000000000828001c000184881ffffffffffffe7bfe301c8400ac880ffffffffffffef3bea6807be34377ffffdffffffffe73de302c840094801 (by decide +kernel)
  have good72 : cert.Good 72 := Book.extend good71 0x800004200008201e0c2004002080000000dbfffeeffffef1ffff6defbf0010000020001c249e80200e102282ff6fffdbd517e3d9216dcd306ddd74009000db0c30ef0821f10c307d0c300001010000001005c4320040360c8702bffa000000dc06e9fc0f7dfc0fbf0081400040001046c03000533c0cfffc6aa5ffffff13f4d3affec723f0030552cc0000002c0830043c930c0cb10400030000810002e00020000c02006b9fdf20ef7edce53ffcdf7b7c91fb800803861000000020114ec18d4c0117d55c14e082fced1f61a13a61b3fa47d30c00e30c20080030cfc33081c75cc11810c03ad8c528218000800a02cd303ccf3038cf303c9f7ec3b2ca00cc081bce343cce302f41003c81cf0030d74430c9d3f35ff8de7eff2cb2ff5d303ccd203c2f301540013c7fe5804100240001130c0330410103002080f6ffc0b7dec0fedec0fefec0935e0342920000e000edea03ccce006c907cfe6fdbbffae452f4effefefcffeebfbd7ff7ff1cf3ff9ed07cfec06c803c4908054e30a1812213000b83248180eb175ae869643ffdc4bed07cb4cc874970684920281d20001404103684904bbcfa4bb63acd2228ce0f39ee8fb8002165016282006202102410140e9837cb985ab29a3ab5231a8b8b02a9ebec2edb835410ca52ec606c71284a31243ebe8710150e1034000801184c21dcd3ddb4eafa9ef4379c9a9b1cf8bb139004784410e651736e1171f20141443cf30470c0cc76dbccf3ccc0830c42020000600000600000c00000800040030c036f3c03682031cc33318c337cfffc3f9fffff1ef8ffffffffbfff42960bdb6fb803692633ec3333cc33fc28a407161a13f01303f08003fa000040000480801000039c0e0010000003d000dce001fc0003fc0f406c05c0ff975bf8e9e4efffecf3ff7cfff3ff23f820fff202f00003fc0f40fc0bc0ff6fffffffff03102820810408213c001000000000e088284100046db0bc000000000000fcefff9f7ec79b7e3fffffffffffffdce53fdf7efbf7de830000000000005de5d7df7efbff4e3f (by decide +kernel)
  have good73 : cert.Good 73 := Book.extend good72 0xdd7e3cdc04205fd700e32000f20000000000003cdf00ff7f00e3b301fff30000000034dc00d71000e21301c41300000003cbdf00ebff00dfff01ffff0205280130cf80f34f50ea88a0f3c800014001c7000020541416000005008fffdf8df7ffffcfb7ffcfd27ffdd200014003cf00000014140e40000500fffe94fd34ffffe340ebd43353f03343ffda420800fc0f2ffc0bd0680bd001840000002360000041d092023012fc3ff7ffcfdf0c30ffffff2fddffef06040004041f82cf0041f00b01f00bc8bf00cbc3e02c30fff21f33020ff3fd0fe5fc0fdf43cf00fef02f95f02f800a03803000010088a0c7000c02007df5fc7fffff7fff285e30fff3fa3f0820280930c009107b020800a00ec0b7cefcb4cf3ff2cf3cecf3fff3ff3f34d03736f03f36f090010400dff4003255003000c0950000530000000000ffff00ffffc0ffffc0f3cf000000003fffc03c00c0fd0000ff0800000000fdff3ffdff3f7ffffff1f7ffffffff73cf8073cf00f3cf00fb0c00000000a28a20a2d305a2d305a04800805140b6dfe0b6f7ffb6d707feebb983f1f9f28a20f2db45a2db45a24800805140228a0022ba6da2fb45a2da4402d14440001f40f3df02c31302c2007df4c068aa0068e31a28e30aa08a0001a2804000ff40fbdf02eb2b0ed246fdfac651450051e79a51e70a51a69001a2907dff147f758e7ff78af1ef8850e28811450011f3df53c38353c60001f0c03cf0083ff0c33cf8e8000c04203a04000020000000000828000004800a04c30fd7c00f1cc00f3ffcc3375dcff7ffff34fffffffffff4f3fffbd3fd3bc30fe8c00f03c0072cfcf3fba03b3b0205000030000000c0000000000000f08f000800c00c30001010000000008c35c003cfc003cf0003cf0003ffff8c35ffffcfffffdf3fffef3fffffffdd70c003ff0003cf8003ff4003ffff00000000000080c300500400000000083100f3c300200000f2c3000000000000008df7ff0e30ff5ef2ff000000ffffff8fffff0c30ff5e30ffffffff000000dcf3ff5d30ff0d34ff000000 (by decide +kernel)
  have good74 : cert.Good 74 := Book.extend good73 0x600000003000c04c001f00f000000f4c300fc3000fc00cffcf3cf000000040000000c000f08e000f83ffffffff4f3cffcf3cff0f30ffc03c000000003cf23003c3003c7ff03c83f0fcc2000c30020c030c00000003800f3f3df000000ffffff3e3ffffc3fff03c01100000020c030000000c4f800fc0ce0ffffffd333cfccf0cf0037cf03cf1100c303d00fcff1cfefc4cbff203320f4c0e00c3000300b00030000fc0cfffc0ffff3ffffcff03ffff03f20002ef400e00030000000003b3000d3c3e00bfc1ff3c3ff3cf3cf030fcfd0000ef7cfef0000000fffdf3bf00fdc303f000ccc00030f00c00000c000dff03ffff03fdff03f000000ffffc0fff0ffff303c23c03f00000000cc000c4f31f6cce3fc3ff0ffffff38f3ff2d3c004e3fdc2300300000000107000000000c003000f0cf0df7c0000ccff3cf3ff3cf00f3cf00f3cf20fff030d0000003cc0fd3c03001cf0f000300fff3fffefbccfe300f3d0c0ffff30fa00c3ffff3f0a0c00ff1c72000030054612b1604a258248a1020cfacb09a0020000341000000000984450358000924004a6108011120004145005205f9796ffce7aafdb4bab4a2dfbce7df010600475938014d60275d30025e7508121a5008612418451218ff2a786582900ef08200a0000034408a78a00006d90ff6921422221090828a79a50a04369007db750e78754b5dff03dfef22990efaa214028690cda60079a59aa04011030c30a30030030c30030c00d2cf3ff00000f00c00f00000780030d3c31ff0c30ff0c3cff0f30ffcf3cfdff0dfffffffdff33f0fcf3fffffcff3cd2ff0c3cff0030f91cfcffcf3cf03d0c0043f0c0000000a04e0000fc00c00000fcc0c03030f0fc32f02f000f0003fff0c1cfff000fe3020fc3000f3cf3ff430c0ffffcfff30effffffff0003ff2f8effe3030f1ff1ffe3000000000ffffff003800000000000320000000000000003f0000c00000033fffffff000000f3ffff000000fff7f0fffffffffffff3fffffffffffff03fffffff000000ffc3ff000000fffb00 (by decide +kernel)
  have good75 : cert.Good 75 := Book.extend good74 0x1002880332c8107090d8100444840200000003f6df03febe01faae01eeab000440ff7bed4b7590041006a0c402ffff7d0217f4015fff01abff03fffe100208f4e247dce28616d21ef2401122470100809400051200871001042019ffe7000000b77dfbff6dffdeffdf816f01000000000d12012510000400d8b0eeffffff9fe8a8df78aefefbbe054dbf000432a4056fe8016ddd0b6d00441a341d96c91594c08022a4a04b3ff8e32b6c630000008f3fbccf3ffc016282680c22200000ad24208c2048dbbdb7ff6bdd7fffbfdffb9ebedf96ec0b27d88232a0080077e0309e301c86080c0382443128053002000000016de6eff97da9cff7eecffdf7befbbe14000c814000477204024004104440ebf7f37e3d3c880ffaddbfffefbfbf1406ec8fbff28737c4000208d3cb7f101001180000128202440422022a98f7effcf7ffe7fbdf94fbff9c79852311cba411a01013a200488e808000005c341b4d51effe75ff37713febb57fefbac0eebed0fada80bffaa002305c24820bbace75a20806f3ba1854000186490e085465049604113018c1002104000a08446700400411703c48704d3492e3a3ea47b36896affea69feebb0000080854650014060130180840216982c644ac2a6a20e9b9a061282ac928824400a8a212608080c082008002a8df650aab2203a78286839a8610146d28a3e8b66be4baef3fba7f9e7bdd688264a8a82282608084c09a869a96621013f0032f02a0421080123ef0928ad11403680002624080418000040087fdf40734d0ab7df9e939edc10f6c6d2ce3ff3ffdcf9fbedfbfbeffffbe15b6e80714d0febfbfe93fedc10f6d4340380a04a700081400101c0000008341060a04800490000000009000011bf6c00bfdc00377c0036f8002fffe7ff6fbf76dafff7fffffffbffffffefc7fe5856f50436dc0024f00037fdc000000fff7ff224000020010f1852300000000080022400012421c881044ffff7d0000007fffbfcffff7800a80fffffffff7ff7fffbfcffdf773b57ffffd7da00000ddbbbfedb5ff841044 (by decide +kernel)
  have good76 : cert.Good 76 := Book.extend good75 0x80000000074180ab86c0cb04001b71000000fca7fbdefbdffffbffffb3fb000c00375f4181ff86c0cf04001771ffffffcefefece77fefff57bff68cc000c12000e3d03af9e032c3c03d0317500c20000021684400c04c008002002fffd7f5f7dbc0fbedc0ffff4079f82f3c4c00100140c003c0ec00000003c7d3b3ffe7db77bc7f3f13ffbfdfff5fffc008000fe0b24ff0bfff0098f081041001600900040044404026014480d7d7c09ff00000094103fb3f03f08c041000002007007040004026014371cba3ffc7f000000db35fbfd9fcb081c61081e635125878450140430001400000c8640500000600100180c404beffbfbefbfefef7f3cfefff3fbbfa30c023bce00400000b00000140a00ccf3ffc431ffafffff0ffe7fe37fbda30fd4cb2ffc9e2f5c430100fbc57f3282000822f81c100200cc02f30100f3cf13f3cf06f3cf3ff3cf050c6e7e32cad0b08a011240060eec7c00108148313f4c75eeebfffdf111831cee7eb2fe00b69b40fbdf80efebf800018022cf44100e8214018e151887113081329e10440f1300000801183900202aa28e00a28e06a28a38a39a01002020b7cfc6fbabeabefb45feebc6fbb1c1800400e28502a28a18a3920101300858a04818110828baaa044229a280153802c0b803000000000cea40000000195e61190b61514500c55b140014003aec799aa9ffffefbec7d1bff7f39f388c6038b961514500471b10a2109433c04103880320c4022404000c34800900023d4000481079100a00000e00450d3e41453c860b3cd30b3ff3cf7f4afd3d4ebdffebffd6d31fbff3f1bf450d3e41053c822f3cc30f3ff3cf3fbc520300020603703903f00503f022801e10000e40000086000000000022833fc0ffffc0dc0fc6fc05c0fc0fff7f1fefffffaeffff79fff5c7ffffffa312c4d9e7805c2440fc05c0fc0fe100000000a0000000005211814ceffe000000000004000000119081008000ffffff7f5f7d000000bcfeffa39000ffffffffffff0000003efeff1c6e7effffff3ffe7d0050004f7f7f100080 (by decide +kernel)
  have good77 : cert.Good 77 := Book.extend good76 0x3001e0984001879a588100212ea900000003feee01f7ca02aebb02ebde000800049844dfd7af00c000dc6bc8ffffff03fde302791502fffe0391570038016cb2defe73fc90a28bfdf52fb9a1020e4080208e005a000b070a2c037fffe59aebfc079edc0ffffc0fbf0165d204049020060058001b440a2cbc99207afa6bdff9e7a3e18f832541017eea0804002c032cdc1b77bbbfb5144cb1540000000010d9410624c002377cf23f7cf3000000cf3fbccb3f7c74cfbc948100000800ed01541000803bf4c333f8e3ffffff4b2ff8063fdce08b6efc079b000d007c104f75b02d40005ca0000202010004082009c010fbfdae5ffffffdfeaf7bf557f6bbed4a180d0d1856dc003d000609709540bdc7b2d8a7a9032e9b79fbf6a56eef8a3dc50f3fdc843ffc800288700f2f1012080400000c2006000000300501fbcfd1fbdf54f3dff9ffcff9000000100a2060baebd105800021940000042ea07bad22bf0eb07a052a6ccffffffe8decff9febd039c0ef15c4301000229042a65642207b00ee0000d14160804802049c42a473005800124945b00000021414d620734048000941612c3eb6d2bf76de02d968efaa29796b6c00000610040220734458000026b02ae3114831070858238a586d61246088b336c268021c20b28811e000caaa2ba33ce368a28b00228814f28e01b42f60496c3fffffdd778ecebffff2b19ea334e22022a300228890728c003a8cb1c012b0c203d2c2020004084534c8030480000000202a990024000004000b0ce80b1c600117ccce1ff4ba0f143decf21ffcf3dff7eecf2ffcc73bfc0b3fe80f3cc0fc336cce3bf4ba151404422000022803610002e01401a000b8c022009a6b20900001005402d0821b7db5037ffc000ebd000fbd028f7f477f9bff7fd7ff6ebbfeffb9fd7f6dcb36fb0367bfdc0fb9000ead400f7d023480010080fff7ff8284880000000234801b6094000800028e21800004ffffffed9aeb0000007ff557100000ffffffe59ffffff7ff7bf5d7cffffffdcb7fecbaeb000000fd73de100004 (by decide +kernel)
  have good78 : cert.Good 78 := Book.extend good77 0x1100b01370e18b8121d2002088000000fcb38efcf3cbfcb3cf44a2ce00080027f40270e18b842dc2002098fffffffe4dfd8f5f757b7f3947dff700001003b193035feb012fca0a12ccf88280508880cb98094600081fc865035dfdae76ffd407d7d407dfbc05df020494001184c006014402085c204d2fbb6e77765b3ff9b7adedaea7c9f1000cac000100c0176fd00347aed3d73c0422000e3000020102d2240120f8fc0ffffc0fff000000fff03ffff03f3cc422040e3000000002f024916c39d33fccfffedffffffffb1fcfc4b35e2f2cf1200ce100020183121ccf306c0620040614140911009008414400025de7baddafbb79b3aaeaf2a6aabedd842a11ac04300b194184001801102093ddee823bceff3bf67e7af7fb6dfd8c0fd1ec0ff0091381040018d44c1d000020002402202080a91086000000ffff5dfbdf66ffdf7fffdf5b00000001000024069b740200a9f2020000048acbffaa34fd1338f71418fdffffffcc3b40eff7d93ff9c02c9dc0001000940a16b68312a21b4038aa222400d004001000010080974240020000004204249000158080534701034849216cbe8e96fe9fb62b5941bbb96fcd28fc04021000150480134641020059f3606c08116d25021003da4727c31442c12c09d924604201528bc32282aea2982c197924e8e30002aac3329e86129c794c61f9affb50b7ca96f7df86b6cf24cdf9662ceb0002aac13a8e845c8437f013368c33b38c32412c380f3cf80430000020008c0288421280000200cc3f6cc8134ccc1344fcd347b0c107dffffedbbfffffbffefddffffbffffcf3fecc813c4881344fc1347f4d10727390803f00810603601efc0b24040c8034c000049139976000000b1932000079dfc0faefc03bffc001bf58fbff73fbfffffb7fc63bfffffff4e705d800599fc09bcdf1fefb40019454dbf0000008880a0ffffff048508000000000000db80a0000000908851000004ffffffeef6ff000000ebfab6000000ffffffae7fffffffffeef2a6fffffffffb7fa466db0000004e72be000004 (by decide +kernel)
  have good79 : cert.Good 79 := Book.extend good78 0x48200435e70471e70038e35030c3500000087fef2871ef2ffbeffff2cbf8250c0035e70071e700f8e35030c35ffffff835fb7875fb7dfff7fff7dff820000035c70031c70031c75030c3509500884a1042f1000030214a312148fd7fe0000006f0bfd7fdbf7fbff770970080150002fa000430314e313148b70e3feffff550efb0c9c610cace13334b3015c3150ef7f480f65cc0fe73c0e302f000084f104e0acabe08c63c331edeb1bfd0000001edf75b7dffd0080242ba00401000010cc21b0cc69be0cdb550efbfeffffcf325c4f3294c0c14fd0ef7f010c3117d0153ff01dc710108d10128d0016000000f14535fffffffff7fffff7fffffffff3df40c7103fcf181fcf081f020800fdf7ca30cfc030cfe030cfe0ffffff02083579e02b79e82b79e82b000000aebac2000800220010a200108000b7010400ffffffffff0fffff0fffcf00fcf3ff820ac0220260a20260ae9a400208001c343f0c3cbf8d7dbf0164bffdf7fffffac0fffa20fffa20ae9a400208002068c00a7ad08e9ad02e9a40a1040082f2c0a8f0c02c10c08c1040a0000a4970e85970e85d30e80c1045a28a0569292c4b7a78cbba78329af7b38e35cf40e80542e00532e00c92400208080490282cb08a2ca08a00208af0a38a000a00000200000200a082000000005140c35148615148610e18750e187579e8eb79e8e37948e38e38ffae38ff79efebf8ef6178ef61ffdf75ae18754d32c04c30404c30402c10450c2085820d3f82079f82079fd1c700f1d740b2c02b33ce3b33ce3b038e30a39e707df8c37ffcb3fffcb38f2cbd031c7d30c00330c82930c829ac30fa0ebafa004fff6847cf6807cf0208000000080000001000001400000208000000008f3000871000870000ffdf40ffffc0ff3fffef1fffefffffffff7ffffff5b2c000b1c800b5c8005165bafdf7fa0000000008a08108a0fffffffcf3ff0000000108a08008a0000000000000fffffffefffffeffff000000000000fffffffffffffefffffffffffdf7ff7df53ffff5bffff5bf020800000000 (by decide +kernel)
  have good80 : cert.Good 80 := Book.extend good79 0x1100000614c11a22d3cc11800000c0000000f3f4ff9f6febfd3dbcfdffff004000639cc39ea3c3cf33800003c4eeffff90c39485dfecb0ef7ffd5f3f0074c00f6f30035d3e03ce71031f3721070d10230041488260c02000883003dd7f000000d407bfd40fffdc07df4d050f0000004000c2400020000010b22fb1efbffeae9bfeebf33ce3cf37233975001040cc039e84338ed4039ca68867b004080020c00404088e0b00f7efffffdff7000000fff32cfdf4fbae9867b8270000000084caca9ca0105923984ef0d7ffffff3830746357efc813bdcc2ffd144000baf8cc70f01b4ac853454083b40fc300202058376c4b3eb8493b7c49303cfedfdff2cf136e0b10410000000010340000540780c434ecce1f7c8e3f2ccbffdfa3483f6b3ec94d7beceddfee002020e24cbfc0473ab0c00f93cc00500504805040ffdf40ffffc0f7efc0f7ffc01fbb2cc26f80f3df4093df04dbd7004014830c107f3ca0bf1cf0ff2428ffbffb7c8e38c08e3af586aac08ebac0e044930012c2814b101548c01aca985c1413405052c50e83050dc003af801c291ca29977830e00a78ad2868a821c0090df3dcdda7a7fdecabbdf9bbef75cf3000206810a00800ed09688001c10908e3ac60212048a72c40c8091eb4cac70450339eaba01c03b42a10b1ca30000802b082a6100402b82986d08125353dd7b597d7551b7bfd75fe7d857db2090fc6c27fb1c0039acfafe17bb7fc0420cc00d35030c21334c3121ccf3000500030a000000004280001000000f3cf00e3ac0c423ccceb3ced4030ccf1a7ccc35f4cf3ffcb57ffce3cf3f0e38748e3ad08c23dc86b3ded5030cb081200000806388c003f00003c32040827049240161170400014000000c03eea0f3df40fd0700fc0300fc04d7ffee9fffdb7f9ee83ffff33ffff7f30fecb0ffffc039e0c0fc0040fc07d3000000efbffeefbfff042008080000010000000000104000150008081000eeffff000000000000fedfff1fbb2cffffffffffffefbffffeffdfbffb7cfebfff1080000000006afff75faf2c (by decide +kernel)
  have good81 : cert.Good 81 := Book.extend good80 0x2000b2324011e8140afc24a45c2000000dfe925de75fff66dd2f675df0000000b2934a2f5ff426dc24265c2ffffffd7cebf1dea09978a28b5fa7c00021800a00420b18f0060c20060cb001000000240404020912081a00000d75fff000000b7ffdffffffe5ff7ff00100000000010c48095ee80004001d7fddfffffff7cb4e9ca1deedfbffe001f9a000304b00fcfec0def4801ef1280103084a2302a08411010413008bc0efff80fe7000000fff015ff703d1400127404a2000100c910104d300803f6cd1ff3540000003cdfbf3a7fb71404932824a29235bf0b303e4b30260000424b00208221084041001a0000ff693def76ffcff5ffd1bffdf7cfc20002004b0920a22148400140120001ff7fa5a07edf4ddef7bbfeff55cfe3f7e03dbef03fcfd037024002f7ffc804420b000824084000227105020002fbffe5fbffdba2cfa9ff8f92bdfabd824a11a79800824000a201006c4580db3fe4d9ffdfd345a8dfcebbb9fabd5d75c25975e01065805d35a8bbfa3f4d312a18201ddb0494646482aaaa8b04000200003500017600601008600114049240049700113d0960404960615575ff1c658e5d55c55d65faffffff04048a08203500013f48601408602caf38de864815a618551804e04d0f70012220005240000000b48e80904a0101200128e02000208a123497023a8efecddfffafbfaeffff4bb3fe4fb5feabaa59d75a0082318af28f86503f1c002000c34021435439983e12863c52832820c058014140099a0000940a40f7ef3df4430fd1c30ff8c10df4cbcdb85eddeb77f782cfbff5cfbf7745ffd77f9ac05105bc8b4ef5436f79dbad288925008fdb0004be08000708000e289200238804a20b41200011000001fff040fff820dff100f7ff91f7ff90d7ffa5dff6dfdffea8ffffaaffffa3d72259d5d8005df082d7ff85f7ff9d000000000000820080d1bbbd2840000000000000000000000004402c4080ffffffffffff000000000040b9fa7dffffffffffff000000fbfbbfb9fa3dffffffffffff0001006805c0f9fffd (by decide +kernel)
  have good82 : cert.Good 82 := Book.extend good81 0x208845005997010001420289003388000000fb57f76f1831ff3abd3e7f9d08102025519701000162029d8173d8fbffeffbec6f6ebebabfbc372ff027288865027ff7030a39033aa9823f8c4460000200007a183a840021221280bb7fef000000fd67fbdff7fffefdff00600008000078203ab50821721c80bbdfb7ffffef8547576afffecce7ff0767fe000031fc1577780d7da80dfd004590b496f2001004510088222c8cfdffe76dceed000000fff6bfdfd29e384fc32c8fe1000000f719dd0650dcf3f87775781affffff00e77680e3f2380ce3280ce1000000c739748610542040070808021400830000000020c0ff703fffb03cdfb03fa279eff7efc06bf16fcb6229ff217b518610e3bfc4900e90109dd4809fc4a779ef04403f4fb178cf723ccd303c598600ebcf004020236cb600c004010a00088ac200b7dffcf2ef93ebfbcef7cfd6f3fdfb08032060a60cc1000002000082c00047dcdfe14d9f59e7ce40c759fb3ffbffffc3de7fe06f71c0ddf7c00c02048a07a18e048022041090a6be80490d2ccce50c5fc51410030030afc15c9b7924bb7d2cb849202c4120aea2ca09df37aacb24a86b34b8dda630ff8b064e24e28615891010018030af80db0e1147825107c21683794807c92828e980b00c0840406fe29a3160201002006e1871ae18758e9a1c861014c75514bfdff7febfff8431f7ee9fdffffdff9fb36d77b62ceb923822782ef7c904480108700a09080400108346409002b01a1731080459060ca6415514605087bee4327df6ef7ff8e779ed920d1c7755f342a6b8dbb9f7578feec7afee0704e0322c20cf7bf9493ea88a0f2df2007c02343302888c0008b8400140f0400364040c9289c20001ce820084f9f100f9c600ffe8b3fff6883efe80bffebff9f9df6d774cfff6917ff3ff6fb0617f740c6ff8207deeaeffeb00040000000000fffffb000000f3bdf000001000001000000400000000400bfbffefffffef000000a279ef00000effffeffffffffffffba779effbbff0f7fffff7fffe001004a279ef00c009 (by decide +kernel)
  have good83 : cert.Good 83 := Book.extend good82 0x6c006303469379802145d028620000000df5d74ff7e7d7f5c7dff3f7f000000161c74e9363802147d020e20fff93fd9efea92cac76deae3fdb1ff0000000030c400f38f00104d0033cad6049b1214002215755485107c3d6303effff9efebe80f7ddc077ffc0f6f024dbf50050420057d76451e7c0d6bfe14003ebefbf4b5921fc5f103f490034bff000000f4cefbdc8773fc3ee7ac4a69ac08740001412a81dca20055fc0bfffc0f7f000000fff01efff03fafaee9ac8a7fa28a00aefa3ca20015abff7d6bfbcbffffffbefbfc708fc313f09010a482828b838a3b1c4030c804000000000e070201000001000052f9efe9fff53ff9f9ef000000a7fbcc001000248aff8180030000000200c017b6d4d16fc4fe6f5cffffffd5350cf88000befaffe9722f00100003fbc2000024580f2a00000810440392b404fffbdbb6bed5ebfff7e7bedd6d4bfb808880922e00e003c08e86610000086ff57b55fdd5dbffb755798fed4bfbaeaa5bae9affaa9af7a6bb1d0000001920915945480050450400515207405561d655757449747d5bb44f4db96a11209055555700504508306d403148ba8ab9ba9e4ea2da05aefa5df2374d5561965d55bc481051003051488266aa48ab2c0871a9045988006d2f4071004340823004097c2c84000c800b040040000000000b262882101c003a0af9a9ab3caefbe0e3cbcbb6ff2ff2fbffb679bcaefb3c098284000ce740940424820714b08914956274117205512a56d920aa4b92a865e549ec754961fbcffdf0c30ff4ca6ff0c302f5fbc7f7bb3cf7f7bfe9779bf2f7def2f6dfd1d926d841046042481c820288b0066c502003d84aea9200014da203ffd393a920202ac1eb66109ab253000000820ffffc0d75fe0bf7fe825ffc000c6c5fdbdfd795fdddf77d799dffffcc45a6dbd48fdfdf0fef64040df4000e000440414100ffffbf00000000000c000280c75114000040000000800208fff9bff9efeb0000400000006dcbfbfffd7ff9efefffffbfffffffed4bfbfff93d6debff0000000000006f49ff (by decide +kernel)
  have good84 : cert.Good 84 := Book.extend good83 0x940000842d011941067340000007f1d64fb7d75ff5df5fffd3d000000000944042ac0d011d411e53fffffff7fb6bafbc79f2fa64aee1a8b0001400000440021c60042cb00e10b0231840000000c0414081114104554fffdf4000000ff739fffb3def1d7df027184000000dc0154081114b045d4c808217fffff03760850b51e05d21603bfa4000104e88e9bf842dba0225b44d403201ad1004080000b900d8090f80b7be80bffffdf3df6f01ffff03778005b200ad500620280a0145da01487f5a09777a27f1ffd594fab001febb8015bf08bdf00200250621f5d703fe7a03382c492b6d2a900a000245002fff03fffb03ffff03f000000ffffc0efa033b7ab72bed0690000402450001237c8379bf09d1ff4ffffff7a2d3f493f6c4d372c4d253c000000b28f000002000044220085102a0820891d22beff5ffebfddfb9ac3febaf47660d4e89320e01d003fba2cfaea2b0082005f6f7f5fe0fdc9c5ef6fffff76e7f6aeba5fafba7fa2efd3aebaf400820045443014201445610d0470454882a5d151668020c64561df5450df13e79759702849206c4d616f0450c5a3eb85ebaa78ebbb7cfbbb6ca2eb41fadf21d571661420464569df50028ab1bfa3ad8042200840440000000040014008026091820011fe10012800146410dd00100405100444201401008010a508bcdd647cbfee15a29ed6b2ca93e78a4d9e3d589c0cabb43d200040f7dd004400c4446c74054df40710f0371d304a7a194b929d8a520028ad047410c4f3fd3bf0831ff0c20bd0420bfc72cbb7cf6bf4afeff9dffff7d2fb9ffffbf9d7a6f0038278841bf8e21f886297126900022c00040000800540102ac0b59562b55b6011902cd75aab126500fc911ffc981ffb7013ffb8b4fdf000fe66ff7e23fdffffeffff53fffdaff58013d49841defe02f6ffabfedb0000000007fffff0060c0000000001709800000800000624a01000000008722ffffff000000ffdf3d0000007667d4ffffffffffffffdffdffffff76e0f67ffffb000000ddf53d000000f7fad4 (by decide +kernel)
  have good85 : cert.Good 85 := Book.extend good84 0xc40000c7ba6a23773e0018de16101000000003be7f037f7e037fff037f7700000003ba6ac37fbe001ede021410fffffffcf5553c1003ff5bef3c53242800012863c54091c510714994f28e005000001c00809962809c43090000ffde35ff803ff37ffdeb3fadca2f7f0070000360009b5d74c37f01082082fc0150fc1c3f4480021c8012dcbcc3ff5c35005980d37798c377ccd6e79a190852181002008003482040182000d5ffffd7f7df00000049efef79e32fb78a5294100200000068a2401c2080ac7587af6f3dffffff977fbdfff33f180c71180053008003c8200ccc200c11aa821020114c2ec0800c80e2033eb7d016b6d017b6d01ffffb33f77fc095800794101124000c80084cf707006aa3f849efee49ffa3feff9362b8fead104d8ed05326c01f00004cab3ffc50053051400c094100086103000000aeff8fafbec0b3bfdce7becc000000aca780ad003301892300a61000000053299f71f1ff417fef3453ddffffff52cd70513cc219b7c3ff96f00020801004141204d7923b5cc97545483430138c15329cd792ddd46bf741eb7f731004141255d7d219544975495c743cb45693b482572017ccc879ed49700e130830129cd782f9d36bd76d001c70c55441c6205a42a01001a40c80360600014501be4035170e6e328e81330610086110224100000000200c80b206aede71ae2a7fa23871af3c3d5e6e777a801a78b06fc0b28b3c93fe00100413cc3130030c90040478e30fc0c70bfcf38efc000050070c940000340404fcf1ccfffcf33fffff971cf0233cf0230c3203ffffa3fcf347ffffc7ffff10a18433fcf313f9f3031cf0233bf00007e0dc0fc27c1380d0122261008c01000020003343bc332fb210dff032fdf80f03f00243f01c03bfcc4bbf72fdf3dfdffffdbf73bfd37fdda2630cfef43f03f033c308bf010dfcc29730dffffc004180000000800c8000000020000303df80000000800800000000000000ffcdbffffffffffb37000000dffffcffa27fffffffffffb3ffffff000000ff55bfffffffffff33000000 (by decide +kernel)
  have good86 : cert.Good 86 := Book.extend good85 0x842404087004b8b401c0230202f9ccfdfbdf037e3e03febb03afb803fffc84282400712401b42100630002f9cc79fbdbff0f596e4ffcbf5c759273dd0000000a7dd602fc1b2f5f794ffffc110809300024424468030410890400a7febe87f97fedbbffe0fb2ceefbfe69f80802002440037c000000880000960551b5b17d93f402575492f6f5cce75c3460000085b39ec0f30c46f39e8024b0080c7001000046113000000057f4bedfffbe000000ffe7ff696cef002cb0081d30009000e64f300001007ff96bfff269ffffdd11b482fffcff8404b0080cf0010000cf303c40200c1a02d02a003396d27f000000df3308fef03fbf701ffef01f0000007ddfc01b3036af0013bedd9f0080005dd7b2ffdfcad75fe8870af0ffffffcf46fbcc23ec49806c490fe800900892a53e4000c8008108414008504206000000bffee4bf9ae6ee9ab2fbbec90000009510d285905150904059160000000040233e4855bf794dab59e9ebffffffbdff13398d907d0280f76eb40000004c2cb8080c98c918a849202800e408fce6bc3af49eea6a99eb2b286dbb5c4d24b84904b8c8088849202840a2085e7cbe9f0e9a4e901a49a0284de0baece6bf3a7c9aeb6a98ea0d1c00a5181300108f3010c7f2192485b050862820dc00380a02280207f7a2b81174e0840024080824000201a680b6100524bfaaffaf3a7deeb8f8863c14fe9f5c9733d78d915bbfdd8200d8c95764a04205b8410208c1002cc0810e60a10f01194485114441932238524110c280bdfb47bffdd77ffef33f7ef10fdcf07ef4bb7a4ebbbecc9fc3adbeff1dff39e2033af4937a4e993b2cb0091e70000fd1fc1fd0c406447ca096dd020b300012001011ba4891c3a5a24d1470b7f03403f03683f032c2f7cb4ffdf4efffeeffffef55b27b3cf7e9b2fccb87f03702403791bda341daff02e8a0000800400020019000ffffff00000000e804720a22019000000000000000fdfbdff7f97fffffdd000000000000ffffff8fffffffffddffffffffffff7913dbc5b179fe4fdd000000000000 (by decide +kernel)
  have good87 : cert.Good 87 := Book.extend good86 0x200000c045018065191d45240080500000002fddf36f5ff77ffdfef37dff000000204709004511bdc534001070ffffff06dfff279be242b8cff3edaf10c003138cb213aaa282aa9a0f2c8a4060c90000001916734c02e0040850bfffbd000000defdffbfede5f7fff790f4890000005e95f30c20e0444a5aa76878ffffffc2622ee3cfdfa1ffad6ca2ca00000009fae12dce6323fceb3b0850229dfb002000c3792c068100dfffbcdefffe000000bffffdfbfffd1f4990179ffa0000009bf9bc129120f8926b28600dffffff643601a776fd0eb8e01ff8600000008e16148b3fd48f2d940017480a5757000200008148dfffffdffe7fffde75000000ffefb58fbd9c0036486e567500000000c30050d26bdfc83615a82effffffff6cf5b0d00396c197b6e08b00a08a5d248a0410e804012404002408080304800afbef00fbbbc0fbffc0b7ffc0fffffd020800228b00002000020800048048fbef17fbfedbfbffdbf7f7fcff7ff7d7cf8b578900f3cf22db4f04fbffb5605154b1565205745b11d1fa105175560ca15789a5918184ca200544000a5d24a85d20284900a00c2400ebae8acffbbe5ffc7eefdef3df5fe9bbfff71df5df5d201a6c003b5c2eb8ffae800e28bc00386030b0744e9a61a25b75c092400802085fcb01a08014008000801200868096968a8220a08a51248aff7dfdf79bffc757f61ffdebf7fdffbe6a7796c197826a9f20208a5d248ae78ffce42184e0051cb94525f0d33500800000228920600140801000004010c00313ecb333c8210208100f2c80dbef3fdbdd77fbfffff77ffdffeffd10450773aa3a33eeba522e8a0f2c8a8348082e88004e01a05c09c0f000005a0a03028800b1880aa230040200003ebfc002fec000fe4001e60003fff5efffd7fefe5bdffe5bdddffcfffff5bedfc002fe4012fe4003fec303f7f5000000ffffff000000ffffff00000200000000000000000000000004804affffff000000ffffff000000ffffbffffffffffffffffffffffffffbffb5ffffff000000ffffff000000ff7ff5 (by decide +kernel)
  have good88 : cert.Good 88 := Book.extend good87 0x10810c2c80c8783bcc31020811000000ffcffb33adbb7ffcbaffbeff000000a10e28489838bbcc30028811ffffff5f77f733dbd7443bffff774e000014032cbc836cb6032eba03ef3a0040919840d9886e22480020550413ffbfef679726fafdfdbdffdeaff7dfde208500280099fcac08260005351301dd72f38fb6460213c10d1cfac25cff0d65002800d3f19c97f33f87ff2e004086a00a0600900a8800182890287fb77bd777bf000000f6ffefafeedf1800129102b6000000d038e82aa998599df16a6fcdffffef890714c55667bfb8650ff0e1000001c63fe4d72fdca21014001404213910000600000140f7dfffdefbdf96d617000000fd77bfa6901480500584121100000050011059ffff5bebfb7ba42bfffbffaffeaf96d01797d03797f0170006205f6580c20801200400061210000000ad0646bbef7efbebfffb9bfbf6fffe52b9b0830820620102f37a3000030e000001d8c0157a6dd9ca540f4130f0ffbfb735d7bfd7553f77833f78c73f004001cb6d7e68200acca01a14000abc8e0214008114141010d6844930f14031b03482009649d122830160f23003304d7597fece71cf22d7557df7efed77ff358fe333cff7cd6c21fbef3d03b87599456151f1270d7100d65525860014a0000008324c5cb24800820000908086101486309c8e309600208a51e78a9fffffffd9ffa73bf7fe7fdefff75f0718742ea6daea66d601208a51e73a470fa8e00508c06104b9410fa0cb1f20800000060400420901820000181010c00313cc3713cc33030c300f2cf05bef7bdbedfbfbdff7f77dffefefbf104003b78832bfee322a06205f34a06407c10419c00299c002e0c053788f980801041200fd66248310c05088b09bf83fff703f30003b7e0ffefc0ec067b7feff79ffff903ffceffeff7ecf98f01efb643900080b7c0e30ac06c0009014ca6149020001fffbcf50b9b10090145a69d9020001000030020001ffffff6fffefffffef000400000041ffffffe79726ffffeffffbcffdbfb6ff6feb67b7a6ffffee000400050403 (by decide +kernel)
  have good89 : cert.Good 89 := Book.extend good88 0x28a00028a00000a00000affffff035fff03ffff03fd7f03fd7f00000000028a00028a00000a00000afffffffffd75fffd75fffff5fffff5000000fffd75ff5d75ff5ff5ff5ff528028a00000000a86102b02102b021035ffffffffffc0ffffc07bffc07bfd4028a0000000358610140210140217bfd75fffffffde79effffdefebfde2bfd75000000d4a79ed6bfded6bfde280000000000000000021000021000fc0ffffc0ffffffffffff03ffff03f280000000000000000021000021000d7fffffffffffffffffdeffffdefffd757bfd757bf00000079e53f79e52b0000000000000000000000000000007bf03ffff03ffde03ffffffffebfc08610148610148610140000005145007bfffffffffffdeffffffffffebfff79ed6b79ed6b79e52b000000aebad4000000000000000000000000000000ffffc0ffffc0ffffc0ffffc0ffffff000000000000000000000000000000ffffffffffffffffffffffffffffffaffff5fffff5febfd4febfd4ffffffa28a00a28a00a28a00a28a000000000000000000000000000000000000005d75ff5d75ff5d75ff5d75ffffffffffffffffffffffffffffffffffffff5d75ff5d75ff5d75ff5d75ffffffff514fca794fca794febfd452bac003f78000000000001e00003f00002b000fc002100002103f00003f01403f00003fffffffffffc0ffffc0ffffc0fff535d40ff5d40fd4500fd4500fc05140c30c00c30c00c30c00c30c0000000000000000000000000000000000000f3cf3ff3cf3ff3cf3ff3cf3ffffffffffffffffffffffffffffffffffffff3cf3ff3cf3ff3cf3ff3cf3fffffff7a10147a101479e014fff000aeb50002101486101484001400000050050086101486101486101400000051450079efeb79efeb79efebffffffaebaff2ab29e86b29e840aff021aeb521feb000000000000000000ffffff000000000000000000000000000000000000ffffffffffffffffff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffff (by decide +kernel)

  -- First weight certificates for four or six known columns.
  have good90 : cert.Good 90 := Book.addTree (fuel := 2) (tape := 0x4555591591660498570c0976e798125594a8245ccc11982101a3213916465bf7568cdcb1391994298a332a2ea886e805f10b816d221957baa0917498466086d68c84e9f9196ff3da3372f1e466510028ccab30a21ba503c42e0f8c88550c0290977ba5215ccd0a432e09982af71de053ae6120a9754f4157c2f4029d8713054e6f7e02952cea09188484660c1e68c858779198bf21a33056ee4642afb28cca158a21b963fc42dfbdc88550bf890977b91215ccce2433744182b036be053baaf20a9619f4157a56c029d5fb3054e481e02c2edba433b69f4872e2ae90cdc5c60ac0c47814ee7ec82a583ad055e90100a75738c153909f809a17dd8122a15b023d91f60539ae100271f4200220) good89 (by decide +kernel)
  have good91 : cert.Good 91 := Book.addTree (fuel := 2) (tape := 0x2e08b24186707fd0011111111271701542b2dfd30d4ed4c61a8be86a15274fe8029db1307e193860f13014c34f1a7186a064e30784fa860f8bd39c44e123546ac4a7a87819cd21173d05022dfc05468e328891aa3c092353f4fa4e6fed749dde0cf06d83c350f2ef74a4eb99a149e630e70bddeb4217773e802d2e936846f831808bb093a0d77f4f82ce085d46ac420a87cd3e1211bf71902317bcd468e344a91aa40412353f4d24e6fed249ddf47f06ca6a150f2ef7224eb999c49e630f20bddeb581775b4c02d2bc36846f3f9808baba7a0d77a6382d85db748a7e8c686e7a8ad0db20e3e2db103fc597122800e239e90daa4e121b2719700f3691d8b5084db1693084007267c4061682a280a10) good90 (by decide +kernel)
  have good92 : cert.Good 92 := Book.addTree (fuel := 2) (tape := 0x4555593822c9078ba62a0e5149c4212ed978440f26607cbb8f40f4df43473096ac8e40e6721b0a2324379742186e772d30dd3429d1f70442a371749846f0a23286d33fa50dc27d84387194e49951e229353972526c2dc624ceacba8569b4e90465b5ba269da0f44d032f389827e47133b9f400ec395d41b4fccf835d8713063bfa7c0c7092ea371884846f0a22886d33f910dc27dac3928bee49ae3b829358076526d49d624cec06a8569b4f30465b2ea269d9b544d0326c89827d39133ada600ec22dd41b4db0f835d5fb3063bd31c0cc280543f3f4634333d45686590c0b0cd88bd6191889180711cf4875527090e77d09406ec09780f08c290ad36da6158ba64c06e08b680d66ef100a20) good91 (by decide +kernel)
  have good93 : cert.Good 93 := Book.addTree (fuel := 2) (tape := 0x4555594a9689090138aa48957b8490273da864a90d509012c0248956234902710a861c63090941f52a132b5b0c4e51af28edc82311e6f24fa3d2acff4757644004b365d60938bfcc1ccde1549176d3092055dad1e09b88412a9997894bf8b912b39fa1245e035a48155fe47a5098c04aa3fb2252f958c4a717cd43107b6a864abe860e0b0f6a1c83d96830e2f5d062ff72e01420a6a4a719f8494267648b4a7b1a1e51043c240ac5f849095f0929c8e8d250ad72a2c151488794060a090262d412546f2a1cbb2924599b36a8b295e1c1000ac043c95a0a87947e510804dc861341ef0c2c71826858270cd0602487812508c5c252acd18582739d06024e181250979c252a3268595879280a20) good92 (by decide +kernel)
  have good94 : cert.Good 94 := Book.addTree (fuel := 2) (tape := 0x4595551addd52130227634aa053c6918c7d8d10c5bd1a70bbce35750bec68aa0938d078b291adc5b524714baa821023630449cbea0849c80c10f091d504c3b3189aac4b713467546265b8134c939f671319d64801715a3c250949356eedc15090544121304a99c4d4d8ab96c0a70f0958274e5b4cb2542415aaf84e046251bd2e2d526caafaa4d98040c4f53bcb89d80c103205dbc6278cd8d098a2569892c4bf8019753a62471d9656eeeb3909d0c1342628484e2429ff696e5c193890f447a5bbbfa3c26f96174dc2386793295acf26d491f482da77706a4788d0d3200b01a88a7dc3416ca5c10c804e13397096264cb4d42e0537d85e82fce1302119626bb72d42ee2b3d85f6bdc311a20) good93 (by decide +kernel)
  have good95 : cert.Good 95 := Book.addTree (fuel := 2) (tape := 0x5554592edf022f601e0e3407a9cc684993504452eaa083b340a352ef9c468485850445074a0860e85e26bff12005fcc0bade1130e5ba6c55cb62c942c6936a3b8d091212088a1ca41002e8ecc861cca083f220010873128201f0c0041a1a0d14046b25321fd52c211a1008423a4cb080f2502106869c4507f6920696d90e0d2f97941f3a45283e2c94246936a3a8d093972088a6b641002e93cc861cb6083f21d8108730d8201f0b60417cb1314046b4d321fd504211a0fb8423a4c1080f24ee106866f4507f6928696d90f0d2f97961f3a452c3f308ebc4d7fe7200bf9c275bc2239cb74d85b96f4d7220d529c181a5f2e083e7488107e262230d08c81a1a5f2f743e748ae87ed51bd97a20) good94 (by decide +kernel)
  have good96 : cert.Good 96 := Book.addTree (fuel := 2) (tape := 0x2030f24ac6707fd001111111126c3408865ba5cb0cb4ef292064b68c33274fe80192fcc0a61ac0d216c3ac433b52e146d949e20a6e32251b9d497a78db5e3065aa3030a4536040073d5f05ac1b4d0670df2b1b3731b81482ac5488eacba8b1919f70a36fef4147da7cc40dcddb0600ccc107cdecff11882b720165778471b59148a38497a2026b5126d186d44530e76a9626c0fa00c36ba02abf00488189efe8b1342b23c6454522cc3007845312090e17e419448722761e53d4903e23eb387edea6e0b45ca9436bf1188051738d0b38221a209040ea40df7408b59259108b4826b0f45e8161ec306284666bd31091f3220f0f979800eacdd82e2592f87849553242d3c781eee7ee0532012183a10) good95 (by decide +kernel)
  have good97 : cert.Good 97 := Book.addTree (fuel := 2) (tape := 0x4556553bc13d217c052c2a2a097855d80e90ac9ce5a006c1726168e437c2d3158a8e6272530fab0d7e1f2582dc524d3020e5f5496209a0dec40b1943480cc3e685afadcb0b4c631c2a4dbe646d3659c8dc82017351203641713f8182ec58678b6c11fb167603a41b22f7b057231af1f568bb23e5b841a022a18e491f039c92499b960b764cb03651ea006d318200dc622060147077e8cd742ad1a4e1590b461dd821a12d041f9b8fd83e45402879143630fb7f3a81f227708d6866649266ec7324b121a01e3ea4483e3fa2a07c9d278052b525e869fdb3d0ddd81a8e60e6cc207c0d9c2c2a17885adebe602e4d4820fae48701f34a4ec0230ee20e1a14265f629b8cbf27467072df49807a20) good96 (by decide +kernel)
  have good98 : cert.Good 98 := Book.addTree (fuel := 2) (tape := 0x45955518e2cb1a61a31628a85ac09d0a03d9007055c27d429164a0b70ac6c0513c9d4f71630ccedf9e197739349aaefc78723eff61e6768c25cf80a5856aa2e79263b2631622f5ec4d695bb4e724f478b18582e475b42b21741dea89a7ed4a93e92843253a5658023ad278985835f8f53d1bd1e9e5a544a114e88968776e1520452e20c639a84888635ca471812931ba3ad476947ca4c95098c970bb2813c29e03253882e63c6eb84005fc59787bc18ec24d3ee064d8cae609296d299523ec960cd8ccec725b14807926f3c0b2abe260b4daca62d96bf78e9eb2bb93e4c0510f26489636674cc0508d111176851221b3ba554282c9b3c328f6e19566c9422530f6da4f53c294797c45583a20) good97 (by decide +kernel)
  have good99 : cert.Good 99 := Book.addTree (fuel := 2) (tape := 0x55551921407b208b8f60614ea688a75c31387c892621c08b28041577e3c32b65dd8637f824349ee2c62d26081055c3fd20f5846a61e5a070202ed6c208ae071b1289d48b2e3fa9685322b1609b1bdaa13c88b361b49c58848cd72a095bfc858f1d0d2a1ed5ea7e1e7f5870a54a09412ac4bb41dc4014a4d769aa8b9c243d94a9ab8b22a1ee2c54ed3f208ad969b12b10d2b2e3c95e85325c4e09b1bdab13c8d9f61b4976c848cd72a89640fb58f2ba9ca1ed5ea7a1e793170a54a09512abd5941dc53c4a4d2fda28b9bc1cd94a9abc722a501ac5476090806c401d878d66f31fae1e7a2da02a0c3b185449a1675bb0c934d7028cabb1c794118b82b9e5ff0e3b9f7e610a7dac797086e90220) good98 (by decide +kernel)
  have good100 : cert.Good 100 := Book.addTree (fuel := 2) (tape := 0x455565454b60286ef2a8504875d89a4e04b0fba39142850c37e45a960147a39da28f117642269124c43ef0c7e47b1749c8f11762e10b0098a3f28b40c7c1cf8c93461c7a011323f23f0af824c6da517080623073bb8782020b13b5ca5e29db8f8666af3bb5f86c203d248d02e0abc0836c10224088d324ce042180729c8194ad7b4224d84a8a4d09ee8c9962264009f9217267bfe724c44c5185d31cd92024de781255b97476d8482496828eb93249ad41230e2d4777085b05e59a2118bb5b101633372802bedcdc99b21b4929665a816b842d8203726349246b3e8b31b2b6258d59d64ed98324946c3ba92497f651669205c4d4b7ef0cc63c5b12c6e0f727a557c06703e8dc99b842492a20) good99 (by decide +kernel)
  have good101 : cert.Good 101 := Book.addTree (fuel := 2) (tape := 0x4555954c61e417cff21a7125f1d899b322b13683cb53898c39c47b672609924c5c1348d542266c44c44dba56909926ee213680f0e42afc60a4c01618c980d67413666926012e8ff24d7085b05f6df970bc2f9f53ddb449424d05d189f09e8b93432cbd3ddae26c24faad34fee0fa80b88b45f2596eb504d052bc8057c1d913c01e9f25b1d6ca4c16630c98ec06400c12d3e2614f1324c45d3185ca92531fb7537812580db47b4c7e249733ebb93370fd4126058d47bba59b05c899570b9b0225275f832803996af89aaf7c492a4480d270e5182850ec790a70145012ad1602255b21745377ab8097625bc14a67b002515c09617a06618cf213211298558e29cfcb4c674f0ce02d34b9012a20) good100 (by decide +kernel)

  -- Consequences of knowing three columns.
  have good102 : cert.Good 102 := Book.addList (c := 4) (a := 0x9ce22cb25c4859654c38b2ce5835659) good101 (by decide +kernel)
  have good103 : cert.Good 103 := Book.addList (c := 1) (a := 0x5c48ea5a) good102 (by decide +kernel)
  have good104 : cert.Good 104 := Book.addList (c := 3) (a := 0x1239ea96c8c4552ddb5caa5b) good103 (by decide +kernel)
  have good105 : cert.Good 105 := Book.addList (c := 12) (a := 0x93a7f4013494fd666abf1acc8e21a5a230634b56d5c696a471042d1183085ab6ae10b5238829688c1852d5b570a5a) good104 (by decide +kernel)
  have good106 : cert.Good 106 := Book.addList (c := 6) (a := 0xadf8aae4c329b5c9cd714b85c32297195e0f2e6a1b1e5c) good105 (by decide +kernel)
  have good107 : cert.Good 107 := Book.addList (c := 25) (a := 0x32c108018fc446b710d8356c5ed162dd5b3cc5b8f9a1eb71e7a8d6a1e2c6ad2f0adc5cceac38b91f4abd6e19461ad48b18d5a5e1454b99d55a9730d2a7adcc97185c2c48b0b8a518516b2a12a2d61aaef5b992e34b8589169714a30b2d6542565a) good106 (by decide +kernel)

  -- Five-column configurations and the remaining short exclusions.
  have h3 : p3.ok := Posn.run good107 17 0x836433208ed49b92cc35008a7282449f2894b4a72a8aab29a2e17b49e10376a020b554cfc24d0986361a00815b4ff39708e99c10b9c332f520a6a03036dda014abebfeb0daa13164b43498016a04147504493e5129694e35155596aceef693a0490d404169b07bb15a14719c340102ba93e768052afb498016a0214753fcaf2752678492fecca9bb55a80c0dd5ae482afe66d836a52b2a4d1ac2b05a81051b5219693090e020c057f8c2b4f54185afa9234c798b3680516c560e7c8cb267b0d99afa09350183d28224119553421e16a01057527ca4bd7a3163c64080fa6c50084e551556518af9f2017230a5398e459a47a7d2b41d02e96a050b95da014abf098b25a17fd61b5018a3aa2b2d2386afed287c015a4080dd49a24f93753a4286e9bd8500862b62944d8a37c0706981a7eece9bf40d9a0694bb39f99b76a061c558b193ac4c35ae0813aac233c99ecb666125e4d30ee7f59d8d16134838b52866415dad48bdc1676125e4d30ee7f59c0c5a94159595a46bb60ccdb06d40428da10eb4a7c30e2eb725986a0214e5c1e6d24188fd05a4ea58b350186ebdfc0272e0cc8032b2b48d76c199b60da94aca934018a3686a4b728aaaca456cc8a56e74d200212cd5555255d7368aa231deb4ab507a6939b894d25e08b19d7f75f34e9e3816942d9acd410319b0fe571a00419762c64eb13092f2698e0ce4cc4089f59a4cf65b343b9fd6782014ad20e2d4a049555524635a39a608052b4c3b9fd675e96dcd2082d4b3b8d39258a264149caec367cda790cc1ee9019ce5657b3b46e5c6a071c4d6560941662c9a0811e1cc8a281799297b7bb4cd0c69599f2b507336ad2d769cc6e9ed2871ba1a828375efe015971fe4159590f77026856694cd404315a8aaac8f054b35008e46edd74e619215a0bfb5c82130c57a510663521690fc618cf923cb9999b87b339a15ea6a090dd7bf80665cc66f0c51b05ce102d6a3c61bffe20c33045108191a5314c3e438678ee3f0ced7cc21a5b1cac35050 (by decide +kernel)
  have h5 : p5.ok := Posn.run good107 17 0xa3241b24c9583ea4efda485140a6fb45855b66a0318b5142a54f210359c412d8b3613f3269030a75142a5556eba981bf99f355e5b53680318757528c1f32c1548294021ccaaa52c9ea5533408774967020e2d142914c25b1da8046995df9e605c975734faca45e5516b7cd3d697bdb49aaf0e690614b506c93e450a454978ef68011ac5683e652365a580eba49b5010ce2a1064bab9a7b0df1f6a350a6ad2b78e1da4f2f90b50285aabd4172674b2d7cd2041d4a2a52a930e4d33808732aa8caa9528e6401924fc8146ddd33c9706967612d8ed40a34ca2052a9a441cb50085b2b3a4092d06211a9c05c3b48101aeaa8caa4b88e6ce0216aa797bd82cf2f8f05bc054120427be2ca8e7d01a81438b768052af9072bb60671bb4410257e8a613164b42ffac36a0614756748a148a478732280225aa4c927cbbf3b6140118b55555248f0e64527dad7156d16ec2acc6a66d2649019a4c2eff34af4b6e69cb2a02d2871ba1a8242cb5afc73350088ceaa92aa681922d2d02705a8084754112aaaa498a832b4b7f8cb6a020b658a513628efda485368052afe085a55fc15482952715c451dfb4f05bc7f2c6756f95ccf51d9659c194ed344b2172680c138d8b193ac4ce4178a6130093311538b66917b82ce635a39a61dcfeb3838b5283655495502122ad52942d4020adb07e695988a9c5b318d68e698773facf22f7059c145a955495533c586a11b50086aab6379f52627a12533b3fe59d6cab7b49e64a96a050ea5c31986a0f616e59a3daceb3cb1fec671060c6ce4fea619cd1c9234838acaaa92aa06cb547646a01055d5429545c7ea08253a8f94c72a206975e14ecc081aaa3da78ca74d57c900f69432944a69ad4082d2a80fa6c536eba730cbdad46256e5fa0a8d0b88a4c2ff8349cacaf67395d86ce1ee9019da372e35050 (by decide +kernel)
  have h7 : p7.ok := Posn.run good107 14 0x83651c22872a9b742eb4b2aeb96902149d042544f616e598f3254b5010aca82128a737e98cc77a401a8085634109510be6ea6044a69ad4042d2a084a2aadd75303068fe6a02168d91b2d2c0c2e584823f536b44ecff96761b64ad40a1d4a8e1101d54db7511a9aa260350101ae8a14a27b8018d290af35a8085a54d148198c5258a36b62bb803cccbf4de9a49a64734b068fe6a619c7cd40c2d1a2ab2a9a946e353611f96a020b1d9140aa9e8ec2d53e55f1b148673ca29a5980255631898aa254f5b3b6fe396a080e654708a34aa2ae882caa6dba88d4d51301a8080d75bf31e92941595a2e3547ef266703059d5fcb7262b0bdd0a2e16d4a371aa223a93416fe1265050b1d5fcb0d4ba6a64e0f4d204227a00d595427b5c2a8397626674cf444cf147d0d9d95fb134c9459167070b654708aacaa1f12844161dd5881b6ea2353544c06a04035df7893f4f867c90c12cd99b4d9a5129a6b5242bcd6a051695f74bc900c67511392ccbfe9d9a58347f3530ce3e6a05168d155955111d49a1a946e3501058ecbda48629528e6401924fc820197a9496aba12952aac4cec25b1da81c69953d240b2288b6d0a7b1019e5fd4016a5463728da7300263502872aafe5bf11b350e548c6a02067565609416b1d3c987689d225a3c39914306104530c69599c32f6b3321f73669438dd0d4121baf7f00acba2c64eb11ba0d71477db0628dd3edc2d26cf785c9c3270b646930538f4640813fe581015af10209357840b274c8816456ddb3c8b90067694140cad5e929a6445fdb4088 (by decide +kernel)
  have h9 : p9.ok := Posn.run good107 15 0x49f20d9042954ea5152954dbf8e5a804399410a555a941e2aa32a92359c0a4d8a6b677fadd6cf7bf99998103935546552a92aa956152d4932535a808565453e0285a7559e685e2a02caed2095a134ab23402d18667060e8d378aa8caa79f59eca624af9a80861b5e480633806bfe6a02168d081f66d117ed19a685cd033a3456d6a040e3537481888221914d7abfc52349e159ccbdf2b48184ba8c9f2a94c380d40230ea0e95519552554e05044055b3962deb671eee2ecc081caaaa32a91a2b6b545fb4669020e35684620d40212ba87f619a5ea55334239f406a030e2d9399740b0ca1cda24bc77b4018d628a152a6a5832d2cafd89a626aa2b3b529a369040b655519542a52a936a2a52a935a84161ad70418f2f20813fb74103724db0b939b040b22358da1b1023b503849eca9473200c927e4100cbd4a4b55d094c9706967612d8ed40c34ca04906c8814aa6dfc72d4021cca2052a995fb1348085b292952a9fca18d2a555899d84b63b5018d329f45816a8c2c78d204136a8e110191465d074a8a614674e4624d0040f1b3b3fe59cef74435010752929f5230a00aa4c09c95496fdb134c5ef8e69040ab506c9016aa9ed70aa565e928a9a960cb4aafc936a6a5346d20a16cb2a51cc8255f1b14e4c424675af038d4081b2a06220886450207d9b42dc799698bf524d3a9d8b1a81038d646ff50a4e4e83678b9132d317188da464729b334036c6a060dd7bf80569c62c78c81c09269030ae2120315f3e40e040748191c900a3bf10028374a145122bc459a191bab3c9993b67716dc0cf266d8d9daa98734870 (by decide +kernel)
  have h11 : p11.ok := Posn.run good107 16 0x49f24c9542955439e541540a6fb4010c5ab3c460a554b3550a554cad7b670111cd55296447a654a52d23b33d9700e665cced4ce0824db56eba981bf99f354a56966abcb6a6d00830eaaa4aa950fa50afece5f3cbdfc1707bb15a13ceabb4242dbb6a050575993e74c899e48133f09344b46f4687cbe22d077d5d9a81415b49a2bc652c82a145e32091e1767c7f330ce6fe9c9a8143556d938eb0248be30b29dc0a52878bd5a9709b6b482895ad356364a4fecb44122fd499e4bc77b443287368051ac5042564ef188c5305520a538aa104a9642e4d00ca769a0144e3499208904b6b4797bf82e7382c3446a106680305756fcb8aa104abb282094c8687da80c355584a64106887fe5f61a974d5360fe19645a07341e59526a06113d93378e16efced851c1b951037e86a209a5e0abf22664c8139f8f342ac8d66a080b8d0249325193295a59a80461d63f536b4057a4967020ea506ccabe362926375252b5e071ab26212338206cac8dfea1420e576c0db9e608276c0733ce4e836748816cd2e8eb85a5a01b6350405a6b3a454a551e2388200112d5192a54e0dca8810f17ab501095a8c952a44a69ad4022d2aa555899e132cf33269ac6661a8faeccc25b1da81469941120e9b7c9b5efa69cc8c74d2894d35a80c5a54339e514c4a9eb675f9024d2dbf8e5a81039941d36f927e9f0ce6d7be9a5129a6b5018b4a86493f204d358ccc351f5d9984b63b5020d32959d08209820f84198d485a72479733592df26650c534cccdc3d99cd0af5350409968245219691e6b40200ce970ce8fa489a80c15b415dad60f369203a962cd4040e5a08966e1eccf64b7c99b31a90b48189969b7977146b920abef70a8080bb888250b940529964af80ba3747584c6ce41024db71146ccc6629a38aa584dbe6f059e70e02061e142409cfead9c8e00133857f57690c4c0ad1082975a04c4e55793a7b3d20e0e66c3d212ce2299b19cf054b35028 (by decide +kernel)
  have h13 : p13.ok := Posn.run good107 20 0x20e906c93e455a59273f1e68010b8d042955266f1c2e4bc77b418b5456a031ac58fd4dad02a1905a0083a95bf2dca15c2ef2e4702840f5a203a0468d408174a9f15fc8aacaacc1468d40229abaa3aa9a4041975b2f2885cabf9e2972ec4ccea55e559933d1133aafc936a060b659528e641b5c821325645b905840250b957c6c524c6ea4a47a82cb424ed2367c25522cf9310919c283655bf228b2ca621083464edc3670212cd146d64a79841291e1cc8a0644c7050d043e40a3afdd9c144b551924afd693ceabb40082ba8aacaa6cbb8a16c3394da966eabb48181ba8aacaa619e0ed4020ecad8e264524bc77b43815c369031ac51559548c9561380d402313a8c961af5416ac3d81a80852760712bb2a79dbb683128e0d40625ca28d2a99586b05b8387069316a5ed2062d8a2ab2a984b63b5008d32af194b207154209570d594a590d0fb50206aa8aacaa156e641721ac140462b450ba549b9160b8fd7ac17390a8d7e6637c0a37aedf20026e38d0070ef5a01c42f404841108ce30d7aa0b72ec46cf737f81a80c527450a6532b936146cbca216a349c0823e121345ce5806a05189d06cb0f7c65fb4ca48cda6535d9dafc733538ae1d6805119d92aa70293a111482197280a108ff60b62033cbea49acda0b16f5b3a74efb68080e553fc82b5320260fa16bc652c81444f334018c568a34ba751a00290bde14834665f2fee265d67055c0cd085b359a818633400408c84d232b936148fa7dcd11f0909a1b38cc35020c4eb7e557c6a10391f9005438d56d40631aad532e0518bbcb2fe8d6965f655aa4286a34502e734fd1061c71467919a90d114ce49a0241c757f22ab2a808848d0d0e2399510b122446be885e488014c4f3439825c680510bd0569a569949199afc73350108ce9fe586a5d3548b40e6802113d86306ace8fd36da75bd29b338b62c679917a8cc0a29aa0d997b490c5b75b4185b988035018a2e92b7522b915acb987cf1a94bab9b4018a72a3f5ea14c94ea041691aed800a97d33b0df1f6a050b5506c8664219592f012f6a01146d08656492f781a9007eb35010a72e0f36920633d4029b6ff18aad19db319a438a693a962cd46af261a41c1cb4212d9e13986197280a07e30c67886fd2d2afcfe9a6d3928b38e7efb69342bd4d410265a91ace051b337385e844422a7b0b72cd2c7fb19c9fd4c3384e1c76934d710d31ed6759d60e4634850acaafe40a2df947adc496428060a40826b5bf200f2e9a80416b738f86abd79a360b86306ace2169cd9dc5b1633cc8bd466d4d740d40e29aa1f96fcc32e5014010e55a4d086544fea619cd35c434c7b59d67583918d2771beda4ebe15b4838acab812e82098fb7e4122b66451dbddab34e5a5a663c556cceb87ab1a51b65bb504059a9fe57f24352ea4aa9c0a663ff169ccc4cad28bb7fd9c105634092d2835416f2df1b3810a2e9892be6a79f59eca871e71a80c61b5bf22ab2aa1f96cb4808936b7f33e6a8b8ab8d5796d4da00c61d4555954bda4862612d8ed40434cadc980c5308639102623d22090fda40adc98ac2f7428b85b7257714dd08c6285309c88227b2f3396fe1265888ea4d0d4a371a8342c75bf228d2a94f308254c7dbf2047873228dc95dc518cf500a1a8d140b0d043e400e25aa2ab2a984b63b5008d32a4b28f0b374dec292c8ab814c57a5101887ea20c986bcced5f185a95cfc4350405cae5adb7202ee2209449854ca43181594ce4f37679fe4fad3785891990fc9035040 (by decide +kernel)
  have h15 : p15.ok := Posn.run good107 15 0x8224ff20acacb15a0acacb19a08eac94693810487ed2055184d8cf08fc5da01062741b208caa813309b40083d282122aaf355accd08785a8085a9708639101bef9767438d56d40631aa08caa9cbb79b44a2b28695029bed006316ba28654a745016949927786a0305751dc82b352716c58ce0229aa0aef49bad52b5008a7282b352c6d880540219aa08c328e3c9f14d06bf405438d56d4dea8b9a810635530564906922e42a4aad86d265fd29a56847c34b6bcfd6a0607350fcb7e4093380708812be0d33810996a46b381411a2fcc81832c1a1feb75b3c8d76d6968f6f4d40c1c9a091b8289c1767ebe93e5267114e497f005c33d2ace894d35a8185a55de4cf05ce43c90576245852a01f882e007b9324c9d5a67b10c28cf2ad2a19cce006350484ba93e410965062605688414bad004272a4c9542954a0537da00462d5549553084fa204917c616878bd5a80c4ad4dbcbb8a21446b6292f1ded122fd499ed894933c328736860b064d40e358a0915e08d6cb283951a8082e5768052afc262c9685ff586d4cfaae1a81051d4ff20b4cc9aa894903529c9200e5cc6d033a959a01062b64414814365dc50b67e078512affb19d690a6352d250e6a0603753fc92c4019650dc4906625a046d317e001a80c2574332ce4178a5751772930be0d52a1960c54dd5a55372ce9ab4c086506607096d77ed2429237fa85366bba905976332072ede6d0a0537da01862d51ea9194c548815f3c88a028e03f2880e16f7282fc26169330434d2b38639a51052bb504899ac9553814db8ba616e6fd319a6b0c1b3cadcb16909fb68cef256b19d162feb3840 (by decide +kernel)
  have h17 : p17.ok := Posn.run good107 28 0x41127f90565658ad0565658cd07493e450a952e94419552bc2716abcab90d004171a2952c9a01b6351b6e7d695af038d406169a3d4165a309548b3e4c42467030d95142a543d24dc2e5cea4b401074a823d4a8112b250d32185a9c6cc4b40183ca8832aa26a2325179b121a3261af33b57c616a040b950425949bcb8482544a4b522534d6a03169539fce2d4d4a27da80863941b24f9142994d5f185a8042e5491fa934036c6a010b4d86affc417a4bc9a323f1ab30187528232aa78e8e241819b305013309b40183d28ab55256e6dc0b0537e1a6598d9340185d2849b4a258384a143e6fcaa05a5834d79aad66b9fdfad4d08785a8185a9708639101bef9767717630cefcbbd5990e355b5028c6a823ab251a4e04121fb4816466c902a8c26c67847e2ed00a313a004aaa4f56b82c8dfea14854348161798902dcbb79b42814df680618b5d2ce64cf07bb15a24fc7633c66e76670405755fc83643f22ad4a985b21b50087628ab34a754322403e7cb5a0148fdb401874a8cb5328f1c4a170ed71c2e19d3b1048c3f62090a776281fe1157c57443342cb4516a080e8d074c8ccd60bb7d272ceff5bad9c0c3935839f23293f44d66066c64d0060f4a2ad4aa57ad290139b5520bd25e4d0061d4a2ad4a995c9b0a2b736e05610cd44006174a0e98556f416e1ca959cfc4c4b381859683a61a47b05d71ef96710ee92ce061c5a1965d8a61aee8b3ae0ef56a0314e506c93e45196507fe855f49c3c6d2d5f185a80c2e54362ab5e40825910633862605680aa4c2d5082975a0144e5613acb1042d8af28ba6284404fd13599106f6b4833632680607a514255572bebca12a8559447ea6d682f977acf7a4bc9a02bd24b38307528832aa78e8ba418373b0522b00e904beb5368040ba51559554812e0a62536130d88296690ce676ce797d9da91cfa035030716b7262b0b86306ace959eb1a5c5b1633820a6a8364084450cc8e2d9f0328351cead4041d4a2ad549b942b858085d283a412a5d61c7146732df28d4040e3a8f0e645052bf114a6556468438dd0d408165a0e98691ec16c67850a043ba4b3818716ee85170bb08528cefd69a19cbbefa339971746a0514cd27c8ab5525d28add52c986bcce02172a094b28dd4e90a5fda152031b39041082975a031302b40552616a061395243e946de5dc523ab812927f65a205b84d2d325e3bda219439b43815c56a071ac5b83586551ffc5881df9e605c88a41283aec9ad2238e059a6ffe633805700690814b506c8088121119c64c8ce500cd8c9a0081e95b80d39432b94c0b94dd44532afb38a60e89833a8c75867929658ce754beda82052741b3b186c0a9b988035010a2ebbc99e0b993ab4cee0db19a64fd84338204ba83649f22a52a9c0ae2b54978ef68021ac50222153443892ca3c2d67122af8f4fa5686af8c2d408172a4ad4c9df9e605b8372a20bf480abedfa1a88352342afc08959283489e2d4ab2359a8202e3495a9934036c6a3bdd10d404169b3b3fe59c2bd24b381075293e4559a534a1f1201e9f4ad0d5f185a80c2e5496edd6c22b12077e79816e0dca8806e425944d2f055f8112b2506913c5a95646b350405c68ad5323a0490d4d00db1a8082d357f2c544c1a9a946e3516fe126555596ad408163ac1cf9196e667934c8e5d567066c64d0080f4a2ad549b942b85cb31b268020ba5153aa573fbf5a8045a941d26e944e5e2d4022d2a2ab2a88dc0b30e5e4ea696a51b8d4aab2d5a8102c761a47b0588774967473e80d4061c5a0e95fcc2ab7a0b374e1816d5f185aaf3624340205caafe4b7f0932aaacb56a020b1d3fc98761865342f20d4040f2b0c69599eb8eb4b3a1c6e86a030b2d0cb01c5327e6819dbe03f34ad71756a040c750fc8addda86ae94410a49a882767fcb3de92f268040ea507482b53234808028020e3a2d5d6b086391037262b0b6a51b8d406163b6c2b341649a49b3dbe9396722f2dcceff5bad9c143934559990bf0a2677a954cd08e7d01a80c38b455a5948e0ca209037d4410edcbc503dd1d85b0b6436a050ec56cbb8a163d5fec14555fb85c6fb166788f68acf39c481a0180dd53d20e95fcee85170b6a51b8d45bf849940c2c757f2a55e559957e49b50106cac3f95c6801065d156664be9879a5afbfb3501031e8ad5323c1b0e401798902f264c8b381838eb65e510b0cea645299e8899ee6909b50205b283a441955280f97202637525384aa459f26212338206ca8ab55249651e1662bd2880082e54088410ccca588ab1149a5e0abf36cce0522c350900291fb68961610d12e7525a01c3a557f2dc98ac2f7428b85b528dc6a030b1d9189544116ec04a24e2b88a058dca2074995ccf3586199e7387c342cb9f16a080a750025548f8b582cf2f7b05a3455a145178be0abfeb0da837124344262c9680714755fc8364d643010431835674194c8d3ade94d98b1a9a33828a6a83676eb6830b731006a02145d06c9e5ef60b5ff586d5098b25a30e2c03286e248680514750af21640c37c7daa52e2fb50185aa86493f206c26109819cf28a5ec4ce94e202a1674be4d2cea298919d3ad9f34040 (by decide +kernel)
  have h18 : p18.ok := Posn.run good107 21 0x45f20d927c8a94aa6c71322925e3bda0086b141e21fe1157cb810c94357c616a030b95157a649cfc79a15646b350105c68ab52ac94ea040c37c7da8f2f90b50185aa8ab52a51a4e040d00db1a8ef744350185a6cecff9678fd502d0041d4a0e9156a54c406797c0439541e24add4ae18eb05b8969520d10ffcbe061c9abf91559550d33c59e070d1b2810a72c8dfea1420e576c13b60399da01b6350205a6afe5df9e605966366665591acd406171a8fd7a852d235db00152fa6761be3ed40816aa2a552a69782af8f9f4168973a92d0ad2d55a8103a5445aa51ba70c0b0ff08abe5c0864a1abe30b50205ca8ad54ab49a2c9e6c78198534968b32afc6b6a6990c2d40a0f2abf96e4c5617ba145c2cb7f0932b7015c6a040b1d6cbca216e5d8999d33d1133c4a86f67040b6507488952a4e9df6d0021caa0f1252a55088371a2fa892b40107268a94aaa40f9cc8782af9a8085a3515fb685b29e0620973a92d00a47eda0103a5444a95087f2f67010b550425442f9ba981108f7b4a3c6c96a44a69ad4082d2a2ad328dd37b0a18d6aa201e9f4ad03e76c5a156a9ab50285caafe5b80ae3516fe12656c23f2d406163b2a71d8a432bd514c4a9ff676dfc72d4081cca2ad549b942b85e87059678fd1e2d006174a0e9151a55797d15a13a77db401072a8a953271a8c952a51add0402fa8282e06d993053503260973a92d0e5eb95a0183a545565523f5ea1402a5f4cec1148da80c2d557f3ba145c2cb7f09328a88d2686e02b8d408163b974cb975ea55334239f406a36a200d4081baf7f00b8b97f2042428666721a678b3808a7283a46e32505ee85170b03fde4ce5df7d19c1053341d22a4ca97b2ad2e840fb3682b6fe4ccd7878daa652deb382871a9ba70c0b75fc64cc4821d19c0c52b41d2223c49feb00312926b3682c5bd6cf980131a8b1c95b382872a8a9532587bd6d2021c6b691aed83336c1b529595268a064a2cf99890da81451b432f6d33431a5667438dd0d4922ea1a810375efe015972ba4446552f74d96a010575078aa8caa9b14d6cf3629fd9dfeb75b3cc653a667c1ee6ce0a1c9a4a54a85744334008746949faaaf346c1620d24da00838b5546551e0abe6a01168d6e4c5616428060a724b71b338b62c67c91746cd997249a418535499fa96619146ad56d60d4040baa2c54aa7f43434808a5a83c4546953fe7cb67010e4d032203441199c5ee58b38bc8b108828967030e2d551954782af9a8045a348395db02ffac36a84c592d0bfbe0da81051d7de29a61c59b1550634a2534d6accda6cd28f1b25a8145a565ed24314032f5292d57425213e62d9d4aab133c9706967612d8ed40e34cac52360a244ba033b61abe6a030dc5 (by decide +kernel)
  have h16 : p16.ok := Posn.branch 0xdd7bf805b1 h17 h18
  have h14 : p14.ok := Posn.branch 0xdd7bf806b1 h15 h16
  have h12 : p12.ok := Posn.branch 0xdd7bf805a9 h13 h14
  have h10 : p10.ok := Posn.branch 0xdd7bf80791 h11 h12
  have h8 : p8.ok := Posn.branch 0x398 h9 h10
  have h6 : p6.ok := Posn.branch 0x338 h7 h8
  have h4 : p4.ok := Posn.branch 0xdd7bf80789 h5 h6
  have h2 : p2.ok := Posn.branch 0x2a3 h3 h4
  have h1 : p1.ok := Posn.narrow good107 0x246016b06a0bba1465599c28dd3584535079f05b2b0520bc97ae440a3a248824b58902c9b9d20587f6c20aa33e2483252349032ad5a146e9b1217bab1d42d86c2410374cd514dd578228cac3782cb4d79100952b65fa874acbec522d0a21ae34b3c51e7267939ac8d1108019a23fa0db430913e6a1e h2
  have good108 : cert.Good 108 := Posn.close good107 h1 (by decide +kernel)
  have h21 : p21.ok := Posn.run good108 16 0x104486a4b72916d6b4f3918a0089669765229ed352258ec6a020b4da67e4852020daa5b949bab5a79c8c51fa3da3401096683a74c7d715260db62069dfacd406319a5d96da23040fc10199d12c76350185a6b269ce0b6902a0d2040cba916d699ee3c3087944b670216952ec84b332c160b4cd1fa93d99a10f0b5018b5292a41131f2939135929682d42d57e7b599a1a687b3028e52b7473820407d2a28933ae08313788b3d481cf677e053ccebe6b89a41c39341595934e0f86a01164db05c5a4146893c5210bdbb46036f8680405750d496e4142cab5482e61008b2c7e7736843a7bad40825ca0a10d151c40d54005a8086a96606f83400836a86c5159a51b35159a55a34ff33b5d699e62cdfb31a0c9c6a03074d67b8f0c398f381a5a9f4ab5018b4a96e6df2d16a91a63f3b9b445d19d6ad59ac8d20825cb1066c19d3a521b3c864a667526e36ce080cbb02d1f57c6af8bb003312166842cf6d0ac3a65a81454d4ff21994555950f48959ce8705b4c18404690316a52bb076a7add37d91039cd33a3edfb6942f506d2d55405a81866540a8c9338ad423660e45fecd9c62119c7bbdbb32ebdab6a0607550d48030aa6a7d2ad4022d2a1114555950f48959ee673b34c3bd8b67830808d2082d4a57db21900a8c933e71cff66ce3108ce7bff7da443f87b3e29153665d7b56d4100eab22b67c5046b4914e6eb5e209c4b30ce0c273d98bbef6b3a469c36a07193562f4babeeb7354a0e6f0eafbbc1594c9f31d8bf5ccc5d803194290470e3866753f52ce9dd649a2e720cb5058 (by decide +kernel)
  have h23 : p23.ok := Posn.run good108 12 0x414240204846671af9da10485db26061aa10d510dd41a21ae9c338286ebde40255e2dc8244ff20a5b49a1a194834810a36a3c39f1405c0825092384c517a6c8af8f98af680512d50449fe6131e7b46aa55069021475915b3e2945e33ca24bc098a6598f15f717734d00a259a946b4a17618101e07d2206126c0419dc3c08181ca91021f217288bdfaa50c35b80823d5d7b43584c4698f3e62d0162d8ac66ef452773af24b5213829655aa416c52360a61a5053344fa886785b364ced5ff61a595de63485038e9ba515559485da66007a758bf149339a23fd3c33bf8e88676cb798d40c2a3b7ff029854f0f1315ffb8c618f3fba40c55501a9b6f60350306ebdfc0364e0fca2aacabb2128c4c1e7cda983cfcb5018b2aa2aab253c3c4c4db7b01a98aaa035018b26b288c3146e46661783d95881306db1033dc7861d44498c3396931963fc293432b9ae69639adcd2d616b1a82c2c774e41705b269420b6ea0d629a72ec851936630a42cdb00561b09040a325e18724c6630df45cd2058b95a40c9a7382c9f1acb3c86f3d679a1a32cac684d9a6180eeb4088 (by decide +kernel)
  have h25 : p25.ok := Posn.run good108 13 0x1044e7e5419591e35419591b353b2b4e929866c467b3ae13266903074d4f48125ba1f435008a8ed408ff50407d2a28d6e0b95541ec894d2b83666707a1ed305db1da51586534af9cfe69090e4d0fc812501f4a8a283d91295f39fcd31ac5719a95c1b33383d0f69456194d305db1da4203934093085c11a1d2c41b3aafa346a686508d408389ac66ef451a909c14b61206556affb0d2caef31a4141c74184e1b34afa1b66365e7ed40612eb9f9a07665746f49a635ce7335a5f4f66208f9eccabe3d9a61dec5b3830b5283a491f1e942d2a736accb652d4061d1a0e9024c42a7c676b0b58d404163b5023fd4101f4a8a35b82e55507b2252be73f9a62019833c0433666707a1ed28ac329a60bb63b485072691b6ea4bb99f7cd213f6b59e57d11b31fc1176a051b9bac8070ec9d9a387525508ac5ca6d9f12950ace0f29691d50c6b406bda404a7fb4b839e66937d1d2d2121aaa8e1102514d7c9f9a8045a359d28a2d81a8041d3744562afb104655f5de094401dfcc17e2f1b890495b7b604e485acd10f13da1b3818b5048e32a7651c20497efc10c8e2c759981f83933228b606a04074dd1158abf39c278a62f1b890495b7b6002dfd6cd10f13da1b3818b5038e328f42e54f24ca529f6f41ed800ab3f33bf6e3f660890c4cc5c038998d5b15b498e09f6a090b553c0fa4417ff029851e1cf8a5b8aea4b42e20c536f98a92dc5b12b3e46936661f4950ccad2359a585ec335058 (by decide +kernel)
  have h27 : p27.ok := Posn.run good108 15 0x55495523241422052a8f627e94c3c80d685c0792d50cd7499c1031751c200ab5c816810cb4de5f3b68031c5576ec46a63d7e55995e9b2b4ab347d690405b55465548e122ca0840193aa0824e405058e386d2095df3acc9d2c4da01829d41e275e41da4712243501072a9ff562140c4a2accb0ca59a64298eb38208da88128a63539cd4022b4a0a1078c52895141c105cd3057819a4ebc83b482072ac22d0b29432842d542cda59a30b7a348201da8284844b994a2c9816a5bdc02d4062b2a6f0a7081ed35b3357ee66696ab59cd4081baf7f00a5b8142b59ae186ffdc630b19fa6696ae7ced208227a0a1904340508d7c08a1b9440b501849ec85da66085c154c108ac5ca4e279194d82e2d201e8b72413b6ce59daa800b5040 (by decide +kernel)
  have h28 : p28.ok := Posn.run good108 20 0x20d927c8214aa6c713e28c66ef4523d037b448b1f368041ac504492a4109590f5526da90f21db68681382d40423aa084aca5aa204448466718785090203e95140c1f0ad006272aba90e880df5dd106521865f9ae3a0d0d08785a81415d440cc5088ce294ec54a933cea28e291302e47226103e600128b1f8ca0ae292202e40fb6104d22fc68648e8ed4140cea7f94555646a14cda4047135b30a4858d18b86115a846cc673cb1a403e7bb50283aae8716120938aee29a18d957ee09159445289514b8731650ed0b948319b2eb3ab7cae67064be4d12c9569a02c375efe019c70224142aa4aa957d1a352a198267021c4d552555100cc19c66d25b3010726dccfbe69335a16d27f045da80c61d4142aa4aa957d1a352a198267021c4d074a03e951482ed8ed2041c9a484378a4d5d88b5322b276a364142d40818eaaa4aab4e5250a488ac21451fea6d0665b35a81029d4e1c9a14aff0de69248252cc3d6d6999aee09350286ebdfc0398e552554a8caa9860853500889eaa32aad3949428c9ad7851846beb501849e98f560628604f6d0c708a5a5b6740b5020ce2c50b7305916824cd1fa93d998d16134c3d22567877b16ce0c2d4a4f9074aa1d52cc905cd402392aa875497cccab50086caaa3d4ac7765441999151a5ebefeb322c9816a0415951429455556a982410d01438f5bb0bbcbe76d1733ed1a81471541e2284aa9fd09a2e808746aa8caa7786ea975e9db0aabd3c0152b8a3b29707a1ed2e0f48da60bb63b493215a693abf24d2121c9a637245a8c6e52b52fe8696a030e951429454d107d4a02f4daa1d790769138d22cef65311a60aea93483072aa1450065917200cf0c09eda00c671550a5536389f14917ea4cf22c7cda00c6b14142284aa98a9e0b500862e8888021919c6dec0c170cc3a19c0825744094568e5c914244a04ceabe8d1a80c71341d305db1da40439353f31b101c3934295fe1bcd2d77049a810375efe01cc7238440d5535fc6a6a6bc4ccd404233a28528acba9634987b736a02165523530664148a78789895a5c734a6b61e662643ccd2dd1001a9b6f6035030b26aa32aa618214d4d40645a80844f6d373814909a8429c7a348409ff31081a505332c97ddb6893a608d0c54245a8202f14112a8caa82350605df448d2036deead40612ea946cc94a762a5050e0c050ce49841207db081923a3b54d22fc68332dc2d40e0ceb2715dc53431b2afdc398b28938a8629a49f7c5055f0d3363365d67b9e716d20c97c9a2592ad340506ebdfc0338ea38752555e8728a87a172a7d825054f878dcaced8c3f5a5aa24cb4b1a20e69081ca5546554ce914255519d12201433228d55405a83265133810cca82264e2bb8a6863655f70fc4e4011a8302f290c32fcb255a68064be4d00e271b9a49e883445c12fd5ddae203feac4295776d8803077d343daba2660c4938d0101baf7f00a9b811209154b7a5169365a80415b44480d491121a90980b6ab59cd40412da49f56abd0e515171e7b200818c80b5bb698a8c6cb334c14f53699fe4fad2756aa1a757f19b48486a683a51d0610a688c7b0b496d04163d5011a165a96b486249c687b5744cc0e14da869c65a80415d4332296bc99ca00ed2ab76d3153a5f9d666e5bf2d2060dcadf9cd24f44011a8302eaeed71006249c68040a6dbe891a40eb75602cd979fb50184ba866452e753395beeb322aa63e5700202222222f445c12fa03906141ea808d0b4a4f5a41029b68e1d4956c58002a70fc4e416496a4a8904d9b3b839e6693aa326d20253fda431e9bb3415868696916e6d2161aaa0f130ee8c8aa98f95c0080888888bcf9c4455abf8cda4c6cb334c14f53699fe4fad268fff5a4183536270250a488ac2145cdbcc40c414897e291830a49a0820b4e9626d17942d59939341b404853aa26747208e53ca40cabd2851a705d906c1859206561ac2926b1d816472a73348a81f6791ced8cf0c8c39a24bb693406019ea21b5261af204192795185461f430c4e1b2143fef8c298d03659e3cf8eb444e639678f96ccd0d2990d942818f53d28d144ce8e41797ceda0d41fab4a7408366b99f68d40a38aaaaaa4abd27115033e13555cdbcc40e03e34a76b2d1154903a5695f4404d2e8eae5a56477b34b5f27e6a0a168d0ccb105225fd11704bf149339a221e6633365bcc6a05151db04a0a9fabd14482a047fa9288c51299db724cf767e3999ee1b13337ee27691b8a3ecd184ff5a4eacfb34a258ec6a0c0dd7bf80569c1f9468a2674720bcbe76d17748819d3a041b35ccfb46a051c55464c729e520842e08d0a890399c57220332afa346a051c4d65118628cf71e1875112630ce5a4c6565735cd31fe149a1ac2d63503858e89701f50a811fea0d98fbc2da909c14b26a62148f776acd796a019e4324cb3c8699d67639294d214334b0f90748012aa6caa23d52459302d4022b2a004aab32a08caaa2926734365bcc6a02151d24cb3a51983155a808375efe016c7223d5274afbace021baf7f009e3800955665b296a010dd7bf805d1c08caa98e76c34c4fa886702071d49568e53265514a5b09842448971567987cf2cac6b539a81856949f20852ab58a0852ab38a0852a978a2872aa3bb2382c8649967887682ce06334a8e1143624401cb0524eea11035f27e6a03168d674a28b606a01074d4fcc6c4099848198e1ad334b5dc126a040dd7bf80731c0494708aacaa612ec6d2bfe29da8081d54556553079f36a8aed44d4042caaac954ca177bcab3ae10776957836ad208136a8c9cfcda6fd8294a381ca57ad7d5990d38cb50202ba89701f50a811fea15023fd4a4324cb38dc51f66197502cd21a6759e21da0b3c613fd690919a524ad655c46eca437a23949a5b2d696aaa02d408332b6094153d474461011fc7b60bb3f1ccd4ae6899b15644b3b7ee276944b1d8d4101baf7f00ad3b44562afb104655f9ce13c52d86f248339a9b102ef04a2092b6f6c186a8499e21e27b43670316a0a1c65 (by decide +kernel)
  have h26 : p26.ok := Posn.branch 0x354 h27 h28
  have h24 : p24.ok := Posn.branch 0xdd7bf80725 h25 h26
  have h22 : p22.ok := Posn.branch 0x274 h23 h24
  have h20 : p20.ok := Posn.branch 0xdd7bf806a5 h21 h22
  have h19 : p19.ok := Posn.narrow good108 0x2ec804316a0bba0b65599c16dd41dc51958108a6a0f3e146560a428dd2a442f253ab1028d2762090fd980b2336301586abc1036a13861dba698c30fdf9c15469869064a7ed20655ab416cabe5453507408a32b0de146e940a17baa3c42cb426b103148b429964132cf12e4c99e46d6033c2e64967651aecd31f4419a23d2adb4355e4e6a22 h20
  have good109 : cert.Good 109 := Posn.close good108 h19 (by decide +kernel)
  have good110 : cert.Good 110 := Book.addTree (fuel := 2) (tape := 0x45565549841d026a6d320e87555c1e2e98a83c9ce5a006bea26168d627c2e40d9585b1517f14342f9628e8f45c531e53d1027f59a202b4ff441237f3c158aeb9b59a23bf6b749216d6d7e7fdb11aec5b64820176c76056cd66ad829ad8e42f35c4fca50f1200c61f38dc843dd6e05361a8f5e6c634364d96241103c7d44d07c7f3f00f93a4780b22e1bc158e9c9b59ac13f6b761bd6d6c6adfdb0d4c95b63ae5d76c747bacd6686229ad8a91f35c41ba50f103ec61f3558843e40b25362353be6c6be064d95ebd103c77a4d07c76cf00f9355b80b3420bc82faae7902c6caf20747a200e685f181d8a8be03ba43760b343c5416c55f782dd24e50a1a247e1462bc642922cb680a44c6f80220) good109 (by decide +kernel)
  have good111 : cert.Good 111 := Book.addList (c := 5) (a := 0x48e7aa6d93a7d4db239ea96c8c4552ddb5caa5b) good110 (by decide +kernel)
  have good112 : cert.Good 112 := Book.addList (c := 24) (a := 0x93a7f4013494fd64fa55e36ad23306dbfca08db355f8d64ff9c036adcbf46dc11b90db22fbbdb64e72d36c8e21a5a230634b56d5c696a45f6db6c9ce486d91c410b4460c216adab842d48c0436d939c94db238829688c1852d5b570a5a) good111 (by decide +kernel)
  have good113 : cert.Good 113 := Book.addTree (fuel := 18) (tape := 0x81e41120b9005524054b59bc20bcb378103a6882ab2433ec0d4919081aae4ff8b48187269938586a011baf7f0052ecf128b939e2247276cd1e529d0694a5347d4219a2de62b4c5bd79691a8a28dc482681b824375efc01cc70be41120e947cb39df96e01199547ca864176f011a953270b0d40212eaf128b939e22472745bcc5691a8a28dc482681ba2debcb4ebe8716e070dd7bf80731c0e9542a65c95a53fb5a951025440da635390df82b4a1bfb969ae26e8dd6f6001b99cefcb7030ccac249a26f8dcdc0de041b8ecf80f238291353748b40d6f916982de061b8ecfee7cb16500bfa77dc5960de375efc65837c0eea605ca3e41d29990d9bd4947b37810396c32a8f6f865686de041d8aef9156a75aaf465a80445b421736a73c448e4e6e612c52dd4868a625ea9b346903666652facd312a39dba254cdb7373502690a0e6547c810911198a4ab4a7adc9990d9bc081cb4555593238466a6a3d88d4040e3b843c1974c8d9414302e1c28a50b2ccc919081a90cfb03503072683643f204244466293087832e991b282848c840d4867d81a810393409208fa79bc043b14e5a0424446629274d032eac7c68283fdc80d474a601a81038b4084888cc5244bd5366895336dd1a40d99a25473b75caa91696fc60ad20c1cca0e991681adf22d305bc083a96d975eb70417966f02a5acde060e9ad9d099747cb3b3335e7666a60ff48d4081baf246ebd486ebdf9baf7f1baf256ebd4a6ebdfc0eb8e1555640e947caa8b2a6ce84cbbb74c997522f3f35499a876e6a7d5ad40a0eca03ca097a0a959349ebe956a44a712d4081d2a2f93ba4a6d4021caa2f946b7a2d4021c6a8f95165554bf69ca02468d94187b846a03138d516554b342c5a4c4bc835010ac6eebd4c29dd669853b7fdc9762f73d34a307616a3eacc2d40c172aaa4aa8449552cbf916a010975c21a12dc7ae385a92fec0b76ade606a040d956ebb2852dd5ee0a48af06b348857f6e041b9f4f74f274eebd4a0397302e55d28f93d71c2d4021b2b0cad0dbe19547b7810762aba5df386d905b8043656254cdb766090e69652facd2dcd409a625473b7028732aba50cfb03500872683a5546554c26f12946b7a2d4f15069a519fe2b502071ac8a0266e683400d48a4501a80c5935df31b10d9b8edb23b501072abdd16d6eb0bf1cdcf70235ba9de5737020dd7ae4030f605c83a7087822eb41a006a452280d4062c9ad1c781a994cb135010dcfa7a031e617cb29d3a849344df1b9b81bc087234112f112393a2de62b48d45146e241340ddafa1cdba2debcb4830cc6aa92aac3f382dd7d33ddbc087254113b7ea117454183331897906a03158d877b02de15bf09b82b7cd3743bccd6f041b9f4f74effeea20be03b535be7dd22f9074a69b1a6f011c8d014aae5326a01158d0beba2af16ecbf0f2d40412daef9965aeccab303e5a80825d41b4c6a73c4a2e4e785c1c9cdcc250a5ba90c149222f3666ab904d2757859a58d5cb34a1fb426992e64edd25cf6db8306e7d3d01b3300f1f65e65d50cba7829f1a8c2f9f3523723e6a55ebf8d40c1baf7e6ebdfc6ebdfc06e8e01e520bcced14177524c22eb3b4525dd4930cbb39067d966215032b60bcc6a6bd41cd4c18239a98412635058) good112 (by decide +kernel)
  have h31 : p31.ok := Posn.run good113 19 0x2079b7c80a45f30969bdbc041b54545990a586629573d56d40419ab773989be07c60b50104d68be558a990ac3446f45cb38d4abe8d1a80c7134052cab129a8045475549555ccfb46a6420eed40438aaacdb01a8eac0a350104e6ddc8446e917fbadcc67b69a61de66b743bd816e0516a547caa952a917fbadd0ef335ba1dec0b7018b528a95323e5dfcd4022c5aef9551654b345d9a4cce47b48108d69784416e714d9eccdb9215a80c58d45860b14e1758f6e864b22dcc2ba1da81073140520e947cc4496e6f010d1db7c94c7846e0643d4cc90d725a80c58d55cf55b500866a83a51f31125b9bc04347554955002eae69486b92d4042c6af845f5b8f1e85b501056a83a5545951784416e714d9eccdb9215a80c58d45860b14b0ae876a021cc577c8124c369931eb2b436e6ab588d406329ac94a1daa093a035010e2aaa8caa387a80d58ef85db8986fe351f9d776a041a558dc280df092689bc0872340522f984b4dede020daa0e9551654b9b9b5b9c5366b3233fb16a030e355516545e1105b9c5367b336e4856a03163516182c52c2ba1da808731556fbf351df3fe6a02168d0148225549553830ce696dc90ad4042c6a118b15930bac7b74325916e95f410ccc2ba1da8147316d2e7294c11f8569459032dcab94c9a81056351f2aa54aa45feeb743bccd6e877b02dc062d4ab45ee8f977f35008b16b295324df88ccc77cff9a8085a35df2aa2caae5f4ab4abea1b690211ad2edb82dce2f53d99b7242b5018b1a822554955506e7d4dbba09accdb9215a80c58d608fc2b4a2c8196e607d44d2ab94c9a81056345866514d85dba696355e6d287e809a5a9233b5028d628126df28a32c939a0e9455564a23f55b901ba53501098eaaaa92655894d48f73d1a8c58ac35018a8eddce626f81f182d404135b0ef335ba45feeb743bd816e633db4d2082d4b6f94519649cd074a2aab2511faadc80dd29a8084c751555923dcf46a655894d4042a3b773989bde1524b50104d6bef28d6e7de682dc1ec0f5b9680cd3482035adbe51465925b41128a52ea4ea0e935f07ad40230ea265625aaee731378104d697c7c16e5a4e02d2b2a4a9a40c4ad6df20e9455564a23f55b901ba53501098ea2aab247b9e8d4cab129a8085476ee731378084d683a5545954f3ed669387a80d40434aaaa2caaf2d8bb7c127406a021c559d33e4baeeff5ca5931a0350184f2c997972920256653228ef5b8dceb4b4820a5adbe4a63c2371596ea66486a52d4062c6b9c46059766b6d33238e5c6a43ee80d5092959bc146a340520e9b7cba9953666dc90ad4042c6ac6abcda5a9233b5010d6283a5549553830ce696dc90ad4042c6b85d63dba192c8b7192c6269615d0ed408398b05d565a556493350109c6dbe4062aa2ca985743b5008e62aa8b2a6a48ced402358ae8abcdb845329b74eb7346a0309752cf2a2524ed154a4af7ad33169fdc6e44c8aad4d53e25a8185a572b595336691856e8631e4dd99bf15b98bb8035028 (by decide +kernel)
  have h32 : p32.ok := Posn.run good113 19 0x106ca3e41d22f9552a55cc533220443219a76284ab4709b9567a09c2a864852dcd5cccda63e0bdb731c22969638ec6d210338aaa32a8e58c9b2b30da36ed64146dc06389aaa32aa370a0379f9d776a261bf8d406391a9fe88d9b01b79b7a74ad76f031a55078aa8b2a55195518ed31a40467150cfb0352464206a150784ccbeac59a4103935546552a8b2a02bdea9aca1971a4080cf43081a37a7e965667a8b04cc2b0fe1bc106935546551cb1936545cb38d49fe91d9957d1a35020e26a7fa1f663ba4a6d476d91dab30eeb3482072a83c550aa572355495561f7b96ece2302ca94ad65b80c6a35549555f513b6f31ad1cd204389aaa32a90787e353d4582663d6f42d406349aa36f559afa671b7b976b76f031c95552a55733ed1a992943b5010e2aaa952a633cead517d401a8086a56ee4223747bd6966917fbadcc67b69a61de66b743bd816e0616a5074aa8b2a551955a76284ab62a2e153dc00c69638ec6d208338ad53e25aafe907b36645d669031695552554aa2ca95bc8aa6b1843e6902053d5519551b0d5d362ed88353734fa6903194d51b7aacca378ad99cbb5bb7df4ce36f041c95552554aa32a9b9a7d34808ca6b19e756a5d97eacaa375d59a2d52134c5f5006a051a9584349ccd00b2f1b97e98b34aadf7e6a3be7fcd40a1baf7f00da380f22f9917fbadd0ef335b8085a940622f904896cde020d9b991759a51322ab5010b4a8be55554969b97929dcad72523163a1b90cdd034d4625c66d65686dcdcd3e9a5aad6235040ca6c21a4e668db134ccbf4c59a4ef9ff352adf7e6a05168d87c550dd264b59b995ff434b238466a62980cd40a0e3ad43709a625fb3b74973396e92e7dadca55599b8143672080173307e40f22f9917fbadd0ef335b8085a9625fb3b74973ed6e92e672dc0636e88400b9980f202917ca174666a0106d5535ed4baab7df9a8085a345f322ff75ba1de66b7010b5281255554943bccd6e5f562cd303e33da40c5a95b1ebb14b66b2a296c916c53a02d999aa6dc533628c296e82ea8ad261edc1a8206637599d9b748a25e6e48c840d4867d81a8106dd1080172701240530ef335ba1dec0b726167a660316a501481e71b2d5951e6a1f6a020b5541e39ad202256a85b1e0a359871b70610346f4fd246dc2b0fe1bc146dd10801d2701e45f322ff75ba1de66b7010b528be439db5aea264556a0216953b6c8ed477494da8086dd1080172b02245f28aaaca8c77b951ba8ce690215953fa3ead40224ea029551655991759a5aa7c4b5010b4ae0a96666897ecedd25cce5ba4b9f6b72955566e050e65ce2302cb0537e5a51c72e3521f7406a8494acde0a36e88400ea3b0b9dc373370fa6ec5500ad28c5885b918b6ab70286ebdfc0272e (by decide +kernel)
  have h30 : p30.ok := Posn.branch v30 h31 h32
  have h29 : p29.ok := Posn.narrow good113 0x16e2b1656c1a68d5108b59be1fd6237b558806a05 h30
  have good114 : cert.Good 114 := Posn.close good113 h29 (by decide +kernel)
  have good115 : cert.Good 115 := Book.addTree (fuel := 17) (tape := 0x40f21f905c8be41b28f141134a8ac0b7010cc6a1eff169010b5544c8aad4022d2a0d917c994c1c52268162d4040e6a6bffdda80469541722f935ffeed40234aa2f9749722a505c285a8082d552246bb5008b1a9dbc9a6a01187493b6ef05813deb039c702243f288cac90f77eb5008b5282e61f3bd904ad38a4dbfb91364298a94b50fe229212d04cd0d6ee99b2f6f634b6f9606a080b1dae9fd2cc18eea5b8d57f4b4ae58946e82ef4ad40a338ad5719da8045a541b20b987cb57333690119c543ddfad4022d4ac679d5a8046a562ea1f905ca1eefd6a0116a505ca271bf6a0116952d2b30de0230e9270095d81721f96828e8d4021a9a1093c664c9b434280ab476fd151e51836e5c37e0d3a0cc099a2a6d2b4a5432f69487b38d412169a421bae2289b91b51ca9a172a26e78c0e2a79009edc05beb59af0770332cb11d69329f06d26d1a6da828719533178372fa5366921f7a6dc4d02c5a8101abcc00139b07e41d2421685ca89b9e3038a97d29b34acb11d69329f06d24d02c5a8181cd5e4027b763d6406e368d36d40638ca0e927c9340b16a010735210af2edf52cdef7054caffe9a5b9597b482038ea7b69a6e6c7f46d2d540e5a69e914b721eefd6a0516a5210d1e2212a06d480a55beb38a8a63c2372fa69e69028f82ccb49cf5a4ca70db4a448d76a09163572f348dcbd54c9a57e6bc34c4b9136e706f02d40a30e92700b59a4b3f8373450d96e8ae138ddafa3b5b95729935028657815b8dcfcd323e81d6381724f944665461edc1a80466341e3081bae2289bb56d24a96df9fb4aae5326a5b7b4ad20a2b1b0f930f6e0d402331a8cef84a65685937021af9665db3aedcc679d5a8146a54da34db5008e32c3e5109993263546a010d2d078908426c8a26e90bed2a333d76d26dd685a4c58ab35028a9693e5931aa35008696d3f3c229ba9f14dc0ffa4598bb6e9b7233fb16a050e35615d0ed402398b0f907487e5fbeb8a69a81ba6a02131d64c6a8d4021a5b05de95a80467149f20e982ef4ad402338a0e9084af2edf5299c888a4211690a747a4c94c3e2a86e31533cd2caec39a5bf2fbb4b238466a09071d7fca28dc869b91a61332a3355a0a96e30f6e0d40a331ae0de05a80435941d30f90fca1f5714d375304d2040e5a285c55a8044e543f26a06e9a8044c761f2c679d5a8046a54212c2f2dd4a7f22d1550f1662a8bc7fed2d62f4db8c54cf34e85d45698bc9b6d2c8e119a8241c747847014bef8e86e84c190cdacad0db90fd1b35028ca683a49f21096517b4a59bc0e0a9e4158372e1ca269d991d4cd267095a52a1e7b49dbc9a6a08138d64d404d24d02c5a8081cd43f24216e077c9b9bdf28a93e47137044d95666cce06d2d5de65a5ba8edb4aacf7b6a080e656c209852c8e119a8081c7421349ec88ab37e9515488b286e31597cd369c0419b49112b4c5e39b69350374d410263a4f9648ce6a48cfec5a80838d72e2e637317db269d65c26dcbe95e1a5a0a3a35028dbbc1602d4e87c83c7bd24b4a194a9c979a90f08e02983ea10ccf6ee919a1306433536d0a6943f46cd410329ad5de65a5567bdb501073283a7de245da3149ecceea960eb3629028f82ccea654d99c5ea7b30f7634694891aed4102c6ac6800da5c1bc0b50106b2fbc73b5652969b8332ad2c51a551f0491a6f27a6b338bd4d668bef84d33ddf01a519fd8b504871af7a5b08e82926599b4ddc6dba55b8b418a98bed9348af9e466702ad2d2be95e1a62bb4134b414746a0a0d4db0066a5261de84a4e314cb731aaff692efbc4dc870c9da8186b16ee6f2374432396e1ee432ddb0c631ba0b770b50283579806991f595e0501d69a0f1cdb7ddc8c26f2a17a8df0feb11bc4134b37828) good114 (by decide +kernel)
  have h35 : p35.ok := Posn.run good115 15 0x30f9078aa934ad0ea0934a35039cd5ab4731a8084c775f2aa32a91afb4b50ac3f86f0205e57a8b04cd084819990f1c73525a4e46a041a4d018a167316a01151d5016548d8025a8561a237810e26a4d50b295cdcdadcd13d01b919fd8b502071a83c550aa5723554a9525a4e46a011a4d552a5487e839ab0d08835010e26aa8caad9114655631b40a96cb62b4a1ac8269041a8dd7cc99f986f2a6334ca6a0649aae82a635020d0eaa2b2a0cacb4de3e89e1ba3843e3316dbf96f57779ed40a2a5bbacab0a1ba9df1444bf676e55a626d2b3b461ba4b99cb703073280c41734f1329f06d26d1abda80871955729935008ac6a2aacac5fb765546fc30a8ce55134b1246f69357610d20a271b5d2c49914456c94d576f2642cd884ccd5322da431bd4b32b13586e4cc5e0dd20b485b8241cd49f28832a90fd2935008ce283c59d287e839a80471359d31d2d25b8a77fab7010e46f7a6aec0f14ed4cb92aab4b2add1bfff1997e6bc34c5c0f36925fbc4d2ab94c9a82056376c805956e586f2aae9624c800ef69a58d001b4864b216e061ac5ef4d964642a3e0ee4d30999519a07c67b4a1a6e46925f1ecd261edc1a81c66341e2aa32a8561a237808e26aa8caa5a42b2d27e75dda808723496901370899bb6f3379ded40634aa0e9a93e64c326e9a40472555465519bcef6a011a555519548cfec5a80438d48359daec1f9f466a7c4ecd2f51609992d2723521e38e6a061a4d6e589c5041691ca48f98394c9c1456e6aa072d312e44db9c1d1eb4827c186e080d6527c82e595c6c296eb2ac2836f92cd2209385b8104e541e2ef943f41cd402389bbaa6b0a517bb5b50899bb6f031a55455594339de19a46fc4331a81ce6ad5a398d408263a95572da559651b4a3dd1d6a030d35078bbe75f361e655a438051330109cac212066643c71cd404349aaa4aaae8d5d148ff5fa662d362acc8e3971a8106a3558aa5499f986f350324d5741531a80c68741222f91f0314de0224dbaf984240ccc969391a808693484b38331a81ce6a02131d77ca1fa0e6a011c4dcc3bacd25b7f21b8dc2cb349dd2536a040e55dd58d85102426d76ee4223743bccd6e2fabd2cb743101aa0aaea35038 (by decide +kernel)
  have h37 : p37.ok := Posn.run good115 17 0xc3e41d242804ea8711ecdac379a984e6a02151d0449a81ce6a01131d024b409086a011a1dafcaa2b2a072c46df72d449a8082b95d47f1b3021cdf666d556ad490c8bda81054d5106556a87346a74af46de04386ba642b4a759709b73414746a030d4d27caa34b2050210de02329aa8d54b31a2852c90f1c735008d26b3a76c805956e586f2a0c9642dc00ef69a4106b15546551f9d776a25a404dcb48565a444cddb799bcef6a051a556e589c5041691ca5b962f1449c1456e897226dd43c4a9b9c1d1eb48386b2a3e41b3baf5d949b96271455a4e16e03138d074b7e521935b5008e1a9af1ca29440a74d4195969bc0c54b5455592a7c115236aa18d369a9c198c5906351a81ce6a05131d433ec0d4021c9a04906ca324da357b5008e32b19e756a011a955155656ecbc8aa941d9151b7c9669afb802d26738e9a4144e545d490325a443b296cc2a450d84a48a1b364914692bd5692f750cdd3b6e39b8f28c1b70485a6a3e41d2cf14864d6d402386acf1997dd2dc4501c5b808725554955107ed42922b922dc75c4bda4306b034b19e756a051a95d9114655a2bfa4a85d490326230b8696aef32d24ccef5b8185695549555e62494dd48550d2ed019599474b5b32264556a051695674aa2b2a8b4a38d402236a3e89e1b832b2d37abbbcf6a03152d27cfbc48ae48b745aa426951cea2cda38cb1a58cf3ab5028d4ab6aab56a019860d265cd7da521917b5020a9aeeb2ac28c86f4a52dd4ef8a1da5f13344bf676e92e672dcb3b4a9b956989b484073283a551955188ab4294a61cadc3e893d99a6ca0b5020acab7e55195519caa26901138d019860d290c8bda80854d6bf2049175240c8d98548a1b09491417ba866ed257aad3a0d9c5a4f014fb70385a6962368657b36b0df14d6b9bcd4c2735020a8eb7e521935b5008e1a8226bf2ea3f8d9921917b5010a9ad6bb786635039cd404263a243f09b8dbf5234b263546a030d2d044b7e455559685dd16945e190d404349adcb138a28789537383a3d69030d656fc8aaab2d0bba2d28bc321a8086934d8056b500863ab7e40928bc321a8046934da357b5008e32d7e5b555ab5008a9ab3a55159560505d4d32e6bed2daaad5a80c54d59c7ca22b47458f80020002022e4cf0633499f986f021a1ddd655850c21050a1ba9df1426b2666e897ecedd25cce5b9da5f1332ad3136959da54dc121ccadf9546555bacab0a3507f7144b25586e8db542cc08272ba83cf8a1c41adb7bb483b6f4864d6d408386aa97769ba224b7378636b86f8fde58de081a3a0d947c806fae45c1e8b1f04444044485e8f2bb2a7680cacd991759a51322ab5020b4aeeb2ac2859da54dcab4c4da40c399455559006fae45355c31f004440444899fc4e04d2f74fadc04296a6dfa91a5931aa35010696a3e5bf2d90038a0d4c2735010a8eb72c4e2861a5a851270515b9eaba7b344b9136e70747ad343c4a9b81c35951f201beb91707a2c7c111101112171482e149da032b32699db66968686cc899155a8145a5659147b31b46af6a021c6500df5c8b83d163e0888008888b048eeb2ac28d41fdc50d822e0a09f3ce374b25586e36f92cd31b6a859a529d7348824e16e09139574af46de90c9ada80870d5c551f374232446f8f8e30df110c69bc10387582bed1414eff56e8e9692dd092689be370a037828 (by decide +kernel)
  have h39 : p39.ok := Posn.run good115 22 0x93e41e28f9074f38406b5d34ba5bfb6f021c35f78e9b8332a689ea4dd3ddf01a5c5ea6b3233fb16a588086d317df09a41c38d62191cb73cd888690215a5856776dc2b0d11bc08713510a952ae5326a01158d47cbf1a3f29433ec0d4041c9ace9044e403182a6a0502d2b3b485bb50728b4b7bc17698247a2d26181c1a41c4675c0ab4b497b9d26ed06e72d2c0e369a5a0a3a350286a6d74b1264306054530c93bdb8bbef13721f2326943de24d2192c85b81c6b141e30f9258a88ad9295626d4dda53471a56fa9734b210af693a0c46d20c0e6aab94c9a8045635549551e54ba693d6db2d404389aaa32aa527589482f95b4d1e17ac53accecdb8d4286b48a9a4266433ec0d40e1c9a0918b3ca0d2ca2ad5a8085474d468934915c916e633cead406352b0f9946a65659190aae5b19b4b83a3d69434dc8d3270515b81435955199960b03c6664c6a8d4041a5a0e96fc80d8386350a886cc90c8bda80c54d551955459e506901151d4c2fe2ccd051d1a80835341d2aa4aa88ae48b74015b166633cead406352ad8f5d8a44073537219f606a030e4d1a88c4dcd13dc5ba0a9b8b4987b706a04198d87caa952a897ecedcb65b15a64b99cb7018732a3e5f8d1f94a19f606a020e4d074aa32aa6e4182d46a6139aa2cf2834818a8eb664d6292f73a4dcd051d1a80c3535df2182744a6bbd4d371b8596693ba4a6d4081caa6bc728a41425cb194ef416e471cb8d408351a09187c83c519fd8b500871afbc68cbb915577a9a6e27fc96cc065a85984ef5734df27ec693ba4a6d40e1caa3e0629bd659a8b501093682e61f35d2c49910f78934810d62c3e6947709530ae876a021cc543fa34d40222da0b9840b2b8d852b9624ea5a27984a87174a949a8aa569615d0ed40c398a93542ca6c8fbc14655e5c6e0cacb4de082a5bbacab0a12b3c094988a0229d78942ccac863da49f3ce374b1fee6e3519b8d2209385b8244e551f2aa4aa976686b7278f626644c8aad4062d2a0895425145dcb21a6f077033010e32f7a6e5b19b488b0436693828adcdcbd69a57e6bc348286b2c967f06ec60934cc937891a4a5b12b355a5956e55ca64d40c2b1aaa4aaa1f287f469a80445b7759561413e79c6e581766d32c7fb9b8d466e348289caeac987293505e2d2f57009990f1c735020d2683a551955081f416eafd9bed4d36505a80c56561f24f9e71ba58ff73757f81f6a03139547ccebf3f6a3ba4a6d4041caaa8caa8d4c2735459e50696e4182d4062a3a41fb50a6cff3a948281086f03194d87cc7a55195503a47c0c53780893682250f1c735008d26b275519556e2cdc5543ceaad2040d3a9cb54592955a6156bf82e669de056d2c98d51a81434b651a996eb7d652ce9f58cc2a52919af0a36333414746a050d4ddd7aeca4dcb138a2bca331562fdbb2a339544d373dc3da427edb3755a4e16e36def2d2f20ac1b8284e351f20f155255453bd05b91c72e35010d46aa92aa4f1ec4cc878e39a8086935549552280e66a01198d44c8aad4022d2a0f155255453bd05b91c72e35010d46bf1a3f29081592de042c6a091078aa92aa29de82dc02351aaa4aa91407335008cc68f818a6f01126d552554878e39a8046936102b790cda6bfc0fb5010ca6eeb2ac284acf02524f9e71bb5e250b32b218f69963fdcdc209385b8d466e348409cac20775ebb294b732928af28cc551a6fc54b1253094959d4166b9ee1ed213f6d9b8dd1be34d5d07d6e36def2d216271a031ae9624c98bf6eca817cada6b1c723696a9916d3a53471a4e8311b4c82d216e019f42dc120e6bbaa6b0a74c856949c3bc66eba6ef4dc2266edbc146956e894d14ced88d6ea778badd0409e1a5b1a40b5028 (by decide +kernel)
  have h41 : p41.ok := Posn.run good115 13 0x82e49f2a8caa95159531248e6934b4ded4040e5a351189b9a27b8b71eb0426930f6e0d408331b0b15525558cbcd8a96de36b48e7fc1690309cd2cf11cdc457245b8d4689349c863a69633cead40a352b0f9368e12d28e3971a8086a3593ee694c20bf86909fddadcb6678da49f6693313e44366368d5ed40e38ca4f90fcaa2b2a368d5ed40238cb09995198c3db835010cc6b72c4e28cd323ea5b63feca9b962f146d98ca2a93828add43c4a9b9c1d1eb4e6403869897226dc141acb0f9858a33fb16a9637a6cce2f535980c38d76c80595374da44dae9624c9a65738aa19277b71a89f169438666d25df789b8206b141121f9840d30e5a51d32b9c5553a91ca4d44f8b4a1c33369330b66d40c358a1c188dbc0445d43f25d1acda80415d6bf3b6402cab34c8fa944b9136e030d65ef4aa32aad72dd6cc0225ab4807315e105fc34cc0e8b66368d5ed40838ca41fb50a6cff3a949947376918b06cddacd275ba8b4a0b70281086fafd9bed410329bbaa6b0a4c455a14881f416e36f7c4d291e141b9a6ca0b5030 (by decide +kernel)
  have h43 : p43.ok := Posn.run good115 16 0x82445f2824d29d5b67332cb3156a0215a506cc3e56598ab5008ad2c153716930f6e0d404331a0b906cc3e58d57fb4808ad2977de26e011ac555ca64d4c25ba9a80856347c0c53780893682e61f20f16bc516d4021c6a192c85b90f789348f4e276e031ac50789dd2536a010e552b9028c8179d6db87c39537818a368be41e2ef98f8e30de3dc249b8083874555650e8a0b6936dce8d2804c1da72f3233502038eea0f3e28d41fdc5058ed65b9d2bd1b7bfa002664864d6d40c386b1e648ca5cffa114a4db8f6a030a6d07893e61f287bc49a62e079b4810d62c3e4962ac4da9b990857b4e85bf069815ad8d2b7d4b9a4141cd58cf3ab5008d4ab87ba56655ca64d4042b1b0818f3246539fdc34a98de2b94ed4edf2a386b4cd26d2295a60a9b8b4adbf2b6930f6e0d412331aaa352a2905c2944431a6f6bd69ad4061c3b1aa211a427f76b76a46e069968686cc6d1abda81471941e2aa352a2218d3780870ebbe741e6c141a81926a021a1d10888920119a8c276bbe742e20b4808c668bc59b2985b4b4dcee822d99b737a34837cac66212d04ccabe995a5b7cb03504058e828acab56a8a551665a9a595ff4348352f66664708cd40a0e3bbacab0a34795d953753be287697c4cd25cce5ba25fb3b72ad31369cc8bacd2b3b4a9b82439975f22f906c987b706a01198d0c6954dc020e3a0895525554e4a8d8cda357b5010e3299868263ab4b2adcab94c9a80c56353c7b133618d74690e040cccfc6509b90f1c735028d2682e6bf26d1abda804719526a8594c680176e8f1f30dc195969bd0b59fb5028a96969fdc6e5d9a1adc911f9da51322ab5020 (by decide +kernel)
  have h44 : p44.ok := Posn.run good115 21 0x81e41b21f9044b72bd02843f41cd404389aa2aacae23e115219f606a440a74d5270e65a41039363400bb70fa2786e0cacb4de062a5a0890fc802ad270e80acd243c71cd4882b69a8086934055591aa8de6a011a1d51556595a838a91811034c9c39969030e4d29dffcdc6e9d21a4080dd43f21c188dbc0445d401459372bd02829de94dcb88909a80c15d45f26c381da80449d5156691ba7b46936f2a4d40416ab831b0994d6117351babf06a03072d0fc802ad2338f90d2804b2da55fa7f3481870ecd6d786648645ed4042a6a1f9024cfba8266cdc7e8cc878e39a80c6935455595c47c22a460440d3270e65a40c3934092a8caab27dde1552ae262a014f40d27e7185a473e5c34ac83e16a0614b5396326ca9375c1a4561a237a1fa0e6a041c4d0045647f1381363e38c3799c7c869030e1da55698546dfa91a60a6f2b4e68be56e121f84dcc98d51a81834b43f20b90cc80aaca6fb9acd20224ea22ab48cbc9a350089368a67097e5a9a2eeb56e6563d6d40625cab550296f4852b25554b3f5330105a684271b517153414746a2f73a4dd9d3eb1992a1e7b4adcd1c6993384ad20e1a9b1f1c61bdc551f3744431a6f1ee124dc081c3a2990296f5434d70a8e56e8aae19f4e6e4a8096d20812da2aaac8bdce9372543cf6936af98d3a0dce5a5a0484350286a6c99f986f633716d26a0649a80c68745f3a642b4a655662b70899bb6f031a55b1fcb655950ab8aa8df86156541a02a638e46d320b485b9589b53731246f69357610d2120e6a0b917ccaacc56e113376de0434aa02232a93edd329b79526a351c74d40616ab4c4d88a6aec6914d055df6e99ed48cc102b25be5045735030b1ab72c4e286eb29c5172de70a761f803304fdb66e790560dd569385b8ce551348406578140338e27c82e43f2e7721198043534112dcaf40a10fd0735010e26b72c4e28d87e00ccf20ac1b8ce55134d5a4e16e05138d05ceeb2ac281049c2dc6df259a40c4e541721f909cb19bc769587db6d2e02b99a40c38d45fe0d32692211695f4af0d2d051d1a810353484cfd3348e528668ee3f4dc6a0739a8104c743f20e96fca663b36660c39ad4041a3a6d1abda80471941d35f96dfd845110c59198083475b66cd140ac3446f43f41cd406389a50dec8ee8ef2968afe92ab56a8a5595b914aa25fb3b70b7167666aef32d2ab4c4da69b68534a7c65a6e59da54dc161ccb67f9d4a462c1b3729ab5a6ea2d282ddacd275b81408437830ca6c3e40c3ce1552554754975ab2f0a9348101da8f21ca6664bf52d204193bbacab0a28ba92956546e52a92e672dcb3b4a9ba208abb344bf676e55a626d388c2e1a5abbccb485073281879c2a8caa9a441934c59dd56a0203cdbb90a2ccc97ea5a4083275b9627146cca902aa403745512e44dba87895374995d56693828adce0e8f5a401ded34b1a003690a0d65f78ded9cf53d3706655a58a34a9a27a9375e4f4d66717a9acd3ddf01a62fbe134a33fb16a090e35ef499f105534cb3369bb8db74ab716831517b9d26e15f3c8cce055a5a62bb4134afa578696828e8d4141a9b5d2c4990c181514c357105547f9f4ab0c93bdb8248beb321f23269ca9b42cc3d3875998d57fb4b52473690c9642dc87bc49a4bbef137070d628ba92064b89a185310c8e5b9d5b673341767c6926677add05de51a6ee6f237040657814035a60fc83661f3de933e20aa7b8b418a9c0ab4b4afa578698aed04d2d051d1a81835345d490325dcde46e26677adcd491cda58d57fb4828ad2f7a482d2394eea2e82ada9972556cf048aa25c89b7383a3d69634006d343c4a9b9859b4b4afcd786925fbc4d2161aca5df789b87a70eb3064b216e8b81e6d30c93bdb8146b141d208aac952eed370f49ec6f8fde58de061a3a049686940d402163adf90e42565295572da455a19b3235a556a040d356d9b345072c64d94561a237a1fa0e6a041c4d27c83a5bf283fe49b9830e6b501068ed9fe7529050210de04329a0e90c9642dd1703cda619277b7018d62b3a42d204943de24d208fd2998086b15a0b13350088ba8ba92064b8f428aa4886c14cf28c1b7294863662f750cdda0d9c5a7495eab4b6b39a69090b4dbbcdc0c870d6e9a427f76b75e0ee066368d5ed40a38ca0890748125178643500868e82ac7666368d5ed40438ca049ef4d73fd62a6c6092d4833c71a40c62d5b962f1444b9136e93828adc80dd69a687895372fcd78696e5eb4d20e1aca661a098f1824d3324de2469d661c6dc878e39a81469341b30f9455594c8c799361f1543732bb0e69d55decd2c8e119a8141c76ee6f2371333bd6e82ecf8d275c4bda4105694122ea4ce18d21917b5010a9a82e4f199326adf52e695626d4dc060e6b0f946497ba866e3f38b4d2b7ed61a5b59cd34d7dc3d69050b4d258d134972ad0b7e0d2ac4da9b96fa9734c0ad6c6964215ed20c0e6ab6fcfda4da357b5010e32907ed4298dee68526a3449a48ae48b7319e756a051a9527c82e441270b71b7c966902139505cd3c4da357b5008e32aa92aa3ca974d27adb65a8087136b97103747a24e66633cead406352aa8caa9c5d90376b971d668b81e6d2b70b0da4106b171d7db14dcbab26a74af46de90c9ada81070d41120d901a9f46aa379a8dd5f83501039699868263ba68b45265c0098ca77ff372e16ee6a356ae0d40c06ea199b7863654ac4da9b96fa9734ac1c5e6964215ed20a0e6ae2a8e9ba4cfcc379886746a350324d408343b576078a4e1daf14c967f06eab4b2adc672d51a557299350306578140358e (by decide +kernel)
  have h42 : p42.ok := Posn.branch 0xcaf02806d2 h43 h44
  have h40 : p40.ok := Posn.branch 0xcaf02806b2 h41 h42
  have h38 : p38.ok := Posn.branch 0xcaf0280794 h39 h40
  have h36 : p36.ok := Posn.branch 0xcaf0280791 h37 h38
  have h34 : p34.ok := Posn.branch 0xcaf02806d4 h35 h36
  have h33 : p33.ok := Posn.narrow good115 0x6eac7e286460b450a86961b838e5db7153e4d6e718174dd0feb11bcdc249351a9ae26a09 h34
  have good116 : cert.Good 116 := Posn.close good115 h33 (by decide +kernel)
  have h47 : p47.ok := Posn.run good116 23 0x10748124172002ac8e9a002ac9c9a0790bd046de622015a8081d94956a92927696455cbced4622105a80c399701d47379ce2066a0209b50fc81e557329b4aae5e76a020e65155564c0dc49aaad578b70107468cd3376e7940fad4040b6a1f903c9888196a010e6533c5eedd1b54e5bc080ed43f2a2aaca293f114c11ec56936a88cd35624c5b8106a34d421d3489e45d6a0211b547c81e5df30cdaadbe8b61737414aa96a030ec50bd046de635b65a8081d96ebae737c6fbe56f020ab56d9bb452c2f428a4d465b3498abc669ad719ccd41978dba1fc923703868e81243f200b2c9c9a2aaacaad578b74517566e020e8d255aa4ab979da995ff4349888416a030e6539c40cd402136a1f903caae6536955cbced4041cca2aaac981b89354517566e020e8d19a66edc020b6a1f903c9888196a010e658daa72de02076a1f9885786dc279175a80846d58ea373547f9046f02071d0fc81e45555918aa9628ab4912dc770899a80c363455559555c096e25957ed404171ad367d1a80439340f2cbc1c4a5975f494aae5e76a030e65030a2ab2a4a4bd0dc74a699a913502b50188cebeb3ac298246a0d213e7bdb9afc54b4aad5076a05166515556556abc5b981b8935307f7c6a030e8d77ca486055212ecc4dc5f8fb5b832107b7c14aa96a050ec5ac59aa5546fb90aa6328a28e263646e9541d4d2aa6151b81834d40f22b3548ee113350086c687e4ee98335008ac685a46f375d739bc042ad4e194814df50ca6f0213a5c07fd0c8c96fdca487d8fb7233f9d6a04073577c81e46e579149473f86e45832ed40622ea06103cb1d46e6a01071d134dd1bc769011a8d617a14522dbe5535abc6e2a99cd7169681688d3748295a626a99b74125d8690813655216a4a36cf990a925dcb149214376e65e78edc6e1659a55a84ab48a116a69adb368dc121caa1f95155642aaac8a96c0379468496e5a19fcd40619aa61ed71aaac498b718c9f46a031a8d155564a2aac847a3d372af5fe6a0213c560fef8d4c33851a981b89350187468416096460f8d4c60872ddb98e02d35020a8e81251f22f9255aa50b6ef1b8043474c6b6cb50083b28bed4b6ebaeb9cdf1bef95bc0c2ad45555908acb215ff22de0221ea2cd569afbfab500893a81e4f2581b5008a3a9ce2066ac0751cde04136a2ab34ab166a9551bee42ac4c6c8dcaa6151b81034d5bf2079044d1bee42aa406f252ff9189b872c12b4ae191e6982a6e2d20c331b0fd1c1bc0448f40f2d7dfd5a8719fbb701093aeb222a6e7940fad4040b6a079155565569225b8ee113350106c6b25bf729467f3ad4040e6acbc29ca4e196314c2f1926eccfffcdd1f4961bc1438740f2ef9155564c33851a8045476ad578b73037126a60fef8d4061d1adf9155564950cd5a404693668f02b309c0386eab4912dc770899a8103635df2061b13592531354cdb9b2f13b50189b286420f6f868a7add052aa5a80c3b145f2ef94a8ac6d2b70a65a40836346e57914a8d70a646d9bb452b9a5d9bad0f9eb3415b896a061ac537351652ed7a25995495a37233fd96a040e351bc81e4272dd6538a4c3dcc350109c69feab769320286dca15b85b80c32742722aab2ad9f321524bb962924286edc022145a678bba34b2f3c76e060e55084c155bf6a310224d404278a70ca40a6ad244b71dc2266a030d8d0fc9c32c6293ba60cd4042b1a5790188aaaca555170d4021b1b1bef95bc75491b75d75ce6f030ab55dd8849a938bd8a698d9d37152d806f69bf6ed40a19aa1f9b1e3805477b21134f83a73489c0ec6e7fc8c4dc0a331a4ff6914ae8da794383637299541d0d2b9a37db8a318c3759fd8c6e0715356fc8424555594149416a010ad56eb1ac52fa20999aac48eb7187b986a04138d155564234bea27300b309e45d6a0211b5361bd453149f88a45e333335589316e30f6b8d40a351a9ccb395c4c6a9948f0b21660fcea2cc27d4cda4d47d134917bb76ea900c8dd4ecbfda8243656295b51485ca7a6eaf0642dca4a389bf3198bb5028 (by decide +kernel)
  have h49 : p49.ok := Posn.run good116 20 0x49f2df903c87e595b37349dd3066a02158d15556436f789b981b893501074690de426e44333cd40424da0790fcaae55a6a01158d356f44d50fd1c1bc0848f40f228b549b1a1f93ba60cd4625ee1a8085634555591880fc6aab5772dc041d1a54b971bce97af3526640e6f03125d03c8aaaca624fead3320ee9b9174f3b501874a9740f1690e67aede0424eb965cfca5c1b1b948280c666d257aad2762fbdbb2e3413768367169070b4d03c822cd23b844cd4021b1a1f9c75fbc5270cb18a4ee98335018ac6d7e6ffebe14c59ddf69bb5840dc868055a8105694092c0dc49aa2f7b8b4b07f7c6a030e8d044ed8270525d9a38ddb0d5099839cd137c319966f051c8ddcbb34556cf990aa6328a28d0418866869072d2acf37dbb5f811b70389a682243f2df942f83ed402392a36f76db8f749b350108bad7e5bf27a8a75a8043a54ef64226b8363729a4edf6aab844e5a58b997b49f074e69b3fb18dc0e2a6aa42d49468df7215520379292a51d6dcff9189b872c12b4c15371691381d8dc10331a57902481e4ce708b480871ae9eeea2a5cda44dd2ebe9db8e930134e8fefd695de84cdd746eeda41c2b342d258d4754b7483926d4d7f863441604d408319a1f95155649110e9a5a6cfa35010726d1bee42a946d06ab480de4a4f5d0d34dca593697fc8c4dc396095a44e07637040cc6b9756e6e681688d2883761a6e9052b4865e1f6e89aa66dc0c26ca1f9004564d367d1a80439340f2ab979da8043994af285b60da80458d58372b14e52a80641dfeb4dcbe3771a8104cb40f22aab29bf2882c09a8046334ae50eb34c83ba6e631b82d47a8a75a8103a54555590aaaca0464bade00e849a80870d583fbe353257fc6a606e24d4061d1a9cca8590cdbc131b97a5a6e64d23cd40816cadf9105565b97668aad9f32151d72d6693aec2cd208269a0490fc8aaab2370b2cd2021cab1b54e5bc040ed43f2277dc5a6ed82c370108dacb30fd6e44333cd40424da2aaac83f20886b9ba2f102b50108f287e6ed82c373ca61d6a0211b52a5cb8df5e0f55b9332073781892e8424555593ff30266b95402d40414eb5c4b75b97c6ee3501099685a6fadb2290b6f954d441bb0d219787dba26a99b75cb67f6a0613650df3d052cbafa4a76fdf294d55c096e06326add5cb925b93a291378385c687e4115594319966f0e7344de04391a0895155657482c5a523d6c350105b2b07f7c6a606e24d4041d1a0491555643ad1c5a4fa890348106cae9706266d623e6dd6831199b393cc3334d9f46a050e4d05c8225a451f349edd1c69020e4dcb2e7e52e5d8e598f0c793495f8006642f83ed40a392adcb138a5a3bb9b740d35e6ed87e00cd053795a4c3dcc350309c681254f22aaac92a2b1b4a5433569020d8d65096e53538cd18cbc229b72fee5d693741ead28cff65a81838d4555593be5174f3b500893ab9860d66b0a8aad27a8a75a80c3a55399672bd87959693ae534d3b993c99a7dd413354870666186b84ddac3c8db9a3fed35048d26a57af86e123604dc2134b9bcdd5e435020 (by decide +kernel)
  have h51 : p51.ok := Posn.run good116 20 0x8aaab203c87e5455595af0a129b7b9c25230d709b9ba99b34a46c766a051a4d3ba60cd4022b1a1f91555946e6a2ca4db99594ca02b669467fb2d4081c6a634aa8a065749379dc2266a030d8d00552461ee61a8044e35bf35f930f730d402271a94f07ca44fa99b48a170769a900c8dc8b8adda81436554295d51bee42aa5564855480de4a68ee6694c153716982ea8ad2ff9189b84e076372386766a09198d157822dc4b7bb1b8086e969e0187b07e4092735fa9a7366ba331f9be269d61e46dc08349a061a5901aa6a49da59141d94b235fc1b69612e7ad2ab979da81839940620618b1880d402349b415735b919fecb545a6446a030e3504435cddab43c5a4086ea85d018f307e49f28cff65a80438d40f22aab2a96406a9a4878e2947369c5247263d988bddbb72ad04b69310f0ad20e1b2b169471a9572f3b5010732d7d99229af5f645376c161b8d423634820dd50ba031b603ca2ad3230f730d402271a1f9515564dd76f14ed785094dbdce129186b84dc75ca69a6c2956b4b7533669071a4d7fc77a52774c19a80856341d33f98ed8a2dee16df1b8085476bf2e0d8dca693b7daab1732f695c2272d367f631b8d3085b4830a9ad2ab242a7c7cfaccff9189ba0a9b8b4c17545696252f4d303d7fda41c66340555932ebe9291a902a9a9d1489be080aeb50205c6b0e46a2904381cdd73e515a61f41fb72196e469051baa1777407eee969e0397307e40622aab292a2b1b4ca1eca6a020d8d373516526dccaca5da134b7e676f36e70fb52de8cff65a81838d40935f6648a525427356b0f236e499f34d408349a3d21ddb8dc391351bae6e6a031baa174063ac1f9455654aaa78ca16b6f7943bbf306655aa0ed4082cca08acaade5bcb3233fd96a020e350df3d0525c19fd990d00ab5018dd50ba035a60fc8184004488d08e2ac4b12901119d9fc987b986a01138d082c12c808f62591afc54b4aad5076a0416654556555f9405842d4021b2b9a4525b819001b7810b1a83a40c3a9d901a819001b7810b1ae8379d283a964cd3ac3c8db8eb94d34eb30ef6e051a4d65e0e25270ca40a5983c03721493c6ed4c1c0dd216565bc186ea85d019d302e5155954fe68df7215401c9f663d7434d372964da410663585e8514df5b6452a36e88555e8b3d99cbab737340b44695d6f80d20e26ca0310556945cdafc82f630666d90d8d404239adcb138a42f411b7b5552b6a03076545565594f4354cb6127b315d60f66777e60cd082f41a556a83b5030b32d1c42f51dcbb3455b5c568ab457bb9512670f661060aedc6def89a4dd46734dbd47c6e581fc6d3999051a42c6ea85d01acb4fe409230dafca7588f9b73457e06a030e4d04487e4c554b140cd5f26f021175afcb83637295c2272d25dfabdbacfec6372dc27f69051535336f04c66640898e3df49331dc2266a310224d40a1b1a06165d7d252ab979da9afc73b5018732ed73014ec07fd0c975d6219110de434d8e83665438d54d50bf36db811131371891de6a090dd25ac0678c9cb4a59185131319ba608698bd21ad26bfa99a9931be35030 (by decide +kernel)
  have h53 : p53.ok := Posn.run good116 15 0x8be40f22ab5298c6e0b500874abbe524302a923c1255212ecc4dc19083dbc103b1455565307f7c6a64aff8d496ee0da65501b34b037126a050e8d155565557025b8219d13792cabf6a030b8d455654cc1e01ba42cacb7c8a8e16f3ca73ad408274b58b354ab450e8954c6514517ca7c25331bc4144bbf59b72555cb69c4da70dd2a83a9a42434d40f2200464ce87242cacb7c8a8e16f0213a5455655693528a411131373976226e3123bcd408278a031730c1ac79879b1a6f766fb334858969569662d20a1d2b2f16c6c4aa4284449b9b31cfb5366f076a1e9f1ede0a2d8b3f981a6bcdcaf098da523d6c350189c6d112ca29706c6e531837dca57089cb4ad266169454030dcb9a37db81c54d45555901e45556511550b6e3d453ad4c63705a80c3a545556552aa0928a3ca525019083dbc0c3b16b0adf1551a5942aac2bf455587f48aa0694fb76aa5706906147503c80cf5a30f730d491eb61a8084e345556511550b6e3d453ad4c63705a80c3a5610b12b74221656ea6fbf0dcb2fe49a81045d40f22aab288aa85b766149469631b82d4061d2a139a1ba00c661ee61aa6b6bc332ff0a26948f5b0d40a271a0705ad9a5507434a2a0186e5cd1bedc082a6a03115559419083dbc043b1461b5f94ae6e7f6eccedc2dc0c800dbe07ed735028b1a80c45556506420f6f010ec590632e539708fdb98ee50b7036ec36fcbccdcd40a296adb3768a585e8514b0b1ca2931578cd35ae339997b6ef34c3ef486e35196cd341978db82434740f20610fca8aab2b3864c556bc284a758791b72ad842696e8934d40a349adcb178a5b9bcf14bc82d86e6df360d4c20fc1a8140e7642cacb7c8a8e16f0213a59fcd8e836653123bcd404278a1699fc9ab9e76a0112d59fcb630716a57d582d204256b034d79b8c3dcc35247ad86a03138d0b4a8aab26b758cd40225aad1404db818c9ab72745226f086744de08171a6c37a8a4dcd45949aae4b2984146edc183d7dba3c7dc3709396e6f07152d03cbbe55465524860552634556d2d9789da80c4d955465523c12552635b86d2dd28fda80c479592dfb94b083772912ecc4dd0ca49dba1a29eb74335f76e8a3e4add102e49b832107b7848762b3c45556547f9046f63a8dcd4040e3baf93391c2d46e58a5a4cd0b93499d4216a0412cd62e05e52d835bca48aa85b7318dc16a3d453ad40a1d2a262404886528896514da4d0e296d9bb452088451b806b5d34c799676e864a2edc0e358aaa35287a7c7b7b66f076a0216c5030c859596f9151c2de04274aef9007424d4c95ff1a8083a368903d31ed73014eca5500c9ad5c81915b8f1b70e2db3655c22ead28a8011b801e1735048e1aa732a1645493b09c66de098e18ce1b7383975699bc566cae5e969b99348f35040 (by decide +kernel)
  have h55 : p55.ok := Posn.run good116 19 0x81e43f28aaca806278b19da804335406303f6b9a804347579654b70320036fccedc2dc062c6a2022448865020b04b22ad5076a6bf152d2062cca402246aa652b166a950d5e5d6692e0aedcd99c1da5e7c9c34828d3280c4bc229b72b540369467fb2d4061c6a5b92f59ae946834c40c556e43402ad4082b4a0619fca2ab2a3ca73ad4021a6a8aaca9c543eb793e7cb6f020c7545565478b0a5a80432d52e04c37452b4a6f02119d0fca2ab2a064006de022c6b271e2d9995b0a34b239d66a03059d0fca2ab2a046786de022c6a105825923b9ae3731c05a6a03151d65e0e252cd9a34a6f2ce7373307806e58c688dd102e85ba42cacb78389d281867f314ad29bc0446767f2c1f1a98c10e63b7010a8ed8e8366585f9b6dc088989b8c48ef3547c2436f0513c5030aa8caa8f547add1f4961bc0838768896514ae69766e43de24d31e659db98cfedb4b0b0176a061ac5018d7e6665183336c86c6a0211cdafc8aaacaccfffcdd41ae0db957cc5b4c4b3886e8fa4b0dec9e705a81838742116b37a14b7c6e044758de060b9a8aaca8c48ef3547c2436f0213c5a3885ea3b97668ab457bb95124601661060aedcb0dd55a6dea3e37666414696aaa56d4122b2a4f9155564e0d8dca67ca371565c6826ed257aad33b65b1b8ec5f7b73042c269070b4d298a3f053634fdf96c7102e85b901610b50209d2a39f654d8055fa52d484bca478590b3117bb76e9c375eccab403da6a40323709f53369459356d4141b2a061455a94d554ada8045655b31cfb54325cb6f0216c50308be455565562cd52ad143a2546d2c34a01246db32555cb692fc7dadd2a83a9a41c34d59785394d06b836ea0ab8add1f4961bc103875df22aaacb75bcd155615fa2a828946d27491f1a4104d34c55e334c3f9246ea0cbc6dc0a8f15b8d465b34c2dbbc6e060d1d155a948b26ada80436544bb313743453d6e881724dc19083dbe19b55b7828762b72c4e2962e05e52dcb178a629799b743cdc46e4768d2dd22b695b82f411b7840 (by decide +kernel)
  have h56 : p56.ok := Posn.run good116 16 0x20d917c87e61621e4e2db9cc2f4b3267e606eab5130dcad2ccda60aeb135030b4ac385b1b12a90f4f8f6f142224dc3ddc41a5b31cfb5028b6289c434d822aed81d76624286edd560a4d995a84ab4df5be766339ae2d2649d6da6092ec3484872ad112ca29706c6e532a83a1a57089cb4d9fd8c6e5cd1bedc0c2a6b3f97a3cbe5266de018c45ecfb31dd3066a04158d9fc83a4212d0ca21a5bf283b4d6bd046663a8dcd5967895a4141c76a7cd0a9a40b755211d588de620709a81031b40922dae4952e930ab4eb11f36e69b3e8d4081c9b898244a41188926ca368355b1e3ec55b0af58aa00e4fb33fe4626e82a6e2d22c1a899872c12b49eba1a69b94b26d218331a1f99fcc0218d66351ab8d37339bda40c6a36162e617a59943201b7ab4b336952a086df057589a8145a5583e3531b0b2562904396edd1fb6e1b98e02d35028a8ec3e42737ee81534547343331cf70698ff208dec751b9a8141c77457bb955f5b6452d6afb654b0dd55a4dbdf134e664146955f8bed20e2b2a2d7c94a585e8514dd20a569681688d2e5d5b9ba26a99b7030c3a3840336627cb7e40f2109192500c98e2e69997f8aa34d97814665beaacd3153695a647f52b4838ac6b54d3f6987e8e0de04247a2ad549670a8b48992446902127503c9b4b0d28b1e846dcd5700da80c49b72cb9f94b8363729cb8d04dda4af55a741b38b4ada78869643684d2762fbdb8202d340f28aacab457bb951b7be26955f8bed2badf01a41056543f2774c19a80456369e28aaca9abc6e2a8081ceb5760252730bd2cc99f981ba0aeb1352864036f05169516be4a529218154985e8514d9ddd52acd778c54d02d11a6305cc34b9756e6e596082d3748295a626a99b70589b2b7e53a2913792cabf6a020b8dac59aa5546fb90ab450e8954c6514517ca7c252c67f0da4bbf59b73f518d664aab96d32a83a9a7131b237058c3a38402d3627c81e4116a521a0156a0115a545abd5a2bddcaa8dba215124601661060aedcbadf01a73320a34830aca80c5fceef94ab4b336982bac4d4062d2b5f9364bc6d373477da49030e371dd3066a04158d16be4a52c2f428a6e9052b4b9756e6e89aa66dc0a26ca1f9455a94ab541da80459942d39f014ca805376b4eb11f36e3a9ebcd2081c9b4545e0a0ce6c434af8ddc6a03132d03c8acd523b844cd4021b1a2aaaca7ca37151a8fa2691c2d92d2c10b09a4103654555653be737a5234808b32aac97728d3222ea845542db9cc306b3274212661b275acd0cda9d9abf56eb49ea29d6a090e9509ce6f1002a20340ca9478568a96fa9734c54da5693ba60cd40c2b1b965cfca5c1b1b94a6fb3d5352cfd4cda4af55a4a7c51b32e1ad8693b17dedd971a09bb41b38b48505a68be40c20317f3bbe53057589a8085a54062d21625a61fc963481074a9c2dd952706c6e52b9a37db80c54d41e28aacaa8a8bc142f8ddc6a02132d055bc2cd43df55990d00ab5018ad280c5df22d3b89996e95434b4d9f46a030e4d16be4a53b8726cab2cb9f94a1e129695df674d35ce561b9cbb1cb365976c69081c95a3885ea3372ba18eb166a953a20f029aab3bacc6d2fc5a53ed0137340b7a698b29d8d325c15db82869940f33f9afcb4836769d59db6d2041a3a720c058eebbcfb35dac206e43402ad4082b4a1f938658c52774c19a8085634af2b423b9a44e01c3725452769030d8db120d053b97668aad9f32154c6514517bcda2a7970bf9b94b3f43343483969d7e046dc6cab3da5697d8349d7616690c134dc07fd0c8c96fdca487d8fb73b58e96643d69ad28cfe75a81861d1c2dbb35bba03f40ce6c4f917c8a954adc393655a5df6d99cbb1cb3018e4a91c71ed7e9550bf576659600ad367f631b81054d41e2868055a80456968e217a8d62cd52a4fb404dd25c15db8da5f8b4b40b7a69061a6577c81e45555909f533691c2d92d2c10b09a40c3654555593ea1826622069ccc770899a80c36354f0fdab5e5a3d53cfcdfad2b74b41a63cf863702889e81e455565633fb12a94056cd2770899a80c36360f0f494b791696e33ffc2dcd05899a81045d40f2aa32a96815ab499acb56a6cc73ed4dc7321a8105b15243c714b556776a0f48ecdc0622da2aad4820b04b231c05a6a8fdb70dda34cf5a50b3acb5028a8ee5973f29706c6e53971a09bb495eab49d8bef6ed06ce2d2b6b1d1a41c2d345f2ca552b2cb9f94e977db66586f22d2e5d8e5981072559e2ef9d06ce2d2b6b1d1a4082d3771f271507e75166a900c8dc6a2905a50e198b48286caaa94ca36f7c4d2870ccda73bb2034818acab36738c1295528b1a2a138070dc95158da56e14cb4b46600693b844cd40e1b1a0f1bd8bd2a8868055a80856968896514a8d70a646d9bb453b14e90a50f91934da1f3d665cd2ecdc87bc49a63ccb3b7048d6281841e3057589a8045a541e26def89a73320a34810aca95e40f2af4d09a4e9301348105668c077952151cd0cc048fb5998ea373547f9046f05071d23881e741b38b4841b4e665b58e8d206169a58339196224ae332167596a03151d16be4a520fb4298d85e8514b95c1029ba414ad36b93159a2ca5834c4d5336e08136517cebe67ca5f1565c2b76e372bbad206392aa7977ce977db66011c95b54f7c54c2f428a6832f1b7685dd169cc6022d20a1a3aef994056cd295158da52a19ab48186c6d7d9922931f9a2a69ccb395ed785094a91a8a66a90e0ccdac3c8dbac3cacb48c35c26e3741ead214349aca12dca4db99594bb5e8966638e6ed25e114db919fecb5030c3a38402e36 (by decide +kernel)
  have h54 : p54.ok := Posn.branch v54 h55 h56
  have h52 : p52.ok := Posn.branch 0x1874708056c h53 h54
  have h50 : p50.ok := Posn.branch 0x1ab18b404e5 h51 h52
  have h48 : p48.ok := Posn.branch 0x187470805a5 h49 h50
  have h46 : p46.ok := Posn.branch 0x18747080565 h47 h48
  have h45 : p45.ok := Posn.narrow good116 0x29d2d63521692c8c327098df2cf4b3574b126636f238d3183e95a61516db75e5a776e044d34dd0c2081b8c1d5735317cde6a0d h46
  have good117 : cert.Good 117 := Posn.close good116 h45 (by decide +kernel)

  -- Lists of excluded columns for four-column keys.
  have good118 : cert.Good 118 := Book.addList (c := 18) (a := 0x105b1a381c40547063e02642c03c1c69ac9738d01ea731a4f76263424c9a82171f7f909d9a051a463bca352ef9c468aa3088d090b0a0860e85e26d7593c4d7fe2400e1130e5b) good117 (by decide +kernel)
  have good119 : cert.Good 119 := Book.addList (c := 18) (a := 0xad5038a66c00710ab38ae22f4ff08c8af1911d55b6c23b6189c462418c0242c092b88bbd7c23229aa4475557308ed835711892d9009cfb05a13b4e934257fe0300a6bcae5a) good118 (by decide +kernel)
  have good120 : cert.Good 120 := Book.addList (c := 19) (a := 0x117e35c660adca8c855f531970375ae3741665c654842b885ba6a1a859fd8352219b869c2186b8dd2cf971956fcae2195fa86a1a3060d48d52e1ab2339a0fb1d5b41f44e8683caba6e6d) good119 (by decide +kernel)
  have good121 : cert.Good 121 := Book.addList (c := 20) (a := 0x917bf6090cd1e410325fb824a96750465694ae06e898dc0e7b4f382e174f704381e4e0d48ba1c1946a2b81b7b037057267ce0b7bfbdc0d081938314a887093eb8008174da8121720a024895be04) good120 (by decide +kernel)
  have good122 : cert.Good 122 := Book.addList (c := 18) (a := 0x21bb06b8c45cad714c096e42c40f4dad8f539b5b4a6a72074779636ec89ac6e38c72b6427ba36c7d754800f913d07189c8887b2253d0f1504bc2b577e3c5ab65dd8b2bef2c01) good121 (by decide +kernel)
  have good123 : cert.Good 123 := Book.addList (c := 6) (a := 0x321dce910598c31e84f7463d99f5dc7a828eb8f5c157810) good122 (by decide +kernel)
  have good124 : cert.Good 124 := Book.addList (c := 18) (a := 0x1a7ed214306618286e972c3ec53560a191fa61436fcd81f6c3ac43edcc4107e39da28fc29e031f6afff4038ba4e47e46a970849c710104dd9ee3f221cd8424d03c0830ae8601) good123 (by decide +kernel)
  have good125 : cert.Good 125 := Book.addList (c := 19) (a := 0x12680d482a270194e2eaa329938dc2404ecf3ca5376d794d473e722c66fa6452698107c718dd0fdf4cf61d9a00183b5132647b1749c8f48b84a0e27662e3c9bb3dc7a45ef6073812de01) good124 (by decide +kernel)
  have good126 : cert.Good 126 := Book.addList (c := 19) (a := 0x1274fe801b83cc902492972092f92a40d98064811f58b9048d51520765610506c16a8a191fa61415ecc12250c37e459177f48a516818e05dce31c853c0638f14edc709d98b8e26ecf71c) good125 (by decide +kernel)
  have good127 : cert.Good 127 := Book.addList (c := 18) (a := 0x362e523967c5187214aa6ed7a2b161cb4cf26390af2b76bc89416d7943badacb563c3595e7986b7d7ecc00faa9c1ad1f59708a4dd10117c68a0d68e74d84525b3c08cc5e0600) good126 (by decide +kernel)
  have good128 : cert.Good 128 := Book.addList (c := 19) (a := 0xdfb725ad999f2b9a096d1738b8b0ed6ccb915cd04898b9e44b2d0dace6d61b2698107630d66942852aa6b2bc828d79ae3389285d181248b84a0dcd7cdc4942ff409245ef606b7faf701) good127 (by decide +kernel)
  have good129 : cert.Good 129 := Book.addList (c := 6) (a := 0x17333893cfc73027dcb7b04b792fdc95b87ea096d9ec812) good128 (by decide +kernel)
  have good130 : cert.Good 130 := Book.addList (c := 6) (a := 0x25350a87de51b026963ae04d99f5dc9a828eb935b27ac0f) good129 (by decide +kernel)
  have good131 : cert.Good 131 := Book.addList (c := 18) (a := 0x15202091e7c5187322b12c4db56261ceef5ac11dbe6d826224f044d706c1099a6322931d91a3265894d0021a80e4988ba630ba4dd1012c58dae4c9260104ae105c0babeed401) good130 (by decide +kernel)
  have good132 : cert.Good 132 := Book.addList (c := 19) (a := 0x117bcd46a7cf9b3a67c518746fe6cad87ce584996888f9326a50e272a44084f2698107a2f74094ba62f6240658184829e26499eff9c9348b84a0c027c2e4ae587dc9645ef60b2cfcd401) good131 (by decide +kernel)
  have good133 : cert.Good 133 := Book.addList (c := 19) (a := 0x117d0d42a4e72d004bf8b26cbb51a4d9206715b2d55ab39ed47b873c701e44f52f4189e45eec0db7f3656cb5786ce7b56261cea998a13e246082793057036989ddc6ca3bab8dc99f1014) good132 (by decide +kernel)
  have good134 : cert.Good 134 := Book.addList (c := 20) (a := 0x92f93a0ad612946d111b18dc621211b62f0ca3669988c6dd59708dbb2b0829360b5452c8fd30a58e1c6949ab14b2975fc1252e8e9006cd0ad50db150141b8ab24036860dd86da86660dc9a07805) good133 (by decide +kernel)
  have good135 : cert.Good 135 := Book.addList (c := 20) (a := 0x920eda17206cac2ca36948e25f5e71ca6cf64386821d9d18a3dc3a1af4ca74646818e829ee54729b3e40e21b936746a4030e86298a9d1855263a262b131c4c08dc3852a590724428d05c99f100b) good134 (by decide +kernel)
  have good136 : cert.Good 136 := Book.addList (c := 20) (a := 0x6569323cd493ec78f1b8012c321b6256c62263d09933c94e474692d6501d2aaee9c854d4ae7079b101a8f55a75d2acd52cc54f97dbc94a6c1692b0b0fa1e37a3c04b0740d8958b94f0f3298381e) good135 (by decide +kernel)

  -- Further four-column configurations.
  have h61 : p61.ok := Posn.run good136 12 0x3ba59b1606707fd000000011117ba59b1612d19fd000001001007ba59b1601f4b7d000001011017ba59b1612d07fd00000001100784fb31a5792b2c201071aee966c5819c1ff404044444845ae1e2287011c35dc0449097777321008593774b362c03e96fa00000202202f74b362c25a55fa00000202000c9a0cb34cacdcf84020b95dd2cd8b0558cfe80808908888b5b5acb0e02332bb8102a13015cb42010966ee966c5819c1ff400044444445ee966c582ac67f400444404445bd45d07d011c35210e0dfa687ad0a31090cc03e1cb864242020e16ee966c582ac67f400000400041c7b6018713620efb1f74ee1c0c665672893be8f77a47d020e55dd2cd8b03383fe80008888888bdd2cd8b03383fe80080888888b27b1a70802332bba59b1606707fd00000000110649be2df480518c3810e1a86066a527425e96a58785a14b0e5a0cb210106636f3cd1be8f75ca7d020ad5bc527cdd78a541b89d0a0c226d59b840411e1e6e04ca90a77cf1badc0d0973c93a74658356af55c54c36dae24756a200a0b3d316f2c76fbcf346de4f82bdbc17d92b7820 (by decide +kernel)
  have h63 : p63.ok := Posn.run good136 20 0x22caaa8592fe98bc286d264d7fa0c083695fb239efbda57c1b0418106cabf64e83feb50084dabfa55d29eb50082daa36ce26a25a0c4d4042dd4a76e45c2028e70825df2782b0da80431d5492e59dd1658b096957e80888881088b4dfd0ade0222dbba2cd960ab07fd001111121116ed3015bc0407b64709c3780829eee8b0e5819c1ff400404444445a9200f6f0101bd4e8f1ede9c978dbc0825d4c9224172cee8b2c584b4abf404444408445c5b77459b2c25a55fa02222204222c3db2384e1bc0414f5df31868d1a80430f65c953b78084bab967745aa2c15633fa02222202224c7bbe6378088b6ee8b5e5819c1ff4004444444498f77306f0101ed8f81e0de02127bba2c39606707fd000111111116185541bc0406f4a1ca3b7835aaf6f09120ede060aeaef9a9838308727e01b80832d774b3b2c0ce0ffa00002022222c3eaef9406406d4021a6b238801bca2513b7c357b86f0cdfd8de082dd4a76e45c20283f45662a4519c1ff400044444445c5662a452ac1ff400040044445c5662a4519c1ff400444444845ad6c436a010f858acc548a5583fe80088088888b3c7f52d286279e10082e5476c52c24349df84021c358acc548a0f8cfe80000888088b156554181401544d402269b35482594043b162b315229560ffa00220222222cf0561b500863ac5662a452ac1ff400440444445afd2266e7a8ba0fa04386a26c41df42e818b75c61c784b1d1cf0808332b6bf7661217115b713ace57d86afc8fa082de8395c48ea02ad36e8b045819c1ff400000000045ee8b045819c1ff400000040445ee8b045819c1ff4000000004059faaa669d76b1908042c9bba2c1160ab19fd000001000016802a89a8044d3763adfc20083d2931c1a4519c1ff400000000405931c1a4519c1ff400000004445931c1a452ac1ff400000004005ce4d316ea346c2fa04271a185531f4046956672b4c242fde07d0216658acc548a968cfe8000008008038acc548a3383fe80000000080bc054c909aed632100859362b3152295633fa00000200002e2b315228ce0ffa02022222224ca4a45c25f43e984021665c058950968c66210084b3719d9fc213ace57d0215a509e6848a3383fe80800888888b09e6848a558cfe80000080000b09e6848a3383fe80880888890b14f217088f75ae10086956a0427c2590f9384020d950a1116fb238599f4084f17745822c0ce0ffa00000020222c98e0d228ce0ffa00000000202ca4a45c25f43e98402166509e6848a558cfe80000080000b09e6848a3383fe80808888908b29291709b6d9661008599428445beba68b3840213c5d818b7087c066610083697745822c25a33fa00000200200f745822c0ce0ffa00000000202c279a1228ce0ffa02022222224c28445beba68b3840213c5c054c909710cd210085937745822c15633fa00000200002c98e0d228ce0ffa02022222224ca4a45c25f43e984021665c058950968c66210084b35b837eb50082f2c2fdb86f91c408de4ff33dbc30af63782089edcdcc9650933cede9cdb0dbdd3852b7820 (by decide +kernel)
  have h64 : p64.ok := Posn.run good136 14 0x8225df2409295564741ff5a80426d5fd22093a1138d40224bac55af5a8040f94953db9650bc0d598cf81a8086475395c1b7ba65656f9e4200d40603ea4e47b5e6a43e5418814ea6e36e600d4082e247500d4b9b524a95c461d0e022c9a2acaaa67832a6c43ca38742fe3ad40607ab1598a914ab07fd000100011016e8ba1d4b0bed0a92c6d4152bbb40af37e8695e55e9dc43830936c5662a4519c1ff400000000405f6e50e980371dc989693cc96ed2d3c2fe10106654ce14fc248e2006f0cdfd8de0620fb0b88adb95a94db4812c4184b5fbb309796f9e10145c48ea01ad300b3084519c1ff4004444444498e36fa4519d2df4004004004058e36fa4519c1ff4000000000459d089c6a01125d3b9312d202332b1598a914672afd0001010001171598a9146707fd000000001016ae9271a80449b55a94db4808ad2c8e2046f85fb70de1857b1bc0c44f456a083eb0d4df847b5f0308062986db6a200a0271b3be441234aac98bebeb50082f2bf660efaac39a6a9d6a0209d5164dfa4db980354f21006a02152d08829edee99595be9dc51350180fadea6a179114f5106802a89a80c6a200a019a704f3424519c1ff4000444444458824279a1229560ffa00222224222e629e5c18084eadc435a84b774710804349a209bf49ccaf083ba4cc6d4042b4aff2b3e0de530f3bc614c16a031e0d1209b027e4dadafe8a4b6f6e21c0c6874412241851808d20213aa13cd0914ab07fd0011111211175b5fd149f8fa9c38104da9b67be522a390a9abfbaeda58e61e35020c2e93a08f849124aadd8c92ee128d39fc234f01c83051a880280678c6612049b48a469c3bb4f0604383a2095b7b70d38773760c086874412c730f1a8046174812d4bc71a80460f47bbf0378670046f15a870ded70305a81045b506e443c9c2328798b7352dd0430fdb981ba0b5028ae9ea55eab8ade8395c48eadc405c0a676314b9a4593468d85f522e20c39b38418703138d2638348a3383fe80088888908b574a7ad51eae1e1c0816d58aea3c210d9596e30b462d273b82e10106e202e0156b3fa44124c706914ab07fd001111121116ba3941e6f3bf7c181063a9d089c6a01125d120afb5384d2529e8a465fb1a1c0c687441224181e03edc0218ea4c706914ab07fd0011111211164a53d14840ff9c381069ab03c38524e36ca9a6209eda58e61e35020c2e9c9ba679ccd8b2dc69691da50bf8eb5020cf40e3b31e0771017018f584124c7069146707fd000111111116aaaa483bb34c1dd2ba677825b7ad406391a5ff721e4bbe343c8102f2931c1a4519c1ff400044444445aaaa920eecd3071749f5aae7171b5018e46b55c09696bdef6d2af70fe100c3694dd2aaaa4830af63780889edafdd984bcb7cf08042b4a4c7069146707fd0001111111177e90eecd3071749f5aae7171b5018e4699d3d76957a5dad2ae94f5a80c16d64492ab719ff186e27411f09469cfe10105bd072019e3131c1a4519c1ff400044444445931c1a452ac1ff4000400444458c93329c935aca021f0a4c706914ab19fd0011110111166e6985a8042d56a5ee03747a50784a049030806386a4c7069146707fd0000101111162c52ca724d6b28087c2931c1a452ac67f400444404445a032036a010d352638348a558cfe80088880888b3aa694dcf51741f40870d6caaa63743d247847b5d9f080634ababe01594220a7b7a72b836f74cacade083601508087daad91dc24ce56984b6afb30852522e101057aae2b891d405666 (by decide +kernel)
  have h62 : p62.ok := Posn.branch 0xa61b6da88028086e h63 h64
  have h60 : p60.ok := Posn.branch 0x22e h61 h62
  have h59 : p59.ok := Posn.narrow good136 0x19bd41bc7bae237bd45d06f03 h60
  have h68 : p68.ok := Posn.run good136 15 0x4812fd9151464ae9221a80449b41122acaaa30e9b34a032036a020d35606d18d402235a6920fe124be96b71cdb0f84030bc57ec8a8a32574910d40224da0897dcc4cae587406406d4041a6ac0da31a80446b4d0e8eb50081eabee5b328db389a80447355d2a8b51d07fd6a021b98ff80536cfd91048b2aaa3c1586d40218eaae9221a80449b41122acaa901901b500869ab0368c6a0111ad54e6ccf2a86599e5a83deb50181f29f2427b632295a55fa00244424224eecf883aabf06369606eaad40614eafd9044b0368c6a0111ad574aa2d402136a13db1914ab19fd0000010000177d999e14f084719cdb808595617f36378615386f85fb70de06227a13db1914ab07fd0000000100177d94e31ff0817492db80856561ac3637866f386f86af70de0620fba24b4e11d150c376324bb84a34e7f0808278afd92c4b036a06a606d18d404235a79924cee969c5819c1ff400000000045bc7c844519c1ff400444444449ec701f84010da51b6ee88e85819c1ff400044444445a7ab676f0103754f404ede1919c1bc0821f5862782b0da957b21b501063ac2fe6c6f0c2a70df238811be17edc3782089e8e8ace452ac1ff40044044444590447baec3ea153086e021655cef7c7091e941e100870d774ae12c0ce0ffa00000000022c27b63229560ffa00000022022d3943dc20089e2bdb0a4452ac1ff400000004041bbe6bbf344254f7c16e020cad9041bb090cde6e100839964710037c357b86f287dcedf0d61b1bc1041f757c02b284414f6f2745cade0cb70dbd395c1b7828dcc7fc021f68f8208df0d5f41bc5696837818 (by decide +kernel)
  have h69 : p69.ok := Posn.run good136 19 0x4d720893448f34ba0c8ce0de0210fafb99a98c4cb1f03c1be470a8378f75b06f04093d195554382069a728beac18104da9025f736d7db9b95d2a8b50104dadbec7a66439bb8d404307afd94e5706de0203eaad143e107bac43ec92575830317123f805cac689196564ae9545a80426d46a959272b836f2745cade0403eafd9104aba49c6a01126d31ab1ad5237f91bc0821f4f32741eb5a80446d4eaadbc18973f78337349ad4062e247f009d59f72ef9344aaa8b2b7dd44cd273809bb6198442018c1e84cbc26e186144df6c91a2100c5636c2833371d099a6a02164d77c9a25554595beea266d866110970ebc5f40c60f461851378c6bb26fb648d108062b1a296359bdf4722bf81096698d66184161a6cdc2b7e5616c1dbf373e8d9585161a6d0c0c1c6afb9b7033d0680c80da80834d5df26d9324967a5b6e011c2d5515656c072a0d0e6ee35010c1ebe80a26e401544d404269a617e05a99b073bcb037556a030a757ec9ea63d3af41808ad29ba4d2783c1aba49c6a02126d0c0ca6bee837abab106741eb5a95d280b50208da8499e76f4e6d86de4eb895bc96827350201badbdb017915db8adc347d39b91b66735020dcc7f9baf7f3731ff01a7381124992048ab2aa0577df065967fe1cd0e8eb50181ea8630ba6e574898d40414da7a91565542065f61d8d036b481052eac5a834d9e0332dce4bac60d8ab5eb50201f2a032036a011baf7f005a6c499555165380015b80469355545934649652574938d49501eda40c49b55545936b33652574898d49501e5a40c29b4691ddb72dc842698693bf0806386b51de65f654e2cb75594a484c683dafa083731fe00e639fb26d9156554689528c0cde022e1a8e7b6610043695fd232cacaa3ec9c2008aca96255554943f65d6987cbc2d31a352a1dd707e41820d269860346a01119d344caf06887dd9a50c5a9b71b72d86a040d2d3d48ab2aa926c3507389a19b80831d58915c350084d682271a0f6beca9c596e6b7fe0d406331a2acaa8655554c43c94d326d16d2042caae9e5ae0d01901b501069a8ab2aa4271a0f202136b0d762a0d857a0b4b1ccdd6a0316a5344a79c026f0112ad3d49e64fa28acaaa0be8eb5008956a2b2aa82107ad400eb85a8086a36cca7e16ccb36d2021ccaa0dffd98afb8db30f75d87d7ce0d30e1c004e1c145954655551cb927803c1586d40418eb7e9d4c5f8dc7422c1a995f54b501892ec2e22b6e6b06d2d36bf766121abf23e820dcc7fc035a63d49a260aeadb49d08b06a02125d10483820e83b886b50804349b7d9db9b17084719cdba9c104371abb4f6a0416550f13150646ecf9b981b5035018dcc7fc031ae3ccdfc49f2f1a6db57d984125c870f5d16de0c105995fe2e04ab9a60780fb704d2336e8c2530d2782b0da81431d6fe2668b0da775757c130372d6a031275717e78eb7c69f20edb11f372138f879574a02d4741eb5a8186e63fe018db1cdb0f8434907f08af16ee11899e9c2020dd7bf802bc6 (by decide +kernel)
  have h67 : p67.ok := Posn.branch 0x1baf7f0052b h68 h69
  have h66 : p66.ok := Posn.narrow good136 0xab822d94337b2378f75d86f03 h67
  have h73 : p73.ok := Posn.run good136 18 0x9b65fd22ccac9605d5c3bff555830213953ccc8d1327f477708d4d8d071a80c4a74f32aaaa4aa8b0a2a9178b487c9484af831a6121cd5cae35028a368c1c658390e2710604233a2cc8a80a790a69a82eb69a90487060623ab0d1e85b8ec0cb34abdc3f84030da57ec9a2430243ab5a0c406fdbd1b85a96934d49ad40823aa52ed65b93ce01378109569a24655551e0ac36a2a2b68f80418eb7ac789f00458b4d1379487a140452b4d1232aaa8a8ada3e1e0ac36a020c75781453066ae571a80851b581b3c350084d6bfa469a594a74112fd92dba6aa4ccd529f9046d5370643056f040f152d15f30f6685960c0846774e7ab331b72d86a020d2d044bf6599aa53f208daa6e590c80d4061e2afd9164c1cba5870c6444dcae9271a80c49b4962be371b9a616a020b553e486046f24026b037d86a020ab5c5a5c29ae9c2b6096f20bb4bd4fc8692528a7060a26ab2a7165baaca524265f5a68303198d7ec8d2c6a833a0ffad404136a0892c482b28a3c1facd20225aa689bec9a6a4d6a3f0d61060423aaae9271a80449b5e3847b72cb735830207653e4aaaa92d76528ab17c0d5a5f1e764381861e9fecfa691ae36f06042ccb7d91c49d07fd6a0109b5adb211066e68e5a8084d548dd9f371e228a69358042f8fb7b660d81b50350288d69e65fb2617e05a80429d5fb2b41355a4f5ae4b481063a8b4769cf72949ee768394ee04dd10285e1cc2facb502893a9cf72e6e8eed3f0804332afe904497049552310488d23071960c0c4674c92d939314a1597041a4bb138730beb2d40824ea8d31594a7cf9b2957a56484cc8d0506bfac29a5cf70141830e16bee41122acaa8dcd30b50085aad4d8456e6b74d8d404239a2a4acb25212be1ab9346a02146d15655469a935a924886b50108eacd4c62656a5cfad5238541bc0c24f54f9efc1d474716eb2cc82f2af9d0e0d0054735028 (by decide +kernel)
  have h74 : p74.ok := Posn.run good136 19 0x26b93ccbf6429995357ddd6992979edc54455d961811141820b528caaaa0bf955270345ba8d39fc230b4cd69c649770808278a7d1d1788f08abda45a695c7ec03f5a93870412d53e4dbb9f084b99822d2111ef600ae9a9c3820966b6659b696b06d2d2042b4a69115bc22de02256a6894f3804de02255b1f2d1598f299dc201073287db529299a6dcd4aab5a4085995fd234d2ca45956bfb54f606a02161d0965559191cd980459553d019c108f5666e39d956dc62c8b9a4d5c86350286ebdfc02c6e7ec85332a86044506d5f775a4f2f133a818b529a253ce013780895685332a6a555ad31eb5f9b808599635a77332ba44c6a020dd7bf8054dc6d9bf4a6b1214db5fbb3082f9a3e0e70ffbc3820ad29a2581b50350088d69ba5555494fdc0a5530b4ccd2fac3da1c0c467692322be2d20318343efbcd26dcb61a81034b70c98bc1d8bf8a830c6444dd64c555b95dfeec1aba49c6a060dd7bf8064dd2357e5ba4be96b72bc5bb8434907f08081baf7e00af18f32fe9066554abda45a7706a8c1c83711830312d51a6965105f15fd140423501094e9e533b845f851cd247b7560c0c3994f5234ccc88e22cc180856a8d52b2924aeb06021caa3f6d687c460b780866a9265346dfbab5d1a26a3447f8d406392a6ae431a80431b5fd234d2c8d575eb50bcde26f02169536cd8e6f2830112d554682f066979f60d5d2263501853692a5f726893fa500d3614199b808593575a1f3f1b737b690c860ade061e2a5acce9fbd3ab344fb5487bf39a90e061cab9913e9ba19242b4d7a56484ad0a310808385afd919555412cd053619242b4d4f7c983031c2dbbc42f0712604a0cc2fc0b501853a9a26fb27e1ac20cd3526b50108ea9f2496827350081ba99245955512a402690113951649a6a4d6a0111d57557e306617e05a80829d41128db331a80444f4d33b0be1e677269781e030618c889b95d24e35028936823aa982b7b602f22bb715b91b667350206ebdf9baf7f1baf7f01a738112499156554af16ee12d83acc18105e29e65f726ae431a80431b4952ffbc520d897d8349ab95c6a03146d62ad7ad40207ca32cac92a01eb4aba44c6a020a6d127c5ef280c80da8086ebdfc0169b1e65f7268950cc22cc76e0d9a8084b34d5c863500863692650bcbf35008e16bfa635a77330630ba6e9ba76f0eae9131a81029b575a1f3f25e09c83590c80d4190c15bc106ebdfc0178b1265a324b2936b336528693bf0806386b6c91ea12aca52420106ebdf80398e (by decide +kernel)
  have h72 : p72.ok := Posn.branch v72 h73 h74
  have h71 : p71.ok := Posn.narrow good136 0x17fdc8792ef8d0f33d2535b9e32a7b7317d7d6a05 h72
  have h78 : p78.ok := Posn.run good136 18 0x4d72fe91a5564699b221c86d19c1810b2a9b663f43a3fb54f606a6b01acd4062c3a6d95555254bc3c9543873b4388686d7c21339d0ec0da81a81446b4a2fc6c1c350688302125d1a15549aab8d352f109c199cad76930beb2d40824ea62c8b9a55e2ddc21261d983030bc577c9a24413368381b80449d737fbe3f4d731d6e528c0cde062e1a689156554741ff5aa689d93e0104dab9aa467c01158d344baa1b48501138d044dfa4ff67d348d71b78302166552696b046b0085f0d2d84c1d974d16e10d0daf8c0da81a81846b6a3a38b7200a8e6a020b4d104bbe5787e73f2e670e6e6d7078d40619aaef931486af9f8736e600d446e399b80c54b671343371e0ac36a020c753748905881b126aab35e6a020f15095a069ae2371208d5b63b48641a469b50c47060a28eb710d6a12ddd1c426ade0e83031a4d7f49a24595550e55096eb975b6d40414eaca2a81a9340a742810b0e8825df33544d549787e73f2e670e6e1f1182de0819aa2532360e63fdcc381092eea143e6646d99cd404139aef911219d066e6985a8082d544126e95555255457b15732316b48841b88703099d3f5114d22e0cbe0c085696df26493734c2d40216ab3680b20cf0557b5010a3a8acd046e57596cd2b6ed15f1ef4cec1a00aa26a05134d36cbbe501901b500869abbe561226b49dd361690209b531899b548524843c1076d7f99ba19803c3a031ef6a051535442fd0dd238e2e10086955fd22099c2c2aa4517e360d10aff34cc7fb98704125d254b07778527a5611068e6e0e1d018f7b5020a9ab03cd652dc3aeca56c91ea135550341afed4e69bd274d060c331afd91048b2aaa3c1586d40218eb64c555b95d244350109368b28b2606d18d421a1b5f00846b459555185f596a46e4b2d40424ea53eb3195a83deb547c1046f03095d5432f8f212a44e0e7ad16b74f01996e54e6f8f2f2ba860d8ab5eb5038 (by decide +kernel)
  have h80 : p80.ok := Posn.run good136 14 0x5f72c1971cbbe51b667350084e6932491834333aad40405eafd934907f08af16ee10082f15d32b7c4861cf1fcd348101e6b6655545912bf0f69011635dc3a8d06c0da81a80846b465525057f4c6a82f8f8d49cdb0dbc0c0dd46e4f241b1cc3c6a02185d74cbbe42bfa6350081baaa8aca47f7f49a264d8d48c9b09b4a031ef6a041535408c2fdb86f4849690604227b238e2e10ee9b0b488cee56e39cf3ed236c27df4146954822499606d40d402235a4e5a2e0cf0557b5010a3abea2947cb0ef8adc9092ea0ce83feb5020 (by decide +kernel)
  have h82 : p82.ok := Posn.run good136 17 0x4812ef90449ba53033e37b20fc16a020675104e4b1966e3670830e042ccb5652021329f33431395627f09d1fad408271a0891565543828d9a56beebb501069aca9c596eab29490804331a6897ef05afea51819bc085c34412f7a6760d00551350109a68225f7369cbc9b96beebb501069ad75150665f8240d404323a2334b5b8e8245c211c45983031b881f8055ac6d977c9a2654668b7008b86d5bca183010da53448292920c9148de0220fb56ea160c045695df27a9dd75fca5aa2855a6f111d37018ad2a032036a5afbaed4041a6a6b94063ded4022a6a4c92460e56609c1cebcad6e4333aad40805eafb92a65b4ad15b9a8044b34a996d0b43d66f01164d104ee045a84b774710804349a19d33a15ecaed3753a05a6e6a033f0824486614142e55fb220977cabe2696a0104f5574938d40224da2caaa8828a33747c1187d021665387f14f21316fde44486741a444096a040b5577c8825ef4cec1a00aa26a02134d3d498a432c493748e2006f02107d695ab709a3817a0c085694842f720e20cb5ef441a031ef6a5afb86d4082a6a9cdb0dbc24cf3b7857f4c6a030375690a62ca2b5191bc7bbfd37818 (by decide +kernel)
  have h83 : p83.ok := Posn.run good136 18 0x261935cbbe4684595e94466601158d1a1164a51819bc045c34684593107a66e01138d40151cd402169afb98f8208de0212ba499404b06467deaa6ad2cdd695f9496d20628eae8ba154abade441c615dd69574898d40814da8093b032cd34af49a08082d358324aaaa8f1fcd34a8f162870203cd34070aa573d969a653acd3722181d6930bf02d40a14eb2e6665e726ce441c4d60c6eb7a4e106ca1781a8146475df2fb9408a5047483222461060428ea112f9a0a208f13344d60c6e650bc0d408323a22433a0e0bfab348ea063791373cadc6e6985a8142d5617007b7239ed98457b87f08061b4a40974c9265972421902fb8d266853da4081f15b7ecd2947c0c87d59b0fad2c403620c103994707d9b72c1947694843c10680c7bda81054d59d6e13f29d59a6e16b634dc2baae5bc102ad5d3254cb69ea2fc378081b68825ef4cec1a00aa26a02134d334164d2f5a485f0082b55d32fd943574f080206daf6b16619a80cfc23d95da6e0ce99d0a08172ae9977c86701a6f01036d104bde99d83401544d404269a22433a0eb6c85419b9a616a030b55c98c1af23e2945b981b3c350184d6ba6441254d2e9a6a53c20086d28d2ab239c27ad4020b6aac1cd5943380d37bd45f86f03036d104aba49c6a781e0306043722e100c9b88128b6f59a75c07e3c810a96bbe44135258c5b900551350109a697a424750933cede15fd31a80c5efad9011bb675b3279b7b602f22bb715bb50a1f334003846e46d99cd40c139a6b92049265fd23b9515488f6eac196909587030e6515e92906b07455a45755cb781855abee56f16ab553c20e83020b953448ab2aa406406d4021a6b0afe4a0c2a931349a9455694333aad40805eafe92f4848ea15fd31a896827350181bac003846ece989cf48db339a80c2734932409574938d40224db419c9e16e9aaf13321cc2facb501893acb99997989b8c4cd135831b9942f035020c8e9026fd2866755a9dae18c381017adbe601288607da5669b7bd3285e06a03191d544ccef2617d65a80849d6fd29cdb0dbe0cfdf3c857f4c6a030375971d02f2b6ed15f056682371d8194697bd33b067ea229a500551350389a6e8e05e83b5fbb3090d5f91f719d9fc2020ad2bf65d326891049925891beb500827a8f7cbd79011a551049d7ebc6a01185d0ce034def517e1bc080db44135258c5b900551350109a6eb9ed87e82fa3ad5647a25b93ce01378209568824c93a68579495f134b501027abbe501378ae95496691643dbd27083650bc0d408323a327c1de40431d6c98aab72ba49c6a02126d36c8d2ab257b87f08021b4afe926e20aa46dcb61a8b6123c38186968b2aaa7866caa501261e1ed39793701869ab52aad69ab647708042cca2caaa8d1264994d9aed4748fe5a808695736cb83f38221b6a0644dcde06299a34aaca394e8b4808ac6822455955461d3669406406d4041a6b042f05a654e2cb75b247a846b7fe0d408331a5a4035de1811141cacdab6e86bb1506c73375a8145a94db2ef9406406d4021a6aa19233c2a9b5d45419afc9f643c947026e650bc0d40a323a97884e0e9b7a8c1985f596a0312757f4b3bc85524d55c69a5c118e1c0c5696471033e9a483f8431645cd2af16ee10930ecc1828d9a53202bc6 (by decide +kernel)
  have h81 : p81.ok := Posn.branch 0x3d h82 h83
  have h79 : p79.ok := Posn.branch 0xdc76c40536 h80 h81
  have h77 : p77.ok := Posn.branch 0x7c h78 h79
  have h76 : p76.ok := Posn.narrow good136 0x5678a579cdb320f223d599b8e7655b71ab90c6a05 h77
  have h84 : p84.ok := Posn.run good136 20 0x4532fb924c9e658ab5eb50081f29e64d12df45eda80439955e2ddc2008dc8b8402bc63449ea430b003780889e86701a6f560e6acaf517e1bc0c0db4d12e996a5e38d402307ae99800e76dc02386a809650bc0d55d6f220df830443818c8eebb1c579b21f2adc6945760d5d22635020dc8b8402a6e8b473ad40c89b9bc08375efe01a671e64655551a4456f08b780895a9a253ce0137808956c8b6bf6692983edc794cee100c3994812b222cb024ef3c80895adee4e83d6b5242512830211b5af4ac90998e8dda6e221ebe967a5b6e374a94d40a1baf7f00f0b8655553fa4d127acd01aa19a37bf810b0e9026ee42c2a0836674dd5daecaba2758db8ebdff3496f9278706143d8b6968dc499c5a1c084e34d12629b0ee9cd24b2905a80870d75cf6c3f5d06796a4f3804de06255a0891565541ce8c61c042d5654e2cb75b5cba83ab29490806331a18c2e9ba5694ab7590f956e5641b4d269bd760d5d226350306ebdfc02a6e91cf7d0721be0a0cb5afbbbb5071d6a0416c53cc9a24fa27e1981ce30e1083f59a605a5c3818a568ab2aad7f220f202135a92aaa9ba25ab543d23c836bc4ced406287babe01595395c1b78100fa9f44fc3341d561c194c0b34d44e78703162d495554dd12d5aa1e91e41b5e2676a03143d4e6d86de0206ea0ccaab2456fb30085aa8ddaca34d53ad40213aaff1b0ef8add6d7db9b846fc1c38184da8ab2aa745430dd0d5f41bc0825751fc6cc26ead347a61699ad2794cee101032c108017333fa4e57f2a9590f956e0c6174dcae9131aa7375bc38286ebdfc02a6e9381a2dd224955bb1925dc2355c0969a34e7f080a191fd400cf18f3208924c8642516f011715bdcd83b7c6e583982d4042c6b0c8f95a6b428c4227858283031c2d24c822500547350085a6a26726efba6acf83b873734c2d40616ab779475e58befc34c8af4e6e6a5e38d408307a0897f49b9a4d6a9ba6a70e040eaafd9404a1a01d69c68ccaf4d4bc71a80c60f529a32348ea06379020b557f48499e76fbaa208f24b4189a80c0dd75d8e2bcbc16817c0c6174dcac8369a4d2ff0c1a03d2269574898d40e14db7e91dca8ea4e2ea7536ad91dc211edd7832e0d6b0e0a2ccaf8787a0e2f0a1b4d4d8456e1a3a68dc8db389a814375efe018e74347a16e86af78fa8e7b66115ee1fc2020628d8fa29765b827e375efc6e09fc0ada6 (by decide +kernel)
  have h75 : p75.ok := Posn.branch v75 h76 h84
  have h70 : p70.ok := Posn.branch 0xdc13f004bc h71 h75
  have h65 : p65.ok := Posn.branch 0xdd7bf004ad h66 h70
  have h58 : p58.ok := Posn.branch v58 h59 h65
  have h57 : p57.ok := Posn.narrow good136 0x1238869be1abf237c7c1186f03 h58
  have good137 : cert.Good 137 := Posn.close good136 h57 (by decide +kernel)
  have h87 : p87.ok := Posn.run good137 20 0x9fe6fb21412a4aaa4aa94da76d457d8d1bb03c7543818d2ab955bd6938f98906042c5a5493acca6d3b6a011a553ac9d5c5b6a010ad56576c4d4022c3a5492ecafc61f6a010b952ecd866bd6a01199563362cd402293a5495495555d0cbd98b6000375e047687b0cd7ad408332a67096da614332b4c6a2f0830314ad295f070407cd79b9a07cfb50186b29524bb3a9dd1610042e54f922b2aab4e584aa82a5c7870219553d484b06654a7e1d5a46d3498d9626932f2970e0a153a5d9b0cd7ad402332a8aaac82129038e9b91ad03348105ca860748314aa892abb6e3b105d066d300da6c335eb5028ccad2e5e2832b9e0acc8ae809ab5c67941820956ed519879a92761050c92b9f0d81e03502069685042b2ed2031bc041a75fb2636589a5fab7f4181054ebf66c362eb5008d4aebcdef82b52f1cdc7b868da80c25d42821593d484b0602153a93d2ab2aba82a654c145506dc2b07339a1e1c1052b69ce3fa91fdbbf527d5466dcb87841a4cd087b4d07dab83060d350a09d64a93ab7175a8045694a8d62419e4af38702162d41edd89b9a2bb9b960bb9b4cdbd1f839329ff0e0a18ea5493acca6d3b6a011a553aca3d3576a010ad58a4d2e5e283a17d9507ae33ca0c0c4ab727cc4bbc1faca832b7af2f2b0402da81031b4eb2159b0cd7ad402332bbd93ad0889b4e71fd4907b7626a4c4cd8380a97f067980120ec362eb5038d4a8965fb2c72125a4cbd07348106cabf66c335eb5008ccada95616e44befcd404351a4c1f9df1e159e3492a38383b523dcdc7b9d5da81429d4bb2159254707060214ea15994da76d40234abbd984ce32a54e71fd4907b7626a4c4cd8380a97f067980120ec362eb5038d4a8665fb2c98375a4cce423481072abf665369db5008d2abf64f73abb500853ada95616e44befcd404351af632220cec301b4b33cb07cb70774dc7f3a5da81426d6693dcbcda7e2084b6f672dd7501ea0c6d1e837064d2283573f40d40e1b935e6dcc1e6c3179bae179b1d3e6dd1be6e09f80f94e4c0650dcd646a9b9659efb5018 (by decide +kernel)
  have h89 : p89.ok := Posn.run good137 19 0x17ec9764fa21333291ee0cc180849e9544482a642fa0cae78cc106cfb6830312cd56703510fad099bd0fd6fb501843e85058d097b4b267a08702185d86a42eccc05ca9ba52373b72f72616a040e653aca4ccaa30c8ccf2022b4a7d11955547519fda80421f556d5fb568c2ae83020da5195554fe643e1ea3ac34181065ac1ead36eb9c5b6d4042cca551199d94f86569bc040bb4ff21f87da0c041ab4eb290307210044b36e9a7d3c99821b69498fc9067b9d5da81029d4aa27f90fc3ed06020d5a7f9554954aef499a6e40a3c188256b87582b7cd40830bbb6d679facda10373e195a6f0302ed1955548ae74e1c040eb4cbfa9b4beba667d8086670e9314520c1038d4fa232aaa96725729197a006a02093d195554ac7905a80421f4e8180b541133a83020ea53fc9626fb2df8bcda556d2d3481092eda8fc16e191520dc649401a80c66348aad1c10a91736ed5c3fad4062d4a7592a4d45c427c01198d324df675666db4af71fc6902119dbec9925006a01198d1522e6ddab87f5a8085a951297441a57107831b94f8dc771f79a8106935ef70bc2219948798d0ffedd03a6fa0ece8203734cab083b9ba76d40e36e60f6eb85edba37c07566bec85051661552742b2aa92ab1c0f7b359caa06eb9c5b6d57bb83e1c1059973093cb4aefc8c83021a1d0ac9d64c611cb50083729d66e716db5008b32a435006a01161d0ac86049a32c34bd531f6e64e2a30fab7175a8105695fab7c41a7e0678702189dbbbb51056a5e39b8f70d1b50184ba8564bb2f79f1610041e947b22b2aa8b5e3eaacc848f8702156549ad830ed78f760cc5bdd34a1f28e6936b1830e0a0d5a5d9d5b8bad4022b4aaaa8c82127551c9a4ea937348103d28604afbceaabd531f6e3b6b4d06c21cada756e2eb5028ad2e53f46832b9e5acc897df9aa8e5f741820d46edcbf079c4df5104453ec9f0cbd003502049e8504a929a3b29bc041a74ff287ca39a63517b418103569fe7570feb5008b52d694e38203e6bcdcd03e7da80c35942825496bc7bb06020d5aabd12b2a6a02ae5587c54d1d6fb069f819e1c106274febffa953a03f5214fd8edc7e8541a4cd0c3b4e6c92b83060d350ac9d64c5770b50083729d66e716db5008b32c52729fa341e53ef683a397dd0606351bb72f39f83189b41dd6f257943f5bed40810fa1413ac8566c335eb5008cca9d7ba5692a4b190604343ab18cd94b34577372c17eb69730a7f0913f57e1c1431d4eb2549d5b8bad4022b4b7e93ace189b4e80fd496319b296343a9831d229cd3016b5e0f570feb5038b529924ff26d3c25a4fcf9a348102da9fe756e2eb5008ad2b866216e457404d404255aab7a85f32e6fe34a5497f83602e54dcbdc985a8143994bb25494a92ff06021cca549b9c5b6d4022ccb7e92d0f2ca54e80fd496319b296343a9831d229cd3016b5e0f570feb5038b529624ff26ad9d5a57a4e93481033a9fe6e716db5008b329fe57b930b5008732b866216e457404d404255af644e20d5e37fb4b5118e7c4daf7cdcab6afda814369530ae2bcb461f479429b1add2b1afa0c2e66a37063186833c9514d40e36e60f6eb85edba37c0716e5c629cdc08a301b90f7cfb5018 (by decide +kernel)
  have h93 : p93.ok := Posn.run good137 18 0x25192bc9fe4214593287066a650b94d4739849a80c7074b72b5b10da80470d432177b78087c28442aace5c5eea022f0a7f92d0af4b3c69912f930e04386a24b8fdb8b54c037194c49693649e6d208172a5b9560faed474d675a817e0037818e4ac0e3a069c22330dd414c29b998f38c182037296e5255551024cbcff35008c1ea119508301164d4955541813bfc9d066e741da4d9279b4a618b38735186ed40a172adfebdda8045d15255552e1a10522d7adb0f177411b80c4d34813ab880da8047134548b9b7202dbc83d5c3fad4062d4a57949555440932f3fcd402307b54b2b1bb570feb5010b52a4aaaa104242431380c9b0e08ff67d34ab1d8e6a030b4d2a4a5bfc783b6f672dc04329b17e865a9b6a2fb5010bc29fe5255550a5aa36e011c356df782d4190bbdbc083e16ce550373f473783b9c5b6d4062cca7f9499564805939a8047134813b4f9f9e40470b4a925d980a96f0602172aae7e81a81a9dcbc810ca6a6bca0657c32b4deb2b67da80c0bb4ff292b2c8fd0253502902e6f021c4d49555418f2cdf00470b4a921415dc9ef066c93cda5c7967438185caa81d8f825b0044f2ae7e81a90ca2435020ca6c8e2086e94bf64d20824b9bd834edb5020b6295e52669945fa196a6da8bed4042f0a9334ca52fd93482092e6f60d3b6d4062d8a409495555877701a4040f55016de41eae1fd6a0216a526ed02dcab9105f0f226b3501893696e5255551024cbcff35008c1ea767e2534232a107ae1fc5f00c5935255551024cbcff35008c1edce2db6a7e8e6f06042cca7f94955546d4459a80470b5bfd7bb53150816a0217453fca4aaaa374a94d402385b297ec9a41049737b069db6a0316c52049fe4d40c2b4dbabb8830203d526ed02dc791359a80849b5a5765371d03016a020ea5560b64f2c26eb9f2eb79cbc9818ad6e3298bed31a91620d15fdb35038 (by decide +kernel)
  have h95 : p95.ok := Posn.run good137 17 0x122c95e4ff2120ac933177b731cbfe6a3d71c0d406383a679699c86d402386a872155a8043b142125524ca48830116c53fc99458314b3c808e1a9a43a5697137a0dcbafdbdb882c0bc382056a99e5a42ebb51d79216a1c4486d4063c2a76c631b9b3d65373de7c5840307a52bc9925255550bfeb366ab914cf804296a9333488c365b305308b6a0211d5499491060824b9bc085b14ff2872155a8043b14eb29f23394927132b490581787030ad58d48bd068a8cc9a8080eb4cf292aaa881265e7f9a80460f533bedbe008ac6a4aaaa120a7c8ce52601f8b012b805a0c82c0bc39b838b6a050ad5054ec4de022b8a92aaa82b39aa69614d58714b020dc06239a409b9fe06d4023a1a2a45cdb9016de41eae1fd6a0316a52bca4aaaa2049979fe6a01183daa5958ddab87f5a8085a9525555152736b713e5b7b396e02194d10424243138a4273e09020ad34a1944e6a0309cd04125cdec1a76da8085b14ff292aaa9f6039b3008e1aa1c8556a6e5cbad4041d8b54c931b9f40d1c1eadc5d6a0315a53fca6ed326977c6f25617c1bd3c20337818e86a4aaaabbf13eea02385a5490a089ef8b8357995ed259581a1c0c2b5539241c15015e27c573f40d4ac7631a81065364cdd43745fa196a6da8bed4062f0a67949555440932f3fcd402307b30acd94d33bedbe12a40e8303158d49555440932f3fcd402307bab7175a9f40d1c1810ad29fe5255551a86966a011c2d8bf432d4db517da8085e14ff292aaa8dd57535008e16d88b0a69054ec4ded432f5a80c5715a5765371d03016a020ea551b50af3972171a5593ba3ca5bf9f8326ed02dcab9105f0f226b35038 (by decide +kernel)
  have h97 : p97.ok := Posn.run good137 12 0x4ff245920499e6c19f8be00853aa448ae75d5c406d4042d4a12b2a9f40cfbe008ad2cc5d5c7f367716efba0675ba80820b720164e6a3f4094d40c389a409094554381d21a40429d4655554e57d983010ab5464472dd6afd3db925a2135018e169d64a92aa8aca1a3e0b4a33ffd8346b63b0713826a1c1028f614332b4e44706830214ad2a4850602a5bc1a0347f87020b957d05b6f8022b4a40955495400bcd60cf73abb512c00783030a757396bf05a37c299b69f3f3ca4b4426a041c2d733307056dece5b86d1e8372b9fa06a3c7becd40a329a7593289fc7b76a010cb5328bf64efde5b50084e69fd44b6a010ab53289d03016a010ea5f3caaa4aa1c1446d2ebdf3e1c084734a9432b323653d831e883f0692d109a81070b47804cb715f6346e6dbeb0f891a961f25369db5028d2aedb59e7e7b3982eaf86569bd656cfb5020 (by decide +kernel)
  have h99 : p99.ok := Posn.run good137 11 0x4a32d597ec810c1e830103ad7ec81b4d083011785a67cd706e1ac79b9c4de8372e6bff7d040ad56ac91673ad3342008b16da91ee6e3dceaed40414ead5922ce75a668401162d2bec68dd29b4eda80869548b2579120cb10d683a67cd706782fee1c0c2b56b6abfa946a45e83454664d406075a579d5b8bad4022b4a5490a089ef8b8382969cd259581a1c0c2b55b6a2fb52b1d8c6a0217854b7f8f068bc1a20e0f569b75ce2db6a0416653ac9526e916ab4a75e86830214ad2a485057727bc1e669566971e59d0e06172a760911a756e2eb5010ad29025552550f441f8321d08f0729b4eda80c695555255002f35833dceaed5709411f00c29d6baa58332799df6646917cf26e9529a81070b6e247d41a4c8e48304125cdec1a76da90ca2435028b6294af8382b6f672dc368f41b95cfd035020 (by decide +kernel)
  have h101 : p101.ok := Posn.run good137 11 0x12bc95243265920f6c96a0114b549555552da31b9f499bc1810b1ad25b24776af4ded317e865a9b6a2fb5020bc2952421555327438831b2b270683db25a80c52d4251554e36866f0116356a6b06d20824b9bd834edb5018b62a4aaaa2049979fe6a01183daa5958dd016b5e0f570feb5018b529466c335eb5008cca9165ab3619af5a80466551752841ca6d3b6a021a550b99a8dc853635b8f254535018 (by decide +kernel)
  have h103 : p103.ok := Posn.run good137 12 0x27f928c9024eb2537e81bc044d57554e1b541ead36e6c96df06062cca4092dc9fce976ab0ccd2f804136adcdebe0ee7f81b5010b5287feaf88db8ffaddb71da1facbdfcb71585f06f051d0d28c8acaaa04aded0e0215aafb919a5a51d51555947ba02da8044d548566ba6b88dad66b6fc34dc55a6a60cfea25b502855ab2bb50696f8076d25411fa0f4f300b4e0ef838305191d20496e4655552f72616a9bc37306041cca4397308d10f870a35a408297475294c1db83ba6e0209b5195554fb9b00daad2df00eda4086474ab4d4c1ce57d98378375b016df869b8fea25b502855aa21cf97cb57e9edc4665e60d21f1f35020e16b664669691ebaf76a0103751afae4f4c4754844abaa9b650e6833db82ed40805ea2b2aa804c90c44ca1b301b6a0114d574232f088a9809a8084d54bb2a92aaa8e0352aa21cf97cc38114f406385b9561f14a2ee82375f91838703134dccd2a0d2ab54cda449c41b316c0006e5b33e6d394f80e0ec335eb5038ccaeb46f979cffb9cf91a917a0d1519935020 (by decide +kernel)
  have h105 : p105.ok := Posn.run good137 14 0x25d928cbf65ab2b08949a961f443501083eb912186e7137a0dc0415aafd970d09d06021d8afd9044494b0fa21a80441f425a0bba80817ad1c55d7593a784ccb0f759a80c28f4aa2fd9044494b0fa21a80441f561eeb3500851ebf65ae24d243e0f05f4341134a9f8303107d0e9f0cdebe507da80822f425a33badd34fa793dceaed48a615da81029d4aa22a892b3201a34ac3dd66a020a3d03323231548be507da83a8283781045eaf7daf69829688d257d8d1b8b0bfa374a6d3b6a051a557ec9646a9926376adc5d6a7aa63edc062b4b3a0b25d672becc19fd44b6a3bf796d408156ad5928ceadc5d6a0115a528ca30e766a0114ad6b8ce57d9839c11e30655a6a60c0c2ad497c78c1b5daf983268fb306b0f751a81060f5a4984442b588888945330f3638839ddf601837828 (by decide +kernel)
  have h107 : p107.ok := Posn.run good137 18 0x4bb25190d99a40af49610041b942565548e2086e6a6b06d20824b9bd834edb5020b629fe515655017a0887011c5522cb40ca46936450cd2d9eae5b80c6177681c1bce1154469260f2ef87f3c4e1c100bd4ff245984f37edc86ad09a5baade35018c2e923cbc7f4390aad4865189a80c3b173ab1a33675a668438f98906062c5a5513aca4aaaa22fa070554c931b8c32333c818ad2d7e5266693c35255550642ef6f010f8511b4c704820301a56e3cc34818a5aa4aaaa5bc8ced27d08c20c0836958e13934e75a668402162d0d99a47be14e1c041ab52555511663f7b4c42cce0885b7781cfea4db29bc1025748b2fad099bd6b6703501043e916529123c1808c2ecd00df6e8d45e10604295a92aaa8812b2cca9a80461768a7aac21ee6a26a020cad39f810f309b0d19b16c0bc25ce2db6a04166528c84222ab9c5b6d4022cca92aaa815e92c21495d3870206e52049ba54a6a0116c5464472dd6afd3db921f1f35018e169467af372ecdda40459949a3ecc19d74e86932f3fcd4d76be60c17b8dc3828c1e95442b2aa92a9f919dc15ce2db6a021665900516dc75d3a1a49a3ecc1b618627904183d55495581e3aa1e585dfc3810b16d56453578a944fb9087b57e9edc90f8f9a81070b6554d9be15f6346e6dbeb0f8ebdf3e1e5369db5028d2aa4aaaa0da6647f3a5da918b57418104da9fe558f14b4892e3f6e020b950ace6a9ba7593a0c548b9b7202dbc832c29ab0fab87f5a8185a96dbdf6b737e20f6959a026d36dac72120efdc41828 (by decide +kernel)
  have h109 : p109.ok := Posn.run good137 17 0x9d648b27f92bcedc7fd6e011d0d7bcf8b0876c631b8ec124348183d284caaa933750dd17e865a9b6a2fb5018bc29fe4a335d458998e817334b636e06a03191d12249f10190bbdbd58ed1350187c29fe4a32b037a9a4c552c34ac10b86a03191dd60ebcfc6e7955a5590ab350181dab2b01a693384b6d3317959f40c52b4aa25d949555507ab4db88be81c1010b3284ccb22d861b0e021cca92aaaa03473c1808b1ac6a2f683d7e3f0cd34307db80c1ab4bb292aaaa0f569b7117d03820216654955544093154b0d202323b38da19bdee481b7200c3a6a031635495554b7e14148fc81e41810732cc5e567d656034d334037db80c52b52555514656fc2829459dd76932f400d406127a409b8da35080212ba409cc6eb2d202323ae1c585b8e3e6241e6c3f36e03162d4955545195bf0a0a516775da4cbd003501849e84c2b2772474a913716998495eb438184ce9466f1f2fc1808c8ee557505223e6210f5bb49a0c0c38b456d3633186466790d118b09ab7175a81056948b21088a834462c2008ad290272b9b829654c10526cf594dc060f4a4098bf432d4022f0a8c88e5bad5fa7b7243e3e6a031c2d22c95e756e2eb5008ad2e54d3c5232f3fcd4d76be60c0c60f525555072d324ab98edc55cec61c0829d4ff2bafdbdb90ca62b481056aae1a10525be560a5a7593a0c548b9b716bd6d87405b7907ab87f5a81c5a94aa2159549554f8f4f60b56e2eb5010ad2afeb4c69ccd1f8d265e7f9a9aed7cc1820c1eaa4aaabc08ed0e0c1a4e1c0852b6ab2b883714a221ae43dabf4f6e487c7cd408385b9561f14b3fd5c4196c0006eca7c07077e460e1ec335eb5030ccae6557369a8207add9bfdb5f50519841820 (by decide +kernel)
  have h111 : p111.ok := Posn.run good137 16 0x13ac9544662654aa6d983467d330604147af791999a4bfda91a4045634565555a75ae836da8bed4042f0b34b27e0aa470b410107168ccacab00cab06020d5b6e0ee9b8fe74bb5601d8f797b191d0608136afd9328bde45955536d45f6ab6751d06042f0b524eda080434b4595551e1151870105adb39540dc829f89a60f569b75ce2db6a0416657bc8b2aaa10315f10ef41c60c085b145955545fa196a75b19306042f0a42b35d363f96ab49cdbda691cf9ead2082c5b395f660edbf0d3740514e835051fcf87f512da8142ad5ef25b35cac3354b52c49166a0215952ec96ef7253a822928a9b1c5efaaad329b4eda808695455565364e1683010ab5dd078707997841a5199a23705308b6a0411d528c9fe46555531cbfe6a011c1d225c9cff238829b90e484b521c8556a46d9b4d40a1d8abfda91a41f06041ddd6db7c03158d28c8aaacaa5264f06bafdbdb81313ac181856abbe15885d31e7edc4b891e180c46743a7c337bb08c8755f283ed4685b89a81022f4aa2d591555945193a102706022a5bac1d79fac354d370101da8aaaca6ca1cd060205ea2aab2974e2dbe00835a8acaaa84c19cccd6c0fa0d6cb69c38183d2a33e9983010a3d6acbf64a3274204e0c0454b45a24fc40db7377d0203b57ecbdd000830106b5155594a1def9f0040bd4565551960e9845b2da70e040f4aec2321d4d0b713501045ebf66028a74180855ae7fab88355aa66d394f80e0f334a834d866bd6a05199522cb565f7390abda0e3517b41a82e46870306ad2d5300dc9038e9bb13cfbc18185cab565833ba1fc955c1d1eb48103569fce976a0109b56acbd8f4383011995155594f7970e2c2dc39f3d5a40858b7cf3babd4956ce550370f4a37833a4db0d3738b6da814599672becc1cb8113662ad35306a0a3f9f0102ad5aed7cc19347d9832e32badc8fd4f5f24014ec19979fe6a06183d99f587056bfde5e55cfd135018 (by decide +kernel)
  have h113 : p113.ok := Posn.run good137 16 0x12ec94643666961abf86e0106e53fc9165a0652349b2286696cf572dc0630ba9a82a1baefdefbc81017a84acaa91c410dcd4d60da41049737b069db6a0416c53fc8f77fc7f84ac6eea041d8a71f3120f35d0742010b169464ff2579dd033adc2c0f15d4087137088cc3761abf86e0206e53fcb86cfe830102f53fc8f77fc7f84ac6eea041d8a7f908495407bb7de7740ceb70b03c575031c4d91c410dcd4d60da41049737b069db6a0416c5a0764aeb34b27e08c6e09350187169fe421115203dc26a011c4d2a8879de36e94cf36d40432aa653185a9ee210ba8107329fe4212554d060782dd033adc80f709a80c7134361696dc7fd6e2b0be0de043a1a579db8ffaf56af4a60c0870748b294891e0c04617536debc25a51a06eb9c5b6d4062cca32aaa8b225b0001b8447e1b75866bd6a031995b83b3f05607dbdb9a5765372bc7016a040ea519555492aaaaf93e7292c22526a02107d085555ab5af5a80444f4548b9b769d64e83405b7907ab87f5a8105a9481257919555533d8b60ec0fed3c810752da978e6e01097521cae2b52443be8d2022b8a112ca9b6a2fb5008bc2ea533079414846dd6e0ee9b9204cec18e1e79830509b5ebc87e16b83485f98d3299e6da80c6554a33db998cb4acc021d4b9feae20cb6000371abd5c690c889707619af5a8146654a70afc12322396eb57e9edc90f8f9a926ddb35028e16b445b08856652111b46079f9f0f8737820 (by decide +kernel)
  have h115 : p115.ok := Posn.run good137 16 0x27593fc9464251555ce2db6a011665db8ffadc5617c1bc087434a323313288cc8ba69ee7576a700b08f40614ea2b2aa93b4854380856ae0ef83836576a0d3a35ce5a62cecdb4a10f106e532107060c323a33334a533cdb5008caaaadabf6a4daf7cdcb67dfda6c0ce7b73d913e83050da520484222a46f286d40203ea12aac976694372e0a336a0203d53fc9465606f534ac10b86a02191dd60ebcfccd9b2de4080ed4251554e5a9f8385aab70e0405ea5d9390d40d214c22da8084755190feb74d00df6e3384b6d242ac760c1052b4ff2519098565738b6da80459976e3feb75040c56e2b0be0de063a1a4590845947a52995a46867c9a55d1593496a9806eccd2acd3990fdda8142e5707877c1edc7fd7a9cd0e0ff8857a2181070748b3ba0675b8fd02535010e269465ef27b9d5da9ddc374101053ab2bb5069421e20dd8f9fa2100c647442653379308df6e476f0cd406195a7f928c84228ad55386d5738b6da80859976e3b43f2246e379db8ffadd410315b8ac2f837828e8695e76e3febd4f9d8183021c1d084455ab718da8047134a3378f97e0c04647434462c23e819b83d5b8bad4062b4a32aaa8696694a6d3b6a011a55b83b3f04740c05a9a5765375e9b3a7c040ea520495e4655554cf62d83bd3674f8041d4b6a5e39b80425d4872328b2ae8a1294a91122d34b069db6a0216c5be5786f295731db80179ac1e0a26e82040a75ebc87e16b8343c250d3299e6da80c65548b3e79a600acaa54479598083a96554d9be15f6346e1e883f069297a1a65369db5028d2aa3b5706931c38af853857e091911cb75abf4f6e487c7cd40c385a32aaa8251555f27ce526c78f2d20420fa92accb6e60c3f1b535675c6b45307ab5af5a81044f74eb2741a02dbc83d5c3fad4062d4b884815e4f170335010 (by decide +kernel)
  have h116 : p116.ok := Posn.run good137 23 0x12089544ff2519204b64b6f830116651469fd09b71ff5bb6e3b43f594ef96e2b0be0de0a3a1a459204a44322750115a5d719dd066cee2ddf740ceb75021216eb0f626d27e8129a8187135a499a442b24ac889a183edd1a8bda0c101ab4eb27f928c84228aa379a6cdaaa70da80859976e3b43f1da9a379db8ffadc52b3e5b8ac2f837828e868cccd2153292d3ab32ada408647556d5fb50086d28caaaa1955a42a6525a4cd65635010c8e8111881820cb2c75f0457d8d1b981d0db499bf0b696dbeb0f929b4eda9910afb5038d2abebb5e7f7d6d5cff504139bb6c675372a2e326e3f5b66d40c196a7f928c84228ad55386d4022ccbb71da1f912371bcedc7fd6e2959f2dc5617c1bc147434812ac6bd14d221913a810e269466f1f2fc1808c8e8688c5840e47becdab7175a80c5694ff24097dccc21fd8373bdeecda98a060c2a94fb50205caedc7687edb8ffadd445d3a080c74345bea7c34239a86e41ed92d4b734b5a97e64935028a5abee4665655594555654f59354d94da76d40434abac1cc1e508d14c19f51e269b76ebb076e0ee9b823e5bc38304daed5722799a593f056b843dba851df41983eea6a050e2d3ac9fe481252a035bb6e3b43f010e869025221913a808e26902731bacb4808c8eeadc5d6a0115a53fc9024a5406b76dc7687e021d0d2048f916a87cc6eb2d204323a0cc339985405f418106d2a4aaaa16fa9f0c6b14e5f00852d4655553eb6ae7f8110faf804196b9d592199c38b0b766c3f36e38f989079d699a101458b4ff2519204b64b6f83011665d07bf8fdb71da1fb6e3feb71585f06f041d0d28c8aaaca1652169ae1ac79ba5ee35c1abb27f7c040ad56576a0d2843c41bb1f3f442018c8e9024fd025354c5e0685021c4d085494cc61161004665735266bce4139d7732c77eca213299bcf650f350286568caaaa7bc9944555652fe4b16921f75cf804133a2aab29b3abb418084da9a35cd690114d532882092e6f60d3b6d4042d8b0610e9a4afb1a37414b44690fd45edd29b4eda8146955322fd9a5167cff12820a0c5b4814181832e96441f968c3808a96b31845841130f6f2743945a6094673496c0006e368eced394f80e0d5df50b4b5f8a47cb0cd7ad414332ab791a5a6e0ecfc134aeca6eb03ededc740c05a8143a95ef2fd928c8565fd32cb34a5c5b6a021a55db9830fd73303da6b66ee424c6ee66f04113d6ccb86b0d6e864bb2d2ae7f71a40c54b55908629e7fab883368eced25b0001bb29f01c1d866bd6a061995dba2f4f32a9b660ceba7734a33e9983a13e1d060a147a7f928c9025b25b7c1808b32edc7687edb8ffadc5617c1bc0c7434316696e819d6e3f4094d404389a5193154b0d3414be5bb0d61db7018c8e9464da9ab34bec0fa6f1c3946d4063a2a5192c4d81f6f6e010ea57a623aa46d55c9a666fb5c3d866bd6a041995a95d50cc8c87f5b91844034cd00df6e8d45e107317959f5154a9c3838a569fe4365a96dc7fd6eb9fe06d45617c1bc0c7434251556ae2036a011c4dd3ac9d0680b6f20f570feb5018b52bfc4555650acaaad5b8bad4022b4acaed41a54029143810c8e8caaaa16555529b4eda8046954e6ded34a8dd958702162d410164d3395f660edbf0d371569a9837c541d0645b1be1c182ad4cb769b4c1dfbe830203cd (by decide +kernel)
  have h114 : p114.ok := Posn.branch 0x6d h115 h116
  have h112 : p112.ok := Posn.branch 0x3d h113 h114
  have h110 : p110.ok := Posn.branch 0x169 h111 h112
  have h108 : p108.ok := Posn.branch 0x269 h109 h110
  have h106 : p106.ok := Posn.branch 0x239 h107 h108
  have h104 : p104.ok := Posn.branch 0x139 h105 h106
  have h102 : p102.ok := Posn.branch 0x75 h103 h104
  have h100 : p100.ok := Posn.branch 0x22d h101 h102
  have h98 : p98.ok := Posn.branch 0x329 h99 h100
  have h96 : p96.ok := Posn.branch 0x5d h97 h98
  have h94 : p94.ok := Posn.branch 0x24d h95 h96
  have h92 : p92.ok := Posn.branch 0x235 h93 h94
  have h91 : p91.ok := Posn.narrow good137 0x5cb518797444ef0807cd79ba520a3b7340f9f6a05 h92
  have h118 : p118.ok := Posn.run good137 21 0x12ec9044215250f34eb2fd91999a56143cda53026fc3810a969465a7ad1b54c6ee66f02113d7b191d06ccf2c9f00826d5fb2519040fc106022a5a51969eb46d531bb99bc0844f4d0b713500845e8aca4a4096850ef63d0e0ec335eb5018cca8aaa520a2064ab0d9b160db378d35018c4edaff79792bd50704b88c09a55cfd135020dba37c02b4e3ac9fe4a334da78da8ac2f837810e869464acab641808c8ea3b7866a010cad095564a396fe1c8558ec1a3f97a6a0314adc4240af218c8fa0ce6e4b349e2e066a041b746f8046dcfd993ae4ef2bbc0de14082b34ff29af28195f0cad37863d7c7f0302ed7c684edd7092f9b9f16bdb75b7bfe6ea144f7060a1c6afd922c9fe45556508d8a58805f800dfb637b6100c725455565512ece7f2ce2ab06043a2a32aaaa4a293bfa6853d83021c1d6cf594dd9c72760c081e94216651afdc76a0103b52089fe5f0cad37863d7c7f0202edd8f7c70602156a2aab28111252b9fa06a01194ddd1ad7047f3a5da803477be0184dae1c5037569f510f24bde9da91ca13b5020a3a9044666691d41c66a01036d6acda7e208494cdcef804329ae28ecddc5e4b63acd4a466f3da10ed4082a6a4111999a490f3f1a8040db5ab36d660212d7565be010ca6914eec7f743ec70722b419bd5676db5020a1e9044ff2f86569bc31ebe3f810176a0f6c96a494f92d5a0180e0c0c52d48b27f91955551fa4660cc4bc8b5010e0e8caaaa6d1b08a829fcba0cea8dfb5018e8ab67aca6ece393b06040f4a224331b962059b4ca55f38349cb78d40828db6ceab9bad48f7374db383833dceaed40836e8df00a9d9fb22ab1291ca13b5008a3a85644484c900ce02092e6f913146de042d8a759057a4b08020dca00bf0da4d5b45b4d96f336e0b99a8dc792a29a81445b5e6d8bba926f468325986f088eaaeda8106dd1be01d2b1045ab251947f2f4d402295aaaa92925f2eb54054bf83021a95b84806dc368f41b95cfd035018dba37c0394e28c95e415e92c2008372f5e5552551a3e27695c82a906951d8e0c0c1b948dda03e07ea2f6e2bec68dcf9726d9b702203e23aabb6a061a55812788cd65bccdb8e6e48348aa889833c9514d40a36e8df00c5b98314b3cd0a32f838ad586d485b40da81070d6473d5370ebfee6522a0f8fe37e981dcc46e9b5028 (by decide +kernel)
  have h120 : p120.ok := Posn.run good137 20 0x4eb24110944943cd7ec9864ff297832a0c041794ff3274ff214153b137810ae2b8799552cd87e6dc8e7df9a80c58b4a327f9c1e02d06020dca7f9939cb90a0824b9bc085b15c8b8aa9389f5f6e491780d4062a5a404581b804177371925026a030b8d0954a48a8cc9a8040eb4bb232aaa8a33414be5b90878837010c8eb8f232825d736cdc637049a80c38b46555528da7f8701162d3bde6ed5ae8fae0df0f8737818c1b7dd83863b75c2f0187bac1347373329fb6ea8209cdd1719f9a753c27b76b3eab84060cb57ec9044bb2108b28c6e0935008716da6dc06e7c3e1cde0403da0889295cfd035008ca6954569b5bb4c97123870211cd69f510f3186c21a497bd3b568cae38304147528c9fe4555650f9f456f6cefdd06043c2a2aab2842007c43b517d83021c551955550c1bd60c04707682985374cf571830206e51555945d9b57630dc0a9d89bc085714ff338e3f216c1eff41810ac697665334bbe0088e6ee8d1b82b52454dc7b705da80c0bd4555653565ec64441ca66e77c02194ddd1ad7056a47b9b8f73abb501853a8aaacab04e84dd80600de4082ad43875dc43a092784956ecedd352919be0ef173f828a9a9044666692448406a0101ed3cc9fe46696964745556532d77283011a1d63687e34a6e454664d404075a1596ac9cdba06a011e159ac0cef8ae7e81a808653450efe3f40a603835c2c58d338939dba4e6bd37b4581f6a06143d28c9fe4655553287066a08b4e8f804383a4118cc09efd22c74e1d7e8fdb5018e2ad0530a6e99eae306040dca7e8271a55f62bb49cab1b83491780d4082a5a4113ccbee523dd935008636816d3a82454664d404075a7b3e35a9d98fe3490890c759c6d0cde80ce6da81458d6dc1dd374d14566ec03b1ef27f3a5da8106eb85e014db3f64565254d4a466f0115350ac9765ef3e2c20083d285ccd46e0c6448f8792a29a80c45b5bfeb041915066831130f6f28fb8fda8106eb85e01ccb10448b25797bcf8b08020f4bd79549554ad5f85a4ef3acc38103d28632247c125576dc5b0001b9f479db321ccb38347dc7ed40c332abe56a60d0a6c6b757d9f4697b71c306792a29a81460dbeec1c31dbae1780e2dcfafd99f58314b3cc56ac36a590006d408386a1fe176203ff57c4488daa6e00301cdc4d619df87a837b7830 (by decide +kernel)
  have h124 : p124.ok := Posn.run good137 22 0x48b27f9495554439cae6e0a513f26e1c0829d4ccd7db4a322396e487c7cd406385a4094555653701fe1c04475515559357ade6a0103d5db8ed0fd9427860e0a7bfb5018e86a4aaaa455564799af9a80427351b1ae419eae6a6ac6453b0704b6f5a81072352555519e52ae63b71ee7576a020a759af98ecaa9b53dfcf5c7035018e0e90e5b13c7291e71a78714b546dd15ab0da81070d5b3d65371db18c6e7d033b06060f4b7d93aca7ccda98bcacfa02295a92aaa8ff30535a9a4042b55831733cbe6a617a0214b549555583932a1c0442f51555963229d83011c8d8522d2d260fba9a80838b48127596868ecd43133fdbc080dd4eb2b67d4da6d10f8418105aa8564db78bb4b414ef6994cf36d40632abb54661e5e8642be365c1983030d2d204c525112b841ca53bb691071b6dc03350da6533cdb54dcb0b8706195563922cd3b54659e662f033e818e16a2aab2d2525cf802187a92aaa9a4ca34453a3c76e10994cde8f3959a81032b4957ca37668add6e6fba38dd52ae35f4104e34ff28aaac88134da78da80438d4eb36887c20c042d576e3b43f597bf96eb52432dcca4909a41074348124665e60c0470b51555924aaaa7d80dacc021c6b8c8a760d1b1ae41cdd23f873d5cd4d504b6f5a8147235155591d64af2aa37083c5f6e020b55beca4e265698e7f1f0e0415abae396a0edbd9cb72b9fa06a03194d204a2aab21d4966d20223ab35f341fd7aab03527e8566f031c1dd7985d043c0721b915199350181d6a2aab24a55641aa6b60c0438d5286590934d68505e72d0ab48ef5a80c3a55286590848968507bfad0ab8566da80c3954ff30a86761e0a6b53481056aa4aaaabbfe6a9ad89e394852d51b7018e1ab866216e81bc00d28ae809a80c4ab51555910262b561b5008e1ad5642826dbcee1d6d019b5010566b414ef69bc4571071be78df165989b4a225708394cf36d40c32aa6062b5bb748774122bfb66a0311ad3fc82aa32bd5df4a45617c1bc087436fb20a8acaa57d933365c1983020d2d0aca4234555932b670e0414eb6dece5b95cfd035010ca6a2aab2d7401ca98c8a760e096deb5018e468504c911a29de22b8836829ded257ef51b841c6db74a679b6a477aaf0e0e32ab703905e729f4941d1b29e839b9bdf0e649409a8142e36fb23d93fca0f6c96a0114b5d2a1e0d27f4e5da80829d5f47c7c403c218775e0260d20fd6e5d4f2379354c605e6f06139545556488a8c8066a1b4808caa82cc3259efaed32a8d7da4af2aa37083c5f6e3e402f0e0a16aa9a80d53713ce941dcaa6369b51f82dd374dee1e8e921419925006a07198d51b50af2ac9dd1e4448c03725bd838326ed02dd972051a4f226b35038 (by decide +kernel)
  have h126 : p126.ok := Posn.run good137 20 0x9165fb24113fce0e7186edb6b3cfc0405da7f93a9f50d202259ac18b99e507b64b5680603830314b51555947f974822306022d1a7f9588cacd5a503de0c085934ff2753ea1a4044b3671b4337a04a6b6a02163520895455cfd0354995b38702194d7d7eccfac18a59e40870d45556531c98c7c01143d155594551573f40d52656ce1c08653415e93b2ecb7bb82021535d4ee8b089038e9b8b54c037092e3f6e040b953fc8caaaa484efd0602386a41115559491c3fda8040f34555652298576a0109cd7a56defc4e77460ce97feb5018e4a8caaaa155594da3611517d2f5b48108ea8a7f2e836d38fd0659c5560c0c7454655554d7cc7654cca7d0a625e45a80c707487395cdc14a27e4dc3a322396e487c7cd408385a76c631b9b3d6537671c9d830307a53fc8aaaca2088e7d566901162d273ba306f4adbdf8e97feb5018e4a8aaaca511e1906023a2a4112025d8f202386a4118d7232defa1f01bd35f11c1818e0e8aaaca7ecab21566a01134d0ac9a82fb870112cd1071b6dc7e9a0daa533cdb5018caaaa3ada659aaebcdc34e4fdbc0c0ed4555650f2cf295a0a306022c5a3433292e78d4352188686374362d4062d1a3433299d36d435304c686355e62d4062c9a7f92152589a753ea1a4084b346555541ce655287dd370e8c88e5b80c70b66b5c8c1e8649c693fa896d406156a2aab2882290f8f9a80470b5ab21590a6c56d40225abaa1ebda6dbd9cb70da3d06e573f40d408329accbe6dbb746b5c11fce976a0309b57ec8b2aaa48468aaa9fe9e61c0858b549e4f3e3f3dae8315b4b4cc020ac9a6e0720bc891e2f87060b8d7ec82aa4a41ed92d402296a0510568e51f9889f0041ab4ff2e904460c045a3705f4341666918695848dcd40620fafa3e3e201e10c3bdc2b3f75ccbed8d3318179bcfe9cbb50309ca8aaaca145494ae7e81a80465344662548f304535bf2f8a477dcc1a6a081eb74df6818789ecaf0e0c269a29bd95488cab626b64eca8355a9c6d224aaedbb5083634b25ec483b0cd7ad410332b74d3e9e6f95e1bcda91ee6e9cb1070695731db8f73abb5030 (by decide +kernel)
  have h127 : p127.ok := Posn.run good137 22 0x12ec9024215190f54255291edc176a0102f53ac84aa52d88dff0802196a12b348d0bedb5008a5add2f9e7e5f4c6cd43133fdbc0c6dd1be011bb1fe4932b0dd1da417e0037810e4a9164ce3e9b483e8406f021c55beca2b2aa6be6d0f802117a4990a8584d3a9e13db80832d6e5531b48c8a906e324a00d52c2f561c106636fb28ab2a9b6fd43e00843e9166e4fe3b74ef02a69020c75d50f5ed2368f41b95cfd0350138738704194d21c25ef39b86d60e0a6b434d3be08690412d53acd7e5255550b435787010e954a59a4ad436da8043956fb3372c7e1c042e341d77dbac174146982fe08d206217a8aaac8c0c56b76d801e820211ad45556572a98da629aa043810cc682db7877564948f26ebd01a5b5436c1b394fb8329bf40de8aead9a81c6dd1be019ab1fe57343ec180856a9bf61c6e70e2c2dc0885cd9b361f9b7675a668405162d20894642556550530a6e0106e53fc84aacae4a84aacae2a81219aa0a9c634762d2738acda8086654556254a679b6a64d11ed2bd5bfda80c6554f6e0bb500817a9fe46ae793e7d5b880e5374df8969460c0c72546ab7906f6fb887ccdf4dfaf073e0c0c7154559252ba6b36966308b08738acda80c6654556251930ff694a826f08bd5bfda80c655575fb7b72e6bff7d020ad536c86d4f23f9d2ed402136a1b53c8f70d1b50084ba81219aa0a9c574d66d2fe39b598e7159b5018cca8aac4a3261fed301e7de097ab7fb5018caa85362b6a465b48dc4384bde574031be02096a8b0d4a6e7d6e9cdd412a69b9f5daf428b090d850503cd3aca4aad221563b0602295a32ab491dbc33500865685cce86e39b92cd278b819a80c6dd1be011b71d65fb2f798ed1dd0e022a5af79b6b29b0602227accf2c9f1ec647418104da8aca4a4096850eab538da6c335eb53d8f4383105ff70e0a332b6bfde5e5f1716c1ac0b33695c4604d2ae7e89aabefbb34830dba37c02b4e0954a4f86569bc040bb4ff2fd924cc1c25666019e44d334037db80c52b4b6000375866bd6a0219957ec91645347b330ea6e4693cd86cd40628da57ef51ba533cdb5010caad8dc6e777d73b4dee15ede0d6d019b50205669fe5c3448c1808966be34276eb6f7fcdd35afed99f16bdb73eba667d050e353fc84cad263358cd402383a519455564a474e94942c2d294188cd6ea1476d062befc21c144b3457a27331585f06f021d0d28c8aaaca829ad4d2b9e269f1f5225c381856a9d4c1f69487c54d438728da80c74548b2409457f6cd402235a12aac902f11aac29169696fba38dc06271ba36e3a08d9dc5bbe63f1b6a3f4094d40836e8df00f1388b232ab48fe74bb50084da8caaaa0de8970e02172abf316da969489b483e8406f93697d060836e8df00f158b8e6541acfc3b69b5c21eddb55c89e4c1f75350287169fe426569319ac66a011c1d28c8aaaca5d5d1edc5d1b0df5f5225c381856ad0924f667d7ecd0a38728da80c74548b24113f9d2ed402136a4114094d6d402172a3fb63dfa33027bf2fcc5b6a07d080de0836e8df00f158a328aaaca0c466b75b7bfc8415f7e10e06259b6a4865ba9b4e7b51585f06f031d0d22c902515fdb350088d6a2aab246d09af944a58e0e4e9a1438189c6adb08b77367716ee7e8129ab31f8db5020dba37c03c4e7d1f1f101c24be22c3f7db702c37b6504634eef38da19bc1858d482251921c916422a98439f578169020b5550a108a5414c29b8081b94f254535008dba37c0316e28cdf678c87b66f1b060436e8df00e53852d51b73e2e2f6e8ad586d406386a40928c90e48b39530414a2ee82370109a6c4110f87c22330dc040dca7b868da8046dd1be014bb1466fed6e4387ac3b79021b746f8072ac8c88e5bad5fa7b7243e3e6a031c2d (by decide +kernel)
  have h125 : p125.ok := Posn.branch 0x1b746f8054e h126 h127
  have h123 : p123.ok := Posn.branch 0x1b746f8064d h124 h125
  have h122 : p122.ok := Posn.narrow good137 0x4c04c0dc0789f9bac0cddb702c3778404 h123
  have h131 : p131.ok := Posn.run good137 21 0x42b37d928ca2a2323c89acd40224da5d910212130248791359a80449b4812aaa8c91e542348085ca907ebf8898d28cfa04247af86569bcc5a59351e3df66a0302eddaa330f25bca3a0d10f6134de469d69360780d40a1a5a759204da2b5e750111ad1271ccdf89d5cdbb27cc4bb8f770b6ec57a4d080a18da08a9488c44b431438926f32f400d406127a237bf62245ec8b4da977d6e933ff2d25bcd020c145a34eb28b3369582d93c8088d6a2aab215b1910e02331a8aaacae082c435294297c0210bd555464e86581fcdcc80be010c4ee6c3f36e2a3589079d699a1210b0443820b16df64a324096cb833060224daaaa8c9f0cad37ee9562820202eddaa330f3a7d2f208d81e035018696902449c733794dc8085020c6d2ecbbfc10877735c70e041a6a08a948fe74bb50084daed3a848334eebeee7ab9a9a9633deb2ce17e16e8ba572d40c391b7d922c84a23248f764d402075a409b456bcea02235bb383b9fb27cc4bb8f770b6e1271ccde0818da409044464b555554645730460c042e54d81e0351523196e020d2d3acb81092697798870e0418ea0a894af95e1bc80853ac848bd79db9a0cfc560141be6b790b75a97b96e8c29aad40c3c1a10928ca22a3215e9b8dc02259a88a8c8f226b35008936a2aab284d2010e02349a8aaac9f0cad37e44706830202ed5554654b9a5a0c042b369ab7d9044464c6d0444655655bdb80434b48b350fb6d49cb7b44381069a892e236694da4ed4042cab7d914d532a44384bde632fe7c001896a9166ab28aaacb2238341808176c6b5525550a6a9952625df8d204698e1e4594bc39fce976a0509b59570c6f8d3ea21e56820bb49014ef6e25ef4ed40a28ea459455564424e01b912af7350109c6c7733b8664e2bcd4040ceb0a1995a446fc5b34d00df6ec855e107317959f61375043830a56aaaa3212caaaa4a971f32a70155ae0dafba03e0186caaaaa4a64bd890602332b6a47b9b97fb0cb4a55cc76e3dceaed40814ea1995554940475954db6efa3e46a3cd83030e55555494c71e620c046955fb27b9d5da80429d6dc1dd372cd7a5692fbd74d2ccbe6db8fe74bb50284dadb571c7add23d5056a5585b866c4e37225f7e6a051a8dbecaaaa32202131102487c2409a815e93b2810a9aa2aab225ef4ed40228eb58402998d81e035010696a2a232492504d40218db4b978a0dc3310b76b8cf283457404d408255bbd980a97f069313360c22c4743ccc8c687041a959a4f72f369f88212e247e3d2452c483b6f672dc368f41b95cfd035038 (by decide +kernel)
  have h132 : p132.ok := Posn.run good137 18 0x13fc82aad2e0e82aad26e4d78d8e9f36e60f01e1788b275924c84aa525aa90445952516121d822ed18b0804159a022602408503658341b5cc166a0212cd7ec84b467750109cd4ab98edd6a47b9b8f73abb50e5d836e040a752088a2a4a5cf60b0802139a022062408520ed8441b5d1b66a0211cd7ec88656775010acd4aae4edd6a5e39b8f70d1b509bf8f6e0409750b9146dca15d6d9417e0037818e4a8caa4ad4f09edcfdbcedb80832d48226d97c37b8cc4d1351a457a6e370189669765f11183312a7686914b020dc06239b623dc5f0ebec8b4bf6b036e0314b5125c7edc9038e9b97715fb716a9806e47ebe6d20a172a2aab286552556340504c8810e4a8d336e675a610d4c29a2185e4183f820aa6822a5214b020dc29f0220c084734a32e27d7db8e558dc1810a96baf6db665da1dedc7f3a5da80c6eb85e014db0efd836e24deb8f84a3b8de633027bf03e8406f3183aed40c1b935e363a7cdb983c07c5622c9d6493212a94a69a4094654650216760965ece3a81096aa2aab2db66fcf80223aa8c316975fb7b724b55c6950f4f30e0615aa224601b89bb40b721b3816e3c89acd40824da409445464b2e041d4044755155596d15fe7c0112d54498b4bae73db926eb834a7dce3870309d50b99a8dc853635b89ed86b71e4a8a6a04116d58cf7acb9137e594f573535018e46a4aa329a01bedc578c35b80852b48139fbdd9e662f034281065692af946ecd15badcbecb75b9bee8e3748df516905138d45556492a8c9b2a208264406907be99b7084e388508fad90b1be79dfc103554a3229fb1dba0dcd5c181069a822a525d739edc96df31a408936418184eaebf38466a5fe27068afed9a80c6eb85e018d72d4e4965b886b8f9b89b120cd9dc5bb9fa04a6a7044aed40c1b935e363a7cdb983c07c4e (by decide +kernel)
  have h130 : p130.ok := Posn.branch v130 h131 h132
  have h129 : p129.ok := Posn.narrow good137 0x119d2c3717196e6e02 h130
  have h133 : p133.ok := Posn.run good137 1 0x2019 (by decide +kernel)
  have h128 : p128.ok := Posn.branch 0xf8 h129 h133
  have h121 : p121.ok := Posn.branch v121 h122 h128
  have h119 : p119.ok := Posn.branch v119 h120 h121
  have h117 : p117.ok := Posn.branch v117 h118 h119
  have h90 : p90.ok := Posn.branch v90 h91 h117
  have h88 : p88.ok := Posn.branch 0xdc9af00578 h89 h90
  have h86 : p86.ok := Posn.branch 0x7c h87 h88
  have h85 : p85.ok := Posn.narrow good137 0x2d5ebe207fa77c40b5d3b881ff4f710d267ea215afbd443494708856b3e111b73079f9f5fb337cc5e066f0b h86
  have good138 : cert.Good 138 := Posn.close good137 h85 (by decide +kernel)
  have h138 : p138.ok := Posn.run good138 15 0x33991c4dee41136d56c1fcebcc6c18104e6cea4ea2e5351d6d286a021a4d915d18dd235761b97f86134818a1edee6a6e3341808a5aaaa8b26381d0d58099760c08707526a463524ad426a020e2d044a2a892450c04d4022e4b7b9387a64a60896d61ce84ecb4ac3cf16932f00d060a0e6a0960d9489ba32b706314c6e3ea87cd3886b820c1451b4113ad4569af73935008b92dee737e834180839ad0b86882355be8d46a1a59a80c70b7772aaa4a8faa1f34e21ae083587a5ad20628da7af941f0e5b09374b1e9d666266a0f8b5b0b5a81438d7352a458760c5be13c18d59a783031c4d89674f06533c79e7012d4c1c31e9f6e639dd4d30b809e0ee8258b5038 (by decide +kernel)
  have h140 : p140.ok := Posn.run good138 13 0xce647728d42cb91a0aa2ca94b4441008e0eaaa8b27dc856ade6954a6ecd2040eaa1098bdb0ed202178b1c225e26135abc4e55c18772959f2dc9e1019bd301f0b74da6996e071d0db866baeb184ca60e2f8bec1d290e882495a84d4935231a81838b453284a34ae9600b535ee726a021725bdc9e6582ef6b54503f96902095d33eee2aa85e9f5a6f6b6d41818a96ca75786e517531061bf0b61c0c19d45337b9bdadb506022a5b7b9450c04d4d7b9c9aae9600b5018b92aaa76d6a5ad85ad4041c6b7b9044d130326633911b0604139a089b50902dcad13b1a808633411322f8c5a558ec635010ca69aadf46a350d2cd404385a2991088347e2820117255261e9046bf335a8c1c06b501872ab83c5a698c27b70717c8be0e72206c2020 (by decide +kernel)
  have h142 : p142.ok := Posn.run good138 15 0x1bdc8226fb28aaac89328854dda424fc4418106ca9aadf46a011c2d411064884021a80468b50f9a241ca5c4d6a0216554555642a93aaa64d2dd650a1f46049418185d2a5332d83d96748dd734805a80c5995f1732be65279a8294c15306ad13b1a81063345328caaa85a259c6060804633594d2034d8e8968345c06906062ccb1925e5e4ce73e41a83f1a820f652d06697cd5a8142b551555910249333c8355a8044b5565e603e2c4b086995670ed2f4a90e0c1036551542d4a8efd6a011995c881e8ccb026d9aa6fd97c1ac31146a041c4d30ca32aaab7cac31146a011c4d11d2430598cf25a9a6f8a418189729e65555254dd1d480011c4d3309c8f8afe791f25477eb5018cca8844532191a45a404363617010c1c15e0e699be5f50e06174a788a2da5fb02b41a930f48235f99ad460e035a814395613605c4c26fc579a33a24f8b1059a0e9dc44b5028 (by decide +kernel)
  have h143 : p143.ok := Posn.run good138 24 0x8824f3229945556482a8cafee0ec3bf515a87020bc51ecbaa3308534be6ad40415aa089785ce7138a59fa185ff29378185ca82267423342008dc28f585d6901154d45556482a2c9d02eec386dece87020ba5044c566dc89c52cfd0c461f49bc0c2e5477379e69a155dd7ab501055a82267423342008dc28a93096901152d044a2aab2b0681ed4022caa8aaaca9b4e7b5008b1adf6592e92418083aadee5b66b34180839aebc40489ce4db1129e1019bc0c7436fb2e10ad5a9187e5349b4ae483031745bdcdd2c016a3ebd94d2b64b9a0c0c5c949bd02b7091e346e0ad64ad383cf1a101043b515559232a32356fa6d2021caa6b9318ac7fed6a011745396c24dc107ea208f3437b4ac4093695ad85ad4aa9db5a81838d4318a6370658986ec540f8f80628da8aaac909419383f8c69010bc542506574a5e9a4042e94333904fba2686d1144ce84768412159edc60e0cddc142e54113960ad9df29f8f43010dc293a1656e942bf2d40422da089bdcd4d84c6e3aac0d06042c6b7b9ddcb3a87d52dba9eeaae0fe31a55fd79b50205e2997806838b60faddb89899b82fa0b375bcd466e050735bdce80b2465ba5802d4b64b9a0c0c5c97772033d29a40712334841efa821d73bb0608166b4a2d399a3fcbf3354f5616e31ab18d40835105f00e2b95545920a8b29e28e2446752bf9e54266a0203d50ccb5863e6934c2570e5bfb1a1c0c2f1685bdd330ca79487b16b270662b8b1a8106a20be01c9722aab20a5164b5b0b5a9553b6b501071aaaa8b2555254d22bf5a610324c381033aa855ac87635b94d27a6f79f18886f3e4e318e8750f8b10e0c174a249375d6b681cb750b86866350d2cd46ab7d1a8146a20be01e17639de47c951dd2d4042b2a7999cc8224158191cd5f72ed5a7a08042cd6f7275581a0c0458d4d612734a4ad426a0ba08706061c5a0a20c91a57b354ab4ef6969f768d40608fa648489e6a7ab0b70897198331ab18d40835105f00e2ba732aaa2c871244b6ce0c042f15f732c3e260c040f94dc2c73d9a9ada691120070617410e0c1038b555459432b8d69a173a1040408fb337799f285bdd3305cca78375dfccfa62b8b1a8146a20be01c972aa8b220492670c81ab500895a92c3cf8394b89ad4938dea1c0c5954c32aaa32aeee164386f8a9879ad7f50e06274afb9863ea6dc22ae1601a457eb49ba35569040ba56aeceed329d5e1b995b2db4a8ba98830406751249baea6b0921a6b681cb708950383a88f51006a1a59a8d56fa35038d4417c03c2e95670ed2b2f301f254889b48631e76e348f80f80a1b2b7b99cc80a832716aaa8b2a170d104729e85f00870b6a09b3b72b518c694691d0d406139a29942b1bcdd85de4db8d2f9ab501856a8c66a7bc7372a1e336e3696eed40616aa79901506462b8b1a80464b43331209e60c0462b466d2043435d706f02095d14c8e24c571635008c9682d18e6e915ce6dd9657960d7d3d2b50205e29e641941949b4c327af191a80451b46ddefbaa1533e6e5447a6dc60e035a8103955ff49937332e257f1c7d0eff4978ca18106a20be012db4e655545950b86882355be8d53762f60c0c6a20be01e170a66f737b5b6a0c0454b555459528a9682355be8d404385a72d849b9553b6b52d6c2d6a031a882f805c6c994901e43183fb74a8efd6a031995 (by decide +kernel)
  have h141 : p141.ok := Posn.branch 0x1a882f80696 h142 h143
  have h139 : p139.ok := Posn.branch 0x1a882f80536 h140 h141
  have h137 : p137.ok := Posn.branch 0x1a882f80734 h138 h139
  have h136 : p136.ok := Posn.narrow good138 0x322da479937dfaeb928645b9aa54f353571fc6a05 h137
  have h145 : p145.ok := Posn.run good138 10 0x8e243023b9044a7ab666fcb06c8ee04391aaaa2cb732c1334da6996e5beb74d29e1019bc1c32337828e86a1824b7c05cffadd150e0a106ef714258e14b7c05123d155220ea730549b8e67d4b51ccfbd6a041960dfabd5df0132d8302fb95a5534d202247b082041d6d42fd3749ef17839cd52f087e51fda81465837eaf577c04d3693a3631167172a275baff44e7003289cb056cef39c1d1e1d784337838 (by decide +kernel)
  have h147 : p147.ok := Posn.run good138 17 0x8e26f721094555657a83b9bce8f3435010b62dfa7319e4b52bd627853a6f48d40625cb7d99e41aad474489e155fdd23501896ae90904669ae4d2dd6fb6420c0c5c219a016a702242128b4cea2dfbfb5008972a2aab2bd41dcdf6d2c820c085b1754125b55ca4d36a020765084a2d2da1cbf96d40225aa8aaacaf507737db4b20830216c5afca6ed528087da8081d54212f74e0e226c1433781039aa2aab204d034df70dd81f0085d16d714544ed2f8a89ac8a9d138fd43a262f80cb50284e6a2aab20561257973c9486aa51c1dcb0536a030da50560652c8c4949ff781c1ca133f6a030d95b7e7c106802989a80839341128aa24b54125b53d6c1887020765084aaaa327d47550e0225aa8aaacaf5077379d1e686a0216c5afca6ed42e44321c081d551555902681a6f70856ad4042e8b52b0b5ba410b2b4db063c838c30c2d2082e10cd00b33a457463748d5d86ed39084ccd75af5ba29ef142028cb06fd5eaef80a87c209bdc8845e0029a99f5932873391b9074755f20d7f3aab4840504833696eed40e16aa21179d6cea6669c720cf91bab4d18696833e5b810e697cd5a8182b5650981b5008b891fc035961dcdee53c20337808e86dee53d5b337808e468e40af7c9cc8cf0804136b52da31baa6c263744de4266c23432d44b4135a81465837eaf577c05636934d9f1114263e20486a7c45a467289d79e8d139cc86a2484b44c4c709498984d8131242709e2638773c4c271a789cab6ccef369745b93b99337878 (by decide +kernel)
  have h149 : p149.ok := Posn.run good138 24 0x4332089bdc9624f328aaac95d48eb70088b6a2aab2ae51e50602325b11b4c5f0044974f32109445cdf060222da109438290d402325a7eee31a80409f51555933e461830112d5db34dd123512bdf329372411e31f86abdff3d060a1a9a3893cca2aab2570ebadc0222da8aaacaaa83841808c96c451117c01145d3cc842511737c18088b68424d083a35008c96ad6bec6a01047d455564896e860c0453571f4e7448d454f7cca644d04ac7639a9d0acf418285a68427b72d594d60f543ddc1abbe4e6939a0bad408196bbb9d9886b0717b1ee0d5df81349ce6c96a040ab5d88b90f340d435dc0825b42122feb96205ef58c46e08216e6b6392dc9e808216fedb33e8304e69d3b6c6e35327cd2434bca1d5f6834182039a9e6655b26b533e8166a0217153cca2aab2c69e451343688a240231ab50188b6a2aab24f413d0602329a109b7cdcca56c88194b622e43cd0350d7704096d555465b1f8f2191ee00be010c66a1d7f86e584420d22d3bfa1c693d2438203aa8ee6d4357372d93776a021baf5280566c799307e4cd419a93dbc083c544fb30376c3abe66153152d35b4095baf7f1d41828d440140362e0448825555190e251555948d5d86e01143d455565959a81f00451b60aa84b518b79a690213a5203233201487d0021a8041e94b14a3aad1be6f83460914d2acafe1a43716a43dabb186e7036a2d40e2b8a8aaac877258a51d54ea8d5b50105d2dee4f36acb480855acd8847553ea714d38c6b860ea992637020ad2df651555923ce566a010cad4555649373d9a80434b5e5dcba959206f83109bdecd274dbe08105356f728aaac8f226b35008666a2aab2407f6cd4021a9a15725d4aa2b70c1bec0af668a6c5f0408296a0e1c41f255b26b533e8166a03171510482a8b28ec526ad741275a8085696f72aaa2ca7da9d3fcfe0c883020d4d0ab92ea509bf15e449ae5c046a092870414b50d4a92aaa0ab92ea4697cd5a883f60c3dfcab5873da1e10e0a15aae9efca1e2c07ebe14cf1e79863d3edc0880061ee8258b5030cd2c23e6b8921a5e50e74edb1b95f68341c85ab087051a882f804e6c3b91c4965cad870119c54b6d2ad2b64ddda8086a20be0159b0632006e270a8adc196531b9e04e342663c3169c9b2a5060c35100500c9baf7279914ce4d9528301126d970cb6aabf9d55a4fac99439b4b776a041baf528056ac79914ce4d9528301126d0aa2aea573feb1a68c34b419a5f356a041baf528055ad52da31b8dc2bf34ac3bc68325a09ad40835100500d8dafbcca3e0395d47d0c9862d3b009e5b9856b035028 (by decide +kernel)
  have h151 : p151.ok := Posn.run good138 17 0x23890449e644137b93b6b4d06022b4a8aaacae1afe3e008ae2caa35169270a8adc0424da8aaac89ba32b762a1e07c02146ddb95611261a951d59f40b354a18b96a44befcd52ad935a8185c48fe01b8b22aab270856ad56d2c81f0085d14772b4dff9a6d4355372d93776a030b35104dee5c1f8b348084dacfdffe75c33b5cf12acaee0d6981d352e1c7a6a050375915d18dc0b45f5ba46aec3731397d6e814145080a32c1bf57abbe02a1f0224f337b9201424213386739f20c4146f41a3f6d96942b1b4dc6af255a4d2f9ab503056a8891806e0c6400dd2a8d45a40c49b5155591374656ec543c0f80428db14d8ce099f40b35225f7e6a943172d52ad935a8145c48fe01b8b0ee6d4355372d93776a020b355f267ceb4ee225aaa71c6374271a57912dc5ad40a32c1bf57abbe02a5b5ee52a959200a626a406358d4041c9a299465554e10ad5a9bf9f0b50c59117c031745465555b35591b884888bc810b328b4478a4b41a30794831f15bd060629cb461a5a0ccd38e41c63e397942b1b4dd1925e5e68fe6f419a5f356a0717123f8055ac2113391b9067d6b0a1cda5bbb52fe75569080649060a2e247f00ad5aa6c263754b68c6e25a09ad4947765a81065837eaf577c0563693911b1114ad362049786c410699d898db8bb1308fc762483a6cc4c6e799898494b313960b19dd3cd4337858 (by decide +kernel)
  have h153 : p153.ok := Posn.run good138 18 0x20893cca2aab246a5a424cdca14042e547b28cc948ce73e41808a5aa332b26be828d4022d4a856379b91fb6cb49abc9569775162cc697cd5a8142b547728cc3496978441808a6aa332b2612280d4022d8a72eec9b8f36acb4ac455569c0d6a2ccaeebd5a8142ad47b25b209d4c168c7373553b26943df3ed408178a3b99c4e4ea69b5689b98d159349d51ab6a040ba50c6400dd8865fa0f2b3aa3e018d440140326ec75248f8cfa059aa55b26b5018b8a8666f7227d981bb533b3375edc7a8303162dbdc9e641581943b4b731603f5f00466950b944b56176036e020cd53cc82b03287680b0ca74f7e50f0ddb71a4086694d2f9ab502723a82020ad5050bc63cf6e050d5b08d57205a50e73cb50204f2d0133689cdad6d13b85519b9d3df137b5f4146a0516a50560646876e1a8045936f7229915480d11669a7d60cd37412c5a80c66970c0a1b7038b9e7c020ad56d8ed90618c801b89c2a2b7312a866a041baf528064dcfbf3c9b8724e3bfe36d6c85a2e3e50c08351005009cd83323b9a7d67506022c5a3b9048bee5eb3ca3e00869682678f83074f1f06096ee2080c335664bd8bacde449846be828d4062d4a3b9016554eb58161c0467154595508e34587010dc504880b02a5a6a8b2aa42e7e2d43214c5f00825b4cbe882682678f83508971040619aa65d315a546c74c1c3e4317c0312e51dc8e25c0db2b5008ce2e057ce87c432fd060424db6709ce0e4f7e4c1ce6b49847083f4d36a1ab9b96c9bbb5030d44015baf52b5105f01acdaf726b914ca2b2aab9e9bed28c1e520c0853964e710438089a68a6515955230794830114e525cd9ad55db6d2180845768c34b41a84a5a82021baf528055ac2115551950a8325558d1083488e9c987030da53eb2650e6723720cda5bbb52feb3369080a09060a375ea500ad5aa5b463751a8527c58340d064b4135a8106a200a01b1b1e64302ca5ff5a54ad06c22516307c0309e50ccab50f36aba0962d40435100500e69a55f63b4866a4f6f020f155ed1c8f3876d05b986a6035018 (by decide +kernel)
  have h155 : p155.ok := Posn.run good138 14 0x430219909c74ed32855eda4085874f32dd2901a9b917b3501070e8664f320b4289e31e7b70084f2bee6e8258b5008cd28227079e34262a2847cb59155060621dab58899ba19886b79e42fd6a030ea57dcaa9d526eba342d070c41da0c0c3c94441b337634f327f22eae10c453b6218106a200a0131f0664772799044d462216ec1e78d0815ace5a40c43b47d7f7b3585b696a0214d553f942ea790bf5a8083a94772a2caa81c934c3808a668a6515955511f90541f2f0af4042b4aa2caa802048b52eaac17c02116d1572209b4591ae0f6d976b30fafef66b0b6d2d4d244220c185356094f734e2193d836affaad34e5305f0102b947729b6d09b8f325fb50107928ee5dcab6c38085b2c8af406e91ad18dc672dd9a46ef714221676b83051a8802b75ea56a20be0391f1ec4f323913b6d96ab4e5305f0082b947226d2535a702ed6c38105b2c320206e868ed8dc250952100c6ebd4a0192f2cbe247c349248f8aa9db5a96b616b5020d4401402e364ca480f218c1fdba5477eb5018 (by decide +kernel)
  have h156 : p156.ok := Posn.run good138 20 0x27f904482b2b2cb05955eac2808e6c3b90c09ea5256a13524d48c6a020e2d3ccb722f66a6e9480d4041c3a0b42cad916c435b49708627d944de060c7b26846622df753c18106e28604f32dd2901a9b917b3501070e866656f98b4c838e08702161d7dc8664cd1bf348e5fd7690212d502a7fca722ba31b969aed34abf5186904143d18cbf655de6eb4808572866701bd443808a5a93efaa5316f8e50625095210ce4ac34c3476c6e5973ccd20c24ba5c2e5e12a3ba9c112901783a9edb4dc4a3d7e0c145c48fe016ab0604f32dc8bd9a9ba5203501070e86661549143befe608702161d2c8a044ce878a7bc50835a8ce1c0c50f472219940899d0f14f78a100850f6190103755a96e66374568d2b2e799a633d82c382892e99a3906904cf1f060e9e3e0cb22aec1a172896a0517123f8059ac2acaa85aa590e820c6e77ed0d0e04269a3e9104b722f66a79193cdda83f85a72702a4182070ee294ee667a5525068048e61de04e3420209368f6441292b509a84e5653745268169ae5fe906081c5b56a5b9985be3941ade9f9871284a9080824babb74a624be574c4dc4309848c4304d2782ab1a8143b164f7e4c1ce6b49849b3ebf076a1ab9b96c9bbb5028cb05955eac2ae242565837eaf577c0ab363cc8e26fb28aaacab947841808696a5f2da354590d402127a8aaac91e72b35008656e8413089863ed8dd0d1ae1b80c5176f728aaacadf6c8418086a6a5f2da585710d40212ba8aaac8f226b35008666edcab089915d18dd235761b80c50f515559653e908301146dbeca2aab2479cacd402195a8aaac926e7b35008696cb620f53b240df06898fc9a64e9b7c1020a6adee5155591e44d66a010ccd45556480fed9a8043534a0187a9d456e1833d65e4d314d8be081052d5155594a02236a61ed8d080408fb2a8d45a713ce941810d440140326ec611a8f8cfa059aa55b26b51925006a041960b2a986e5015c58f321813e4a00a626a406358d4041c9a7a9495a84d4935231a80838b4f92fd92c489fc006e333666d2042a5a38913d640dcb3f1cda4084cb536b0866b62635b76c4b1ad256a503954ff564ee21aadd284353719b7d07065d3d4bee4b123a6231b967bc3b4810aa68e2474106371996476902134d4eac6902d8983e5db12d57895a8136ef3fdb22d886b692e10d60c26df41c18f5e31e7b7295a0d840209e50c09f2500531352031ac6a020e4d3d4a4ad426a49a918d4041c5a3897ecba636a53486e96d553db69b80c355478285ca25a96d648c381066ac44cb1836837ccd30b6dca0c0c4974712fb9bcc3bca67e51adaad42fd3701869a8e8570bdb439ccfa96a020cb591d27b06be9869a6446294181891ea505c983516abf06a605261192f35b5020d4401402b660c09f2500531352031ac6a020e4d3d4a4ad426a49a918d4041c5a3c11049bf61e6e495a84d5149a05a6b97fa41820716c4b8de831284a908af0ae61c0c4974772209412694dc802989aa4e1e0b4dbf49483040e4d91d27b0725f5fa0cd2ddcc38ddee28404123d697414dd9380760e6db56c3a5095d83caa13b08c5c8a5a8186a200a0157321330b89392b971284c95624e4a8ac4a1373f893933ff12ce102a257736f44a9fe54790cd49edeb21901a82c6582caa61b9404f161c4bee4565551927c0525eea40a4e06d45aa5375841820ae28424565552dfacf6a010ec5187d50cd37fcedf272f27b74e1d388304154d9c1dc4dcfc5b9db969ba734cda40184041960dfabd5df0134d83023b9b18786f9b1530a100848f671e1eb3371e7b6a021960dfabd5df0132d8f71c14422bbf688688971115d169a2728be444b7e5a98901021312950ea6269539d44e9b3f089dc53cd13391d85f65601d42e19daa778d588cde1e32c165008dda4f9a0b74a755f6e02198d (by decide +kernel)
  have h154 : p154.ok := Posn.branch 0xcb05954c37280b32 h155 h156
  have h152 : p152.ok := Posn.branch 0xcb05954c37280b13 h153 h154
  have h150 : p150.ok := Posn.branch 0x1960b280751 h151 h152
  have h148 : p148.ok := Posn.branch 0xcb05954c37280b23 h149 h150
  have h146 : p146.ok := Posn.branch 0x1960b280761 h147 h148
  have h144 : p144.ok := Posn.branch 0x1960b280770 h145 h146
  have h135 : p135.ok := Posn.branch v135 h136 h144
  have h134 : p134.ok := Posn.narrow good138 0x12747162229a42c409384588938ce31114a4c62049678c410699f898db8bf1308fc7e2483474c4c6dba989847cd31241caf626372bec4c2483d89b477d513af12fa27393c944da634a89d7d83d139d3bca26d374544ebf75e89ceb4651339c451972c1653bdeee466f1b h135
  have good139 : cert.Good 139 := Posn.close good138 h134 (by decide +kernel)
  have h159 : p159.ok := Posn.run good139 17 0x1208bf64aa2ee8f0e0cf70a9b5010dba37c031763289bc4cc2ff11955544d054a0c045a35b2b459e8d4f02d63aa1cdb8c6a030d4d5264ae9b615f9e0cfa0fa41ab50f76a040da51655546e7165a4ae188c38106569f47525292a9622e97c0211b516f0b7158e73de11a9556b48aacf1836acfe9060a36e8df00d99a828274197676683442e52d40636e8de00af18db232aaa88e399a491a80441f4ee2bf8acda52541c3e0109aaca581383690baed4b48f5da80c6dd1bcdd7bf9b746f80dacc12ab290bcc035008dba37802d2e204a6f35a7ccd692d0804385a2bca9222465ce3c9704716f7c332cde0805daef9195554322b2b334923500883e9946df358ed7db8aa9a3b722196a6949293cd408295b1b4a3df2c1607b4a40a7283d7791ef80825aa6493c8a24d40224db56d53dfc4481d43010aaa9164346690ad4537c0116a50e19648ae8f9a8044ab558682be1da7ef6e39b768d40624e9ff00d5388726792306110c022d8a61c515f0877aac1a179a86a03152d3ac9924595552d9405697b8a82f98abd05f00c2e54e959634822081877d04a306062d4a8caaa87d1833307f432828df3f2f9037879a8104ab652a31b4a0597083aa7c6f080626aaf79028c6d28f7c4814e5060425aa75947496ed4022d8a65474da53d77841a04cf08349e53f080832aa2414655543145860d0e56c349b58db870314ad11ed7d065d9d920e8282641cb0f0283442e02d40a278a24079209731c0351e44866a031b746f375efe6dd1be03537667adb8accf44f1440dcda245e0ab449036fa891625f91050fec5be0a58335040 (by decide +kernel)
  have h161 : p161.ok := Posn.run good139 16 0x2fd9028df65555250b4605dbe34a56cb0690206e52ed134d202136aaaa9286331ca6f5a40419b55fd813480849ec2026c8367d0acd404271a7d11555947b19836830402271a9105660d05513c181049e95463e6a7c3808636a9081583acc7830533d89e0cebc90b50203d2aaaa4a12212230438172d99b8fd8b5b7010636a4e03d830de4d106bd2c01a80c66345556536c66f9e2c1008cc6c9c8d983acde0b04edf4560ec2bf3c195e5e78356a1eed40c1b4a5c3f6df3045f6413ba3c3833dc2a6d40836e8df00c5d8ca26d977cc6a42283010d65195554fae9f1f4f8739c381069aa2b9b26a010aad1689b653a0bd41808716a861016667d0acd404271a6d91a8cb10f9d1fb5f4086a34595551b9c59692b86230e04195a6f17f88caaaa2682a506022d1b816b1d52c2c59bd8106a6b42d5e525264ae9a7d07d20ec2bf3c1c79a3166824128f4ad43dda81c36945a22413ac9a7133693a13fed4040b6b459e8d4ce6dc6350106a6afc28c692ecc08dd2937ede55f795350208e69f4519555342d5e5200751cdc3519621c0c6a346a37d9c27d0ed25bcc120c085a36fb2cfe2c9a650d9941810d469a71376950e3df00736e81a80c653773d8e29ea4a5255a901ef068468edba5b387b34fea0c693f9c8ed40e2c457080c6db1ce7bc2352aad696acfe9062ab3c60c106dd1be01b330964db2670a9610043a94db22d1b8e68caa7b854da80845d4e959634b0af416961940106062d4a6d9168890628452c38086369ee1536a960c16cc0422ea9ce7d9f05e2a0b31d79216a0307a556caaaa3200fca6d2022aab249bc0a19040222ea281bec9ee1536a011175a00a8aa68f431556119a8c1b0af4169619401060a2d4a5b07159b13ccb41e35b02835e9600d408331a209324d3189d558a508b0e0409ea649404d686e266266ea0dd167645a4b979cc18b59728705191d8419caab690fb1f00831d5cb22caaa9abeeeb4c128946a0216a50c995edc22468a18083556e046ec1a1cada6949adb30ed8ca760cdac6cc38286568904c92f795df66ed40232ab99b5bda8f5dfec181064ebde5552551aa8f36998a6cf0e0423aa8bc381a985851350be74b83031c1d324b6329d83010cad42cd736c552c358eedd05e285a5a1a1634972f398305191d91b93306f56505f252c09c1d69511804b7c6f06d2175da81835975cf76412b663e8311eaad06791449a8106dd1be0193718b1116924794cf941413a0d10b94b5020 (by decide +kernel)
  have h163 : p163.ok := Posn.run good139 21 0x24117bc9024746a943495f870102f5ba45aad31a8ad20d3deaec1818a568caaaa00421122339b61ba15560e6e3501083e99e5b1a04b500892e91c4595554bee0566125ca6dc803ab61c0c2e56a9f1bc259d3308380895b0e0626aa74acb1a6890d2c23e8251830316a520490e46555519e51adf6b500883e916493f30be0088aec7d133830107c53166ead40205ea52b3491af7eb4c1763b6a0209d522caefb9b6a011955c5010d12183c06243a505c40c855a7f9cdc48fec66c59a930d6337838a4e8caaaa238e6463a6a01107d238994448dd8b70085cab71cf883a663af08498b65b80c4d55ecb4344bd6f3a898296acd599a589a9550ff351611dd6f061695d73ddd04791219a808606bbe015373de5df26511655552168561c0426d6a9f1bc211d0c1871f35dedc0626ab8a33c14d55cf32aa02d80837aa666dc52e0a61c14606bbe01b5319bd99693a9b1cd3077e0a0e88a974182f73587050acd195554ef921ca179a86a01152d2be185060230bac197dc985fbb69bfbaf50404076a4aaaa9215cab482a5b6870203d5edc95095c539df1b4ab61fd1e0ec0d41b75a419b66baa4770662b029a55a871b5040ad2a5f339832db9fd06e0e1f5a6840a242020c8eb665f722aab28af86141808c2e83837754bf3d86cc8de55da80c0bd5436bba6e669506951365d06b666f5a493a9741828ccad0eb8e7cc50c35051a908a0d15cd935020556bde4eb35b72fd545e76dc3d06ff08303181aef8063ad8dfff14958d202927f5f4833a9b08d208349a45933cd52ca66e7d060b06041d4a679bf895f233663983e10741bfc20dfce0ac38208eaab1a405216790cdc80b6020e119a8c1820b5299e48e22195b9545e76dc38108ea9d79216a0107a532498a44b758a9b627e85556afa8ab7e75954eae7053e028a5ab1e74a4efaab4342c694be6730606323b8a186a0b5e5f94122b9b26a030aad238a4aaaa3ea714d2021d1a739c50c350402155bd79204a2b9b26a010aad04db60a61547b9566910641a5f33983686858d20a323b69066d98934ecc1d87f478356a1c6d4082b4a96f8de0f3279034eb9eec827ab282f8791449a814606bbe019373de4cf232aaa8f7e5f35599eb76e020d8d195554b856dda905af1b70106d28aaaca44f78b099555adf0082e5455565506ff28336701506936f7da80c27560a5ab35008b4a99e4655552f4aec6ab99d26f6041b1a32aaa970adbb520b5e36e020da57f8e5553d83452fcb081eee861c0c2e54555651e3a3769a0dfe506240899f00c275559b6229071fc383021ba87780696c4090042011323891e405524b17baa57db86690302f51955546e7955a4fe755b50101da879efa6eac76bedd1afb2a0f055c343820a569ce4934ecc1d87f478323997b06062b4a154f122af0dd04526bca28abc3745142bca92236dace3cc83f7d837c332cdeb48f5da824606bbe0117712d86f6e91b9330729604e0da42ebb5020 (by decide +kernel)
  have h167 : p167.ok := Posn.run good139 10 0xbf648b2e59268688dc02351ab07321a960e6e3501083eb9658327f3b4da80426d58327f3afda80416d73aac84243248569130d6cdce27e25b81070b5cb27913f9a80449b4412ef9aafe94f8788129f00832d5df26d74dda8043657141a34106fca583457454d406255a0517bcd8517c69010d2d22cbde4fe769b50084dac32485695e43170604385a4d071dbafb87eb3598db47c5efba6d40822ebb729d225a4cae44073d77845f851cd2faea41bd5f78b35030 (by decide +kernel)
  have h169 : p169.ok := Posn.run good139 12 0x48b2e595545643584221c0452b5fb2cbf009a80407d5f91103733e8426a020b8d72caaa2b21ac2110e02295aaa2ac85bbd543808a968d465a87268688dcdf02d5a73a3f6be820d46b965551590d6108870114ad204b682118301152dafbb52d28ae6c9a8082ab50b2b118c9a5ccb02c38105ca8282322c780ea59b78f135957a934a2ba3e6a0412ad42cb565f5d523e808a9ab1e75cbcf293b92874d42f350d4062a5bb848d9562a2b7299a7135693f9da6d408136a8b23320c56f883723f3fd83466042f8bf0a11a4e6dd035030 (by decide +kernel)
  have h171 : p171.ok := Posn.run good139 10 0x24593ac81991098a0cd6181d1255c48a1c0832d4551256acda25324e92ccc04117a24b94db905f1734a27bc584030b95155594d598856b90e02385a41142f350d4022a5ace536dbafe0ad411fced36a0309b50288aaaca0723a30fac0d160c08363455565291d874d8c355306041a5afd933ac0cd48a63dda8083a3703e43a6911c2f871d82b6dc7f3aada8100ed5fb27593c8a24d40224da8092555543ad86db832b48c38102dac324716994a772d29bcaea0dc4fcdb745353c87051c2d841972f82ae26999f9110371949458767d084d40a171b98d511a51e9ca370b6a378410722edc9ebbc20c1a237c3830 (by decide +kernel)
  have h172 : p172.ok := Posn.run good139 18 0x4c326d97ec8cacca7e4b5edc0228ea34d3c86aae2c3808a5a8cacca5cb7190aab3e3da80850f48b2b07371a80441f5fa4cfb33eba7c7d020d357bc8aaaca1aab8b0e02296a2aab288b2736ed1a80455344b2de0c65a5a6fde35010d26b3f2fd8a6920fb151b59bdfcc387db5185a7b6a0514d52088aaaca2d852ade02155b98d559ab337283566352e6a0315957ec8c380955c0fc0b0e04351abf09e9a55f7803501049e90440a2b2778155f2259c1d354eb8303134d7d4c46dd048f21a734f01b33ebaa47d041535155594f79d0172913602d4df0087135ef2edfa019b5deea40010d269164e6dda35008aa6bf6461c04aae07e0587021a8d2b8bcacc08b2c1f00834b577ea7b766354e69a0dfe5060613aa45919555434b3ab6c3472aaaf6916968b10ad2db85320c104b55df38a288148ec33d34810d2699c2a584aa594cdc74acb9a738eaac1820752bf645556509672efb3b4aab3766a02134da1bb4f126c595e0c0851d455565110c65870115351555957c05fd9b65895b343b467870314b5125ca6dc82f8b9a513de2c20185ca8caaaa3ac8f4cd265a904738ce1c1808a5aa3b1d46eaa7c6f080426aa0a2b2957b48b4b6e14c830212d52b2e4f0675e485a8081e9455565012a19a1a9cb3290450bcd435008a969d64986a5be0089a6ee92cf82a9034b063b056db905413349fceab6a0503b57ecbde6528ceb4808e168ab89a667eb66acd0832e5f210137418205c6e08bee823dc3bed40412ea41136c848a4a69a8cacca3dc3bed40212ea2aab295f7803500849ee12bc26a010acd1a59a4aacd89a8042d34db232b328f70efb50084babde4e931734abef006a02093dd6181912b124de1034dadc23ebb5a6f0403cd36c99e4cc2a6b5008a9a8a6b0c6eb99822d2d59e6a0c0c4b34ca2f7957de00d4749891a40824f6ef285e6a1aa10f5a41010a96abd4a76920a7990694a7d9a80c4d35df2fd916555474acb1a4045a95667e2b48089aabf651955542396c66b9e752d308cd460f38ef8be020b529053cc83b283550494a7d9a80c4d34e1919348ab89a66841972f8cbf009a8102e3509fbbc532d4258a4a040715a8cc962857952440695bb842183dedd3012edbc2007d48b2411090594b85685a40449b4cf22d1c369a8d2edbade1e3bfb4c38184eaa5bb70693d837ed3733045a48dd98c38209669d675860644a292536a0203cd3af242d4020f4a6792089544f5979b48085a68d475860644bebb5a6f0c0e270e8a494da8100f344978db75f47cf7a020d95208e635566ac9cadefe042b2a551168acc0e76984a25906b65c7da70da6a34820966aefd4f6ecc6a9cd20413aa82a099a4760adb71fceab6a0303b533c8482a2cd9a57139395bdff31aab35018aca9046fe23e4f661f38efbc18101e6892f1b6ecc7590d32cf73de80c365459e433712d03c698466a3079c755e0c105a94aa265114d618dc7b06fda4084b340a2b056f1496cfbe290e18a26e031a4d3e895e3a74d7aa666dc3e4c961c0c5a941e21241892e536eb7c080dd0bbe4e1c102e57045f6411341c76eb31b68f87b854da81045d4655550aaaca348bd53336eb28822cc781e01f00c5a94d23294e11fc01cf7429b5ffd6a03168ddc96dcaaabda45a51ecf43735f50c83041ac3358065ac2aab28fa2b7f275a49733634810b52bb92874d1f35dedc8ec751b98a8bc418609e3870513552088aaaca7bcd850bd69011c2d29586eccaacd89a8082d35fe22aab2970c6034808c2e995fa7694524a6d55206560c0c0f36fb87eb35679fd663dc2a6d40622eaef9d72f3ca4df02d5a49d344c3818d46d480f5836729b6dc829ff9a6fe0ad411fced36a0509b5 (by decide +kernel)
  have h170 : p170.ok := Posn.branch 0x32a h171 h172
  have h168 : p168.ok := Posn.branch 0x329 h169 h170
  have h166 : p166.ok := Posn.branch 0x139 h167 h168
  have h165 : p165.ok := Posn.narrow good139 0x216badc559ca9a6e5f8544d31a1d7db961efbc20aada58306 h166
  have h174 : p174.ok := Posn.run good139 18 0x9164eb24117ecbbe57a86d34808b1686cf8283a22a5d06b36d69a597ac534bea02e83050acd7ec9865c4fb9b72fccce6a02162d7cf19d0634d7c615559b1350185a684aa527c332cde0205dbac303a24391fdc1810dd7bf802cb630c8caad275aedd000212ea2aab2a5f975c1a48f9a870209d51955a523ad760c0407d67510334dc08dd83021baf7f00595c411280a6eec4ff705bf4b12bbb018e4a8ec15b6e3f9d56d4043035f2008ed8eb22aab28c320ccba8e3e87b721866f694023450e0623aa8aab2909e57be2ffa976a02117565a84b1499e245f271600c3818b46828aca218aa4dcd338a5a8085b15fb34674de27558ef44ac46566a1baa86de082c9a1c8fee0c0432d48237d930cb89ebf6e5fdcb4d2041c5b4454b20c40480c381096684aa527c332cde0205db7d95566ecd434d7ce14eaf6bb50189a6eb0c0c890e3f870604296a6191555944aaaa81f985c38306d187021a4d97e5d7067219f9a45a273c39b551a690409d5155594ef9060da30e02349a419fa599d6bb7400104ba8aaaca65a84b1523ad760c0807d6e046ec19c9182697e82dd0606195a411280a6eeda5895dd89fee0b7818e4aa27bc584ccd414d224b94dbadf02037628cf583051baf7f00572c411155594f79041011076142f5a40870b5559b1354d076d82020b4d1555944aaaa930c24c3808e1686cf8283672664d34454ba0c8678cc38205668aaaca3beca6d402079b7f056a08b4159c1958029833f9da6d408375efe00a6d8c32fd91a65a4f508861c0452d45a2ccc3d06ff2830209d57dc8d32d26bea19060225aa9a97ea0afe0ad411fced36a0309b50f3cb4dd8a186a0813b653e22b9b26a041baf7f00555c4ba53db97f440b5010 (by decide +kernel)
  have h176 : p176.ok := Posn.run good139 19 0x9865fb24590954a44b00d1a8042e54255291fceab6a0103b536c8aaacac8c3471432f4d61c0834d576e12b76cb16469021395456b46d2fc96bdb8f0553b5018dba37c03476155595949a0e2a310c835020cef7d031535cd9674dc861beda6837f9418184ea9165fb22aab2819407be008a5a8aaaca328b5662c8301134da1bb4f124b00d1a8f0553b5018a3a8aaaca599db506022a6af668e62575b2744a27bc584030b9515559452ad48fa67834a03e1c6932ee1ad2261ad9b8d5c8535028e16db61fa6e3f9da6d404136a2aab2804d088c59238164f69a90aa2dcaacdd9a80c4d3774967c11fceab6a0203b57ecb0649555527f501870106e56ac963b59553e9ca8d204269ab063e5a44c35b374a519d69713f36dc6ae429a81470b506c3cc4a93d527c8404dd06cfa109a8102e35fb20510a959580d57a296053e291abd9c691a37830f13f1261c141cb45556522b98b6a0105ad7caec707a3191d98f0553b5018a3a8aaaca06501ef802296a4117d4c46dd188641a80854d6be4604506660f6e5db84adc91d801ba3e1e634b2376483061395c117dd0496f19dbad3ae7371ee1df6a041b746f8052ecfd9028994493265fe81a969b333501045e8aaacabf82b5041067bdf00826d437c31bfb3e8586a950deedc060f1a6d9465adb076a295e0c085a34ca20a092917a2aab2afe0ad410419ef7c0209b548965ed4020d5a1cc14d98f0553b5010dba37c034760514a4791449a8046dd1be019371044d23286369a8044ab6cb28d7bfda4f228935010936c41234887d4c46dcf912bdb9c4937b7c621906a05153538fa1edc153d31f333a3a371a6a4b6a0411d57ec8144551252179806a010d2dad3fef040228ea25972c8f77477c010d2d24b180f8791449a80849b48227593c8a24d40224db8c06be25f5311b73e44af6e7124dedf188641a81454d45b51bc20839176e4f5de1068e946da8106dd1be01cab3f644b22a28c84e295373632b183020cad72caaaa32457454d402255b6b7bd5b87bba3be0106969b655455921f67669010d2da02bcd131ac91625ecf91c4c6ac9d8951cb9d0a86ce05b89f5f737838e468891a26eb240eadc7913f9a8f228935020dba37c0326e204b664fe769b50084dab564f70efb50084baa6f35a7cceab49086ae429a80c70b48f449451101f28ad616b51374ce6a25a4cae442e800e6e7d7520deafbc59a8202735fb24110d98e494a789a83e357c30105a6828c4a14d618dd84af59a8084b34ca2b4132da5b6554418109a6dd344c897caec706782a9da80c6dd1be01a3b0aaaca36ce12bd66ab6bfb2dcb9e999b80c4b3670a21c54999466f3ad9d6d40636866f00d0f996a12c52502038a15e54911b460161a6025db78280fac3dfbd8a89e6b7151b587dfc8c18543020 (by decide +kernel)
  have h178 : p178.ok := Posn.run good139 18 0x9864db234d3c9f5d3e3e80869a84aa527d7548fa022a6a2aab29f736e334a0258342c3810d46b965d2ac0b3211b186e02666f0e06349a08b2c1f10bcc0353e06a787030d2d7137c8dcf81b361c086dd1bc014eb1164555653f640a2b67df148f70a9b5440a1987031175be7f02cc774a81a4086934ca2aacdd9aa18ffac38109a6994470bb142d852b87f588cacd483ebadb866135b78aa0946e06164d44f78b08e5e4159adf02037092e536e040b9515559441142f350d4022a5a7595be14ed24c352df0084d3774967c10ec15b6e3f9d56d406076a2aab28655551046ef4ab2a9ee1536a02117592bc16a7ab4fa5a4e5644c1818e1690450bcd435008a96bb517d668176f8d27f3b4da80c26d40a20aa9296053e290083968aaaca7ecdb71e96e011a4d4ba0ed0cbd745da8083a345556539b683535e95d8d418c5161c0c3634822211f91bd15cc5b50102d6a2aacabecac6a685e6a1a866622c3818a96e6380c690ccc1edcc8dd920c0c4e5482200626442a311496fb51df5c76a0203cd45559577a78955559bb350109a6ee76af821a21bb007f391da80c46d5fb22aab286a2b7c29da5e294e348794718703134ddced5f057f0562080846d495555163b59554cbaacaa9fd4061c0c70b549ea93e42026e835ebc7ad295b2c9a59f421350880d987060b8d4b78cedd30278e0df732ec01ee1df6a041b746f375efe6dd1be034bb104469a793e41206ec25784d40436e8de00ab38155255d8d7b6f0103cd3ac8aaacaa1f01efe02196afd977c89659f42b350089c69d716253475a42f8eb46d61c0c41f7389e741d36b31839996b30e06117afd915559435165f82cd402271a4d702df2454bac38108ba8acace838176f8d27f3b4da80c26d5559b1350ab8ae665321b50694a789a8106dd1bcdd7bf9b746f80d69c84fdde2996a12c52502038ad4664b142bca9220860f7b74c04bb6f0701f55f8242d34e086db814f623e018 (by decide +kernel)
  have h179 : p179.ok := Posn.run good139 24 0x8064db26191555944990994e47bfb8da4044d557351cc1c1f177839b9f6d0ebd2c51a81056348b21329c900c11b48089ca8980eb831524ef07338de21ce6dda35020aa69265857a5c40c8fcb6f5a63c4d4062d1a4596a55971036772dbd70f1135018b26a186fb690109d50954a599d1d1b8044754255294c04bb6f0101f57ecbeba906fccf7dd0604139af901ddba85abbc1810dba37802d36555494051bec8ff20a6f745fd906042d1afd9211974dee8bfba0c083a344b29203b9a8046a347aa0c371c6e8b6e11209d0c060cda4595958e4b957ec96bc2182010b8d3f62d6dc23d83a0cdaa9243818dd7bf802c6e72c8b245aca7f7d0751f6ca0c084e35556292ba69e6a0111cd112074ddae7bba0803fd7b49e44866a041baf7f0054dc4592a89e43836a3f9d56d404076bb3950227672a1448d900f84a7a31edc24d091bc1415b441c8bb70f0e776647a728dcdcd3e1f0106dd1bc01cab1464555651044eb232aaaa5557f34b255de6a34d92f0e06195aaaa929e993cb31d0eaf6a02199553c1c91202169a2a89291496fb50081e6bf640a2bdf74da80445d5232cbb5667bee830209cdb0a570ff299011bac3565b70e17628504164d02884c2f27ca6e8dc020e5a4593fc02cd4021c5bb6b10df2c1ef4370893436e39b768d4c46e9da81455340a2088928e5afd9088cff18f8039d27ed204236aa4f549f1f28b7418105c6bde653c68b4d88296695e41ab0680e4b1a41038b4986a5be3c529c692574070606269a459208a2aaca39d27ed202269b2d9c3d99fb6aeb36bd93b820311b54726e70662c041a42672234d7214b6e9408f4d20a28da051555494bd78f5a4042e350d06bb52f7e5f6a0211cd17a8aaaca2089d64655554aaafe6964abbcd469b25e1c0c32b5555252c10e46a880a96de04332aa7839224042d34551252292df6a0103cd7ec81457bee9b50088babeba906fccf7dd0604139b614ae1fe53202370e176285b0d596dc082c9a051044494d8d7bceb9c1482b1052cd30d0c860c0c38b609a37bfa52f038357e3e8d4062a9a0517ecaaaa4a5409f4d202236a5af08608042e34eb320a55618a80a7b366fd748203072d7bcc72df569b1052cd2bc83560d01c963482071692ba038378a538d24c352df1559bb350209a6aaaa4a57de54d4bdf97da8084737337c144c18582897ee826f80615aa051055494bd78f5a4042e3404c88cc10a25d0768619abc0fe7b01bda80c3a355552531798c83010d8d830b01131b4a3df1b70a64181896abf645552941f48b30e3cc21d1c9b9c1810a36ce6a8f66a22a5d0604159a32b148f224335008536b5648b2fd9555494b67df1481e212418108baa6bbee8a125ca6dc774a81a6df020370205cabf65f28b7418085c6aaaa4a9acc8d0ed83f120c0866545eaaab149b70a64180896aaaaa4a5814f8a419983db991bb2418189cac615ed695be1c6d37cfe0598bb565b4d4d92d7d051a4d73791ecc96f19db8f70efb5018dba379baf7f36e8df01a5d891e5e3e2217156a0207c5 (by decide +kernel)
  have h177 : p177.ok := Posn.branch 0xdc h178 h179
  have h175 : p175.ok := Posn.branch 0x1b746f005d8 h176 h177
  have h173 : p173.ok := Posn.branch 0x1b746f004ec h174 h175
  have h164 : p164.ok := Posn.branch v164 h165 h173
  have h162 : p162.ok := Posn.branch v162 h163 h164
  have h160 : p160.ok := Posn.branch 0x1b746f00578 h161 h162
  have h158 : p158.ok := Posn.branch 0xbc h159 h160
  have h157 : p157.ok := Posn.narrow good139 0x128519229c8b4bc56d406889714a3714da0f4a29ace99452578ee8adb97b91284dd0e249afb7c4b9363b8adaadd912e2919e2b5866044dd350089dba30112d268e2215afdc44210fe38926215f12e4686e2b6ab7744b8c0878ad619851374d40a276e8c144b49a108856bf21102c492221a4d1e442b5fbc88dba378f2d9ba2db9f5d5237abef2c6a23 h158
  have good140 : cert.Good 140 := Posn.close good139 h157 (by decide +kernel)
  have good141 : cert.Good 141 := Book.addTree (fuel := 6) (tape := 0x10a0aa44aa5d6297179bf4f62e86beec5af0b4b8bceae7b1744c7762c1849d3fc0161f15e42136c48bdb9bf549b4db59e284031274ff093a7e016639fc521c59a777b8b19910716c626ee2e46fa64449d12c7d93a244de0e24bcfe0092faf762e454b90bc8a9af84714f22d6a244e4cd44d489da899c6e9f14f39baa245129544d4e56a892fb70716e468862c15676c5bce14c89143f19126cf16e2ddc75cc58435458b2f86d516bb56aa2f3907545bce1728b143f6517537fca2e4710d4423f81a886cda3510bbb70e2f39f50c5d11e2d8b79c29d12287e3a259274dc5e9b3398ba54d0b165f0d5a2d76acb45e720d68b79c2bd16287e7a2ea6fef45c8e2068847f00d10d9b41a20be1b645aed5ac8bce41d916f385d22c50fda45d4dff48b91c439108fe07221b368e4449a1176e917fe6dd274ff1f64e9fd379c8) good140 (by decide +kernel)
  have good142 : cert.Good 142 := Book.addTree (fuel := 18) (tape := 0x43325b90d48a7b5a6aa8888221199cdb8fd70964dbd1b8085556e247d4245e1086e02194d4dc844552555088be3831114f7060421daa92aa9bf2b11339a7337673481074ae42ac88b92121d17b9073a2e4831f45ee3efe8b050cad54955596ce11b9909f041810c56aa4aaa6f1e08dcb98b820c0852b55155940a15e8a5386df1925ec7e2f53cd532bfc2826e0813d8de0514b1bc1c4ab6c9b7a3712089b6e021555111044233397123a21073e3437010aa6c8ddeb8443c668dc4822bdb80c655765ca037496ea36e47e67308061aca1a9009154d9a3ae10041274fc016ab0048aa91bbd7080232ab6d48e610046ebdea01ab306a4b7249cf4a4b6a7b7117e3984c8fb63000632cb05fa39a5b3475c201024795402d56d99f74dc760339a52458cc201875294f11e8a4cfefd158640ca29d01244501bca88a9e84b91449a7ae32e1f4ec66eb43d8c9cd257145f0eea2576afd44e7213a894f22c31650d6b62e694a8c517fcea895e1e55139d69aa255ffc3c5dec6e58b96d6631739ad1e29e45fe4489ca3c89a914f91250c0862d3cb76c5cd2ab98a2fee9912bc2632273aa66449a76c78b75924b160dbec62e473dd463c8c5e8b13953d17522b7a2f3aa7945a4e45a886eb2b51138f91e29e45ff4489ca3e89a914fd12280f0e2ea64d0c5e3932d8b2fee9d12bc263a273aa6744b189078bd1db4b174783c62e473d3463c8c4a8b13951517522b2a2cbfbaf45af099e8bcea9bd1727391a2127223443759468891cf7918f231822c4e55045d48ae08b2feee916bc26d22f3aa7a45c9ce5c8849c8b910dd657222d0352c55bd8636e1d3110dd7123aa12473dd37a80) good141 (by decide +kernel)

  -- The triple with pairwise intersection sizes 1, 1, 3 and no unanimous row.
  have good143 : cert.Good 143 := Book.addTree (fuel := 2) (tape := 0x80088b32aac93a79e012300b5b64d09736c8b4ee5a22abdcb56ca7b96a45d3cb6c9c87c6d91b878b445f4f16ada89e2d49ac6e8c2fd53d16bbf37a2f3a40f45bcb3928b13e3a51752c84a2e45a774423caee886c7fdd1122e715b64e3e536c8db8a5a22f914b56d42296a4d5e74617fb928b5e1ba5179d644a2de5f734589fd268ba97acd1722d13a211e52744363f4e88934af9185fd7d22d7841a45e753748b7972911627de222ea5be445c8dafc8847e1f910d997f2226ae52acaeb1e46d2f40b0dae365b1b669a97c56c10798db15fd71b6cd4ba35e5f7d4489fd3a89a97af5121450fe2e59e14c5dea2f58b9a5db7151c99e63476df5c6db2f7c8d7972b91227de7226a5bee44d1acff8b06815316ea94d62e69a3dc50fc7798d8c75d71b6cbb2a35e705f448a1efe89a9be7d120ceefe2e8d8f4c5e8c9b58b9ce086b227a699b5e560d3694112e6d9a6a3b145eb2aa2575f7544e70a2a896f7eb31a00e6ae36dfa3746e622938b5f6ae3166651262e69764c517a720895d72c1139c128226e54acc6ca0dab8db7f3f91ba74e4e2d93d18c59b6cc98b9a68d3145fd7da257841b44e75376894a94b31a4abaae36dfca546bbaf138b36cfe316c9fc262d150d9453430128ad5470d1478af422958e78455cf3248ac820d718a0537630abc8ec63d8) good142 (by decide +kernel)
  have good144 : cert.Good 144 := Book.addList (c := 4) (a := 0x91262d1d269ae23a44c654749ac6c8e) good143 (by decide +kernel)
  have good145 : cert.Good 145 := Book.addList (c := 32) (a := 0xc0f9051d7ede8a39cf38147019c768e7725311ceb36e23af688c474b708c8e08675d1c0dbb3a393b917471411a28e4d80f51c54df423a6c193474e6f7c8e0867891c0dbb92393b922471411b88e4c45f51c5306c23a69a33474e481c8e4c3ab51c52f0423a69763474e427c8e4c475d1c5309923a69a8d474e48d08e) good144 (by decide +kernel)

  -- Four-column configurations using the preceding pair exclusions.
  have h184 : p184.ok := Posn.run good145 12 0x22aab28722ff1165554d60039a99467243810d0eb52ae36961251ed22ab695f00c3995fb22caaaa30e51353bc778870216358b8ec6d2dfd23da5328fcbe018726bf645955557eac06a0116353742b2d223dafa0f2b38741818536bfc4595552301c06a011a1d3742d6d223d5620e03d7941818336a1f5416ab0bd8b1f0c94163c0c3bfb76d44014053c67f88caaaa210a11a3b6e41e71edd3d3671a40c46d5c4fcdbe1c38798f028136f90d5975a5379ad41828e168b2aaa1209c7d0f6e38acc6dc971929a40c4755df34cfd6a0dc4fcdbe010e16d8521883b0f4310670cdee3e45c34b49d87be69072631060c349a8bcbd20db3566b4b0dc7769617406d2d8fa05a455678be31b6f4834598690610229af149d3ea02b3318dcab6ab10db31f1fa3c63cc5d75b5020 (by decide +kernel)
  have h185 : p185.ok := Posn.run good145 18 0x8845f7223980a8ad0701ebba0c08822be01893698c4695a92d7dc26a010acd1a56a4c98069a4042d35c7333bb8a0c0469358db7a41b19034836cd59ad2bf4e01a6b3b5d4182893a7d4036661f520d1e4248ca3c9ac92c7a443e06a041ba5a780595cfb915509599846e0c044755432fd90334221144887edc1a40458b6baad0c115d4e3820207c5dec9c56636e691cc8d271f43db9ba99234e6611b834b8c94d20c23aa994515f01b58c41c8b8916991b5bad376c115f26b38c41830d268a64555653f64bd0f02aa2e1c869021a4d33a154d220f4edbaaa1ea370186aa8aaaca527a78f8020aea2caaaa340dbc18aada57c020e65a601aaea4b01864096929c199cff46a25a4f7064a90f6401869569b638c7af4aec6a641f58d40624e9f500b639c72ef97bc932b52c4e8aaaca3afda2d402392a9bed6a0c046475ef234ad496402db5008a5a8aaaca3afda2d402392a25d3620c0454d4555651d51d36a011d1582faed208d801da8080f54555650d2d4a6cd59ad2d8fa05a639d1637622d2069041665142e3cd3859d663ef582dc18fe21587041274fa804bacef97bc92c4655a52974555650e8ec49001095d110ca05d169afe0a8d2b077b5a603d7741820936d364a769339c76d2b87195a40c52d4555651d7ed16a011c9556bab2d2fa988db89659db4d40bb67aa1735f060a2a6a2aab28ea8e9b5008e8ac79ae58f43eaaad4885c55a80c49d3ea013e34a05bf69587a22d2f6413a0f2b32d41e53f0e837b6f35060c18db7b93ccbee6b627fd69da87b7fec78108eac364e2835a1d80d404386aaaa3289621741e1b8d21d3b4810336d828c96aa9ca752004307a2b13d89f0a436a010d559574c0dc5308160e506e64801893a9ec4d90e1b486eab987021665a776b2f5897fde0c086e969e0166b0245f724194ca3e723fec10106969ec652d67c7c8db818fb8343704060eca25ea6e0c10f1cc18104ea92c55546529a4398301191d0541843e6bbdb97aed1b50109aab729f2a6ab90dcbf35b9a80868b444272bb4a0d70ad3b4bd91008380f5dd06bf3749a81449b49afd44092aece90020c753188aa8c2a6a87306e5de6e0c082755f72bd2bb1aa6fc62c10106c68ac6fe305fcf1a4043555492a0c0566f078243ea82d406278a2ab695f1af7eab4affb9669abb96906081cca7b1110a32aaa460b60d29f73fe1c0847572b38641e53fc08380f5dd0625fc81a81049b6bc14cbe1450e783b2a94f20061caafb9318c20bf17c63206906042cca6b9555255531975530d63bb74615df6903191d5551643f949a3c9907ec7af4b006a641f80d408331af6e1320e02a2b418109369084e601f41aff4a66a0212752108caaaabb9ccf0e9fe4c61c0827550ae6f41d507016e13df40d4062cab0154220f2b32d41ca05bf69587a22d394fc3a0e03e2a41830636d3bc998f85c1731ead438da959791b502093a7d4035a67dc88e5994a94a05eb69641f80d404331aaaa4a844315c47a0c4bf903501072abd9100833f91f2f6042b4b01515a0f29fe041c07aee8303126d35c88e5df220576dba53e2cb4e22ce469030cd577576cf4aacd89a8082d34472ef9b0555ed388b391a4dc38a3481866aa80d418006d6310604349a63177caab3626a010b4d77cad7dc26a010acd77ca2e1c869bb608af804349a658ee15629a9443e0df0887107a76dc081aaac6dbd20db1f40b4c73a2c6e5ff728d2c640d20c1449d3ea01b3308e5994a9320fc06a01198d5551654fad1da46dc8c43810ccac356f66e86525cdd56bf05b8bc013482f98e06a051274fa8064bc25aaea0d379ad41c3565d69865422d374b5d5a4a3edd41d33f5a83071c2d (by decide +kernel)
  have h183 : p183.ok := Posn.branch 0x1b8 h184 h185
  have h182 : p182.ok := Posn.narrow good145 0x77f6e4eb4f8d163cebc9ab51d57756a04 h183
  have h187 : p187.ok := Posn.run good145 21 0x4c326b9108aaa8ca050194bfa205a8041d94c62666c3da57e090b5010372a5297292e038f8020cdb430c0154da94b2a9e12a36942f350d4082a5aaaa3282946521f5556a0107c55e9628d44b51663f53013c1818ac6dee51556521c8af6a010cd5109a990b0efcea0c50ee1c8018a56e4419983011baf528066ac2111555947391f11811e2377ba3c084cb5f727d5299a40468b43fc4ec18f7b508f20ca651ecd9dea3d0bcc0350286968aaaca14c8ad0ea3ebf690e1b96ce0c0854d42223c2d0e3d01cf1b4810aaabf22e68f8aec4f06cfa159a80c4e35f727d5299a40468b72ede8c7af4aec6a641f58d4061b1a6317dc8aaaca351b40aab667321c0855545556510567b870114d58d2a511e02133a2aab29ef3837c7a1c0468b5fabcec18086c6bee59f4213536ad026a020b8da7e12cd2b8563da432068479f53fe6946126cd301f16a0c1831b5f722aab28d0bf7b5008a6ac1baa26e109a9d0a28770a400c32b4ce8af348b9deb8fd7402b0606375ea500ad59554650280ca5fd102d4020eca111311b7ed487d555a8081f14632331064194c9d7dcb20fac6a010d8d3ea694d202196a2aab284f5f7b76524b783020cd53ea964d2af1b65a65027ab4c0548283040a6d55b556d4649461a97851548018dd7a9403b16108a293936ad7934b2004375ea500e95870b93c1b394db6e66dc5edca812a9a5ee97cc7828dd7a90029b6155594211054094c83f51a8045634122799b0b3df1e440a7a3e1ced9478183a6bee4996d0c7d49ee282020b2d06509401d495e80439345328c16b9a729fdf41810536af4aec6a641f58d54db7663df9173478206c692d3a58f81b33706cfa159a80c6ebd4a019c7097a9b83903ad0d2bbf53db93814dc1820dd7a90029d65551940916c4148f8020f8a0f4c01f04957bb73247a47c0319951089044f624b1155594b036e9a708389b701058e8aaaca7bc9c68c483011665a7a61cdc28770a40082d561954d374f554a90020c5d155594631aced7506022ccb3cb7aa4004297675bbb351b09766a26b51b1e06155afb9318d676ba830116658e9c251e4cb6863c49819478185969ae5554651a9070691254f70604332a3ec08a3e731b2c107f8028f0312ad7dccc150182161cc50404171a3ea41a3c8491947a443e06aafe3c0d408374b4e6ebdfcdd2d3c06cae2088aaaca1aa1d4b97b51a804563597e0135536d258f020b8d055194cbf059a8969d2c78109c6bee4996d0c7d49ee282020b2d7dc935a8d8fa98c850404155abd2bb1aa61021c12e5eac6a031baf7f005b1d1c35e63f623e3c832fc186a0301f577f710ea75e485a8eabb0b5018 (by decide +kernel)
  have h188 : p188.ok := Posn.run good145 21 0x8064c322aab284226b9455594101561f00447551556509cf03900115554555942135321510b17b50a1dc3900313550eb2351e911021a80852b4d722caaa99b5e934d27bea83d93a9d041e52661c102d37497f14107f8028f020cad35c8b2aaa66d7a4d349efaa0f64ea74107949987040b4d68391af8b3f13da48329947d8bcb97c040d2d71c9abaa0555ee54af92816fda66177143e076ba87050c6d1c327b074e68363c3852d479b098a6a041baf5280655c23971c80302153d5da12d2532eda0c0c3335c7330ab220d30e9ac38106a69ec41154865dd2d30d4575a44dc5b41820dd7a9403a2e050194f10aaa4172feb42e5bf888503162d318a2aacad8d6a0d228606e0c08475447221132929ed2f81cc61c084755478f6a987295e8f5566c4d406169a239108c129bf834c413f0e0423aa7ad179a56bee135010566d7f229831f11811ef98eea3e4bcc0c3983f2a6a051baf5280665d02edf1a55025534ba653d83031a8802375ea46a200a034db08445556512c6bf90435008a569ae4d84c5354429c0820ff0051e06255a0a2b2a9aa0a35008a66e92fe282afe3c0d40435105e6ebdfcd4417c06cae2088cab4a00812cd402165afb91fe9651ef6d00a08082ab4e72f98eea3e01726418f682a7b03132d7bcbe5cc68f114fdd0604169a3ded423c8329947b854da831c3080d40835105e6ebdfcd4417c06d2e7b55a31ecbf061ab623e3c80180fae1d10e8fb0651b1ebf0485a80c69f8a80137318645556508e5c733a88a54f562deb4cc2ac883030d4d71c80302153d5da12d2532eda0c0c3335c7253cf6a0d7e40d348106c6bee4d5e673502feb683020d95865dd2d270ecd63d3c86d419f54a669041baf5280745c631190194bf2069a47175d370106c68a804a67d084d4dab409a8082e34e1df4c7ae5fd685cb7f110af10aaa401058b4472af672156e694cb48a872e80361314d408374af56ebd4add2d3c072aeb0c9211ece536db8e18f1348e172783041a880280536c2aab28695655994472679108e668b26acc75fcd404272aaf672156edb3043810a6adbe4fd30a350aa3a8820214cd4a5a94b2f9eda84e781c8010aaa8fb0228fd227810433286a0e75bc535020d3f155ba57ab510056ebd4ad3f2bdba5a7b5105f03cab8e192334ec47c79065f830d40603eb0832963e10652be2fd38269d87558dcbfee59a4556d2be030d4401002e66 (by decide +kernel)
  have h186 : p186.ok := Posn.branch 0x1a8802004f4 h187 h188
  have h181 : p181.ok := Posn.branch v181 h182 h186
  have h180 : p180.ok := Posn.narrow good145 0x6a20087567d0b0d4dab461a978847482ee92c9005 h181
  have good146 : cert.Good 146 := Posn.close good145 h180 (by decide +kernel)
  have h193 : p193.ok := Posn.run good146 8 0x4f327f95ee4c2d402194cd400b998ff25917ec856d4d53573f44d404169a46ab01e9fa86ec1010ccac07d55530cafcaab4f489d5621f52aaa93d267c52c8e1060c194cd400b1d9681be48b5b588838f0f25076aec61b9c0da8b5028 (by decide +kernel)
  have h195 : p195.ok := Posn.run good146 11 0x22117ec8aaaca4a3c06d402386a2caaa9ef294780da80470d629c1f41808b32c537a083311ba6d4041b8ab9914ce279d28301126d50caaa8ca4a8020d2020baa091311ba6d4021b8a1b3cce0d28f01b5010e1a88277721b3cce0c0470d49753cc19ba0b5698a6d450f143d021c1058b6355dcc899d56a69267983064b4bc63cc928035028cc68a6463204a0a8dca3918ef2270e0219aad08049a4041d947b34299d1575c6e5c18106aabf6629bd041988dd36a020dc5120a32aaa476c170602217baf6c794e4777729b13db0540db462f4c6dcc20e104ddc7dcd2016a071665850460a6297b51b97e155c1a55b6a69a96d0f060a239ac6b532472f803c8c15e0a6926913af990ac660e52e30b5030 (by decide +kernel)
  have h197 : p197.ok := Posn.run good146 10 0x13fc888519555151453552b369b0e04239add650a1d94d2034b72c40876e9f7ad208343a2211b5b958d44415084d9bc386eab987a26fad060819aa2cad28fb01d4380535083020d554727fd222c1b563e34242c792d0616a041a35110a32aaa3d4951453551cf8dca65a682d547050db4932ced8f050d2d577a26d3428c1a0ea5b43c18188e6dee44124488f21ea4709410105a6a546be699b681d06042b1b2912360c3aa7147d3ee958f415c8b1e8d4849a81468b44437b929f96ca894643a0e62462c3818ac6ebdb1e537cd3b0aaf9a7615240145b7357a556905183d353641231aa4c5f2ce5503746a9318fd1812506c6dcc20ee6900b5038 (by decide +kernel)
  have h199 : p199.ok := Posn.run good146 11 0x4f32fd91555943c59514e9dc44b5010a5a9fe4722fb9799732a66c0f01a80834b5a05543d008cca891da1537a32caaa7819f20e0aa84b50209d2a96524839b6707060435100500a9d8ff2bdc985a8043994162d041d887018f05d01cdd1fa3c63cc46e9b5028 (by decide +kernel)
  have h201 : p201.ok := Posn.run good146 17 0x9fe44227391555942caaa913412348089a686a6e9532fbe10d23c87c63e63cf5c18204ea8aaaca5cee90f8426cde1c083354d81e03500869688e436f6743be39a68702152d11c88bc3a878024710e04295aa644e60d2f01cc1810d0e8b2aaa1088b2b4a360780d4021a5afb91109eb2f26980a925060424da8caaa961990b486cfb683bd502b0e7b8d19a8104b35bef89480082d6bee5361bb418086d28a4f16830114b539c8aaaca736af30744e6c20c083355195552c3321690d9f6d077aa0561d1b39f35020966cb2c1685797eb52004287a73946555491b4555561990c386cfb6830312cd8594550ed206a60c0854b4d7220906d6a90749f081f0084d370648243e92ffe7c7e83450606295a8e4ffa4755aa3c8c1de7983160dab1f0845d63c96830b5030d1a98c4e722cad295aa2119e41aad4b063c9a4c2e9bb481896a8aaaca736af3060219aa2f0249f0f294dc18104ae9ce4422bafdbdb90bed7b481056a88467906ab54123e6695831e4d20625aa2aab2a09fc5c1909b3787020cd5573f44d402169a2097389e4a8a85b8154e60a0b71d7f3a695f37b0d20dad520e2f7b8b48389a68aaaca0656c6a933fd8550effc0aa17df086998f3d7060a13aa2397389e4aa11fe261c1ca58c3818966e66de869335a74d28d97e60c0c60f44722091655559f4be950e62a6298104da84218d838be5fad404278a2217dcdd3feb836ebadd0e041a3afb9ba5894d2dcd56a1c083274fc71341dd049d6a0215a594891b061d538a3e9f74ac79c3b358f46a424d40a345aec3c1a4497df2be34b46a6e25f7cb1f236e563d7b930b5030 (by decide +kernel)
  have h202 : p202.ok := Posn.run good146 21 0x47727993fc88441a47929079e7c360780d4041a5aa644e60f073b7b74a5ab88f031a1d1088348ca9d4168d2021a5af7956f8712218c4c21d7ae6b34a76a308704056d15559535fcc21c0436945a96928f3c4870105cd73a43f2335fa4a1c97bceb4818c8e8845f72f1fd715499676c79b03c06a030d2d1555953548c21c0436966a8c943af556f6902189d1c88aaaca3873791f23b5e60c0830f45556524e2ce87010d2d555194f2fd6a4027e34419f0f368703143d125576dcf519c63c44c3dc790be807c7ec461072a3bf5a81866552ae63b749f56e6e020a7518c82a8ca6653f6dc7754cda40832d4154650ab649870104f50551944061a61c0452d5f729b9a09b910b32b48106d2d7b2cb8301183d108bee4413845d954e1ef4d43836b5483a4f840f808269b31b56e080434b5f730269da0c04369755aa3c8c1de79837c5fdedc1c05ce3c96830b5028d1a8844472fb949c59d0e02332a4cb3b63cd81e03501069688e441317cbf5a91e7d0c38109e2a1850c6901056d1e899b072912360eb67b8b70754e28f46a424d40a345a3190796a44be725f0041b94ff2022a424867096830b5008d1a8bcd7ab7451d0c02343a221184516aa415355583f68c40018c1ea964c88392a1730e0409ea7f95fe014d2a31d220c081794d732361f61e9dc44b5010a5aae15796980a92506b4a5d5a72b3aa3e020936c185826982bc1cd2854cf9bb215e6c182072a9e64555650b52d202d4c70e02269afd9706b40d305947df0084f148226dc7a93dda7c020a757dc88884a9e41aad4b063c9a43a794c3a7f48e870412d518c8aaaca6128d6f60209ea5e009a418916fb501092eaa16e055a14ce8ab6d8f760f7131cc1d7b2cb8305183d15559420a129ee56eaa14439554324a00d527cd05b8faca543828cc6c1de79833ec0750e4b4185a80c68d6a7b6d3707b0738f8d44cf07ae372e0c103555f722aab28d720ccdc96aa0cad49b6170aa0085a6e6e9745337ec38dc5a6de60e1a292c3820b1688444726fee52400415b6b67b8b74ef2466946a424d406345abe29d14e7906ab501096a88844720cad48f8a2caaa8b5db6c10085e2b4a155563a9276d31f21721c0c2574ff20c8aa9ab93835008d0e88e484313d9e60ea9926370bbef98346074f0e082b4acab771aa52fd247d7b2cb8303183d870316ab37f4c1f2ad83d37202c5c6a2f0b95200a0aba7f982ac2920020bab2142354e02a49419ab73d69cacea8f91eeee61c1449b44222f35e8ea88e350082b6d59e2e86469632d45e009a400c497549e933e254be76e93e974dcee37d60d4b2384182863a9e64555653ee6e824eb5008ad2bb8df58352c8e1060418ea2aab285a96945f2fd6a0113c51743f71ea594920c0829d45556508284a7b95baaa649401aa4f9a0b7334018693e572d0e0a331b0779e60cf0bafb492d0616a031a355551942281288278faa2b9fa26a5886e0d37d42f21c102d36db1eec1d7b2cb837cc8ab0e06307ae6d5e60e89cd841909b3787030cd5 (by decide +kernel)
  have h200 : p200.ok := Posn.branch 0x1cc h201 h202
  have h198 : p198.ok := Posn.branch 0x1b8 h199 h200
  have h196 : p196.ok := Posn.branch 0x2cc h197 h198
  have h194 : p194.ok := Posn.branch 0x1a82eac074a h195 h196
  have h192 : p192.ok := Posn.branch 0x2b8 h193 h194
  have h191 : p191.ok := Posn.narrow good146 0x10389be45d111f48b85c7591c5ce2d074f8d663d36ad1371d51ab6a07 h192
  have h204 : p204.ok := Posn.run good146 18 0x100c9e644137b945556480fed9a8043534a0187a9d456e1833d65e4d206296a0a20ca57ee2c3808a6adee5155590424fd4843480859aec390282010d4d60a7c4d4d7e6a9aa2f9aa480182dadf6515559042522324348085aae888b682010d2db46689070558524184b6b350182ea9385456ec4f3a507959d51f00c6ebd4a019375ee4632aaa2c91555904ccbf690112d5ca7d2106457e5a3c2cb32be018a36a2aab2cd9205071a48f21e2118a43818a66ab9fa26a010b4d1dce0df1e87c0b1270e0416aa3b9c162d50f7a00961c082b55928f341d6cf716e17e7151e8d4849a8106ebd4a01d172aa8b22dcc17f42693c0a16d4041aaa3197dcae7ac669010cb51078bedd53de39b8f108bb50185aa866515c50b50a18637c0209d52dcbee4f108bb50085aac1524269454492d40419aa199ddced10215346a424d404345a20928061ea6fd9e19f1a6de334e567547c04126d536dd8d255d9ba1d15f2ab501856ac4a44a6ec821cd0a0cc25a15e735d48020c1eeee55545915286a55041f0b0e0428da1b39fe0ee52233492d0616a4e36c50ea3cf8a1c146ebd4a01d1b53e40d8f7b2d5f1e78119a0c0c6a200a013d31e647137d946a9b48bd4555649373d9a80434b65b107a9d9206f835b2c12d2898fc9a4105356f728d4be8ee4a33500846ea2aab2407f6cd4021a9a500c3d4ea2b70c19b4df5693d65e4d208296b7d9455564109488c90d20216ab68e9f2080434b6be00a41987b706a0b0291200628bb7b94555641093f5210d202166b5a23220804353698e9b41aac9126a79c0b92006287b89e74a0f2b3aa3e0109368c66f728aaac8b72d7aa6b8da2838844310e06349a1e7bb1b8d472c34c17b80690314adbdc80a8d23e72090f3c6649a4082b54da6fab499c50d69a77112d406296a8aaac8994b7aa66c902838846290e06299a3b99102e70f136b661c0832d6b67b8b72cfc396946a424d40635105f00e8b9155591624cb9cab56294ec865cd5e720061b2b42ec3153221d72a653f42839ba58f0e0828dbbb9104cc60ad5494e1b3069fe7361c0c59375a8a72a3dcadd547b95baab2a6f060c3673fc1a544fe6925a0c2d40e35105f00e8d8d2dd9b4a8c7fc83021a88028047cd218402460f38cc8e308d47c93e682dcfd6c9a3cc928035030 (by decide +kernel)
  have h208 : p208.ok := Posn.run good146 14 0xbee45556518c400504c8d0a10cedd870103cd0656a5b89b354c042d36a60e629c11ac28fbf8e190f0be2061c104ab4195a94792f1873d6e4cd2ba8c120e7096ac382099688e6b67b8b72352126a021a2d3ac598a69593ca0e1f2e6349d4e75699e41aad40a375ea500cb584222aab2a75132a9ad780c6a020d4d71c9046a60e629d85b696a0214d53742acaa3d107e0c9645ec1d6d0396e019b9cd270eff63d21f1f35038e168aaaca3dc526d4020b9aa457ca0e386fcc146a31983031baf528074ac2111505e42c6b460c0434b455565333d507c010d4d1401955b40e5b875294c1810e16c84ba35446c342a80f9d921dfbe16c3820c2e8844555653de7562f9b4808996ad780c6a98177304041a9a43971c9046a60e629d85b696a0214d53742acaa3d107e0c086956b681cb700cdce69387822f690f8f9a81070b6310dcc19899216a665f4d2006375ea500c97af86634892fbe57c2d59caf4d2d1a9b97b930b5028 (by decide +kernel)
  have h209 : p209.ok := Posn.run good146 19 0x8064f320aab4b75ea500a9d84726b9055194b55165554a6445a0df780ac38105a68aaaca511c8ef80212ba315fc61c043654584695137d683010cd5155594014d420c5f655c79f603a87030d5515559439132927ad321fdf61c084e3767b3329ec8eb791a7b6730628618df175ce7b7040492830609d5d56a8f230779e60df0cb7c7e90e42837c5fdedc4b4185a8186ebd4a01d1b0844555650f449f87010d4d05549506f48219bef89c81ee2936a0305cdcece88a6a457ca0e8e787c007ea2f6e94b8c2d40a375ea500e9584737b93d2992ab36d03a0cf889ec3818ac68b044453ad9ee2dd1371061d1a90935020dd7a9403a2e25f392f94e55363c081b94f320aab4b75ea500a9d84222ca92a75132a99ce72169020d4d7ec9ee2936a6fbe2720040b9a3d95554951c3abe0a351e7c1810e2aaaaa4a6afff4d4d06805a8bfb2dc8018e0ee7674453592bd8d36258ee3d7e155c1b2f0ae690511cd522be507473c3e003f517b76c48e083041baf528074acaaa928332854cb5b983d06350108d6d0d7048579cd77200f9d921cf7020b5020c2ed886ed8f4674b0dce8abb9b80c1f15f722991555946b99bda3f0654de05e80852b44735b3dc5b91a90935010d16a96470831cb58ef80418ea7f91555948ae8fda40468d4123477d9a15dcc03c1aa71959003189d82fe84d227420df0083554ff2691795a8043536e5ac3c8a564f2839e41aad47539d5a69f206be028dd7a94032d63cc8228d2ada072dc0f7c8e1d21f1f35018e168ee55545969f4ba8294459f0604385aaaa2c98d0fc35235bd06a54d68f2006383b5b3dc5bb1be11402352126a07f6870e08345aab454871105b4e410e68506612d0b62322a3daee1635028c1e9cb6016e047d9f0e04239a7f93cca80aaa9150427d2204313a5b9ada072dc7c8f59a80870b47737b93e47acd402385b5b3dc5b97e03535010d16d5abb4869eb739200421bb4f90363decb57c7de29626e7ba5f31e080f4afb93fc884456222a54d53497ff3e0d9279870314ad11cbf034b554579430e04235affdfce3df0cb7c7905fcf8f25a0c2d408346a2d4dc949467c1a4b87d6a021a1d11cc3f2d187ad9ee2dc8d4849a80c68b52b27941cf20d56a3a9cead2432fe61c106ebd4a0196b0844555650b2aaa163f58a8bfdd21a4084e3675132a9ad780c6a020d4d7ec9ee2936a6fbe2720040b9b8ce2d15548af941d1cf0f800fd45edd297185a886624c3830dd7a9403a563fcac7b36536857eca655e58e1c0c47361059ebe1c80a2690207653fcbee44223b968b493074e65663e52988b48188d68ac67a03b3499c3cd690214ad1f315f1f085ae608084b5442229982ba92d202235b7b97a8792aa5e2f91566f68fc1b135266a82f700d20a295b182565a51a35235332fa69003125d14cde85018759833cd38346161c0c437755aa3c8c1de79837fefe71ef865be3df17f7b719c3856925a0c2d40e346a2111ba9e53a89954cccbc1b4ad780c6a030d4d16a9e47b8a4da80417347b272d805b99785734b9aa77805f85570608239aa457ca0e8e787c007ea2f6e5a3e72d3297185a8146954f32211527bb4f8a594920c0829d44223b9541e2cdc02235b7b982f700d337b47e0e7a03b349d7dde6a0414ad7dca2ba85873d6ce4d2042a5a670e15a496830b5010d1a884472252e5d61d97857348108e6a915f28394b8c2d40434aa2caaa843faec3a34ab56a020c75c399b50a9a3f1a170e1f948018d0e88e477327d575b98e4e534810ac68ee45331a8c660c046955a15fb29d0a306830211cd59f872d21d538a3eb67b8b72352126a041a2dc1e2fd06f5cd663d463fe41818dd7a94023e6 (by decide +kernel)
  have h207 : p207.ok := Posn.branch 0x1cc h208 h209
  have h206 : p206.ok := Posn.narrow good146 0x1997cdb75b73166eb123211f6192423ec3be2c18eb4ef7c06 h207
  have h210 : p210.ok := Posn.run good146 15 0x26193fc88e44126b9a77112d46ac4a5a40852d52e5bd16d4e72b7090da4ffdb1c381069adee4f4d34aac4dad9876653f6dcb35ad5a41032d64faaeb74db40e8302158d104a32b32a77112d4a36f761c0852d4e728aaac8c35ba3d80886e93318a9062a614d4040b6a52a05d54fc353aaccc93483998fa106082a9a8caaa91959952dcb05463319cd2041a5b9b240a0e2118a43949509870314cd92d2ed225c75ea0e52246c18754e28fad9ee2dcb3f0e5a51a909350386534b9a882f9b9bce01e8b841221114c9886746a01158d952226d2bd5585a80836544222393afbbcd402295a4b712da521e54b5010d4417c02cb610888e4ea86535008a96d37b6b6942fb3ad40435105f00b4d85955508e57f97035008a369db0149110febb0e8d2ad5a80c31d70e66d42a68fc685c387e52006343b83c5fa0d463fe41810d44014023e6 (by decide +kernel)
  have h205 : p205.ok := Posn.branch v205 h206 h210
  have h203 : p203.ok := Posn.branch 0xca66a00731 h204 h205
  have h190 : p190.ok := Posn.branch v190 h191 h203
  have h189 : p189.ok := Posn.narrow good146 0xdcbd4122c1a35247556d048986a549127fa7b232cd3764594cd04897a2499153dfd323a87f1a4756877c8ebe4799167d02cd52ad935ab399cd482f0fcc9010 h190
  have good147 : cert.Good 147 := Posn.close good146 h189 (by decide +kernel)
  have h215 : p215.ok := Posn.run good147 11 0x433259127cb7e4aa9a241a44430691fec371e0632aa19d36a3c9f19fc198b0106903146d28cd7e71ca913e008b528670048f66d4c91e89be51a80c45b5bf2ee87921c046534b720835ce1e33cd9c384f7cd8303162d27d037072ae41a3dc084934bc7ef183041acd0a9b935e33c4146ebdf8cbfdab742df6a6f140763b2892be92b124891ea821aa3d0cfb0b5020 (by decide +kernel)
  have h217 : p217.ok := Posn.run good147 10 0x128c9764555651063538f2ee37706041c6a4aca5e4846ecb3e239b8f6aa21db5060815aa5d9455564888e61a74f38341010b16baa09f92361c5b068bdd59a8151f641820966b7e48128fa939a9c52e6c1810b169525ef3891f7e08042b54ff4613487e7f287ba7216dc06269a0497bcd392a983010d957bc8baa4787010b95d7e6e507b84a8a0d26d8b35018d26e9b167928e12ed066120260e43fcac19946bb6a051b71ff405ccc5892dcd32de883010c752989930eb6945026ed4041c6a091bdc9e221e6901134d255fa7242121ca0c56968c7b599ae8342d1ced40a352a421053754a61e19014e43314c7c87f9583328d76d40a1ccb50d09e49c607a4912364d83d66b5ef8225f260e0bf4634c76ca98336f286d41036e3fe80da9a0915e48008 (by decide +kernel)
  have h218 : p218.ok := Posn.run good147 18 0x8aaab2204bf64b12aaa8c9608683545f35790021a4d3ba4a4d402235a5896fcd5c6a46e78fde3060418eafb94eb72924ae9a7da650f1134b4f64b6a040e35555464d5b069a9608683545f35790031a4d195554b977c9ab31aab3562455390030e655cc93920022a5a5490554b4e3ffd5f0044a742125f1905f02b5d3b4810d468f77e08f1036cd1e89be51a80c45b69fa284789bb108fa093f506063742df00a759fb268904497991e53286f6af80422baaaa8ca779f329d7eac36979a402f806329a3ec08a3c78925479dcc9e6a0312ad43ec82d3443b6a0c086e85be0156b3664655556635566ac48aa720041ccad06805a80426d5ab23d55eb1ca403e00835ab7e53cc7a3e685f3869020ea57ecb41fb56a010ab59573a11e95aa423d56fbfb5018dd0b7c02976aca9624a3230a0ca1e40bb70087528c2832606cbcd402155ad05d55a5e3f78c1810dd0b7c02c7628cb7e53cc7a3e00875281209989224683f6ad402156b2ae7423d2b54847aadf7f6a031ba16f8052ec12ad4925b6aaa5b4b555490ff2b06dd759a1db921a4382873292e3b98f639c68d31f8b1e0c0c6dc7fd01ad31764112fd9555464f15e314cbe320be0108b6afae7a8357faf5060416aa199555464c264b9a8cbe523545cbeb90030e4d67d07cd4911ecda4083c55fb210944df28d40222daef028648ce8473537f38190582304d4081aaa0d96ccaaaa32cb8458dc8680d9a8084d35787e74800878acbf25287343b1ed427528a400c395726f3941ed200e83021a8d5554641597eca620bd87010e951fe3c71eab7dfda80825d42b262063da4d5587c38106b2a4ab56537037ded38fc8d20de41f0be020d268224b12514339f00454d43337b9254eaad20228daa82d394c8dfbec1b572ef6907f1550e080e6b91178a487d811478f561e8f1e24951e773279a8144ab5b327990547d90602259a7993b993cd402255ab9912f956ab5e867d55255ab29d30f8b55b8636ca720f18a0de41f0be038d26d83b0e8f536ddd1ed07ed5a80c2ad69fa8247bf66a97ca093f1060636e3feee5fdddd0b7c071d628c9624812da91c3cf32202136a4b1043f6ea6743805a6351e2c3818ccab3d27c556e1d4cab2ae41a3e52d0247a1a3096978fde3060c18ea10a0a827c48c180871a84282a334182d4021caac75269a491b26c1c76ca9830316a52bc94a57ad6934afa07c693d83acd2062d1a409195554d06805a80426d4c55a134c76ca9830216a520494a5bf232aaab4711e34808b52b9540c001495891908f683402d406136abfd999a8ea6993500949390030e8d195554df92aa68906e2cd720c0865544243b414ff21390020e9565750cd34494d9f243fcac18187329025ab20491af0f6aa359f0d549f21941aff694696438bcd20a271a0498dedcf06899959a8085a34d4cabb4a072e8830219556ac96ab40875f5cf5069bc91e1c0c2d55ab2726fea0e629e5c38104eab56465555366c95546e4c6aa86a0f09a5f7b84c182035aaadf7f6a0109753a4388d2d36501a80829b48125895e21f1060223aa589d64570aab6edde1c084e54b137989854e4fd1341810cca8f124a8f3b993cd404255a049204ea54a65362f20cd248d9360c0c5a942128aaaca3b654c186d505830216a55821a0d4774f29a8085657743e22a2e586c536b6d78aae06fbda4ea7d034bc83e17ccbe016d38fc8d20c206934212589024b4d9406a010a6d15e32eaa2970460c0813d51555957e7743e22a162a786eccd408d206332a83e3463e45486c1810b52962452075aad4eb027c0214b52048dd29f55b99822d2dfac95a40c39947bb4cb49eb14669037be506204c921c46bbe4382896684ab52473b2aa849a4dd52e1e9aaa4993e9836ebaa90edc07021c183a961a269c1c4cff7831b7ca70606372feeedc7fddd0b7c07566 (by decide +kernel)
  have h216 : p216.ok := Posn.branch 0x1ba16f806aa h217 h218
  have h214 : p214.ok := Posn.branch 0x236 h215 h216
  have h213 : p213.ok := Posn.narrow good147 0x512dbe92a1be092544b83a440d719c901d59192030d53223ea7423c30c67479dc1726a09 h214
  have h220 : p220.ok := Posn.run good147 20 0x1195554519004232123390b9f063d8ea4d34c76ca9830316a51555643d55ead2a3d55eab2a499d599a2d322a4360c085a9757a86b48b117a8f0547dd062377ca1c10375efe0156704aa2a87ea9b0a021d4a92aaaa25fc1c33557416a792cef20062ccb25cce1b8044674a325897dc9c61448fbd00330e0416aafb9555524e2e67e4a394a2b48674da8f409080d41c4a921c63a6343830a36848e7792864b5cdd03e065a4be7754802052eb664b8f8da9c7024d8f7fcfa1060612eafb9950077071b45660c083956e1e9aaa410c11693a561cd2061d4a5d96cc977adaa4a7710c020cda2aaac86379943808a3690271d896c1b32fa79002164d7528aaab224c9d089d69880a550e042d2a888e69a5f421d4781071690242f3ad47b8a5cd8302162d1622f51f2ae63e3c151f741afa01a69040acd6ccbee58da9ac18083368224a9cbf41de40716960b14cd4062c5b617beda73096d3481056a8aaab2084dc3d35545bbfc0ab72a9dda40c5594212df926929b06021caadf92116170e0215aa8d3e860f1431541810aaa96aa5a4734ecd4022d2a5fb905f230ba2b486743a8f0c76891ed36501a81429b4932589633400d2022aca089204b19a00693a4388d2042acadcff6955a053b34b12b3269cb0675040814da9378d5518ea4d34c2e7c18f8ed95307042f05a4145a949a488c7e20d1083c9c98d06061b347580e638a325d92c4b8c0bb6e65673cd2042c5a3d50e81113642e3054e90020e2d11bbe50f2ae63e3df252b4782a3ee83040acd24c84282a633400d2022aca1fc85a1e173e0c7c8a90d830316a515556454989725edcf7b0520008559481221013a1c045a94665592778da530115556e958aa618ed123c619b443b4d9406a040a6d040cd906fe51ba1c083726bedd0b7cdd7bf80e39c5192ec8aaab27d08751ee2aae60c0838b481247cc321dc52e6c1810b168f77396911bbe50e04159a549155564df982fea0d20232aadf92ec99eacbe48f60c085554c6b1c3480854eb7e457d68c7b9960587020b95155565b5ba19536900741afa00e69031a8d7ecac4a7c6a3413b50717e3d6400c3a56da5aaaa2fc2846962f1e8d312a52e0c106eb43d0173315245110945e2c569010a9d7ecac463269a8e2350604172a2aaacb6b7432a64de72835f401cd206351afd95894f8d4afbc41aa2fc7ac801874ae3a7e8918c2e8ad2f875fa3da6ca035020536bf64bb2df965750cd2021ccba95521ab64a17c8010a9ad3f93a8fb0bdf6d2eb3f161c0c2b55ab2fd9a0ad3aa6be8039a64912741818d46ac58d753ae9a5eab19c2220d70bd1b49ab61d6955ca66d40c14ebb9ae99511f62aaa3ef28c6ed69bc907aa204da71fc44419d819069070dc9afb742df375efe03ca71464bb2796591a804375efe015670225fb2674239a9608c1350106aabf64ceb5f3492c7207c020b55dadd0ca95732fa0c64e3cc1c1067169da401d068fa211a818375efe01d4704ab5291acaea88fb155521675ac1b7587a876c2b010ec166b5a818599626a73c2977a8490020dc9af8062bc5192a484222a9d992706022c6a1088a95fd26b4808a5a84222a347142d4022d2b12a52e0c0439952555524cab2c9c98d0674b779a4086636b332720dd5010fdba9c12b9e6957a416d33660c20c146654b1240916e39706175bd21c0839969f148c7b9b42e837e87c50e06171ac75269a71ca913e476ca9830316a52a4902462e54c1e395227c0216a5234df41f7536e6cc2a787b4e155b08532aeebcc153587baad33b324e0c1c58d433a1d478912be8f69b280d40614da5492eca4fd30830119952048cdb21558b250ad2fe4a9a1c0c5a96f766f4188ddf28721baa10e06159a12ad4a46b2baa23ec5554859d6b06dd61ea1db0ac043828b328224812a8c5214d8bc7a348b71cb83030e650848aaab216e39706df02d5a4083995608c135355cde6a020d55dadd0ca9705755516b4972abc578c53820ce2d2be8039a76900741b1a20669c9bce50612351a061e1e4833802478f77e08f1956cf06882e61a5137ca350306ebdfc0316e90c946dd10c9e60e3ddb3c1818 (by decide +kernel)
  have h221 : p221.ok := Posn.run good147 20 0x122c9d64555591465fb249923ab451e8822fda80858b5258ad4380856a9025fb265846a0c042e54bb2fd965673ed4021c6b8597c63c871ebc78104ea809111891a44962b50e0215ab103d8a1c044b34bb24098b04fb24e297360c0858b46a9bd02a3e6929509a51f2be06a1c0c38d62fa00c82c10d66a020acd455564612889a8ee11b352ee1179003126d1555944abd09a8025d53559cb9790030a750a8302d26d48f9a4086eb85e01acb2caa527b0a0b0d05718640084e547d483478f71628f0eaf651f2db9e60c1032b5fb240924c9961188301139536ce68be46eb055a2d20425aa5d9cd2308dd3bc0f5a40847542551546bf8586010b950c6dc51ece438a3e5b4c6c1818a569464555590b77b287010e651955553c6d460c9cb73c38105369025c5bd042ec942e90d4aae2d406159a1978ba3dc8df6c1b12b7269031bae17806a5c4099642c10b846bc5ab65e2b48018a36854b7b83010d9a3f40596c4993ccb270fb6a01135528c8aaaca4c2633073526521c082b54655552dd4e96a010e65832f5307085e6a0d9606434adce956a041b7362f6e3f5eeb85e036b30547438341d28b0d73cd16400c52d455b0747d837658f73685d06061bacae6eb85c6eb2bc06b8e (by decide +kernel)
  have h219 : p219.ok := Posn.branch v219 h220 h221
  have h212 : p212.ok := Posn.branch v212 h213 h219
  have h211 : p211.ok := Posn.narrow good147 0x13e19d2552c43a4850c184954d870925dcee5259ccaca484eb0a49549654924aa3bd2388e97a446fff4c8d8c0299110ecd3221e28a644b1221c917106f922b9207245ad4be4a69a3dc895fce3922d835f245b728e48b81f7c94e481b914543612278af4245ab2b848b4c7f09191c4351ed5ffe9a9857433517f65b9020 h212
  have good148 : cert.Good 148 := Posn.close good147 h211 (by decide +kernel)
  have h224 : p224.ok := Posn.run good148 11 0x13fc9f44bb2fd930b7d8a7a7c18d54ccf3234818d2adf64333ed41ac4be269021a4d0c4b8506819ca5f0086e63fe01cc71d652a66562ec667c0115a5becabf1de69961be30e04331aa9dab1541a359c1a3c57487205f8f0e083731ff00d1b9fb234912d560e4d1aac00890530e3fa0a69c26ca0d0f6ef34830d46d24868837546def8041b368e61ccdcbb8efca8ecf2f10bf02e559a31e9c9eaf86993c399b51ea8ecea3cd223eb5028 (by decide +kernel)
  have h226 : p226.ok := Posn.run good148 24 0x4db26197ec90448f6b7b73f30f78f021475a490e5060213aa7f9b0ae67078730923c0eca3370182f2bf64ff25ed3a8b0c543710db8f8f021a55528a0b20456b0c81ed317c051a63057234bf2f898762f6c10e0c30bb1f22ae3e024c3c3810b32b66d06932ba87b251874d9a691467418cc2d587050bc53fc9d64fa25ed3a987a0513ba6aed20228dac0e86da40432d5fe37c9f3956623dbc92cfa35874340aad2f687f63c143a96c227db48f7cb78f21b71f1e64da7da5aabc641828d2abf645595520f07355466ca50604295ad99a024db34bd35010c4e9045fb2051313156d2022ccb48a33a0cb8503438105e2bbe4555653431fb93011355162584dc3910ba40fd67fb50185668aaacabcb2b50e02171a75440da61af0747892ca4836eab78d40830bb7415824b57df849da760a6e22161f1e7b863da81407d5fb2411172b470647b5bdb9f987bc7818a3a9d641b533c3808b3282c4f88334d496d40423ab163c5dba2c851c7c61bce69b6bfbcdc6590d1f01434d4ff232aaa89321c89321c044e35b368349aeb6649263a910d2c72ff9a8107074f3234c8c9be05ab48087329a2560d93b48c6f268702146d9e5072a769ceb5b9cb90741a709b283041a8d3ccbee4555652c2284830111d5a22660f866a9ba0c0831d53d39941c7e4f57c02189d2048d08b29c08330e0215aa5d73696231b34857a016a020b95344bbe7393ab3700863abb14a5538c29d2d404178a8e7f1a447b879c999d6d091b6ae150cf6bcca0ee933bb5675bce90071e0db0b4070761680e3f64083373074587c040da5208bbe4a1669c933182569020aad30cb965609b5348084ea955dd97cb529cb0604349aef99647c4a7274c221ed39d6b7018d46e0db2b91229616f8347d8e0e30de334c2a5e383699c86d40c386a40930cbd70af7c011a55af78f3065529e60cd5c8535018e169fe48125529e60cd5c8535010e168caaaa231810a6d3390da80870d4b126891507590e022ccb7977094c2b070a9b9720e838c0a08dcda37e60e3680c43830d46d4bca39291cf79062be9160dc0fdf41b534d169d5fc3ed22a5badb9b972eb5040ad2bf64555653066dc0ecc1c9d30887021a8d50c955dd97c48444b076a53960c0c69349e27129c8e21c931a3ec706d3390da81070d4f32ff1682eaad34432120c0831d5f724630214da6721b5010e1aa4a4f7554f418aab86e7164dc0fdf41b534d1696e5cbad40c2b4a6acdee4ded193be1188a6834d855d0692e2f5a8146654f32b4c949625f134d2eda483021a4d7ec8b12328992d50e366aca1d5d830c1818b16bd70af7c92670b060434aafd91624659b2cd5b86cd5943abb0618303162d6eab78d40230ba40950c9baf4e697ae15ef843a1160c0c69551fc0e49d7bc79832a94f3066ae429a81070b51bd91499dbbb991b6b94d06819ca5f249586c1cfda288346d98cd40e331afd9028df66241a5aa99d0a66932928f0e06271a34912d56f7cc3a9dad58b835f05d6d2082cca0512598c57be61d4ce844eb4c17f50692086a70e081b4a264f024e54f2fbe4abf5a8f0e11e71e782a9da81451d4822051555494e981b21c043635711d7348e16d969021a4d50c8d244b553d17d2aab4ddb9a519b4cc1db81d983051a8d91c43926452c2df068fb1c1874cd78f854bc706d3390da81870d4d0afdc997a2399279671f24a0f75248280463e1274e683a490d106219f120d1d28db5048caa9fe4eb265180aacb0e02196b7fa61154826f941ed227783031a55208c2a5e383800d5edcd3390da80c70d4812459b65704ab7fa61154dd7a734904df283041a552a94f3066ae429a80870b4c9275934d496d40223aa4591a3ec70602386aaae889572f805b4db5f256e1b5010dc557765f26a0abc3830d2695446a28c96be0c044b340a28ab2a8f4df7aac6a6e78333ac90d4060f1a753e81a5d066dc3810d268f06fb33adbcda4045874cd271c199d0a669ce53c70731c40e1c104e351c8acaaa83dd4928e35cf226304dda578aa6370867c483474a36d40e32aaf345024f3857bc92ebfb792236c5323274ff20ec3f49c1a0d237836c3576d4102acb238829bb0baff48010 (by decide +kernel)
  have h228 : p228.ok := Posn.run good148 22 0x120492642441518602169010e6509105599b861a4041d94244153d6eb183011665495554651a7d7b11ed92a25a98d4e7b5055a9490040a5d2c89c38788f6e5442d4ca2b3da829348480204ceb6afb25541a46f0761fa4e0c0c5594c3268991b049276960915b72cd5401d2b0e6904198d557444aa385b65a4ec33d34955dd97c041a4d2a8a08dd4fd46a3ce31bd478181ea986493232aaa9df2bfede9a4046a35832afd271a80460f4e077fc1829e6c7c0bd06f1e061cca1220a906087b70083b284882adabda8aa022ccac1d161f2c2d01c7d85a0383030da5091055615cce0c041794932e991c2db2d2cda65e3c086935a0670c984e76d693a561cd2819ca5f01066369fc9d4790ea2b8f806f16f83c8ae63c106e63fe0156b1265fb22aab290227d683a1d0092143810d46bee6529f6c99d2b0e6902198d91c43927a860fe451847fb4c006af6e3c750ed20a386a2aab288fc52c3808a9a8aaaca18c7cb0e0228eac1989117aaa34d485555fa4e35018c1eee2d289110cf95067185123e0c221348205aa8caaaa3fcaff7486901138d3fcba8279870112cd36c8aaaca82e510d202386b0d6209b8bbd42c81f4b5d6a03125d5472311e703b5e3e45a74c79c0d978304076515559432aaa940ea7a9e230b8690215a577ce07e05875ff6f4d204351a2caaa869a90aabb6eb7877504f30e06259a69ea3a44e077fc1ea42a869381dff1e0a79b1f331aa7348307328caaaa3fc9235de8701138d2d0cde0197c64b5ead404233adabec954b05b9a98b531b8741a46f0761fa4e0df92fac3830ab2ba65df22caaa97fba4348089c6aa39188f9169d31e70365e0c0c1d95df26a6c25a8e0df2480102ba9d867a692cd90d0f7ee7661c0c69369243941d3f4508f8251b4d2063731ff00a759fb27991955547c9797fc2a62c4b8a3ec34f7c78cd470870412cd0ac1c2a6703bfe0ce077fc7829e6c7c040e65195554d3739da636e3ec7c08ba387030c753fcdfa5f140bab46d018871507590ebff389a57d16f34828d46b663d99322514700c3853da5a9556b4bd6eb1830516658a1e031f8bb199f1ac1b4b4b54d336915f48b060a3731ff00d698fa2aae88955b57d92a8738db8741a46f06fa2d7e1c145595b36834985900e83a4519d0606178a32aaa89322aab28433e5419c61448f830884d20616aa28cb2910e4eb48085e2eabc6a55426e48dc1fcf3a1da100cb4b8e9c77c05189d3fc9e6755e352aa7a7328302189d9d57a90703d5a5a417f6ac38189c69fe4f33aaf1a9553d39941810c4e830bfc835981d2d23170da1c0c4b34932799a4519d0602178a7991555944b32d1a40470d4433e541c18442693fe842d40616aa589208c2a5e383d2d0c70604386b99bb31a592d7ab5010ab2942297914ade02dd1f0c79b967af83529fc299005119d3ccb666152f1c1808e1ab6afb255dc1d64aa139db5a594bd6b48d76d06e9a994d00819ca5f01c6635091c4c8d7ee6d92c15ddd25617eea3f0c81f349ee18f6a061b98ff8043ecd9924c8aaaca10cf95060216aa32c1282c807418085e291a1876e788e40d5b0ebde400c19d5f722aab28822d1a68da8045696274283489ee1090021c552c8c35dfa938308a0d5afa5edf00c5557522512add240493c1cc55008dfbdda8100dd5022fd991c439268fb6ae4d10c16b48183e2bf648bca2c9c003206e59f07ad206079afd93adcfca6673fd1a89521ec80183c6bf6557c5d29ac10ec6a41e70320060d9b509ae559eb857be21a05569209be50722d7e6000b642c3830d2aeaa64253bf4bb8aa574f01b82e9d3c7a6c2ae833a1ca2d2f68c9df023f62c3840dcc7fc039963e49e65fb30610e9a4ccf3234810d2aeaa64253bf4bb8aab118c1a53615741820dcc7fc0399698d53b0e3bae620e8aecc41cc36c1870413c57a8fdb1ef51d360e118f4c1818 (by decide +kernel)
  have h230 : p230.ok := Posn.run good148 14 0xbf64f327f93d4c1e28b93ce0345211e275a0ee717bb5020e4697c497da3c9c8e239833f202906bc2b72418164a41b437176a061d150ac1c2a6c3745e4ce077fc79c0eff83053cd8f80a1cca7f9bf4be2817568da0310e2a0eb21d7d16f34affce269051a8d6cc7b32644a28e01a9556b4b0e14f697add63060a2cca5d93e8b663d99361c29ed398dd81a5eb758c1820b328445fe31a20263da9556b4810b32bfc47c397b71c56409002066d9387daab00301e0e54269479930ff69587db6d2fdf9561c1838d60e4d1aab9cd6f5347a74ed2d0545da69243441828caa9fe4b222acaa8752c2b4d3e8f98f6122e4d406155a62a9fe4ded193be3d947d8f4d855d0608332a5912f892fb47933f202906041cca1115af06cd402269b544221b90f621b4a1efc76a5e15b920083a2a1112a885ee936e8d315b1e042cca55147aa1ed4020cdae735bd4da703fc9a3d3a769682a2ed34921a20c14655532286a6d954e10022b4a962769703058d3aa9261a436bd0c3b1736b8707191d81e08edc1a348e006d138c3c08ba387040c75152dd6dc2be9163c57d22c1b54d33696b06d2d38bb199f0186e63fe01ad31546fb27593fceafe1f692b8c530e042b4a703bfe0c043994185fe418b12e28f8afbf906063731ff00cb38bb2aaa929eb857be008d2aaaaa4a1eb1fad2de2abdf00868742224b32c1a6005cec381071a85e85453426e491e9e9cca0dd9d23be020dcc7fc0389e2ecaaaa4a15a5d8a63d63f5a5095f247b78aaf7c041a1d555494436e3e3cceab534bd70af7c031a55bec8654e4835897c4d204349a139db5a503394be08cae883031b98ff80731d5fe13e4874cf3c8e0aee492d96598d32aea123ec2fd047b5f3936a0711756cda0d2616403a0e9146741818 (by decide +kernel)
  have h232 : p232.ok := Posn.run good148 24 0x249928c8caaaa3fc902758236b4d7bc7983021c2d204e65b416aceb79d20043c1abfdd21a4044e3425515155b846e085ff70e0423aa10a0a97063cb48088e69fe54c226c8c7fb546e0a6ee920edac65f01046747941bb761d10e8f9174c31e060dca7f920482d57983011c2d204e65b416aceb79d20043c1a4d69e63f5cf9f410101769e65fb22aab2aec375c1808a9a8caaaa3379e2d4022c5ad3739da638496c790669b8f030c750955944053961c0451d48230a978e0c68fb1c1810e1a8aaaca911073079185060c0871551f87ac9960d686ea7f2751f00de2df33096d3482856a9e64655550ab2aa3556230e0223ab2ae41a3e38496c7a8d30287030c75204eb046d69af78f30604385b218afe4e46d7ac9d2edae835f4034d2b0d585a4588bd478194cd87070acd19555432caca4103ab48089c68cb2b25fcf84d202239ae58719f07d75d478f534e8f26638b1ec245c9a8142ab506087b72a39188f381b2f06060eca32aaa9832409bfae28aaa0753d4d7d2bc34818ad2abf49c6a01183d74c90245bbd543808a9690246379343808a368560e153c6242eace5c83a0f0c658c7affb7a694e1365060c351b2371763ce077fc1829e6c7c030e65155594799abd63eaa049b520ef66b5c38189c69765b32b0f9b9a80460f6e971849b498be932694f306675be1a9bd52dc8028ac6b665fb2795869a8040bb49909dc99349118f74c0dd0e819ca5f0106635f721990e85250e6e5d461c084755b32805725a91f442350108aeb9720e834e136506be8039a40c6a34f325d910fb470e0228ea554b05f1df2bcc3c957f9870311cd10cf950705fd59a4e30a24790748987040b5527c8caaaa0d85a4d5e6d5a55fd1e3501089e80211919a0c37ec1edd88c561a41627c41c08df5870411d5204ed80d055dabda8aaafd271a80c60f497d98c99f8f9c83aa649cdcd0dc05a9787e7480286cda3802f163fc9044655553091726a010aad800d5edd0a978e0c0870d4822d1a6dda84f70848010e2aa72467534f350ea66860ada4461f6c38206cda3802b56208a442ca77caf30e651deda452f72370394a3870411cd25f66726460ce60e2295a41af0adc90040d9b47007a2d3ca0e54ed14053e3d6eb1830316652ec946476a692fc252691e506edc040dca2aab28ccf3734d3f93a8fcc25b4d20615aa32aaa868fb6c1808176bf66976d7418f6c8d87020acd5c3a9cd231d08e3dee4aec781871a8caaaa28cabfa3c6a01113d3fcc2916969365706d204271a12a12a54b13b4c6bc678702191d26abbb1e421c31f00860e63e017171fe48228b2aa8aa960be49bd398746f3870e06239a519590cacd402271ba6c2fa0c071a3b7243e666a5e15b920083a2a739159b750602383a41168d36ed427b8424008715765f25a98f53c68f301d23060630731f00d8b88239e3f8e0c0470d6bfc24c9130dfd91ba4809272aea6a3d1bf7bb50281ba9044aa35f9495554409a2d4d14d13c3810732a6f3aa7ccb67cb1e7d3971a578fb7c1820a5684222a8f4852d2c6ff41a40858b4bb2ebedba1c046274994b5be47e4b9870218398e00479c5192dc9fe4db78cb48085aaa56cb069c3a21d1ebf0949a40c1b95255556aba9b692bf1430ef5bac60c0c59943a27f92bf1430ebf0921a40859969fc9d47b4ba0c83868c230e0615ab2081d5a4ca981b4bc36d48382d6ead208271a5192c8abf19669697419060415aa819ca5f04657441810cc6eafbec93aff09f25617ed24edd49fc94aba848fb0bf411fa40461a5af9c9b50408ba9464222d99ba6725277889d9f0ceb033512bac190040e8d44c99d11c694daf64dd299e95a829b3eb56701a290051c8dcc25b4d243a8ae3e01bc5be01856a90445556512cedc690103cd739adea6effe61585eba6c38be98f87040e653d17d2ab7be61d4da0aa9b48867c483a490d10641a5261c821a9c3838caaa0b5f76eb0b4071ec1d161f2c2d01c1820 (by decide +kernel)
  have h234 : p234.ok := Posn.run good148 19 0x25192ec9fe4255297234b12819ca5f2e5531b49fe5f98703198d5a470ed358cae60c0838b4ff28aaac8112773c71a6278014381074aa067297cbc80e2d33f68a20ee5531b48c6f368f05198d49656504b6f5ab380d148010e46b0af86933c750d263d4f1a3d76638c78bc54a8f98a4ccf80c2c5a8aaac854b5843808e169fe48125529e60c0470b55a3bdc9aaa37a6a70d12306061c6a2c4b8a3c185fe419d4fa8690312cd3fc9025255556c03047c01117533848ed35ef1e60caa53cc1e0abd687040d9b4700785c41122c81451faf9b4b976fe87020b95906740dc02269abf316da97e8fdb509ee1090030d9b470078ac859ac2470e88747bd6f4d8f15571306080dca5d91555947f920889ee1090011c5502888941b8f0d76f70e04882a1c0c65541f0a7c3808b269fe64e6b74382f45d8702168d3fcb86891830112cd6a9af7272a134a3e00603c19063538f040e353fc84aa52e2a8aaaca7d48970eb9e269f0087455fb32c30961c046635691c3b4d632b983020e2d155594f8b8961c0470d4ff241159f9a8d2347d8e0c0870d757a5dc9ae687d8302162d2c1ad0dd4fe4ea3e01bc5be414d6a69040ad52ec9fe421519412dbd6a011c8d044a2aab28a6a810e0226aa4095fdd44d4021a6b72a98da55f8ef34b2b33a699fb45106fc265a3ef2038b4830cc6ab24a4939f6366dc3d4f1a3e629333e020b169fe4255297234655191fe5f98701198dac879edd58cae60c0838b4ff212c929ed193be08094d8702199524ce701a290011c8d80180f06021c6b4bb6ba0c6abf0374d414d87030acd36c84aa52a969026e7dbab482d57983021c2d3cca2aab20448990f169010cb58e528ad22256aa3e1f6fe43818a369026e7dbab482d57983021c2d43837322139db5a6e5531b4cff9c28304198d565a2d26de6c3e4831ebd479e561a6a0402ed24c9fe4655552e1d4869854bc70604386a409d608dad35ef1e60c0870b52156b48e66e18695472311ee58719f0101d94d12fd9a490e506a368561c0827543320898886b90e02385acd22a94d1caabc3d8887f697b464ef8ab538da69875741830ccaa072417c9f8b750604269afd97dcc0073187011c3510cf95067185123df3ea6c38185aa96a2fb92b3a0b5244aed2e48d575eb48faeba8f1ea69d1f9e1eb9f1848b935040556a0b5cf6ec398491f2a085e3ec2b99c1820 (by decide +kernel)
  have h235 : p235.ok := Posn.run good148 16 0x40327f93ccaaaa3222f9ed1f4bb6920dc0df7b4818d26a2aab224ce63774935cd5e720041b2a20446424691698e8349e410f69bcb2a90e061a6a62c041a433a6d478b10548787dbf90e0828da3d99b68a50e0d13ba1c086956fb25d977388f0e021a6a199910fb30eeb03e61c0832d6e97c249adfa9769652f6ed2d7ce4da81045d6fb24994964a534d555464784069a5872ed34810d26d6388f6e4749ecd404195a84123dfcc40963501083ec83dc28f9fb45106819ca5f00c366d1cdcc7fcdc9af00f31caaa928eb35596af4a4d202331a6a415da6bdcd4c1a3c5748736aae90e083731ff00d1b88b37d9024da906f0dd020c084e34bb37d947e3ed267f3469a80869351b98135008cc6a357336acb9f2920040ada5192eca2f76a6a0112cd5554659701da4a728e943c605046e72e41d068bdc19a8146a3525a53b50969bc90021b98ff804b5ccd05be3c433e241d2486883030d9b470072ac759becaaaa32356602f8021c5a5d9aa89a4a6ee711e1c0834d46bb683764d3ee8302198d5554945d934c68f0e022a5a574f01b82e9d3c7a8b04e83031995bec889110901a43c2b80d4021c5a6d955549491e521b9d803bbe010ccadd1608936bb85ad4efac261c0c38d70c658c7c02e546e4e13650606351a6d9555465934fba0c046635fb24a293a0c0466548b15ac8b0908a6a6122e4d406155a44eb2645a9630353ce6bb90030dc9af3731ff366d1c03c2f1165555251764d31a3c3808a9685d3a78f107d6f1edbf881f00c6654eb2aaa9290e9b4b4808cca904455565313ebc936d7084d404159a1c877e0c5fb91c781065a85d72b8f47ebe6d204172aa5ccd248e49f1c9926f5c7c3183aed427b84240143726bcdcc7fcd9b4700f8ad2388724d1fc0e49b66d1c930307c5 (by decide +kernel)
  have h233 : p233.ok := Posn.branch v233 h234 h235
  have h231 : p231.ok := Posn.branch v231 h232 h233
  have h229 : p229.ok := Posn.branch 0xd9b4700578 h230 h231
  have h227 : p227.ok := Posn.branch 0xd9b47005d4 h228 h229
  have h225 : p225.ok := Posn.branch v225 h226 h227
  have h223 : p223.ok := Posn.branch 0x7c h224 h225
  have h222 : p222.ok := Posn.narrow good148 0x76baf725b669a248b3369c96e91e4920327d72212c78645c9b3bc93bfafb9271b66f24d0392a45aa4a548bb9f939261bd4d2204772e441b595c8ab5fb693560b6526f21c3e4b6cd37493cb86f9281fff123b21c6247748f7496ce0ec91a41f032373f2924e95b80c8eb07309391c4351eb129a1a95f76a3545f8f39020 h223
  have good149 : cert.Good 149 := Posn.close good148 h222 (by decide +kernel)
  have good150 : cert.Good 150 := Book.addTree (fuel := 16) (tape := 0x28ab2a8156596189b4912bf05f22042e21af6eb85eb891fc06d1e3ac8125f46af47bcfb058302186d1a48accb263a8d775ab123491f298d8a3edafc6418182da82acb2b12d1d1e020d6b78973a0c0ff4f3729b3727c031bae178053cc1091a4834cb20fd71b0e020b6ac73835a4042b941a6595215ba94a23d7d294c09fa5188bc3350203729fe7141f34a6dcf2694d781310c666c69ab30ed04802836ad2dd538389f802d38fa09a0e04ab043820dd70bc031ae2bf19f238ea83a52a72c9490a255692d15dfb22d4a389a8185bb42ddc525b710d780d63c34906996532ba2a0c045c435e012db1f241561d435e0e8f19faa3060430ba0ab0482f5aa43808c36c7fa9a8f86c9caf855e9fe0c0c5c435e01a4f27ae55924f51672596084a4b2c0ff48e1d11692c7bd4b22d0c2b9a81c2e34ff25d90a0a0aaaf8fac6ebf060416ca08b2a9ccb5cc38087329d64556553dc63d8f954e8f1f78973a0c0c27941165535edbf6a010da5957d751f709b920c21cd3c181853a85045aa59423bcf939f81c920040d3a3d9686882d27af6cdf34fa40c181894e8174ed8303f094dc0dac961c0c2b96c3993b75846278f40c2d70606329a7590a0b183a769bc4b9d06c99daa1c0c27942b25d9351f40d2022d1b949aaa030432dc38108d6c35e0e8f255a8f0654e4f21c0c6175ea74e48a85f709479269f2342f5be51c48f7ca2956f694cc584726ed442e5142fbb4a11507e8326ed24dd644a120d1a855b5068dc0edb6ed0b6dc936ee292db886bdbae17ae247f03b658af27f90a0d873276eb0c75f1f5f01ae0c0c6534282fd96fe5ecd3303f421c081a74556555c0eed83010e35155954d99aa24d50e4f4836ce946a03063daf4939284ab51e0e2d1c434818b891fc0385e2a48aacaa59c756d309975e3c0829d4556553bfb4687010e35a95ca12002389a5ad4525306f0eca4984438fb646bf0608178af791999a42db1ae1d656f834af9bdb6903119d3acaf9d1f692e12a90e04293a08b2a99461fb50088e6e02a1d9404c51f06042e247f00ab58656596175fe90010ec5274e71289cbf62505684248ba5e7894064db12991a5be470bea7c8d2e31f94d3e92f284e9cfa51397ef4a3a5e7e94064dbd296e0679bac2e4947c1de287cb6be69067aa0ada8485b926ddc525b710d780da6c3d97ec8724565551b9d15690106b515955518653a40041cd43cf934187e3346e4c31670e6c93cda41046b42839bbc6a50f2a31352e70929003116d98bb2d2981a86650144cb4a56381383041bae17805accfd99bbc0d298149a25366e883481863ab891ed9450d56528f3a0564a85916ca3b56ad94ce546b28a1aada5294555ca672fd3944f74a72228df960e9cee747e638b77c481c74dc6a30dda83c5bb42ddc525b710d780d72c335e6e51fccadca0c88c7947e950f28ab013a446e359ca408873941aefbf2900e67e52134b7c98dc3db94810b3728b7a592446ba83ca4036c79459fa4922268c8e45e1ec1c8d5d14a9241ed6f2395bf3a4a446d437419f176e6ff5eed59bfdfa4153946480d0) good149 (by decide +kernel)
  have good151 : cert.Good 151 := Book.addTree (fuel := 20) (tape := 0x20492a4bde4af232aaab6e6054a4d2e579400b3cb1eb4dd39a4103a34555593f64faf8143808caaad31d66993a60d0e04171adf97ecd4a5e29401161db9a7d92788bb8a527f1cd4a0b12c26e33a7c8d43910ba40182b3542936b72f9b03698ff5351ebfa75da4105c48fe01a4f0caaaaa0930129a1200251c22cc49ca1eab905a6da0d40a2e21af00d63811bcbc8c6215a69b8483d06061c6af7918d7671f709bba0c0829d5fb20a8acb09582b4a62e5b8702162d2048aaab26825ecd40216caa063ee0caf186b751e31680bdeacd0e08295a2aaac840f21ca08ff3f949fe6e5217db8760c1054b4cf22ab2aa30e9b34b8226b6a020bc5324e4f2631f2ba541b9074a2f83ed6919d68506149a4640185996e5acb34c7f9fa8fcb358306a01d4e1c105c48fe0154f3de4eb2350e1e1da94a434810a4e9d642836d5c2a5185fbdb4b297d769bc4c15060832cba8427e0c6a275c38108ce8564282651e05a8046995a063dc9bab438946f856926382fa2417a03fb50288e6cb88f8831ad7270e042e247f00e9588b26797bcc680ef8f0119558d5bdb1eeda3ca1c086eb85c015b35de4ac2872029a469c87c3810656b552bf69c72c370100424e1c0c6eb85c01cb311a4c52ef91ef56726273c0a41fd3ad418186aaa11e31695a54070e04153a679030d21b229401ae04d300424e1c0c659455fb9ca07f12d9474fd9d0e40ecae3c1f419438285aabde4c9b4fb4c47a4987021a5514a9572965f47a5181b2d34b2ad7a69b307f5007d490e1c186eb85c015572f5ef7937c0557282a092e514a5ee4ada8f006eb0770d1f7090720e310ac348a74f78f77ebc50e142c6af79594964d077dda4045c48fe01a4f0564ac35f98ff5351f0867c20c085275a063dc999476d6a021665554954651e05a80469948d2fbd3725610c9e41a1c808690314ad83bdbd2b34619252fc9824a4e536294c19c0529449aa2199eea3b50e0be8900811cdafccb8d3294bde825292cf9ca52f52a94a2d31e46928020ef802223e401c5635c259b4996d9ac95529d592b84fd11a65601147dc26ec83917d1f0e0e24eaa17e7a56dc0ca37585c928fb6be7d07187209a5dfd5443830b886b97123f2e21af01b4d96525959843694d9caed2965fa625366fec4a5983fa94d9ca752965f9c25366fd84a2e1dfa6ab11c9720140e6a7cdcba45744cfc8974fff9147f03926d9b4724ed2ed04aebe67495b41f292bae61a2550256748e3a90092a9ca2924504872553b9ae4a8dc49794810caf2835d70e5201bc1ca5c40849519bbdf28fe7ebe532b7e2490cb67b947ef077299484124ae21aa4a94121e954ee6bd2a33615e51fcd0bca0c8983947e9687297100d2546e517ca408bef94cadee924368aee520323dca2e10cc915b841923ba0675b9c21b1b4c8e21a8fb886b8f8e0895daaa572848170) good150 (by decide +kernel)
  have good152 : cert.Good 152 := Book.addTree (fuel := 17) (tape := 0x9524f92759024832caab0bde32d188651a4081cd45565520f1d2690287e90e040b6abf11b9a6e7f87b48105728124ff36d7ca1bac48d2478102dac3f06687099b6ed20421da8ab2a84828f298a4c86667c18105968d869fb7b49bdd1aa961350e32064b4bda81038b6c3f29cb22edd096a0ef08dd871c923e3d4c9c7baa85b870611e5b81d3d2ad2da325a470e6374a895b6904107d4559548402d2559bada4ad85d9e952e230d28a61a1a52d3ae6374aba848f0711752e02232c1897be3e9fc9d47c9342f830417123f8055ac7c902482aa32d20fa72d1d6d921c085656fb253019e5346dcb4a4d0ba394b56af0dcbc3f3240145c553ab844b4ff27d690e1a3d0e0620fa4093aca52c32860ff50e0221da6e7861a561d1c348109aa82aa3216be490e0223aa49d10a591fe8149a79d5896a0719ad3239b6a3ee231241870a4e8707143d729d82dd1fe7ea3f4fa76c1818b891fc02a9e3e49b64ff2409ceb79d20023c1ab8310e1c045694ff265177cb83a51691f5d751e6e0bf60c0c2ab48d29a4b1a8fb393c8dd3b016113eda60a5a234828d2a9924cd63b34cd415587021a4d08292f29274ffa0f698fbc1e66ece69040d653fc95deb2953583a0d4042a5b6d700a5a4e9a14b1274429647fa05269e61b25a4e5ee3748e6da8fb88c49063a348da42448473b01a1f1fe4ca3b746a25046740b720f1c869333cc8d2206ace3c146956c2f79cb5b5fdc6e77ebc90e8118f21c10110f9b01a9b11831e94dd7bf928573f0658b7f20cb080a696e58899cd3211fde0c1c110f9b908e777123f80dd2c7c97ec89046a399a7d1a5cbce643810acadf6724add4b4ebc93692db1a10e062a3b0961ee3eff12fc38109b2850448204e08e1c042ab5b31a0c9de43e283c399891eb82b5da5ddda3c38288f28f042910e4b47f4709323036d28e850161681ac7c8666ef26a061565dba35128233a05b842109c78618bb8f908e77060a34aa1413acc92a1287355cb0d2042c3b7d9790df8dc6e6a71a526a8e43818a4ea32c2a1eb1fad207ec05b96fe57c3818d0eb375b4956a25512c9bf23e5ad3ae63760e62480b708290631589e1c1c65a66d018bb0905fd2c3604659b3720c998c11c9644d87ad4953866401416b4887cdc1c4d0616edc6bc3017e4e961c106994a0302cb0f75de95c447ed2c48ea8a556231b34e5c5056ea73b9d1f990fde0dc7969438489d29c39699b6e247f01ae591e05ecb36365d96b821752b28fc2a46f7d774b35c8c29304781f28e21dbe52bd53a4a65824894b891fd29baf7fa52dd8e54b0262e39171ab472217823e5a7938ccae638a5954ee85f24504bbe4af7d744acb99bc950bc4c32b7123da5a91d46cb694c199644633323266efa5491e5f4adc10be95b848292c0cb7de51d32cbca57999e94cae2e528264dc24ee13724b654814914e575f284e8c3e52bd53f4a658252940f73932b865dba48452dccae5486e92b76fb323238821ba4710d47c5d20369b891fd06916331ab0bafe481a8) good151 (by decide +kernel)

  -- The triple with pairwise intersection sizes 1, 2, 2 and no unanimous row.
  have good153 : cert.Good 153 := Book.addTree (fuel := 2) (tape := 0x20f965831e0386ac056e638292e15fd925c0933dcb54c2cb96b0d2b0adcc6a005c2bee80b81251416a982c82d33d74a965e757d2cbbf0aa473a3b5488554929319f425175bd5ca2c8ce7945db98528b8f9b0ab70d318d6a46820ad2f08ae5ccea7dcb90c93be5e45466cba51a2397c3ab432ef257262d3c2934a63816694070ecd2947e29a51a63aac5c7c17b978815b32e96de8e5f14d40cbbc90298b4eff11298def22501c0e44a51f308946ac9ab171f4c956e17ed1ad485a215a5e1598b99d5831723cd67cbc3bccd974a387f2f875ef65c287b4c5a7853a94c702f5280e1dea528fc5d4a6bf9558b8fd1b72f10c8e65d2dcdfcbe29c9d970a1393169dfe72531bdee4a0381dc94a3e63929b2f8d62e5d9674895400e919de69d2c05bc0a5af39df45abb79e8b753abd166958fa2dabf5f49c31f635b915d02b61143596e963db2dc7ab9d9587a6532abab55a4b37c4b49498419966d162d2fb845da5d8f7454be974ea97640f03231e9526561e66acaaefc2c92ce8ed92525f7165996d164beb4ccc975c7b412f9ac1025d95280c894e929929a19eb25872046540b7794ace20a59153da352f766f3a5cbcfbd4bb8d92e97caf2132c54dfa64a6c18ac961cc499502de0d2b39bd96454f6984bdd9be4972f3f212ee365125f2bea0cb3d8) good152 (by decide +kernel)

  -- Block intersection size one, then collect its images fixing column 31.
  have good154 : cert.Good 154 := Book.addTree (fuel := 2) (tape := 0x455559607c828ebf6f451ce79c0a380ce3b473b92988e759b711d7b44623a5b8464745c66d9882037330137816632f2b2cc4eabb198c234bb3010ceba381b7674727722e8e2823451d1746b6620867ccc04e94598cbec8b313af246630986ecc45cc0d98820eb330138e96632f852cc4eb6f198c2567b309b01ea38a9be8474d83268e9cdef91c10cf12381b772472772448e2823711ce0853662e859ccc4a962598d575cb31611746629c03ecc381bad98ba0b33312a42166355aa2cc58403198a6f5bb30988bea38a60d8474d34668e9c90391ce10c3662e967ccc4ab7e598d6080b31623bc6629f87ecc261d5a8e2978211d34bb1a3a7213e472623ae8e2984c91d34d46a3a7246847220) good153 (by decide +kernel)
  have good155 : cert.Good 155 := Book.addList (c := 25) (a := 0x61d24e9954e69d325ff93a65788474ce75bce99c3993932a9b67264bfc4e4caf0adc99ceac3933872faa65536754c97f7ea995e1455339d55aa670e8c64caa728c992ffb1932bc3f32673ad864ce1d18e9954e51d325ff63a65787e74ce75b0e99) good154 (by decide +kernel)

  -- Exclude a triple with all three pairwise intersections of size two.
  have h238 : p238.ok := Posn.run good155 20 0x21213fc85a42123610a247334022cca361bda3e10e4b019e680849d46c325b3b61c957c3cd010a3ae5d0779a011395084b7e45655540e6639a0113554a97cf340218ea5494595559741de68044e5703952ab4dda5f87255f0f340628eabb87de680436542127f3cfe1d773cbcd0105ca884d60871d33f53404371ce66e34e2dba2100794e1c1c1d34021baf7f009b38ff25e92d08604efb5fc3ac33bf876653f53406269a1f92fac19340222ba13ca49019beab4c356b871c8c9d3406259abb9e5e68042e54b42529155654981ec61c042f15770fb4d00893694a63b36543b32f9a9a02164d1c994734021c6afe992d8650eccd4ee68082ad44fe674d008c9697a43f2fe925758d34021d1ab830fe1d773cbcd0105ca9524ed237383a1c4e8414d010956811e7b8781ce2f34042caa2135821c74cfd4d0106bddf20394e2f4a6243f303830e68045555773cbcd0085ca968435330d5ae1c723274d010966b9f31d87666a773404156a98995e3b30ebba12e68083a5449d3543809a269a02198d0fc86a5bf38392ba1c4e841cd0106aa956bba4a97cf340218eadf929997f0ebad0be68083357af39b23615b282e4ab3aa6e487255f0f340828ea1f31d21cdfb074d010dba34802e2e01485a7af24ab25d59994fdcd01065acafc978781c18734042aaa1697c87e10f8607ee68084f161769fab07c636875d739d34062c5ad3949491ce7e8713a1053404255b340cd21dd9f8bc38e4ca39a031b7469005c6c570b4e1dbaf6943bcbe909a0300c67b707117016478565550604723274d008dd647e032ce8e22b4ad39c4aa1d6d5a8c3ae66379a041995014baa4c521f81221c957c3cd010a3a8a04dcecac38b094087c303f73406278a1f42e61f0512943aee84b9a031271b8805d2cba97dcb2f46b564a97cf340418eada98adcef3402386a04e6361d773cbcd0105caec985b56295356ac22d7a21c323054389f72e9a051a2d2e06bf0f160e3a680836daccdc7398d9c8236e88436d5e2dc69c4dd7bf81d99c7f92d08e25fd39741da680431b6fd2bb9e5a680451b428242b2e958ca391c3c0e0c39a0315557f49251b75604548aac49afe21c50f474d020e16cc356b871c8c9d340437411d00cb38f523e937ec1f340223aa14124a36eac42b2e9593a1b043dd7def8781c187340a2aab348c5e1d770fb4d010dd04740326e1e08e246cd5943aeb9ce9a02162d0dfd570e55a5b21cdfdd7cd018dd0474032d61274d50f01750a1c04d134d0186dabc5b8d389baf7f01e6399443bc3aa4b0f9a020d9c82005d8cdd7bfa1e76ffccd010 (by decide +kernel)
  have h239 : p239.ok := Posn.run good155 20 0x8de5ef20291556547f9084ed9be056054ef50ef2fa42680c64742422b2aa8a3f89c3a04c40872f0ec1340611ba38383e680464d666db7c3b3353a9a021bae58806a9c7f9104edc340565ba4170ef2e3c2680c68744424b1d9559c533cc3c56dc39a031a35060d7b0e8f90b61d997cd4d018dd72c40364e5e1def3402204cb5009e58ff21093b48512399a0116650b492af879a0114751d33f53402329afe9194c584439a01163513482104f87255f0f340428ea3a516a68046935538ddcd008dd72c4027c66fc9fe424238383e680464d42d20490c1d050e4aeb1a68083a34ef257c387e690871d33f53406329a2d9c5d582891ccd010b3297a4165593ea2b48753df213404163a1693390410e5ff2e2680861741f97bc39e5cc387665f3534062c9a739897a9f0f16110e680858d44fb97cd00893a145bae58a04cb50197584eb6b4d008dd70bc031ae1555643291c48fa4212f2fa4268046475773cb4d008a36ccd3778713ee5f340424e5816eb3c293a145bae58a049e540996add70bc0e5d69dcb333402274a3e9169a64d1d01484277379e2b607deb875d739f340613aaa9c6ea68044817027a91ec0583e1595541a9c101770ea9c6ea680860f6716b3c3aee1f79a020d955b4a526716b3c3bb74fb875dc3ef34061b2b12112a1c46c724397fcb89a031205c08070bc142f9668046eb3c2dd72c5bae1780eacc1211949da41f97bc389f72f9a0205d52949fe405b23cd00817aaa44bb9a010dc5665f353402375cb100d93969bba439efa0b878afbdf3406375c2f00d4d92a5f34d0088127940338e1556541b159c80a43e26843850be59a02156501892af879a01147513ee5d3402345a0290f8c6d0ebae73a680858b42421396fcbe66c88754897734041b8b00688a1c040b756cffe43aee7969a02146d014c94a7c875dc3ed340424daf2fa42680464747721213fcde6d1b8713f99f34040daa142f9668045594565552a44bb9a010dc509086a5155952cbad2878b088734042c6a0298adb873402346ae69a021c040b74ff28aacaa2b6e1cd008d1abafaf1568efd0f0e27f33e680c1b556cffe43aee7969a02146d39c9fe59602a43aa44bb9a020dc576f0050e1448e6680859952a5f34d0089c687e43527f913f99f34020daabae73a680440996a01b1704842d27f95e1def34020f2a5e09d268040b74ff227f33e68041b5664cc22b0d5d8c870a247334062cca49c68a1c726514d0108e6ace40520794e1f490e27420e68083555d6548c3aee7969a020dd7af8068dc2aab2a8ea1fab08dd21875d685f34061baf5f00b35844339cc455b225832b1b2dd6870a247334082ccb818d5a1de5c784d010d0e84252f20295d739d34022c5adf992f842ad267b5e1d538ddcd0183e2a54be79a010c7509cafe56683943aa4a5b9a020bc58adb873402346a1214bc87e5538ddcd0083e294dbea872f0ec1340411ba1397971e13402343b7581955853e844392af879a0314754bc8acaaa15e6070f28239a68081e35bf2a9c6ee68041f146e433c3aeb42f9a020cd51f22350e3a67ea680865342421f90b489f72e9a011a2d2f0ec1340211ba579159554b02b7a1d5252dcd0105e2b7e4957c34d0085c68dc867875d685f340419aa77913e1d99a9d4d010aa6ad9fde8741267734042049e56eb85e8132d4071b681ccc53402043c873fd80e6def45b95a8a6d7e71650ce64b4c5a6e58995e0f6a1b1e6eb2bc16cae (by decide +kernel)
  have h237 : p237.ok := Posn.branch v237 h238 h239
  have h236 : p236.ok := Posn.narrow good155 0x187493a6b0a4784d3c97e59a03 h237
  have good156 : cert.Good 156 := Posn.close good155 h236 (by decide +kernel)

  -- Block intersection size two using the sum of the two indicators.
  have good157 : cert.Good 157 := Book.addTree (fuel := 2) (tape := 0x10555a4ca9fba618de314c357316985e211d339d6f3a65918e84c314644986a48b130bc2b72673ab0e4cb509c098630045301379fe6e56d0ecdb293c4989d58573603ff266f08d6bcda5e3759b6dece530d8c91a618573d4c2f0a2a99ceaad532d429d2618c06b4c04e9ab9b95ca9336ca51e26275e7bcd8110959bc262873697e7866da88144c31868a9809c7ef372b7e566d94d164c4eb7439b0215c33784ae3e6d2fa16cdae873099cda4e132cd187a675c8af4ca5950c99c4fb193387463265539464c97fd8c996b0a2936c750526d9602a4db580289b639e5136caeda26d4f76a4cb580dc9b639fb936caf0726f0a6ea4cbc63d499c3a31d32a9ca3a64bfec74cb585169b63a82d36cb015a6dac0154db1cf2a9b6576d536a7bb5a65ac06f4db1cfde9b65783d3785375a65e31eb4ca70) good156 (by decide +kernel)

  -- The indicator of 31 now suffices. Exclude every image of this singleton.
  have good158 : cert.Good 158 := Book.addTree (fuel := 2) (tape := 0x83e70e9274caa734e992ffc9d32bc423a673ade74ce1cc9c9954db39325fe272657856e4ce7561c99c3a49d393d753a73337c74e2ffcce9c0b129d3906163a70ec3e74e4622ce9c444a1d38d6193a730e5f54caa6cea992fefd532bc28aa673aab54ce1d1ae9c9eb95d3999bbba717fe174e0588ae9c8309dd38761cba72311174e22246e9c6b0b5d39872d72727ab2e4e66689c9c5febb938160972720bf4e4e1d80dc9c8c37b93888787271abfae4e61d18c9954e519325ff63265787e64ce75b0c99c3a385393d730a73337814e2ffc429c0b11853906140a70ec3a14e4622429c44490538d6170a730e5b84e4f56709cccd16138bfd7c2702c1384e417eb09c3b01e139186fc27110f184e357f709cc3a225393d704a73337294e2ffb929c0b10253906114a70ec3494e4621929c4447a538d6144a730e8c74caa728e992ffb1d32bc3f3a673ad874ce1d1869c9eb90d3999bb1a717fe034e0588869c83098d38761c1a72311034e2224469c6b0b0d39872d22727ab244e6668889c5feb9138160922720bf444e1d80c89c8c37913888782271abfa44e61d0fe9c9eb7fd3999b8fa717fdbf4e0587fe9c83087d387619fa72310bf4e2223be9c6b09fd39874452727ae0a4e666e549c5ff72938162052720c22a4e1d86949c8c432938888f5271ac28a4e3e8) good157 (by decide +kernel)
  have good159 : cert.Good 159 := Book.addList (c := 252) (a := 0xc3a49f3b86abb67551245ce9788299d5ce60f3a03769a770d29cceaa1ed79d2f04eb3ab9b54e7405b234ee178239d9db7833b971a7e74071a34e85020d9d81add73a3aeeea762b73bce8a1e8e9d79c0a13b8692167550f11ce9781c19d5cd93f3a399a9a770bbb7cecedb0d9dcb8bd73a02521a74280accec0d6379d1d28b53b15b70e744fb974ebcb8f09d542f773a5ded66757331bce809a269d78bf4b3a25da0e7474cfd4e8e0e0f9d13f99d3af2fa42770a478ced349cf9d1d841d3b5f856e74512714ebce6a49d9411cf3abc3bda74bfe5c4eaa71ba9dc3544b3aa88f0e74bc3b0ceae723f9d13440d3b860abe7677326cee5d12b9d4aae4d3a1448e6760738bceb32f9a9d8b08873abae73a74bd3c84ee17c5b9d9dbff33b972b5e752ae634e850be59d81c1873accd4ea762bef7ceaebf6e9d2f5a613aa7be4674df837ce8e4bee9d411b373a27588a75e4bf24e92af879d5dcf2d3a5f5562755252d4ee181fb9d9dcb333b9741de752a5f34e8511859d81ccc73acca7ea762c1c7ceaeb42e9d2f43e13aa7eb4674dfdd7ce8e464e9d4131b73a27420a75e49224e92c0679d5dc3ed3a5f3ee2755225d4ea9f5319d37ec1f3a39328a750499dce89d6d69d7931313a4aeb1e75774254e97d60c9d54961d3af0f19e75787df4e97fd809d54e5053b874612770e8c2ceaa72839d2ffb033abc3efe75e1e334eaa4b0f9d2fac1b3abba12e7495d634ebc98999d13adaf3a824cea7472651ce9bf60e9d53ea613aa912ee74be7dcceaee1f79d2580cd3af24916744e841cea098da9d1c8c9f3a6feeba754fd684e97a1f19d5d685f3b160e3a75994fdcec0e6629d0a23093a952f9e772e83b4ecee5989dc303f53aa9296e74beaacceaee7979d255f0d3af25f96744eb11cea08d9a9d1c97df3a6fc1ba754f7c84e97ad319d5d7edf3b15f7ba7599a9dcec0e0c29d0a17c93a95731e772e56b4ecedff89dc2f8b53a5e9e467575ce7cec584429d665f373b039c5a742891c4ea557279dcba2553b3b9932770c1574e89a2079d5ce47d3a5e1d8275511e14ee1aa249d54e3773a5ff2e6757877bceca08e69d79cd4b3a28938e76bf0ad4e8ec20f9da6939d3b8523c275e5f48ce89fccf9d1c1c1d3a3a67ee744bb414ebc5fa49d01344f3ab998da74bbdac4eaa17ba9d7971e33a27dcbe762b6e14e8e945b9d81ac6d3a1405627404a43cee5c5ea9d9db6193b85ddba7473353ceae6c9e9d2f03813aa8788a770d2424ebce0519d143d1f3b15b9da7475dddcec0d6ea9d0a04193a038d1e772e34f4ecedbc09dc2f0453a02d91e75736a94e9782749d543dad3b8694e27406ed3ceae73069d2f10513aa8922a770d5764ee1d24e9d) good158 (by decide +kernel)
  exact good159

/-- The last record has no hypotheses and excludes every valid column. -/
lemma impossible (s : Finset Col) (hs : Hard s) : False := by
  have h := good159 158 (by decide)
  have e : cert.key 158 = 0 ∧ cert.body 158 = universeBits ∧ cert.extra 158 = false := by
    decide +kernel
  rw [e.1,e.2.1,e.2.2] at h
  obtain ⟨c,hc⟩ := hs.ne
  obtain ⟨x,hx,rfl⟩ := encode c
  exact h s hs (by intro i _ z; simp at z) x hx (in_universe hx (hs.ok _ hc)) hc

end TenCheck

theorem OMA.solution : OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1.H1 :=
  TenCheck.finish TenCheck.impossible
