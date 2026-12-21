import OMAReductions.R_OeisA229232_conjecture_1_R1
import Mathlib

/-!
The two seeds are extended by cutting a pair of edges, reversing one
of the arcs and connecting the arcs through the next two labels.
Only the four new edges need testing. The already merged R3 provides
the splice, the small cases and the count of oriented representatives.
-/

namespace CutBase
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/62590853d78bad639509c9ec5ba9695567fc8ca1/reductions/OeisA229232.conjecture_1.R3.lean#L47-L252 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L44-L49 (via LTS Wiki)
theorem same_rot {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (len : a.length=n)
    (hi : i<n) (hj : j<n) (he : a.rotate i = a.rotate j) : i=j := by
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have eq := List.getElem_of_eq he (i := 0) h0
  simp only [List.getElem_rotate, zero_add, len, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  exact ha.getElem_inj_iff.mp eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L51-L54 (via LTS Wiki)
theorem incr {i n : ℕ} (h : i<n) : (1+i)%n = if 1+i=n then 0 else 1+i := by
  split
  next h' => rw [h',Nat.mod_self]
  next h' => apply Nat.mod_eq_of_lt; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L56-L68 (via LTS Wiki)
theorem opposite {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (hn : 3≤n) (len : a.length=n)
    (hi : i<n) (hj : j<n) : a.rotate i ≠ a.reverse.rotate j := by
  intro he
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have h1 : 1 < (a.rotate i).length := by simp [len]; omega
  have e0 := List.getElem_of_eq he (i := 0) h0
  have e1 := List.getElem_of_eq he (i := 1) h1
  simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, zero_add, len,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e0 e1
  have a0 := ha.getElem_inj_iff.mp e0
  have a1 := ha.getElem_inj_iff.mp e1
  simp only [incr hi, incr hj] at a0 a1
  split at a1 <;> split at a1 <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L70-L79 (via LTS Wiki)
theorem good_rotate (n : ℕ) (l : List ℕ) (j : ℕ)
    (h : (l.zip (l.rotate (n - 1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true) :
    ((l.rotate j).zip ((l.rotate j).rotate (n - 1))).all
      (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  have he : ((l.rotate j).zip ((l.rotate j).rotate (n-1))) = (l.zip (l.rotate (n-1))).rotate j := by
    change List.zipWith Prod.mk _ _ = (List.zipWith Prod.mk l (l.rotate (n-1))).rotate j
    rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate, Nat.add_comm j]
  rw [he, List.all_eq_true]
  intro x hx
  exact List.all_eq_true.mp h x ((List.rotate_perm _ j).mem_iff.mp hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L81-L121 (via LTS Wiki)
theorem positive {n : ℕ} (hn : 3≤n) (a : List ℕ)
    (ha : a.Perm ((List.range n).map (·+1)))
    (ga : (a.zip (a.rotate (n - 1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true)
    (gb : (a.reverse.zip (a.reverse.rotate (n - 1))).all
      (fun e => decide (e.1 * e.2 - 1).Prime) = true) : 0 < OeisA229232.a n := by
  let row (j : ℕ) := if j < n then a.rotate j else a.reverse.rotate (j - n)
  have hb := a.reverse_perm.trans ha
  have len : a.length = n := by simpa using ha.length_eq
  have hnd : a.Nodup := ha.nodup_iff.mpr (List.nodup_range.map (fun _ _ h => Nat.succ.inj h))
  classical
  let L := (((List.range n).map (·+1)).permutations').filter (fun p : List ℕ => (p.zip (p.rotate (n - 1))).all fun e => decide (e.1 * e.2 - 1).Prime)
  have hmem (j : Fin (2*n)) : row j ∈ L := by
    apply List.mem_filter.mpr
    simp only [row]
    split
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans ha),good_rotate n a _ ga⟩
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans hb),good_rotate n a.reverse _ gb⟩
  let f (j : Fin (2*n)) : { l // l ∈ L.toFinset } :=
    ⟨row j, List.mem_toFinset.mpr (hmem j)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he : row i = row j := congrArg Subtype.val hij
    simp only [row] at he
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp [hi,hj] at he
      exact same_rot hnd len hi hj he
    · rw [if_pos hi, if_neg hj] at he
      exact (opposite hnd hn len hi (by omega) he).elim
    · rw [if_neg hi, if_pos hj] at he
      exact (opposite hnd hn len hj (by omega) he.symm).elim
    · rw [if_neg hi,if_neg hj] at he
      have eq := same_rot (show a.reverse.Nodup by simpa using hnd) (by simpa using len) (by omega : i.val-n < n) (by omega : j.val-n < n) he
      omega
  have hsize := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hsize
  have hl : 2*n ≤ L.length := hsize.trans (List.toFinset_card_le L)
  unfold OeisA229232.a
  rw [if_neg (by omega)]
  change 0 < L.length / (2*n)
  exact Nat.div_pos hl (by omega)


lemma flipEdge {x y : ℕ} (h : (x*y-1).Prime) : (y*x-1).Prime := by
  rwa [Nat.mul_comm]

lemma rev {l : List ℕ} (h : l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) : l.reverse.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.reverse.getLast?, ∀ y ∈ l.reverse.head?, (x*y-1).Prime := by
  refine ⟨List.isChain_reverse.mpr (h.1.imp fun {_ _} e => flipEdge e), ?_⟩
  rw [List.getLast?_reverse, List.head?_reverse]
  exact fun x hx y hy => flipEdge (h.2 y hy x hx)

lemma zip_ok (l : List ℕ) (y : ℕ) (h : (y :: l).IsChain (fun x y : ℕ => (x*y-1).Prime)) :
    (l.zip (y :: l).dropLast).all (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  induction l generalizing y with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨yx, hx⟩ := List.isChain_cons_cons.mp h
    change (decide (x*y-1).Prime && (l.zip (x :: l).dropLast).all
      (fun e => decide (e.1 * e.2 - 1).Prime)) = true
    rw [ih x hx, decide_eq_true (flipEdge yx)]
    rfl

lemma check_cycle {n : ℕ} {l : List ℕ} (h : l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) (len : l.length = n) :
    (l.zip (l.rotate (n-1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  cases eq : l.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp eq]; rfl
  | some y =>
    have chain := List.isChain_cons.mpr (And.intro (h.2 y eq) h.1)
    have rot : l.rotate (n-1) = (y :: l).dropLast := by
      obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp eq
      rw [← len, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.rotate_append_length_eq]
      change [y] ++ t = ((y :: t) ++ [y]).dropLast
      rw [List.dropLast_concat]
      rfl
    rw [rot]
    exact zip_ok l y chain

lemma count {n : ℕ} {l : List ℕ} (hn : 3 ≤ n) (h : l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) : 0 < OeisA229232.a n := by
  have len : l.length = n := by simpa using h.1.length_eq
  exact positive hn l h.1 (check_cycle h.2 len) (check_cycle (rev h.2) (by simpa using len))

/-- Join two arcs after reversing the first. Only the four endpoint products change. -/
lemma join {n : ℕ} {a b : List ℕ} (h : (a ++ b).Perm ((List.range n).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) (fit : a ≠ [] ∧ b ≠ [] ∧
      ((n+1)*a.getLast?.getD 0-1).Prime ∧ ((n+1)*b.getLast?.getD 0-1).Prime ∧
      ((n+2)*a.head?.getD 0-1).Prime ∧ ((n+2)*b.head?.getD 0-1).Prime) :
    ((n+1) :: (a.reverse ++ (n+2) :: b)).Perm ((List.range (n+2)).map (·+1)) ∧
      ((n+1) :: (a.reverse ++ (n+2) :: b)).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ ((n+1) :: (a.reverse ++ (n+2) :: b)).getLast?, ∀ y ∈ ((n+1) :: (a.reverse ++ (n+2) :: b)).head?, (x*y-1).Prime := by
  obtain ⟨ha,hb,pa,pb,qa,qb⟩ := fit
  obtain ⟨ca,cb,_⟩ := List.isChain_append.mp h.2.1
  constructor
  · have step (k : ℕ) : ((k+1) :: (List.range k).map (·+1)).Perm
        ((List.range (k+1)).map (·+1)) := by
      rw [List.range_succ, List.map_append]
      exact List.perm_append_comm (l₁ := [k+1])
    apply List.Perm.trans (List.Perm.cons _ List.perm_middle)
    apply List.Perm.trans (List.Perm.swap _ _ _)
    refine List.Perm.trans ?_ (step (n+1))
    apply List.Perm.cons
    refine List.Perm.trans ?_ (step n)
    exact List.Perm.cons _ (((List.reverse_perm a).append_right b).trans h.1)
  · constructor
    · apply List.isChain_cons.mpr
      constructor
      · rw [List.head?_append_of_ne_nil _ (by simpa using ha : a.reverse ≠ []),
          List.head?_reverse]
        intro y hy
        change a.getLast? = some y at hy
        simpa [hy] using pa
      · refine List.isChain_append.mpr ⟨List.isChain_reverse.mpr
          (ca.imp fun {_ _} e => flipEdge e), List.isChain_cons.mpr ⟨?_,cb⟩, ?_⟩
        · intro y hy
          change b.head? = some y at hy
          simpa [hy] using qb
        · rw [List.getLast?_reverse]
          intro x hx y hy
          change a.head? = some x at hx
          change some (n+2) = some y at hy
          obtain rfl := Option.some.inj hy
          exact flipEdge (by simpa [hx] using qa)
    · rw [List.getLast?_cons_of_ne_nil (by simp)]
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hb]
      intro x hx y hy
      change b.getLast? = some x at hx
      change some (n+1) = some y at hy
      obtain rfl := Option.some.inj hy
      exact flipEdge (by simpa [hx] using pb)


lemma seeds (n : ℕ) (lo : 5 < n) (hi : n ≤ 15) (hne : n ≠ 13) :
    ∃ l : List ℕ, l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime := by
  have certify (k : ℕ) (l : List ℕ)
      (h : l.Perm ((List.range k).map (·+1)) ∧ l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
        (l.getLast?.getD 0 * l.head?.getD 0 - 1).Prime) :
      ∃ t : List ℕ, t.Perm ((List.range k).map (·+1)) ∧
      t.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ t.getLast?, ∀ y ∈ t.head?, (x*y-1).Prime := by
    refine ⟨l,h.1,h.2.1,?_⟩
    intro x hx y hy
    change l.getLast? = some x at hx
    change l.head? = some y at hy
    simpa only [hx,hy,Option.getD_some] using h.2.2
  have cases_n : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 14 ∨ n = 15 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certify 6 [1, 3, 2, 4, 5, 6] (by decide +kernel)
  · exact certify 7 [1, 3, 2, 7, 6, 5, 4] (by decide +kernel)
  · exact certify 8 [1, 3, 2, 7, 6, 5, 4, 8] (by decide +kernel)
  · exact certify 9 [1, 3, 8, 9, 2, 7, 6, 5, 4] (by decide +kernel)
  · exact certify 10 [1, 3, 8, 9, 10, 2, 7, 6, 5, 4] (by decide +kernel)
  · exact certify 11 [1, 3, 2, 7, 6, 5, 4, 11, 10, 9, 8] (by decide +kernel)
  · exact certify 12 [1, 3, 8, 9, 10, 11, 4, 5, 12, 7, 2, 6] (by decide +kernel)
  · exact certify 14 [1, 3, 14, 13, 8, 9, 10, 11, 4, 5, 6, 2, 7, 12] (by decide +kernel)
  · exact certify 15 [1, 3, 8, 13, 14, 7, 2, 9, 10, 11, 12, 5, 4, 15, 6] (by decide +kernel)
end CutBase

namespace CircleSteps
open CutBase

lemma swap_cycle {α : Type*} {R : α → α → Prop} (a b : List α)
    (c : (a++b).IsChain R ∧ ∀ x ∈ (a++b).getLast?, ∀ y ∈ (a++b).head?, R x y) :
    (b++a).IsChain R ∧ ∀ x ∈ (b++a).getLast?, ∀ y ∈ (b++a).head?, R x y := by
  by_cases ha : a = []
  · simpa [ha] using c
  by_cases hb : b = []
  · simpa [hb] using c
  rw [List.isChain_append,List.head?_append_of_ne_nil _ ha,
    List.getLast?_append_of_ne_nil _ hb] at c
  rw [List.isChain_append,List.head?_append_of_ne_nil _ hb,
    List.getLast?_append_of_ne_nil _ ha]
  exact ⟨⟨c.1.2.1,c.1.1,c.2⟩,c.1.2.2⟩

lemma fast {p q : ℕ} (h : p < q^2) :
    (if p ≤ q then decide p.Prime else p.gcd (Nat.factorial q) == 1) = true ↔ p.Prime := by
  by_cases lt : p ≤ q
  · simp [lt]
  rw [if_neg lt,beq_iff_eq]
  change p.Coprime (Nat.factorial q) ↔ _
  rw [Nat.coprime_factorial_iff (by
    have : 0 < q := by by_contra! u; simp [show q = 0 by omega] at h
    omega : p ≠ 1)]
  constructor
  · intro he
    by_contra np
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) np
    exact h.not_ge ((Nat.pow_le_pow_left he.le 2).trans hm)
  · intro hp
    rw [hp.minFac_eq];omega

section
variable (E : List ℕ → ℕ) (nil : E [] = 0) (step : ∀ x l, E (x::l) = x + 4096 * E l)
include nil step

lemma enc_append (a b : List ℕ) : E (a++b) = E a + 4096^a.length * E b := by
  induction a with
  | nil => simp [nil]
  | cons x xs ih =>
    simp only [List.cons_append,step,ih,List.length_cons,pow_succ]
    ring

lemma enc_lt {a : List ℕ} (h : ∀ x ∈ a, x < 4096) : E a < 4096 ^ a.length := by
  induction a with
  | nil => simp [nil]
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    rw [step,List.length_cons,pow_succ]
    have := ih h.2
    omega

lemma enc_split (a b : List ℕ) (h : ∀ x ∈ a++b, x < 4096) :
    E (a++b) % 4096^a.length = E a ∧ E (a++b) / 4096^a.length = E b := by
  have lt := enc_lt E nil step (a := a) (fun p hp => h p (List.mem_append_left _ hp))
  rw [enc_append E nil step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
  exact ⟨rfl,rfl⟩

lemma enc_head {a : List ℕ} (h : ∀ x ∈ a, x < 4096) :
    E a % 4096 = a.head?.getD 0 := by
  cases a with
  | nil => simp [nil]
  | cons x xs =>
    rw [step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h x (by simp))]
    rfl

lemma enc_rot {l : List ℕ} {n i : ℕ} (len : l.length = n)
    (hi : i < n) (h : ∀ x ∈ l, x < 4096) :
    E l / 4096^i + E l % 4096^i * 4096^(n-i) = E (l.rotate i) ∧
    E l.reverse / 4096^(n-i) + E l.reverse % 4096^(n-i) * 4096^i =
      E (l.rotate i).reverse := by
  let a := l.take i
  let b := l.drop i
  have hl : a ++ b = l := List.take_append_drop i l
  have la : a.length = i := List.length_take_of_le (by omega)
  have lb : b.length = n-i := by simp [b,len]
  have lr : l.rotate i = b ++ a := List.rotate_eq_drop_append_take (by omega)
  have ab := enc_split E nil step a b (by rwa [hl])
  have ba := enc_split E nil step b.reverse a.reverse (by
    rw [← List.reverse_append,hl]
    simpa using h)
  rw [la,hl] at ab
  rw [List.length_reverse,lb,← List.reverse_append,hl] at ba
  rw [lr,List.reverse_append,ab.1,ab.2,ba.1,ba.2,enc_append E nil step,
    enc_append E nil step,List.length_reverse,la,lb]
  constructor <;> ring

lemma enc_split_at {l : List ℕ} {n j : ℕ} (len : l.length = n)
    (hj : j < n) (h : ∀ x ∈ l, x < 4096) :
    E l % 4096^j = E (l.take j) ∧ E l / 4096^j = E (l.drop j) ∧
    E l.reverse % 4096^(n-j) = E (l.drop j).reverse ∧
    E l.reverse / 4096^(n-j) = E (l.take j).reverse := by
  have ab := enc_split E nil step (l.take j) (l.drop j) (by simpa using h)
  have ba := enc_split E nil step (l.drop j).reverse (l.take j).reverse (by
    rw [← List.reverse_append,List.take_append_drop]
    simpa using h)
  rw [List.length_take_of_le (by omega),List.take_append_drop] at ab
  rw [List.length_reverse,List.length_drop,len,← List.reverse_append,List.take_append_drop] at ba
  exact ⟨ab.1,ab.2,ba⟩
end

lemma rotate_cycle {n : ℕ} {l : List ℕ} (i : ℕ) (r : Bool)
    (h : l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) :
    let u := (if r then l.reverse else l).rotate i
    u.Perm ((List.range n).map (·+1)) ∧
      u.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ u.getLast?, ∀ y ∈ u.head?, (x*y-1).Prime := by
  let v := if r then l.reverse else l
  have vp : v.Perm l := by unfold v;split;exact List.reverse_perm _;exact .refl _
  have vc : v.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ v.getLast?, ∀ y ∈ v.head?, (x*y-1).Prime := by
    unfold v;split
    · exact CutBase.rev h.2
    exact h.2
  refine ⟨((List.rotate_perm v i).trans vp).trans h.1,?_⟩
  rw [List.rotate_eq_drop_append_take_mod]
  exact swap_cycle _ _ (by simpa [v] using vc)

/- A move d indicates reversal by its low bit. The next 12 bits give
the rotation, the remaining digits give the cut index. We keep the cycle
and its reverse as base-4096 numbers and check only four fresh edges
at each step. One trace per parity witnesses every intermediate size. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
lemma initial (m : ℕ) (hm : 14 ≤ m) (hi : m ≤ 509) :
    ∃ a b : List ℕ, ((a ++ b).Perm ((List.range m).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) ∧
      a ≠ [] ∧ b ≠ [] ∧
      ((m+1)*a.getLast?.getD 0-1).Prime ∧ ((m+1)*b.getLast?.getD 0-1).Prime ∧
      ((m+2)*a.head?.getD 0-1).Prime ∧ ((m+2)*b.head?.getD 0-1).Prime := by
  let E := fun l : List ℕ => l.foldr (fun a b => a+4096*b) 0
  have e0 : E [] = 0 := rfl
  have es (x l) : E (x::l) = x + 4096 * E l := rfl
  let ok := fun p : ℕ => decide (p < 4096^2) &&
    (if p ≤ 4096 then (if p ≤ 65 then decide p.Prime else p.gcd (Nat.factorial 65) == 1)
     else p.gcd (Nat.factorial 4096) == 1)
  have po {p} (h : ok p = true) : Nat.Prime p := by
    obtain ⟨lt,pr⟩ := Bool.and_eq_true_iff.mp h
    by_cases sm : p ≤ 4096
    · rw [if_pos sm] at pr
      exact (fast (q:=65) (by omega : p < 65^2)).mp pr
    apply (fast (q:=4096) (of_decide_eq_true lt : p < 4096^2)).mp
    simpa only [if_neg sm] using pr
  let shift := fun z i j : ℕ => z / 4096^i + z % 4096^i * 4096^j
  let verify := fun s : List (Bool × ℕ × ℕ) =>
    s.foldr (fun d (rest : ℕ → ℕ → ℕ → Bool) n x y =>
      let i := d.2.1
      let j := d.2.2
      let u := shift (if d.1 then y else x) i (n-i)
      let v := shift (if d.1 then x else y) (n-i) i
      let a := u % 4096^j
      let b := u / 4096^j
      let ar := v / 4096^(n-j)
      let br := v % 4096^(n-j)
      (decide (n ≤ 509 ∧ i < n ∧ 0 < j ∧ j < n) &&
        ok ((n+1)*(ar%4096)-1) && ok ((n+1)*(br%4096)-1) &&
        ok ((n+2)*(a%4096)-1) && ok ((n+2)*(b%4096)-1)) &&
        rest (n+2) ((n+1)+4096*(ar+4096^j*((n+2)+4096*b)))
          (br+4096^(n-j)*((n+2)+4096*(a+4096^j*(n+1)))))
      (fun _ _ _ => true)
  let win := fun n (l : List ℕ) =>
    l.Perm ((List.range n).map (·+1)) ∧
    l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
    ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime
  suffices go : ∀ (s : List (Bool × ℕ × ℕ)) (n : ℕ) (l : List ℕ), win n l →
      verify s n (E l) (E l.reverse) = true → n ≤ m → m < n+2*s.length → n%2=m%2 →
      ∃ a b : List ℕ, win m (a++b) ∧ a ≠ [] ∧ b ≠ [] ∧
      ((m+1)*a.getLast?.getD 0-1).Prime ∧ ((m+1)*b.getLast?.getD 0-1).Prime ∧
      ((m+2)*a.head?.getD 0-1).Prime ∧ ((m+2)*b.head?.getD 0-1).Prime from by
    by_cases h : m%2 = 0
    · let seed := [1,12,5,4,11,10,3,2,9,8,13,14,7,6]
      let moves : List (Bool × ℕ × ℕ) := ([32783,32772,49168,81923,81932,81928,49160,49183,163847,114715,147456,32791,49192,16424,81963,
          163868,65568,65599,147472,327703,32820,32791,147460,131083,213004,65563,32835,147480,327712,458775,
          131148,262180,81944,65624,163896,213079,49160,131160,32895,229455,393259,49232,426007,458800,671752,
          82016,213071,557132,196667,49160,163927,262295,213095,786456,327816,606256,245803,245815,65767,327760,
          704519,147464,16551,1015819,65784,65647,98332,442440,16635,295052,278724,114891,1032228,475240,1032228,
          245880,409623,98591,262176,49423,622620,409768,311392,409675,180408,704640,147472,786476,16628,1130572,
          573507,16419,622644,278712,819279,16595,377084,458788,213175,229719,557307,245824,1048687,606451,573456,
          393432,884903,229595,622863,229667,688272,377115,524375,65907,475363,49272,49383,376859,508147,196731,
          262351,360456,753983,458856,1130695,1474584,213020,1818663,1294483,131488,688507,1048688,917592,622960,1949771,
          1556612,770272,65648,508231,114691,704783,753896,1261723,1343676,1900607,688395,262667,1409212,852076,901143,
          1097875,606628,229876,999687,2015252,245871,65823,573472,32816,262552,147612,1998856,1540388,1245348,475187,
          458904,327735,180368,360712,376951,655763,246384,1556600,884800,589944,327812,360692,278860,33248,1917199,
          33419,295168,966940,180783,999608,655848,1146927,459279,1966295,1605651,966716,442655,557447,1884316,1572867,
          1179940,410083,1228947,426647,1802283,1605704,1196367,721275,410236,1212696,2834495,1818851,327808,1720699,1016139,
          2457755,2359467,1737044,655744,180411,1098003,950444,2064663,115319,1180108,1212947,606736,1097796,1032488,786792,
          1687640,475327,443015,1277975,1180140,409907,1523715,82615,2031939,2572507,328319,1622403,2752620,1540308,2261019,
          262243,1082071,1049115,1146980,639635,360580,1294735,1245543] : List ℕ).map
        (fun d => (d % 2 == 1, d / 2 % 4096, d / 8192))
      have count : moves.length = 248 := by rfl
      have checked : verify moves 14 (E seed) (E seed.reverse) = true := by
        unfold verify moves E seed shift ok
        decide +kernel
      have seedgood : seed.Perm ((List.range 14).map (·+1)) ∧
          seed.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
          (seed.getLast?.getD 0 * seed.head?.getD 0 - 1).Prime := by
        unfold seed
        decide +kernel
      have seedwin : win 14 seed := by
        refine ⟨seedgood.1,seedgood.2.1,?_⟩
        intro x hx y hy
        change seed.getLast? = some x at hx
        change seed.head? = some y at hy
        simpa only [hx,hy,Option.getD_some] using seedgood.2.2
      exact go moves 14 seed seedwin checked (by omega) (by rw [count];omega) (by omega)
    · let seed := [1,6,5,4,15,10,11,12,9,2,7,14,13,8,3]
      let moves : List (Bool × ℕ × ℕ) := ([16407,49159,16405,49176,81942,32809,49178,32804,172040,73748,32814,32802,262148,213000,32804,
          41003,229382,213009,262164,131121,98340,122903,245810,49152,41003,49219,49159,270399,188456,32843,
          32779,385047,81979,237643,49222,483352,311358,245828,163950,467000,32830,401415,466968,450591,278535,
          262224,106584,65578,229529,16529,524304,729107,16520,163959,647235,32997,49324,294978,245852,811035,
          180322,278688,483479,344222,368659,82066,417883,581724,729131,278615,131310,958487,114788,336027,884763,
          475337,663588,589886,647340,901222,262324,860216,712836,549019,196834,483383,114994,114739,164098,1146945,
          393232,1114156,1335332,909340,1056783,540791,909364,868398,491801,377122,82204,622827,884751,417988,311398,
          376976,1089716,1056836,1417327,442563,270643,65568,360527,450583,868531,205064,409954,688370,491877,344207,
          229467,745584,803038,115061,196869,573600,32979,2039827,164023,1302592,786770,827472,1540150,1294344,311532,
          98407,1204380,819248,802875,1335327,1171456,65591,524431,2056283,114855,16520,1024120,147726,82384,835834,
          66014,1310957,2465827,606541,213237,1523792,262681,2121804,16642,819345,1892419,1196413,786885,1302787,524602,
          532563,450648,926159,1826856,16575,1614127,524634,1794152,33307,442435,2678843,573905,1573165,1294373,917728,
          1384708,1163542,1917016,278576,246253,1540457,1114541,147544,958820,1196367,680315,2146331,1761315,524599,246158,
          1524089,2597032,262893,557633,770602,2089072,1171488,1204352,1933479,721100,1229170,2130176,1573273,2416848,2031919,
          1630231,491826,1442201,1065244,2662519,1819038,852393,2105367,1081842,311408,311604,614600,319616,114728,32914,
          82356,49444,32922,934036,573444,360540,442672,507912,16448,65572,229544,65646,868420,589836,147456,
          1605720,114788,409724,147496,606224,491592,131088,393312] : List ℕ).map
        (fun d => (d % 2 == 1, d / 2 % 4096, d / 8192))
      have count : moves.length = 248 := by rfl
      have checked : verify moves 15 (E seed) (E seed.reverse) = true := by
        unfold verify moves E seed shift ok
        decide +kernel
      have seedgood : seed.Perm ((List.range 15).map (·+1)) ∧
          seed.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
          (seed.getLast?.getD 0 * seed.head?.getD 0 - 1).Prime := by
        unfold seed
        decide +kernel
      have seedwin : win 15 seed := by
        refine ⟨seedgood.1,seedgood.2.1,?_⟩
        intro x hx y hy
        change seed.getLast? = some x at hx
        change seed.head? = some y at hy
        simpa only [hx,hy,Option.getD_some] using seedgood.2.2
      exact go moves 15 seed seedwin checked (by omega) (by rw [count];omega) (by omega)
  intro s
  induction s with
  | nil => intro n l _ _ lo hi';simp at hi';omega
  | cons d s ih =>
    obtain ⟨r,i,j⟩ := d
    intro n l hl valid lo upper even
    rw [List.length_cons] at upper
    let v := if r then l.reverse else l
    let u := v.rotate i
    have w : win n u := rotate_cycle i r hl
    have vl : v.length = n := by
      have := hl.1.length_eq
      simp at this
      unfold v;split <;> simp [this]
    have ul : u.length = n := by simp [u,vl]
    change (_ && verify s _ _ _) = true at valid
    simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨sm,ib,jp,jb⟩,pa⟩,pb⟩,qa⟩,qb⟩,rest⟩ := valid
    have vu : ∀ x ∈ u, x < 4096 := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (w.1.mem_iff.mp hx)
      have := List.mem_range.mp ht
      omega
    have vv : ∀ x ∈ v, x < 4096 := fun x hx =>
      vu x ((List.rotate_perm v i).mem_iff.mpr hx)
    have rot1 : shift (if r then E l.reverse else E l) i (n-i) = E u := by
      rw [show (if r then E l.reverse else E l) = E v by unfold v;split <;> rfl]
      exact (enc_rot E e0 es vl ib vv).1
    have rot2 : shift (if r then E l else E l.reverse) (n-i) i = E u.reverse := by
      rw [show (if r then E l else E l.reverse) = E v.reverse by cases r <;> simp [v]]
      exact (enc_rot E e0 es vl ib vv).2
    obtain ⟨fm,fd,rm,rd⟩ := enc_split_at E e0 es ul jb vu
    simp only [rot1,rot2,fm,fd,rm,rd] at pa pb qa qb rest
    let a := u.take j
    let b := u.drop j
    have ab : a++b = u := List.take_append_drop j u
    have al : a.length = j := List.length_take_of_le (by omega)
    have bl : b.length = n-j := by simp [b,ul]
    have va : ∀ x ∈ a, x < 4096 := fun x hx =>
      vu x (ab ▸ List.mem_append_left b hx)
    have vb : ∀ x ∈ b, x < 4096 := fun x hx =>
      vu x (ab ▸ List.mem_append_right a hx)
    have ra : ∀ x ∈ a.reverse, x < 4096 := by simpa using va
    have rb : ∀ x ∈ b.reverse, x < 4096 := by simpa using vb
    rw [enc_head E e0 es ra,List.head?_reverse] at pa
    rw [enc_head E e0 es rb,List.head?_reverse] at pb
    rw [enc_head E e0 es va] at qa
    rw [enc_head E e0 es vb] at qb
    have neA : a ≠ [] := by intro e;rw [e,List.length_nil] at al;omega
    have neB : b ≠ [] := by intro e;rw [e,List.length_nil] at bl;omega
    have old : win n (a++b) := ab.symm ▸ w
    by_cases eq : n = m
    · rw [← eq]; exact ⟨a,b,old,neA,neB,po pa,po pb,po qa,po qb⟩
    have next := CutBase.join (n := n) (a := a) (b := b)
      old ⟨neA,neB,po pa,po pb,po qa,po qb⟩
    refine ih _ _ next ?_ (by omega) (by omega) (by omega)
    have revEq : ((n+1)::(a.reverse ++ (n+2)::b)).reverse =
        b.reverse ++ (n+2)::(a ++ [n+1]) := by simp [List.reverse_append]
    rw [revEq,es,enc_append E e0 es,List.length_reverse,al,es,
      enc_append E e0 es,List.length_reverse,bl,es,enc_append E e0 es,al,es,e0,
      mul_zero,add_zero]
    exact rest

theorem positive_range (n : ℕ) (lo : 5 < n) (exc : n ≠ 13) (hi : n ≤ 511) :
    OeisA229232.a n > 0 := by
  by_cases small : n ≤ 15
  · obtain ⟨l,h⟩ := seeds n lo small exc
    exact count (by omega) h
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  obtain ⟨a,b,h,f⟩ := initial m (by omega) (by omega)
  exact count (by omega) (CutBase.join h f)

end CircleSteps

theorem OMA.solution : OMA.R_OeisA229232_conjecture_1_R1.H1 := by
  intro n lo hi e
  exact CircleSteps.positive_range n lo e (by omega)
