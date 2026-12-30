import FormalConjectures.OEIS.«231830»
import Mathlib

-- Reduction OeisA231830.conjecture.R3 of Sequence designed to show there are infinitely many primes congruent to $1$ modulo $4$
-- Credit: @dchaplinsky
/-!
For t(0)=1 and t(j+1)=t(j)^3+t(j), one has a(n)=t(n)^2+1 for n>0.
Credit to @perturbedmuffin, note 545510, for suggesting the odd cubic
value set to bound the first hit. See also Brazelton, Harrington, Litman
and Wong, arXiv:2103.09119, for the classical cubic image formula.
Here the conic count is proved directly, with an additional correction
for two-cycles. A separate finite certificate uses meetings of two
iterates to exclude square divisors for all p up to 100000 at any index.

Over ZMod (p^2) the last step can be inverted via v^3-v+1=0.
The two remaining orbit avoidance statements distinguish the simple
unique root case from complete splitting modulo p, by discriminant -23.
-/

namespace OMA.R_OeisA231830_conjecture_R3

open Finset
open scoped Classical
open OeisA231830 (a)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/OeisA231830.conjecture.R1.lean#L79-L91 (via LTS Wiki)
private theorem term_eq_square_add_one (n : ℕ) : ∃ x : ℕ, a n = (2 * x) ^ 2 + 1 := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      refine ⟨x * a (n + 1), ?_⟩
      change (a (n + 1) - 1) * a (n + 1) ^ 2 + 1 = _
      have hsub : a (n + 1) - 1 = (2 * x) ^ 2 := by rw [hx]; omega
      rw [hsub]
      ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/OeisA231830.conjecture.R1.lean#L93-L107 (via LTS Wiki)
private theorem prime_divisor_mod_four {n p : ℕ} (hp : p.Prime) (hd : p ∣ a n) : p % 4 = 1 := by
  obtain ⟨x, hx⟩ := term_eq_square_add_one n
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [hx, mul_pow] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (a n) p).mpr hd
  rw [hx] at hz
  push_cast at hz
  have hsq : (2 * (x : ZMod p)) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  omega
theorem conic_lower {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (r : ZMod p) (hr : r^2 = -1) :
    p - 1 ≤ ((univ : Finset (ZMod p × ZMod p)).filter
      (fun z => z.1 ^ 2 + z.1*z.2 + z.2 ^ 2 = -1)).card := by
  have two : (2 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have nr : r ≠ 0 := by
    intro e
    simp [e] at hr
  let D (t : ZMod p) := 1 + t + t^2
  let B := univ.filter (fun t => D t = 0)
  let G := univ.filter (fun t => D t ≠ 0)
  have size : B.card + G.card = p := by
    simpa only [B, G, Ne, card_univ, ZMod.card] using
      card_filter_add_card_filter_not (s := univ) (fun t => D t = 0)
  have bad : B.card ≤ 2 := by
    rcases B.eq_empty_or_nonempty with h | ⟨s, hs⟩
    · simp [h]
    have sub : B ⊆ {s, -1-s} := by
      intro t ht
      have prod : (t-s) * (1+t+s) = 0 := by
        calc
          _ = D t - D s := by unfold D; ring
          _ = 0 := by rw [(mem_filter.mp ht).2, (mem_filter.mp hs).2, sub_zero]
      rcases mul_eq_zero.mp prod with h | h
      · exact mem_insert.mpr (.inl (sub_eq_zero.mp h))
      · have ht' : t = -1-s := by linear_combination h
        simp [ht']
    exact (card_le_card sub).trans card_le_two
  let x (t : ZMod p) := -r*(1+2*t) / D t
  let f (t : ZMod p) := (x t, r + t * x t)
  have root (t : ZMod p) (ht : t ∈ G) : D t * x t = -r*(1+2*t) :=
    mul_div_cancel₀ _ (mem_filter.mp ht).2
  have inj : Set.InjOn f (↑G : Set (ZMod p)) := by
    intro t ht u hu e
    obtain ⟨e₁,e₂⟩ : x t = x u ∧ r + t * x t = r + u * x u := Prod.mk.inj e
    by_cases hz : x t = 0
    · have h₁ := root t ht
      have h₂ := root u hu
      rw [hz, mul_zero] at h₁
      rw [← e₁, hz, mul_zero] at h₂
      exact mul_left_cancel₀ two (add_left_cancel
        (mul_left_cancel₀ (neg_ne_zero.mpr nr) (h₁.symm.trans h₂)))
    · rw [← e₁] at e₂
      exact mul_right_cancel₀ hz (add_left_cancel e₂)
  have extra : (0,-r) ∉ G.image f := by
    intro h
    obtain ⟨t, _, e⟩ := mem_image.mp h
    obtain ⟨e₁,e₂⟩ : x t = 0 ∧ r + t * x t = -r := Prod.mk.inj e
    rw [e₁, mul_zero, add_zero] at e₂
    exact mul_ne_zero two nr (by rw [two_mul, add_eq_zero_iff_eq_neg]; exact e₂)
  calc
    p - 1 ≤ (insert (0,-r) (G.image f)).card := by
      rw [card_insert_of_notMem extra, card_image_of_injOn inj]
      omega
    _ ≤ _ := by
      apply card_le_card
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · simp [hr]
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      dsimp only [f]
      calc
        _ = r^2 + x t * (D t*x t+r*(1+2*t)) := by unfold D; ring
        _ = -1 := by rw [hr, root t ht]; ring

/-- In a fiber with a chosen root a, every conic pair is a cyclic pair
from a triple (a,t,−a−t) with t a different root in the same fiber. -/
theorem conic_upper {p : ℕ} [Fact p.Prime] :
    ((univ : Finset (ZMod p × ZMod p)).filter
      (fun z => z.1 ^ 2 + z.1*z.2 + z.2 ^ 2 = -1)).card +
    3 * ((univ : Finset (ZMod p)).image (fun x => x^3+x)).card ≤ 3*p := by
  let g (x : ZMod p) := x^3+x
  let Y := univ.image g
  let C := (univ : Finset (ZMod p × ZMod p)).filter
    (fun z => z.1^2 + z.1*z.2 + z.2^2 = -1)
  have fiber (y : ZMod p) (hy : y ∈ Y) :
      (C.filter (fun z => g z.1 = y)).card + 3 ≤
        3 * (univ.filter (fun x => g x = y)).card := by
    obtain ⟨a,_,ha⟩ := mem_image.mp hy
    let F := univ.filter (fun x => g x = y)
    have af : a ∈ F := mem_filter.mpr ⟨mem_univ _,ha⟩
    let pairs (t : ZMod p) : Finset (ZMod p × ZMod p) :=
      {(a,t), (t,-a-t), (-a-t,a)}
    have cover : C.filter (fun z => g z.1 = y) ⊆ (F.erase a).biUnion pairs := by
      rintro ⟨x,z⟩ h
      obtain ⟨hC,hx⟩ := mem_filter.mp h
      have con : x^2+x*z+z^2 = -1 := (mem_filter.mp hC).2
      change g x = y at hx
      let w := -x-z
      have hz : g z = y := by
        unfold g at hx ⊢
        linear_combination hx + (z-x)*con
      have hw : g w = y := by
        unfold g at hx ⊢
        unfold w
        linear_combination hx + (-x-z-x)*con
      -- The roots x,z,w exhaust the cubic, including multiplicities.
      have root : x = a ∨ z = a ∨ w = a := by
        have fac : (x-a)*(z-a)*(w-a) = 0 := by
          unfold g at hx ha
          unfold w
          linear_combination hx - ha + (a-x)*con
        simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using fac
      have distinct : ¬ (x = a ∧ z = a ∧ w = a) := by
        rintro ⟨h₁,h₂,h₃⟩
        unfold w at h₃
        rw [h₁,h₂] at h₃ con
        exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination con + a*h₃)
      have rot : (x = a ∧ z ≠ a) ∨ (z = a ∧ w ≠ a) ∨ (w = a ∧ x ≠ a) := by
        tauto
      apply mem_biUnion.mpr
      rcases rot with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · refine ⟨z, mem_erase.mpr ⟨h₂,mem_filter.mpr ⟨mem_univ _,hz⟩⟩, ?_⟩
        simp [pairs, h₁]
      · refine ⟨w, mem_erase.mpr ⟨h₂,mem_filter.mpr ⟨mem_univ _,hw⟩⟩, ?_⟩
        have eq : x = -a-w := by unfold w; rw [h₁]; ring
        exact mem_insert_of_mem (mem_insert_of_mem
          (mem_singleton.mpr (Prod.ext eq h₁)))
      · refine ⟨x, mem_erase.mpr ⟨h₂,mem_filter.mpr ⟨mem_univ _,hx⟩⟩, ?_⟩
        have eq : z = -a-x := by rw [← h₁]; unfold w; ring
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Prod.ext rfl eq)))
    have bound := (card_le_card cover).trans
      (card_biUnion_le_card_mul (F.erase a) pairs 3 (fun _ _ => card_le_three))
    rw [card_erase_of_mem af] at bound
    have := card_pos.mpr (show F.Nonempty from ⟨a,af⟩)
    change _ ≤ 3 * F.card
    omega
  have hc : C.card = ∑ y ∈ Y, (C.filter (fun z => g z.1 = y)).card :=
    card_eq_sum_card_fiberwise (s := C) (t := Y) (f := fun z : ZMod p × ZMod p => g z.1)
      (fun _ _ => mem_image_of_mem g (mem_univ _))
  have hu : p = ∑ y ∈ Y, (univ.filter (fun x => g x = y)).card := by
    simpa only [card_univ, ZMod.card] using card_eq_sum_card_image g univ
  have total := sum_le_sum fiber
  rw [sum_add_distrib, ← hc, sum_const, smul_eq_mul, mul_comm Y.card,
    ← mul_sum, ← hu] at total
  exact total

theorem cycle_count {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (h4 : p % 4 = 1) :
    (if p % 8 = 1 then 2 else 0) + (if p % 3 = 1 then 4 else 0) ≤
      ((univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ (x^3+x)^3+(x^3+x) = x)).card := by
  have two : (2 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have three : (3 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp nd
  let A := univ.filter (fun x : ZMod p => x^2 = -2)
  let B := univ.filter (fun x : ZMod p => x^4 + x^2 + 1 = 0)
  have pair (x : ZMod p) (hx : x ≠ 0) : ({x,-x} : Finset (ZMod p)).card = 2 := by
    have ne : x ≠ -x := fun e => mul_ne_zero two hx (by
      rw [two_mul, add_eq_zero_iff_eq_neg]; exact e)
    simp [ne]
  have sq (x y : ZMod p) (hy : y ∈ ({x,-x} : Finset (ZMod p))) : y^2 = x^2 := by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> ring
  have sizeA : (if p % 8 = 1 then 2 else 0) ≤ A.card := by
    split
    · rename_i h
      have pn : p ≠ 2 := fun e => by subst p; exact absurd h4 (by decide)
      obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff pn).mpr (.inl h)
      have hr' : r^2 = -2 := by rw [pow_two, ← hr]
      have nr : r ≠ 0 := by
        intro e
        rw [e, zero_pow (by decide)] at hr'
        exact neg_ne_zero.mpr two hr'.symm
      rw [← pair r nr]
      exact card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _, (sq r y hy).trans hr'⟩)
    · exact Nat.zero_le _
  have sizeB : (if p % 3 = 1 then 4 else 0) ≤ B.card := by
    split
    · rename_i h
      have dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 dvd
      let w : ZMod p := u
      have prim : IsPrimitiveRoot w 3 :=
        IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)
      have nz : w ≠ 0 := prim.ne_zero (by decide)
      have w4 : (w^2)^2 = w := by
        calc
          _ = w^3*w := by ring
          _ = w := by rw [prim.pow_eq_one, one_mul]
      have line : w^2+w+1 = 0 := by
        have g := prim.geom_sum_eq_zero (by decide)
        simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at g
        linear_combination g
      have disj : Disjoint ({w,-w} : Finset (ZMod p)) {w^2,-(w^2)} := by
        apply disjoint_left.mpr
        intro y hy hy'
        have e : w^2 = w := (sq w y hy).symm.trans ((sq (w^2) y hy').trans w4)
        exact prim.ne_one (by decide) (mul_left_cancel₀ nz (by rw [← pow_two, e, mul_one]))
      have sub : ({w,-w} : Finset (ZMod p)) ∪ {w^2,-(w^2)} ⊆ B := by
        intro y hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [show y^4 = (y^2)^2 by ring]
        rcases mem_union.mp hy with h₁ | h₂
        · rw [sq w y h₁, w4]
          linear_combination line
        · rw [sq (w^2) y h₂, w4]
          exact line
      have card := card_le_card sub
      rw [card_union_of_disjoint disj, pair w nz, pair (w^2) (pow_ne_zero _ nz)] at card
      exact card
    · exact Nat.zero_le _
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro x ha hb
    have hb' : x^4+x^2+1 = 0 := (mem_filter.mp hb).2
    rw [show x^4 = (x^2)^2 by ring, (mem_filter.mp ha).2] at hb'
    exact three (by linear_combination hb')
  refine (Nat.add_le_add sizeA sizeB).trans ?_
  rw [← card_union_of_disjoint disj]
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro e
    subst x
    rcases mem_union.mp hx with ha | hb
    · exact neg_ne_zero.mpr two (by simpa using (mem_filter.mp ha).2.symm)
    · simpa using (mem_filter.mp hb).2
  · apply sub_eq_zero.mp
    rw [show (x^3+x)^3+(x^3+x) - x = x^3*(x^2+2)*(x^4+x^2+1) by ring]
    rcases mem_union.mp hx with ha | hb
    · rw [(mem_filter.mp ha).2, neg_add_cancel, mul_zero, zero_mul]
    · rw [(mem_filter.mp hb).2, mul_zero]
/-- For an orbit ending at zero just past n, delete the nonzero points of
period dividing two. Every remaining hit contributes two distinct signs. -/
theorem signed_image {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ℕ → ZMod p)
    (ht : ∀ i, t (i+1) = t i ^ 3 + t i) (h : t n ^ 2 = -1) :
    2*n+1 + ((univ : Finset (ZMod p)).filter
        (fun x => x ≠ 0 ∧ (x^3+x)^3+(x^3+x) = x)).card ≤
    ((univ : Finset (ZMod p)).image (fun x => x^3+x)).card := by
  let g (x : ZMod p) := x^3+x
  have neg (x) : g (-x) = -g x := by dsimp [g]; ring
  have gz : g 0 = 0 := by simp [g]
  have two : (2 : ZMod p) ≠ 0 := by
    have d : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp d
  have stop : t (n+1) = 0 := by rw [ht, pow_succ, h]; ring
  have walk (i k : ℕ) : g^[k] (t i) = t (i+k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,← Nat.add_assoc,ht]
  have away (i : ℕ) (hi : i ≤ n) : t i ≠ 0 := by
    intro he
    have hz := walk i (n-i)
    rw [he,Function.iterate_fixed gz,Nat.add_sub_of_le hi] at hz
    rw [← hz] at h
    simp at h
  have uniq (i j : ℕ) (hij : i < j) (hj : j ≤ n) :
      t i ≠ t j ∧ t i ≠ -t j := by
    let d := n+1-j
    have he : g^[d] (t j) = 0 := by rw [walk,show j+d=n+1 by dsimp [d];omega,stop]
    have hn (k : ℕ) (x) : g^[k] (-x) = -g^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' g k x,ih,neg]
    have ne : g^[d] (t i) ≠ 0 := by rw [walk];exact away _ (by dsimp [d];omega)
    exact ⟨fun e => ne (by rw [e,he]),fun e => ne (by rw [e,hn,he,neg_zero])⟩
  have acyc (i : ℕ) (hi : i ≤ n) : g (g (t i)) ≠ t i := by
    intro e
    have cy (k : ℕ) : g (g (t (i+k))) = t (i+k) := by
      induction k with
      | zero => exact e
      | succ k ih =>
        rw [← Nat.add_assoc,ht]
        exact congrArg g ih
    have v := cy (n-i)
    rw [Nat.add_sub_of_le hi,show g (t n) = 0 from (ht n).symm.trans stop,gz] at v
    exact away _ le_rfl v.symm
  let A := univ.image (fun i : Fin n => t (i.val+1))
  let B := univ.image (fun i : Fin n => -t (i.val+1))
  let C := (univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ g (g x) = x)
  have inj : Function.Injective (fun i : Fin n => t (i.val+1)) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact ((uniq _ _ (Nat.succ_lt_succ l) j.isLt).1 e).elim
    · exact Fin.ext l
    · exact ((uniq _ _ (Nat.succ_lt_succ l) i.isLt).1 e.symm).elim
  have asz : A.card = n := by simp [A,card_image_of_injective _ inj]
  have bsz : B.card = n := by
    have ib : Function.Injective (fun i : Fin n => -t (i.val+1)) := fun _ _ e => inj (neg_injective e)
    simp [B,card_image_of_injective _ ib]
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (uniq _ _ (Nat.succ_lt_succ l) j.isLt).2 e.symm
    · obtain rfl := Fin.ext l
      exact (mul_ne_zero two (away _ i.isLt)) (by rw [two_mul,← sub_neg_eq_add,sub_eq_zero]; exact e.symm)
    · exact (uniq _ _ (Nat.succ_lt_succ l) i.isLt).2 (neg_eq_iff_eq_neg.mp e)
  have abc : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro x hx hc
    have e := (mem_filter.mp hc).2.2
    rcases mem_union.mp hx with ha|hb
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact acyc _ i.isLt e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [neg,neg,neg_inj] at e
      exact acyc _ i.isLt e
  have z : (0 : ZMod p) ∉ A ∪ B ∪ C := by
    intro hz
    rcases mem_union.mp hz with hab|hc
    · rcases mem_union.mp hab with ha|hb
      · obtain ⟨i,_,e⟩ := mem_image.mp ha
        exact away _ i.isLt e
      · obtain ⟨i,_,e⟩ := mem_image.mp hb
        exact away _ i.isLt (neg_eq_zero.mp e)
    · exact (mem_filter.mp hc).2.1 rfl
  have sub : insert 0 (A ∪ B ∪ C) ⊆ univ.image g := by
    intro x hx
    apply mem_image.mpr
    rcases mem_insert.mp hx with rfl|hs
    · exact ⟨0,mem_univ _,gz⟩
    rcases mem_union.mp hs with hab|hc
    · rcases mem_union.mp hab with ha|hb
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact ⟨t i.val,mem_univ _,(ht _).symm⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
        exact ⟨-t i.val,mem_univ _,by rw [neg,ht]⟩
    · exact ⟨g x,mem_univ _,(mem_filter.mp hc).2.2⟩
  have bound := card_le_card sub
  rw [card_insert_of_notMem z,card_union_of_disjoint abc,card_union_of_disjoint ab,asz,bsz] at bound
  change 2*n+1+C.card ≤ (univ.image g).card
  omega
/-- The extra iterate at zero equals 1. The original sequence itself is
recovered from the squares of all the subsequent iterates. -/
theorem square_orbit (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i)
    (i : ℕ) : a (i+1) = t (i+1)^2+1 := by
  induction i with
  | zero => rw [ht, h0]; rfl
  | succ i ih =>
    change (a (i+1)-1)*a (i+1)^2+1 = _
    rw [ih, Nat.add_sub_cancel, ht (i+1)]
    ring

/-- Both signs of the orbit lie in the cubic image. Points on the
two-cycles count against the size of that image. -/
theorem hit_bound {n p : ℕ} (hp : p.Prime) (hd : p ∣ a n) :
    3*n+1 + (if p%8 = 1 then 3 else 0) + (if p%3 = 1 then 6 else 0) ≤ p := by
  have pm := prime_divisor_mod_four hp hd
  have p5 : 5 ≤ p := by have := hp.two_le; omega
  let _ : Fact p.Prime := ⟨hp⟩
  let t (j : ℕ) := (fun x : ℕ => x^3+x)^[j] 1
  have ht (i : ℕ) : t (i+1) = t i ^ 3 + t i := Function.iterate_succ_apply' _ _ _
  have hx : a n = t n^2+1 := by
    cases n with
    | zero => exact (hp.not_dvd_one hd).elim
    | succ i => exact square_orbit t rfl ht i
  have hr : (t n : ZMod p)^2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (a n) p).mpr hd
    rw [hx] at hz
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have step (i : ℕ) : (t (i+1) : ZMod p) = (t i : ZMod p)^3+t i := by
    rw [ht]
    push_cast
    rfl
  have a1 := conic_lower p5 _ hr
  have a2 := conic_upper (p := p)
  have a3 := cycle_count p5 pm
  have a4 := signed_image (n := n) p5 (fun j => (t j : ZMod p)) step hr
  split_ifs at * <;> omega

private theorem cubic_extras {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (h23 : p ≠ 23)
    (v : ZMod p) (hv : v^3-v+1=0) (hs : IsSquare (-23 : ZMod p)) :
    ∃ w z : ZMod p, w^3-w+1=0 ∧ z^3-z+1=0 ∧ w≠z ∧ w≠v ∧ z≠v := by
  have nz (a : ℕ) (h : ¬ p ∣ a) : (a : ZMod p) ≠ 0 :=
    fun e => h ((ZMod.natCast_eq_zero_iff a p).mp e)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using nz 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa using nz 4 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hD : (-23 : ZMod p) ≠ 0 := by
    apply neg_ne_zero.mpr
    have h : ¬ p ∣ 23 := fun hd =>
      h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 23)).mp hd)
    simpa using nz 23 h
  -- The cubic discriminant is the quadratic discriminant times the
  -- square of the derivative at the given root.
  have disc : (-23 : ZMod p) = (3*v^2-1)^2 * (4-3*v^2) := by
    linear_combination 27*(v^3-v-1)*hv
  have hd : 3*v^2-1 ≠ 0 := fun e => hD (by rw [disc, e]; ring)
  obtain ⟨x,hx⟩ : ∃ x : ZMod p, x^2 = 4-3*v^2 := by
    obtain ⟨t,ht⟩ := hs
    refine ⟨t/(3*v^2-1), ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hd), mul_comm, pow_two t, ← ht, disc]
  have nx : x ≠ 0 := fun e => hD (by rw [disc, ← hx, e]; ring)
  have root (t : ZMod p) (e : (2*t+v)^2 = 4-3*v^2) : t^3-t+1=0 ∧ t≠v := by
    constructor
    · apply mul_left_cancel₀ h4
      linear_combination (t-v)*e + 4*hv
    · rintro rfl
      apply hd
      apply mul_left_cancel₀ h4
      linear_combination e
  obtain ⟨w,hw⟩ : ∃ w : ZMod p, 2*w+v = x := by
    refine ⟨(x-v)/2, ?_⟩
    field_simp
    ring
  have hz : 2*(-w-v)+v = -x := by linear_combination -hw
  have a := root w (by rw [hw, hx])
  have b := root (-w-v) (by rw [hz, neg_sq, hx])
  refine ⟨w, -w-v, a.1, b.1, ?_, a.2, b.2⟩
  intro eq
  apply nx
  linear_combination eq - hw

theorem cubic_disc {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (h23 : p ≠ 23)
    (v : ZMod p) (hv : v^3-v+1=0) :
    (∀ w : ZMod p, w^3-w+1=0 → w=v) ↔ ¬ IsSquare (-23 : ZMod p) := by
  constructor
  · intro onlyRoot hs
    obtain ⟨w, z, hw, _, _, hne, _⟩ := cubic_extras hp h23 v hv hs
    exact hne (onlyRoot w hw)
  · intro ns w hw
    by_contra ne
    have e : (2*w+v)^2 = 4-3*v^2 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination 4*hw - 4*hv
    apply ns
    refine ⟨(3*v^2-1)*(2*w+v), ?_⟩
    rw [← pow_two, mul_pow, e]
    linear_combination 27*(v^3-v-1)*hv

theorem lift_root {p : ℕ} (x : ZMod (p^2)) (h : (x^3+x)^2+1=0) :
    ∃ v : ZMod (p^2), v^3-v+1=0 ∧ x^2+v^2=0 := by
  -- The inverse of x²+1 has a polynomial expression on this locus.
  let v := -(x^2*(x^2+1))
  have inv : (x^2+1)*v = 1 := by
    dsimp [v]
    linear_combination -h
  have sq : x^2+v^2 = 0 := by
    dsimp [v]
    linear_combination x^2*h
  exact ⟨v, by linear_combination v*sq - inv, sq⟩

theorem lift_root_iff {p : ℕ} (x : ZMod (p^2)) :
    (x^3+x)^2+1=0 ↔ ∃ v : ZMod (p^2), v^3-v+1=0 ∧ x^2+v^2=0 := by
  refine ⟨lift_root x, ?_⟩
  rintro ⟨v, hv, hx⟩
  rw [show (x^3+x)^2 = x^2*(x^2+1)^2 by ring,
    show x^2 = -v^2 by linear_combination hx]
  linear_combination -(v^3-v-1)*hv

theorem unique_lift {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (h23 : p ≠ 23)
    (v w : ZMod (p^2)) (hv : v^3-v+1=0) (hw : w^3-w+1=0)
    (he : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) v =
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) w) : v=w := by
  let ρ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  change ρ v = ρ w at he
  let q := v^2+v*w+w^2-1
  -- The divided difference reduces to the derivative at the common root.
  have hq : ρ q = 3*(ρ v)^2-1 := by
    simp only [q, map_add, map_sub, map_pow, map_mul, map_one, ← he]
    ring
  have hD : (-23 : ZMod p) = (ρ q)^2 * (4-3*(ρ v)^2) := by
    have h := congrArg ρ hv
    simp only [map_add, map_sub, map_pow, map_one, map_zero] at h
    rw [hq]
    linear_combination 27*((ρ v)^3-ρ v-1)*h
  have hρ : ρ q ≠ 0 := by
    intro hz
    rw [hz] at hD
    have hn : ((23:ℕ) : ZMod p) = 0 := by
      norm_num at hD ⊢
      exact hD
    exact h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      (by decide : Nat.Prime 23)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp hn))
  have hu : IsUnit q := by
    let : NeZero (p^2) := ⟨pow_ne_zero _ (by omega)⟩
    rw [← ZMod.natCast_zmod_val q]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide)).mpr
    intro hd
    have h := (ZMod.natCast_eq_zero_iff q.val p).mpr hd
    rw [← map_natCast ρ, ZMod.natCast_zmod_val] at h
    exact hρ h
  apply hu.mul_left_cancel
  dsimp only [q]
  linear_combination hv - hw

theorem meet_no_zero (p k : ℕ) (hk : 0 < k) (t : ℕ → ℕ)
    (ht : ∀ i, t (i+1) = t i ^ 3 + t i) (hmeet : t k ≡ t (2*k) [MOD p])
    (hne : ¬ p^2 ∣ t k) (j : ℕ) : ¬ p^2 ∣ t j := by
  have step (i : ℕ) : t (k+i) ≡ t (2*k+i) [MOD p] := by
    induction i with
    | zero => exact hmeet
    | succ i ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, ht (k+i), ht (2*k+i)]
      exact (ih.pow 3).add ih
  have meet (i : ℕ) : t k ≡ t (k+i*k) [MOD p] := by
    induction i with
    | zero => rw [zero_mul, add_zero]
    | succ i ih =>
      rw [Nat.succ_mul, show k+(i*k+k) = 2*k+i*k by ring]
      exact ih.trans (step (i*k))
  have freeze (a b : ℕ) (hab : a ≤ b) (ha : p ∣ t a) :
      t b ≡ t a [MOD p^2] := by
    induction b, hab using Nat.le_induction with
    | base => exact Nat.ModEq.rfl
    | succ b _ ih =>
      rw [ht]
      refine ((ih.pow 3).add ih).trans (Nat.add_modEq_right_iff.mpr ?_)
      exact (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 3))
  intro hj
  have hp : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right _ _
  have le : j ≤ k+j*k := by
    have := Nat.mul_le_mul_left j hk
    omega
  have z := (freeze j (k+j*k) le (hp.trans hj)).trans hj.modEq_zero_nat
  have dk := Nat.modEq_zero_iff_dvd.mp ((meet j).trans (z.of_dvd hp))
  exact hne (Nat.modEq_zero_iff_dvd.mp ((freeze k (k+j*k) (by omega) dk).symm.trans z))

/-- Each 14-bit field supplies a positive meeting index k. Run the first
k steps modulo p² and the next k modulo p. Verify both claims about the
meeting directly. Primality is unnecessary for this certificate. -/
theorem checked_block (base width code : ℕ)
    (check :
      let test (i : ℕ) :=
        let p := 4*(base+i)+5
        let k := (code >>> (14*i)) % 16384
        let A := Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => (x*x*x+x)%(p*p)) k
        let B := Nat.rec (motive := fun _ => ℕ) A (fun _ x => (x*x*x+x)%p) k
        (k != 0 && A != 0 && A%p == B)
      Nat.rec (motive := fun _ => Bool) true (fun i b => b && test i) width = true)
    (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q, base ≤ q → q < base+width → ∀ j, ¬ (4*q+5)^2 ∣ t j := by
  intro q hq hq' j
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq
  have pick (f : ℕ → Bool) (w : ℕ) (hi : i < w)
      (c : Nat.rec (motive := fun _ => Bool) true (fun r b => b && f r) w = true) :
      f i = true := by
    induction w with
    | zero => omega
    | succ w ih =>
      change (_ && f w) = true at c
      rw [Bool.and_eq_true] at c
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
      · exact c.2
      · exact ih l c.1
  let p := 4*(base+i)+5
  let k := (code >>> (14*i)) % 16384
  let F (m x r : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => (y*y*y+y)%m) r
  let A := F (p*p) 1 k
  let B := F p A k
  have c : (k != 0 && A != 0 && A%p == B) = true := pick _ width (by omega) check
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at c
  have orbit (m x a : ℕ) (hx : x ≡ t a [MOD m]) (r : ℕ) :
      F m x r ≡ t (a+r) [MOD m] := by
    induction r with
    | zero => exact hx
    | succ r ih =>
      change ((F m x r * F m x r * F m x r + F m x r)%m) ≡ t (a+r+1) [MOD m]
      rw [ht, pow_succ, pow_two]
      exact (Nat.mod_modEq _ _).trans (((ih.mul ih).mul ih).add ih)
  have ae : A ≡ t k [MOD p*p] := by
    simpa only [zero_add] using orbit (p*p) 1 0 (h0 ▸ Nat.ModEq.rfl) k
  have ap := ae.of_dvd (dvd_mul_right p p)
  have be : B ≡ t (2*k) [MOD p] := by rw [two_mul];exact orbit p A k ap k
  have meet : t k ≡ t (2*k) [MOD p] :=
    ap.symm.trans ((Nat.mod_modEq _ _).symm.trans ((congrArg (fun y => y) c.2) ▸ be))
  apply meet_no_zero p k (Nat.pos_of_ne_zero c.1.1) t ht meet _ j
  intro e
  rw [sq] at e
  have lt : A < p*p := by
    have pos : 0 < p*p := by unfold p; positivity
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero c.1.1
    unfold A
    rw [hs]
    exact Nat.mod_lt _ pos
  exact c.1.2 ((Nat.mod_eq_of_lt lt).symm.trans (ae.trans e.modEq_zero_nat))

private theorem concatenate {a b c : ℕ} {t : ℕ → ℕ}
    (l : ∀ q : ℕ, a ≤ q → q < b → ∀ j, ¬ (4*q+5)^2 ∣ t j)
    (r : ∀ q : ℕ, b ≤ q → q < c → ∀ j, ¬ (4*q+5)^2 ∣ t j) :
    ∀ q : ℕ, a ≤ q → q < c → ∀ j, ¬ (4*q+5)^2 ∣ t j := by
  intro q h k
  rcases Nat.lt_or_ge q b with e|e
  · exact l q h e
  · exact r q e k

private theorem part0 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 0 ≤ q → q < 250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 0 250
    0x100180018004003000600300220010008007800c0060004001801800e000800e8002002801a00300040018006001000a001000e005001a00280140020008007800a00580180150006001000e0010026001001c00800040020018001000a003801400080150080002006002800600180014004005000a028800c0018008002002a002801000200040018004003001c00a800800100100010008007000400580040030002001400c0014024003001400500080018006000800600400160038009001000c0050004000c00e003000800b00020050014001800f000c010002800c004000a0008006001000a00180080020008005c00800100040014004000800d008800e0018012005001500680060010004003001400200040010002009801200100080018002002800200600100020006001000400300180040004003800a0008008001400c00680040018004006001400280040008002001800a0010008002800c0020006000800600380080060004001000e0008005003000a0010004001000200500020024003000800300280060020002004800400100040008004001000500100020020002001000c000800200080020008002
    (by decide +kernel) t h0 ht

private theorem part1 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 250 ≤ q → q < 500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 250 250
    0x3002c003000200540160040058003001a00180060018019001802c00280300068004004801e00a800c0010036007000a007000c001002e001c0080050024007000600300080028010002800e0010014005000400780040084016004002c000800400f000c00300260078018007400800480140020011001000400e000400a00170020036015001100c0006005000400200140008008002400c002800a003003c0050006000801800100050020018009802e00a800c004000600180140040008002000800880450018014003000401100040060008002001e0010014007802e001800c005c00c0070012006002e0028054001001000d001800c0028001000c001800e00c000e0068004002000a0028030004800d004800200a001c002000a002000a0058006003000500d800c00100040030007004800400a801a0010011002801e001000a005000c0060006001001800100240010004004800d00180180088004003000c00500270060004004000a001800801080120010010003800c0100002003801a001801f000801200880160050006005000e0030032002802000200120058004008000400e00040020018004802a000c00a
    (by decide +kernel) t h0 ht

private theorem part2 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 500 ≤ q → q < 750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 500 250
    0x200120020004002001c00100080090006002803000fc00e0018008002001400300020010052009803c001801a0350014006001000280040060008005803e00c8010001000e003002000980080024006002003c001400400a800800100200030006001c0460028014006000a00a0030001003c001001c0070003009800401700040038004003001600d800c004804401b000e002001e007c00e003802c008801800b0008000800500f000a00c0014004000600f0008005000c0078006004800600300160010040003c014003800a0038003008000c00380080040008003000a006800a0118094002c014003001800180080050010002402a0080020002800800800040010002001800a00cc016001800b00b8012003000400b8022001802400280100020006001000600300060068019002000e006003c001800800d8004004802c0020004001000e002001700180160030018002001a005002f039800400281380010008001000e002000800600050100016007000a001000c009003c0010002001000c0038004003402c00280040060022009c00a00a80220038004005000e0108006003800a006001b004800a00440040020014
    (by decide +kernel) t h0 ht

private theorem part3 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 750 ≤ q → q < 1000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 750 250
    0x7c028037002a0060012002800c00480040028014011801c0028030002000400d000e002003c001001a005001e0028004000c00200a803e0178006005400c003004000900200040014007000c0008050008000800600180018060015001a00a00080058004009801802080100198010006000c00100060090005014000e0050020001001500c802a0018014001802c001000a0028010002000e00200a200200240020016003000a019c01d0050006002800c010000a0020014001002a00180080038013001001800a80140138040008400a007804d001803c0040006002001e0030008032c0040020030001002400f80100058006001801c005000c0010008002805100b800c0030014003002a00700040030028001802a00e0014006000c002001a002800400a80040048018016002c004003f003800800100040020024008801a0020018008000a001001c0028006002000e0010062004800601140160050044001801e0010036009801000d800c0030008004800a000801201900180028019007804400b001a003000c004002600a800500500060030008009001e00b800a003800c009000f001800a005000600100340038014
    (by decide +kernel) t h0 ht

private theorem part4 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 1000 ≤ q → q < 1250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 1000 250
    0x9000a02100180060018005000a01100060050070001000400100240060026001800c0010014044004a001801800a800a00b800c00d0017003000e008802c00d800c0050004007802a003000c002002c00e0054001001e00c000800a000f00300420038004006001800b000a00280260010004001803001880060150008006800a006002600100040050038002004800c800c002008c005c014006003a00080aa0048022000803200d8010005000a00600100090026006801e0020008007800c012000600600150010008004801800b000600100350068018001801a003006801b80040054014002800c00280180108004009800400c000c002000600380200028016005001400c002d00b0004006800600a803e006800a0020058007003c0050012017801c000800800f00360030022002000400e8012015401e003000a009c01e00280270010004005001600f00080018064006000a0250024001005400d800e0058023001801200c80180070004001001800580080038008003002c0040004004000c002001e0098012006003a00f0004002000c0050008007001a00f8008014002000b80180018014001004600180580030008
    (by decide +kernel) t h0 ht

private theorem part5 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 1250 ≤ q → q < 1500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 1250 250
    0x9803a002000900100120088008005000c006800400a001000300080148012005001400580140048008009c00e012801e00200180210008003004d001004600ec0240060010007002e002803c0028068002806c003800601800080070046002000a001801800580420050004004001c004803a00e00040018004010001200300080040045003005c008c00e0010020002002c003000201180790020040010803a006800a00280040020008005000e00c8018002806c006801a006008700100060078050002800c007c0520048028002800200c8024002802e0048026002002e0090022003006400680200058004006000801d001400d001e00c0008001802200e003e0050014007001a014001000380700058018003800c00c005c001406200c80060018050012000a00200060010012008000600780140020008038801e00a8018004801a0038006003001600e80040200006001000c00280140210020006005c004001a0010010004001400f003800a804200f001c001000a00d00540020008003800400a001a006005001b0014003801201080a0002000400a80180018010003000302bc00400580780028020003000c0100004
    (by decide +kernel) t h0 ht

private theorem part6 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 1500 ≤ q → q < 1750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 1500 250
    0x2f00a20018018001000c00c8012001000800d001c001802400280140020030006000a0080028002000a00c001e005002403d8012003802c00f002e00340380118008006001200b8006016801d000800e0050028007002801580260138006007002e0060014006800800c003c010002a002801800980510078008005003200100260028059001801400d001600680140060006001801200400b4003000c0030044005000c001403200780060018036002000a008002c0030020013800801e000416c803c010000e001000c01900aa015400c00a4004004002c001c00c002000800180120130004013c01a001000a00f0018016802a004800e002805600680330020014003000400200640060020004402a007008a002000a01580100118026007801401900460020004001003602a00100028041012000c001801400a002c002006a003007e0298018014001804100240070066001803c01a00060078004001816800c002c006000e00f00a00020004001008200600040090008001002e0030004014002800f000a0010018002801c01b801200780150080010003400c00a80b20050006002001a01380800060018003001e0098022
    (by decide +kernel) t h0 ht

private theorem part7 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 1750 ≤ q → q < 2000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 1750 250
    0x1001c01f803000b8020017000a009002a00500060060034003004604080140050010002000c002002c0018060001401a0010006002806a03780040050006016805800a0010008000800500340020014016001400100080060024017807e002001800100320020022002006001ec00c011407d0080004016c00600b004e00780060050008003000e005000c02a000a01c0084001005000180220328044010802200b803c001002a01080080060018015007800a0074002000401d804f01500080140004001801a00780c401080360040004003003601600180050010001001c016001e00a8066002801400b800e016009c0058006007800a00580040030008005c0260020017001800e0158026003001401b0004012001c00280120010038004800400300440048018005802a003c03100b800a0038004003000a00800120110018015000600380580040004003002c012007c004000c009803c0048034003805c00300140060010016801801e0030002001a002008c00a0008001002e00b000400d002c00d003a003001e00280080088006002800600d0062003800c01a003e0018030005000c0038014003800e0028068004001a
    (by decide +kernel) t h0 ht

private theorem part8 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 2000 ≤ q → q < 2250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 2000 250
    0x2cc02600b0008005802401b801800500100030018005000e00b0064001807202900020080018015800e0010004002005000f803c006000800680060030036005000c00c000c00680860050012009804100c8016009001e007000a003001400600420208016005001d0118022008402a002006a018800a0030012001801c00a40280050024002008e0290008019002e0038042004402e017001e00780040100022002800e001000a00a800c0380038005005f004000600100140060010002002800280080060006005c004013400800a80080100010003801400d802c006000a002005400d00080010018004403001080780028030006001c00e00480018014003001e0400014007000c00300250010030012401e00e800800e800402e0014005000c00a80160190002003807a004000e002003400a005c003000900600080190024003001c007001a004800a0028058045000c0028058003001601b000c03b800600d800400f00120008018001801401a00300028054001800c00f0022005000a00e80440010006006000e00b809200f8004011800c0030056001403e00400860058008001000a00f0006006000a01780320138026
    (by decide +kernel) t h0 ht

private theorem part9 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 2250 ≤ q → q < 2500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 2250 250
    0x1002000d000c00b00200130028009800c007804400200440008030004000401c0015006801e0010012005803000400180030010006000600880aa016000800d4038002800c00a001601a804600680040250038004000602d000a00380180018032009000c0198006003003c006003800640160060024005000601d0014007000400b0009018002a012800a0020042003801800c0078003000c005c01a00200140060060001003201c0060016801200d4008001800800780140040030004802a015801e0028020003003c004004c0028004004400a002001a00d8024004c008009801c00780a201f000c0028030002000400f001c005804400a002e0030068001002000f00040050009001800800b800e01580060180007001005200a004e00200760178004007001400200dc02a8018009004100e002c004801c026003a00700080018006016002e00d800c01f8010005000c002005100a8006018000a020800e006001800400040010046002000a00700680048008003801401200760030004006802a004002c0050018023000a00500140018018003002e001000801f0014011001e012005e00e802a001000a00500120010021
    (by decide +kernel) t h0 ht

private theorem part10 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 2500 ≤ q → q < 2750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 2500 250
    0x2001a004800c04e015401280860098004016807c0048036002001401a00540140004014001a01200c6003800800580720204008001800a01380100020023005006000a001800600760040004001401e006001c0088040008801c006004800580480038012005001c003002000a80460028034003005d0060004002802401b0051003000c00c001000780240130048009801400f001e013400a005000401100340018028002800401f8058019800400500450060018003007e006001e007000e00a800c0020004001000c006802a009800d0040020022801200b004e00c000c002800a00a0056020800c001001000f009a00d8018003000a0090034008802400300080060027026000e00300440028026010800800b802a006008400301040088012025006a002000e020000601b0018001001c005800a0058014005000800f001000380060028010002804200100e400a80080018032005002a003000e000c00c006000c00280d400d801c0150018010001c0050008006c026001805c0048012009000a0210014002800200300120038011001803400d8040001002e002401a0070008010803a0050022005001c0018006005000c
    (by decide +kernel) t h0 ht

private theorem part11 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 2750 ≤ q → q < 3000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 2750 250
    0x110006007800a002803e015000a02380330030018013800e0058084002002a005000600680100010042002c042016806c00d802e0288018004800c004800c00a000c004000c00c800800900a600100440010067006002e006c03c0048045008800401d800801a80060070040001000e00900380050084004000a00480b0001800e0040060003002402ac008012013400480240018018029001c0130004006000c03a803c001802d01a0014002800c00a805200c802c0018008003005000a001a00900040110036006402a019801400300080038024015001c0038006023802201580180020024005005200f000e002801413e000600a80fc0018044002010e00280090150036006809c00fc03400100160048008006c012003800a00f800a00b004c007003600180080144037007800a001002e005001c0028004003000c02c804d003801e02d001400b0008006001000a000c005c004007802a017000601700410020028005803e0070084001000c01500120078026006001e001001800380080030014025802c0068008004806800280140098008007805400bc024008800600300e6002001600700080010018006001e000c00a
    (by decide +kernel) t h0 ht

private theorem part12 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 3000 ≤ q → q < 3250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 3000 250
    0x780100050014001809e01080a000d003c006000a0070030002006a0060018014801400380240048006003000a00c006e018c01e00300500090028001802800100180108012011000c00200a0001807800b803c023000c006006e003000c005801201000180fc00040080034001800401000060118018031800f0090012018001e005000c021002a01f800e00c0030003000c00280100050026008800e008407800e0008000c0140020013013802001080040068079003000c01c000401b800e005003c02f000a0020054002000c0050010004015c0028030002001e014801e002000c018803c0218006002800a0048006005401a003004c0258030002805700c0052038004602000040288018025002a0084090001800b002801a003000a00500080060092035800c00480090078014006005d00c002c0130006009000c015008e0020014001802400a001401e807a006003a0040014006801c0270009001807f002000800a8038003000a005802001c004d00d0050008000a001802c002000a0020010005c044002006103880cc0040020012803a012805a001003c00d002a01f800400a80590058010000804600300180298006
    (by decide +kernel) t h0 ht

private theorem part13 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 3250 ≤ q → q < 3500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 3250 250
    0x3808800e80180020008008800e00100040050026013000c008008a0020057011000c01bc03c006c01a00180e800c8034001000700400a201900140118018002805200b000a00e000400300ea005001c003000e00b00180050006008003e00280c600b0066003802801100c8008004800c0008006000c02b800400f800c002002c00f005c01ec01c012000400f000a02d00690070016009000800c801c01b0016008801c000c01a0020026003002600f00750030018001001e016800a009805c00dc01403080180010038003002000c000e01a801c0168014001003c0030027002800c00100100078062005801600d80140188036016002e00100380030084026000a0020012001805300700ac01100380010008006006c002000400480400038012014002800b8008002000800c003a007806e015000c002801f00280140060018003800a0150018016000e00d8008005006800b001201680060008022002800600a003c0060008047807400a802c006003800e808a002001c003002800a800a03a800600280400014054002003c01b003c0030054008003200280260070004012003000900b401780040050114014001803c4010
    (by decide +kernel) t h0 ht

private theorem part14 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 3500 ≤ q → q < 3750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 3500 250
    0x15801600f0042004800f00500080030008009006a00b80080010028004800600800080080018003001a007004e039000e00a800400b000c06600940020008003004e00600240028014004003a0018081017001d015000a002004c02b803400c000e0118014003003f00f004403f800400380d2024003c0030006004001e01200680020018005004800a8008002804000280f8005001200c4086006800c25d0008012c0b8000808a005003a01f8004003802401f00180148050004800e007802601e003a003005000f001a030c0b2006000600680060050014006800a0018066025c0d4002001a00980060050030005000a01a001800b00cc005800a0040004008003c009800a015c0960018070001000c002002e006001800e80180028042002001a05e8034002001601c0066004801200f800c01500aa005003201a001e00a000e00400220020072017c004002801c001800600380540070014005800c02f0080001801e00800300110030018802600400140280029002003c007802a00a0009006001800900200018038001000e002000802b004e015801400f000602400140020005005002600c4014001002604e002402b002a
    (by decide +kernel) t h0 ht

private theorem part15 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 3750 ≤ q → q < 4000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 3750 250
    0x16801800f001c0110018009001201500060070012001800c007800c004005a00e00040030018003805800d802e00a00540048026014c05e0010056004000800380420078036001801a00a004800300120038018039800c001001c00e800a002001200e811e00680120110040003801e002800c017003d006000200a00180118058004801e00300500150064020803400c8014006005a002802000b800a0180014012006601f40080050022005001e0180022007801a011008a006800c00a802c001000a003000a00680280120010006000c0030023008000c003003602e00b400e00100048014016801e009806d003000400c802a00a000e0010022001400601e00f600800140168008002801c001802e0140046007800c01080a000a002c00200840020008026c02400e001002001e6007801800d0014005002e0038066015005a00280420010064001000e032c02201b0014003001c00b0008005002400c001000c000c003c00a005007b0030006028801000e802200280060240006005001400c0048001003c001807e00b8006037000400200c004f004400d00380020092001400e00600240098012005001400a00340128008
    (by decide +kernel) t h0 ht

private theorem part16 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 4000 ≤ q → q < 4250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 4000 250
    0x7001402d8020005001c006804400a000c006000c00e801800a8012007c00e009001c0090028003800800100cc005002e019000c0018048011809200a0012003801e0030006009002d001802e00a800c00f00040010038004003c0170030005001400380420030018002002a00f00240030056006003001600080070004015000800680180268020010000a0230006017003c0010052039000401d802a0030034012c0180010018021002e003001200880340110008006004c00500f00028058019c052007c00a00b002200b0010008001001a8018001804800fc0540078020003000e042004c0040012002000e00f8058007800400500800170014001005b02b804e0020008005000801e00180090028001800a04b8022026801800500940068014007803f00c8008007800401300a0006003e00380680030020043802a00e000c002800400b81120140004003c018007004a007001c039001000b000a006001e00a00ec001802c00c004200100080270018003002000380580040004007000400280140068008018802c01500140020012006001401b005700180c600800300150045005003c02e8004005800a003802800e0014
    (by decide +kernel) t h0 ht

private theorem part17 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 4250 ≤ q → q < 4500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 4250 250
    0x16801e003003b003007404d802c0020040007006600c0008002801400300140180008009000800280ba005001200d003c0028004015c00e006001800a8006008801c006800600200720058016002003c010804601b000e00f0012006001c004c01c0090042013000401b005800280900060012028003403c402a0030028028001e00500280080028001004e00a802c0010144010005406300440018021007004e0010010002800a00a000602e001e00600fa006000801340780048042017400600e000a015000c00f0032002800c00d0010006003400300130018004018c0040258008006806e0020084007800a00b0030021000c00c000a002803c0020072007c04c00380cb02280300198080001001600f007000300080138018002803800c00e70080078001800401e0035006001c0090014009806c004803e00d000c0070006004001a003010e0078016009804c0098030001802a00a806c00a8006006000c0050078007000c0020036011801405480040018048003001c02381020010004003007a0048036002001200880ae006000a003005800700180144014002005400a802e01bc01e02100b8003006a0010018002800c
    (by decide +kernel) t h0 ht

private theorem part18 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 4500 ≤ q → q < 4750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 4500 250
    0xe801400b801a01800060088066018005401b800a00f003a006800a006004c00500280018017006002c002000800a802e015001600a000c0168060001003200300200030026003000400780080060054005001e00f808200600a200d80780040016007011602200660068088002806600400a6002003400d001800a0012013802600300d000c800a01b0004006000e0028004001804000a8020008802400c002c01680300014022015005c04a8050002002c01b0084003801600a000800580140020018047001200800640040004011800402a803c0050018005401400480720088032011000e003000400a806c02700180098006010800c00a0090005001800680d000b80060280017010800a00b000c005001a0038004001000c011001c00280c8009001e021400a0030030018000e00401ec006001802d0008001801400c0074003801c01f80b60050008003002602580640288004021001a06e800800e801e009000a00900a60018032018800800100460088048005802a00c8046022803c019000c0038008002805c016801002780670020070002001000740210028020021c01400f002000e0014001802c0050112003000a
    (by decide +kernel) t h0 ht

private theorem part19 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 4750 ≤ q → q < 5000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 4750 250
    0x1f8070022801a00a000c00980d800480dc00dc018007805800a801000f001a001001800c0030015800a004802a0030012024000a0398044004000c003000b01700a50020012021c018005003c00100300028042002800a01781300220034005001a06781380050046006003c01f800c00700440018042001800a002008000a009000c0008015001401b800804980380084008001005400c0042005003401b0008015002a003810000780c403480080108050002002600f0018023002c0030004002800801a8024006804d007801200380140090054005003a0078042002800800c800a005003800b0090001001e01d002a0100003061000801a806600080a4012004200b802a0060010002001c00f801e007006000d005e00b800600f8028001800a00400680038015008800a0020072003002b003002a018000c0160014036800c010000c006802e03e8024011806c009000a008000a01d00440018010003021c010001c005007a002000c006001c001006e006001c003001c0188006005000200c0036005001e014007601200080018020013007801980400020006003800c003001800400b800c0034006008c00380980348006
    (by decide +kernel) t h0 ht

private theorem part20 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 5000 ≤ q → q < 5250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 5000 250
    0x1b80060098022003813101000900018016001002c0070082008c02e006001401800060410008023800c004804c02800240030032003803601b801e006004c01b0006012401c0170014006001a001001403a802604c800400200560060080006001e00500c9001001600b80040048050002003e002803c008800e00e8044002002a00200100190064004800c010000c006007400b000a003001800f8010009003c007801a005001a00180600030010001801800b8036003000800180320028008015000c00181240078010019001200d8026005000c003808e00480060060024010801801000bc038002600e8014004801201e003c02301080088010001002c008800a00b000800f001003b80ca0030008002805207e001400500360050004002003000980c600c001c00a00a4001001c006800a00e8008006803e003002a00500dc0020050005000e0138050002000e01d0024008000a006000c00b802e010c01e0020022006001e020802400d800603500ae0088040005005c0228016018400400980900230092011808d003006e01b800600680280180014016001800b0020004000c001807a00500dc00200750038018006001f
    (by decide +kernel) t h0 ht

private theorem part21 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 5250 ≤ q → q < 5500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 5250 250
    0xb805802b007400b400400e0004004802c010c03001e0082001000601b002a01b001a023000600a801e00180140180052003802a0164068004001000f802000d0014019801a00a8018014801e002806e03380100120008006000a0018048016000c0010100029001c0028084008000800f0038017000c00780140060004019402200480a2005003800b005e0030006028800a0070088006002a026c002002801c019801e00200b6021004a001803c01e8008002009400d8036016c01e05a800c008009c0040008008800c019804c0238008024c058002800e00100160018090003003a03c00a20030082004802400780540060055006000a040000c007802a0230004023000c008809800b8018002806c042803c005002700500120340010007808a001800c005000a00300680260030009c00c0018018009000400f009600a802d00100140030014022801400700480060014005803e0028022004003c0058014022c006002000e0018042018000600b809000b00300190144005007c017001801041020070004002810e00400140270094014003a0060010009005b008000e002800400540180030018015000400900bc0028036
    (by decide +kernel) t h0 ht

private theorem part22 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 5500 ≤ q → q < 5750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 5500 250
    0x2000c0140014004000a0030130006002401800fc0058005009804001f000a00a801a055000e0140014007807400e001e039800800f00c6006803c002003000500a3002001e006000c003800a003001801a8024011004804b000a002003a001800c0398036050001801f8018005004a0054051002000c005800402b006e016800a0020014047802c0080012009002200500c40060006044000c00f002c0100039005002a001805a00380c30070004002807e003000800d40080060080012801a0060006003803400600aa003800c00880060128008007800800680dc008802a004000c00a401800300a201a004400d807800c806e014005a0240028001005a015001805300150068058002000c005002c014003803f000a001c0dc0108084003001c00c004c034800a00100080034056006003000a009400580420080030016802800100120058010001802600d00140040044001003c00b800a015003002e4008011801b003000e0028006009000800300ce048801800180260050045018000e027000e00d80d80080022003010e002000a005000801680180058054001002e004801400500400130016005000400300560088030
    (by decide +kernel) t h0 ht

private theorem part23 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 5750 ≤ q → q < 6000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 5750 250
    0x1f801a009c01400200780240034019002800400c000c001e003c008005000a031800c005805500f8080010801a0110052023000e004000e0468044001001802d005000c801800a803c00e8078006000c006809a039002c00c0017003002800280c2003801a008800a01f0156024000400980b20070048003000401180160130040001000800b000c0180006002006c00500bb00c0008004000601b0062007801e00b00d60018014009000a020805401e0084025000a00200ae01500ac001001a037004000f005a002800e045000a0020018003001e00d0055009800a00cc016010800400c003000bc05a0010030006801e0138014006005c006004200e000c012002c02400080088054005002a012000c00780060360032005805200a0006003001a00f00ff003800801b00340018010023000c045001f00800170038026004801c005002600b000c0280018001000a011000c00e808c007808803f000200a8044007806802a8076001008c00980120020006006001a008801000a0010001000a00480e0006005600c803c01b8010012003602d008c028801c00400060118018003001401e002200600bc002803e05280160020018
    (by decide +kernel) t h0 ht

private theorem part24 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 6000 ≤ q → q < 6250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 6000 250
    0x6006c003806a002802802b001200300840018046006000c006001e02b0052020801800780200120004006002a002000800dc014019804f011802a0028014002803c006004400c002e00200440018054003001e009001400a000601d804201c008000a007e0028004010001a002006b001003000f00880088004011801800d801f0090054002007001f801800280fe00a003c009801c016000a01a000600500a00010064003008400600100028004001802a00c001e005002800a80180050110007001c00a0010012801401e006801780060048120024005e006004e00d003001c802a01e000801d80c000280140040004009002e0128082002001800300f60170064004003400b802e0050984005c0120090088017800c00c004c002800e003801801200c803680220050061003000400b0014002002800600360170064003009800300b600b00140038014011001600300420010008015004200c001e00d80af009000c00a8090004002401f000c002000c0078008003001c00dc0210048008022805a02200d400b000800d8044001803800900ea001805a015005e0f3004601b8004015000c0060060007800e002801c0020030
    (by decide +kernel) t h0 ht

private theorem part25 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 6250 ≤ q → q < 6500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 6250 250
    0x36000e011009601700710060012015c01000b001a003000c00680c200400ed002800400b0010005000c004001500f0006019401002c0012031007a005007c0060018048803c03b801e00f000c00e0008005000c009002a044005e01c8008010800c0050014009803c0028016005803e007007d00500300050004004005400c803c00280100078028006003400d002406b8008015005a03a801e0160008001004602a0078002803001e004a024c00e004800c00b80d600100620190018003002801f0012001003c00680b8010002000500180028014005001c01400500098006011806c003001200680e8005000c01b8042007800e0018044009001c004803001c800c0150042012001e0118006028002e008002a00b000800400280120019001007400c801402a802a01e803c001804f006004c002809003700060018010002003400400b602080bf007800c007815c00b008a000c022004001200a80af00f000c0070108001007800b800801640160178038019000601e0020001802400c000a0200034006000c0080020020404400a000c011801a02300080030014015000c007004000700d60100036001008f00201040038024
    (by decide +kernel) t h0 ht

private theorem part26 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 6500 ≤ q → q < 6750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 6500 250
    0x28096017000c00680b4003c0a200280500010044028802a004015c002000c00a800e030000400f002301c0004008802400f00160238010009000a00600490060018005800e0030028027001c00300580088082001803003c000c001000801700b4013800800f0005014800c002000c0188014039800a019003200900c0027000c0018063008004a00380060270006004013401400180010018016804803f0042039801e00280540070030007000802080fc027004e001800e01f80861440004031c07a0040176004802a00200180020020012006400b000e001806c02a0038045801e002800c004000800500f0019001c014000800200c200300180020024079001401880e2008801402a005c0078008007004600b802a0030084001007a006000a00c008a016801201880460030122006801800b0084001000e00580080028018001808d0050052010000c01e00a200a8018005802201c808c027803a003001400e80c0001003c01d801e0010080023001400a00140018132007000e00300040110008018404e0030014012002800f800a00d0018035006800500040078060002008402e801400480ca008005a003000c0030018
    (by decide +kernel) t h0 ht

private theorem part27 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 6750 ≤ q → q < 7000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 6750 250
    0x15006c001801c006001a002803c01f800a02a0020015001601b01920028050021001a00300c100a800c0068120003006c0a600180038008004003c021c018002000800b800400a0072003003c001802c00f800401c001e00a800401fc00e014002400780a8010800a005001c01500c80030036014809c00f001f00a8062006001401480d0019000603c00120280004007801400a008800300a8006800a009c0180020032000802400900140190032029804600a801e00900dc0030004007000a008001802d801e00b809c0028018029801200300120228060009800c0078012001000802c800a001800e00b806a051007800d8024003808a0100008008800600100a001f000c005007a015005c0190072021000e009001a019401c00200120080036006401e0288016003802300b0032001001c004800c006001801200180078014002000a01180f0006007402380120090014005001000980280060034031005a0168006007804c02180a800200300040018001002e0020006003000a0010006002803400300300088010005004c003c03800a81ba01c002a00f8036003003401b001400b001e010800c005001e029000c002001c
    (by decide +kernel) t h0 ht

private theorem part28 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 7000 ≤ q → q < 7250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 7000 250
    0xc00a800f0062002002a0060030007001c03c802c00480d8011801c00780ce0278008012003600600aa0028100005007e00a80060228014006802c00600060238004015001600580fa006800c0108014040004600f0014018000c034c0b40010022024804400c0010027002801e0012007001000180a102a801200500e600c001800e801e01880300068038003001400380840010020021c03400a40060060054001003600100b400a800a0050040007006005580240048028005007c006000c3f6001001e8114002019600f0016005001000d80a0014c004011406400700e8002800c00300560140006017000c002002000300230020090012006500380780038008026000401780060390032008000e004801400800080230034003806000b000a004000c002800c002005200e00b60008008012009a00e804600f00d2004001201e402a0330018002000800700080190043010000c033001004580420108018005004a00e802a0098068003001a007801801b8014002807800480340050032002002600d808a001000c01d004000780080148016005013a002004400700cc0118014005802c014006800380a600b004e00a0032
    (by decide +kernel) t h0 ht

private theorem part29 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 7250 ≤ q → q < 7500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 7250 250
    0x1800c003008e00e8042006801e00d000800a80a8003000a002408c00780200ac0004016009c02a0030004808c00f0018028802202b80140520018002001800180180068014003008403980100030044016004000f001a00e802a012016e001004201d00260190028041c00601b8014004005600d0008001800c02100fc00a807e00200c600500bc01700520050023004821e004805a002803601000140364008010c031005004800a806200600160010014006003000501d601201860328012003007c01c0012002000401840140020027003007400b002400380cc00b0024006004a00400380210014007802201980ec005000800a80fc004806a006001a005001e00b80840108008001003f0020064015003e010800c026800c0078018013400400100ac01980040060022008001401180c60200030003803b002800a0050108009000c00e00080170018004801800200b000400260050068015c01c012800a002801000b800a00c0035002800a00f00a803c804200f000802b8006017000a00a004800f000801a0056002008c009000a005804a005002a01b000e001802e00d000e03a809c030800c001802300b801e0050060
    (by decide +kernel) t h0 ht

private theorem part30 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 7500 ≤ q → q < 7750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 7500 250
    0xf008801c800a05a005c02f802800180300060014003009c00b009c020801c004801800e001600d00a2003802e00500da005003c00900140060068028006c00e0030004800801bc00e04000b4001000400d805a02d0004014800c001800802081120228134018001800d81600078014001006801d001a01a802400200a20048018002003c01c002e014000400b816c003802200b80ba01d000c039800c00880b4025002a002801c00b00dc0030050005000a02f801800a00100318014015003c00400b307b8016002806c009002c01f400400901360150056006002a010004000a000a00400aa00380aa00700120010048069006e0088034004000c004801800e802c037001e0010048003009000540080098050005802000a002800200080040134005006a001800d0018014011806e00300100278047027802a0420004019807d02c803402d00a500e0014023007a00280040018082005002400f00080178100003c060006803a006000c02c004e050000e00b000e020000c00f003e00f0018001808e051004c0060026023c030034000c0070026003001a0078008002800a002002601b002400281060088056007806900a0026
    (by decide +kernel) t h0 ht

private theorem part31 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 7750 ≤ q → q < 8000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 7750 250
    0x1300080060092019002a001005401700180098099009001800800180060028006001100280de002802e00a8004016005a002001c01b801802b8014022800c0020014012000800380140af806c002805202180cc002005600700400250012004001400500080360046010805c01f800c009807c002801200e001e022000c00f001e005001e021001c007806400a808a0090044011802601d0054058800800200240050020001000c00180080028004046001801c802e00d803c008004000700a80028014011006a00400fc0050008008000a005004603180120104030029000c021804801800c0002002200300d800a80140060006009001e00300060050020009801600580280030058011c04800b006200a0004001000800600bc00b803c01a8006018009e065800c02d0004002006801f802d002800c02080a600e80d90150006006000e00200bc01b805002b010c0150010006003000180060018104006005601a008e00900700140074003c01c00280120790024019801401e00b0004800601a805400f806600f002e041000e006006803b001800200990018012005801800f001e00580280258046001000a00300ba0210006
    (by decide +kernel) t h0 ht

private theorem part32 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 8000 ≤ q → q < 8250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 8000 250
    0x7002c015004c002800e00a805403bc02002080f6007801000b00e4016003f002800c00800d6003006c00800180230004004004e027000e00140a20020030003000a006007800200560114026001000c024001000185b200c0086006809000f000800b80200020040006000c009814e00380c000f002400800040030078064804c0030005003001c007806402b0018018800e02a8016024009c0140055006000402200e6003014e00600220284029027001401f001e0010012015006a0194010053804c01a002800b004c03b0068022800700a803a002005400300440218082009000802d00d200f0014002000c004800c006800601600100038038004801800d003b002804c03480520270010001007a04b000c012804f005001a02e400a006807a010000a0190004012803601600f0002800a044400e002803c01b000c015002c006006001a8046007005a0030034023c01400a802c01d8043011001202500840010080003800a00700c300e000a009007e00500160158095019804e002001a001806c007004400cc06e005001e00d000801200c003000be005003401c001800a800c10b000e0030085001001400400260128008
    (by decide +kernel) t h0 ht

private theorem part33 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 8250 ≤ q → q < 8500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 8250 250
    0x230044010800e009801e003001601e004e01ec00400c002c001803c01a005c006801c009803001b000800b80180218099034001800300620018010005006e00b405a020801a00b805a00b0210002002201980100990030001812c01b800800f000c0e58096026004000180f3026004600a8010041001400e000a0210054007003c006001e006001804600260018016002000c01440260020008001001e02480f400100660020026034008500400140078006025804400c8080012000604000040090054003000c009805800b805f030000a0118014027003a016401e0020078014000601080b200300bc005017801b007e001803400500840078054005801e0050010014001a005001200a80080050020022001c0030018002007801641f20018014001801c02a00060090039007802a0048042003001801a0010006001800c800602d009601c805c00b800c005802a004000a003008805400a201f000c001801400e80040110078010001c008001403c008200680af00300360100032004800501d0006026004800c8014012002c00c001e007001401200080018062001009001d4006002811b005005500d801e006007000f8008
    (by decide +kernel) t h0 ht

private theorem part34 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 8500 ≤ q → q < 8750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 8500 250
    0x1801400580180288060006800a014000601d803600b00560060024002000800a800401e0012036c024003000e043003e03300320020061008002a004808c0468012008000401cc02401080cc002000600600060058034011000c00a002e00701b00078014013800600e0030006006c009002a0058014028800a022000a003001c00500080038043005000800f0040044003800c000401380600210018009002001a400a002800c006008c002002000e800c00780b600a005e01cc05c004000800600e20060046002803e031801e001003000200ae02800740078088007001c0038014015000c02800e0009000c06e804102100f6002000e01101480048088007006600c000e024001c00c005000b01bc00f003a008003c021000a008001000b80560368022019000d01a000c06800a400e00b802000140088046006000c01700340020030005003200c001802f800a00b002c004800400c006a001802e006002600b0042001801a0020060011805a00e00dc00200080074048015001801f80020028018001804c00380ea00e800600e0014003000a002800e00a00340348054005001c0060006019000800a003c00300120078056
    (by decide +kernel) t h0 ht

private theorem part35 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 8750 ≤ q → q < 9000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 8750 250
    0x88078021000c0170038020002808a000c040001a0038014005002c0a500a40020018003800a006801e004002a03c801800b805a00700220060084006001e012000400900780028012028001200c0024011801c03e400801b807200280280068016002000c0180008006000c0338038023006000c000a01b8028028802c00640e0002003a004003400500040040050005002a00b81040030026002802c009005400f0014002801800b003c010803401400ac00dc06c00b0004011801e0280034011801e008800800e801c01bc14a007000c031006c006008800780b60020096011000a022801c00c80300020122002007803480220030038002001e001806c0060014003000a00880240240014001809400d0026012003400d003a03e0084018809a03c0015001800e00600be005000a003001401180240060068032803c012005c00f801801b803c004800600a801802d006200c00f00010024006801401b80100330008003004e0270022002800e011009a02780fc005000c007800801b800e00f00ae001001e00380300180052025000a006c026016811201a000c02b0028005001000a0004004003c006804a002802000580bc
    (by decide +kernel) t h0 ht

private theorem part36 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 9000 ≤ q → q < 9250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 9000 250
    0x4007000700e6003801e00a811201f005600b001400680340098008007800c05c800c00a803c02d001200500b10060104006006c00800e60060004001003401940080050048002803a02000260070100021003a029400a00f000e02e8020004806f0020044003000406a800e015802a00e00060100006002001200a00c800e0060001001800cc036007000c03500e600600160110014005003200f001200d012800f00480060008014000a01400160070020001008200a8014005001000f000f00500aa013001a00c4061005800a05a002e007000600f804400283f402d00b2035800e20d4018015c0530010004047003c002000c014000c01cc09c0028014002002a0130020002400c0088150004800a00d00360678044002013602b0010006007c00300180090054012000c02840040018006001805a004000e00280e20120084016003c008004800380100428082010008d001001803800aa02b800c0110020001004600b0014001800c00d80480158008001800c01f003800c803403800100050058005003d003000e010000c0020026003000c036002c00f0158001000c01180120130038018802800d00b2013002800f800e
    (by decide +kernel) t h0 ht

private theorem part37 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 9250 ≤ q → q < 9500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 9250 250
    0x200a605b805a01e003a0320004003802800300d2025000a01d007602d802e00a000801480240028010001001800480180550076003001c00a0026013c03d032801e007005400f001802a8008002002c00f008000d805000480180078008001001b006002a0030006002801a00680940068014005801e015001e03c0104006809c031004600501d20050042008001000500ee00d80d40318010010c0100278014039001200100300110024005000c014801a00c80ec00d814c00a806400b0058062001803980880060008062807403f001400700ba005003000400d40030044025000400a8064059800d00700a600c000a00180580230040003001400780340028018041802a00101a8009003c0198030005800e017000a01f81b600c01380050048019c006007002e04a803c00a80e8003801c0020014006005800400210400008027005401000b60400016004006c00300460018008025c008005001e006402c00f83a60028016016802e0030016004001e004000c00100320420028018000c01600300088008002001e02640280040017021000e04780240098014034400c061000801200040330044005c068012006e0020006
    (by decide +kernel) t h0 ht

private theorem part38 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 9500 ≤ q → q < 9750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 9500 250
    0x9801c038800c009003c0230028006005e0048010045005a01f8040020803e03f000801a8135001800800600de005000800f000400e0060031004600c80220010036002800801e003c031000c00880940030016126000800600fc00a008c018002200d808402d807b013810600700e7003002800a002005d00450388044016000401f4018014015d0130020005011000e81b6001000a00300a4002005b00480a20148236001802c00b000c003c02c02a802402a001c0138018004002c038001e063818c002806a001800c00280240030014012002000780d20020072003800a00c000c0010072073008000380b200a006a021801400c0010003001e003001e00e00a800380a8041003800f807e002801e015004c001007000a80140200034021002400380ab01b000401100a9009006c014000e013808200e000601bc0040088014008805b00a000800600ca005009d00200a001100380118006013804202c014600300fa0088008012013400f002e00a8014032013b00f001e0260008005001402080a0036009600a8032001804400e8042004800c001009a00200640098069021001800480060050016006001801a00620160054
    (by decide +kernel) t h0 ht

private theorem part39 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 9750 ≤ q → q < 10000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 9750 250
    0x1801401b807e007005404080f000c007e005c010038000c00c0098017c02404c802e00d8018004001800800e40020022055805c012007903c8058002800600200100038024050c01c002019800a80e80270010005001402580100078020001802a01d8024021001804c0018002807c00d002e00a00b0002000c004004200280820118024006001a00281020050028007801c0050006014807e0050014008000e011003c0040046002001a06c00080c6001e004001c0030094014005a03bc00800d003a00c80fe00b003800b00240048006016000a01180aa018000c002000e01d800500780de00a003c00680c0003012a0048004012801200f0006001803c00b808c03a800a007803000a800601a804201e00ce00300de024803e0150006001014c05d800e007801400681200160042001808401f808c001805a01b00060018018016001c008001e0020028012000c01c8038004000401180580300020003002c00f0032002007d015001c00d0014048007c006804800d003c0108140011800800f000e01b4008005002c042001200f8058009006c006001200500140028018006000401800150178016002002c01100080260018
    (by decide +kernel) t h0 ht

private theorem part40 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 10000 ≤ q → q < 10250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 10000 250
    0x5007c05000120018048006011a00540360184054001011e001002a002818c00c803c007000c00c002400480340218010005000201c001800d0008006003001e01420340006024808200480780050018001811e00200680298018004801a00c006400f00ae00a800a00b002001500500150034004802c006000600300560020087003007e0468044003003c019800a0020014008800c005406a01c80140020074003009c00c800e0068016025803a00f00bc00c002201100d800f001e0178004005002402a0008001802801c000e04380180110008003001a003801400b8067006002e00e000c003002c024802800a002002a803e005806800ec050001008a006802a00b804601b801800680a00030028002001e005000c0290096024001a0158012002001800a80050040008003001400f80210268014016801000f008a003000a021801001680aa0250016020c0580208026002000c006803a009800400c0028021006c002807400e002a037003c009002a0048018001801800b806e02c001800a001401080460028080005403e003005e00a0004014002200c8046003007800c004e01c80e60010034009805e013808901f8004
    (by decide +kernel) t h0 ht

private theorem part41 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 10250 ≤ q → q < 10500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 10250 250
    0x28042007801800300c0003801406a000c00780a6019008c009414a00b00320080004003001800b801c00c003c049804c01e804900200b401880460078018001800c026803a006001801500160020012002808e00a803a034000a02d009c001000a019804000180b8030c02e009801e005000a06380aa03c0014032808a003802400300080048018007802a012c00f00600c2005806600700300300064031002a0050008000808a0198014021800e005806c04b003201e801a00780420070010011003007980d1003800c003802a0030008021001001e800600d004600480660070028005000e0230014017004c0078036001800c01e005c016002a00240ba007800f0060018019003000500ee002010500d00100030064008003c00d800c00900690090096006800c007802801e000600700260070020031801c0040034002807f00680dc02480be0040012011800404f005a00280d8006006c015000a04800360020039016000600f000c01081140020008013805e00300ea004805200f000a00780da02400280160030001800c008000c03000a0015001800580620248054012006c002003e00800080030004038800603100ee
    (by decide +kernel) t h0 ht

private theorem part42 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 10500 ≤ q → q < 10750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 10500 250
    0x2400060038026017c046006001a0200010073800603d0114001806406c001c0178004006004201f8062005004a005000e003001800200200020050004000e00800d0063000801b404e003006300a0038011800a002000a009002f00a000c002001800281d401000180040018019800c001807201500160138017003805405f000b001005204e801801a004d00800e60088004002004200a800801ac02a00b003000180be002003c00780080070040009003001600ae0040014020001401a000e01880f70098022005003200b010c01b80360034008004805400b0008006802c015001802900e801d003a00280b203a80080030008002805403d8028015009a013800601c803400180610060014002000a004809e0450004011002200e0018006002000fc00600a801101d8054006807200c008a00900840028042031800a001000e01e0088005003c012800a006000400400b400c0086004003003e801802d00b803a00080070042011800a01940380040046009001b0120044015000a002000600400220170094005015a0020048031800c0060038044800e007802400c80a400b010000580080148008005000c043805e005001c
    (by decide +kernel) t h0 ht

private theorem part43 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 10750 ≤ q → q < 11000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 10750 250
    0xb81040030008002800c006013e010000c05a0012001008c005000a003809a027001800a005a0088030010800c007802e01b8082016800c00500180058040003017600a001401e00a80080032007407e00b801c0078046004000601d00cf00880aa045801e002002100f000a006002c00a800600200050298008044004300d803c01a803400a00380140062005000c00480fc002804401e0060048000c005005800740b600480180028154012000601180e401b00180070008084817a007802900100ae039801800a00c6003002a00f001400400f50098018009002000d80080050008029c05a0018016023800c035803800880a4021408a04e0010002012a0190024006006400100aa00b004200b800a006014c003800e006802c00e00dc01080d000200400010011038c054037800800b80060450116001805c001802a00541ea007808a02e0010015001e009009c01c004400100e401d003c00c004004700140028090008800c02f8012005000a00d001e0350028003802200a0051003801400600620038040002801200500a3007002a020800c01580580030050006002401bc0e002180c8002004200e008400b005a0058014
    (by decide +kernel) t h0 ht

private theorem part44 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 11000 ≤ q → q < 11250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 11000 250
    0x1500160090058009801c008800a00a002c0030014004804e002003e021001a0060016045005600a00d8009001800880a6004006e006802400900f4006003f00480680028014014001601e00180040006017801601f000c00280f202d0088006001c01d004e002001400b000a02d002400380380030006016802c0110028003000401900d0005000800f0006007004401f803e01c8042022406200500a4009407c018c0140008202015807000d8020035801400500100060006003005401d805600d000a0288098003800401f014a014800401a401401e003c001008800d004800f000801e80f00020144014003400300cc04a803e0028022006001000f000a01e001c03a801800d002600300bc002009a002000e028801a001809100c011600180cc01b002600a000c005002e023800e00d80be02500ca001001402e00c4011c0530030060033803c079003002e000c002802c0030099044000c00d001a03f800800c0068021804a013007002c8014005000e00a0006004800c0010028011c02600b000e00780180104138023002a02b803200f008c00a8020005801c00a814c03f8024019c01e05300a000780e0016800800c801c
    (by decide +kernel) t h0 ht

private theorem part45 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 11250 ≤ q → q < 11500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 11250 250
    0x600280290114003804e01d0026002001800380a201900d0006006e03700180100010019800400e0050001001e03180cc009c004005004201b0096011811a01082600030008016001401a006c002805e01e0048012001c003801a002004001a0016018801e006001201b80ba002003c0020028039c00c010800e015000800d801e005003403c80a0006004801700e003b000601d800c0030082016000c02200be002000c002800400f00b4004001a00580be007004c00a805c0048030029801001b8022022801800b00d6009814400c001400e80a400180440060018027000a02d808c01c4010009002000280180680066020801401b002c0268018005001e01100e80078006003005400800af00600400574010057800c072800c002001700b80c0039000c0760004011004302d0034002000f005805704e407c031008c0168018005007800e01960120044007001e02c002a0078124002401c0028048001007c00480200178070009001000f803a018003e003000800a801206e0014002800400780240030028002800e00c004200c00140100080002800600480bf002007800d000400280240038012008401200a803200900b3
    (by decide +kernel) t h0 ht

private theorem part46 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 11500 ≤ q → q < 11750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 11500 250
    0x1c00bb034000c002403c005801800e800600200820078026002008a006008b01e002e0248014008802000380f500a000c0460056021007a001800a0018024004803d0100060006006000280ae001c0b40370078006000400a002600580280148010003005c0244028003007901e803c0138018024003000c000801b0008007004001d801a006001400f005e0338044063007e00100180028026025c01c00680280460018005002800380260060008026003c004006903700a2002804a00100aa002001400500570060054002007c004002400f001a0060014010400400c00040458038006813800c000c00b001c04e000c00a801200c805402840e4007001800482520050098006000600700e600e80aa00f003c005001c003000a01081ee002001c03b005c00d000600e006800c005600180ad034800e01000580108014003800a00b80e2009809c00c003600980f000d010a003000a0024018003007e011805404c0004004010800a001e00180140020008019c05800300da04e013302c0008017001800800180144014006012c01f802a003003e066804c001814a005000404f00600078018005000a002810c00a00140088082
    (by decide +kernel) t h0 ht

private theorem part47 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 11750 ≤ q → q < 12000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 11750 250
    0x3f005001b0012002005d00b019e01a800601200060050054002008401500e2004001e00500880218050005003600300e600200100228052003011e00c000402f800603800120010004008807800a803c0030012029805600b0032003004000780120260004032000a00980580018004008008804c8012014000c01480b4030001200f015c002802a003c0100310022007800801300ae028809800b000a005001400300c8001002c00a80380220011003013c004000c00280b601f8075016800800200180410008006800801480ee038803603c001e0340014009009906c001e02a0013001001800f003c002002400a802600b00260068008014002c007001800c802002a801e006000401e0116028803a0070032002807c012003c01c001a003001a0078008002800a0370093003813e00c007401c014a00c0008009000601080920010058003800e008803c003003c005000800700e0007801e0038016009000f011808a0110068005801802b802802ec028007010400b804602d000402e800c04c8008021001201a000a02000d3007800400b001e002803c0080012017c018016003c01dc0da02b80b6001006803300720060014
    (by decide +kernel) t h0 ht

private theorem part48 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 12000 ≤ q → q < 12250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 12000 250
    0x800260018058002803000280a400d000e009008001a80060060045024001e00b40060150024003000400c808c00c00820218024020803601700a000300080100018007806600c00080550008001825a022000a019000c039808e008c06600f00d80028008013001800a007800e003c00e000c00400b80030019007803e00d8046005801a0050068002001801680f0047805c009000d00180180418014009003e003005c001800a006001c0070074006802802e00b00050004009804e00c801c015008c023008c001007a014010e001802c0050018004802a0024010013006e00780600554024028002200a800402f8014028004a00780820010070002802802580a8021800800f0154005800c010805200f0050004000e00980d800e003a006016c02600500120030003803c01f801001e00740030064001800c00540480128014003009e006001000c00170108018088002000680ab008005c002800802801380460104005003e001806e003001800980ff00f000e0180126003801c0050014020801400a807500c804e018000800a0070005004e03600060180032006000c026805a00d81a400481680048010038000600a8035
    (by decide +kernel) t h0 ht

private theorem part49 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 12250 ≤ q → q < 12500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 12250 250
    0x30010025001a0080008016808c04e003400781110388018003000c0608010002002c016002e00280a800800ee004805601b004c005015c00600f600a001400f007000500260030004004801c003009800b0018027001e06a80280030078011007800300be0040008007807d013000c0110156003801a004000200c0042003001400c0092058000600c801001a0078014007600100380010024016c070023802a035000a005402000280a4005001a01a013a0070052007802e035000c0020004045003601201ba0048078035801402d00160098018005002600c0054008801000f001000d806800200160060030001003c002000c001808a01a007e004001c04b400601d4018009005a03100100018024003001e0264022018002c019802002a8078006005601b0058001801a0310054002005c025006402b0035009007f040805c00e003d0068010035000a008803a01e003200300300050054016802804b802c0168050005801404f000c031006a004010800200040118010003002000a801a028c200006010f001001603300ac02c0094026000800980c800e006904f000c001001001d00c00168046001800a011001803440b4
    (by decide +kernel) t h0 ht

private theorem part50 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 12500 ≤ q → q < 12750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 12500 250
    0x1c0016071807c0030066005800801bc01803900e000600120030104002001e02a000a00f001c0118166035000a004003002a803600200f20010018007000e03480140318054006015c06e007800600c50068004005004000681040150196007007202900d20108014019002001400320020128033c0ae00e001b0030018007807c009801e0068010006000601a401c001000c017000a010829a0040012003803c00b004e016801000e00c400100240040030024800400280c0003005400700840028006002019600500080050018033800a017000c064801800080cc044410e00f000c005006600900480048210055002a02d800e02a80340168018004400801d4048025800600f8018002002400d00180088018006003600d8028001805e0100268002812e03a0004017c046003802000b83cc00180460350009002007a040c030006810e0330066006001c010805c00dc01a0020046005001e007004201f800a006003600e800606700ea005801401140b40388014008800c002800e01e001400100640288092007005a00b814a0100006013006704e8228001800801500a80078014004002403a801800302a801b00500030004
    (by decide +kernel) t h0 ht

private theorem part51 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 12750 ≤ q → q < 13000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 12750 250
    0xb40300018020003804603180c600b800c00a001803101cc0110055004001601d000a031800804080dc009800a015002400d8042021001000a00ca00200a800a8022005002e01b801a003808700a8054012800600780180030024002002c021000c0040040014000c026802a00480b1041001c0018020005002202bc070039000c004800a009007a00100940060024025003a01a803002080140030008012008d00e001e00380f401180d800e008002b0012028802800180060214116008806c001800c00600940060008005003c0710004033813e0020022007016a019000a0300016012006000f804c00280fc00b8012012001600500c400e801400500dc0030096003c014005801e0028046002000c015000c001803c01f4006004011600400e4007001e007000e01880ac037005c001805401b0018001000a00b80aa00d8010004001201c0018009000a014005c00c00840108034008c02a006000401180ec0100012039000800a801001e802a013009801c008c002006401000be0010006007811403700e000c801400c002000780140180034011003c00a806c003003e01b800c0038010049803c003802c00200660080003
    (by decide +kernel) t h0 ht

private theorem part52 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 13000 ≤ q → q < 13250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 13000 250
    0x3005a0060044011408201380310050018006007000e8014006002001e402a021000c00b000e008801201f80b000600480438018025001400a00a20078116003001a00a801c006012c0130040003805401ec07a006002a00a8048006812c003001e003000e033000800180ea01e0046001003e0048086039800401a800c01d802b0030030047003c002001a03b8024045806c00a804a01d00a600400260060050001800600340140280084025001000e00be005000a0080026003003403f008a026005e01f804a004812602a002e036c02c00200ac00a801801380a400280220460030006004600a8014003003c05a0064011000a072000c01d80060028008002005a0110028086002000500680158032005001e04140820288022007803c003000800a00d2021000405f006c04b801000400da0060050028803c003803c011801a026809802780fc06a0036003004e00a008400600180050050018000c0128004002808e00282720550008016002401c0042046803000d00ac00a80300070022014000c021022800900460038048007800c00900ae00200580020028073805a0020018003001e005001e009c156025003e0108098
    (by decide +kernel) t h0 ht

private theorem part53 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 13250 ≤ q → q < 13500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 13250 250
    0x6c000c0140016007001400400ae009001800a00dc00400120120010002006800e001601580fc015000a012001203c006e005000e023813000d801800481f80318054040801400680a20020012007007801c007e001800c0050014008800a008000c0364048023002a015000c00880150118014003007800b000a005012d00d013c00d008400580c000a800c01580100180008017401002a00a20138018005001807000a2001000c04c000404e400a00481a800dc0ba009007400a0018081806c010801601f010e0144048004000a010000c00300d4021400a003002a0070018005003001200060038008004002800300a2009001e02b812c03d802c00900f2007803c00e004c053001200c003c0120062026001a0138026005000a018c096005000e0070014019003c0118034004804100780300020006005804d06f800e006005f00280180400014006001401e013204540080010044028801400e804401f819c002802000d00080048176006000601ac03c00c014600a006c00d8008053803200300aa00e402a001018a002006b018807e01282b80128090016002000780080118066015001e006001e001003002b80080050014
    (by decide +kernel) t h0 ht

private theorem part54 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 13500 ≤ q → q < 13750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 13500 250
    0x2f8014006002c006800a01901860060012002003c0030080003007e0050088003813801201490028018055000800f000e020804a052805600280ce0218024009002e0078026004007e069009600100940058014023005a01b802e004803001f0024007804000900120168062018003800d8082001001a007800802d800402280870050022006002a004806800300180190028015001e00800080030050003809c01f005e001003006d00360060050037c14401501a40068094044004200780480038024022800c03181a20018034007800e033027c01f8016002001c01b012c003001600180b200500f001c8068011803c04d0081005006a04500b60020041005011c0490006001800601b002a002803001ec074002004e05cc06200480440040020028001a07300080060054009801a008c03201380c80488014001805f0050136018008000300100060028057000c00e00040060046033001e0038018003001c05b00d801d8096020801e006001000d803a0030008001002c00580d401e0005046001e0060044007818c005000401d801801c803601f0028007002600b8016019802200600ba0018014010003c00a812e0098022
    (by decide +kernel) t h0 ht

private theorem part55 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 13750 ≤ q → q < 14000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 13750 250
    0x150129006803c010400803480180140008006005801a00c200a009c00d005000180160558006001001000f80ec02a8014076001c00780730150044021003a0028014041800400c80c2007809c003002003b8134004805400a003e029404600480280040168006801e01980aa0030054009808c00c0044006001804a40fe00380240078042013800c0030004011800a033400c00601e8014000c005000e008801c024000e00280a800c004201c800c01e001600f00cc005006e005001a01f009601d00a0006002800b00a8005001802b801a002000c01780ba00200e8007800f0308012003c054005014e01a002202d0048001000a0730018055804800500260048082011802600e003000d001e00200b40060054008001e003002a01c0046015000400b0096019802f01000ce01a000a009000a00a002c001002201e8010018800c00180280240044045000c00b8014001013c039801401700d8002000803e802e0118018005806c0170020009001c01b002800780060020014037803c01b0004013004502680a8006001e00280060140018002001402b8078007812b04b00300334003002801e0250006002804b00f00540590008
    (by decide +kernel) t h0 ht

private theorem part56 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 14000 ≤ q → q < 14250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 14000 250
    0x600d201a00f80270026006005c012003f0020080006000a00d001a00d003005b000402a401400202f2005802a039007200180120080102043800c002005e06d803600f801b010806c013001800480e402a0082023800e037001a00e003c0028090032008e005003e00b80420030014002800c02101b6002802c001001404c004e013007c0418008010801c050000e012007400d800400c80080130006016000c02a006c002003000a004802d8051001806c00a801c00dc00e006004401a001e008006c0058018002801400f010a00a000404b001e008011a00b80be010802c0258014011809800b00360070034004815a015800a00300ca004801c001006a044c010018000c096005c03c8018003005e027000405500b2030801e00f007e013400c003006c007000e016005802980a0007801200f801a02100b400100180168064005000c003002c022002c03c00ee00800a00020008011003c054c018002004a02b8024004000c00e003c04100280168068007804400300300080144004801700d807e08e801c0010016007016200d001e0320018023000c00a806600c0120003805c0300078001801a0018008008807c01f005c
    (by decide +kernel) t h0 ht

private theorem part57 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 14250 ≤ q → q < 14500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 14250 250
    0x2000e0060030014801801002940048032007805c00b802000b0042001000e005800600b818e021002800200a00028014001000c01f40320058028014010201180a301d0028010802600480e50068014003002802dc024011800c026406600100e002e807e00c00440070008009001400d802a018003000c0019006001400f006c00a802201d80e00370066003001a006001e0050084019811e040000c0410052025801800200c601c002a002000e029000a027400a00900a00018064006005400f0087007805000700500060058011400e007802d001802700180200410102022008e0028004008000e008802204180140210056006802e023007e006000a01a00e0003000800600da007003d009000a004000c005801401f008a00a82960148028006001803e003c0060014022801c003810a00a0014042800a0040008001804e0050098014807801584f802e8040037000e00180a0042003000e802a0070090020804403f002a01180f501380060168038027814b011002600e000a00880080ee003c002002c043800c0330088030000a00380500220014002401200100b6005805407c0074019004a00d80060050014009001a
    (by decide +kernel) t h0 ht

private theorem part58 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 14500 ≤ q → q < 14750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 14500 250
    0x280b0002000600f0048010003000a801200d00180020014011402a0330082006002203a8018019008d0010152069007802e007600e002c02d000c0020030005001a008806a00900240258010001802a0050078061801c00500aa003012c0100012007c00400f8004015803700c004400380cc0020118007002401a802301f005e00e001001e00e6014801400180ac011001a02101f8021000400a001000f00160058092002803c006013200f00120270018022802802c002c00d811400800060050082015008a0038028018000c006001002b8070006800c018001000180cc00f000c06300e2002000e009000c003015802100ab0310008005001c00200b4052003401a00480048084046007204d00140030008043c012005006e0048006009016402180580130006031000e087008d006000c005000c00a00a40350010020805c007000c027802a00e804c02a805401180b4001001a029802801e0018005001801a80be003001801480e408480ea01f8008031400a00f002205a801802b800a001000800f01f800b4018003000801400680b400d80258034005012c06f0010024000a016804600d005400300a2007818c005002a
    (by decide +kernel) t h0 ht

private theorem part59 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 14750 ≤ q → q < 15000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 14750 250
    0x90032010801800180b1006005a004001e00501bc00e00120028018008002604b800a01d4014006004400f802e00a800600c805402080b40190004002801c0078046002808e0030040019800400cc0300040018014000c01e00280058054006009a0630078003004e00400780168014003806800280440300016001802e0108024021001402d00620188008001804203f010a00a800c072003c00a80140010018004804600182120410016017001a053800c019009600400a2008005400f000400e003f007800a01080080150008027000b007000604580a0010800804f8026001805a001801c007000801b00b402800ab0020036060001a00b001e00b8084058800e00200a200b001e031003c006001e02a001204ec0120208068011001c003004600800ac023001200280200030034003002c003004804e8028040c06e02000480030052027003000300100018026031802000300bc013802008a0032006806a0138018002006c065806e0140024011801801a40ae029804e00a803c01d000401e0040010800401100aa023004200b800400d007e00f00fe019c0be008012acd08018002002c00200a600b805d024003c042001b
    (by decide +kernel) t h0 ht

private theorem part60 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 15000 ≤ q → q < 15250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 15000 250
    0x20000601b000f01fc09200380180468008031801406c0044002000f05d0032021002a0068124033810400e00e4004804803a000c012001400300e00028020016800800c001601100d400600850080220006003c0010070012004c05a0014013400801800dd02f803403f02060050032014002a02d0124002002000b800c00300a4002801400300a806a000600481d6001804800b00de024804103c8008025815e0098030002802803500180030008022806c02300850040018035000800f0017007800c015800c011002e00380480308008013000e0070116018400a00b81c400500e200900200040026033000f02800960300010005001800e004c008001400100f5002004a004012800700b000e802600900b40b3004a01e801c077c09c016802a00980180010004053006600f00b200f005a00200f6007003402a803c001808000a800e03e001c002007e00c003c00f001200100240450058016802a00d001401780d0016409c00880240108016058800e00e00e000401de005008701380020284054005000a011814e009801402e000c00f807e00c80340060040006001400300a601f42ac00d804c001803603400be0060044
    (by decide +kernel) t h0 ht

private theorem part61 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 15250 ≤ q → q < 15500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 15250 250
    0x3d801800500c000100b4005802400e80a205e801000600f5006005c013819200380940090098009004200a8008002002c00200210258036019001e024005400f01240170006002809005a0024002c02e00e0050007000a01f00ca015000a006805401c007e006000c00200b70050054002800c009806404900140020280011802c002001a010801601e001801f40080470018024801805b40f600900d6012003600100e6003006200501ae0098012002001a005003c0024006011000a00b801e04e805000d000c0050014011800600c0018014001c00b800c0174084016814001a003001e806200400fc00b003a0020030013804c04e01420190028001803a010002401e0024007800c015000e00300d800780540060054003003c00500520238004007808f05600080020168002000c00501dc022802000600060070018005001a00900d001480fe00c0028020801801a00780050008002802e040807a0060078010001e01e801000680260294018003005c035000c00e808c013807e062c01004e003a0098042005000601e001000f001a01000ec004804c0070004018000a003009c0760046005002e0024066003000a0060006
    (by decide +kernel) t h0 ht

private theorem part62 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 15500 ≤ q → q < 15750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 15500 250
    0x4b000c02580fa001007400780a2067001a0070014023002c01e402400d801e00e000c009002a00a00040030018024c030016807000a80fa01401be00100de00a000800c806e048001e006800c0038204026006c01e001400c003c00c805400f002a003018a00100bc0214012022804e002803c00a806c0104008003002a004008a01500c404600460110008004002800b0060003005800600a600d0014008802e04a400c0040038041007e00200100070082009c02a05701200018022015000a00780dc02100ac00c002400c002e0088008006000400e002c007803600f803002d0052042807c0300014007803c010800800600080010024002009000300b0058803001e00620240030007001000f0018002800a0168086006001c0110024001804e007002a00a800a003000501b80280028016003002002400120060030034800a0018074004802800d001502a001005881a400680120020114006000c035801401e00e3013001e01b81cc002009601d00a8010803800c010b02600aa095800a0150018018001e015c00e00c00260030030020005c00f0082014800801200be00100e001380240020028011802a026007e00fc080
    (by decide +kernel) t h0 ht

private theorem part63 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 15750 ≤ q → q < 16000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 15750 250
    0x200f5013801801b803a063000404d000c01200be00b00a20030018020800c07e80160050054050010e004807e003802601c804000a009800281100060024034802501683f00328008007003c001003401280080304020019812b009003000d00e200782280098006037805400a000e001007a00c8010002804000c801404e00da0018070067800603e00460138038008801a006002a00d002204300c600d001e01d0090003c06204340380028024011800c010807c004801802480900080060010802e004800c007815000d00ea00100140a6802201a008a003002000a0143030008400600ba00280c400a8006002003400f007e0018014002806a00380dd0188086045803000b80f000900f200c0028010402400f000c0278004052000c0030028070000c001800a02b00a900400e60040004003803800d001401b803c00d001400980b401400160150022016801800b800c0038016013002000a002100a017c00b000e01e00140118030004803800a800800781e40020036009800c015000500500680300058005002a00cc03a003000800400420260040004c0440280020007804e005001802180690080008003003802f0042
    (by decide +kernel) t h0 ht

private theorem part64 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 16000 ≤ q → q < 16250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 16000 250
    0xa0040007800c004002e00f001802f80140028050009801800500be017c0280060006070803c06e808402781d20010028008004202880e1021002a028003a00600b202a00340038084024801800f0008022401e0038018001009e0630082002812a003011400e001c00f005400600c600c0016003003200d800800801fe00200f601a801401f80d80228018008c0e80188054006006c00300380028052006000603b801000500930018078025800e07d004401680a0009000c036005001c001200500480238060001800a006000c005000c01e000503901380028012017801403240300150008015010001b80660030234003006301c002801f001c0078064005001a027000c036005f0118018014011700200d203b802401500aa010000e00a00b40010113004000605b0064005002000a00dc01f803c0034004007800800d0008006002a00d000a016804200b00600090034004816e02000120058044001802e00f0020003001800c0058003000800b0056042c0480280004045802a0098006008802800281a801e007400d010800d002e040800600980a000f056401e002c021008c016806a024800e003001a00f00140370018
    (by decide +kernel) t h0 ht

private theorem part65 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 16250 ≤ q → q < 16500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 16250 250
    0x280044037003c00180c700a80d6002002800480e0002000800f001400a80cc02ac0180360018002003e002002c0010041005811e04b0064026000801d0046007017a003002a017810200900b400b0116007800805180180210044006004700e00380760006003003a0238018011803c022801801a00c607400080108120034400a007013a0070012004000c0050066003804600a001e0340012005002a009800c028019000c800c027004206780ea0030036005007c00180b50158018003000a006009c06f801c010001e043015e012000500580cc005801e015004001480120078008001002e011802200f008c011000c048006c01180f2009001600f00180020132038800c01a005a0db8054015020201e002c0138020015809603c000600c8006015008c016000a022800600a8112009808e004010e006801c0348058008003e001007e02b01620028048004000a008001400c000c012008600f0024024001c004000a02d00a6014003e003005e007001e013000c00100b7009002c01200140030040005005804500bd012000c05d0050002004d0060048006007c02f810804d80f10060010048017900400340050024006001e
    (by decide +kernel) t h0 ht

private theorem part66 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 16500 ≤ q → q < 16750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 16500 250
    0xc0030004003c014c01801e035a007801c00f001c005004202b001a007001e00200440320044005004800e0073005800c0a48004007826201e004c002000400d00f8012001803c0098002801801b00c5009004605c400800d806200d00080010034050002a00a0012004001e006008e01000a201d00ba015000e033c07200e802a00480a8040801400a0050002000800b002800a001800200db003002e021002c00401a2002001409000180018008034808c008003c0020066005800e0250030011001201dc03600e8180015812a035401e001005402881e801b815600f001c005805400c01080450028003001801b801a026800a04000500158014007c01004e0196003000a017000a01b000c005000c01e80e402a801800e80040240022006001000c408a020800e012001e014003c002808c0020098003005400f0160043805e006006c00a8010002805800c806e02a004e00380c101100120050036013801800b004e002001000480d80178014027400e01d003c01a00380020008002802c00e0050001814f004800a00680f802b805a046002c014800c0018018005004201a000205780f30030056008801c026803c034000a
    (by decide +kernel) t h0 ht

private theorem part67 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 16750 ≤ q → q < 17000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 16750 250
    0x3005009c003401d4014001802a004000c01341420030028006001a00300f300e8004002007e016801c00780b7001800800c005a037001800300c4002803c026813b01b002600a80140108052017000a00e802a003803708041e601100e80050034054000c01e00c2004006c027001c0060148007801a006000400a808402a00f600e0066007830e003000c004401200380300080018003003600800300188058016801800380480160018002806a0234064014014800700180390090002005a01700120068064005000c07c003c00700040050078005001000f009e00280b4045400c03c00f0004800a009c04800680ba00b000a021001c0e80130003013201f800c01b00040160014011008a00400260050028030801e00b004800400a00188022014008e00a80160210028018000c005801000300660200036003001a037801400500b4007800f005006201f803c002801400d801403180c40050058011803c003006600b80a9003012c075000400601b005b007e00e0192011001c060800c020803c016009c021009c00600a80060098004809c02bc03c002812403d800602380080108048038005a00480fc006007e0048006
    (by decide +kernel) t h0 ht

private theorem part68 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 17000 ≤ q → q < 17250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 17000 250
    0x21c00c0138072001803c013001e00f80200020070001c05000f80be0060114001000a0cd008a00180c20318008023007804e802c00d006601d0040019801e009002a023000e032801001400ae00a00f30090084005004404e00150060010032000c05140d20948020005000800480f501200120240022015003004c814c034801c002000c00b801800a0018015001200d00d7003003c02080e200680ae03480100610018001002e00a803a004003e0078156002002a00300f004380d202680080018012010802a00b001400f801e002003c034800801a009a01700760060050010807b006002403ac1140070010008800407a004800800540348014001005200c800c015003c00e00200068057002801c007007803180b401f0046033009401a400e00f00ac047801c02d002a002803c00580740140006001802407b80240398078002016c0020034077003200b000c09500060070058020802d025806c02c008c01d802c00580b80050014002802201f009e003007c007009d00d003a026000f03f000a01f800800680080040028002800800100460180026009800a002006e014000c04f006602a0080009805400f800c007803c
    (by decide +kernel) t h0 ht

private theorem part69 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 17250 ≤ q → q < 17500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 17250 250
    0x520108001000c0220094003002800a803a00d009601c0078006008800780b2036000800200aa002802a0020016015001c01e002200280c80180042003800c032401e0060004003007402b012000102d80140060042001400300a8008c00e009804003d8034023004c02b008c034001e0030036008801e004002000b401200500b002280be01e0030003000803701ce0020096015c078006006400c0044017000c018000c003000c00d815401b806f0040004031800600f003a0150058006001b02d807001800280068072018801e0170006012804800f001403a0034036003700b00320138032038000c00d0064062004e00b800401e007c0018036001c04c016802200c801001fc0cc0208117028800600200140048064019801c0020084005004503400dc014004601f80b0049c00c006000e0140014015000a021004800300240148070008007400c002c005000e047810800280c10140132016803800f010006d820e001004004180080a3c00c005003c002001c03a801a01b806802a00140060072003043a007002c018805a005400c01580be027000400380a001c0020003002c00c001a010810a006008400480480130014
    (by decide +kernel) t h0 ht

private theorem part70 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 17500 ≤ q → q < 17750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 17500 250
    0x10106001003002000fc023003a01c000601f01cc02f80770078018024c018007802002d000c03c006c00c009700e006a002004402d009d007009800c001603780a60324062026007400a0014009800c004003e0268010004006a0430024005002a01a801801f80a0001800c030000600a4054001003402c800801b80f10ca818c00f0038016009e016801e0078058015001800a801202c800c001802800a0066003003000b4108042001800d0018005800c0120090006003800200dc008002400e006001e807a008010407c000803e4006009001a006001800e0090006002e03e00040248014066005e003803406b001e0060008018000c00301360020038016801800180ac00a000803c00b401380fe00f808200f8056002802c0160042005004600d8084003003c00f8014078014c001803c058c02c00c00900018056023802a005002c001001004cc008035803000a0156001400a00c001c0060014053c078004001c00980d405d802401c0031006812c007805a00500d8017800a007800401f80af0230050009807e01080300090138005000a00f002e0090156004002401580ac00280ec003801800a802802d003601d800e
    (by decide +kernel) t h0 ht

private theorem part71 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 17750 ≤ q → q < 18000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 17750 250
    0x8001e01000180258012004001c023000600c005a00381a401c00f801f809600a00040070056037009800300300168064007000808a800a00e805200b802700a800c031801800201d206f0020006005e00b008a03e803a00700180450140006001e024c032007800a04b000a00f00100108118029010e01a000800900840330008006806a0538064025017a0090008028800a00d0116027017c005000800c00ae037000c005802400b800600a807000f006e010002e019801e006002e01180120088030001009600480340370074004803e00c00200098018003003000280d80050054034809401d004802a800801600a5007001400e011804080bc00c800c00d823a00b806800b001400281ac0078014005001a00600280168024052000e00380ba005017e005c01000300e1010001000880e8007814100200080058038011801401c811403a800c026c05f03c815a049806c001001e002004604a800a01900540060082007002c006002a00a800601ac07e01941380018028006001a092000e003800c02a8060015000a008001c003801c09900120028288005009c0120022007001600780240210022003003c00a009000c80bc
    (by decide +kernel) t h0 ht

private theorem part72 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 18000 ≤ q → q < 18250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 18000 250
    0x16004a003003a0090012007c16a002007c001801800cc0940060024021800800a0052006001402a800e0140081073008402d001200f80540228141003805000f000c00c001e009009200d001e00980060510032017007800f80dc015802200e8018003000c003400c006001400e802801400dc01d003f011803c005009a002000a006802b022000c06300c3009003002a007202c804d01b0078043001800a0052005002300180560570080017801a005003e00401300018014031001e00b8014002801200680ba00500180168168003001a02a8028004000a002813807880de0018006069808600b0192019809a006007802d0097010803403180160350186002000c0018008011800400a804d0068018004000c0010026086001c043807300181fa06f005a006001401f8072060804400c000400f001e017001400a008501e00bd002800601501440258068014002800500d700600a202d80ac004002c0078004037000a033009c007006103b0016074004601780380028044003002803a8010028809600c80c0001006600f00140778020013816804d812600f0084007819c006002600a00180148008002806001b00080090057
    (by decide +kernel) t h0 ht

private theorem part73 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 18250 ≤ q → q < 18500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 18250 250
    0x7003c00d00580130010013010600780ae0390046009002a00d001e02a003c00480300180016022815c003806e05980f000b004601b00bc02300440050014015001805c400c00b008202f800800fc02c01e000803b803c008001200a8048011000e013000605500fe00f012609c0008001000c00d8124017800e041c072006803c034800400b014c00f0090025801601500b400f001c001805802f800c020804a00500a2001801e002812601e001001800dc0008146007807800200540030048025801803c001401a004600b800803f0008001802c0040018006003403f00a403c801400600a600a80f4012001400f007601a002a03480080cf0028002010c00c8030036000a003802c00c003601000180028010036000a02e002a007802c03e005403f0042002801400300a0006027800480ac005803400a803100e809605a000c021804402a8022013001a012002600f001a00300b001800280080974017c06600c00e7002010101e0032011004b005002e031801002e008402181c2001800a02100100210060022819602a802a02b80140420080001002600e80de01b004400e807e00f0054006003000100080010090097000e
    (by decide +kernel) t h0 ht

private theorem part74 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 18500 ≤ q → q < 18750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 18500 250
    0x7801600c800e00580460138014009003c01900240050006010819b0288062012001201100a603c8014003c03c06c0014003801400a802c069017d00200ac023407a015000c00100c000b002c002004e00c003c00d0024082002c01e001001a800e0028018028002e03e005e003805a0020048007003c02d000400c00ae007004e00a00a40098048004801200b003000a004c0018014005006600a0020024805c00e8022002002d0030004027402000d813801400dc00600380300134013000c008c024016803c006817601a8018006001c01e80b600a03280138018005000c04a00e4001000603780180038040019019c016002a0388014004006e0010024016816200a802c02f80c200d006e003013e00600400170198005009002f801c025003e0168008002000800480c80070084002022a050822000b000c01340ea034000c0138010030001a01480180048024004800c0090008002001e017000a03d00f4010003c005002804680b40078010021000e021004c00e801c00200580060006006000e017004202040e704500ca00f005c00301700110058007400c010800a02a8054002000c0028006002810000cc07e0170008
    (by decide +kernel) t h0 ht

private theorem part75 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 18750 ≤ q → q < 19000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 18750 250
    0x7100bc00801c2004000601d000c00600300038068007803000300e6009001c013000f022800a04d802a002808a07e003c019001408a001000e80f801ec048002007401a000c003c018036800a0018052020804200300a200600c6038c03c00401a600f0096010803a0050014003002a008802e00a0012049000a00c001e01f00d7001800401f804406b80900c0000e01a003c001803003181040060014015001e0098032005000a012002a0070030002004801480380120060039006c01b000400580b4021c0a200f013800300ce01b8006056000e014001401f804a00c006c010802e002802200780500018023006004000300dc01a803c0060030001003800b006000e000803e005802480f803000580410042002813c002001e04b801e011000a02601cc026c03400e8010003001c00e013800d8006035800801c80b400f0099024806c01180840828005007802000e000c0038018057000407c8018005003c02640be009007802e007602a002601b802000281ca004803c00300f0005001400e800400600d40050006010007400280280030018007000c00d0038003004c006004a04e806b00a8074002001602f00bc0050056
    (by decide +kernel) t h0 ht

private theorem part76 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 19000 ≤ q → q < 19250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 19000 250
    0x54803400b000c0020084006001600d000a007002e009011400700060150108005000600500a8027808200b8090030c00a011005000400b6029401201180180010058002801e00c00a802680b40030054002009c02f004203a0008003806a02800e601c0010006002800a809003e805800b001001181f815900080068022003817c021002a016009a0100008047001400d0062002004a0028018023809b011804c003000800900a800380340078038009804e00f00cc0040014005809001900800818018008803c0798055061000a006001e008001a012802c006007e0018124002003403d40060060104005000800a00840030014041801e003004c00b80ac01700ce00c000e002001804101960198068009003403a005400d0084009800c01680a0011023a027000a013007a01b800c0108024015000805f4004011801e007803c019021900100680198004006006202e006c0038048012011e00580cb00680280118018008805000a8098052406c006021400100300050076007004602d000c034001e0108014007001e008810e009002c066007800b009c0020034029801801f801400280180330124009003c036805400f0030
    (by decide +kernel) t h0 ht

private theorem part77 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 19250 ≤ q → q < 19500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 19250 250
    0x1501920070068008803c0300014018001e00e8014003808a006803600600f30244044007802a017001802280400110104008001a00c001e00c0048003000c00480ec072802a016804601e003c00b008c054016a002000405b812b01c00a800280440070098010000c03bc0760048024002801000b0066015001a00a800c024803e00a0022002800c0324048019805c0078020004000e0230014002001802200320330014003019c01e000a025800c01c8014006000a008c02e00a01060228020037006e00a80cc00300b00120084005000c02e006c040013e00d807a028801a006c0b803800b0017000602d00aa02700200070038001001200b8204004004e05d804000f0012006004a00a0028005002001900be04c005a006001a00a801c0078014004002a00d802600a00c302c802801b4006014001800c000c00a80a200180c6001011400d0010026803201280ba006001400a800a00b004600800280bd8008009001c0038052007800600f0004002001008a000c008807402180040048005002001400e005000181b20038114005007802f801400d009803d80180060174002802002540580050078005003e03c0008015005a
    (by decide +kernel) t h0 ht

private theorem part78 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 19500 ≤ q → q < 19750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 19500 250
    0xa803c02081fc007008204d0010033003a07a801601680200028044006001809f000800f000600500e4004812a00400fc01c003a00500910010006047804603100e6011801a002002c00f00aa00480dc006013201e8044046807e00300b601000840108004008000e004809800c0144007802a07a002e004000a055003000a0042003003803a802202c805c0160114015006a00f40540040208033001800c0014018802c000800e006001c0358028003001e0320006006000c022800c038004600300320440066016016f00500081810012007810801301260078016013001700d800c006800400a011e0140028007801c0098054017014000a804e0190010014802a0050082024406c001802000d003c020000a0020032019007200500280050100001814c0030018038801700dc02401680bf018007e005000a003004e006000c008001a0cc002e00a002e01a808e0348069002800c006005400a8060029009c04b001e005000e0030046007804800a014c0060010019805004b00300190271035002602c809200201c8021002e00200140090030005401c008801800a801a050801407900320048014007804205400260488060
    (by decide +kernel) t h0 ht

private theorem part79 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 19750 ≤ q → q < 20000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 19750 250
    0x2e813100600180060028007814d005403c00d004000f0020007004c00600140060044004802600780320060074003001802a802406d802c042003c00480b5006821c00100540558030002013a0018006039006f005801c02c40d20098016004800403a806c00b400600800f000200360030098018001e00b801e00c00380050038003001e0af81020028010002000c00f0290016801c02dc054011003800c00be01b4004001011802900c6056000c070800600280d4006002c0020050013800e013808400501c601600380218086011803600a001a002804800b801800500c000f0028088000a050803c01500a20150014005001200c807205b40180098052002804e0060053002015c01880820178170021000c0aa000400700a20258042015801e05600e60028010033001600600c500201b000300a0007800e009016c046016001080780150030002801e01fc08c002008400d810600300900070006056007e017c008006806c017000a00b802802d006e08a00260120054004808800b800c0020024013800800480140020086006800e008802401e00240060008008001e00400e603b80060060042003003c049802801b8004
    (by decide +kernel) t h0 ht

private theorem part80 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 20000 ≤ q → q < 20250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 20000 250
    0x30000c0020154007803c0198072002002802e002005d002803b001400b00c802d80060100180010011000b0008042005800e0030018007400f000a010805c01801c00614004022002602200240020068005001205e009c002803a01b80fc006003e0268018001800c04c004800b011f008000a0198026003000e005001e01500f0016012e0038006017801002040df07a80a20010010033407e003001c02b0028038806f002814c0318018011800a005000401c80d6005006c005000c009001a05a0144009000800200120308054001806201d00e0050003000b01cc006001c025805402200300498064005003000b000801c800801a00a000d808e0048038069004600300180020072018802a00500840230012087806c02900a80038080015c12c003003c016800600c80ab00c01a2031803c0198104008002000c8094029809000c004e01500180280054014000c02b00460114166040803c02e80140040008009000800f000e03c810500f00ba005002008f025200100ee00500a00158016006807e03300240028064025800460f000e00880e6002001800a007e00e00500360038020805001c006e00500a4005001e00e005a
    (by decide +kernel) t h0 ht

private theorem part81 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 20250 ≤ q → q < 20500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 20250 250
    0x1000380020050002002c00201000028078021002c052803c006000a03780140508024007808c013801800a0104009006000e000600c002c0230204002804801200a2019812e006001e003800800880540108050003009a00500140050008006001402a00be0468014026400600100bb025009401080e6004801a00500b80030020005013a0080018078801e00c0160005000600fc0340030028041803200600bf0618213002008a00c001a00b001e00b003807f802a001004406900d2020804c006802c0268008028001a01f00820090018004010802e807800f802a01a801c00a000e00a0014004803401a000c049802805f000c011000a06901ae00801f200f8012027810e06380fc01f800800a803001082d8012003800a805000e80fe00300a600c005e02e000a00b005a002008e001000c02b80e604e002e0708042023002e044802a00300680018050001805003080540010016006001801c000f0258090003001e00600940328042005001c01e012c005003c0128004005010401b801c03f0012006003800701b305e00ca05b00e4009007a006000c0040045004001606d802c024804403e801c002804801bc10e0598018
    (by decide +kernel) t h0 ht

private theorem part82 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 20500 ≤ q → q < 20750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 20500 250
    0x38067005006c00d014e00d005405d004400a002200a80180020124013802000700180098006054802e013001c01b0030036c014018001e01b004403c000a007803c022800a00300820550012016005402580fc061806700c8008056008a014812c007000e005801f00c00940250156002800a0060008027802c016000802d000c00880240088056005802c00e800800780040040082055411601b002000c002c040c004004000c0128043052806a006000c003004600600c4025001e00d80060ad804600c0086012000e0098008007803f002000401e0034015000c04e011c011001e021004600600e0008004603b80f0007000c0140072005005c0038093010006802301080050014041000c0130064028803d005001002f804401b8100004800800500a8011800800b000c00f0022003807c007809e005003e007800800c003c01600b600f000c02f801e087012a012002a001007a049009e0078014018807602242ba0200018006800400b005c00300e4019c066005020400d006c00ac00400d80cc0070122016c024011400c00680ae055001802e80a8013800a011807e014000800301280268014002010600400f00410014
    (by decide +kernel) t h0 ht

private theorem part83 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 20750 ≤ q → q < 21000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 20750 250
    0xa002401e003c00f002400f0024069005c007002a00b009a00c003c00a004f0060014011c03a0018100005003c00f0024006000e0050012025826a01080260e480dc008400c050005a0368054006003002a8120005000807a801a001805000a801801b804600a803c050009e00d0018009002e030c012003800c007011e008808201580cc00d001003d8018003801807e002e00c017c00100240548058027002c011000a002010c00d001e079801c00481ac01380140010006015804600a00540360033019003c00200c804e0060026001a484000a0260024006006c037803a005809a0060156019803c0080060015004a042004000200bb003007400280080068094052808c03a005a00e01080018028002806e005005c0038058006003600f00f001c003000400040380018016001801480de00f801004500e402d002e02302240010176049809200a807600d80140a080d400a80640110008041000c003001c008001c00d000a0b1801601f804b01900100150044006000f0820030007800a006001600b801800600b60050074050808400601b4011805000b800c008002c002800c01b000800700b4004802801000460140022
    (by decide +kernel) t h0 ht

private theorem part84 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 21000 ≤ q → q < 21250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 21000 250
    0x2700ec00a801800500640a3000800900b605dc12c013000a0080054003804402a80140858022057000c007003f00a003c002801a02100560018312011008a0704026058802800f006c04d80220030050006001802d001800900ac01200680030046006005200f003a03f823c0018048006001403280ac005002a0010020049800c00480a401f8006037001f00f00300280018003803602e00a2023802400b804806d00a4007008200b002c0050024036001007b005300a000e022800c004800e034800802081b4002000a00180f8002800401b803800300b4033000802a8012084801405e80e4011004400b800800e40ae08c0064011818c00a002a003013a00b8006002000606780360158138012002c033802201c004600f000601b82d40248008005006e00e00280d8007c099001200480e0026801400c000e007002301600700078098005404c001000c00c000800681bc001808600300f608a00240010008015000c00b410200a000e010800600b0094020009e00b804e04e0004027002a00b0040002802400300120068054036403c03d006200c007600100cc01e01d602c80040088018017801c00e003e01e827c0108010
    (by decide +kernel) t h0 ht

private theorem part85 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 21250 ≤ q → q < 21500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 21250 250
    0x7803c01200e0003001400280500018014016803a00e803001e01200098100025801c006000600600f9003001000e813600f4008031800c00f003c00d801402b00901b6004600801ea00c016d00500ce0a0000800a815200e004c05a01a400101f800d00460020006002805600c0016012001803581f4001800c01f007004a802000700080578014008808e00a002603200b0040806f00b000a006000402500fc01a800400281000048008007000c02900a200780d401e801a05a007200f0012005801400800fa00d81680090014007800801501240198024004804e00e80780014022003003c00980c002b8034005008400200180068008007818600280500050014012000c00a80780080066016015a01b802a036801c0300020006004c00600380040153007805100d017e02a0014005001e07205b2003000800680080040010015000c01f0016004002a00f0047041007400b800c0010041017006f050003e02e00400078069018800c0fd008401c000a010003002e00d600380bc00f000c03d8050002010e01a802e01481b80090004058800c01c801e006005400f005a054000a00f0082003005000301d70090030033801c
    (by decide +kernel) t h0 ht

private theorem part86 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 21500 ≤ q → q < 21750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 21500 250
    0x6000a01d001000c0058023000c02780660020034003007802000240168040033400400a001c00900140058012024010000b003c005800c00600e601c0088049801a002000c00b8200002802a002001400a80a4066804e005000c00b004d0060136018005c002000a00f002801d801800e005800b8014089c030003005001b0010039c0280060140048002000300b0004002801e006002e010801b000601700840038118001000a004005001380780608022004805a00d401401f01cc007801802f401e01c0014007001001e00180230024007806000381de005008d075801402d002601683a8013800801b007400301000150012058800c02d004800f80f8003018401a8034011003a01b02c200300b40108018009801c00f026e054001800180a4001800c01a0010001801c02780a0006800805e8116007800c0110090005011c043807c00f8048048001e00200cc005001400580280030028010802602c023600401540130018003000401d80260570030002802a00c002c019c0ee0098006004802a048808400a802400c0018003002a005409800c829001b00a20398078040802a0770018007010a0018078048801e00d0018
    (by decide +kernel) t h0 ht

private theorem part87 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 21750 ≤ q → q < 22000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 21750 250
    0x27001a009003403e80f203e000f0118018060000c00e002e00200140050048029004d01981f800401e801e003401c80300150012039003c00f007e010805e004003e003005d00f0014041009e0018009005803c0050038004809c059c040002800c0060044005005400280540238032003003800a80a802d003c006403200600aa00c81e004300e6053000a01f00280088042003002c006000c0bd803407a8034006018600400b8009002a003001800f0024023010000d002601d004c00a000c02d00e2027801c004c01003b801c01b000600c01420060124001005a042800c01d0063040001e0350054001005000b003c004009601a016601f400800200940070030029801a008c00a050804201b800402700780188008006002e010003f021001006f001c00d001e00c8028034c00c002808200601e0002002c038c076018000400c00540a6017a001008400f017a0048066003020400980160088030012818400200640028114009808a00a000a0078030011019500f003803700a8006000802a801e02c82ac01c801c0180042003001f05e804800f009a0130006003800a028400e00d40ba002800c032c01800500a8005008a
    (by decide +kernel) t h0 ht

private theorem part88 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 22000 ≤ q → q < 22250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 22000 250
    0x3004b04681c6004801400200080618018020016c00a0082007002c03d002e00600130258078007005a0070026060000600300240018014011002c01080ea04c819500b004c004800604e005a00100aa030406e019006c03a007002700d7016008400e801400f000a04c800c001800c024010e00e0018090801806b803c01a802c004815e018801400280a00150038003800800d0134044011400400f1007801e015001800a801400a80c8010400c0100018041006d00a00b8006804400a00a000f0094021001a007806600f00c601d8014008801c053801000a002801a80420d20020015000f009006800a0046005008a01e800400a801600dc07801380540060056007802a005018c005800400b001800200140130004009801e025005c051004401e00ca017004004a00a8048804e01501c0009008a07f818c00400aa00701de01100a400180b400b0006013014403b801e0084036011001a195001c002003400600240138030038800a03b8004048001000b81b2004003c003802a020400a006005a011000a002801800300300168028025001000f007b001807800f001601e00b801c804c00200320078008026002c0040018
    (by decide +kernel) t h0 ht

private theorem part89 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 22250 ≤ q → q < 22500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 22250 250
    0x45c01a00a01280078014041802001e000c005800a021005e00ec05402702ec003000c00a0030002007801d000c05e80180018136024003c008000800b0018034801c08e800801f80680a7802401002840028030008401c00240a0013000401981de0388018007003002000280358008002007e0188028004400a01c8024007801e005001c03900ea01f800c027000c020812c005001404800b4007806000a80440560140002000e02500660090024011020c00e004200200540020018014000a05f80f605b801402e80440130020017001408c0030035002a004810100b802401c803400d0120047803000f0008013800e030000a005001a0040020001000e08b01140270057042000c067803700380be06e83a2003801801c002002f003c0060038002800e078402a00783c6001004c001803000b80cc013802200100a003f029600701b0002001e008801a003005c003001400180c800101090280008028011e00e009c01c80360370046006001600c005a0428038005804603740040158008017000c046003000f01f200e80140020042001801c0060114011803c0364006030806c036801800500040038268051009606fc03c
    (by decide +kernel) t h0 ht

private theorem part90 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 22500 ≤ q → q < 22750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 22500 250
    0x180d200701740078014042012c0698024028800c00e802a002800c00a00620050024026007600a80060298080005008404600060168042003001800c800c006008200a0062086801200d400c002038e0060090003c00401f8006032002801180640418046037802200200460060198012003c0108030001801607b803001800ab00a803204c009c053003200400be011002a011805000d8018004808a016801e058007804b0040039c0140230064003000401200100030038005c00c039800e0270010019802e002007000600a2086000a0444028004803c01700140050034008805a0a380ea032014800400b6004003c005809e00700280418010019c01e01d002401600080364142033000601c006e008019c010800800a815002640e2004005c009003a00fc01d001001206d80520084018005005003e000a06c80840188072008006601200120398087002803a00500d4005001807b8136002803c02a00fc002801c0080008070823400a8038009002a00d805c0050062010001400c00060138006048805400b001800300d20700014005013800600aa044804800700e8007800c007001e0180018002802002d4010001005a
    (by decide +kernel) t h0 ht

private theorem part91 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 22750 ≤ q → q < 23000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 22750 250
    0x1802d00a0096005c1f8002002e05a004200701f60050034002800600e0005022802c093002a01e0200003006c01881420108014003003c068007e006800c00a003e004400e037003c00f8014001001800701590010004014004600300660030102003802400c0044005019a038801a00700680060060002000a01080160020018032000c016807e00f8024014000a05a005400780eb00500080250085007000600600d400281e600d0010007000c022002800d805a00c000801940d802080600050054003004200380fc012001403d0010015002c06e808c07b001601601a201080180030070033000c006002a01c808b09000b400c802404800a800200a4012001c0058006027811a0930018005013000501ce03e8030007801a005001801d001802d000400f000e00f002400b00ee007004601e0058002007e00b0028003802602d80a0009802c03c001401600600018270002000a004803804c000c014005c03c00240098096006005601a00960048014026406c01900f300c000a027c0a2023001000f0032001008a018805a009008401a005e017005c006801a006000a00b01ba03f00ee050002e002009802100bc0b2003a
    (by decide +kernel) t h0 ht

private theorem part92 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 23000 ≤ q → q < 23250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 23000 250
    0x8b006a03c000800b000e0078020009806c00600b9007003a02100460230068002800e020007401a001d005800c004008a02000280060018055009600201300528006066c0160080004002003c00501c001b0076064800808b002800f00840060018006815600c011c023c00a062001c004809004780c400b802000601e2033001c0190008002038a02d8010066802c005808c00100280b200340080046082001e01d000c001009400680c004100aa005800c027001400f01680210034015401400700ec018003a0060042002005200f001500b00ea020803c00500d200d000805200120090044003803401c80ea00f010a011802200a003400e001e00c809000e8098006804401c0018007800c003804c05b800e091000c00c005d01e8006001001801680fc007002a0048056007803401b0008031800801c009c03f80100050086006000a02f002c01b00260028208043000a00181a8023000c002004200a804600f015b003009004281da001002802300220144056024007600a00e4007801405b00180378116006005605e801a00e001a01e01ec00a014c034000804a800a00a002e00d0020062404a001803e006008401200a0
    (by decide +kernel) t h0 ht

private theorem part93 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 23250 ≤ q → q < 23500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 23250 250
    0x500b9002803c028804801f007800300360028084048816801e005c031801e01e001001e003a02b8028005812000901c803c801c0120082003000e045803400c801400300880170006005403a019802603d00e4029401a01b807000a00240220134039008c00f000a01f400c003001801980fe00a80460040010002801200b80240298076019001802b8008006007e005807800d0006013802e0050034015004404d00d80060020006000e072002806b8042007007c004809e005000e020004e01700ec02581cc009800c003008c01b400c00d8026001000c03400cc0e5808f01300320388120003001c002804401e003c002006c012002800500260010039021801e093001800d010a0318082003802e05d004e02b800a0058008004001e001003a052801e04c000600b806e009003c010005a0030024015002a069002000d804400800300348134006002207d006e004013800900220078084001803000a007800480e800b000c0030034048405a0054068026803600c0104012002d003000500600f206180640088012047800804b8054005011001400360170114019804c014012a00680f2025002c014000a03f419a0018008
    (by decide +kernel) t h0 ht

private theorem part94 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 23500 ≤ q → q < 23750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 23500 250
    0x34000803200620050016002000e01f802e03c00980060040006800405d823c012006001500cc0028078001803202c00d20900022020001a037800c019800e01a80f4040006003c002e006800801500ce00b009a006006e027002a02d023200280b7068801a005003c009800c00900a000e80b400d0024001801a00f0030013828000280a800a825c01200180048008001001e013005e007802003780140120038009005400a00640228188005800600481a201200bc005c01200381be00600180be000a049004400b00e2007806a03200080068186098804e00200dc006002e045002a02a017400c005000b802400500600030054038400c03180200058168011807c00a00280028085001800400300aa004004e005005a006001401a01e8018000e003000c00a0004027001e010012a00c801400a8056016000c00f00300c6006e008007206182fa04c800c0280010002005e009800c016800800a800c02d8052006011e001003c00600b806f801e0038090013801800200be00c80180048018023807f00f0032015002a00a8054069001400b009a002004e007802802a0018072803e07980e000fc0480208030005003c00e8018
    (by decide +kernel) t h0 ht

private theorem part95 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 23750 ≤ q → q < 24000 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 23750 250
    0x52003c05b012c087001001480c000e804002100e0005001e007003c03180140a4001400a00b9016001401e806c01080060210008035801e01c003c003001a028800e0010018005005400a003a007001c0050117018800404b0048002018401b804801101b80330018006800e00f802c0070048054003403f000c02a00b00464010007017c001800a012006203c002a0310014001803600f000c056801400480e604a42a8002804005e001800f003003500ca006c00400d80de03f003602d0014026000401f8190007803200e001800a805005e8058002006e01d803200300220020048019800c003001400200b4011802100400060218044001036c008000800400f0005004c03f411c069007001e000c007008a01380660020028005001e010001e01200780110008006016505b0042001801800780b400c000e0028012020801e003005702b0186006000c00580b605a007e006000800c82ee00980100018030006008c02e003e03a00160420030003001e004801800d003202b8014015001800a8184005002c0230042018803602e800e0140082005001e02600da012801200a80d2006001403f001000180fc00e006c037003a
    (by decide +kernel) t h0 ht

private theorem part96 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 24000 ≤ q → q < 24250 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 24000 250
    0x3a010a003807200400ea002801a016800801b80a2039001e0070058003803c003003e005005c02e01b0007800c0068118027001c00d002400400140180006055003800300340168108031003c01781340198020020802e00b816f0100014001805c00a803c00f003e00500be02d00a600a00d2010001e015000613600180118078002808c05780100148010002805800b403401a02bb003004202e800e00f00220090016005401800500f401f002203980ba00c01400028096001008000c0008006014c02d00c201c80540040030003000c0078147005002000ac02208d00f4002800c00300be002007800a807b09880240078060002002800d80b0003001801b005a00680580438078001005a005006c03e802c00980da003020001e000800300c603840300248040002800800d0024003001403a80f40c1801a011003200c022c00b80a402f801801880fa00900100798046009002401e00060050046007800c00600a601b018c0138018011802402a0102013009f002800c055002401300200050008002005600280f202c00480018074029010800dc038011004200981a70b2800601d0010002001e004001401dc0d5028000c
    (by decide +kernel) t h0 ht

private theorem part97 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 24250 ≤ q → q < 24500 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 24250 250
    0x2b000c0108012014004200901d709c000803f8040006001600980d6005000c00d803c0038034003001e0060050006000a00a008c0230010007800400b012a013802c06dc00c091000c041006a001003001e0157049800a004002e00a011400200be060400c00f006a02100180348046009007a01d001c036801a00d802200f0038013400c00b000f04b001e00200600618058004804c003002802b000e00a00b00088018005000c00600500660024005803a03d018c0150030035000a00600140294016045819e00e800c041007600e001e00700b400c007a01080ae006009c002800a01580a80398054002000400b802803f00320ab80b000b812c002802c00c002e007001402a00d100c001e00e006802a81ee022002c004005800600ca024002800781380320004009001c0150006007818900a0012007007404c8016002007800a80a0010002a0230040044801801d0064000c03002302000088184019800c001801200200c004d805404b006a02a82a200a800a0198038006002a0030002003009003100080290048005001a03b804802e00ae05f0016010801e0168008072002e00c801400e004800a80e4003001e0190018
    (by decide +kernel) t h0 ht

private theorem part98 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 24500 ≤ q → q < 24750 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 24500 250
    0xa006002d00b404c0456051001a002008804e806807380d000d00200048008018c01400c001802d8186006806c02b8145002819e006003005e005a04e0114005002a0be801401403560088154011806c03e005402680180328056037801000f00220018172002007e01e00860038076003001803c00f6038801c00980f80244028011001f0060024012c00600f000c00800bd010801a01d007801680060228004009000c00280e3018007c022000800a00dc00f001c020004a0048147006002804e006e0010010024003601380a8041803000a801000f0084002007600c009400a0054007000a05b403c00500180078034027806e002001c01a00fb002001c00300460070126012005400201c200e00b602e808c036c02103c002400e0052002003801b0078011000406780a000c003e015000804580500140030015000a00881b801080d202780ea0080014001007800f000800d012c0120150001806c05800b400a001800200c600900360060054003809c00f000800a80180068032065001402700380198008040012800e008209d801e0570052005807e03100280ec802600300d207f80720310078002001404b800e0540042
    (by decide +kernel) t h0 ht

private theorem part99 (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i) :
    ∀ q : ℕ, 24750 ≤ q → q < 24999 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
  checked_block 24750 249
    0xa037022c01c0084021004e034808a0360014013805c0068176004809605e002800e802a006000800300eb00280580010026018816e0288024036007600f00a800f0012003006801e00db0370010083800a0e28037002805004c000c00600280410054003801e0320066008007001600c803100ba009802a03b001c04100f0004004e0210008034803c00a0023015014000680b4007800c0430004005804601f00780060054006001402400300138106014002000c006e076012e01d8056001003c01680240028018028002a033001204f000c008801000a80240600036008800c00b8006001022400480dc00a80f400f009000300ca0060034002801c00c801a01fc0e605e016c00c005001100120184030002001002f814a00a0098003017c0050042008c00c04f00ca0208062002c030007005a066005c00880c102a80070294008014002c08f00080600014054002e00480100118078003008700800120428018006008e00f00fa0020014002800a006010400f005402100b400b0004021001e03a00a400c001b008003c022400a001803c00a80a0010801c0020026011000a078003c002000a002804203200f4006005e
    (by decide +kernel) t h0 ht

/-- Every modulus 5,9,...,99997 and every index. -/
theorem small_meetings (t : ℕ → ℕ) (h0 : t 0 = 1) (ht : ∀ i, t (i+1) = t i ^ 3 + t i)
    (p : ℕ) (hp : 5 ≤ p) (h4 : p % 4 = 1) (hl : p ≤ 100000) (j : ℕ) : ¬ p^2 ∣ t j := by
  have h : ∀ q : ℕ, 0 ≤ q → q < 24999 → ∀ j, ¬ (4*q+5)^2 ∣ t j :=
    (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate 
      (part0 t h0 ht) (concatenate 
      (part1 t h0 ht) 
      (part2 t h0 ht))) (concatenate 
      (part3 t h0 ht) (concatenate 
      (part4 t h0 ht) 
      (part5 t h0 ht)))) (concatenate (concatenate 
      (part6 t h0 ht) (concatenate 
      (part7 t h0 ht) 
      (part8 t h0 ht))) (concatenate 
      (part9 t h0 ht) (concatenate 
      (part10 t h0 ht) 
      (part11 t h0 ht))))) (concatenate (concatenate (concatenate 
      (part12 t h0 ht) (concatenate 
      (part13 t h0 ht) 
      (part14 t h0 ht))) (concatenate 
      (part15 t h0 ht) (concatenate 
      (part16 t h0 ht) 
      (part17 t h0 ht)))) (concatenate (concatenate 
      (part18 t h0 ht) (concatenate 
      (part19 t h0 ht) 
      (part20 t h0 ht))) (concatenate (concatenate 
      (part21 t h0 ht) 
      (part22 t h0 ht)) (concatenate 
      (part23 t h0 ht) 
      (part24 t h0 ht)))))) (concatenate (concatenate (concatenate (concatenate 
      (part25 t h0 ht) (concatenate 
      (part26 t h0 ht) 
      (part27 t h0 ht))) (concatenate 
      (part28 t h0 ht) (concatenate 
      (part29 t h0 ht) 
      (part30 t h0 ht)))) (concatenate (concatenate 
      (part31 t h0 ht) (concatenate 
      (part32 t h0 ht) 
      (part33 t h0 ht))) (concatenate 
      (part34 t h0 ht) (concatenate 
      (part35 t h0 ht) 
      (part36 t h0 ht))))) (concatenate (concatenate (concatenate 
      (part37 t h0 ht) (concatenate 
      (part38 t h0 ht) 
      (part39 t h0 ht))) (concatenate 
      (part40 t h0 ht) (concatenate 
      (part41 t h0 ht) 
      (part42 t h0 ht)))) (concatenate (concatenate 
      (part43 t h0 ht) (concatenate 
      (part44 t h0 ht) 
      (part45 t h0 ht))) (concatenate (concatenate 
      (part46 t h0 ht) 
      (part47 t h0 ht)) (concatenate 
      (part48 t h0 ht) 
      (part49 t h0 ht))))))) (concatenate (concatenate (concatenate (concatenate (concatenate 
      (part50 t h0 ht) (concatenate 
      (part51 t h0 ht) 
      (part52 t h0 ht))) (concatenate 
      (part53 t h0 ht) (concatenate 
      (part54 t h0 ht) 
      (part55 t h0 ht)))) (concatenate (concatenate 
      (part56 t h0 ht) (concatenate 
      (part57 t h0 ht) 
      (part58 t h0 ht))) (concatenate 
      (part59 t h0 ht) (concatenate 
      (part60 t h0 ht) 
      (part61 t h0 ht))))) (concatenate (concatenate (concatenate 
      (part62 t h0 ht) (concatenate 
      (part63 t h0 ht) 
      (part64 t h0 ht))) (concatenate 
      (part65 t h0 ht) (concatenate 
      (part66 t h0 ht) 
      (part67 t h0 ht)))) (concatenate (concatenate 
      (part68 t h0 ht) (concatenate 
      (part69 t h0 ht) 
      (part70 t h0 ht))) (concatenate (concatenate 
      (part71 t h0 ht) 
      (part72 t h0 ht)) (concatenate 
      (part73 t h0 ht) 
      (part74 t h0 ht)))))) (concatenate (concatenate (concatenate (concatenate 
      (part75 t h0 ht) (concatenate 
      (part76 t h0 ht) 
      (part77 t h0 ht))) (concatenate 
      (part78 t h0 ht) (concatenate 
      (part79 t h0 ht) 
      (part80 t h0 ht)))) (concatenate (concatenate 
      (part81 t h0 ht) (concatenate 
      (part82 t h0 ht) 
      (part83 t h0 ht))) (concatenate 
      (part84 t h0 ht) (concatenate 
      (part85 t h0 ht) 
      (part86 t h0 ht))))) (concatenate (concatenate (concatenate 
      (part87 t h0 ht) (concatenate 
      (part88 t h0 ht) 
      (part89 t h0 ht))) (concatenate 
      (part90 t h0 ht) (concatenate 
      (part91 t h0 ht) 
      (part92 t h0 ht)))) (concatenate (concatenate 
      (part93 t h0 ht) (concatenate 
      (part94 t h0 ht) 
      (part95 t h0 ht))) (concatenate (concatenate 
      (part96 t h0 ht) 
      (part97 t h0 ht)) (concatenate 
      (part98 t h0 ht) 
      (part99 t h0 ht))))))))
  have e := h ((p-5)/4) (by omega) (by omega) j
  rwa [show 4*((p-5)/4)+5=p by omega] at e

/-- All indices, including index zero. Even the composite moduli in this
progression have been checked. -/
theorem small_squares (p : ℕ) (hp : 5 ≤ p) (h4 : p % 4 = 1) (hl : p ≤ 100000) (n : ℕ) :
    ¬ p^2 ∣ a n := by
  intro hd
  cases n with
  | zero =>
    have e : p ∣ 1 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
    exact (by omega : p ≠ 1) (Nat.dvd_one.mp e)
  | succ i =>
    let t (j : ℕ) := (fun x : ℕ => x^3+x)^[j] 1
    have ht (j : ℕ) : t (j+1) = t j ^ 3 + t j := Function.iterate_succ_apply' _ _ _
    apply small_meetings t rfl ht p hp h4 hl (i+1+1)
    rw [ht, show t (i+1)^3+t (i+1) = t (i+1)*a (i+1) by
      rw [square_orbit t rfl ht];ring]
    exact dvd_mul_of_dvd_right hd _

theorem large_square {p n : ℕ} (hp : p.Prime) (hd : p^2 ∣ a n) :
    100000 < p ∧ p % 4 = 1 ∧
    3*n+1 + (if p%8 = 1 then 3 else 0) + (if p%3 = 1 then 6 else 0) ≤ p := by
  have div : p ∣ a n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
  have pm := prime_divisor_mod_four hp div
  have p5 : 5 ≤ p := by have := hp.two_le; omega
  exact ⟨lt_of_not_ge (fun h => small_squares p p5 pm h n hd),pm,hit_bound hp div⟩

/-- Look one step back in the odd cubic orbit, over the residue ring. -/
theorem terminal {p i : ℕ} :
    p^2 ∣ a (i+1) ↔
      ∃ v : ZMod (p^2), v^3-v+1=0 ∧
        ((fun x : ZMod (p^2) => x^3+x)^[i] 1)^2+v^2 = 0 := by
  let t (j : ℕ) := (fun x : ℕ => x^3+x)^[j] 1
  have ht (j : ℕ) : t (j+1) = t j ^ 3 + t j := Function.iterate_succ_apply' _ _ _
  have red (j : ℕ) : (t j : ZMod (p^2)) = (fun x : ZMod (p^2) => x^3+x)^[j] 1 := by
    induction j with
    | zero => exact Nat.cast_one
    | succ j ih =>
      rw [ht,Function.iterate_succ_apply']
      push_cast
      rw [ih]
  rw [← ZMod.natCast_eq_zero_iff,square_orbit t rfl ht,ht]
  push_cast
  rw [red]
  exact lift_root_iff _

/-- Nonsquare discriminant. There is only one possible lifted cubic root. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p%4 = 1 → ¬ IsSquare (-23 : ZMod p) →
    ∀ v : ZMod (p^2), v^3-v+1 = 0 →
      (∀ w : ZMod (p^2), w^3-w+1 = 0 → w = v) →
      ∀ i : ℕ, 3*(i+1)+1 + (if p%8 = 1 then 3 else 0) + (if p%3 = 1 then 6 else 0) ≤ p →
        ((fun x : ZMod (p^2) => x^3+x)^[i] 1)^2+v^2 ≠ 0

/-- Split primes. Only primes with three distinct cubic roots modulo p
can give a forbidden value in the square discriminant case. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p%4 = 1 → IsSquare (-23 : ZMod p) →
    (∃ u w z : ZMod p, u^3-u+1=0 ∧ w^3-w+1=0 ∧ z^3-z+1=0 ∧ w≠z ∧ w≠u ∧ z≠u) →
    ∀ v : ZMod (p^2), v^3-v+1 = 0 →
      ∀ i : ℕ, 3*(i+1)+1 + (if p%8 = 1 then 3 else 0) + (if p%3 = 1 then 6 else 0) ≤ p →
        ((fun x : ZMod (p^2) => x^3+x)^[i] 1)^2+v^2 ≠ 0

theorem main : H1 → H2 → type_of% @OeisA231830.conjecture := by
  intro single split n
  cases n with
  | zero => exact squarefree_one
  | succ i =>
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    rw [← sq] at hd
    obtain ⟨pl,pm,b⟩ := large_square hp hd
    obtain ⟨v,hv,he⟩ := terminal.mp hd
    have p5 : 5 ≤ p := by omega
    have p23 : p ≠ 23 := by omega
    let _ : Fact p.Prime := ⟨hp⟩
    let r := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    have root (x : ZMod (p^2)) (hx : x^3-x+1=0) : (r x)^3-r x+1=0 := by
      simpa only [map_add,map_sub,map_one,map_pow,map_zero] using congrArg r hx
    by_cases h : IsSquare (-23 : ZMod p)
    · obtain ⟨w,z,rest⟩ := cubic_extras p5 p23 _ (root v hv) h
      exact split p hp pl pm h ⟨r v,w,z,root v hv,rest⟩ v hv i b he
    · have un := (cubic_disc p5 p23 _ (root v hv)).mpr h
      exact single p hp pl pm h v hv
        (fun w hw => unique_lift p5 p23 w v hw hv (un _ (root w hw))) i b he

end OMA.R_OeisA231830_conjecture_R3
