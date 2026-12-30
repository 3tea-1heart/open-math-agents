import OMAReductions.R_mo_203696_R1_H1_R1_H1_R1
import Mathlib

-- Step mo-203696.R1.H1.R1.H1.R1.H1
-- Credit: @deetilya
-- Discrete large sieve for high reduced denominators, using the split of @bravehon8690.

open Finset AddChar ZMod ComplexConjugate
noncomputable section
namespace Sieve203696
variable {G : ℕ} [NeZero G]
def F (A : Finset ℕ) (c : ℕ → ℂ) (t : ZMod G) :=
  ∑ x ∈ A, c x * stdAddChar ((x : ZMod G)*t)
set_option maxHeartbeats 1000000 in
lemma energy (A : Finset ℕ) (h : ∀ x ∈ A, x < G) (c : ℕ → ℂ) :
    ∑ t : ZMod G, ‖F A c t‖^2 = (G:ℝ) * ∑ x ∈ A, ‖c x‖^2 := by
  apply Complex.ofReal_inj.mp
  have orth (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      (∑ r : ZMod G, stdAddChar (((x:ZMod G)-(y:ZMod G))*r)) = if x = y then (G:ℂ) else 0 := by
    split_ifs with e
    · simp [e, ZMod.card]
    · have ne : (x:ZMod G) ≠ (y:ZMod G) := by
        intro he
        apply e
        have hh := congrArg ZMod.val he
        rwa [val_natCast_of_lt (h x hx), val_natCast_of_lt (h y hy)] at hh
      exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar G (sub_ne_zero.mpr ne))
  simp only [F, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul,
    ← AddChar.map_neg_eq_conj, sum_mul_sum]
  have term (x y : ℕ) (r : ZMod G) :
      c x * stdAddChar ((x:ZMod G)*r) * (conj (c y) * stdAddChar (-((y:ZMod G)*r))) =
        c x * conj (c y) * stdAddChar (((x:ZMod G)-(y:ZMod G))*r) := by
    rw [sub_mul, sub_eq_add_neg, map_add_eq_mul]
    ring
  simp only [term]
  rw [sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single_of_mem x hx]
  · rw [orth x x hx hx, if_pos rfl, Complex.ofReal_natCast, ← Complex.mul_conj]
    ring
  · intro y hy hn
    rw [orth x y hx hy, if_neg (Ne.symm hn), mul_zero]

def P (A : Finset ℕ) (t : ZMod G) := F A (fun _ => 1) t
def D (A : Finset ℕ) (W : ℕ) (t : ZMod G) :=
  2 * ‖P A t‖^2 + 2 * ((W:ℝ)*‖P A (t+1) - P A t‖)^2

set_option maxHeartbeats 1000000 in
lemma window (A : Finset ℕ) (W : ℕ) (t : ZMod G) :
    (W:ℝ)*‖P A t‖^2 ≤ ∑ j ∈ range W, D A W (t+(j:ZMod G)) := by
  let f := fun i : ℕ => P A (t+(i:ZMod G))
  let d := fun i : ℕ => ‖f (i+1) - f i‖
  let s := ∑ i ∈ range W, (d i)^2
  have point (j : ℕ) (hj : j ∈ range W) :
      ‖P A t‖^2 ≤ 2 * ‖f j‖^2 + 2 * (W:ℝ)*s := by
    have ht : ‖f j - f 0‖ ≤ ∑ i ∈ range j, d i := by
      rw [← sum_range_sub f j]
      exact norm_sum_le _ _
    have hh : (∑ i ∈ range j, d i)^2 ≤ (j:ℝ) * ∑ i ∈ range j, d i ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) d
    have h1 : ‖f j - f 0‖^2 ≤ (W:ℝ)*s :=
      (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (hh.trans (mul_le_mul
        (by exact_mod_cast (mem_range.mp hj).le)
        (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
          (fun _ _ _ => sq_nonneg _)) (by positivity) (by positivity)))
    have h2 := norm_sub_norm_le (f 0) (f j)
    rw [norm_sub_rev] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg (f 0)) (sub_le_iff_le_add'.mp h2) 2
    have he : f 0 = P A t := by simp [f]
    rw [← he]
    nlinarith [sq_nonneg (‖f j‖ - ‖f j - f 0‖)]
  have h := sum_le_sum point
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  refine h.trans_eq ?_
  simp only [D,sum_add_distrib, mul_pow, ← mul_sum, f, s, d, Nat.cast_add, Nat.cast_one, add_assoc]
  ring

set_option maxHeartbeats 1000000 in
lemma total (A : Finset ℕ) (W : ℕ) (hw : 0 < W) (h : ∀ x ∈ A, 8*x*W ≤ G) :
    ∑ t : ZMod G, D A W t ≤ 10 * G * (A.card:ℝ) := by
  have hx : ∀ x ∈ A, x < G := by
    intro x ha
    have := h x ha
    have hg := NeZero.pos G
    nlinarith
  let c := fun x : ℕ => (W:ℂ) * (stdAddChar (x : ZMod G) - 1)
  have hc (x : ℕ) (ha : x ∈ A) : ‖c x‖^2 ≤ 4 := by
    let z : ℂ := 2 * Real.pi * Complex.I * x / G
    have hg : (0:ℝ) < G := by exact_mod_cast NeZero.pos G
    have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
    have hz : (W:ℝ)*‖z‖ ≤ 1 := by
      simp only [z,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos, Complex.norm_I,mul_one,Complex.norm_ofNat]
      rw [← mul_div_assoc, div_le_iff₀ hg, one_mul]
      have h' : (8:ℝ)*x*W ≤ G := by exact_mod_cast h x ha
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four
        (show 0 ≤ (x:ℝ)*W by positivity)]
    have he := Complex.norm_exp_sub_one_le (x:=z) (by nlinarith [norm_nonneg z])
    have : ‖c x‖ ≤ 2 := by
      simp only [c,norm_mul, Complex.norm_natCast, stdAddChar_apply,toCircle_natCast]
      change (W:ℝ) * ‖Complex.exp z - 1‖ ≤ 2
      nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) W)]
    nlinarith [norm_nonneg (c x)]
  have hd (t : ZMod G) : (W:ℝ)*‖P A (t+1) - P A t‖ = ‖F A c t‖ := by
    rw [← Complex.norm_natCast, ← norm_mul]
    congr 1
    simp only [P, F, c, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_add, mul_one, map_add_eq_mul]
    ring
  simp only [D,hd,sum_add_distrib,← mul_sum]
  simp only [P,energy A hx]
  have hle := sum_le_card_nsmul A (fun x => ‖c x‖^2) 4 hc
  simp only [nsmul_eq_mul] at hle
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) G)]

def tick (G : ℕ) (p : ℕ × ℕ) := p.2 * (G / p.1)
def tag (p : ℕ × ℕ) := p.2.gcd p.1
set_option maxHeartbeats 1000000 in
lemma pack {S : Finset (ℕ × ℕ)} {Q W B : ℕ}
    (hG : Q*Q*W ≤ G)
    (hs : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ Q ∧ p.2 < p.1 ∧ p.1 ∣ G ∧ tag p < B)
    (u : ZMod G → ℝ) (hu : ∀ t, 0 ≤ u t) :
    ∑ p ∈ S, ∑ j ∈ range W, u ((tick G p : ZMod G) + (j : ZMod G)) ≤
      (B:ℝ) * ∑ t, u t := by
  let e := fun a : (ℕ × ℕ) × ℕ => (tag a.1, ((tick G a.1 + a.2 : ℕ) : ZMod G))
  have base (p) (hp : p ∈ S) : tick G p * p.1 = p.2 * G := by
    rw [tick, mul_assoc, Nat.div_mul_cancel (hs p hp).2.2.2.1]
  have sep (p q) (hp : p ∈ S) (hq : q ∈ S) (lt : tick G p < tick G q) :
      tick G p + W ≤ tick G q := by
    have hpos := Nat.mul_pos (hs p hp).1 (hs q hq).1
    have aux (a b) (ha : a ∈ S) :
        tick G a * (a.1*b) = (a.2*b)*G := by rw [← mul_assoc,base a ha]; ring
    have h := Nat.mul_lt_mul_of_pos_right lt hpos
    rw [aux p q.1 hp, mul_comm p.1 q.1, aux q p.1 hq] at h
    have hl := Nat.lt_of_mul_lt_mul_right h
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [add_mul, aux p q.1 hp,mul_comm p.1 q.1, aux q p.1 hq]
    have h1 := Nat.mul_le_mul_right G hl
    rw [Nat.succ_mul] at h1
    have h2 := (Nat.mul_le_mul_right W (Nat.mul_le_mul (hs q hq).2.1 (hs p hp).2.1)).trans hG
    rw [mul_comm W]
    exact (Nat.add_le_add_left h2 _).trans h1
  have small (p) (hp : p ∈ S) (j) (hj : j ∈ range W) : tick G p + j < G := by
    obtain ⟨hm,hq,hr,_,_⟩ := hs p hp
    have h1 := (Nat.mul_le_mul_right W (hq.trans (Nat.le_mul_of_pos_right Q (hm.trans_le hq)))).trans hG
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le p.1)
    rw [add_mul, base p hp, mul_comm G p.1]
    have h2 := Nat.mul_le_mul_right G hr
    rw [Nat.succ_mul] at h2
    rw [mul_comm j]
    exact (Nat.add_lt_add_left ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hm).trans_le h1) _).trans_le h2
  have inj : Set.InjOn e ↑(S ×ˢ range W) := by
    rintro ⟨p,i⟩ ha ⟨q,j⟩ hb he
    obtain ⟨hp,hi⟩ := mem_product.mp ha
    obtain ⟨hq,hj⟩ := mem_product.mp hb
    have ht : tag p = tag q := congrArg Prod.fst he
    have eq : tick G p + i = tick G q + j := by
      have h := congrArg (fun a : ℕ × ZMod G => a.2.val) he
      simpa only [e, val_natCast_of_lt (small p hp i hi), val_natCast_of_lt (small q hq j hj)] using h
    have h0 : tick G p = tick G q := by
      have hi' : i < W := mem_range.mp hi
      have hj' : j < W := mem_range.mp hj
      rcases lt_trichotomy (tick G p) (tick G q) with l|l|l
      · have := sep p q hp hq l; omega
      · exact l
      · have := sep q p hq hp l; omega
    have hgcd (a) (ha : a ∈ S) :
        (tick G a).gcd G = tag a * (G/a.1) := by
      unfold tick tag
      exact (congrArg (Nat.gcd (a.2 * (G/a.1))) (Nat.mul_div_cancel' (hs a ha).2.2.2.1).symm).trans
        (Nat.gcd_mul_right _ _ _)
    have h := congrArg (fun x => Nat.gcd x G) h0
    change (tick G p).gcd G = (tick G q).gcd G at h
    rw [hgcd p hp,hgcd q hq,ht] at h
    have hd := Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right q.2 (hs q hq).1) h
    have hm := Nat.mul_div_cancel' (hs p hp).2.2.2.1
    rw [hd] at hm
    have hpos : 0 < G/q.1 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos G) (hs q hq).2.2.2.1) (hs q hq).1
    have he1 := Nat.eq_of_mul_eq_mul_right hpos (hm.trans (Nat.mul_div_cancel' (hs q hq).2.2.2.1).symm)
    have hij : i = j := by omega
    unfold tick at h0
    rw [hd] at h0
    exact Prod.ext (Prod.ext he1 (Nat.eq_of_mul_eq_mul_right hpos h0)) hij
  have sub : (S ×ˢ range W).image e ⊆ range B ×ˢ (univ : Finset (ZMod G)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (hs _ (mem_product.mp ha).1).2.2.2.2, mem_univ _⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun a : ℕ × ZMod G => u a.2) sub
    (fun a _ _ => hu a.2)
  rw [sum_image inj,sum_product,sum_product] at h
  simpa only [e,Nat.cast_add,sum_const,card_range,nsmul_eq_mul] using h

set_option maxHeartbeats 1000000 in
theorem sieve {S : Finset (ℕ × ℕ)} {Q W B : ℕ}
    (A : Finset ℕ) (hw : 0 < W) (hG : Q*Q*W ≤ G)
    (ha : ∀ x ∈ A, 8*x*W ≤ G)
    (hs : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ Q ∧ p.2 < p.1 ∧ p.1 ∣ G ∧ tag p < B) :
    (W:ℝ) * ∑ p ∈ S, ‖P A (tick G p : ZMod G)‖^2 ≤
      (B:ℝ) * (10 * G * (A.card:ℝ)) := by
  rw [mul_sum]
  exact (sum_le_sum (fun p _ => window A W (tick G p : ZMod G))).trans
    ((pack hG hs (D A W) (fun t => by unfold D; positivity)).trans
      (mul_le_mul_of_nonneg_left (total A W hw ha) (Nat.cast_nonneg _)))

set_option maxHeartbeats 1000000 in
lemma phase {m : ℕ} [NeZero m] (h : m ∣ G) (r : ZMod m) (x : ℕ) :
    stdAddChar ((x:ZMod m)*r) =
      stdAddChar ((x:ZMod G)*(tick G (m,r.val) : ZMod G)) := by
  have h1 : (x:ZMod m)*r = ((x*r.val : ℕ) : ZMod m) := by simp
  have h2 : (x:ZMod G)*(tick G (m,r.val) : ZMod G) =
      ((x*(r.val*(G/m)) : ℕ) : ZMod G) := by simp [tick]
  rw [h1,h2,stdAddChar_apply,stdAddChar_apply,toCircle_natCast,toCircle_natCast]
  congr 1
  push_cast
  have hg : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  apply (div_eq_div_iff hm hg).2
  have he : (m:ℂ)*↑(G/m) = G := by exact_mod_cast Nat.mul_div_cancel' h
  rw [← he]
  ring

set_option maxHeartbeats 1000000 in
lemma words (j : ℕ) : ∃ A : Finset ℕ, A.card = 2^j ∧ ∀ x ∈ A,
    x < 3^j ∧ ∃ s : Finset ℕ, (∀ i ∈ s, i < j) ∧ x = ∑ i ∈ s, 3^i := by
  induction j with
  | zero => exact ⟨{0}, by simp, by simp; exact ⟨∅, by simp⟩⟩
  | succ j ih =>
    obtain ⟨A,ha,hx⟩ := ih
    let B := A.image (fun x => x+3^j)
    have hd : Disjoint A B := by
      rw [disjoint_left]
      intro x h h'
      obtain ⟨y,_,rfl⟩ := mem_image.mp h'
      have := (hx _ h).1
      omega
    refine ⟨A ∪ B, ?_, ?_⟩
    · have hb : B.card = A.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
      rw [card_union_of_disjoint hd,hb,ha,pow_succ]; omega
    intro x h
    rcases mem_union.mp h with h|h
    · obtain ⟨lt,s,hs,e⟩ := hx _ h
      exact ⟨by rw [pow_succ]; omega,s,fun i hi => Nat.lt_succ_of_lt (hs i hi),e⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨lt,s,hs,e⟩ := hx _ hy
      refine ⟨by rw [pow_succ]; omega,insert j s,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · omega
        exact Nat.lt_succ_of_lt (hs i hi)
      · rw [sum_insert (fun h => (Nat.lt_irrefl j) (hs j h)),← e,add_comm]

/-- The distribution obtained by reducing uniform words modulo m. -/
def mass {m : ℕ} (A : Finset ℕ) (x : ZMod m) : ℝ :=
  ∑ _a ∈ A.filter (fun a : ℕ => (a : ZMod m) = x), (A.card : ℝ)⁻¹

set_option maxHeartbeats 1000000 in
lemma mass_one {m : ℕ} [NeZero m] (A : Finset ℕ) (ha : 0 < A.card) :
    ∑ x : ZMod m, mass A x = 1 := by
  unfold mass
  rw [sum_fiberwise A (fun a : ℕ => (a : ZMod m)) (fun _ => (A.card : ℝ)⁻¹)]
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

set_option maxHeartbeats 1000000 in
lemma mass_support {m k j : ℕ} [NeZero m] (A : Finset ℕ) (hj : j ≤ k/2)
    (hw : ∀ a ∈ A, a < 3^j ∧ ∃ s : Finset ℕ, (∀ i ∈ s, i < j) ∧ a = ∑ i ∈ s, 3^i)
    (x : ZMod m) (hx : mass A x ≠ 0) :
    ∃ s : Finset (Fin k), (∀ i ∈ s, i.val < k/2) ∧
      x = ∑ i : Fin k, if i ∈ s then (3 : ZMod m)^i.val else 0 := by
  unfold mass at hx
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero hx
  have haA : a ∈ A := (mem_filter.mp ha).1
  have hax : (a : ZMod m) = x := (mem_filter.mp ha).2
  obtain ⟨_,s,hs,e⟩ := hw a haA
  subst x
  let u := univ.filter (fun i : Fin k => i.val ∈ s)
  have lt (i) (hi : i ∈ s) : i < k/2 := (hs i hi).trans_le hj
  refine ⟨u, fun i hi => lt _ (mem_filter.mp hi).2, ?_⟩
  have hu : u.image Fin.val = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hb).2
    · intro hi
      have := lt i hi
      exact mem_image.mpr ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  have hf : univ.filter (fun i : Fin k => i ∈ u) = u := by ext; simp
  rw [e, Nat.cast_sum, ← sum_filter, hf, ← hu,
    sum_image (show Set.InjOn (@Fin.val k) ↑u from fun _ _ _ _ h => Fin.ext h)]
  simp

set_option maxHeartbeats 1000000 in
lemma mass_fourier {m : ℕ} [NeZero m] (A : Finset ℕ) (hm : m ∣ G) (r : ZMod m) :
    ∑ x : ZMod m, (mass A x : ℂ) * stdAddChar (x*r) =
      ((A.card:ℂ)⁻¹) * P A (tick G (m,r.val) : ZMod G) := by
  let v := fun a : ℕ => (A.card:ℂ)⁻¹ * stdAddChar ((a:ZMod m)*r)
  calc
    _ = ∑ x : ZMod m, ∑ a ∈ A.filter (fun a : ℕ => (a : ZMod m) = x), v a := by
      refine sum_congr rfl fun x _ => ?_
      simp only [mass, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      unfold v
      rw [(mem_filter.mp ha).2]
    _ = ∑ a ∈ A, v a := sum_fiberwise A (fun a : ℕ => (a : ZMod m)) v
    _ = _ := by simp only [v, phase hm, P, F, one_mul, mul_sum]

/-- Unnormalized high-frequency energy at one modulus. -/
def high (G : ℕ) [NeZero G] (A : Finset ℕ) (T Q m : ℕ) : ℝ :=
  ∑ r ∈ range Q with r < m ∧ T^14 < m / Nat.gcd r m,
    ‖P A (tick G (m,r) : ZMod G)‖^2

set_option maxHeartbeats 1000000 in
lemma transfer {m : ℕ} [NeZero m] (A : Finset ℕ) (ha : 0 < A.card)
    (T Q : ℕ) (hq : m ≤ Q) (hm : m ∣ G)
    (he : 4 * high G A T Q m ≤ (A.card:ℝ)^2) :
    (∑ r ∈ univ.erase (0:ZMod m) with T^14 < m / Nat.gcd r.val m,
      ‖∑ x, (mass A x : ℂ) * stdAddChar (x*r)‖^2) ≤ 1/4 := by
  let R := (univ.erase (0:ZMod m)).filter (fun r => T^14 < m / Nat.gcd r.val m)
  let w := fun r : ℕ => ‖P A (tick G (m,r) : ZMod G)‖^2
  have sub : R.image ZMod.val ⊆ (range Q).filter
      (fun r => r < m ∧ T^14 < m / Nat.gcd r m) := by
    intro a ha'
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha'
    exact mem_filter.mpr ⟨mem_range.mpr (r.val_lt.trans_le hq), r.val_lt, (mem_filter.mp hr).2⟩
  have hb : ∑ r ∈ R, w r.val ≤ high G A T Q m := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => sq_nonneg _)
    rw [sum_image (ZMod.val_injective m).injOn] at h
    exact h
  simp only [mass_fourier A hm, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  change ((A.card:ℝ)⁻¹)^2 * (∑ r ∈ R, w r.val) ≤ 1/4
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  linarith only [hb, he]

set_option maxHeartbeats 1000000 in
lemma gcd_bound {T m r : ℕ} (hm : 0 < m) (hq : m ≤ T^16)
    (hr : T^14 < m / Nat.gcd r m) : Nat.gcd r m < T^2 := by
  have hp := Nat.gcd_pos_of_pos_right r hm
  have h := Nat.mul_lt_mul_of_pos_right hr hp
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_right r m)] at h
  exact Nat.lt_of_mul_lt_mul_left (show T^14 * Nat.gcd r m < T^14 * T^2 from
    (h.trans_le hq).trans_eq (by rw [← pow_add]))

set_option maxHeartbeats 1000000 in
lemma sieve_high {T W : ℕ} (A E : Finset ℕ) (hw : 0 < W)
    (hG : T^16 * T^16 * W ≤ G)
    (ha : ∀ x ∈ A, 8*x*W ≤ G)
    (he : ∀ m ∈ E, 0 < m ∧ m ≤ T^16 ∧ m ∣ G) :
    (W:ℝ) * ∑ m ∈ E, high G A T (T^16) m ≤
      ((T^2:ℕ):ℝ) * (10 * G * (A.card:ℝ)) := by
  let S := (E ×ˢ range (T^16)).filter (fun p =>
    p.2 < p.1 ∧ T^14 < p.1 / Nat.gcd p.2 p.1)
  have hs : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ T^16 ∧ p.2 < p.1 ∧ p.1 ∣ G ∧ tag p < T^2 := by
    intro p hp
    obtain ⟨h,hr,hg⟩ := mem_filter.mp hp
    obtain ⟨hm,hq,hd⟩ := he p.1 (mem_product.mp h).1
    exact ⟨hm,hq,hr,hd,gcd_bound hm hq hg⟩
  have h := sieve A hw hG ha hs
  unfold S at h
  rw [sum_filter, sum_product] at h
  simpa only [high, sum_filter] using h

set_option maxHeartbeats 1000000 in
lemma exceptions {T W : ℕ} (A E : Finset ℕ) (ht : 1920 ≤ T)
    (hw : 0 < W) (hg : G = 24*T^32*W) (ha : T^20 ≤ A.card)
    (hs : (W:ℝ) * ∑ m ∈ E, high G A T (T^16) m ≤
      ((T^2:ℕ):ℝ) * (10 * G * (A.card:ℝ)))
    (he : ∀ m ∈ E, (A.card:ℝ)^2 ≤ 4 * high G A T (T^16) m) :
    2 * E.card ≤ T^15 := by
  have hp : 0 < T := by omega
  have hl : 0 < A.card := lt_of_lt_of_le (by positivity) ha
  have h := sum_le_sum he
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h
  have h' : (W:ℝ) * (E.card * (A.card:ℝ)^2) ≤
      4 * (((T^2:ℕ):ℝ) * (10 * G * (A.card:ℝ))) := by
    calc
      _ ≤ (W:ℝ) * (4 * ∑ m ∈ E, high G A T (T^16) m) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 * (W * ∑ m ∈ E, high G A T (T^16) m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  have hnat : W * (E.card * A.card^2) ≤ 4 * (T^2 * (10 * G * A.card)) := by
    exact_mod_cast h'
  rw [hg] at hnat
  apply Nat.le_of_mul_le_mul_right _ (show 0 < W * A.card^2 by positivity)
  calc
    _ = 2 * (W * (E.card * A.card^2)) := by ring
    _ ≤ 2 * (4 * (T^2 * (10 * (24*T^32*W) * A.card))) := Nat.mul_le_mul_left _ hnat
    _ = 1920 * T^14 * T^20 * (W * A.card) := by ring
    _ ≤ T * T^14 * A.card * (W * A.card) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) ha)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma word_size {T j : ℕ} (hj : T^32 ≤ 3^j) : T^20 ≤ 2^j := by
  apply (Nat.pow_le_pow_iff_left (show (8:ℕ) ≠ 0 by decide)).mp
  calc
    _ = (T^32)^5 := by ring
    _ ≤ (3^j)^5 := Nat.pow_le_pow_left hj _
    _ = (3^5)^j := by rw [← pow_mul, mul_comm j, pow_mul]
    _ ≤ (2^8)^j := Nat.pow_le_pow_left (by norm_num) _
    _ = _ := by rw [← pow_mul, mul_comm 8, pow_mul]

end Sieve203696
end

open Sieve203696

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_203696_R1_H1_R1_H1_R1.H1 := by
  classical
  refine ⟨1920, ?_⟩
  intro T ht k hk
  have hp : 0 < T := by omega
  let j := Nat.clog 3 (T^32)
  have hj : j ≤ k/2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr hk
  have hj' : T^32 ≤ 3^j := Nat.le_pow_clog (by decide) _
  have hpow : 3^j ≤ 3*T^32 := by
    have h1 : 1 < T^32 := one_lt_pow₀ (by omega : 1 < T) (by decide)
    have h2 : 3^j.pred < T^32 := Nat.pow_pred_clog_lt_self (by decide) h1
    calc
      _ ≤ 3^(j.pred + 1) := Nat.pow_le_pow_right (by decide) (by simp only [Nat.pred_eq_sub_one]; omega)
      _ = 3 * 3^j.pred := by rw [pow_succ, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 3 h2.le
  obtain ⟨A,hA,wordsA⟩ := words j
  have hsize : T^20 ≤ A.card := by rw [hA]; exact word_size hj'
  have hpos : 0 < A.card := lt_of_lt_of_le (by positivity) hsize
  let W := (T^16).factorial
  let G := 24*T^32*W
  have hw : 0 < W := Nat.factorial_pos _
  have hg : 0 < G := by unfold G; positivity
  let : NeZero G := ⟨hg.ne'⟩
  have hG : T^16 * T^16 * W ≤ G := by
    unfold G
    rw [← pow_add]
    exact Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left _ (by decide))
  have ha : ∀ x ∈ A, 8*x*W ≤ G := by
    intro x hx
    have hx' := (wordsA x hx).1.trans_le hpow
    exact Nat.mul_le_mul_right W (show 8*x ≤ 24*T^32 by omega)
  have hd (m : ℕ) (hm : 0 < m) (hq : m ≤ T^16) : m ∣ G :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hm hq) _
  let E := (Icc 1 (T^16)).filter (fun m => (A.card:ℝ)^2 < 4 * high G A T (T^16) m)
  refine ⟨E, ?_, ?_⟩
  · have hs := sieve_high (T:=T) A E hw hG ha (by
      intro m hm
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp (mem_filter.mp hm).1
      exact ⟨hm1,hm2,hd m hm1 hm2⟩)
    exact exceptions A E ht hw rfl hsize hs (fun m hm => (mem_filter.mp hm).2.le)
  intro m inst hq _ hn
  have hm := NeZero.pos m
  have he : 4 * high G A T (T^16) m ≤ (A.card:ℝ)^2 :=
    le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hq⟩,h⟩)
  refine ⟨mass A, ?_, mass_one A hpos, mass_support A hj wordsA, ?_⟩
  · intro x
    exact sum_nonneg fun _ _ => by positivity
  exact transfer A hpos T _ hq (hd m hm hq) he
