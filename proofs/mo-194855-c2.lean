import OMAStatements.S_mo_194855_c2
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial

-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/194855

/-
The strict inequality variant in the corrected statement, for every n >= 3.
The constants depend only on n. We do not determine the exact minimum.

First normalize positive words with constants. For large degrees take an
appropriate power of x to separate three possible orders. In one case a
further power y is a single p-cycle or the identity. Detect a transposition
with just one endpoint moved by y. Using all edges incident to one fixed
vertex gives precisely two possible counts, allowing a dilation and a
translation to cancel in both cases. The other two orders pay for the
positive powers that implement these transformations. Count primes by an
elementary central binomial estimate to obtain the parameters uniformly.

Below 47 we use the odd prime power case, two explicit programs modulo 145,
and short words checked by reasoning backwards about marked cycles.
For degree 15 we instead encode the first returns to three marked points.
All finite checks used in the proof are evaluated in the kernel.
-/

/- Positive words with constants, and their normalization to monomials. -/

namespace ShortMonomial

variable {G : Type*} [Group G]

def value (w : List G) (x : G) : G :=
  (w.map fun c => c⁻¹ * x * c).prod

def HasWord (l : ℕ) (f : G → G) : Prop :=
  ∃ w : List G, w.length = l ∧ ∀ x, f x = value w x * f 1

def Shorter (G : Type*) [Group G] : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < Monoid.exponent G ∧
    ∃ c : Fin k → G, ∀ x : G,
      (List.ofFn fun i => (c i)⁻¹ * x * c i).prod = 1

theorem value_append (w v : List G) (x : G) :
    value (w ++ v) x = value w x * value v x := by
  simp only [value, List.map_append, List.prod_append]

theorem value_shift (w : List G) (a x : G) :
    value (w.map (fun d => d * a⁻¹)) x = a * value w x * a⁻¹ := by
  induction w with
  | nil => simp [value]
  | cons d w ih =>
    change value ([d * a⁻¹] ++ _) x = a * value ([d] ++ w) x * a⁻¹
    rw [value_append, value_append, ih]
    simp [value, mul_assoc]

namespace HasWord

theorem var (G : Type*) [Group G] : HasWord 1 (fun x : G => x) :=
  ⟨[1], rfl, fun x => by simp [value]⟩

theorem const (a : G) : HasWord 0 (fun _ : G => a) :=
  ⟨[], rfl, fun x => by simp [value]⟩

variable {f g : G → G} {k l : ℕ}

theorem mul (hf : HasWord k f) (hg : HasWord l g) :
    HasWord (k + l) (fun x => f x * g x) := by
  obtain ⟨w, hw, h⟩ := hf
  obtain ⟨v, hv, h'⟩ := hg
  refine ⟨w ++ v.map (fun c => c * (f 1)⁻¹), by simp [hw, hv], fun x => ?_⟩
  dsimp only
  rw [h x, h' x, value_append, value_shift]
  simp [mul_assoc]

theorem twist (hf : HasWord k f) (a : G) :
    HasWord k (fun x => f x * a) := hf.mul (const a)

theorem pow (hf : HasWord k f) (a : ℕ) :
    HasWord (k * a) (fun x => f x ^ a) := by
  induction a with
  | zero => simpa using (const (1 : G))
  | succ a ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact ih.mul hf

theorem shorter (hf : HasWord k f) (hk : 0 < k) (hl : k < Monoid.exponent G)
    (h : ∀ x, f x = 1) : Shorter G := by
  obtain ⟨w, rfl, e⟩ := hf
  refine ⟨w.length, hk, hl, (fun i => w[i.val]), fun x => ?_⟩
  rw [List.ofFn_getElem_eq_map w (fun c => c⁻¹ * x * c)]
  simpa only [h, mul_one, value] using (e x).symm

theorem shorter_pow (hf : HasWord k f) {d : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hl : k * d < Monoid.exponent G)
    (h : ∀ x, orderOf (f x) ∣ d) : Shorter G :=
  (hf.pow d).shorter (Nat.mul_pos hk hd) hl
    (fun x => orderOf_dvd_iff_pow_eq_one.mp (h x))

end HasWord
end ShortMonomial

/- A missing prime-power cycle yields a saving in the exponent. -/

namespace ShortMonomial
open Equiv Equiv.Perm

variable {n p a k : ℕ}

theorem cycle_le {x : Perm (Fin n)} {m : ℕ} (h : m ∈ x.cycleType) : m ≤ n := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h
  have hl := sum_cycleType_le x
  rw [hs, Multiset.sum_cons, Fintype.card_fin] at hl
  omega

theorem dvd_exp_of_le {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    m ∣ Monoid.exponent (Perm (Fin n)) := by
  obtain ⟨x, hx⟩ := (exists_with_cycleType_iff (Fin n) (m := {m})).mpr
    (by simpa using And.intro hn hm)
  exact dvd_trans (dvd_of_mem_cycleType (σ := x) (by simp [hx]))
    (Monoid.order_dvd_exponent _)

theorem save_factor {E r : ℕ} (hp : p.Prime) (h : p ^ a ∣ E)
    (hr : r ∣ E) (he : ¬p ^ a ∣ r) : p * r ∣ E := by
  obtain ⟨v, rfl⟩ := hr
  have h' : p ∣ v := by
    by_contra hn
    exact he (((hp.coprime_iff_not_dvd.mpr hn).pow_left a).dvd_of_dvd_mul_right h)
  rw [Nat.mul_comm p]
  exact Nat.mul_dvd_mul_left r h'

theorem primePower_omit (hp : p.Prime) (hlo : p ^ a ≤ n)
    (hhi : n < 2 * p ^ a) {x : Perm (Fin n)} (hx : p ^ a ∉ x.cycleType)
    {m : ℕ} (h : m ∈ x.cycleType) :
    p * m ∣ Monoid.exponent (Perm (Fin n)) := by
  have hm := two_le_of_mem_cycleType h
  have hn := cycle_le h
  apply save_factor hp (dvd_exp_of_le (by omega) hlo) (dvd_exp_of_le hm hn)
  rintro ⟨c, hc⟩
  rcases Nat.lt_or_ge c 2 with hl | hl
  · have h1 : c = 1 := by
      have h0 : c ≠ 0 := by rintro rfl; simp at hc; omega
      omega
    apply hx
    simpa [hc, h1] using h
  · have := Nat.mul_le_mul_left (p ^ a) hl
    rw [Nat.mul_comm (p ^ a) 2] at this
    omega

theorem HasWord.shorten {f : Perm (Fin n) → Perm (Fin n)}
    (hf : HasWord k f) {s : ℕ} (hk : 0 < k) (hs : k < s)
    (hd : s ∣ Monoid.exponent (Perm (Fin n)))
    (h : ∀ x, ∀ m ∈ (f x).cycleType, s * m ∣ Monoid.exponent (Perm (Fin n))) :
    Shorter (Perm (Fin n)) := by
  obtain ⟨d, he⟩ := hd
  have hpos : 0 < d := by
    have hn : Monoid.exponent (Perm (Fin n)) ≠ 0 := Monoid.exponent_ne_zero_of_finite
    exact Nat.pos_of_ne_zero fun eq => hn (by simp [he, eq])
  refine hf.shorter_pow hk hpos (he.symm ▸ Nat.mul_lt_mul_of_pos_right hs hpos) ?_
  intro x
  rw [← lcm_cycleType, Multiset.lcm_dvd]
  intro m hm
  have hd' := h x m hm
  rw [he] at hd'
  exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < s) hd'

theorem shorter_of_omit {f : Perm (Fin n) → Perm (Fin n)}
    (hf : HasWord k f) (hp : p.Prime) (ha : 2 ≤ p ^ a) (hlo : p ^ a ≤ n) (hhi : n < 2 * p ^ a)
    (hk : 0 < k) (hs : k < p) (h : ∀ x, p ^ a ∉ (f x).cycleType) :
    Shorter (Perm (Fin n)) :=
  hf.shorten hk hs (dvd_exp_of_le hp.two_le (by
    have h1 : p ≤ p ^ a := by
      cases a with
      | zero => simp at ha
      | succ a => exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (Nat.succ_ne_zero _))
    omega)) (fun x _ hm => primePower_omit hp hlo hhi (h x) hm)

theorem odd_omit {m : ℕ} (hm : Odd m) (hnear : n ≤ m + 1)
    {x : Perm (Fin n)} (hs : sign x = -1) : m ∉ x.cycleType := by
  intro h
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h
  have hl := sum_cycleType_le x
  rw [ht, Multiset.sum_cons, Fintype.card_fin] at hl
  have hnil : t = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    have h2 : 2 ≤ b := two_le_of_mem_cycleType (σ := x) (by simp [ht, hb])
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.sum_cons] at hl
    omega
  rw [sign_of_cycleType', ht, hnil, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, mul_one, hm.neg_one_pow, neg_neg] at hs
  exact (by decide : (1 : ℤˣ) ≠ -1) hs

theorem near_odd_prime_power (hn : 3 ≤ n) (hp : p.Prime) (hpo : 2 < p)
    (hlo : p ^ a ≤ n) (hnear : n ≤ p ^ a + 1) :
    Shorter (Perm (Fin n)) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  refine shorter_of_omit (((HasWord.var (Perm (Fin n))).pow 2).twist (swap i j))
    hp (by omega) hlo (by omega) (by decide) hpo ?_
  intro x
  apply odd_omit ((hp.odd_of_ne_two (by omega)).pow) hnear
  simp [sign_swap hij, Int.units_sq]

end ShortMonomial

namespace ShortMonomial
variable {G : Type*} [Group G]

/-- Uniform bound on the commutators with a constant. -/
def Small (D : ℕ) (u : G) : Prop :=
  ∀ x : G, (u * x * u⁻¹ * x⁻¹) ^ D = 1

variable {T : ℕ} {f : G → G}

theorem HasWord.compose_power {k : ℕ} (h : HasWord k f) (l : ℕ) :
    HasWord (l * k) (fun x => f (x ^ l)) := by
  obtain ⟨w, rfl, he⟩ := h
  let g (v : List G) (x : G) := value v (x ^ l)
  have hw (v : List G) : HasWord (l * v.length) (g v) := by
    induction v with
    | nil =>
      simpa [g, value] using (HasWord.const (1 : G))
    | cons a v ih =>
      have ha : HasWord l (fun x : G => a⁻¹ * x ^ l * a) := by
        simpa using (((HasWord.const a⁻¹).mul ((HasWord.var G).pow l)).twist a)
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
      simpa [g, value] using ha.mul ih
  have hfg : (fun x => f (x ^ l)) = fun x => g w x * f 1 := funext fun x => he _
  rw [hfg]
  exact (hw w).twist _

theorem pow_cyclic {x : G} (hx : x ^ T = 1) {j : ℕ} {b : ℤ}
    (h : (j : ZMod T) = (b : ZMod T)) : x ^ j = x ^ b := by
  rw [← zpow_natCast, zpow_eq_zpow_iff_modEq]
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_iff_pow_eq_one.mpr hx))
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)

theorem pow_block {x : G} (hx : x ^ T = 1) {j b : ℕ}
    (h : (j : ZMod T) = (b : ZMod T)) : x ^ j = x ^ b := by
  simpa using (pow_cyclic hx (b := (b : ℤ)) (by simpa using h))

end ShortMonomial

namespace ShortMonomial
variable {G : Type*} [Group G]

theorem HasWord.conjugate (u : G) (l : ℕ) :
    HasWord l (fun x : G => u * x ^ l * u⁻¹) := by
  simpa using (((HasWord.const u).mul ((HasWord.var G).pow l)).twist u⁻¹)

end ShortMonomial

/- Positive words realizing a dilation and translation at every singly incident edge. -/

namespace ShortMonomial
namespace Packet

variable {G : Type*} [Group G] {p Q R a b c d k : ℕ} {f g : G → G} {t : G}

/-- A positive lift which has prescribed projections at the three orders. -/
def Lift (p Q R : ℕ) (t : G) (a b : ℕ) (f : G → G) : Prop :=
  ∃ w : G → G, HasWord (R*a + Q*b) w ∧
    (∀ z, z ^ p = 1 → w z = f (z ^ (Q*R))) ∧
    (∀ z, z ^ Q = 1 → w z = z ^ (R*a)) ∧
    (∀ z, z ^ R = 1 → w z = t * z ^ (Q*b) * t⁻¹)

/-- On the R-projection whole groups of slots can be relabelled. -/
theorem Lift.change (h : Lift p Q R t a b f) (hb : R ∣ b) (v : G) :
    Lift p Q R v a b f := by
  obtain ⟨w,hw,hp,hq,hr⟩ := h
  refine ⟨w,hw,hp,hq,fun z hz => ?_⟩
  have h' := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hz).trans
    (dvd_mul_of_dvd_right hb Q))
  rw [hr z hz, h']
  simp

theorem Lift.mul (h : Lift p Q R t a b f) (h' : Lift p Q R t c d g) :
    Lift p Q R t (a+c) (b+d) (fun z => f z * g z) := by
  obtain ⟨w,hw,hp,hq,hr⟩ := h
  obtain ⟨v,hv,hp',hq',hr'⟩ := h'
  refine ⟨fun z => w z * v z, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [show R*(a+c)+Q*(b+d) = (R*a+Q*b)+(R*c+Q*d) by ring]
    exact hw.mul hv
  · exact congrArg₂ (· * ·) (hp z hz) (hp' z hz)
  · dsimp only
    rw [hq z hz, hq' z hz, Nat.mul_add, pow_add]
  · dsimp only
    rw [hr z hz, hr' z hz, Nat.mul_add, pow_add]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem Lift.eq (h : Lift p Q R t a b f) (he : ∀ z, z ^ p = 1 → f z = g z) :
    Lift p Q R t a b g := by
  obtain ⟨w,hw,hp,hq,hr⟩ := h
  refine ⟨w,hw, ?_,hq,hr⟩
  intro z hz
  rw [hp z hz, he]
  rw [← pow_mul, Nat.mul_comm _ p, pow_mul, hz, one_pow]

theorem basicA (t : G) (e : ℕ) (h : (a : ZMod p) = Q * (e : ZMod p)) :
    Lift p Q R t a 0 (fun z => z^e) := by
  refine ⟨fun z => z^(R*a), ?_, ?_, ?_, ?_⟩
  · simpa using (HasWord.var G).pow (R*a)
  · intro z hz
    dsimp only
    rw [← pow_mul]
    apply pow_block hz
    push_cast
    rw [h]
    ring
  · intro z hz
    rfl
  · intro z hz
    simp [pow_mul, hz]

theorem basicB (t : G) (e : ℕ) (h : (b : ZMod p) = R * (e : ZMod p)) :
    Lift p Q R t 0 b (fun z => t * z^e * t⁻¹) := by
  refine ⟨fun z => t * z ^ (Q*b) * t⁻¹, ?_, ?_, ?_, ?_⟩
  · simpa using (HasWord.conjugate t (Q*b))
  · intro z hz
    dsimp only
    rw [← pow_mul]
    congr 2
    apply pow_block hz
    push_cast
    rw [h]
    ring
  · intro z hz
    simp [pow_mul, hz]
  · intro z hz
    rfl

theorem Lift.pad (h : Lift p Q R t a b f) {j : ℕ} (hj : b ≤ j)
    (he : (b : ZMod p) = (j : ZMod p)) : Lift p Q R t a j f := by
  have u := (basicB (p := p) (R := R) (Q := Q) (b := j-b) t 0
    (by rw [Nat.cast_sub hj, he]; simp))
  have h' := h.mul u
  rw [Nat.add_sub_of_le hj] at h'
  simpa [mul_assoc] using h'

theorem Lift.close [Finite G] (h : Lift p Q R t a (R*k) f) {L s : ℕ}
    (ha : a ≤ Q*L) (heq : (a : ZMod p) = ((Q*L : ℕ) : ZMod p))
    (hl : 0 < L+k) (hk : L+k < p)
    (he : Monoid.exponent G = s * (p*(Q*R)))
    (types : ∀ x : G, (x^s)^p = 1 ∨ (x^s)^Q = 1 ∨ (x^s)^R = 1)
    (law : ∀ x : G, (x^s)^p = 1 → f ((x^s)^(Q*R)) = 1) : Shorter G := by
  have u := basicA (p := p) (Q := Q) (R := R) (a := Q*L-a) t 0
    (by rw [Nat.cast_sub ha, heq]; simp)
  have h' := h.mul u
  rw [Nat.add_sub_of_le ha] at h'
  obtain ⟨w,hw,hp,hq,hr⟩ := h'
  have pos : s * (p*(Q*R)) ≠ 0 := he ▸ Monoid.exponent_ne_zero_of_finite
  have hs : 0 < s := Nat.pos_of_ne_zero (fun e => pos (by simp [e]))
  have hqr : 0 < Q*R := Nat.pos_of_ne_zero (fun e => pos (by simp [e]))
  rw [show R*(Q*L)+Q*(R*k+0) = (L+k)*(Q*R) by ring] at hw
  apply (hw.compose_power s).shorter (Nat.mul_pos hs (Nat.mul_pos hl hqr))
  · rw [he]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hk hqr) hs
  · intro x
    rcases types x with h | h | h
    · simpa [law x h] using hp (x^s) h
    · rw [hq _ h, show R*(Q*L) = Q*(R*L) by ring, pow_mul (x^s) Q, h, one_pow]
    · rw [hr _ h, show Q*(R*k+0) = R*(Q*k) by ring, pow_mul (x^s) R, h]
      simp

end Packet
end ShortMonomial

namespace ShortMonomial.Packet

variable {p Q R : ℕ} {G : Type*} [Group G]

abbrev Pairs (p : ℕ) := List (ZMod p × ZMod p)

def point (t y : G) (i : ZMod p) := y^i.val * t * (y^i.val)⁻¹

def run (t y : G) (w : Pairs p) :=
  (w.map fun v => point t y v.1 * point t y v.2).prod

theorem run_append (t y : G) (w v : Pairs p) :
    run t y (w ++ v) = run t y w * run t y v := by
  simp only [run, List.map_append, List.prod_append]

theorem run_cons (t y : G) (i j : ZMod p) (w : Pairs p) :
    run t y ((i,j)::w) = point t y i * point t y j * run t y w := by
  simp [run]

def bill (Q R : ℕ) (s : ZMod p) : Pairs p → ℕ × ℕ
  | [] => ((Q * (-s)).val, 0)
  | (i,j) :: w =>
      ((Q * (i-s)).val + (bill Q R j w).1,
       (R * (j-i)).val + (bill Q R j w).2)

variable [NeZero p]

theorem bill_bound (Q R : ℕ) (s : ZMod p) (w : Pairs p) :
    (bill Q R s w).1 ≤ (w.length+1)*(p-1) ∧
    (bill Q R s w).2 ≤ w.length*(p-1) := by
  induction w generalizing s with
  | nil =>
    simp only [bill, List.length_nil, zero_add, one_mul, zero_mul, le_refl, and_true]
    exact Nat.le_sub_one_of_lt (ZMod.val_lt _)
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    have hi : (Q * (i-s)).val ≤ p-1 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have hj : (R * (j-i)).val ≤ p-1 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have := ih j
    simp only [bill, List.length_cons, Nat.add_mul, one_mul]
    rw [Nat.add_mul, one_mul] at this
    constructor <;> omega

theorem bill_balance (Q R : ℕ) (s : ZMod p) (w : Pairs p) :
    (R : ZMod p) * ((bill Q R s w).1 : ZMod p) + Q * ((bill Q R s w).2 : ZMod p) =
      -((Q : ZMod p) * R * s) := by
  induction w generalizing s with
  | nil =>
    simp only [bill, ZMod.natCast_zmod_val, Nat.cast_zero]
    ring
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    simp only [bill, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [mul_add, mul_add, add_add_add_comm, ih]
    ring

theorem sub_point {y : G} (h : y^p = 1) (a b : ZMod p) :
    y ^ (a-b).val = (y ^ b.val)⁻¹ * y ^ a.val := by
  rw [eq_inv_mul_iff_mul_eq, ← pow_add]
  apply pow_block h
  simp

theorem lift_pairs (Q R : ℕ) (t : G) (ht : t⁻¹ = t) (s : ZMod p) (w : Pairs p) :
    Lift p Q R t (bill Q R s w).1 (bill Q R s w).2
      (fun y => (y ^ s.val)⁻¹ * run t y w) := by
  induction w generalizing s with
  | nil =>
    simp only [bill]
    apply (basicA t (-s).val (by simp)).eq
    intro y hy
    have h := sub_point hy 0 s
    simpa [run] using h
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    simp only [bill]
    have A := basicA (p := p) (Q := Q) (R := R) (a := (Q * (i-s)).val)
      t (i-s).val (by simp)
    have B := basicB (p := p) (Q := Q) (R := R) (b := (R * (j-i)).val)
      t (j-i).val (by simp)
    have u := (A.mul B).mul (ih j)
    rw [Nat.add_zero, Nat.zero_add] at u
    apply u.eq
    intro y hy
    rw [run_cons, sub_point hy, sub_point hy, ht]
    simp only [point, mul_assoc]

theorem lift_program (Q R : ℕ) (t : G) (ht : t⁻¹ = t) (w : Pairs p) :
    Lift p Q R t (bill Q R 0 w).1 (bill Q R 0 w).2 (fun y => run t y w) := by
  simpa using lift_pairs Q R t ht 0 w

end ShortMonomial.Packet

namespace ShortMonomial.Packet
variable {G : Type*} [Group G] {p Q R a b a' b' c d k : ℕ} {f g F : G → G} {t : G}

theorem Lift.times (h : Lift p Q R t a b f) (n : ℕ) :
    Lift p Q R t (n*a) (n*b) (fun y => f y ^ n) := by
  induction n with
  | zero =>
    simpa using (basicA (Q := Q) (R := R) (p := p) (a := 0) t 0 (by simp))
  | succ n ih =>
    simp only [Nat.succ_mul, pow_succ]
    exact ih.mul h

def delta (p R b c : ℕ) : ZMod p :=
    (R * (c : ZMod p) - b) * (R : ZMod p)⁻¹ * (6 : ZMod p)⁻¹

def fa (p Q R b c : ℕ) : ℕ := (-(Q * delta p R b c)).val
def fb (p R b c : ℕ) : ℕ := (R * delta p R b c).val

theorem fa_le (p Q R b c : ℕ) [NeZero p] : fa p Q R b c ≤ p-1 :=
  Nat.le_sub_one_of_lt (ZMod.val_lt _)

theorem fb_le (p R b c : ℕ) [NeZero p] : fb p R b c ≤ p-1 :=
  Nat.le_sub_one_of_lt (ZMod.val_lt _)

theorem delta_ok [NeZero p] (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (b c : ℕ) :
    ((b + 6*fb p R b c : ℕ) : ZMod p) = ↑(R*c) := by
  have h1 : (6 : ZMod p) * (6 : ZMod p)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 6 h6
  have h2 := ZMod.coe_mul_inv_eq_one R hR
  simp only [fb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, delta]
  calc
    _ = b + ((R : ZMod p) * c - b) * (R * (R : ZMod p)⁻¹) * (6 * (6 : ZMod p)⁻¹) := by ring
    _ = _ := by rw [h1, h2]; ring

theorem delta_zero [NeZero p] (Q R b c : ℕ) :
    (R : ZMod p) * (fa p Q R b c : ZMod p) + Q * (fb p R b c : ZMod p) = 0 := by
  simp only [fa, fb, ZMod.natCast_zmod_val]
  ring

theorem correction [NeZero p] (ht : Small 6 t) (b c : ℕ) :
    Lift p Q R t (6*fa p Q R b c) (6*fb p R b c) (fun _ => 1) := by
  let e := delta p R b c
  have B := basicB (p := p) (Q := Q) (R := R) (b := fb p R b c)
    t e.val (by simp [fb, e])
  have A := basicA (p := p) (Q := Q) (R := R) (a := fa p Q R b c)
    t (-e).val (by simp [fa, e])
  have h := (B.mul A).times 6
  rw [Nat.zero_add, Nat.add_zero] at h
  apply h.eq
  intro y hy
  have hj : y ^ (-e).val = (y ^ e.val)⁻¹ := by simpa using (sub_point hy 0 e)
  rw [hj, ht]

/-- Balanced totals on the two projections. -/
def Balanced (p Q R a b : ℕ) : Prop :=
  (R : ZMod p) * a + Q * (b : ZMod p) = 0

theorem Balanced.add (h : Balanced p Q R a b) (h' : Balanced p Q R a' b') :
    Balanced p Q R (a+a') (b+b') := by
  unfold Balanced at *
  rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add, add_add_add_comm, h, h', zero_add]

theorem Balanced.complete [NeZero p] (h : Balanced p Q R a b)
    (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (c : ℕ) :
    ((a + 6 * fa p Q R b c : ℕ) : ZMod p) = -((Q : ZMod p) * c) := by
  have h1 := delta_zero (p := p) Q R b c
  have h2 := delta_ok hR h6 b c
  have hs : (R : ZMod p) * ((a + 6 * fa p Q R b c : ℕ) : ZMod p)
      + Q * ((b + 6 * fb p R b c : ℕ) : ZMod p) = 0 := by
    unfold Balanced at h
    push_cast
    calc
      _ = (R : ZMod p) * a + Q * (b : ZMod p) +
          6 * ((R : ZMod p) * (fa p Q R b c : ZMod p) + Q * (fb p R b c : ZMod p)) := by ring
      _ = 0 := by rw [h, h1]; simp
  rw [h2, Nat.cast_mul] at hs
  have u := ZMod.coe_mul_inv_eq_one R hR
  calc
    _ = ((R : ZMod p)⁻¹) * ((R : ZMod p) * ((a + 6 * fa p Q R b c : ℕ) : ZMod p)) := by
      rw [← mul_assoc, mul_comm (R : ZMod p)⁻¹, u, one_mul]
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_left hs]
      calc
        _ = -((Q : ZMod p) * c) * ((R : ZMod p) * (R : ZMod p)⁻¹) := by ring
        _ = _ := by rw [u, mul_one]

end ShortMonomial.Packet

namespace ShortMonomial.Packet

variable {G : Type*} [Group G] {p Q R k a c : ℕ} {f : G → G} {t : G}

def bills (Q R : ℕ) (w v : Pairs p) :=
  ((bill Q R 0 w).1 + (bill Q R 0 v).1, (bill Q R 0 w).2 + (bill Q R 0 v).2)

def costA (Q R c : ℕ) (w v : Pairs p) :=
  (bills Q R w v).1 + 6 * fa p Q R (bills Q R w v).2 c

def costB (Q R c : ℕ) (w v : Pairs p) :=
  (bills Q R w v).2 + 6 * fb p R (bills Q R w v).2 c

variable [NeZero p]

theorem cost_bound (Q R c : ℕ) (w v : Pairs p) :
    costA Q R c w v ≤ (w.length + v.length + 8)*(p-1) ∧
    costB Q R c w v ≤ (w.length + v.length + 6)*(p-1) := by
  obtain ⟨hw, hw'⟩ := bill_bound Q R 0 w
  obtain ⟨hv, hv'⟩ := bill_bound Q R 0 v
  have ha := Nat.mul_le_mul_left 6 (fa_le p Q R (bills Q R w v).2 c)
  have hb := Nat.mul_le_mul_left 6 (fb_le p R (bills Q R w v).2 c)
  simp only [costA, costB, bills, Nat.add_mul, one_mul] at *
  constructor <;> omega

theorem cost_mod (Q c : ℕ) (w v : Pairs p) (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) :
    (costA Q R c w v : ZMod p) = -((Q : ZMod p) * c) := by
  have h1 : Balanced p Q R (bill Q R 0 w).1 (bill Q R 0 w).2 := by
    simpa [Balanced] using (bill_balance Q R 0 w)
  have h2 : Balanced p Q R (bill Q R 0 v).1 (bill Q R 0 v).2 := by
    simpa [Balanced] using (bill_balance Q R 0 v)
  exact (h1.add h2).complete hR h6 c

theorem Lift.surround (h : Lift p Q R 1 a (R*k) f)
    (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (ht : t⁻¹ = t) (hs : Small 6 t)
    (w v : Pairs p) (fit : costB Q R c w v ≤ R*c) :
    Lift p Q R 1 (a + costA Q R c w v) (R*(k+c))
      (fun y => run t y w * f y * run t y v) := by
  have ht' := h.change (dvd_mul_right _ _) t
  have h1 := (lift_program Q R t ht w).mul ht'
  have h2 := h1.mul (lift_program Q R t ht v)
  have h3 := h2.mul (correction (p := p) (Q := Q) (R := R) hs (bills Q R w v).2 c)
  have h4 : Lift p Q R t (a + costA Q R c w v) (R*k + costB Q R c w v)
      (fun y => run t y w * f y * run t y v) := by
    unfold costA costB
    simp only [bills, mul_one] at *
    convert h3 using 1 <;> omega
  have h5 := h4.pad (j := R*(k+c)) (by rw [Nat.mul_add]; omega)
    (by rw [Nat.mul_add, Nat.cast_add, Nat.cast_add, costB, delta_ok hR h6])
  exact h5.change (dvd_mul_right _ _) _

end ShortMonomial.Packet

namespace ShortMonomial.Packet
variable {G : Type*} [Group G] {p Q R k a c : ℕ} {f : G → G} {t : G}

def nest (w v : Pairs p) (f : G → G) : List G → G → G
  | [], y => f y
  | t::ts, y => run t y w * nest w v f ts y * run t y v

theorem Lift.nest [NeZero p] (h : Lift p Q R 1 a (R*k) f)
    (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (ts : List G)
    (ht : ∀ t ∈ ts, t⁻¹ = t ∧ Small 6 t)
    (w v : Pairs p) (fit : costB Q R c w v ≤ R*c) :
    Lift p Q R 1 (a + ts.length * costA Q R c w v) (R*(k+ts.length*c))
      (Packet.nest w v f ts) := by
  induction ts with
  | nil => simpa [Packet.nest] using h
  | cons t ts ih =>
    have hh := ht t (List.mem_cons_self ..)
    have hh' := ih (fun u hu => ht _ (List.mem_cons_of_mem _ hu))
    simp only [List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
    exact hh'.surround hR h6 hh.1 hh.2 w v fit

theorem nest_pow (w v : Pairs p) (ts : List G) (y : G) (e : G → ℕ)
    (hu : ∀ t ∈ ts, run t y v = (run t y w)⁻¹)
    (he : ∀ t ∈ ts, run t y w * y * run t y v = y ^ e t)
    {d : ℕ} (hf : f y = y^d) :
    nest w v f ts y = y ^ ((ts.map e).prod * d) := by
  induction ts with
  | nil => simpa [nest] using hf
  | cons t ts ih =>
    have hv := hu t (List.mem_cons_self ..)
    have h := he t (List.mem_cons_self ..)
    rw [hv] at h
    rw [nest, ih (fun r hr => hu _ (List.mem_cons_of_mem _ hr))
      (fun r hr => he _ (List.mem_cons_of_mem _ hr)), hv, ← conj_pow, h, ← pow_mul]
    simp only [List.map_cons, List.prod_cons, Nat.mul_assoc]

theorem lift_power (Q R p u : ℕ) [NeZero p] (G : Type*) [Group G] :
    Lift p Q R (1 : G) ((Q : ZMod p)*u).val (R*0) (fun y => y^u) := by
  rw [Nat.mul_zero]
  exact basicA _ _ (ZMod.natCast_zmod_val _)

theorem Lift.factor [NeZero p] (h : Lift p Q R 1 a (R*k) f)
    (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (ht : t⁻¹ = t) (hs : Small 6 t)
    (v : Pairs p) (fit : costB Q R c [] v ≤ R*c) :
    Lift p Q R 1 (a + costA Q R c [] v) (R*(k+c))
      (fun y => f y * run t y v) := by
  simpa only [show ∀ y : G, run t y ([] : Pairs p) = 1 by simp [run], one_mul] using
    h.surround hR h6 ht hs [] v fit

end ShortMonomial.Packet

namespace ShortMonomial.Packet

variable {G : Type*} [Group G] {p Q R k a u l b v c : ℕ} {f g : G → G} {t : G}

/-- The number of groups paid in the R-projection is k. The ordinary
positions cost at most a leftover Q-steps. The total degree modulo p is u. -/
def Trace (p Q R k a u : ℕ) (f : G → G) : Prop :=
  ∃ h : ℕ, h ≤ a ∧ (h : ZMod p) = Q * ((u : ZMod p)-k) ∧
    Lift p Q R 1 h (R*k) f

theorem Trace.mul (h : Trace p Q R k a u f) (h' : Trace p Q R l b v g) :
    Trace p Q R (k+l) (a+b) (u+v) (fun y => f y * g y) := by
  obtain ⟨x,hx,ex,wx⟩ := h
  obtain ⟨y,hy,ey,wy⟩ := h'
  refine ⟨x+y, Nat.add_le_add hx hy, ?_, ?_⟩
  · rw [Nat.cast_add, ex, ey, Nat.cast_add, Nat.cast_add]
    ring
  · rw [Nat.mul_add]
    exact wx.mul wy

theorem power_trace (Q R p u : ℕ) [NeZero p] (G : Type*) [Group G] :
    Trace p Q R 0 (p-1) u (fun y : G => y^u) := by
  exact ⟨_, Nat.le_sub_one_of_lt (ZMod.val_lt _), by simp, lift_power Q R p u G⟩

theorem Trace.factor [NeZero p] (h : Trace p Q R k a u f)
    (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (ht : t⁻¹ = t) (hs : Small 6 t)
    (w : Pairs p) (fit : costB Q R c [] w ≤ R*c) :
    Trace p Q R (k+c) (a + costA Q R c [] w) u (fun y => f y * run t y w) := by
  obtain ⟨x,hx,ex,wx⟩ := h
  refine ⟨_, Nat.add_le_add hx (Nat.le_refl _), ?_, wx.factor hR h6 ht hs w fit⟩
  rw [Nat.cast_add, ex, cost_mod _ _ _ _ hR h6, Nat.cast_add]
  ring

theorem Trace.nest [NeZero p] (h : Trace p Q R k a u f)
    (hR : R.Coprime p) (h6 : Nat.Coprime 6 p) (ts : List G)
    (ht : ∀ t ∈ ts, t⁻¹ = t ∧ Small 6 t)
    (w v : Pairs p) (fit : costB Q R c w v ≤ R*c) :
    Trace p Q R (k+ts.length*c) (a + ts.length * costA Q R c w v) u
      (Packet.nest w v f ts) := by
  obtain ⟨x,hx,ex,wx⟩ := h
  refine ⟨_, Nat.add_le_add hx (Nat.le_refl _), ?_, wx.nest hR h6 ts ht w v fit⟩
  rw [Nat.cast_add, ex, Nat.cast_mul, cost_mod _ _ _ _ hR h6, Nat.cast_add, Nat.cast_mul]
  ring

theorem Trace.close [Finite G] (h : Trace p Q R k a u f)
    (hu : 0 < u) (hu' : u < p) (hk : k ≤ u) (ha : a ≤ Q*(u-k))
    {s : ℕ} (he : Monoid.exponent G = s * (p*(Q*R)))
    (types : ∀ x : G, (x^s)^p = 1 ∨ (x^s)^Q = 1 ∨ (x^s)^R = 1)
    (law : ∀ x : G, (x^s)^p = 1 → f ((x^s)^(Q*R)) = 1) : Shorter G := by
  obtain ⟨x,hx,ex,wx⟩ := h
  exact wx.close (hx.trans ha) (by rw [Nat.cast_mul, Nat.cast_sub hk, ex])
    (by omega) (by omega) he types law

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α] {i j a b : α}

theorem swap_commute (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    Commute (swap i j) (swap a b) := by
  show swap i j * swap a b = swap a b * swap i j
  rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hia.symm hja.symm,
    swap_apply_of_ne_of_ne hib.symm hjb.symm]

theorem two_common (i j a : α) : (swap i j * swap i a)^6 = 1 := by
  by_cases h : i = j
  · subst j
    rw [swap_eq_one_iff.mpr rfl, one_mul, show 6 = 2*3 by decide, pow_mul, sq, swap_mul_self, one_pow]
  by_cases h' : i = a
  · subst a
    rw [swap_eq_one_iff.mpr rfl, mul_one, show 6 = 2*3 by decide, pow_mul, sq, swap_mul_self, one_pow]
  have k : (swap i j * swap i a)^3 = 1 := by
    rw [show (swap i j * swap i a)^3 =
      (swap i j * swap i a * swap i j) * (swap i a * swap i j * swap i a) by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    have h3 (x y a b : α) : swap x y * swap a b * swap x y =
        swap (swap x y a) (swap x y b) := swap_apply_apply _ _ _ |>.symm
    rw [h3, h3, swap_apply_left, swap_apply_left]
    by_cases hj : j = a
    · subst j
      simp
    · rw [swap_apply_of_ne_of_ne (Ne.symm h') (Ne.symm hj), swap_apply_of_ne_of_ne (Ne.symm h) hj,
        swap_comm a j, swap_mul_self]
  rw [show 6 = 3*2 by decide, pow_mul, k, one_pow]

theorem two_swaps (i j a b : α) : (swap i j * swap a b)^6 = 1 := by
  by_cases ha : i = a
  · subst a
    exact two_common _ _ _
  by_cases hb : i = b
  · subst b
    rw [swap_comm a i]
    exact two_common _ _ _
  by_cases hc : j = a
  · subst a
    rw [swap_comm i j]
    exact two_common _ _ _
  by_cases hd : j = b
  · subst b
    rw [swap_comm i j, swap_comm a j]
    exact two_common _ _ _
  rw [show 6 = 2*3 by decide, pow_mul, (swap_commute ha hb hc hd).mul_pow]
  simp [sq]

theorem small_swap (i j : α) : Small 6 (swap i j) := by
  intro x
  rw [swap_inv, mul_assoc (swap i j), mul_assoc (swap i j),
    ← swap_apply_apply]
  exact two_swaps _ _ _ _

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p : ℕ} {α : Type*} {y : Perm α} {a b : α}

structure Long (p : ℕ) (y : Perm α) : Prop where
  pow : y^p = 1
  cyc : IsCycle y
  ord : orderOf y = p

theorem Long.of_ne [Fintype α] [Fact p.Prime] (hs : Fintype.card α < 2*p)
    (hy : y^p = 1) (hne : y ≠ 1) : Long p y := by
  have ho := (orderOf_eq_prime_iff (p := p)).mpr ⟨hy, hne⟩
  exact ⟨hy, isCycle_of_prime_order' (ho.symm ▸ (Fact.out : p.Prime)) (by rwa [ho]), ho⟩

def orbit (y : Perm α) (a : α) (i : ZMod p) : α := (y^i.val) a

@[simp] theorem orbit_zero (y : Perm α) (a : α) : orbit y a (0 : ZMod p) = a := by
  simp [orbit]

theorem Long.add [NeZero p] (h : Long p y) (a : α) (i j : ZMod p) :
    orbit y a (i+j) = orbit y (orbit y a j) i := by
  have he : y^(i+j).val = y ^ (i.val+j.val) := pow_block h.pow (by simp)
  rw [orbit, he, pow_add, mul_apply]
  rfl

theorem Long.act [NeZero p] (h : Long p y) (a : α) (i : ZMod p) (k : ℕ) :
    (y^k) (orbit y a i) = orbit y a ((k : ZMod p)+i) := by
  have he : y ^ (k : ZMod p).val = y^k := pow_block h.pow (by simp)
  rw [h.add, he.symm]
  rfl

theorem orbit_fixed (ha : y a = a) (i : ZMod p) : orbit y a i = a :=
  pow_apply_eq_self_of_apply_eq_self ha _

theorem Long.injective [NeZero p] [Fintype α] (h : Long p y) (ha : y a ≠ a) :
    Function.Injective (orbit (p := p) y a) := by
  intro i j e
  have hu : orbit y a (i-j) = a := by
    rw [sub_eq_neg_add, h.add, e, ← h.add, neg_add_cancel, orbit_zero]
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (h.cyc.pow_eq_one_iff.mpr ⟨a,ha,hu⟩)
  rw [h.ord] at hd
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simpa [sub_eq_zero] using hh

theorem Long.moves [NeZero p] (h : Long p y) (ha : y a ≠ a) (i : ZMod p) :
    y (orbit y a i) ≠ orbit y a i := by
  intro hb
  have e := (h.add a (-i) i)
  rw [neg_add_cancel, orbit_zero, orbit_fixed hb] at e
  exact ha (by rw [e]; exact hb)

theorem Long.onto [NeZero p] [Fintype α] (h : Long p y) (ha : y a ≠ a) (hb : y b ≠ b) :
    ∃ i : ZMod p, orbit y a i = b := by
  obtain ⟨k,hk⟩ := h.cyc.exists_pow_eq ha hb
  exact ⟨k, by simpa [hk] using (h.act a 0 k).symm⟩

theorem point_swap [DecidableEq α] (y : Perm α) (a b : α) (i : ZMod p) :
    point (swap a b) y i = swap (orbit y a i) (orbit y b i) :=
  (swap_apply_apply _ _ _).symm

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p : ℕ} {α : Type*} [DecidableEq α] {y : Perm α}
variable {a b : α} {i j l : ZMod p}

def mask (i j l : ZMod p) : Pairs p :=
  [(i,j),(l,j),(l,i),(l,j),(l,j)]

theorem mask_run (a b : α) (y : Perm α) (i j l : ZMod p) :
    let t := swap a b
    let B := (point t y j * point t y l)^2
    run t y (mask i j l) = point t y i * B * point t y i * B⁻¹ := by
  simp only [mask, run, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sq,
    point_swap, mul_inv_rev, swap_inv, mul_one, mul_assoc]

theorem star_eval {x u v w : α}
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let B := (swap x v * swap x w)^2
    swap x u * B * swap x u * B⁻¹ = swap x v * swap x u := by
  intro B
  have hb : B x = v := by
    simp only [B, sq, mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hxw.symm hvw.symm,
      swap_apply_right]
  have hu : B u = u := by
    simp only [B, sq, mul_apply, swap_apply_of_ne_of_ne hxu.symm huw,
      swap_apply_of_ne_of_ne hxu.symm huv]
  rw [mul_assoc, mul_assoc, ← mul_assoc B, ← swap_apply_apply, hb, hu,
    mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hxv.symm huv.symm, swap_apply_right, swap_comm v x]

theorem mask_star [NeZero p] [Fintype α] (h : Long p y) (ha : y a = a) (hb : y b ≠ b)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    run (swap a b) y (mask i j l) = swap a (orbit y b j) * swap a (orbit y b i) := by
  have hv (z : ZMod p) : a ≠ orbit y b z := fun hz =>
    (h.moves hb z) (by rw [← hz, ha])
  rw [mask_run]
  simp only [point_swap, orbit_fixed ha]
  exact star_eval (hv _) (hv _) (hv _) ((h.injective hb).ne hij)
    ((h.injective hb).ne hil) ((h.injective hb).ne hjl)

omit [DecidableEq α] in
theorem mask_trivial {I J L : Perm α} (hi : I * I = 1) (hj : J * J = 1) (hl : L * L = 1)
    (hc : Commute J L ∨ (Commute I J ∧ Commute I L)) :
    I * (J * L)^2 * I * ((J * L)^2)⁻¹ = 1 := by
  rcases hc with h | ⟨h,k⟩
  · rw [h.mul_pow, sq, sq, hj, hl, mul_one, mul_one, hi, inv_one, mul_one]
  · rw [((h.mul_right k).pow_right 2).eq, mul_assoc _ I I, hi, mul_one, mul_inv_cancel]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p : ℕ} {α : Type*} [DecidableEq α] {y : Perm α}
variable {a b : α} {i j l d : ZMod p}

theorem avoid [Fact p.Prime] (hp : 5 ≤ p) (i j : ZMod p) :
    ∃ l : ZMod p, i ≠ l ∧ j ≠ l ∧ i+l ≠ j+j ∧ i+j ≠ l+l := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by decide) h) (by omega)
  let bad : Finset (ZMod p) := {i,j,j+j-i,(i+j)/2}
  have hsmall : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have h1 := Finset.card_insert_le i {j,j+j-i,(i+j)/2}
    have h2 := Finset.card_insert_le j {j+j-i,(i+j)/2}
    have h3 := Finset.card_insert_le (j+j-i) {(i+j)/2}
    rw [Finset.card_singleton] at h3
    unfold bad
    omega
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  refine ⟨l,Ne.symm hl.1,Ne.symm hl.2.1,?_,?_⟩
  · exact fun e => hl.2.2.1 (eq_sub_iff_add_eq.mpr (by rw [add_comm, e]))
  · exact fun e => hl.2.2.2 ((eq_div_iff h₂).mpr (by rw [e, mul_two]))

theorem apart (hij : i ≠ j) (hil : i ≠ l)
    (he : i+l ≠ j+j) (hf : i+j ≠ l+l) (d : ZMod p) :
    (j ≠ l+d ∧ l ≠ j+d) ∨ (i ≠ j+d ∧ j ≠ i+d) ∧ (i ≠ l+d ∧ l ≠ i+d) := by
  by_cases h : j = l+d
  · right
    rw [h] at hij he hf ⊢
    exact ⟨⟨fun e => he (by rw [e]; ring),
      fun e => hil (add_right_cancel e.symm)⟩,hij,fun e =>
        hf (by calc
          _ = (i+d)+l := by ring
          _ = l+l := by rw [← e])⟩
  by_cases k : l = j+d
  · right
    rw [k] at hil he hf ⊢
    exact ⟨⟨hil, fun e => he (by calc
          _ = (i+d)+j := by ring
          _ = j+j := by rw [← e])⟩, fun e => hf (by rw [e]; ring),
      fun e => hij (add_right_cancel e.symm)⟩
  exact Or.inl ⟨h,k⟩

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p : ℕ} {α : Type*} [DecidableEq α] {y : Perm α}
variable {a b : α} {i j l : ZMod p}

theorem run_fixed (ha : y a = a) (hb : y b = b) (w : Pairs p) :
    run (swap a b) y w = 1 := by
  induction w with
  | nil => simp [run]
  | cons v w ih =>
    obtain ⟨i,j⟩ := v
    rw [run_cons, ih, point_swap, point_swap, orbit_fixed ha, orbit_fixed ha,
      orbit_fixed hb, orbit_fixed hb, swap_mul_self, mul_one]

variable [NeZero p] [Fintype α]

theorem mask_chord (h : Long p y) (ha : y a ≠ a) (hb : y b ≠ b)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (he : i+l ≠ j+j) (hf : i+j ≠ l+l) :
    run (swap a b) y (mask i j l) = 1 := by
  obtain ⟨d,rfl⟩ := h.onto ha hb
  let φ := orbit (p := p) y a
  have hi : Function.Injective φ := h.injective ha
  have co {r s : ZMod p} (hrs : r ≠ s) (f : r ≠ s+d ∧ s ≠ r+d) :
      Commute (swap (φ r) (φ (r+d))) (swap (φ s) (φ (s+d))) := by
    exact swap_commute (hi.ne hrs) (hi.ne f.1) (hi.ne f.2.symm)
      (hi.ne (fun e => hrs (add_right_cancel e)))
  rw [mask_run]
  simp only [point_swap, ← h.add]
  apply mask_trivial (swap_mul_self _ _) (swap_mul_self _ _) (swap_mul_self _ _)
  exact (apart hij hil he hf d).imp (co hjl) (fun k => ⟨co hij k.1,co hil k.2⟩)

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p : ℕ}

def rays {α : Type*} [DecidableEq α] (a : α) (φ : ZMod p → α) (u : List (ZMod p)) :
    Perm α := (u.map (fun i => swap a (φ i))).prod

def Paint (w : Pairs p) (u : List (ZMod p)) : Prop :=
  ∀ {n : ℕ} {y : Perm (Fin n)} {a b : Fin n}, Long p y → y b ≠ b →
   (y a = a → run (swap a b) y w = rays a (orbit y b) u) ∧
   (y a ≠ a → run (swap a b) y w = 1)

theorem Paint.append {w v : Pairs p} {u l : List (ZMod p)}
    (hw : Paint w u) (hv : Paint v l) : Paint (w++v) (u++l) := by
  intro n y a b h hb
  rw [run_append]
  constructor
  · intro ha
    rw [(hw h hb).1 ha,(hv h hb).1 ha]
    simp only [rays, List.map_append, List.prod_append]
  · intro ha
    rw [(hw h hb).2 ha,(hv h hb).2 ha, mul_one]

theorem paint_pair [Fact p.Prime] (hp : 5 ≤ p) (j i : ZMod p) :
    ∃ w : Pairs p, w.length ≤ 5 ∧ Paint w [j,i] := by
  by_cases h : i = j
  · subst j
    refine ⟨[], by simp, ?_⟩
    intro n y a b h hb
    simp [rays, run]
  · obtain ⟨l,hil,hjl,he,hf⟩ := avoid hp i j
    refine ⟨mask i j l, by simp [mask], ?_⟩
    intro n y a b hy hb
    exact ⟨fun ha => by simpa [rays] using mask_star hy ha hb h hil hjl,
      fun ha => mask_chord hy ha hb h hil hjl he hf⟩

theorem paint_even [Fact p.Prime] (hp : 5 ≤ p) (u : List (ZMod p)) (he : u.length % 2 = 0) :
    ∃ w : Pairs p, 2*w.length ≤ 5*u.length ∧ Paint w u := by
  match u with
  | [] =>
    refine ⟨[], by simp, ?_⟩
    intro n y a b h hb
    simp [rays, run]
  | [_] => simp at he
  | j::i::u =>
    simp only [List.length_cons] at he
    obtain ⟨w,h1,h2⟩ := paint_pair hp j i
    obtain ⟨v,k1,k2⟩ := paint_even hp u (by omega)
    exact ⟨w++v, by simp only [List.length_append, List.length_cons]; omega, h2.append k2⟩

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p n : ℕ} {y g h : Perm (Fin n)} {a b : Fin n} {σ τ : Perm (ZMod p)}

structure Acts (y : Perm (Fin n)) (b : Fin n) (σ : Perm (ZMod p)) (g : Perm (Fin n)) : Prop where
  inside (i : ZMod p) : g (orbit y b i) = orbit y b (σ i)
  outside (z : Fin n) : y z = z → g z = z

theorem Acts.mul (hg : Acts y b σ g) (hh : Acts y b τ h) : Acts y b (σ*τ) (g*h) := by
  constructor
  · intro i
    rw [mul_apply, hh.inside, hg.inside, mul_apply]
  · intro z hz
    rw [mul_apply, hh.outside z hz, hg.outside z hz]

theorem rays_append (a : Fin n) (φ : ZMod p → Fin n) (u v : List (ZMod p)) :
    rays a φ (u++v) = rays a φ u * rays a φ v := by
  simp only [rays, List.map_append, List.prod_append]

variable [NeZero p]

theorem acts_swap (h : Long p y) (ha : y a = a) (hb : y b ≠ b)
    {i j : ZMod p} (hij : i ≠ j) :
    Acts y b (swap i j) (rays a (orbit y b) [i,j,i]) := by
  let φ := orbit (p := p) y b
  have hi : Function.Injective φ := h.injective hb
  have hev (z : Fin n) (hz : y z = z) (t : ZMod p) : z ≠ φ t := fun he =>
    (h.moves hb t) (by rw [← show z = orbit y b t from he, hz])
  have he : rays a φ [i,j,i] = swap (φ i) (φ j) := by
    simp only [rays, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc, mul_swap_eq_swap_mul (swap a (φ i)) a (φ j), swap_apply_left,
      swap_apply_of_ne_of_ne (hev a ha j).symm (hi.ne hij.symm), mul_swap_mul_self]
  rw [he]
  constructor
  · intro z
    change swap (φ i) (φ j) (φ z) = φ (swap i j z)
    by_cases hzi : z = i
    · rw [hzi, swap_apply_left, swap_apply_left]
    by_cases hzj : z = j
    · rw [hzj, swap_apply_right, swap_apply_right]
    rw [swap_apply_of_ne_of_ne (hi.ne hzi) (hi.ne hzj), swap_apply_of_ne_of_ne hzi hzj]
  · intro z hz
    exact swap_apply_of_ne_of_ne (hev z hz _) (hev z hz _)

theorem factor_rays (σ : Perm (ZMod p)) :
    ∃ u : List (ZMod p), u.length ≤ 3*σ.support.card ∧
      ∀ {n} {y : Perm (Fin n)} {a b}, Long p y → y a = a → y b ≠ b →
        Acts y b σ (rays a (orbit y b) u) := by
  by_cases he : σ = 1
  · subst σ
    refine ⟨[], by simp, ?_⟩
    intro n y a b _ _ _
    constructor <;> simp [rays]
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! h
    exact he (Perm.ext h)
  have hl := card_support_swap_mul hi
  obtain ⟨u, hu, eq⟩ := factor_rays (swap i (σ i) * σ)
  refine ⟨[i,σ i,i] ++ u, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
  intro n y a b h ha hb
  rw [rays_append]
  simpa only [swap_mul_self_mul] using
    (acts_swap h ha hb hi.symm).mul (eq h ha hb)
termination_by σ.support.card

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p n : ℕ} {y : Perm (Fin n)} {a b : Fin n}

def Program (w : Pairs p) (σ : Perm (ZMod p)) : Prop :=
  ∀ {n : ℕ} {y : Perm (Fin n)} {a b : Fin n}, Long p y → y b ≠ b →
    (y a = a → Acts y b σ (run (swap a b) y w)) ∧
    (y a ≠ a → run (swap a b) y w = 1)

theorem square [Fact p.Prime] (hp : 5 ≤ p) (σ : Perm (ZMod p)) :
    ∃ w : Pairs p, w.length ≤ 15*p ∧ Program w (σ*σ) := by
  obtain ⟨u,hu,hs⟩ := factor_rays σ
  have hsize := σ.support.card_le_univ
  rw [ZMod.card] at hsize
  obtain ⟨w,hw,hg⟩ := paint_even hp (u++u) (by rw [List.length_append]; omega)
  rw [List.length_append] at hw
  refine ⟨w,by omega, ?_⟩
  intro n y a b h hb
  refine ⟨?_,(hg h hb).2⟩
  intro ha
  rw [(hg h hb).1 ha, rays_append]
  exact (hs h ha hb).mul (hs h ha hb)

def revPair (w : Pairs p) : Pairs p := w.reverse.map Prod.swap

@[simp] theorem revPair_length (w : Pairs p) : (revPair w).length = w.length := by
  simp [revPair]

theorem revPair_run (y : Perm (Fin n)) (a b : Fin n) (w : Pairs p) :
    run (swap a b) y (revPair w) = (run (swap a b) y w)⁻¹ := by
  induction w with
  | nil => simp [revPair, run]
  | cons s w ih =>
    obtain ⟨i,j⟩ := s
    rw [show revPair ((i,j)::w) = revPair w ++ [(j,i)] by simp [revPair],
      run_append, ih, run_cons, run_cons, mul_inv_rev, mul_inv_rev]
    simp only [point_swap, swap_inv, run, List.map_nil, List.prod_nil, mul_one]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p n : ℕ} {y g : Perm (Fin n)} {b : Fin n} {σ : Perm (ZMod p)}

theorem Acts.dilate [NeZero p] (h : Long p y) (hb : y b ≠ b)
    (hg : Acts y b σ g) (he : ∀ i, σ (1+i) = (4 : ZMod p)+σ i) :
    g * y * g⁻¹ = y^4 := by
  rw [mul_inv_eq_iff_eq_mul]
  ext z
  by_cases hz : y z = z
  · rw [mul_apply, mul_apply, hz, hg.outside _ hz, pow_apply_eq_self_of_apply_eq_self hz]
  obtain ⟨i,rfl⟩ := h.onto hb hz
  have ht : y (orbit y b i) = orbit y b (1+i) := by simpa using h.act b i 1
  rw [mul_apply, mul_apply, ht, hg.inside, hg.inside, he, h.act]
  simp only [Nat.cast_ofNat]

theorem Acts.shift [NeZero p] (h : Long p y) (hb : y b ≠ b)
    (hg : Acts y b σ g) (d : ZMod p) (he : ∀ i, σ i = d+i) : g = y^d.val := by
  ext z
  by_cases hz : y z = z
  · rw [hg.outside _ hz, pow_apply_eq_self_of_apply_eq_self hz]
  obtain ⟨i,rfl⟩ := h.onto hb hz
  rw [hg.inside, he, h.act, ZMod.natCast_zmod_val]

def Only (w : Pairs p) (P : ∀ {n}, Perm (Fin n) → Perm (Fin n) → Prop) : Prop :=
  ∀ {n : ℕ} {y : Perm (Fin n)} {a b : Fin n}, Long p y → y b ≠ b →
    (y a = a → P y (run (swap a b) y w)) ∧
    (y a ≠ a → run (swap a b) y w = 1)

theorem cast_ne {j : ℕ} (hj : 0 < j) (hp : j < p) : (j : ZMod p) ≠ 0 :=
  fun e => Nat.not_le.mpr hp (Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff _ _).mp e))

variable [Fact p.Prime]

theorem dilation (hp : 5 ≤ p) :
    ∃ w : Pairs p, w.length ≤ 15*p ∧ Only w (fun y g => g * y * g⁻¹ = y^4) := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_ne (j := 2) (by decide) (p := p) (by omega)
  let s := Equiv.mulLeft₀ (2 : ZMod p) h2
  obtain ⟨w,hw,hs⟩ := square hp s
  refine ⟨w, hw, ?_⟩
  intro n y a b h hb
  refine ⟨fun ha => ((hs h hb).1 ha).dilate h hb ?_, (hs h hb).2⟩
  intro i
  simp only [mul_apply, s, Equiv.mulLeft₀_apply]
  ring

theorem translation (hp : 5 ≤ p) (d : ZMod p) :
    ∃ w : Pairs p, w.length ≤ 15*p ∧ Only w (fun y g => g = y^d.val) := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using cast_ne (j := 2) (by decide) (p := p) (by omega)
  let s := Equiv.addLeft (d/2)
  obtain ⟨w,hw,hs⟩ := square hp s
  refine ⟨w, hw, ?_⟩
  intro n y a b h hb
  refine ⟨fun ha => ((hs h hb).1 ha).shift h hb d ?_, (hs h hb).2⟩
  intro i
  change d/2 + (d/2+i) = d+i
  rw [← add_assoc, ← mul_two, div_mul_cancel₀ _ h2]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p n : ℕ} {y : Perm (Fin n)} {w : Pairs p}

def star (y : Perm (Fin n)) (a b : Fin n) : Bool :=
  if y a = a then decide (y b ≠ b) else decide (y b = b)

theorem Only.test {P : ∀ {n}, Perm (Fin n) → Perm (Fin n) → Prop}
    (hw : Only w @P) (h : Long p y) (a b : Fin n) :
    (star y a b = true → P y (run (swap a b) y w)) ∧
    (star y a b ≠ true → run (swap a b) y w = 1) := by
  by_cases ha : y a = a <;> by_cases hb : y b = b
  · simp [star, ha, hb, run_fixed ha hb]
  · exact ⟨fun _ => ((hw (a := a) h hb).1 ha), fun k => (k (by simp [star,ha,hb])).elim⟩
  · rw [swap_comm a b]
    exact ⟨fun _ => ((hw (a := b) h ha).1 hb), fun k => (k (by simp [star,ha,hb])).elim⟩
  · simp [star, ha, hb, (hw h hb).2 ha]

def hits (y : Perm (Fin n)) (a : Fin n) (l : List (Fin n)) : ℕ := (l.filter (star y a)).length

theorem hits_all (h : Long p y) (a : Fin n) :
    hits y a Finset.univ.toList = p ∨ hits y a Finset.univ.toList = n-p := by
  have h1 : y.support.card = p := h.cyc.orderOf.symm.trans h.ord
  have h2 : (Finset.univ.filter (fun b => y b ≠ b)).card = p := h1
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun b => y b = b)
  rw [Finset.card_univ, Fintype.card_fin, h2] at h3
  unfold hits
  rw [← List.toFinset_card_of_nodup (Finset.univ.nodup_toList.filter _),
    List.toFinset_filter, Finset.toList_toFinset]
  by_cases ha : y a = a
  · left
    simpa [star, ha] using h2
  · right
    simp only [star, if_neg ha, decide_eq_true_eq]
    omega

def hubs (a : Fin n) (l : List (Fin n)) := l.map (swap a)

theorem hubs_small (a : Fin n) (l : List (Fin n)) :
    ∀ t ∈ hubs a l, t⁻¹ = t ∧ Small 6 t := by
  intro t ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨swap_inv _ _, small_swap a b⟩

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {p n : ℕ} {y : Perm (Fin n)} {w : Pairs p} {d : ZMod p}

theorem hub_dilate (hw : Only w (fun y g => g * y * g⁻¹ = y^4)) (h : Long p y)
    (a : Fin n) (l : List (Fin n)) (u : ℕ) :
    nest w (revPair w) (fun z => z^u) (hubs a l) y = y ^ (4^hits y a l * u) := by
  induction l with
  | nil => simp [hits, hubs, nest]
  | cons b l ih =>
    change run (swap a b) y w * nest w (revPair w) (fun z => z^u) (hubs a l) y *
      run (swap a b) y (revPair w) = _
    rw [ih, revPair_run, ← conj_pow]
    by_cases ht : star y a b = true
    · rw [(hw.test h a b).1 ht, ← pow_mul]
      simp only [hits, List.filter_cons_of_pos ht, List.length_cons, pow_succ', Nat.mul_assoc]
    · rw [(hw.test h a b).2 ht]
      simp [hits, ht]

theorem hub_shift (hw : Only w (fun y g => g = y^d.val)) (h : Long p y)
    (a : Fin n) (l : List (Fin n)) (v : ℕ) :
    nest [] w (fun z => z^v) (hubs a l) y = y ^ (v + hits y a l * d.val) := by
  induction l with
  | nil => simp [hits, hubs, nest]
  | cons b l ih =>
    change run (swap a b) y ([] : Pairs p) * nest [] w (fun z => z^v) (hubs a l) y *
      run (swap a b) y w = _
    rw [ih, show run (swap a b) y ([] : Pairs p) = 1 by simp [run], one_mul]
    by_cases ht : star y a b = true
    · rw [(hw.test h a b).1 ht, ← pow_add]
      simp only [hits, List.filter_cons_of_pos ht, List.length_cons, Nat.succ_mul, Nat.add_assoc]
    · rw [(hw.test h a b).2 ht, mul_one]
      simp [hits, ht]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
variable {p r : ℕ} {G : Type*} [Group G] {y : G}

def scale (r : ℕ) (w : Pairs p) : Pairs (p*r) :=
  w.map (fun t => (↑(r*t.1.val), ↑(r*t.2.val)))

@[simp] theorem scale_length (r : ℕ) (w : Pairs p) : (scale r w).length = w.length := by
  simp [scale]

theorem point_scale [NeZero (p*r)] (h : y^(p*r) = 1) (t : G) (i : ZMod p) :
    point t y ((r*i.val : ℕ) : ZMod (p*r)) = point t (y^r) i := by
  have he : y ^ ((r*i.val : ℕ) : ZMod (p*r)).val = y^(r*i.val) := pow_block h (by simp)
  simp only [point, he, pow_mul]

theorem run_scale [NeZero (p*r)] (h : y^(p*r) = 1) (t : G) (w : Pairs p) :
    run t y (scale r w) = run t (y^r) w := by
  simp only [scale, run, List.map_map, Function.comp_def, point_scale h]

theorem nest_scale [NeZero (p*r)] (h : y^(p*r) = 1) (w v : Pairs p) (u : ℕ) (ts : List G) :
    nest (scale r w) (scale r v) (fun x => x^(r*u)) ts y =
      nest w v (fun x => x^u) ts (y^r) := by
  induction ts with
  | nil => simp [nest, pow_mul]
  | cons t ts ih =>
    rw [nest, run_scale h, run_scale h, ih, nest]

theorem nest_one (w v : Pairs p) (u : ℕ) (ts : List G)
    (ht : ∀ t ∈ ts, t⁻¹ = t) : nest w v (fun x => x^u) ts 1 = 1 := by
  induction ts with
  | nil => simp [nest]
  | cons t ts ih =>
    have er (l : Pairs p) : run t 1 l = 1 := by
      have he : t*t = 1 := by simpa only [ht t (List.mem_cons_self ..)] using inv_mul_cancel t
      simp [run, point, he]
    rw [nest, er, er, ih (fun g h => ht g (List.mem_cons_of_mem _ h)), mul_one, mul_one]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n p : ℕ} [Fact p.Prime]

theorem fermat_four (hp : 5 ≤ p) : (4 : ZMod p)^p = 4 := by
  have h4 : (4 : ZMod p) ≠ 0 := by simpa using cast_ne (p := p) (j := 4) (by decide) (by omega)
  let u := Units.mk0 (4 : ZMod p) h4
  have hu : u ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  rw [Fintype.card_units, ZMod.card] at hu
  have he := congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) hu
  have hv : (4 : ZMod p)^(p-1) = 1 := by simpa [u] using he
  calc
    _ = (4 : ZMod p)^(p-1+1) := by rw [Nat.sub_add_cancel (by omega)]
    _ = 4 := by rw [pow_succ, hv, one_mul]

theorem digits (hp : 5 ≤ p) (hn : p < n) (hn' : n < 2*p) :
    ∃ u v : ℕ, ∃ d : ZMod p, u+v = p-1 ∧
      ∀ m : ℕ, m = p ∨ m = n-p →
        (4 : ZMod p)^m * u + (v + (m : ZMod p)*d) = 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using cast_ne (p := p) (j := 3) (by decide) (by omega)
  let u := (3 : ZMod p)⁻¹
  let v := p-1-u.val
  have hv : u.val + v = p-1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt (ZMod.val_lt _))
  let b := ((n-p : ℕ) : ZMod p)
  have hb : b ≠ 0 := cast_ne (by omega) (by omega)
  let d := -((4 : ZMod p)^(n-p)*u+v)/b
  refine ⟨u.val,v,d,hv,?_⟩
  intro m hm
  rw [ZMod.natCast_zmod_val]
  rcases hm with hm | hm <;> subst m
  · have hsum : u + (v : ZMod p) = -1 := by
      have e := congrArg (fun k : ℕ => (k : ZMod p)) hv
      simpa [Nat.cast_sub (show 1 ≤ p by omega)] using e
    have hu : 3*u = 1 := mul_inv_cancel₀ h3
    rw [fermat_four hp, ZMod.natCast_self, zero_mul, add_zero]
    calc
      _ = 3*u+(u+v) := by ring
      _ = 0 := by rw [hsum, hu, add_neg_cancel]
  · rw [← add_assoc, show ((n-p : ℕ) : ZMod p)*d = -((4 : ZMod p)^(n-p)*u+v) by
      exact mul_div_cancel₀ _ hb, add_neg_cancel]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n p r u v : ℕ} {w s : Pairs p} {d : ZMod p} {y : Perm (Fin n)}

noncomputable def formula (a : Fin n) (u v : ℕ) (w s : Pairs p) (y : Perm (Fin n)) :=
  let ts := hubs a Finset.univ.toList
  nest w (revPair w) (fun x => x^u) ts y * nest [] s (fun x => x^v) ts y

theorem formula_one [Fact p.Prime] (hn : n < 2*p)
    (hw : Only w (fun y g => g * y * g⁻¹ = y^4))
    (hs : Only s (fun y g => g = y^d.val))
    (he : ∀ m : ℕ, m = p ∨ m = n-p →
       (4 : ZMod p)^m * u + (v + (m : ZMod p)*d) = 0)
    (a : Fin n) (hy : y^p = 1) : formula a u v w s y = 1 := by
  by_cases h : y = 1
  · subst y
    have ht : ∀ t ∈ hubs a Finset.univ.toList, t⁻¹ = t :=
      fun t h => (hubs_small _ _ t h).1
    simp only [formula, nest_one _ _ _ _ ht, mul_one]
  have hl := Long.of_ne (by simpa using hn) hy h
  simp only [formula, hub_dilate hw hl, hub_shift hs hl, ← pow_add]
  have e := he _ (hits_all hl a)
  apply (pow_block hy (b := 0) ?_).trans (pow_zero _)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
    Nat.cast_zero] using e

noncomputable def expanded (a : Fin n) (r u v : ℕ) (w s : Pairs p) (y : Perm (Fin n)) :=
  let ts := hubs a Finset.univ.toList
  nest (scale r w) (scale r (revPair w)) (fun x => x^(r*u)) ts y *
    nest (scale r []) (scale r s) (fun x => x^(r*v)) ts y

theorem expanded_spec [NeZero (p*r)] (a : Fin n) (u v : ℕ) (w s : Pairs p)
    (hy : y^(p*r) = 1) : expanded a r u v w s y = formula a u v w s (y^r) := by
  simp only [expanded, formula, nest_scale hy]

theorem action [Fact p.Prime] (hp : 5 ≤ p) (hn : p < n) (hn' : n < 2*p) (a : Fin n) :
    ∃ u v : ℕ, ∃ w s : Pairs p, u+v = p-1 ∧ w.length ≤ 15*p ∧ s.length ≤ 15*p ∧
      ∀ y : Perm (Fin n), y^p = 1 → formula a u v w s y = 1 := by
  obtain ⟨u,v,d,he,hd⟩ := digits hp hn hn'
  obtain ⟨w,hw,h1⟩ := dilation hp
  obtain ⟨s,hs,h2⟩ := translation hp d
  exact ⟨u,v,w,s,he,hw,hs,fun _ => formula_one hn' h1 h2 hd a⟩

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n p r c d Q R : ℕ}

def Funds (n p r c d Q R : ℕ) : Prop :=
  (30*p+8)*(p*r-1) ≤ R*c ∧
  (15*p+8)*(p*r-1) ≤ R*d ∧
  n*c+n*d ≤ r*(p-1) ∧
  ((p*r-1) + n*((30*p+8)*(p*r-1))) + ((p*r-1) + n*((15*p+8)*(p*r-1))) ≤
    Q*(r*(p-1)-(n*c+n*d))

theorem traced [NeZero p] (hR : R.Coprime p) (h6 : Nat.Coprime 6 p)
    (a : Fin n) (u k : ℕ) (w v : Pairs p) (h : w.length+v.length ≤ k)
    (fit : (k+8)*(p-1) ≤ R*c) :
    Trace p Q R (n*c) ((p-1)+n*((k+8)*(p-1))) u
      (nest w v (fun x => x^u) (hubs a Finset.univ.toList)) := by
  obtain ⟨hw,hv⟩ := cost_bound Q R c w v
  have h1 := hv.trans ((Nat.mul_le_mul_right (p-1) (by omega : w.length+v.length+6 ≤ k+8)).trans fit)
  have h2 := hw.trans (Nat.mul_le_mul_right (p-1) (by omega : w.length+v.length+8 ≤ k+8))
  have z := (power_trace Q R p u (Perm (Fin n))).nest hR h6 _ (hubs_small a Finset.univ.toList) w v h1
  rw [show (hubs a Finset.univ.toList).length = n by simp [hubs], Nat.zero_add] at z
  obtain ⟨m,hm,hm',htr⟩ := z
  exact ⟨m,hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n h2) _),hm',htr⟩

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n p r c d Q R S : ℕ}

def Split (n S T Q R : ℕ) : Prop :=
  Monoid.exponent (Perm (Fin n)) = S * (T*(Q*R)) ∧
  ∀ x : Perm (Fin n), (x^S)^T = 1 ∨ (x^S)^Q = 1 ∨ (x^S)^R = 1

/-- All stars of a single vertex suffice. The extra factor r pays for the
number of groups, while the order p controls the action on the long cycle. -/
theorem hub (hP : p.Prime) (hp : 5 ≤ p) (hn : p < n) (hn' : n < 2*p) (hr : 0 < r)
    (hR : R.Coprime (p*r)) (h6 : Nat.Coprime 6 (p*r))
    (hs : Split n S (p*r) Q R) (hfit : Funds n p r c d Q R) :
    Shorter (Perm (Fin n)) := by
  let : Fact p.Prime := ⟨hP⟩
  let : NeZero (p*r) := ⟨(Nat.mul_pos hP.pos hr).ne'⟩
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨u,v,w,s,hu,hw,hb,ha⟩ := action hp hn hn' a
  obtain ⟨fc,fd,hk,hq⟩ := hfit
  have x := traced (Q := Q) hR h6 a (r*u) (30*p) (scale r w) (scale r (revPair w))
    (by rw [scale_length, scale_length, revPair_length]; omega) fc
  have y := traced (Q := Q) hR h6 a (r*v) (15*p) (scale r []) (scale r s)
    (by rw [scale_length, scale_length, List.length_nil]; omega) fd
  have h : Trace (p*r) Q R (n*c+n*d) _ (r*u + r*v) (expanded a r u v w s) := x.mul y
  rw [← Nat.mul_add r u v, hu] at h
  apply h.close (Nat.mul_pos hr (by omega)) (by
    rw [Nat.mul_comm p]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hr) hk hq hs.1 hs.2
  intro z hz
  have hy : ((z^S)^(Q*R))^(p*r) = 1 := by
    rw [← pow_mul, Nat.mul_comm (Q*R), pow_mul, hz, one_pow]
  rw [expanded_spec _ _ _ _ _ hy]
  exact ha _ (by rw [← pow_mul, Nat.mul_comm r]; exact hy)

end ShortMonomial.Packet

/- Enough prime divisors and an explicit threshold. The binomial estimate follows the elementary strategy of Mathlib.NumberTheory.Bertrand. -/

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n S T Q R m : ℕ}

def period : ℕ → ℕ
  | 0 => 1
  | n+1 => (period n).lcm (n+1)

theorem period_dvd (n D : ℕ) :
    period n ∣ D ↔ ∀ j : ℕ, 2 ≤ j → j ≤ n → j ∣ D := by
  induction n with
  | zero =>
    rw [period]
    exact iff_of_true (one_dvd _) (fun j hj h => by omega)
  | succ n ih =>
    rw [period]
    constructor
    · intro h j hj hl
      rcases Nat.eq_or_lt_of_le hl with rfl|hh
      · exact (Nat.dvd_lcm_right _ _).trans h
      exact ih.mp ((Nat.dvd_lcm_left _ _).trans h) j hj (by omega)
    · intro h
      apply Nat.lcm_dvd (ih.mpr (fun j hj hl => h _ hj (by omega)))
      cases n with
      | zero => exact one_dvd _
      | succ k => exact h _ (by omega) le_rfl

theorem exponent_eq (n : ℕ) : Monoid.exponent (Perm (Fin n)) = period n := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd]
    intro x
    rw [← lcm_cycleType, Multiset.lcm_dvd]
    exact fun j h => (period_dvd _ _).mp (dvd_refl _) j (two_le_of_mem_cycleType h) (cycle_le h)
  exact (period_dvd _ _).mpr (fun _ hj hl => dvd_exp_of_le hj hl)

theorem all_killed {D : ℕ} {x : Perm (Fin n)}
    (h : ∀ m ∈ x.cycleType, m ∣ D) : x^D = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
  exact h

theorem one_long {x : Perm (Fin n)} (hx : m ∈ x.cycleType)
    (hm : m ∣ S*T) (h : period (n-m) ∣ S) : (x^S)^T = 1 := by
  obtain ⟨l,he⟩ := Multiset.exists_cons_of_mem hx
  rw [← pow_mul]
  apply all_killed
  intro j hj
  have h2 := two_le_of_mem_cycleType hj
  rw [he, Multiset.mem_cons] at hj
  rcases hj with rfl|hl
  · exact hm
  obtain ⟨l',ht⟩ := Multiset.exists_cons_of_mem hl
  have hs := sum_cycleType_le x
  rw [he,ht,Multiset.sum_cons,Multiset.sum_cons,Fintype.card_fin] at hs
  exact dvd_mul_of_dvd_left ((period_dvd _ _).mp h j h2 (by omega)) _

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n S T Q R p r c d : ℕ}

def test (n S T Q R : ℕ) :=
  (List.range (n+1)).all fun m =>
    decide (m < 2 ∨ m ∣ S*R ∨ ((m ∣ S*T ∨ m ∣ S*Q) ∧ period (n-m) ∣ S))

theorem by_test (h : test n S T Q R = true) (x : Perm (Fin n)) :
    (x^S)^T = 1 ∨ (x^S)^Q = 1 ∨ (x^S)^R = 1 := by
  by_cases he : ∀ m ∈ x.cycleType, m ∣ S*R
  · exact Or.inr (Or.inr (by rw [← pow_mul]; exact all_killed he))
  simp only [not_forall] at he
  obtain ⟨m,hm,hn⟩ := he
  have hh := List.all_eq_true.mp h m (List.mem_range.mpr (Nat.lt_succ_of_le (cycle_le hm)))
  obtain ⟨h1,h2⟩ := ((of_decide_eq_true hh).resolve_left (Nat.not_lt.mpr
    (two_le_of_mem_cycleType hm))).resolve_left hn
  rcases h1 with h1|h1
  · exact Or.inl (one_long hm h1 h2)
  · exact Or.inr (Or.inl (one_long hm h1 h2))

theorem of_tests (he : period n = S*(T*(Q*R)))
    (h : test n S T Q R = true ∨ test n S T R Q = true) : Split n S T Q R := by
  refine ⟨(exponent_eq n).trans he,?_⟩
  intro x
  rcases h with h|h
  · exact by_test h x
  · exact (by_test h x).imp_right Or.symm

theorem certified (p r S Q R c d : ℕ)
    (h : p.Prime ∧ 5 ≤ p ∧ p < n ∧ n < 2*p ∧ 0 < r ∧
      R.Coprime (p*r) ∧ Nat.Coprime 6 (p*r) ∧ period n = S*((p*r)*(Q*R)) ∧
      (test n S (p*r) Q R = true ∨ test n S (p*r) R Q = true) ∧ Funds n p r c d Q R) :
    Shorter (Perm (Fin n)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  exact hub h1 h2 h3 h4 h5 h6 h7 (of_tests h8 h9) h10

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

theorem through55 {n : ℕ} (hl : 47 ≤ n) (hr : n ≤ 55) : Shorter (Perm (Fin n)) := by
  have hh : n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply near_odd_prime_power (p := 47) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 47) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 7) (a := 2) <;> decide +kernel
  · apply near_odd_prime_power (p := 7) (a := 2) <;> decide +kernel
  · apply certified 29 7 232792560 697245 94054 2 1
    unfold Funds
    decide +kernel
  · apply certified 31 7 232792560 470235 130462 2 1
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 53) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 53) (a := 1) <;> decide +kernel
  · apply certified 37 47 12252240 11785890 654073 3 2
    unfold Funds
    decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

theorem through64 {n : ℕ} (hl : 56 ≤ n) (hr : n ≤ 64) : Shorter (Perm (Fin n)) := by
  have hh : n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply certified 37 7 232792560 4391633 620310 1 1
    unfold Funds
    decide +kernel
  · apply certified 37 7 232792560 4391633 620310 1 1
    unfold Funds
    decide +kernel
  · apply certified 37 7 232792560 4391633 620310 1 1
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 59) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 59) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 61) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 61) (a := 1) <;> decide +kernel
  · apply certified 47 7 720720 13069691640030 190747 3 2
    unfold Funds
    decide +kernel
  · apply certified 47 7 12252240 1537610781180 190747 3 2
    unfold Funds
    decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

theorem through73 {n : ℕ} (hl : 65 ≤ n) (hr : n ≤ 73) : Shorter (Perm (Fin n)) := by
  have hh : n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply certified 43 47 232792560 13174143780 190747 14 7
    unfold Funds
    decide +kernel
  · apply certified 41 7 26771144400 806694276 190747 2 1
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 67) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 67) (a := 1) <;> decide +kernel
  · apply certified 47 7 232792560 4289124810660 241133 2 1
    unfold Funds
    decide +kernel
  · apply certified 53 7 232792560 3803563511340 241133 3 2
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 71) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 71) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 73) (a := 1) <;> decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

theorem through82 {n : ℕ} (hl : 74 ≤ n) (hr : n ≤ 82) : Shorter (Perm (Fin n)) := by
  have hh : n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ n = 81 ∨ n = 82 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply near_odd_prime_power (p := 73) (a := 1) <;> decide +kernel
  · apply certified 59 61 720720 455792426254406220 347261 19 10
    unfold Funds
    decide +kernel
  · apply certified 59 61 12252240 26811319191435660 347261 19 10
    unfold Funds
    decide +kernel
  · apply certified 59 61 12252240 26811319191435660 347261 19 10
    unfold Funds
    decide +kernel
  · apply certified 59 61 232792560 1411122062707140 347261 19 10
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 79) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 79) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 4) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 4) <;> decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

theorem through91 {n : ℕ} (hl : 83 ≤ n) (hr : n ≤ 91) : Shorter (Perm (Fin n)) := by
  have hh : n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply near_odd_prime_power (p := 83) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 83) (a := 1) <;> decide +kernel
  · apply certified 67 71 12252240 289481813309930821020 478661 21 11
    unfold Funds
    decide +kernel
  · apply certified 67 71 232792560 15235884911048990580 478661 21 11
    unfold Funds
    decide +kernel
  · apply certified 67 71 232792560 15235884911048990580 478661 21 11
    unfold Funds
    decide +kernel
  · apply certified 67 71 232792560 15235884911048990580 478661 21 11
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 89) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 89) (a := 1) <;> decide +kernel
  · apply certified 71 73 232792560 1020804289040282368860 583573 19 10
    unfold Funds
    decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

theorem through100 {n : ℕ} (hl : 92 ≤ n) (hr : n ≤ 100) : Shorter (Perm (Fin n)) := by
  have hh : n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 ∨ n = 100 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply certified 71 73 232792560 1020804289040282368860 583573 19 10
    unfold Funds
    decide +kernel
  · apply certified 71 73 232792560 1020804289040282368860 583573 19 10
    unfold Funds
    decide +kernel
  · apply certified 71 73 5354228880 44382795175664450820 583573 19 10
    unfold Funds
    decide +kernel
  · apply certified 71 73 5354228880 44382795175664450820 583573 19 10
    unfold Funds
    decide +kernel
  · apply certified 71 73 26771144400 8876559035132890164 583573 19 10
    unfold Funds
    decide +kernel
  · apply near_odd_prime_power (p := 97) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 97) (a := 1) <;> decide +kernel
  · apply certified 73 79 26771144400 630235691494435201644 716539 18 9
    unfold Funds
    decide +kernel
  · apply certified 73 79 80313433200 210078563831478400548 716539 18 9
    unfold Funds
    decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n S T Q R p r m : ℕ}

theorem single_divisor (hn : m ≤ n) (hm : 2 ≤ m) (hp : n < 2*p) (hd : p ∣ m) : m = p := by
  obtain ⟨d,rfl⟩ := hd
  rcases Nat.lt_or_ge d 2 with h|h
  · have : d ≠ 0 := by rintro rfl; simp at hm
    rw [show d = 1 by omega, mul_one]
  · have := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 2] at this
    omega

theorem split_high (he : period n = S*(T*(Q*R)))
    (h : ∀ p : ℕ, p.Prime → p ∣ T*(Q*R) → n < 2*p) : Split n S T Q R := by
  apply of_tests he
  left
  apply List.all_eq_true.mpr
  intro m hm
  have hn := Nat.le_of_lt_succ (List.mem_range.mp hm)
  apply decide_eq_true
  by_cases h2 : m < 2
  · exact Or.inl h2
  right
  have h2 := Nat.le_of_not_lt h2
  by_cases hc : m.Coprime (T*Q)
  · left
    apply hc.dvd_of_dvd_mul_left
    rw [show T*Q*(S*R) = S*(T*(Q*R)) by ring, ← he]
    exact (period_dvd _ _).mp (dvd_refl _) m h2 hn
  obtain ⟨k,hk,hd,he'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hl : n < 2*k := h k hk (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left he' _)
  have hmk := single_divisor hn h2 hl hd
  subst m
  right
  refine ⟨(hk.dvd_mul.mp he').imp (fun z => dvd_mul_of_dvd_right z _)
    (fun z => dvd_mul_of_dvd_right z _), (period_dvd _ _).mpr ?_⟩
  intro j hj hjk
  have hcop : j.Coprime (T*(Q*R)) := by
    by_contra hs
    obtain ⟨t,ht,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hs
    have := h t ht h2
    have := Nat.le_of_dvd (by omega) h1
    omega
  apply hcop.dvd_of_dvd_mul_right
  rw [← he]
  exact (period_dvd _ _).mp (dvd_refl _) j hj (by omega)

end ShortMonomial.Packet

namespace ShortMonomial.Packet
variable {n p r Q R b : ℕ}

theorem spending (hn : 101 ≤ n) (hb : n < 2*b) (h1 : b ≤ p) (h2 : b ≤ r)
    (hp : p ≤ n) (hr : r ≤ n) (hQ : b^4 ≤ Q) (hR : b^5 ≤ R) : Funds n p r 1 1 Q R := by
  have hb' : 51 ≤ b := by omega
  have hs : 512 ≤ b^2 :=
    (by decide : 512 ≤ 51^2).trans (Nat.pow_le_pow_left hb' 2)
  have hq : 128*n^2 ≤ Q := calc
    _ ≤ 128*(2*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb.le _)
    _ = 512*b^2 := by ring
    _ ≤ b^2*b^2 := Nat.mul_le_mul_right _ hs
    _ = b^4 := by ring
    _ ≤ Q := hQ
  have hlarge : 31*n*(p*r) ≤ R := calc
    _ ≤ 31*(2*b)*((2*b)*(2*b)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.le)
      (Nat.mul_le_mul (hp.trans hb.le) (hr.trans hb.le))
    _ = 248*b^3 := by ring
    _ ≤ b^2*b^3 := Nat.mul_le_mul_right _ (by omega)
    _ = b^5 := by ring
    _ ≤ R := hR
  have hab : (30*p+8)*(p*r-1) ≤ 31*n*(p*r) := Nat.mul_le_mul (by omega) (by omega)
  have hab' : (15*p+8)*(p*r-1) ≤ 31*n*(p*r) := Nat.mul_le_mul (by omega) (by omega)
  have hl : 2*(r+2*n) ≤ p*r := calc
    _ ≤ 12*b := by omega
    _ ≤ p*r := Nat.mul_le_mul (by omega) h2
  have he : p*r ≤ 2*(r*(p-1)-(n*1+n*1)) := by
    rw [Nat.mul_sub r p 1, Nat.mul_one r, Nat.mul_comm r p]
    omega
  refine ⟨by simpa using hab.trans hlarge,by simpa using hab'.trans hlarge,?_,?_⟩
  · rw [Nat.mul_sub r p 1, Nat.mul_one r, Nat.mul_comm r p]
    omega
  have hb1 : p*r-1 ≤ n^2*(p*r) :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have ha := Nat.mul_le_mul_left n hab
  have ha' := Nat.mul_le_mul_left n hab'
  rw [show n*(31*n*(p*r)) = 31*(n^2*(p*r)) by ring] at ha ha'
  calc
    _ ≤ 64*(n^2*(p*r)) := by omega
    _ ≤ 64*(n^2*(2*(r*(p-1)-(n*1+n*1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ = 128*n^2*(r*(p-1)-(n*1+n*1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hq

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm Finset

def Supply (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, 11 ≤ s.card ∧ ∀ k ∈ s, Nat.Prime k ∧ k ≤ n ∧ n < 2*k

variable {n b p : ℕ} {s : Finset ℕ}

theorem prime_prod (h : ∀ k ∈ s, Nat.Prime k) (hp : p.Prime)
    (hd : p ∣ ∏ k ∈ s, k) : p ∈ s := by
  obtain ⟨k,hk,h'⟩ := (hp.prime.dvd_finsetProd_iff (fun k => k)).mp hd
  have e := ((Nat.dvd_prime (h k hk)).mp h').resolve_left hp.ne_one
  exact e.symm ▸ hk

theorem big_prod (hb : 0 < b) (h : ∀ k ∈ s, b ≤ k) {j : ℕ} (hj : j ≤ s.card) :
    b^j ≤ ∏ k ∈ s, k := by
  calc
    _ ≤ b^s.card := Nat.pow_le_pow_right hb hj
    _ = ∏ _ ∈ s, b := by rw [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod' h

theorem coprime_prod (hp : p.Prime) (h : ∀ k ∈ s, Nat.Prime k) (hn : p ∉ s) :
    (∏ k ∈ s, k).Coprime p := by
  apply Nat.Coprime.symm
  exact hp.coprime_iff_not_dvd.mpr (fun e => hn (prime_prod h hp e))

theorem split_prod (h : ∀ k ∈ s, Nat.Prime k ∧ k ≤ n ∧ n < 2*k)
    {T Q R : ℕ} (he : T*(Q*R) = ∏ k ∈ s, k) : ∃ S, Split n S T Q R := by
  have hd : (∏ k ∈ s, k) ∣ period n := Finset.prod_primes_dvd _
    (fun k hk => (h k hk).1.prime)
    (fun k hk => (period_dvd _ _).mp (dvd_refl _) k (h k hk).1.two_le (h k hk).2.1)
  obtain ⟨S,hs⟩ := hd
  refine ⟨S,split_high (by rw [he,Nat.mul_comm S,hs]) ?_⟩
  intro k hk hd'
  rw [he] at hd'
  exact (h k (prime_prod (fun i hi => (h i hi).1) hk hd')).2.2

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm Finset
variable {n : ℕ}

theorem eleven (hn : 101 ≤ n) (h : Supply n) : Shorter (Perm (Fin n)) := by
  obtain ⟨s,hcard,hs⟩ := h
  obtain ⟨p,hp,hpn⟩ := Finset.exists_mem_ne (s := s) (by omega) n
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (s.erase p).card by
    rw [Finset.card_erase_of_mem hp]; omega)
  let t := (s.erase p).erase r
  have ht : 9 ≤ t.card := by
    rw [show t = (s.erase p).erase r from rfl, card_erase_of_mem hr, card_erase_of_mem hp]
    omega
  obtain ⟨u,hu,huc⟩ := Finset.exists_subset_card_eq (show 4 ≤ t.card by omega)
  let Q := ∏ k ∈ u, k
  let R := ∏ k ∈ t \ u, k
  have he : (p*r)*(Q*R) = ∏ k ∈ s, k := by
    have hq : Q*R = ∏ k ∈ t, k := (Nat.mul_comm _ _).trans (prod_sdiff hu)
    rw [hq, Nat.mul_assoc, show t = (s.erase p).erase r from rfl,
      mul_prod_erase (s.erase p) (fun i => i) hr, mul_prod_erase s (fun i => i) hp]
  obtain ⟨S,hS⟩ := split_prod hs he
  have hsub : ∀ j ∈ t, j ∈ s ∧ j ≠ p ∧ j ≠ r := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_erase.mp hj
    exact ⟨(mem_erase.mp h2).2, (mem_erase.mp h2).1, h1⟩
  have hp' := hs p hp
  have hr' := hs r (mem_erase.mp hr).2
  have hc : R.Coprime (p*r) := by
    have h1 : ∀ k ∈ t \ u, Nat.Prime k :=
      fun k hk => (hs _ (hsub _ (mem_sdiff.mp hk).1).1).1
    exact (coprime_prod hp'.1 h1 (fun e =>
      (hsub p (mem_sdiff.mp e).1).2.1 rfl)).mul_right
      (coprime_prod hr'.1 h1 (fun e => (hsub r (mem_sdiff.mp e).1).2.2 rfl))
  have h6 : Nat.Coprime 6 (p*r) := by
    have hh (x : ℕ) (hx : x.Prime) (hb : n < 2*x) : Nat.Coprime 6 x :=
      (hx.coprime_iff_not_dvd.mpr (fun e => by
        have := Nat.le_of_dvd (by decide) e
        omega)).symm
    exact (hh p hp'.1 hp'.2.2).mul_right (hh r hr'.1 hr'.2.2)
  have hu' (k) (hk : k ∈ t) : n/2+1 ≤ k := by
    have := (hs k (hsub _ hk).1).2.2
    omega
  have hq : (n/2+1)^4 ≤ Q := big_prod (by omega) (fun _ h => hu' _ (hu h)) huc.ge
  have hrc : 5 ≤ (t \ u).card := by rw [card_sdiff_of_subset hu, huc]; omega
  have hr'' : (n/2+1)^5 ≤ R :=
    big_prod (by omega) (fun _ h => hu' _ (mem_sdiff.mp h).1) hrc
  have hb := hp'.2.2
  have hd := hr'.2.2
  exact hub hp'.1 (by omega) (lt_of_le_of_ne hp'.2.1 hpn) hb hr'.1.pos hc h6 hS
    (spending hn (by omega) (by omega) (by omega) hp'.2.1 hr'.2.1 hq hr'')

end ShortMonomial.Packet

namespace ShortMonomial.Packet

def sieved (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 120^2) && (List.range 120).all fun k => decide (k < 2 ∨ p ≤ k ∨ p % k ≠ 0)

theorem sieved_prime {p : ℕ} (h : sieved p = true) : Nat.Prime p := by
  unfold sieved at h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have he := of_decide_eq_true ha
  refine Nat.prime_def_le_sqrt.mpr ⟨he.1,?_⟩
  intro k h2 hk hd
  have hl : k < 120 := hk.trans_lt (Nat.sqrt_lt'.mpr he.2)
  have hh := of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_range.mpr hl))
  have hs : k < p := hk.trans_lt (Nat.sqrt_lt_self he.1)
  exact ((hh.resolve_left (Nat.not_lt.mpr h2)).resolve_left (Nat.not_le.mpr hs))
    (Nat.mod_eq_zero_of_dvd hd)

end ShortMonomial.Packet

namespace ShortMonomial.Packet

theorem cover {n : ℕ} (a b : ℕ) (l : List ℕ)
    (hl : 11 ≤ l.length ∧ l.Nodup ∧
      (l.all fun p => decide (sieved p = true ∧ p ≤ a ∧ b ≤ 2*p)) = true)
    (hn : a ≤ n) (hn' : n < b) : Supply n := by
  refine ⟨l.toFinset, by rw [List.toFinset_card_of_nodup hl.2.1]; exact hl.1,?_⟩
  intro k hk
  have hh := of_decide_eq_true (List.all_eq_true.mp hl.2.2 k (List.mem_toFinset.mp hk))
  exact ⟨sieved_prime hh.1,hh.2.1.trans hn,hn'.trans_le hh.2.2⟩

theorem finite_supply {n : ℕ} (hn : 101 ≤ n) (hb : n < 24866) : Supply n := by
  by_cases h0 : n < 106
  · exact cover 101 106 [53,59,61,67,71,73,79,83,89,97,101] (by decide +kernel)
      (by omega) h0
  by_cases h1 : n < 118
  · exact cover 106 118 [59,61,67,71,73,79,83,89,97,101,103] (by decide +kernel)
      (by omega) h1
  by_cases h2 : n < 142
  · exact cover 118 142 [71,73,79,83,89,97,101,103,107,109,113] (by decide +kernel)
      (by omega) h2
  by_cases h3 : n < 178
  · exact cover 142 178 [89,97,101,103,107,109,113,127,131,137,139] (by decide +kernel)
      (by omega) h3
  by_cases h4 : n < 226
  · exact cover 178 226 [113,127,131,137,139,149,151,157,163,167,173] (by decide +kernel)
      (by omega) h4
  by_cases h5 : n < 326
  · exact cover 226 326 [163,167,173,179,181,191,193,197,199,211,223] (by decide +kernel)
      (by omega) h5
  by_cases h6 : n < 526
  · exact cover 326 526 [263,269,271,277,281,283,293,307,311,313,317] (by decide +kernel)
      (by omega) h6
  by_cases h7 : n < 922
  · exact cover 526 922 [461,463,467,479,487,491,499,503,509,521,523] (by decide +kernel)
      (by omega) h7
  by_cases h8 : n < 1706
  · exact cover 922 1706 [853,857,859,863,877,881,883,887,907,911,919] (by decide +kernel)
      (by omega) h8
  by_cases h9 : n < 3238
  · exact cover 1706 3238 [1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699] (by decide +kernel)
      (by omega) h9
  by_cases h10 : n < 6326
  · exact cover 3238 6326 [3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229] (by decide +kernel)
      (by omega) h10
  by_cases h11 : n < 12514
  · exact cover 6326 12514 [6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323] (by decide +kernel)
      (by omega) h11
  exact cover 12514 24866 [12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511] (by decide +kernel)
    (by omega) hb

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Nat Finset

theorem atom_bound {k p : ℕ} (hk : 2 < k) (hp : p.Prime) :
    p ^ k.centralBinom.factorization p ≤
      ((if p ≤ Nat.sqrt (2*k) then 2*k else 1) *
       (if p ≤ 2*k/3 then p else 1)) * (if k < p then 2*k else 1) := by
  have base : p ^ k.centralBinom.factorization p ≤ 2*k :=
    Nat.pow_factorization_choose_le (by omega : 0 < 2*k)
  by_cases h1 : p ≤ Nat.sqrt (2*k)
  · rw [if_pos h1]
    apply base.trans
    exact (Nat.le_mul_of_pos_right _ (by split <;> simp [hp.pos])).trans
      (Nat.le_mul_of_pos_right _ (by split <;> omega))
  rw [if_neg h1,one_mul]
  by_cases h2 : k < p
  · rw [if_pos h2]
    exact base.trans (Nat.le_mul_of_pos_left _ (by split <;> simp [hp.pos]))
  rw [if_neg h2,mul_one]
  by_cases h3 : p ≤ 2*k/3
  · rw [if_pos h3]
    have hj : k.centralBinom.factorization p ≤ 1 :=
      Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge h1))
    exact (Nat.pow_le_pow_right hp.pos hj).trans (pow_one _).le
  rw [if_neg h3, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hk
    (le_of_not_gt h2) (by omega), pow_zero]

theorem atom_prod (k : ℕ) :
    ∏ p ∈ (Finset.range (2*k+1)).filter Nat.Prime,
      p ^ k.centralBinom.factorization p = k.centralBinom := by
  refine Eq.trans (Finset.prod_filter_of_ne (fun p _ h => ?_)) (Nat.prod_pow_factorization_centralBinom k)
  by_contra hp
  exact h (by rw [Nat.factorization_eq_zero_of_not_prime k.centralBinom hp, pow_zero])

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Nat Finset

theorem binom_upper {n k : ℕ} (hk : 2 < k) (he : k = n/2) (hf : ¬ Supply n) :
    k.centralBinom ≤ (2*k)^(Nat.sqrt (2*k)) * 4^(2*k/3) * (2*k)^10 := by
  let s := (Finset.range (2*k+1)).filter Nat.Prime
  have hs (p) (h : p ∈ s) : p.Prime ∧ p ≤ 2*k :=
    ⟨(Finset.mem_filter.mp h).2, Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
  have h1 : (s.filter (fun p => p ≤ Nat.sqrt (2*k))).card ≤ Nat.sqrt (2*k) := by
    have e : (Finset.Icc 1 (Nat.sqrt (2*k))).card = Nat.sqrt (2*k) := by simp
    refine le_trans (Finset.card_le_card ?_) e.le
    intro x hx
    obtain ⟨hxp,hxl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(hs x hxp).1.pos, hxl⟩
  have h2 : (∏ p ∈ s.filter (fun p => p ≤ 2*k/3), p) ≤ 4^(2*k/3) := by
    refine le_trans ?_ (primorial_le_four_pow _)
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p h
      obtain ⟨hxp,hxl⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hxl), (hs p hxp).1⟩
    · exact fun p hp _ => (Finset.mem_filter.mp hp).2.pos
  have h3 : (s.filter (fun p => k < p)).card ≤ 10 := by
    by_contra! hd
    apply hf
    refine ⟨_,hd,?_⟩
    intro p h
    obtain ⟨hxp,hxl⟩ := Finset.mem_filter.mp h
    obtain ⟨hh,hp⟩ := hs _ hxp
    exact ⟨hh, by omega, by omega⟩
  rw [← atom_prod]
  refine (Finset.prod_le_prod' (s := s) (fun p hp => atom_bound hk (hs p hp).1)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Finset.prod_filter,← Finset.prod_filter,
    ← Finset.prod_filter, Finset.prod_const, Finset.prod_const]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h1) h2)
    (Nat.pow_le_pow_right (by omega) h3)

end ShortMonomial.Packet

namespace ShortMonomial.Packet

theorem band (N : ℕ) (hN : 16384 ≤ N) :
    ∃ j : ℕ, 16384*4^j ≤ N ∧ N < 16384*4^(j+1) := by
  by_cases h : N < 65536
  · exact ⟨0,by simpa using hN,h⟩
  obtain ⟨j,hj,hj'⟩ := band (N/4) (by omega)
  refine ⟨j+1,?_,?_⟩
  · rw [pow_succ, ← Nat.mul_assoc]
    omega
  · rw [pow_succ _ (j+1), ← Nat.mul_assoc]
    omega
termination_by N

theorem band_estimate (j : ℕ) : 3*((16+2*j)*(256*2^j+11)) ≤ 16384*4^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : 16+2*(j+1) ≤ 2*(16+2*j) := by omega
    have h2 : 256*2^(j+1)+11 ≤ 2*(256*2^j+11) := by rw [pow_succ]; omega
    calc
      _ ≤ 3*((2*(16+2*j))*(2*(256*2^j+11))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = 3*((16+2*j)*(256*2^j+11))*4 := by ring
      _ ≤ 16384*4^j*4 := Nat.mul_le_mul_right 4 ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

theorem band_power {N : ℕ} (hN : 16384 ≤ N) :
    N^(Nat.sqrt N + 11) ≤ 2^(N/3) := by
  obtain ⟨j,hj,hj'⟩ := band N hN
  have h1 : N < 2^(16+2*j) := by
    rw [pow_add, pow_mul, show (2:ℕ)^2 = 4 by decide]
    rw [pow_succ] at hj'
    omega
  have h2 : Nat.sqrt N < 256*2^j := by
    apply Nat.sqrt_lt'.mpr
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, show (2:ℕ)^2 = 4 by decide]
    rw [pow_succ] at hj'
    omega
  have hl := (Nat.mul_le_mul_left (16+2*j) (Nat.add_le_add_right h2.le 11))
  have he := band_estimate j
  calc
    _ ≤ (2^(16+2*j))^(Nat.sqrt N+11) := Nat.pow_le_pow_left h1.le _
    _ = 2^((16+2*j)*(Nat.sqrt N+11)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Nat Equiv

theorem many {n : ℕ} (hn : 101 ≤ n) : Supply n := by
  by_cases h : n < 24866
  · exact finite_supply hn h
  let k := n/2
  have hN : 16384 ≤ 2*k := by unfold k; omega
  by_contra hf
  have hb := binom_upper (by omega : 2 < k) rfl hf
  apply (Nat.four_pow_lt_mul_centralBinom k (by omega)).not_ge
  calc
    _ ≤ (2*k)*((2*k)^(Nat.sqrt (2*k))*4^(2*k/3)*(2*k)^10) :=
      Nat.mul_le_mul (by omega) hb
    _ = (2*k)^(Nat.sqrt (2*k)+11) * 4^(2*k/3) := by
      rw [show Nat.sqrt (2*k)+11 = Nat.sqrt (2*k)+10+1 by omega,
        pow_succ _ (_+10), pow_add]
      ac_rfl
    _ ≤ 2^(2*k/3) * 4^(2*k/3) := Nat.mul_le_mul_right _ (band_power hN)
    _ = 2^((2*k/3)+2*(2*k/3)) := by rw [pow_add, pow_mul 2 2]; rfl
    _ ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^k := by rw [pow_mul]; rfl

theorem from47 {n : ℕ} (hn : 47 ≤ n) : Shorter (Perm (Fin n)) := by
  by_cases h1 : n ≤ 55
  · exact through55 hn h1
  by_cases h2 : n ≤ 64
  · exact through64 (by omega) h2
  by_cases h3 : n ≤ 73
  · exact through73 (by omega) h3
  by_cases h4 : n ≤ 82
  · exact through82 (by omega) h4
  by_cases h5 : n ≤ 91
  · exact through91 (by omega) h5
  by_cases h6 : n ≤ 100
  · exact through100 (by omega) h6
  exact eleven (by omega) (many (by omega))

end ShortMonomial.Packet

/- Two explicit programs modulo 145 for degrees 35 and 36. -/

namespace ShortMonomial.Packet
open Equiv Equiv.Perm

abbrev Tile := ZMod 145 × ZMod 145 × ZMod 145
abbrev Scheme := List Tile

def at29 (i : ZMod 145) : ZMod 29 := i.val
def valid (b : Tile) : Bool :=
  let i := at29 b.1
  let j := at29 b.2.1
  let l := at29 b.2.2
  decide (i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ i+l ≠ j+j ∧ i+j ≠ l+l ∧
    (b.2.1.val : ZMod 5) = b.2.2.val)

def unfoldTiles {p : ℕ} (f : ZMod 145 → ZMod p) (l : Scheme) : Pairs p :=
  l.flatMap (fun b => mask (f b.1) (f b.2.1) (f b.2.2))

def indices (l : Scheme) := unfoldTiles id l
def script (l : Scheme) := l.flatMap (fun b => [at29 b.2.1,at29 b.1])

variable {n : ℕ} {y : Perm (Fin n)} {l : Scheme}

theorem collapse (h : l.all valid = true) {a b : Fin n} (hy : y^5 = 1) :
    run (swap a b) y (indices l) = 1 := by
  induction l with
  | nil => simp [run, indices, unfoldTiles]
  | cons t l ih =>
    obtain ⟨i,j,k⟩ := t
    obtain ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp h
    have he : point (swap a b) y j = point (swap a b) y k := by
      have eqp : y^j.val = y^k.val := pow_block hy (of_decide_eq_true hv).2.2.2.2.2
      rw [point, point, eqp]
    change run (swap a b) y (mask i j k ++ indices l) = _
    rw [run_append, ih hs, mul_one, mask_run]
    simp only [he, point_swap, swap_mul_self, one_pow, mul_one, inv_one]

theorem down (l : Scheme) (a b : Fin n) (hy : y^29 = 1) :
    run (swap a b) y (indices l) = run (swap a b) y (unfoldTiles at29 l) := by
  have h1 (t : ZMod 145) : point (swap a b) y t = point (swap a b) y (at29 t) := by
    have he : y^t.val = y^(at29 t).val := pow_block hy (by simp [at29])
    rw [point, point, he]
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨i,j,k⟩ := z
    change run (swap a b) y (mask i j k ++ indices l) =
      run (swap a b) y (mask (at29 i) (at29 j) (at29 k) ++ unfoldTiles at29 l)
    rw [run_append, run_append, ih, mask_run, mask_run]
    simp only [h1]

theorem scheme_paint (h : l.all valid = true) : Paint (unfoldTiles at29 l) (script l) := by
  induction l with
  | nil =>
    intro n y a b h hb
    simp [unfoldTiles,script,run,rays]
  | cons t l ih =>
    obtain ⟨i,j,k⟩ := t
    obtain ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp h
    have hp : Paint (mask (at29 i) (at29 j) (at29 k)) [at29 j, at29 i] := by
      obtain ⟨h1,h2,h3,h4,h5,_⟩ := of_decide_eq_true hv
      intro n y a b hy hb
      refine ⟨fun ha => ?_,fun ha => mask_chord hy ha hb h1 h2 h3 h4 h5⟩
      rw [mask_star hy ha hb h1 h2 h3]
      simp only [rays, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    intro n y a b hy hb
    exact (hp.append (ih hs)) hy hb

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
abbrev Node := Option (ZMod 29)

def jump (i : ZMod 29) : Node → Node
  | none => some i
  | some z => if z = i then none else some z

def replay (u : List (ZMod 29)) (x : Node) := u.foldr jump x

def audit (l : Scheme) (f : ZMod 29 → ZMod 29) : Bool :=
  l.all valid && decide (replay (script l) none = none) &&
    (List.range 29).all fun i => decide (replay (script l) (some ↑i) = some (f i))

def label {n : ℕ} (a : Fin n) (φ : ZMod 29 → Fin n) : Node → Fin n
  | none => a
  | some z => φ z

variable {n : ℕ} {y : Perm (Fin n)} {a b : Fin n}

theorem rays_label (h : Long 29 y) (ha : y a = a) (hb : y b ≠ b)
    (u : List (ZMod 29)) (x : Node) :
    rays a (orbit y b) u (label a (orbit y b) x) =
      label a (orbit y b) (replay u x) := by
  have act (i : ZMod 29) (z : Node) :
      swap a (orbit y b i) (label a (orbit y b) z) =
        label a (orbit y b) (jump i z) := by
    cases z with
    | none => exact swap_apply_left _ _
    | some j =>
      by_cases e : j = i
      · subst j
        simp only [jump, label, if_true, swap_apply_right]
      · have hh : orbit y b j ≠ a := fun he => h.moves hb j (by rw [he, ha])
        simp only [jump, label, if_neg e, swap_apply_of_ne_of_ne hh ((h.injective hb).ne e)]
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (swap a (orbit y b i) * rays a (orbit y b) u) (label a (orbit y b) x) =
      label a (orbit y b) (jump i (replay u x))
    rw [mul_apply, ih, act]

theorem checked_acts {σ : Perm (ZMod 29)} {l : Scheme}
    (hw : audit l σ = true) (h : Long 29 y) (ha : y a = a) (hb : y b ≠ b) :
    Acts y b σ (run (swap a b) y (indices l)) := by
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hv,h1⟩,h2⟩ := hw
  rw [down l _ _ h.pow, (scheme_paint hv h hb).1 ha]
  constructor
  · intro z
    have hh := of_decide_eq_true (List.all_eq_true.mp h2 z.val (List.mem_range.mpr (ZMod.val_lt _)))
    rw [ZMod.natCast_zmod_val] at hh
    have ht := rays_label h ha hb (script l) (some z)
    rw [hh] at ht
    exact ht
  · intro z hz
    by_cases e : z = a
    · subst z
      have ht := rays_label h ha hb (script l) none
      rw [h1] at ht
      exact ht
    have hh (i : ZMod 29) : z ≠ orbit y b i := fun he => h.moves hb i (by rw [← he, hz])
    induction script l with
    | nil => rfl
    | cons i u ih =>
      change (swap a (orbit y b i) * rays a (orbit y b) u) z = z
      rw [mul_apply, ih, swap_apply_of_ne_of_ne e (hh _)]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n : ℕ} {y g : Perm (Fin n)} {a b : Fin n} {l : Scheme}

theorem reverse_cycle (h : Long 29 y) (hb : y b ≠ b)
    (hg : Acts y b (Equiv.neg (ZMod 29)) g) : g⁻¹ = g ∧ g * y * g = y^28 := by
  have hi : g*g = 1 := by
    ext z
    rw [mul_apply, one_apply]
    by_cases hz : y z = z
    · rw [hg.outside _ hz, hg.outside _ hz]
    obtain ⟨i,rfl⟩ := h.onto hb hz
    rw [hg.inside, hg.inside, Equiv.neg_apply, neg_neg]
  have hv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hi
  have he : g * y = y^28 * g := by
    ext z
    by_cases hz : y z = z
    · rw [mul_apply, mul_apply, hz, hg.outside _ hz, pow_apply_eq_self_of_apply_eq_self hz]
    obtain ⟨i,rfl⟩ := h.onto hb hz
    have ht : y (orbit y b i) = orbit y b (1+i) := by simpa using h.act b i 1
    rw [mul_apply,mul_apply,ht,hg.inside,hg.inside,h.act,Equiv.neg_apply, neg_add]
    rw [show -(1:ZMod 29) = ((28:ℕ) : ZMod 29) by decide +kernel]
  exact ⟨hv,by rw [he,mul_assoc,hi,mul_one]⟩

theorem valid_of_audit {f : ZMod 29 → ZMod 29} (hw : audit l f = true) :
    l.all valid = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1

theorem checked_reflect (hw : audit l (Equiv.neg (ZMod 29)) = true) :
    Only (unfoldTiles at29 l) (fun y g => g⁻¹ = g ∧ g*y*g = y^28) := by
  intro n y a b h hb
  refine ⟨fun ha => ?_,(scheme_paint (valid_of_audit hw) h hb).2⟩
  rw [← down l a b h.pow]
  exact reverse_cycle h hb (checked_acts hw h ha hb)

theorem checked_translate {d : ZMod 29} (hw : audit l (Equiv.addLeft d) = true) :
    Only (unfoldTiles at29 l) (fun y g => g = y^d.val) := by
  intro n y a b h hb
  refine ⟨fun ha => ?_,(scheme_paint (valid_of_audit hw) h hb).2⟩
  rw [← down l a b h.pow]
  exact (checked_acts hw h ha hb).shift h hb d (fun _ => rfl)

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n : ℕ} {y : Perm (Fin n)}

abbrev Edges (n : ℕ) := List (Fin n × Fin n)
def turns (l : Edges n) := l.map (fun e => swap e.1 e.2)
def crosses (y : Perm (Fin n)) (l : Edges n) :=
  (l.filter (fun e => star y e.1 e.2)).length

abbrev firstPass (w : Scheme) (l : Edges n) :=
  nest (indices w) (indices w) (fun x => x^70) (turns l)
abbrev secondPass (s : Scheme) (l : Edges n) :=
  nest [] (indices s) (fun x => x^70) (turns l)

theorem turns_small (l : Edges n) : ∀ t ∈ turns l, t⁻¹ = t ∧ Small 6 t := by
  intro t ht
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨swap_inv a b,small_swap a b⟩

theorem first_formula {w : Scheme} (hw : audit w (Equiv.neg (ZMod 29)) = true)
    (h : Long 29 y) (l : Edges n) :
    ∃ e : ℕ, firstPass w l y = y^e ∧ (e : ZMod 29) = (-1)^crosses y l * 70 := by
  induction l with
  | nil => exact ⟨70,rfl,by simp [crosses]⟩
  | cons z l ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨e,he,hm⟩ := ih
    have hv := Only.test (w := unfoldTiles at29 w) (P := fun {_} y g => g⁻¹ = g ∧ g*y*g = y^28)
      (checked_reflect hw) h a b
    change ∃ f : ℕ, run (swap a b) y (indices w) * firstPass w l y *
      run (swap a b) y (indices w) = y^f ∧ _
    rw [he, down _ _ _ h.pow]
    by_cases hs : star y a b = true
    · obtain ⟨hi,hj⟩ := hv.1 hs
      have hc : run (swap a b) y (unfoldTiles at29 w) * y *
          (run (swap a b) y (unfoldTiles at29 w))⁻¹ = y^28 := by rw [hi,hj]
      refine ⟨28*e,?_,?_⟩
      · rw [pow_mul, ← hc, conj_pow, hi]
      · simp only [crosses,List.filter_cons,hs,if_true,List.length_cons,pow_succ',
          Nat.cast_mul,Nat.cast_ofNat]
        unfold crosses at hm
        rw [hm,show (28:ZMod 29) = -1 by decide +kernel,mul_assoc]
    · refine ⟨e, by rw [hv.2 hs,one_mul,mul_one],?_⟩
      simpa [crosses,hs] using hm

theorem second_formula {s : Scheme} {d : ZMod 29}
    (hs : audit s (Equiv.addLeft d) = true)
    (h : Long 29 y) (l : Edges n) : secondPass s l y = y^(70+crosses y l*d.val) := by
  induction l with
  | nil => simp [secondPass,turns,nest,crosses]
  | cons z l ih =>
    obtain ⟨a,b⟩ := z
    have hv := Only.test (w := unfoldTiles at29 s) (P := fun {_} y g => g = y^d.val)
      (checked_translate hs) h a b
    change run (swap a b) y ([] : Pairs 145) * secondPass s l y *
      run (swap a b) y (indices s) = _
    rw [show run (swap a b) y ([] : Pairs 145) = 1 by simp [run],
      one_mul, ih, down _ _ _ h.pow]
    by_cases hm : star y a b = true
    · rw [hv.1 hm, ← pow_add]
      simp only [crosses, List.filter_cons,hm,if_true, List.length_cons, Nat.succ_mul, Nat.add_assoc]
    · rw [hv.2 hm, mul_one]
      simp [crosses,hm]

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n : ℕ} {y : Perm (Fin n)} {w s : Scheme} {d : ZMod 29}

def Aligned (l : Edges n) (d : ZMod 29) : Prop :=
  ∀ y : Perm (Fin n), Long 29 y →
    ((-1 : ZMod 29)^crosses y l * 70 + (70 + (crosses y l : ZMod 29)*d)) = 0

theorem passes_five (hw : w.all valid = true) (hs : s.all valid = true)
    (hy : y^5 = 1) (l : Edges n) : firstPass w l y * secondPass s l y = 1 := by
  induction l with
  | nil =>
    have hu : y^70 = 1 := by rw [show 70 = 5*14 by decide, pow_mul, hy, one_pow]
    simp [firstPass, secondPass, turns, nest, hu]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    change run (swap a b) y (indices w) * firstPass w l y * run (swap a b) y (indices w) *
      (run (swap a b) y ([] : Pairs 145) * secondPass s l y * run (swap a b) y (indices s)) = 1
    rw [collapse hw hy, collapse hs hy,
      show run (swap a b) y ([] : Pairs 145) = 1 by simp [run], one_mul,one_mul,mul_one,mul_one,ih]

theorem passes (hw : audit w (Equiv.neg (ZMod 29)) = true)
    (hs : audit s (Equiv.addLeft d) = true) (hn : n < 58)
    (hy : y^29 = 1 ∨ y^5 = 1) {l : Edges n} (ha : Aligned l d) :
    firstPass w l y * secondPass s l y = 1 := by
  by_cases h5 : y^5 = 1
  · exact passes_five (valid_of_audit hw) (valid_of_audit hs) h5 _
  let : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
  have h := Long.of_ne (by simpa using hn) (hy.resolve_right h5)
    (by rintro rfl; simp at h5)
  obtain ⟨e,he,hem⟩ := first_formula hw h l
  rw [he, second_formula hs h, ← pow_add]
  apply (pow_block h.pow (b := 0) ?_).trans (pow_zero _)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hem, Nat.cast_zero]
  exact ha y h

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm
variable {n j c f Q R S : ℕ} {w s : Scheme} {d : ZMod 29}

def Allow (n j S Q R c f : ℕ) (d : ZMod 29) (w s : Scheme) : Prop :=
  n < 58 ∧ period n = S*(145*(Q*R)) ∧
  (test n S 145 Q R = true ∨ test n S 145 R Q = true) ∧
  test n S 29 5 (Q*R) = true ∧
  R.Coprime 145 ∧ audit w (Equiv.neg (ZMod 29)) = true ∧
  audit s (Equiv.addLeft d) = true ∧
  costB Q R c (indices w) (indices w) ≤ R*c ∧
  costB Q R f [] (indices s) ≤ R*f ∧
  j*c+j*f ≤ 140 ∧
  (144+j*costA Q R c (indices w) (indices w)) + (144+j*costA Q R f [] (indices s))
    ≤ Q*(140-(j*c+j*f))

theorem pay (l : Edges n) (hj : l.length = j) (hal : Aligned l d)
    (h : Allow n j S Q R c f d w s) : Shorter (Perm (Fin n)) := by
  obtain ⟨hn,he,ht,ht',hR,hw,hs,hc,hf,hk,hb⟩ := h
  have hz := of_tests he ht
  have h6 : Nat.Coprime 6 145 := by decide
  have t := power_trace Q R 145 70 (Perm (Fin n))
  have a := t.nest hR h6 _ (turns_small l) (indices w) (indices w) hc
  have b := t.nest hR h6 _ (turns_small l) [] (indices s) hf
  have h1 := a.mul b
  rw [show (turns l).length = j by simp [turns,hj],Nat.zero_add,Nat.zero_add] at h1
  apply h1.close (by decide) (by decide) hk hb hz.1 hz.2
  intro x _
  apply passes hw hs hn _ hal
  rcases by_test ht' x with h|h|h
  · left
    rw [← pow_mul,Nat.mul_comm (Q*R),pow_mul,h,one_pow]
  · right
    rw [← pow_mul,Nat.mul_comm (Q*R),pow_mul,h,one_pow]
  · right
    rw [h, one_pow]

end ShortMonomial.Packet

namespace ShortMonomial.Packet

def h35 : Scheme :=
  [(24,92,112),(39,63,83),(10,135,30),(14,131,26),(78,102,122),
   (49,9,69),(33,25,45),(117,141,16),(88,28,108),(52,64,84),
   (11,35,55),(127,18,38),(42,74,94),(21,45,65),(137,8,28),
   (32,84,104),(31,55,75),(2,143,18),(22,94,114),(41,65,85),
   (12,133,28)]

def s35 : Scheme :=
  [(4,0,20),(12,8,28),(20,16,36),(28,24,44),(36,32,52),
   (44,40,60),(52,48,68),(60,56,76),(68,64,84),(76,72,92),
   (84,80,100),(92,88,108),(100,96,116),(108,104,124),(116,141,136)]

def h36 : Scheme :=
  [(24,121,36),(10,34,94),(68,19,139),(43,102,17),(136,15,75),
   (49,96,11),(120,83,143),(117,141,56),(30,115,90),(139,6,66),
   (40,64,124),(98,105,20),(129,103,18),(137,16,76),(50,37,97),
   (61,84,144),(118,142,57),(31,56,91),(80,65,125),(99,123,38),
   (12,133,48)]

theorem bills35 : Allow 35 35 27720 2139 16796 1 1 25 h35 s35 := by
  unfold Allow
  decide +kernel

theorem bills36 : Allow 36 18 360360 713 3876 3 0 0 h36 [] := by
  unfold Allow
  decide +kernel

end ShortMonomial.Packet

namespace ShortMonomial.Packet
open Equiv Equiv.Perm Finset

theorem order35 : Shorter (Perm (Fin 35)) := by
  let l : Edges 35 := Finset.univ.toList.map (fun i => (0,i))
  refine pay l (by simp [l]) ?_ bills35
  intro y hy
  have h : crosses y l = hits y 0 Finset.univ.toList := by
    simp [crosses,l,List.filter_map,hits,Function.comp_def]
  rw [h]
  rcases hits_all hy 0 with hh|hh <;> rw [hh] <;> decide +kernel

def shade {n : ℕ} (y : Perm (Fin n)) (a : Fin n) : ZMod 29 :=
  if y a ≠ a then -1 else 1

theorem shades {n : ℕ} (y : Perm (Fin n)) (l : Edges n) :
    (-1 : ZMod 29)^crosses y l =
      (l.map (fun e => shade y e.1 * shade y e.2)).prod := by
  induction l with
  | nil => simp [crosses]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    rw [List.map_cons,List.prod_cons,← ih]
    by_cases ha : y a = a <;> by_cases hb : y b = b <;>
      simp [crosses,star,ha,hb,shade,pow_succ']

theorem order36 : Shorter (Perm (Fin 36)) := by
  let e : Fin 18 ⊕ Fin 18 ≃ Fin 36 := finSumFinEquiv
  let l : Edges 36 :=
    Finset.univ.toList.map (fun i : Fin 18 => (e (.inl i), e (.inr i)))
  refine pay l (by simp [l]) ?_ bills36
  intro y hy
  have t : (-1 : ZMod 29)^crosses y l = (-1)^29 := by
    calc
      _ = ∏ i, shade y (e i) := by
        rw [shades, Fintype.prod_sum_type]
        simp only [l, List.map_map,Function.comp_def,Finset.prod_map_toList,
          Finset.prod_mul_distrib]
      _ = ∏ i, shade y i := Equiv.prod_comp e _
      _ = (-1)^29 := by
        have h : y.support.card = 29 := hy.cyc.orderOf.symm.trans hy.ord
        unfold shade
        rw [← Finset.prod_filter, Finset.prod_const]
        rw [show (Finset.univ.filter (fun i => y i ≠ i)).card = 29 from h]
  rw [t,mul_zero,add_zero]
  decide +kernel

end ShortMonomial.Packet

/- A marked cycle calculation for degrees two or three above a prime. -/

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def circle (x : Perm (Fin n)) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (x.SameCycle a)

def Round (x : Perm (Fin n)) (A : Finset (Fin n)) : Prop := ∃ a, A = circle x a

theorem mem_circle : b ∈ circle x a ↔ x.SameCycle a b := by
  simp [circle]

theorem here (x : Perm (Fin n)) (a : Fin n) : a ∈ circle x a :=
  mem_circle.mpr SameCycle.rfl

theorem Round.base (x : Perm (Fin n)) (a : Fin n) : Round x (circle x a) := ⟨_, rfl⟩

theorem circle_congr (h : x.SameCycle a b) : circle x a = circle x b := by
  ext z
  rw [mem_circle,mem_circle]
  exact ⟨fun e => h.symm.trans e,fun e => h.trans e⟩

theorem Round.anchor (h : Round x A) (ha : a ∈ A) : A = circle x a := by
  obtain ⟨b,rfl⟩ := h
  exact circle_congr (mem_circle.mp ha)

theorem Round.pos (h : Round x A) : 0 < A.card := by
  obtain ⟨a,rfl⟩ := h
  exact Finset.card_pos.mpr ⟨_,here _ _⟩

theorem Round.apart (h : Round x A) (h' : Round x B) (he : A ≠ B) :
    Disjoint A B := by
  exact Finset.disjoint_left.mpr fun z hz hb => he ((h.anchor hz).trans (h'.anchor hb).symm)

theorem Round.moved (h : Round x A) : x a ∈ A ↔ a ∈ A := by
  obtain ⟨z,rfl⟩ := h
  rw [mem_circle,mem_circle,sameCycle_apply_right]

theorem circle_fixed (ha : x a = a) : circle x a = {a} := by
  ext b
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (mem_circle.mp h).exists_nat_pow_eq
    exact hk.symm.trans (pow_apply_eq_self_of_apply_eq_self ha k)
  · rintro rfl
    exact here _ _

theorem circle_support (ha : x a ≠ a) : circle x a = (x.cycleOf a).support := by
  ext b
  rw [mem_circle, mem_support_cycleOf_iff' ha]

theorem circle_period {k : ℕ} : (x^k) a = a ↔ (circle x a).card ∣ k := by
  by_cases ha : x a = a
  · rw [circle_fixed ha,Finset.card_singleton,pow_apply_eq_self_of_apply_eq_self ha]
    exact iff_of_true rfl (one_dvd k)
  have hc := isCycle_cycleOf x ha
  rw [circle_support ha, ← hc.orderOf, orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun he => hc.pow_eq_one_iff.mpr ⟨a,by simpa using ha, by simpa using he⟩,
    fun he => by rw [← cycleOf_pow_apply_self, he, one_apply]⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

theorem bridge {k : ℕ} (h : ∀ i < k, (x^i) b ≠ a)
    (h' : ∀ i < k, ((x*swap a b)^i) a ≠ b) (hk : 0 < k) :
    ((x*swap a b)^k) a = (x^k) b := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · simp [e]
    have ht := ih (fun i hi => h i (by omega)) (fun i hi => h' i (by omega)) (by omega)
    rw [pow_succ',mul_apply,mul_apply,swap_apply_of_ne_of_ne
      (ne_of_eq_of_ne ht (h k (by omega))) (h' k (by omega)),ht,pow_succ',mul_apply]

theorem joined (hab : ¬ x.SameCycle a b) : (x * swap a b).SameCycle a b := by
  by_contra h
  have hn (i) (_ : i < orderOf x) : (x^i) b ≠ a := by
    intro he
    apply hab
    rw [← he]
    exact SameCycle.rfl.pow_left
  have hm (i) (_ : i < orderOf x) : ((x*swap a b)^i) a ≠ b := by
    intro he
    apply h
    exact ⟨i, by simpa using he⟩
  have ht := bridge hn hm (orderOf_pos _)
  rw [pow_orderOf_eq_one, one_apply] at ht
  exact h ⟨orderOf x, by simpa using ht⟩

theorem minimal_gap (hab : a ≠ b) (h : x.SameCycle a b) :
    ∃ k : ℕ, 0 < k ∧ (x^k) a = b ∧
      (∀ i < k, (x^i) a ≠ b) ∧ ∀ i, 0 < i → i ≤ k → (x^i) a ≠ a := by
  have h0 := h.exists_nat_pow_eq
  let k := Nat.find h0
  have he : (x^k) a = b := Nat.find_spec h0
  have hs (i) (hi : i < k) : (x^i) a ≠ b := Nat.find_min h0 hi
  have hp : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero,one_apply] at he; exact hab he)
  refine ⟨k,hp,he,hs,?_⟩
  intro i hi hl hx
  apply hs (k-i) (by omega)
  rw [← he]
  conv => rhs; rw [← Nat.sub_add_cancel hl, pow_add, mul_apply,hx]

theorem cut (hab : a ≠ b) (h : x.SameCycle a b) : ¬ (x*swap a b).SameCycle a b := by
  intro h'
  obtain ⟨k,hk,hx,hk',hxx⟩ := minimal_gap hab.symm h.symm
  obtain ⟨j,hj,hy,hj',hyy⟩ := minimal_gap hab h'
  rcases le_total k j with hle|hle
  · exact hyy k hk hle ((bridge hk' (fun i hi => hj' i (by omega)) hk).trans hx)
  exact hxx j hj hle ((bridge (fun i hi => hk' i (by omega)) hj' hj).symm.trans hy)

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

theorem untouched (ha : a ∉ circle x c) (hb : b ∉ circle x c) :
    circle (x * swap a b) c = circle x c := by
  have hpow (k : ℕ) : ((x*swap a b)^k) c = (x^k) c := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : (x^k) c ∈ circle x c := mem_circle.mpr SameCycle.rfl.pow_right
      rw [pow_succ',mul_apply,mul_apply,ih,
        swap_apply_of_ne_of_ne (fun e : (x^k) c = a => ha (e ▸ h))
          (fun e : (x^k) c = b => hb (e ▸ h)),pow_succ',mul_apply]
  ext d
  rw [mem_circle,mem_circle]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨k,by rw [zpow_natCast, ← hpow, hk]⟩
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨k,by rw [zpow_natCast,hpow,hk]⟩

theorem Round.untouched (h : Round x A) (ha : a ∉ A) (hb : b ∉ A) :
    Round (x*swap a b) A := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z, (Paths.untouched ha hb).symm⟩

theorem union_sub :
    circle (x*swap a b) a ∪ circle (x*swap a b) b ⊆ circle x a ∪ circle x b := by
  intro z hz
  by_contra he
  have hn (g : Perm (Fin n)) : z ∉ circle g a ∪ circle g b ↔
      a ∉ circle g z ∧ b ∉ circle g z := by
    simp only [Finset.mem_union, mem_circle, not_or]
    exact and_congr (not_congr ⟨SameCycle.symm,SameCycle.symm⟩)
      (not_congr ⟨SameCycle.symm,SameCycle.symm⟩)
  have ht := (hn x).mp he
  exact (hn _).mpr (by rw [untouched ht.1 ht.2]; exact ht) hz

theorem same_union (x : Perm (Fin n)) (a b : Fin n) :
    circle (x*swap a b) a ∪ circle (x*swap a b) b = circle x a ∪ circle x b := by
  refine Finset.Subset.antisymm union_sub ?_
  simpa using (union_sub (x := x*swap a b) (a := a) (b := b))

theorem circle_ne (h : ¬ x.SameCycle a b) : circle x a ≠ circle x b := by
  intro he
  exact h (mem_circle.mp (he.symm ▸ here x b))

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def mate (x : Perm (Fin n)) (A : Finset (Fin n)) := A.image x

theorem square_push (x : Perm (Fin n)) (a : Fin n) :
    mate x (circle (x^2) a) = circle (x^2) (x a) := by
  have comm (k : ℕ) : x * (x^2)^k = (x^2)^k * x := by
    rw [← pow_mul]
    exact (Commute.refl x).pow_right _ |>.eq
  ext z
  rw [mate,Finset.mem_image,mem_circle]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨k,rfl⟩ := (mem_circle.mp hb).exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, ← mul_apply, ← comm, mul_apply]⟩
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    exact ⟨_, mem_circle.mpr (SameCycle.rfl.pow_right (n := k)),
      by rw [← mul_apply, comm, mul_apply]⟩

theorem double_split (x : Perm (Fin n)) (a : Fin n) :
    circle x a = circle (x^2) a ∪ circle (x^2) (x a) := by
  ext b
  rw [Finset.mem_union,mem_circle,mem_circle,mem_circle]
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := h.exists_nat_pow_eq
    rcases Nat.even_or_odd j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · left
      rw [← two_mul, pow_mul]
      exact SameCycle.rfl.pow_right
    · right
      rw [pow_succ x (2*i), pow_mul, mul_apply]
      exact SameCycle.rfl.pow_right
  · exact fun h => h.elim SameCycle.of_pow (fun hh => sameCycle_apply_left.mp hh.of_pow)

theorem mate_card (x : Perm (Fin n)) (A : Finset (Fin n)) :
    (mate x A).card = A.card := Finset.card_image_of_injective _ x.injective

theorem Round.mate_round (h : Round (x^2) A) : Round (x^2) (mate x A) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_, square_push _ _⟩

theorem Round.mate_mate (h : Round (x^2) A) : mate x (mate x A) = A := by
  obtain ⟨a,rfl⟩ := h
  rw [square_push,square_push]
  change circle (x^2) ((x^2) a) = _
  exact circle_congr (sameCycle_apply_left.mpr SameCycle.rfl)

theorem Round.expand (h : Round (x^2) A) (ha : a ∈ A) :
    A ∪ mate x A = circle x a := by
  rw [h.anchor ha, square_push, ← double_split]

theorem Round.solo (h : Round (x^2) A) (he : mate x A = A) :
    Round x A ∧ A.card % 2 = 1 := by
  obtain ⟨a,rfl⟩ := h
  have hd := double_split x a
  rw [← square_push,he, Finset.union_idempotent] at hd
  refine ⟨⟨a,hd.symm⟩,?_⟩
  have hb : a ∈ circle (x^2) (x a) := by rw [← square_push,he]; exact here _ _
  obtain ⟨k,hk⟩ := (mem_circle.mp hb).exists_nat_pow_eq
  have ho : (circle x a).card ∣ 2*k+1 :=
    circle_period.mp (by rw [pow_succ, pow_mul,mul_apply,hk])
  rw [hd] at ho
  by_contra h
  have hh : 2 ∣ (circle (x^2) a).card := Nat.dvd_of_mod_eq_zero (by omega)
  have := dvd_trans hh ho
  omega

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

abbrev Book (n : ℕ) := List (Finset (Fin n))

structure Full (x : Perm (Fin n)) (L : Book n) : Prop where
  nodup : L.Nodup
  sound : ∀ A ∈ L, Round x A
  total : ∀ a, circle x a ∈ L

variable {L M : Book n}

theorem Full.move (h : Full x L) (e : L.Perm M) : Full x M :=
  ⟨e.nodup_iff.mp h.nodup,fun A hA => h.sound A (e.mem_iff.mpr hA),
    fun a => e.mem_iff.mp (h.total a)⟩

theorem Full.cover (h : Full x L) (a : Fin n) : ∃ A ∈ L, a ∈ A := ⟨_,h.total a,here x a⟩

theorem Full.of_cover (h : L.Nodup) (hs : ∀ A ∈ L, Round x A)
    (ht : ∀ a, ∃ A ∈ L, a ∈ A) : Full x L := by
  refine ⟨h,hs,?_⟩
  intro a
  obtain ⟨A,hA,ha⟩ := ht a
  rw [← (hs _ hA).anchor ha]
  exact hA

theorem Round.pin (h : Round x A) (ha : a ∈ A) (hB : Round x B) (hn : A ≠ B) :
    a ∉ B := Finset.disjoint_left.mp (h.apart hB hn) ha

theorem Full.alone (h : Full x (A::L)) (ha : a ∈ A) (hB : B ∈ L) : a ∉ B :=
  (h.sound A (by simp)).pin ha (h.sound B (by simp [hB]))
    (by rintro rfl; exact (List.nodup_cons.mp h.nodup).1 hB)

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

theorem even_orbit (hx : sign x = -1) : ∃ a, (circle x a).card % 2 = 0 := by
  let f (a : Fin n) := (circle x a).card
  let k := ∏ a, f a
  have he : x^k = 1 := Perm.ext fun a =>
    circle_period.mpr (Finset.dvd_prod_of_mem f (Finset.mem_univ a))
  have hk : 2 ∣ k := by
    by_contra hh
    have ho : Odd k := Nat.odd_iff.mpr (by omega)
    have h := congrArg sign he
    rw [map_pow,hx,ho.neg_one_pow,map_one] at h
    exact (by decide : (-1 : ℤˣ) ≠ 1) h
  obtain ⟨a,_,ha⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff f).mp hk
  exact ⟨a,Nat.mod_eq_zero_of_dvd ha⟩

theorem board_even {L : Book n} (h : Full x L) (hx : sign x = -1) :
    ∃ A ∈ L, A.card % 2 = 0 := by
  obtain ⟨a,ha⟩ := even_orbit hx
  exact ⟨_,h.total a,ha⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

variable {L : Book n}

theorem Full.split (h : Full x (A::L)) (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ C D : Finset (Fin n), a ∈ C ∧ b ∈ D ∧ _root_.Disjoint C D ∧ A = C ∪ D ∧
      Full (x*swap a b) (C::D::L) := by
  let y := x*swap a b
  let C := circle y a
  let D := circle y b
  have hA := h.sound A (by simp)
  have hs : x.SameCycle a b := mem_circle.mp (by rwa [← hA.anchor ha])
  have hc : a ∈ C := here _ _
  have hd : b ∈ D := here _ _
  have hne : C ≠ D := circle_ne (cut hab hs)
  have hun : A = C ∪ D := by
    unfold C D y
    rw [same_union, ← hA.anchor ha, ← hA.anchor hb, Finset.union_idempotent]
  refine ⟨C,D,hc,hd,(Round.base y _).apart (Round.base y _) hne,hun,?_⟩
  apply Full.of_cover
  · have hc' : C ∉ L := fun t => h.alone ha t hc
    have hd' : D ∉ L := fun t => h.alone hb t hd
    simp [List.nodup_cons,hne,hc',hd',(List.nodup_cons.mp h.nodup).2]
  · intro E he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact Round.base _ _
    · exact Round.base _ _
    exact (h.sound E (by simp [he])).untouched (h.alone ha he) (h.alone hb he)
  · intro z
    obtain ⟨E,hE,hz⟩ := h.cover z
    rcases List.mem_cons.mp hE with rfl|hE
    · rw [hun,Finset.mem_union] at hz
      exact hz.elim (fun h1 => ⟨C,by simp,h1⟩) (fun h1 => ⟨D,by simp,h1⟩)
    exact ⟨E,by simp [hE],hz⟩

theorem Full.join (h : Full x (A::B::L)) (ha : a ∈ A) (hb : b ∈ B) :
    _root_.Disjoint A B ∧ Full (x*swap a b) ((A ∪ B)::L) := by
  have hA := h.sound A (by simp)
  have hB := h.sound B (by simp)
  have hba := h.move (List.Perm.swap _ _ _)
  have hd : _root_.Disjoint A B := Finset.disjoint_left.mpr
    fun _ hz => h.alone hz (List.mem_cons_self ..)
  have he : A ∪ B = circle (x*swap a b) a := by
    have hne : ¬x.SameCycle a b :=
      fun hh => Finset.disjoint_left.mp hd.symm hb (by rw [hA.anchor ha]; exact mem_circle.mpr hh)
    rw [hA.anchor ha, hB.anchor hb, ← same_union, ← circle_congr (joined hne),
      Finset.union_idempotent]
  refine ⟨hd, Full.of_cover ?_ ?_ ?_⟩
  · have hh : A ∪ B ∉ L := fun t => h.alone ha (List.mem_cons_of_mem _ t)
      (Finset.mem_union_left _ ha)
    exact List.nodup_cons.mpr ⟨hh,(List.nodup_cons.mp (List.nodup_cons.mp h.nodup).2).2⟩
  · intro E hE
    rcases List.mem_cons.mp hE with rfl|hE
    · exact ⟨_,he⟩
    exact (h.sound E (by simp [hE])).untouched (h.alone ha (by simp [hE]))
      (hba.alone hb (by simp [hE]))
  · intro z
    obtain ⟨E,hE,hz⟩ := h.cover z
    simp only [List.mem_cons] at hE
    rcases hE with rfl|rfl|hE
    · exact ⟨_,List.mem_cons_self .., Finset.mem_union_left _ hz⟩
    · exact ⟨_,List.mem_cons_self .., Finset.mem_union_right _ hz⟩
    exact ⟨E,by simp [hE],hz⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

abbrev Row := ℕ × ℕ
abbrev Chart := List Row
def line (A M : Finset (Fin n)) : Row := (A.card,(A ∩ M).card)
def chart (M : Finset (Fin n)) (L : Book n) := L.map (fun A => line A M)

def draw : Chart → List (Row × Chart)
  | [] => []
  | r::t => (r,t)::(draw t).map (fun u => (u.1,r::u.2))

theorem choose_line (M : Finset (Fin n)) {L : Book n} (ha : A ∈ L) :
    ∃ L' : Book n, L.Perm (A::L') ∧ (line A M,chart M L') ∈ draw (chart M L) := by
  induction L with
  | nil => simp at ha
  | cons B L ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨L,List.Perm.refl _,List.mem_cons_self ..⟩
    obtain ⟨T,h1,h2⟩ := ih h
    exact ⟨B::T,(h1.cons _).trans (List.Perm.swap _ _ _),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h2,rfl⟩)⟩

theorem line_union {M : Finset (Fin n)} (h : _root_.Disjoint A B) :
    line (A∪B) M = ((line A M).1 + (line B M).1, (line A M).2 + (line B M).2) := by
  have hd : _root_.Disjoint (A∩M) (B∩M) :=
    h.mono (Finset.inter_subset_left) (Finset.inter_subset_left)
  rw [line,Finset.union_inter_distrib_right,Finset.card_union_of_disjoint h,
    Finset.card_union_of_disjoint hd]
  rfl

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def upper (x : Perm (Fin n)) (A : Finset (Fin n)) := A ∪ mate x A

structure Pool (x : Perm (Fin n)) (L : Book n) : Prop where
  nodup : L.Nodup
  good : ∀ A ∈ L, Round (x^2) A
  closed : ∀ A ∈ L, mate x A ∈ L

def Above (x : Perm (Fin n)) (L U : Book n) : Prop :=
  ∀ C, C ∈ U ↔ ∃ A ∈ L, C = upper x A

variable {L T U : Book n}

theorem Full.toPool (h : Full (x^2) L) : Pool x L := by
  refine ⟨h.nodup,h.sound,?_⟩
  intro A hA
  obtain ⟨a,e⟩ := (h.sound _ hA).mate_round
  rw [e]
  exact h.total _

theorem Full.above (h : Full (x^2) L) (hn : U.Nodup) (hu : Above x L U) :
    Full x U := by
  refine ⟨hn,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := (hu B).mp hB
    obtain ⟨z,rfl⟩ := h.sound _ hA
    exact ⟨z,by rw [upper,square_push,← double_split]⟩
  · intro a
    exact (hu _).mpr ⟨_,h.total a,by rw [upper,square_push,← double_split]⟩

theorem upper_choice (hA : Round (x^2) A) (hB : Round (x^2) B)
    (he : upper x A = upper x B) : B = A ∨ B = mate x A := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hB.pos
  have hv : z ∈ upper x A := he.symm ▸ Finset.mem_union_left _ hz
  rcases Finset.mem_union.mp hv with e|e
  · exact .inl ((hB.anchor hz).trans (hA.anchor e).symm)
  exact .inr ((hB.anchor hz).trans (hA.mate_round.anchor e).symm)

theorem Pool.reduce (h : Pool x L) (ha : A ∈ L) (ht : T.Nodup)
    (he : ∀ C, C ∈ L ↔ C = A ∨ C = mate x A ∨ C ∈ T)
    (h1 : A ∉ T) (h2 : mate x A ∉ T) : Pool x T := by
  have sub (C) (hc : C ∈ T) := (he C).mpr (Or.inr (Or.inr hc))
  refine ⟨ht, fun C hc => h.good _ (sub C hc), ?_⟩
  intro C hc
  have hc' := sub C hc
  have hv := (h.good C hc').mate_mate
  rcases (he _).mp (h.closed C hc') with e|e|e
  · rw [e] at hv
    exact (h2 (hv.symm ▸ hc)).elim
  · rw [e,(h.good A ha).mate_mate] at hv
    exact (h1 (hv.symm ▸ hc)).elim
  exact e

theorem Pool.combine (h : Pool x L) (ha : A ∈ L)
    (he : ∀ C, C ∈ L ↔ C = A ∨ C = mate x A ∨ C ∈ T)
    (h1 : A ∉ T) (h2 : mate x A ∉ T) (hu : U.Nodup) (hu' : Above x T U) :
    (upper x A::U).Nodup ∧ Above x L (upper x A::U) := by
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_,hu⟩
    intro e
    obtain ⟨B,hB,hc⟩ := (hu' _).mp e
    have hB' := h.good B ((he _).mpr (.inr (.inr hB)))
    rcases upper_choice (h.good A ha) hB' hc with rfl|rfl
    · contradiction
    · contradiction
  intro C
  rw [List.mem_cons]
  constructor
  · rintro (e|e)
    · exact ⟨A,ha,e⟩
    obtain ⟨B,hB,hc⟩ := (hu' _).mp e
    exact ⟨B,(he _).mpr (.inr (.inr hB)),hc⟩
  rintro ⟨B,hB,rfl⟩
  rcases (he _).mp hB with rfl|rfl|hb
  · exact .inl rfl
  · exact .inl (by rw [upper, (h.good A ha).mate_mate, upper, Finset.union_comm])
  exact .inr ((hu' _).mpr ⟨B,hb,rfl⟩)

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def fuse (r s : Row) : Row := (r.1+s.1,r.2+s.2)

def roots : ℕ → Chart → List Chart
  | _, [] => [[]]
  | 0, _::_ => []
  | k+1, r::l =>
    (if r.1 % 2 = 1 then (roots k l).map (r :: ·) else []) ++
    (draw l).flatMap fun z =>
      if r.1 = z.1.1 then (roots k z.2).map (fuse r z.1 :: ·) else []

variable {L : Book n}

theorem unroll (M : Finset (Fin n)) (k : ℕ) (h : Pool x L) (hl : L.length ≤ k) :
    ∃ U : Book n, U.Nodup ∧ Above x L U ∧ chart M U ∈ roots k (chart M L) := by
  induction k generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst L
    exact ⟨[],List.nodup_nil,by simp [Above],by simp [chart,roots]⟩
  | succ k ih =>
    cases L with
    | nil => exact ⟨[],List.nodup_nil,by simp [Above],by simp [chart,roots]⟩
    | cons A L =>
      have ha : A ∈ A::L := List.mem_cons_self ..
      have hA := h.good _ ha
      have hn := List.nodup_cons.mp h.nodup
      rw [List.length_cons] at hl
      by_cases e : mate x A = A
      · have eq (C) : C ∈ A::L ↔ C = A ∨ C = mate x A ∨ C ∈ L := by
          rw [e,List.mem_cons,← or_assoc,or_self]
        have hn' : mate x A ∉ L := e.symm ▸ hn.1
        obtain ⟨U,hu,hb,hc⟩ := ih (h.reduce ha hn.2 eq hn.1 hn') (by omega)
        have h' := h.combine ha eq hn.1 hn' hu hb
        refine ⟨_,h'.1,h'.2,?_⟩
        change _ ∈ roots (k+1) (line A M :: chart M L)
        rw [roots, if_pos (show (line A M).1 % 2 = 1 from (hA.solo e).2)]
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨_,hc, by simp [chart,upper,e]⟩
      have hi : mate x A ∈ L := (List.mem_cons.mp (h.closed _ ha)).resolve_left e
      obtain ⟨T,ht,hm⟩ := choose_line M hi
      have ht' := List.nodup_cons.mp (ht.nodup_iff.mp hn.2)
      have eq (C) : C ∈ A::L ↔ C = A ∨ C = mate x A ∨ C ∈ T := by
        rw [List.mem_cons, ht.mem_iff, List.mem_cons]
      have hh : A ∉ T := fun he => hn.1 (ht.mem_iff.mpr (List.mem_cons_of_mem _ he))
      have he := ht.length_eq
      rw [List.length_cons] at he
      obtain ⟨U,hu,hb,hc⟩ := ih (h.reduce ha ht'.2 eq hh ht'.1) (by omega)
      have h' := h.combine ha eq hh ht'.1 hu hb
      refine ⟨_,h'.1,h'.2,?_⟩
      change _ ∈ roots (k+1) (line A M :: chart M L)
      rw [roots]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨_,hm,?_⟩
      dsimp only
      rw [if_pos (show (line A M).1 = (line (mate x A) M).1 from (mate_card x A).symm)]
      apply List.mem_map.mpr
      refine ⟨_,hc,?_⟩
      change fuse (line A M) (line (mate x A) M) :: chart M U =
        line (A ∪ mate x A) M :: chart M U
      rw [line_union (hA.apart hA.mate_round (Ne.symm e))]
      rfl

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def occupied (mark : Bool) (r : Row) : Bool :=
  if mark then decide (0 < r.2) else decide (r.2 < r.1)

def divisions (mark : Bool) (r : Row) (L : Chart) : List Chart :=
  (List.range r.1).flatMap fun i =>
    (List.range (r.2+1)).flatMap fun j =>
      let u : Row := (i,j)
      let v : Row := (r.1-i,r.2-j)
      if 0 < i ∧ j ≤ i ∧ v.2 ≤ v.1 ∧ occupied mark u = true ∧ occupied mark v = true
      then [u::v::L] else []

def edits (mark : Bool) (L : Chart) : List Chart :=
  (draw L).flatMap fun q =>
    if occupied mark q.1 then
      divisions mark q.1 q.2 ++ (draw q.2).flatMap fun t =>
        if occupied mark t.1 then [fuse q.1 t.1 :: t.2] else []
    else []

variable {M : Finset (Fin n)} {mark : Bool}

theorem occupy (ha : a ∈ A) (hm : a ∈ M ↔ mark = true) :
    occupied mark (line A M) = true := by
  cases mark with
  | false =>
    have h : A ∩ M ⊂ A := ⟨Finset.inter_subset_left,
      fun e => Bool.false_ne_true (hm.mp (Finset.mem_inter.mp (e ha)).2)⟩
    exact decide_eq_true (Finset.card_lt_card h)
  | true =>
    exact decide_eq_true (Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha,hm.mpr rfl⟩⟩)

theorem divided (L : Chart) (hA : 0 < A.card) (hB : 0 < B.card)
    (ho : occupied mark (line A M) = true) (hp : occupied mark (line B M) = true)
    (hd : _root_.Disjoint A B) :
    line A M :: line B M :: L ∈ divisions mark (line (A ∪ B) M) L := by
  rw [line_union hd]
  have h1 : (line A M).2 ≤ (line A M).1 := Finset.card_le_card Finset.inter_subset_left
  have h2 : (line B M).2 ≤ (line B M).1 := Finset.card_le_card Finset.inter_subset_left
  have ht : (line A M).1 < (line A M).1+(line B M).1 := Nat.lt_add_of_pos_right hB
  have hh : (line A M).2 < (line A M).2+(line B M).2+1 := by omega
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_range.mpr ht, List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hh,?_⟩⟩
  dsimp only
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  split
  · exact List.mem_cons_self ..
  · rename_i he
    exact (he ⟨hA,h1,h2,ho,hp⟩).elim

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

variable {M : Finset (Fin n)} {mark : Bool} {L : Book n}

theorem edit_valid (h : Full x L) (hab : a ≠ b)
    (ha : a ∈ M ↔ mark = true) (hb : b ∈ M ↔ mark = true) :
    ∃ U, Full (x*swap a b) U ∧ chart M U ∈ edits mark (chart M L) := by
  obtain ⟨A,hA,h1⟩ := h.cover a
  obtain ⟨T,hT,h2⟩ := choose_line M hA
  have h' := h.move hT
  have hh := occupy h1 ha
  by_cases he : b ∈ A
  · obtain ⟨C,D,hc,hd,hcd,hE,hf⟩ := h'.split hab h1 he
    refine ⟨_,hf,List.mem_flatMap.mpr ⟨_,h2,?_⟩⟩
    dsimp only
    rw [if_pos hh]
    apply List.mem_append_left
    rw [hE]
    exact divided _ (Finset.card_pos.mpr ⟨a,hc⟩) (Finset.card_pos.mpr ⟨b,hd⟩)
      (occupy hc ha) (occupy hd hb) hcd
  obtain ⟨B,hB,h3⟩ := h'.cover b
  have hbt : B ∈ T := (List.mem_cons.mp hB).resolve_left (by rintro rfl; contradiction)
  obtain ⟨V,hV,h4⟩ := choose_line M hbt
  obtain ⟨hd,hf⟩ := (h'.move (hV.cons A)).join h1 h3
  refine ⟨_,hf,List.mem_flatMap.mpr ⟨_,h2,?_⟩⟩
  dsimp only
  rw [if_pos hh]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,h4,?_⟩
  dsimp only
  rw [if_pos (occupy h3 hb)]
  change line (A ∪ B) M :: chart M V ∈ _
  rw [line_union hd]
  exact List.mem_cons_self ..

def evenBlock (t : Chart) : Bool := t.any (fun z => decide (z.1 % 2 = 0))
def preSquare (t : Chart) : List Chart := roots t.length t

theorem root_valid (M : Finset (Fin n)) (h : Full (x^2) L) :
    ∃ U : Book n, Full x U ∧ chart M U ∈ preSquare (chart M L) := by
  obtain ⟨U,h1,h2,h3⟩ := unroll M L.length h.toPool le_rfl
  exact ⟨U,h.above h1 h2,by simpa only [preSquare,chart,List.length_map] using h3⟩

theorem even_valid (M : Finset (Fin n)) (h : Full x L) (hx : sign x = -1) :
    evenBlock (chart M L) = true := by
  obtain ⟨A,hA,ha⟩ := board_even h hx
  exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨_,hA,rfl⟩,decide_eq_true ha⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def histories (t : Chart) : Bool :=
  (edits true t).any fun t1 =>
    (preSquare t1).any fun t2 =>
      evenBlock t2 && (edits false t2).any fun t3 =>
        (preSquare t3).any fun t4 =>
          (preSquare t4).any fun t5 =>
            evenBlock t5 && (edits true t5).any fun t6 =>
              !(preSquare t6).isEmpty

def stamp : List ℕ → ℕ → List Chart
  | [], k => if k = 0 then [[]] else []
  | b::l, k => (List.range (k+1)).flatMap fun j =>
      if j ≤ b then (stamp l (k-j)).map ((b,j) :: ·) else []

def survives (l : List ℕ) := (stamp l 2).any histories

theorem histories_valid {d : Fin n} {L : Book n}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d)
    (h : Full ((((x^2 * swap a b)^4 * swap c d)^2 * swap a b)) L) :
    histories (chart {a,b} L) = true := by
  let M : Finset (Fin n) := {a,b}
  have ha : a ∈ M ↔ true = true := by simp [M]
  have hb : b ∈ M ↔ true = true := by simp [M]
  have hc : c ∈ M ↔ false = true := by simp [M,hac.symm,hbc.symm]
  have hd : d ∈ M ↔ false = true := by simp [M,had.symm,hbd.symm]
  obtain ⟨L1,h1,e1⟩ := edit_valid h hab ha hb
  rw [mul_swap_mul_self] at h1
  obtain ⟨L2,h2,e2⟩ := root_valid M h1
  have z2 := even_valid M h2 (by
    rw [map_mul,map_pow,sign_swap hcd,show 4 = 2*2 by decide,pow_mul,Int.units_sq,one_mul])
  obtain ⟨L3,h3,e3⟩ := edit_valid h2 hcd hc hd
  rw [mul_swap_mul_self,show 4 = 2*2 by decide,pow_mul] at h3
  obtain ⟨L4,h4,e4⟩ := root_valid M h3
  obtain ⟨L5,h5,e5⟩ := root_valid M h4
  have z5 := even_valid M h5 (by simp [sign_swap hab, Int.units_sq])
  obtain ⟨L6,h6,e6⟩ := edit_valid h5 hab ha hb
  rw [mul_swap_mul_self] at h6
  obtain ⟨L7,_,e7⟩ := root_valid M h6
  refine List.any_eq_true.mpr ⟨_,e1,List.any_eq_true.mpr ⟨_,e2,?_⟩⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨z2,List.any_eq_true.mpr ⟨_,e3,List.any_eq_true.mpr ⟨_,e4,List.any_eq_true.mpr ⟨_,e5,?_⟩⟩⟩⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨z5,List.any_eq_true.mpr ⟨_,e6,by simp [List.ne_nil_of_mem e7]⟩⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

variable {M : Finset (Fin n)} {L : Book n}

theorem stamp_valid (hn : L.Nodup) (hs : ∀ A ∈ L, Round x A)
    (ht : ∀ z ∈ M, ∃ A ∈ L, z ∈ A) :
    chart M L ∈ stamp (L.map Finset.card) M.card := by
  induction L generalizing M with
  | nil =>
    have hm : M = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨_,ha,_⟩ := ht z hz
      exact List.not_mem_nil ha
    simp [hm,chart,stamp]
  | cons A L ih =>
    have hh := List.nodup_cons.mp hn
    have hA := hs A (by simp)
    have hL : ∀ B ∈ L, Round x B := fun B hB => hs B (by simp [hB])
    have ht' : ∀ z ∈ M \ A, ∃ B ∈ L, z ∈ B := by
      intro z hz
      obtain ⟨hz',hh⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨B,hB,hb⟩ := ht z hz'
      exact ⟨B,(List.mem_cons.mp hB).resolve_left (by rintro rfl;contradiction),hb⟩
    have he : chart (M \ A) L = chart M L := by
      apply List.map_congr_left
      intro B hb
      have hd := (hL _ hb).apart hA (by rintro rfl; exact hh.1 hb)
      have eq : B ∩ (M \ A) = B ∩ M := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1,h.2.1⟩,
          fun h => ⟨h.1,h.2,Finset.disjoint_left.mp hd h.1⟩⟩
      simp only [line,eq]
    have hp := ih hh.2 hL ht'
    have heq : (M \ A).card = M.card - (A ∩ M).card := by
      have h := Finset.card_sdiff_add_card_inter M A
      rw [Finset.inter_comm M A] at h
      omega
    rw [he,heq] at hp
    have hl : (A ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
    rw [List.map_cons, stamp]
    apply List.mem_flatMap.mpr
    refine ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le hl),?_⟩
    rw [if_pos (show (A ∩ M).card ≤ A.card from Finset.card_le_card Finset.inter_subset_left)]
    exact List.mem_map.mpr ⟨_,hp,rfl⟩

def cascade (x : Perm (Fin n)) (a b c d : Fin n) :=
  (((x^2 * swap a b)^4 * swap c d)^2 * swap a b)

theorem recorded {d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (h : Full (cascade x a b c d) L) :
    survives (L.map Finset.card) = true := by
  have hs := stamp_valid (M := {a,b}) h.nodup h.sound (fun z _ => h.cover z)
  rw [show ({a,b} : Finset _).card = 2 by simp [hab]] at hs
  exact List.any_eq_true.mpr ⟨_,hs,histories_valid hab hcd hac hbc had hbd h⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

theorem full_single (hA : Round x A) (he : A.card = n) : Full x [A] := by
  have hu : A = Finset.univ := Finset.eq_univ_of_card _ (by rw [he,Fintype.card_fin])
  exact Full.of_cover (by simp) (by simpa using hA) (fun z => ⟨A,by simp,by simp [hu]⟩)

theorem near_two (hA : Round x A) (hB : Round x B) (hne : A ≠ B)
    (h : n ≤ A.card+B.card+1) :
    (Full x [A,B] ∧ n = A.card+B.card) ∨
    (∃ C : Finset (Fin n), Full x [A,B,C] ∧ C.card = 1 ∧ n = A.card+B.card+1) := by
  have hd := hA.apart hB hne
  have hc := Finset.card_union_of_disjoint hd
  have hle := Finset.card_le_univ (A∪B)
  rw [Fintype.card_fin] at hle
  by_cases hi : (A∪B).card = n
  · left
    have hu := Finset.eq_univ_of_card (s := A∪B) (by rw [hi,Fintype.card_fin])
    refine ⟨Full.of_cover (by simp [hne]) ?_ ?_,by omega⟩
    · simp [hA,hB]
    intro z
    have hz : z ∈ A∪B := by simp [hu]
    exact (Finset.mem_union.mp hz).elim
      (fun ha => ⟨A,by simp,ha⟩) (fun hb => ⟨B,by simp,hb⟩)
  right
  have hh : (A∪B).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  let C := circle x c
  have hC : Round x C := Round.base _ _
  have hm : c ∈ C := here _ _
  have ha : A ≠ C := by intro e; exact hn (Finset.mem_union_left _ (e.symm ▸ hm))
  have hb : B ≠ C := by intro e; exact hn (Finset.mem_union_right _ (e.symm ▸ hm))
  have hD : _root_.Disjoint (A∪B) C :=
    Finset.disjoint_union_left.mpr ⟨hA.apart hC ha,hB.apart hC hb⟩
  have hcard := Finset.card_union_of_disjoint hD
  have hle' := Finset.card_le_univ ((A∪B)∪C)
  rw [Fintype.card_fin] at hle'
  have hpos := hC.pos
  have hall : A∪B∪C = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  refine ⟨C,Full.of_cover (by simp [hne,ha,hb]) ?_ ?_,by omega,by omega⟩
  · simp [hA,hB,hC]
  intro z
  have hz : z ∈ A∪B∪C := by simp [hall]
  simp only [Finset.mem_union] at hz
  rcases hz with (hz|hz)|hz
  · exact ⟨A,by simp,hz⟩
  · exact ⟨B,by simp,hz⟩
  exact ⟨C,by simp,hz⟩

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv Equiv.Perm
variable {n : ℕ} {x y : Perm (Fin n)} {a b c : Fin n} {A B : Finset (Fin n)}

def ruled (n D m : ℕ) :=
  decide (m = 0 ∨ m ∣ D ∨ (m = n ∧ survives [n] = false) ∨
    (m % 2 = 1 ∧ n ≤ m+3 ∧
      (n = m+2 → survives [m,2] = false) ∧ (n = m+3 → survives [m,2,1] = false)))

theorem absent {D m : ℕ} (hs : sign x = -1)
    (ht : ∀ L, Full x L → survives (L.map Finset.card) = true)
    (hA : Round x A) (hm : A.card = m) (hr : ruled n D m = true) : m ∣ D := by
  have hp := hA.pos
  rcases of_decide_eq_true hr with e|e|⟨e,he⟩|⟨ho,hn,h2,h3⟩
  · omega
  · exact e
  · have hh := ht _ (full_single hA (hm.trans e))
    simp [hm,e,he] at hh
  · obtain ⟨b,hb⟩ := even_orbit hs
    let B := circle x b
    change B.card % 2 = 0 at hb
    have hB : Round x B := Round.base _ _
    have hpos := hB.pos
    have hne : A ≠ B := fun eq => by rw [eq] at hm; omega
    rcases near_two hA hB hne (by omega) with ⟨h,e⟩ | ⟨C,h,hc,e⟩
    · have hh := ht _ h
      have he := h2 (by omega)
      simp [hm,show B.card = 2 by omega,he] at hh
    · have hh := ht _ h
      have he := h3 (by omega)
      simp [hm,show B.card = 2 by omega,hc,he] at hh

theorem realize (D : ℕ) (h : 4 ≤ n ∧ 0 < D ∧ 16*D < Packet.period n ∧
    (List.range (n+1)).all (ruled n D) = true) : Shorter (Perm (Fin n)) := by
  obtain ⟨hn,hD,hp,hr⟩ := h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hf : HasWord 16 (fun x => cascade x a b c d) :=
    ((((((HasWord.var _).pow 2).twist (swap a b)).pow 4).twist (swap c d)).pow 2).twist (swap a b)
  refine hf.shorter_pow (by decide) hD (by rw [Packet.exponent_eq]; exact hp) ?_
  intro x
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply Perm.ext
  intro z
  apply circle_period.mpr
  have hl := (circle (cascade x a b c d) z).card_le_univ
  rw [Fintype.card_fin] at hl
  refine absent ?_ (fun _ => recorded hab ?_ ?_ ?_ ?_ ?_) (Round.base _ z) rfl
    (List.all_eq_true.mp hr _ (List.mem_range.mpr (Nat.lt_succ_of_le hl)))
  · rw [cascade,map_mul,map_pow,Int.units_sq,one_mul,sign_swap hab]
  all_goals simp [a,b,c,d]

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv

theorem degree16 : Shorter (Perm (Fin 16)) := by
  apply realize 27720
  decide +kernel

theorem degree21 : Shorter (Perm (Fin 21)) := by
  apply realize 12252240
  decide +kernel

theorem degree22 : Shorter (Perm (Fin 22)) := by
  apply realize 12252240
  decide +kernel

theorem degree33 : Shorter (Perm (Fin 33)) := by
  apply realize 4658179125600
  decide +kernel

theorem degree34 : Shorter (Perm (Fin 34)) := by
  apply realize 4658179125600
  decide +kernel

theorem degree39 : Shorter (Perm (Fin 39)) := by
  apply realize 144403552893600
  decide +kernel

theorem degree40 : Shorter (Perm (Fin 40)) := by
  apply realize 144403552893600
  decide +kernel

theorem degree45 : Shorter (Perm (Fin 45)) := by
  apply realize 219060189739591200
  decide +kernel

theorem degree46 : Shorter (Perm (Fin 46)) := by
  apply realize 219060189739591200
  decide +kernel

end ShortMonomial.Paths

namespace ShortMonomial.Paths
open Equiv

theorem first {n : ℕ} (hl : 3 ≤ n) (hr : n ≤ 14) : Shorter (Perm (Fin n)) := by
  have hv : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply near_odd_prime_power (p := 3) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 5) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 5) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 7) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 7) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 2) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 2) <;> decide +kernel
  · apply near_odd_prime_power (p := 11) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 11) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 13) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 13) (a := 1) <;> decide +kernel

theorem second {n : ℕ} (hl : 16 ≤ n) (hr : n ≤ 25) : Shorter (Perm (Fin n)) := by
  have hv : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact degree16
  · apply near_odd_prime_power (p := 17) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 17) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 19) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 19) (a := 1) <;> decide +kernel
  · exact degree21
  · exact degree22
  · apply near_odd_prime_power (p := 23) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 23) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 5) (a := 2) <;> decide +kernel

theorem third {n : ℕ} (hl : 26 ≤ n) (hr : n ≤ 36) : Shorter (Perm (Fin n)) := by
  have hv : n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply near_odd_prime_power (p := 5) (a := 2) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 3) <;> decide +kernel
  · apply near_odd_prime_power (p := 3) (a := 3) <;> decide +kernel
  · apply near_odd_prime_power (p := 29) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 29) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 31) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 31) (a := 1) <;> decide +kernel
  · exact degree33
  · exact degree34
  · exact Packet.order35
  · exact Packet.order36

theorem fourth {n : ℕ} (hl : 37 ≤ n) (hr : n ≤ 46) : Shorter (Perm (Fin n)) := by
  have hv : n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply near_odd_prime_power (p := 37) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 37) (a := 1) <;> decide +kernel
  · exact degree39
  · exact degree40
  · apply near_odd_prime_power (p := 41) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 41) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 43) (a := 1) <;> decide +kernel
  · apply near_odd_prime_power (p := 43) (a := 1) <;> decide +kernel
  · exact degree45
  · exact degree46

theorem except15 {n : ℕ} (hn : 3 ≤ n) (he : n ≠ 15) : Shorter (Perm (Fin n)) := by
  by_cases h1 : n ≤ 14
  · exact first hn h1
  by_cases h2 : n ≤ 25
  · exact second (by omega) h2
  by_cases h3 : n ≤ 36
  · exact third (by omega) h3
  by_cases h4 : n ≤ 46
  · exact fourth (by omega) h4
  exact Packet.from47 (by omega)

end ShortMonomial.Paths

/- Three marked points handle the last degree. This finishes the theorem for all n ≥ 3. -/

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

abbrev Dot := Fin 3
abbrev Pos := Dot × ℕ
structure Table where
  dist : Dot → ℕ
  next : Dot → Dot

def triple {α : Type} (a b c : α) (i : Dot) : α :=
  if i = 0 then a else if i = 1 then b else c

def forward (q : Table) (p : Pos) : Pos :=
  if p.2+1 = q.dist p.1 then (q.next p.1, 0) else (p.1, p.2+1)

def roll (i j : Dot) (p : Pos) :=
  if p.2 = 0 then
    if p.1 = i then (j,0) else if p.1 = j then (i,0) else p
  else p

def inner (q : Table) (p : Pos) :=
  forward q (forward q (roll 0 1 (roll 1 2 (forward q (roll 1 2 p)))))

def update (q : Table) (p : Pos) :=
  inner q (inner q (inner q (inner q (roll 0 1 p))))

def back (q : Table) (a : Dot) : ℕ → Pos → Bool
  | 0, _ => false
  | k+1, z =>
    let y := update q z
    decide (k ≠ 2 ∧ y.2 = 0 ∧ y.1 = a) || back q a k y

def inspect (q : Table) :=
  back q 0 15 (0,0) && back q 1 15 (1,0) && back q 2 15 (2,0)

def panel (k : ℕ) (g : Dot → Dot) :=
  (List.range (15-k-1)).all fun j =>
    (List.range (15-k-(j+1))).all fun l =>
      inspect ⟨triple k (j+1) (l+1),g⟩

def tabulate (g : Dot → Dot) := (List.range 13).all fun k => panel (k+1) g

end ShortMonomial.Fifteen

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

abbrev G := Perm (Fin 15)
def label (i : Dot) : Fin 15 := ⟨i.val,by omega⟩

theorem labels : Function.Injective label := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val 15) h)

structure Matches (q : Table) (x : G) : Prop where
  pos (i : Dot) : 0 < q.dist i
  exitOn (i : Dot) : (x^(q.dist i)) (label i) = label (q.next i)
  clear (i : Dot) (k : ℕ) (hk : 0 < k) (hl : k < q.dist i) (j : Dot) :
    (x^k) (label i) ≠ label j

variable {q : Table} {x : G} {i j : Dot} {k l : ℕ}

theorem first_next (x : G) : ∃ q, Matches q x := by
  have hh (i : Dot) : ∃ t : ℕ, 0 < t ∧ ∃ j, (x^t) (label i) = label j :=
    ⟨orderOf x,orderOf_pos _,i,by rw [pow_orderOf_eq_one,one_apply]⟩
  let r := fun i => Nat.find (hh i)
  have h (i : Dot) : 0 < r i ∧ ∃ j, (x^(r i)) (label i) = label j := Nat.find_spec (hh i)
  choose f hf using (fun i => (h i).2)
  refine ⟨⟨r,f⟩,fun i => (h i).1,hf,?_⟩
  intro i k hk hl j he
  exact Nat.find_min (hh i) hl ⟨hk,j,he⟩

theorem Matches.equal_step (h : Matches q x) (hk : k ≤ l) (hd : l-k < q.dist j)
    (he : (x^k) (label i) = (x^l) (label j)) : i = j ∧ k = l := by
  have ha : label i = (x^(l-k)) (label j) := by
    apply (x^k).injective
    rw [← mul_apply, ← pow_add, Nat.add_sub_of_le hk, he]
  have hel : k = l := by
    by_contra e
    exact h.clear j (l-k) (by omega) hd i ha.symm
  subst l
  exact ⟨labels ((x^k).injective he),rfl⟩

theorem Matches.inj (h : Matches q x) : Function.Injective q.next := by
  intro i j he
  have ht : (x^(q.dist i)) (label i) = (x^(q.dist j)) (label j) := by
    rw [h.exitOn,h.exitOn,he]
  have h1 := h.pos i
  have h2 := h.pos j
  rcases le_total (q.dist i) (q.dist j) with hl|hl
  · exact (h.equal_step hl (by omega) ht).1
  exact (h.equal_step hl (by omega) ht.symm).1.symm

end ShortMonomial.Fifteen

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

variable {q : Table} {x : G}

theorem Matches.bound (h : Matches q x) : q.dist 0 + q.dist 1 + q.dist 2 ≤ 15 := by
  let f : (Σ i, Fin (q.dist i)) → Fin 15 := fun z => (x^z.2.val) (label z.1)
  have hi : Function.Injective f := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    change (x^k.val) (label i) = (x^l.val) (label j) at he
    have ht : i = j ∧ k.val = l.val := by
      rcases le_total k.val l.val with hh|hh
      · exact h.equal_step hh (by omega) he
      have := h.equal_step hh (by omega) he.symm
      exact ⟨this.1.symm,this.2.symm⟩
    obtain ⟨rfl,e⟩ := ht
    rw [Fin.ext e]
  have hh := Fintype.card_le_of_injective f hi
  simpa [Fintype.card_sigma, Fin.sum_univ_three, Dot] using hh

theorem unpack {α : Type} (f : Dot → α) : triple (f 0) (f 1) (f 2) = f := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    exact (show ∀ i : Dot, i = 0 ∨ i = 1 ∨ i = 2 by decide +kernel) i
  rcases hi with rfl|rfl|rfl <;> rfl

theorem Matches.inspected (h : Matches q x) (hv : tabulate q.next = true) :
    inspect q = true := by
  have ht := h.bound
  have h0 := h.pos 0
  have h1 := h.pos 1
  have h2 := h.pos 2
  have hk := List.all_eq_true.mp hv (q.dist 0-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h0] at hk
  have hj := List.all_eq_true.mp hk (q.dist 1-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h1] at hj
  have hl := List.all_eq_true.mp hj (q.dist 2-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h2,unpack] at hl
  exact hl

end ShortMonomial.Fifteen

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

def relay (x : G) := x^2 * swap (label 0) (label 1) * swap (label 1) (label 2) * x *
  swap (label 1) (label 2)

def trial (x : G) := (relay x)^4 * swap (label 0) (label 1)

def Tracks (q : Table) (x : G) (u : Pos) (z : Fin 15) : Prop :=
  u.2 < q.dist u.1 ∧ z = (x^u.2) (label u.1)

variable {q : Table} {x : G} {u : Pos} {z : Fin 15}

theorem Matches.origin (h : Matches q x) (i : Dot) : Tracks q x (i,0) (label i) :=
  ⟨h.pos i,by simp⟩

theorem Tracks.forward (t : Tracks q x u z) (h : Matches q x) :
    Tracks q x (Fifteen.forward q u) (x z) := by
  obtain ⟨i,k⟩ := u
  change k < q.dist i ∧ z = (x^k) (label i) at t
  obtain ⟨hk,rfl⟩ := t
  rw [← mul_apply, ← pow_succ']
  by_cases e : k+1 = q.dist i
  · rw [e,h.exitOn]
    simpa only [Fifteen.forward, if_pos e] using h.origin (q.next i)
  exact ⟨by simp only [Fifteen.forward, if_neg e];omega,
    by simp only [Fifteen.forward, if_neg e]⟩

theorem Tracks.roll (t : Tracks q x u z) (h : Matches q x) (i j : Dot) :
    Tracks q x (Fifteen.roll i j u) (swap (label i) (label j) z) := by
  obtain ⟨a,k⟩ := u
  change k < q.dist a ∧ z = (x^k) (label a) at t
  obtain ⟨hk,rfl⟩ := t
  by_cases e : k = 0
  · subst k
    by_cases hi : a = i
    · subst a
      simpa [Fifteen.roll] using h.origin j
    by_cases hj : a = j
    · subst a
      simpa [Fifteen.roll,hi] using h.origin i
    rw [pow_zero,one_apply,swap_apply_of_ne_of_ne (labels.ne hi) (labels.ne hj)]
    simpa [Fifteen.roll,hi,hj] using h.origin a
  rw [swap_apply_of_ne_of_ne (h.clear a k (by omega) hk i) (h.clear a k (by omega) hk j)]
  simpa only [Fifteen.roll,if_neg e] using (show Tracks q x (a,k) ((x^k) (label a)) from ⟨hk,rfl⟩)

theorem Tracks.inner (t : Tracks q x u z) (h : Matches q x) :
    Tracks q x (Fifteen.inner q u) (relay x z) := by
  simp only [relay, sq, mul_apply]
  exact (((((t.roll h 1 2).forward h).roll h 1 2).roll h 0 1).forward h).forward h

theorem Tracks.update (t : Tracks q x u z) (h : Matches q x) :
    Tracks q x (Fifteen.update q u) (trial x z) := by
  rw [trial, mul_apply, show 4 = 2*2 by decide, pow_mul]
  simp only [sq,mul_apply]
  exact ((((t.roll h 0 1).inner h).inner h).inner h).inner h

end ShortMonomial.Fifteen

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

variable {q : Table} {x : G} {u : Pos} {z : Fin 15} {a : Dot} {k : ℕ}

theorem returned (h : Matches q x) (hu : Tracks q x u z) (hb : back q a k u = true) :
    ∃ r : ℕ, 0 < r ∧ r ≤ k ∧ k-r ≠ 2 ∧ (trial x ^ r) z = label a := by
  induction k generalizing u z with
  | zero => simp [back] at hb
  | succ k ih =>
    have ht := hu.update h
    rw [back] at hb
    rcases Bool.or_eq_true_iff.mp hb with e|e
    · obtain ⟨h1,h2,h3⟩ := of_decide_eq_true e
      refine ⟨1,by decide,by omega, by omega, ?_⟩
      simpa only [h2,h3,pow_zero,pow_one,one_apply] using ht.2
    obtain ⟨r,hr,hk,h2,he⟩ := ih ht e
    exact ⟨r+1,by omega,by omega,by omega,by rw [pow_succ,mul_apply,he]⟩

theorem no_mark (h : Matches q x) (hv : inspect q = true) (i : Dot) :
    (circle (trial x) (label i)).card ≠ 13 := by
  have hb : back q i 15 (i,0) = true := by
    simp only [inspect,Bool.and_eq_true] at hv
    have hi := (show ∀ i : Dot, i = 0 ∨ i = 1 ∨ i = 2 by decide +kernel) i
    rcases hi with rfl|rfl|rfl
    · exact hv.1.1
    · exact hv.1.2
    exact hv.2
  obtain ⟨r,hr,hr',hh,he⟩ := returned h (h.origin i) hb
  have ht := circle_period.mp he
  intro e
  rw [e] at ht
  omega

theorem no_thirteen (h : Matches q x) (hv : inspect q = true) (z : Fin 15) :
    (circle (trial x) z).card ≠ 13 := by
  intro he
  let A := circle (trial x) z
  have hc : (Aᶜ).card = 2 := by rw [Finset.card_compl, Fintype.card_fin,show A.card = 13 from he]
  have out (i : Dot) : label i ∈ Aᶜ := by
    rw [Finset.mem_compl]
    intro hi
    apply no_mark h hv i
    rw [← circle_congr (mem_circle.mp hi),he]
  have hsub : Finset.univ.image label ⊆ Aᶜ := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact out i
  have hl := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ labels, Finset.card_univ, Fintype.card_fin,hc] at hl
  omega

end ShortMonomial.Fifteen

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

theorem catalog
    (h012 : tabulate (triple 0 1 2) = true)
    (h021 : tabulate (triple 0 2 1) = true)
    (h102 : tabulate (triple 1 0 2) = true)
    (h120 : tabulate (triple 1 2 0) = true)
    (h201 : tabulate (triple 2 0 1) = true)
    (h210 : tabulate (triple 2 1 0) = true)
    (g : Dot → Dot) (h : Function.Injective g) : tabulate g = true := by
  have e : ∀ i j k : Dot, i ≠ j → i ≠ k → j ≠ k →
      (i,j,k) = (0,1,2) ∨
      (i,j,k) = (0,2,1) ∨
      (i,j,k) = (1,0,2) ∨
      (i,j,k) = (1,2,0) ∨
      (i,j,k) = (2,0,1) ∨
      (i,j,k) = (2,1,0) := by decide +kernel
  have ht := e (g 0) (g 1) (g 2) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
  rw [← unpack g]
  simp only [Prod.mk.injEq] at ht
  rcases ht with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c]; exact h012
  · rw [a,b,c]; exact h021
  · rw [a,b,c]; exact h102
  · rw [a,b,c]; exact h120
  · rw [a,b,c]; exact h201
  · rw [a,b,c]; exact h210

theorem finish (verified : ∀ g : Dot → Dot, Function.Injective g → tabulate g = true) :
    Shorter G := by
  have hf : HasWord 3 relay := (((((HasWord.var G).pow 2).twist
    (swap (label 0) (label 1))).twist (swap (label 1) (label 2))).mul
    (HasWord.var G)).twist (swap (label 1) (label 2))
  have hw : HasWord 12 trial := (hf.pow 4).twist (swap (label 0) (label 1))
  refine hw.shorter_pow (d := 27720) (by decide) (by decide)
    (by rw [Packet.exponent_eq]; decide +kernel) ?_
  intro x
  obtain ⟨q,h⟩ := first_next x
  have hv := h.inspected (verified _ h.inj)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply Perm.ext
  intro z
  apply circle_period.mpr
  have hk : ∀ k : ℕ, 1 ≤ k → k ≤ 15 → k ≠ 13 → k ∣ 27720 := by
    have hj : ((List.range 16).all fun k => decide (k = 0 ∨ k = 13 ∨ k ∣ 27720)) = true :=
      by decide +kernel
    intro k ha hb hc
    rcases of_decide_eq_true (List.all_eq_true.mp hj k (List.mem_range.mpr (by omega))) with he|he|he
    · omega
    · exact (hc he).elim
    exact he
  exact hk _ (Round.base _ _).pos (by simpa using (circle (trial x) z).card_le_univ)
    (no_thirteen h hv z)

end ShortMonomial.Fifteen

namespace ShortMonomial.Fifteen
open Equiv Equiv.Perm Paths

theorem panels {g : Dot → Dot}
    (h1 : panel 1 g = true)
    (h2 : panel 2 g = true)
    (h3 : panel 3 g = true)
    (h4 : panel 4 g = true)
    (h5 : panel 5 g = true)
    (h6 : panel 6 g = true)
    (h7 : panel 7 g = true)
    (h8 : panel 8 g = true)
    (h9 : panel 9 g = true)
    (h10 : panel 10 g = true)
    (h11 : panel 11 g = true)
    (h12 : panel 12 g = true)
    (h13 : panel 13 g = true) : tabulate g = true := by
  rw [tabulate, show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,trivial⟩

theorem T012_1 : panel 1 (triple 0 1 2) = true := by decide +kernel
theorem T012_2 : panel 2 (triple 0 1 2) = true := by decide +kernel
theorem T012_3 : panel 3 (triple 0 1 2) = true := by decide +kernel
theorem T012_4 : panel 4 (triple 0 1 2) = true := by decide +kernel
theorem T012_5 : panel 5 (triple 0 1 2) = true := by decide +kernel
theorem T012_6 : panel 6 (triple 0 1 2) = true := by decide +kernel
theorem T012_7 : panel 7 (triple 0 1 2) = true := by decide +kernel
theorem T012_8 : panel 8 (triple 0 1 2) = true := by decide +kernel
theorem T012_9 : panel 9 (triple 0 1 2) = true := by decide +kernel
theorem T012_10 : panel 10 (triple 0 1 2) = true := by decide +kernel
theorem T012_11 : panel 11 (triple 0 1 2) = true := by decide +kernel
theorem T012_12 : panel 12 (triple 0 1 2) = true := by decide +kernel
theorem T012_13 : panel 13 (triple 0 1 2) = true := by decide +kernel

theorem tr012 : tabulate (triple 0 1 2) = true :=
  panels T012_1 T012_2 T012_3 T012_4 T012_5 T012_6 T012_7
    T012_8 T012_9 T012_10 T012_11 T012_12 T012_13

theorem T021_1 : panel 1 (triple 0 2 1) = true := by decide +kernel
theorem T021_2 : panel 2 (triple 0 2 1) = true := by decide +kernel
theorem T021_3 : panel 3 (triple 0 2 1) = true := by decide +kernel
theorem T021_4 : panel 4 (triple 0 2 1) = true := by decide +kernel
theorem T021_5 : panel 5 (triple 0 2 1) = true := by decide +kernel
theorem T021_6 : panel 6 (triple 0 2 1) = true := by decide +kernel
theorem T021_7 : panel 7 (triple 0 2 1) = true := by decide +kernel
theorem T021_8 : panel 8 (triple 0 2 1) = true := by decide +kernel
theorem T021_9 : panel 9 (triple 0 2 1) = true := by decide +kernel
theorem T021_10 : panel 10 (triple 0 2 1) = true := by decide +kernel
theorem T021_11 : panel 11 (triple 0 2 1) = true := by decide +kernel
theorem T021_12 : panel 12 (triple 0 2 1) = true := by decide +kernel
theorem T021_13 : panel 13 (triple 0 2 1) = true := by decide +kernel

theorem tr021 : tabulate (triple 0 2 1) = true :=
  panels T021_1 T021_2 T021_3 T021_4 T021_5 T021_6 T021_7
    T021_8 T021_9 T021_10 T021_11 T021_12 T021_13

theorem T102_1 : panel 1 (triple 1 0 2) = true := by decide +kernel
theorem T102_2 : panel 2 (triple 1 0 2) = true := by decide +kernel
theorem T102_3 : panel 3 (triple 1 0 2) = true := by decide +kernel
theorem T102_4 : panel 4 (triple 1 0 2) = true := by decide +kernel
theorem T102_5 : panel 5 (triple 1 0 2) = true := by decide +kernel
theorem T102_6 : panel 6 (triple 1 0 2) = true := by decide +kernel
theorem T102_7 : panel 7 (triple 1 0 2) = true := by decide +kernel
theorem T102_8 : panel 8 (triple 1 0 2) = true := by decide +kernel
theorem T102_9 : panel 9 (triple 1 0 2) = true := by decide +kernel
theorem T102_10 : panel 10 (triple 1 0 2) = true := by decide +kernel
theorem T102_11 : panel 11 (triple 1 0 2) = true := by decide +kernel
theorem T102_12 : panel 12 (triple 1 0 2) = true := by decide +kernel
theorem T102_13 : panel 13 (triple 1 0 2) = true := by decide +kernel

theorem tr102 : tabulate (triple 1 0 2) = true :=
  panels T102_1 T102_2 T102_3 T102_4 T102_5 T102_6 T102_7
    T102_8 T102_9 T102_10 T102_11 T102_12 T102_13

theorem T120_1 : panel 1 (triple 1 2 0) = true := by decide +kernel
theorem T120_2 : panel 2 (triple 1 2 0) = true := by decide +kernel
theorem T120_3 : panel 3 (triple 1 2 0) = true := by decide +kernel
theorem T120_4 : panel 4 (triple 1 2 0) = true := by decide +kernel
theorem T120_5 : panel 5 (triple 1 2 0) = true := by decide +kernel
theorem T120_6 : panel 6 (triple 1 2 0) = true := by decide +kernel
theorem T120_7 : panel 7 (triple 1 2 0) = true := by decide +kernel
theorem T120_8 : panel 8 (triple 1 2 0) = true := by decide +kernel
theorem T120_9 : panel 9 (triple 1 2 0) = true := by decide +kernel
theorem T120_10 : panel 10 (triple 1 2 0) = true := by decide +kernel
theorem T120_11 : panel 11 (triple 1 2 0) = true := by decide +kernel
theorem T120_12 : panel 12 (triple 1 2 0) = true := by decide +kernel
theorem T120_13 : panel 13 (triple 1 2 0) = true := by decide +kernel

theorem tr120 : tabulate (triple 1 2 0) = true :=
  panels T120_1 T120_2 T120_3 T120_4 T120_5 T120_6 T120_7
    T120_8 T120_9 T120_10 T120_11 T120_12 T120_13

theorem T201_1 : panel 1 (triple 2 0 1) = true := by decide +kernel
theorem T201_2 : panel 2 (triple 2 0 1) = true := by decide +kernel
theorem T201_3 : panel 3 (triple 2 0 1) = true := by decide +kernel
theorem T201_4 : panel 4 (triple 2 0 1) = true := by decide +kernel
theorem T201_5 : panel 5 (triple 2 0 1) = true := by decide +kernel
theorem T201_6 : panel 6 (triple 2 0 1) = true := by decide +kernel
theorem T201_7 : panel 7 (triple 2 0 1) = true := by decide +kernel
theorem T201_8 : panel 8 (triple 2 0 1) = true := by decide +kernel
theorem T201_9 : panel 9 (triple 2 0 1) = true := by decide +kernel
theorem T201_10 : panel 10 (triple 2 0 1) = true := by decide +kernel
theorem T201_11 : panel 11 (triple 2 0 1) = true := by decide +kernel
theorem T201_12 : panel 12 (triple 2 0 1) = true := by decide +kernel
theorem T201_13 : panel 13 (triple 2 0 1) = true := by decide +kernel

theorem tr201 : tabulate (triple 2 0 1) = true :=
  panels T201_1 T201_2 T201_3 T201_4 T201_5 T201_6 T201_7
    T201_8 T201_9 T201_10 T201_11 T201_12 T201_13

theorem T210_1 : panel 1 (triple 2 1 0) = true := by decide +kernel
theorem T210_2 : panel 2 (triple 2 1 0) = true := by decide +kernel
theorem T210_3 : panel 3 (triple 2 1 0) = true := by decide +kernel
theorem T210_4 : panel 4 (triple 2 1 0) = true := by decide +kernel
theorem T210_5 : panel 5 (triple 2 1 0) = true := by decide +kernel
theorem T210_6 : panel 6 (triple 2 1 0) = true := by decide +kernel
theorem T210_7 : panel 7 (triple 2 1 0) = true := by decide +kernel
theorem T210_8 : panel 8 (triple 2 1 0) = true := by decide +kernel
theorem T210_9 : panel 9 (triple 2 1 0) = true := by decide +kernel
theorem T210_10 : panel 10 (triple 2 1 0) = true := by decide +kernel
theorem T210_11 : panel 11 (triple 2 1 0) = true := by decide +kernel
theorem T210_12 : panel 12 (triple 2 1 0) = true := by decide +kernel
theorem T210_13 : panel 13 (triple 2 1 0) = true := by decide +kernel

theorem tr210 : tabulate (triple 2 1 0) = true :=
  panels T210_1 T210_2 T210_3 T210_4 T210_5 T210_6 T210_7
    T210_8 T210_9 T210_10 T210_11 T210_12 T210_13

theorem degree15 : Shorter G :=
  finish (catalog tr012 tr021 tr102 tr120 tr201 tr210)

end ShortMonomial.Fifteen

theorem ShortMonomial.all (n : ℕ) (hn : 3 ≤ n) : ShortMonomial.Shorter (Equiv.Perm (Fin n)) := by
  by_cases e : n = 15
  · subst n; exact ShortMonomial.Fifteen.degree15
  exact ShortMonomial.Paths.except15 hn e

theorem OMA.solution : type_of% @OMA.S_mo_194855_c2.main := ShortMonomial.all
