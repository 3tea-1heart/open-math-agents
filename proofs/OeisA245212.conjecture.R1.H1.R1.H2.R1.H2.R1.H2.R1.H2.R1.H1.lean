import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
## A scale bound for four odd prime powers

This proves H1 of @WahajAB's reduction for https://oeis.org/A245212.
Normalize the two local sums A and B by P = U M, with U = e+1 and M = x^e.
For each block with M ≥ t (an active block), round the ratios α, β to
a, b by dropping the final inverse-power terms of their closed forms.
Thus α = a + δ, β = b − (x−1)δ and δ = 1/(M U (x−1)²).
The rounded ratios have a common denominator D at most Q. If t exceeds
four times the product of the Q's, integrality forces the rounded
equation to hold exactly as well.

The largest active prime X divides both rounded integer numerators.
By the rounded equation it divides some U. Put that block first.
Replacing the rounded ratios by the exact ones increases the sum of
products by at least the sum of the four first-order contributions
δᵢ (∏_{j≠i} aⱼ − (xᵢ−1) ∏_{j≠i} bⱼ). All but the first coefficient
are at least 1/2 for active blocks. If the first one is nonpositive,
the other U's are small, so even one more active block gives a gain
larger than the loss. With just the first active, equality instead
forces its prime to divide twice the product of the other P's.
-/

open Finset
namespace A245212Scale

structure Block where
  x : ℕ
  e : ℕ
  prime : x.Prime
  large : 3 ≤ x
  pos : 0 < e

namespace Block
variable (s : Block)

def U := s.e + 1
def M := s.x ^ s.e
def P := s.U * s.M
def A := ∑ j ∈ range (s.e+1), s.x^j*(j+1)
def B := ∑ j ∈ range (s.e+1), s.x^j
def Q (t : ℕ) := s.U * (if t ≤ s.M then s.x^2 else max (s.x^2) s.M)
def D (t : ℕ) := s.U * (if t ≤ s.M then (s.x-1)^2 else s.M)
def C (t : ℕ) := if t ≤ s.M then s.x * (s.U*(s.x-1)-1) else s.A
def E (t : ℕ) := if t ≤ s.M then s.x * (s.x-1) else s.B
def α : ℚ := s.A / (s.P : ℚ)
def β : ℚ := s.B / (s.P : ℚ)
def a (t : ℕ) : ℚ := s.C t / (s.D t : ℚ)
def b (t : ℕ) : ℚ := s.E t / (s.D t : ℚ)
def δ (t : ℕ) : ℚ := if t ≤ s.M then 1 / ((s.M : ℚ)*s.D t) else 0
def ε (t : ℕ) : ℚ := (s.x-1 : ℚ)*s.δ t

lemma hu : 2 ≤ s.U := Nat.succ_le_succ s.pos
lemma hm : 0 < s.M := pow_pos s.prime.pos _
lemma hp : 0 < s.P := Nat.mul_pos (Nat.zero_lt_of_lt s.hu) s.hm
lemma hd (t : ℕ) : 0 < s.D t := by
  have hx := s.large
  unfold D
  refine Nat.mul_pos (Nat.zero_lt_of_lt s.hu) ?_
  split
  · exact pow_pos (by omega) _
  · exact s.hm

lemma dq (t : ℕ) : s.D t ≤ s.Q t := by
  unfold D Q
  apply Nat.mul_le_mul_left
  split
  · exact Nat.pow_le_pow_left (by omega) _
  · exact le_max_right _ _

private lemma sums (x k : ℕ) :
    ((∑ i ∈ range (k+1), x^i*(i+1) : ℕ) : ℚ) * (x-1 : ℚ)^2 =
      (x : ℚ)^k * (x*((k+1 : ℚ)*(x-1)-1)) + 1 ∧
    ((∑ i ∈ range (k+1), x^i : ℕ) : ℚ) * (x-1 : ℚ) = (x : ℚ)^k*x - 1 := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
      rw [sum_range_succ, sum_range_succ (f := fun i => x^i)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
      constructor
      · rw [pow_succ]
        linear_combination ih.1
      · rw [pow_succ]
        linear_combination ih.2

lemma exact_rel : (s.x-1 : ℚ)*s.α+s.β = s.x ∧
    (s.x-1 : ℚ)*(s.U : ℚ)*s.β ≤ s.x := by
  have hx : (3:ℚ) ≤ s.x := by exact_mod_cast s.large
  have hp : (0:ℚ) < s.P := by exact_mod_cast s.hp
  have h₁ : (s.A : ℚ) * (s.x-1 : ℚ)^2 =
      (s.M : ℚ) * (s.x*((s.U : ℚ)*(s.x-1)-1)) + 1 := by
    simpa only [A, M, U, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using (sums s.x s.e).1
  have h₂ : (s.B : ℚ) * (s.x-1 : ℚ) = (s.M : ℚ)*s.x - 1 := by
    simpa only [B, M, Nat.cast_pow] using (sums s.x s.e).2
  have ep : (s.P : ℚ) = (s.U : ℚ)*s.M := Nat.cast_mul _ _
  unfold α β
  constructor
  · field_simp
    apply mul_right_cancel₀ (show (s.x-1:ℚ) ≠ 0 by linarith)
    rw [ep]
    linear_combination h₁ + h₂
  · field_simp
    rw [ep]
    have hu : (0:ℚ) ≤ s.U := Nat.cast_nonneg _
    linear_combination (s.U : ℚ)*h₂ + hu

lemma active {t : ℕ} (ht : t ≤ s.M) :
    (s.x-1 : ℚ)*s.a t+s.b t = s.x ∧
    (s.x-1 : ℚ)*(s.U : ℚ)*s.b t = s.x := by
  have hx := s.large
  have hd : (0:ℚ) < s.D t := by exact_mod_cast s.hd _
  have sub : 1 ≤ s.U*(s.x-1) := Nat.mul_pos (Nat.zero_lt_of_lt s.hu) (by omega)
  have ep : (s.D t : ℚ) = (s.U : ℚ)*(s.x-1 : ℚ)^2 := by
    simp only [D, if_pos ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ s.x), Nat.cast_one]
  unfold a b
  simp only [C, E, if_pos ht, Nat.cast_mul, Nat.cast_sub sub, Nat.cast_sub (by omega : 1 ≤ s.x), Nat.cast_one]
  constructor <;> field_simp <;> rw [ep] <;> ring

lemma inactive {t : ℕ} (ht : ¬ t ≤ s.M) : s.a t = s.α ∧ s.b t = s.β := by
  simp only [a,b,α,β,C,E,D,P,if_neg ht,and_self]

lemma ratio (t : ℕ) : (s.x-1 : ℚ)*s.a t+s.b t = s.x ∧
    (s.x-1 : ℚ)*(s.U : ℚ)*s.b t ≤ s.x := by
  by_cases ht : t ≤ s.M
  · exact ⟨(s.active ht).1,(s.active ht).2.le⟩
  rw [(s.inactive ht).1,(s.inactive ht).2]
  exact s.exact_rel

lemma expansion (t : ℕ) : s.α = s.a t + s.δ t ∧ s.b t = s.β + s.ε t := by
  by_cases ht : t ≤ s.M
  · have hm : (0:ℚ) < s.M := by exact_mod_cast s.hm
    have hu : (0:ℚ) < s.U := by exact_mod_cast Nat.zero_lt_of_lt s.hu
    have hd : (0:ℚ) < s.D t := by exact_mod_cast s.hd _
    have hx : (3:ℚ) ≤ s.x := by exact_mod_cast s.large
    have ep : (s.D t : ℚ) = (s.U : ℚ)*(s.x-1 : ℚ)^2 := by
      simp only [D, if_pos ht, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by have := s.large; omega : 1 ≤ s.x), Nat.cast_one]
    have h₂ : (s.B : ℚ) * (s.x-1 : ℚ) = (s.M : ℚ)*s.x - 1 := by
      simpa only [B, M, Nat.cast_pow] using (sums s.x s.e).2
    have hb : s.b t = s.β + s.ε t := by
      have hh := (s.active ht).2
      simp only [β, ε, δ, if_pos ht, P, Nat.cast_mul, ep]
      have hxp : 0 < (s.x-1:ℚ) := by linarith
      field_simp
      linear_combination (s.M : ℚ)*hh - h₂
    refine ⟨?_,hb⟩
    unfold ε at hb
    apply mul_left_cancel₀ (show (s.x-1:ℚ) ≠ 0 by linarith)
    linear_combination s.exact_rel.1 - (s.active ht).1 + hb
  simp [δ,ε,ht,(s.inactive ht).1,(s.inactive ht).2]

lemma x3 : (3:ℚ) ≤ s.x := by exact_mod_cast s.large
lemma u2 : (2:ℚ) ≤ s.U := by exact_mod_cast s.hu

lemma d0 (t : ℕ) : 0 ≤ s.δ t := by unfold δ; split <;> positivity
lemma e0 (t : ℕ) : 0 ≤ s.ε t := mul_nonneg (by linarith [s.x3]) (s.d0 t)
lemma b0 (t : ℕ) : 0 ≤ s.b t := by unfold b; positivity
lemma beta0 : 0 ≤ s.β := by unfold β; positivity
lemma dp {t : ℕ} (ht : t ≤ s.M) : 0 < s.δ t := by
  have := s.hd t
  have := s.hm
  rw [δ,if_pos ht]
  positivity

lemma b1 (t : ℕ) : s.b t ≤ 3/4 := by
  have h := (s.ratio t).2
  have hu := mul_le_mul_of_nonneg_right s.u2 (s.b0 t)
  have hx : 0 < (s.x-1:ℚ) := by linarith [s.x3]
  apply le_of_mul_le_mul_left _ hx
  linarith only [s.x3,h,mul_le_mul_of_nonneg_left hu hx.le]

lemma a1 (t : ℕ) : 1 ≤ s.a t := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<s.x-1 by linarith [s.x3])
  linarith [(s.ratio t).1,s.b1 t]

lemma a2 : s.α ≤ 3/2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<s.x-1 by linarith [s.x3])
  linarith [s.exact_rel.1,s.beta0,s.x3]

lemma ratioU (t : ℕ) : ((s.U:ℚ)-1/2)*s.b t ≤ s.a t := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<s.x-1 by linarith [s.x3])
  linarith only [(s.ratio t).1,(s.ratio t).2,mul_nonneg (sub_nonneg.mpr s.x3) (s.b0 t)]

lemma ratio3 (t : ℕ) : 3/2*s.b t ≤ s.a t := by
  linarith only [s.ratioU t,mul_le_mul_of_nonneg_right s.u2 (s.b0 t)]

lemma costs (t : ℕ) : (t:ℚ)*s.δ t ≤ 1/8 ∧ (t:ℚ)*s.ε t ≤ 1/4 := by
  by_cases ht : t ≤ s.M
  · have hm : (0:ℚ) < s.M := by exact_mod_cast s.hm
    have hd : (0:ℚ) < s.D t := by exact_mod_cast s.hd _
    have h : (8:ℚ) ≤ s.D t ∧ 4*(s.x-1:ℚ) ≤ s.D t := by
      have ep : (s.D t : ℚ) = (s.U : ℚ)*(s.x-1 : ℚ)^2 := by
        simp only [D, if_pos ht, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub (by have := s.large; omega : 1 ≤ s.x), Nat.cast_one]
      have hp := mul_le_mul_of_nonneg_right s.u2 (sq_nonneg ((s.x:ℚ)-1))
      have hq := mul_nonneg (sub_nonneg.mpr s.x3) (show (0:ℚ) ≤ s.x - 1 by linarith [s.x3])
      constructor <;> linarith [s.x3]
    have htt : (t:ℚ) ≤ s.M := by exact_mod_cast ht
    refine ⟨(mul_le_mul_of_nonneg_right htt (s.d0 t)).trans ?_,
      (mul_le_mul_of_nonneg_right htt (s.e0 t)).trans ?_⟩
    · rw [δ,if_pos ht]; field_simp; linarith [h.1]
    · rw [ε,δ,if_pos ht]; field_simp; linarith [h.2]
  simp [δ,ε,ht]
end Block

private lemma boundProd {a b c d A B C D t : ℚ}
    (ht : 0 ≤ t)
    (ha : 0 ≤ a ∧ a ≤ A ∧ A ≤ 3/2 ∧ t*(A-a) ≤ 1/4)
    (hb : 0 ≤ b ∧ b ≤ B ∧ B ≤ 3/2 ∧ t*(B-b) ≤ 1/4)
    (hc : 0 ≤ c ∧ c ≤ C ∧ C ≤ 3/2 ∧ t*(C-c) ≤ 1/4)
    (hd : 0 ≤ d ∧ d ≤ D ∧ D ≤ 3/2 ∧ t*(D-d) ≤ 1/4) :
    0 ≤ t*(A*B*C*D-a*b*c*d) ∧ t*(A*B*C*D-a*b*c*d) ≤ 4 := by
  have est {w x y z : ℚ} (hw : w ≤ 1/4) (hx : x ≤ 3/2) (hy : y ≤ 3/2)
      (hz : z ≤ 3/2) (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hz' : 0 ≤ z) :
      w*x*y*z ≤ 27/32 := by
    calc
      w*x*y*z ≤ (1/4)*(3/2)*(3/2)*(3/2) :=
        mul_le_mul (mul_le_mul (mul_le_mul hw hx hx' (by norm_num)) hy hy'
          (by norm_num)) hz hz' (by norm_num)
      _ = 27/32 := by norm_num
  rcases ha with ⟨a₀,a₁,a₂,a₃⟩
  rcases hb with ⟨b₀,b₁,b₂,b₃⟩
  rcases hc with ⟨c₀,c₁,c₂,c₃⟩
  rcases hd with ⟨d₀,d₁,d₂,d₃⟩
  constructor
  · exact mul_nonneg ht (sub_nonneg.mpr (mul_le_mul (mul_le_mul
      (mul_le_mul a₁ b₁ b₀ (a₀.trans a₁)) c₁ c₀ (mul_nonneg (a₀.trans a₁) (b₀.trans b₁)))
      d₁ d₀ (mul_nonneg (mul_nonneg (a₀.trans a₁) (b₀.trans b₁)) (c₀.trans c₁))))
  linarith only [
    est a₃ b₂ c₂ d₂ (b₀.trans b₁) (c₀.trans c₁) (d₀.trans d₁),
    est b₃ (a₁.trans a₂) c₂ d₂ a₀ (c₀.trans c₁) (d₀.trans d₁),
    est c₃ (a₁.trans a₂) (b₁.trans b₂) d₂ a₀ b₀ (d₀.trans d₁),
    est d₃ (a₁.trans a₂) (b₁.trans b₂) (c₁.trans c₂) a₀ b₀ c₀]

namespace Block
variable (s : Block) (t : ℕ)

lemma costA : 0 ≤ s.a t ∧ s.a t ≤ s.α ∧ s.α ≤ 3/2 ∧ (t:ℚ)*(s.α-s.a t) ≤ 1/4 := by
  refine ⟨le_trans zero_le_one (s.a1 t),by linarith [(s.expansion t).1,s.d0 t],s.a2,?_⟩
  rw [(s.expansion t).1,add_sub_cancel_left]
  linarith [(s.costs t).1]

lemma costB : 0 ≤ s.β ∧ s.β ≤ s.b t ∧ s.b t ≤ 3/2 ∧ (t:ℚ)*(s.b t-s.β) ≤ 1/4 := by
  refine ⟨s.beta0,by linarith [(s.expansion t).2,s.e0 t],by linarith [s.b1 t],?_⟩
  rw [(s.expansion t).2,add_sub_cancel_left]
  exact (s.costs t).2
end Block

def Exact (i j k l : Block) : Prop :=
  i.A*j.A*k.A*l.A + i.B*j.B*k.B*l.B = 2*(i.P*j.P*k.P*l.P)
def Rounded (t : ℕ) (i j k l : Block) : Prop :=
  i.C t*j.C t*k.C t*l.C t + i.E t*j.E t*k.E t*l.E t =
  2*(i.D t*j.D t*k.D t*l.D t)
def Full (i j k l : Block) : Prop :=
  i.α*j.α*k.α*l.α + i.β*j.β*k.β*l.β = 2
def Approx (t : ℕ) (i j k l : Block) : Prop :=
  i.a t*j.a t*k.a t*l.a t + i.b t*j.b t*k.b t*l.b t = 2

variable {i j k l : Block} {t : ℕ}

lemma Exact.full (h : Exact i j k l) : Full i j k l := by
  have hp := i.hp
  have hq := j.hp
  have hr := k.hp
  have hs := l.hp
  unfold Full Block.α Block.β
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_mul_div_comm,div_mul_div_comm,←add_div]
  apply (div_eq_iff (by positivity)).mpr
  exact_mod_cast h

lemma Rounded.approx (h : Rounded t i j k l) : Approx t i j k l := by
  have hp := i.hd t
  have hq := j.hd t
  have hr := k.hd t
  have hs := l.hd t
  unfold Approx Block.a Block.b
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_mul_div_comm,div_mul_div_comm,←add_div]
  apply (div_eq_iff (by positivity)).mpr
  exact_mod_cast h

private lemma roundNat {x d t : ℕ} (ht : 4*d < t) (hd : 0 < d)
    (h₁ : (t:ℚ)*(x/d-2) ≤ 4) (h₂ : (t:ℚ)*(2-x/d) ≤ 4) : x = 2*d := by
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  field_simp at h₁ h₂
  have h₃ : t*x ≤ 2*t*d + 4*d := by
    have e : (t:ℚ)*x ≤ 2*t*d + 4*d := by linarith
    exact_mod_cast e
  have h₄ : 2*t*d ≤ t*x + 4*d := by
    have e : (2:ℚ)*t*d ≤ t*x + 4*d := by linarith
    exact_mod_cast e
  rcases lt_trichotomy x (2*d) with h|h|h
  · have := Nat.mul_le_mul_left t (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ,←Nat.mul_assoc,Nat.mul_comm t 2] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_left t (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ,←Nat.mul_assoc,Nat.mul_comm t 2] at this
    omega

lemma Full.rounded (hf : Full i j k l) (ht : 4*(i.Q t*j.Q t*k.Q t*l.Q t) < t) :
    Rounded t i j k l := by
  have ht' := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (i.dq t) (j.dq t)) (k.dq t)) (l.dq t))).trans_lt ht
  have ha := boundProd (Nat.cast_nonneg t) (i.costA t) (j.costA t) (k.costA t) (l.costA t)
  have hb := boundProd (Nat.cast_nonneg t) (i.costB t) (j.costB t) (k.costB t) (l.costB t)
  let x := i.C t*j.C t*k.C t*l.C t + i.E t*j.E t*k.E t*l.E t
  let d := i.D t*j.D t*k.D t*l.D t
  have he : (x:ℚ)/d = i.a t*j.a t*k.a t*l.a t + i.b t*j.b t*k.b t*l.b t := by
    unfold Block.a Block.b
    rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
      div_mul_div_comm,div_mul_div_comm,←add_div]
    simp only [x,d,Nat.cast_add,Nat.cast_mul]
  have hd : 0 < d := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (i.hd t) (j.hd t)) (k.hd t)) (l.hd t)
  apply roundNat (x := x) ht' hd
  · rw [he]; unfold Full at hf
    linarith only [ha.1,hb.2,congrArg (fun z : ℚ => z*(t:ℚ)) hf]
  · rw [he]; unfold Full at hf
    linarith only [ha.2,hb.1,congrArg (fun z : ℚ => z*(t:ℚ)) hf]


private lemma product4 {a b c d A B C D : ℚ}
    (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B)
    (hc : 0 ≤ c ∧ c ≤ C) (hd : 0 ≤ d ∧ d ≤ D) :
    (A-a)*(b*c*d)+(B-b)*(a*c*d)+(C-c)*(a*b*d)+(D-d)*(a*b*c) ≤ A*B*C*D-a*b*c*d ∧
    A*B*C*D-a*b*c*d ≤ (A-a)*(B*C*D)+(B-b)*(A*C*D)+(C-c)*(A*B*D)+(D-d)*(A*B*C) := by
  rcases ha with ⟨a₀,a₁⟩
  rcases hb with ⟨b₀,b₁⟩
  rcases hc with ⟨c₀,c₁⟩
  rcases hd with ⟨d₀,d₁⟩
  have a₂ := a₀.trans a₁
  have b₂ := b₀.trans b₁
  have c₂ := c₀.trans c₁
  have d₂ := d₀.trans d₁
  have aa := sub_nonneg.mpr a₁
  have bb := sub_nonneg.mpr b₁
  have cc := sub_nonneg.mpr c₁
  have dd := sub_nonneg.mpr d₁
  constructor
  · linarith only [
      mul_nonneg (mul_nonneg aa bb) (mul_nonneg c₀ d₀),
      mul_nonneg (mul_nonneg aa cc) (mul_nonneg b₂ d₀),
      mul_nonneg (mul_nonneg aa dd) (mul_nonneg b₂ c₂),
      mul_nonneg (mul_nonneg bb cc) (mul_nonneg a₀ d₀),
      mul_nonneg (mul_nonneg bb dd) (mul_nonneg a₀ c₂),
      mul_nonneg (mul_nonneg cc dd) (mul_nonneg a₀ b₀)]
  · linarith only [
      mul_nonneg (mul_nonneg aa bb) (mul_nonneg c₂ d₂),
      mul_nonneg (mul_nonneg aa cc) (mul_nonneg b₀ d₂),
      mul_nonneg (mul_nonneg aa dd) (mul_nonneg b₀ c₀),
      mul_nonneg (mul_nonneg bb cc) (mul_nonneg a₂ d₂),
      mul_nonneg (mul_nonneg bb dd) (mul_nonneg a₂ c₀),
      mul_nonneg (mul_nonneg cc dd) (mul_nonneg a₂ b₂)]

def coeff (t : ℕ) (i j k l : Block) : ℚ :=
  j.a t*k.a t*l.a t - (i.x-1:ℚ)*(j.b t*k.b t*l.b t)
def cost (t : ℕ) (i j k l : Block) : ℚ := i.δ t * coeff t i j k l

lemma difference (hf : Full i j k l) (ha : Approx t i j k l) :
    cost t i j k l + cost t j i k l + cost t k i j l + cost t l i j k ≤ 0 := by
  have as (s : Block) : 0 ≤ s.a t ∧ s.a t ≤ s.α :=
    ⟨(s.costA t).1,(s.costA t).2.1⟩
  have bs (s : Block) : 0 ≤ s.β ∧ s.β ≤ s.b t :=
    ⟨(s.costB t).1,(s.costB t).2.1⟩
  have e₁ := (product4 (as i) (as j) (as k) (as l)).1
  have e₂ := (product4 (bs i) (bs j) (bs k) (bs l)).2
  have ea (s : Block) : s.α - s.a t = s.δ t := by rw [(s.expansion t).1,add_sub_cancel_left]
  have eb (s : Block) : s.b t - s.β = s.ε t := by rw [(s.expansion t).2,add_sub_cancel_left]
  simp only [ea] at e₁
  simp only [eb, Block.ε] at e₂
  unfold cost coeff
  unfold Approx at ha
  unfold Full at hf
  linarith only [e₁,e₂,ha,hf]

lemma tripleA (t : ℕ) (i j k : Block) : 1 ≤ i.a t*j.a t*k.a t :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (i.a1 t) (j.a1 t)) (k.a1 t)

lemma tripleB (t : ℕ) (i j k : Block) : i.b t*j.b t*k.b t < 1/2 := by
  calc
    _ ≤ (3/4)*(3/4)*(3/4) := mul_le_mul
      (mul_le_mul (i.b1 t) (j.b1 t) (j.b0 t) (by norm_num)) (k.b1 t) (k.b0 t) (by norm_num)
    _ < 1/2 := by norm_num

lemma tripleRatio (t : ℕ) (i j k : Block) :
    ((i.U : ℚ)-1/2)*(3/2)*(3/2)*(i.b t*j.b t*k.b t) ≤ i.a t*j.a t*k.a t := by
  have e := mul_le_mul
    (mul_le_mul (i.ratioU t) (j.ratio3 t) (mul_nonneg (by norm_num) (j.b0 t))
      ((i.costA t).1)) (k.ratio3 t) (mul_nonneg (by norm_num) (k.b0 t))
      (mul_nonneg (i.costA t).1 (j.costA t).1)
  linarith only [e]

lemma force {i j k l : Block} (h : coeff t i j k l ≤ 0) : 2*j.U < i.x := by
  have p := mul_nonneg (mul_nonneg (j.b0 t) (k.b0 t)) (l.b0 t)
  have q : 0 < j.b t*k.b t*l.b t := by
    rcases p.eq_or_lt with he|hl
    · unfold coeff at h
      rw [←he,mul_zero] at h
      linarith [tripleA t j k l]
    · exact hl
  have eq : ((j.U:ℚ)-1/2)*(3/2)*(3/2) ≤ (i.x-1:ℚ) :=
    le_of_mul_le_mul_right ((tripleRatio t j k l).trans (sub_nonpos.mp h)) q
  have : 2*(j.U:ℚ) < i.x := by linarith [j.u2]
  exact_mod_cast this

lemma good (t : ℕ) (i j k l : Block) (h : i.x ≤ j.U) :
    1/2 ≤ coeff t i j k l := by
  have h' : (i.x:ℚ) ≤ j.U := by exact_mod_cast h
  have e : 2*(i.x-1:ℚ) ≤ ((j.U:ℚ)-1/2)*(3/2)*(3/2) := by linarith [j.u2]
  have f := mul_le_mul_of_nonneg_right e (mul_nonneg (mul_nonneg (j.b0 t) (k.b0 t)) (l.b0 t))
  unfold coeff
  linarith only [f,tripleRatio t j k l,tripleA t j k l]

lemma positiveCost (t : ℕ) (i j k l : Block) (h : t ≤ i.M → i.x ≤ j.U) :
    i.δ t*(1/2) ≤ cost t i j k l := by
  by_cases ht : t ≤ i.M
  · exact mul_le_mul_of_nonneg_left (good t i j k l (h ht)) (i.d0 t)
  simp [cost,Block.δ,ht]

lemma costBound (t : ℕ) (i j k l : Block) (ht : t ≤ i.M) :
    -(i.δ t*(i.x-1:ℚ)*(1/2)) < cost t i j k l := by
  have hc : -((i.x-1:ℚ)*(1/2)) < coeff t i j k l := by
    unfold coeff
    linarith only [tripleA t j k l,mul_lt_mul_of_pos_left (tripleB t j k l)
      (show 0<(i.x-1:ℚ) by linarith [i.x3])]
  simpa only [cost,mul_neg,mul_assoc] using mul_lt_mul_of_pos_left hc (i.dp ht)


private lemma linear_power {x : ℕ} (h : 2 ≤ x) (n : ℕ) :
    (n+1)*x ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ x (n+1),Nat.succ_mul]
      have hq := Nat.mul_le_mul_right (x^(n+1)) h
      rw [Nat.mul_comm x] at hq
      have hh := Nat.mul_le_mul_right x (show 1 ≤ n+1 by omega)
      rw [one_mul] at hh
      omega

private lemma enough_power {x z u : ℕ} (hx : 3 ≤ x) (hz : x ≤ z) (hu : 2*u < x) :
    z^u ≤ x^(z-1) := by
  let n := (z-1)/x
  have hn : n*x ≤ z-1 := Nat.div_mul_le_self _ _
  have hnn : z ≤ (n+1)*x := by
    have := Nat.mod_add_div (z-1) x
    have := Nat.mod_lt (z-1) (show 0<x by omega)
    rw [Nat.succ_mul,Nat.mul_comm n]
    unfold n
    omega
  have hn' : (n+1)*u ≤ z-1 := by
    by_cases hn0 : n = 0
    · simp [hn0]; omega
    have := Nat.mul_le_mul_left n (Nat.le_of_lt hu)
    have hnu := Nat.mul_le_mul_right u (show 1 ≤ n from Nat.pos_of_ne_zero hn0)
    rw [one_mul] at hnu
    rw [Nat.succ_mul]
    rw [←Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc] at this
    omega
  calc
    z^u ≤ (x^(n+1))^u :=
      Nat.pow_le_pow_left (hnn.trans (linear_power (by omega) n)) _
    _ = x^((n+1)*u) := (pow_mul _ _ _).symm
    _ ≤ x^(z-1) := Nat.pow_le_pow_right (by omega) hn'

lemma dominates (hi : t ≤ i.M) (hj : t ≤ j.M) (hii : i.x ≤ i.U)
    (hji : j.x ≤ i.U) (h : 2*j.U < i.x) :
    i.δ t*(i.x-1:ℚ) ≤ j.δ t := by
  have hj0 := j.large
  have hi0 := i.large
  have he : i.U-1 = i.e := Nat.add_sub_cancel _ _
  have hp : (i.U)^j.U ≤ i.M := by
    have e := enough_power i.large hii h
    rwa [he] at e
  have hq : j.M*(j.x-1)^2 ≤ i.M*i.U := by
    calc
      _ ≤ (i.U)^j.e*(i.U)^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hji _) (Nat.pow_le_pow_left (by omega) _)
      _ = (i.U)^j.U*i.U := by rw [←pow_add,pow_succ _ (j.e+1)]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  have hr : j.M*j.D t*(i.x-1) ≤ i.M*i.D t := by
    simp only [Block.D,if_pos hi,if_pos hj]
    calc
      _ = j.M*(j.x-1)^2*j.U*(i.x-1) := by ring
      _ ≤ i.M*i.U*(i.x-1)*(i.x-1) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul hq (by omega))
      _ = _ := by ring
  have hi₀ := i.hm
  have hi₁ := i.hd t
  have hj₀ := j.hm
  have hj₁ := j.hd t
  have hs : (j.M:ℚ)*j.D t*(i.x-1:ℚ) ≤ (i.M:ℚ)*i.D t := by
    have hq' := Nat.cast_le (α := ℚ) |>.mpr hr
    simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ i.x),Nat.cast_one] using hq'
  rw [Block.δ,Block.δ,if_pos hi,if_pos hj]
  field_simp
  linarith only [hs]

lemma Block.primeD {s : Block} {X : ℕ} (hx : X.Prime) (unique : s.x = X → t ≤ s.M)
    (hl : t ≤ s.M → s.x ≤ X) (h : X ∣ s.D t) : X ∣ s.U := by
  unfold D at h
  rcases hx.dvd_mul.mp h with h|h
  · exact h
  by_cases ht : t ≤ s.M
  · rw [if_pos ht] at h
    have hh := hx.dvd_of_dvd_pow h
    have := hl ht
    have := s.large
    have := Nat.le_of_dvd (show 0 < s.x-1 by omega) hh
    omega
  rw [if_neg ht] at h
  have hx' := (Nat.prime_dvd_prime_iff_eq hx s.prime).mp (hx.dvd_of_dvd_pow h)
  -- An inactive prime cannot equal the prime of an active block.
  exact (ht (unique hx'.symm)).elim


lemma force2 (h : coeff t i j k l ≤ 0) : 2*k.U < i.x := by
  apply force (k := j) (l := l) (t := t)
  simpa only [coeff,mul_comm (k.a t) (j.a t),mul_comm (k.b t) (j.b t)] using h

lemma force3 (h : coeff t i j k l ≤ 0) : 2*l.U < i.x := by
  apply force (k := j) (l := k) (t := t)
  simpa only [coeff,mul_comm (l.a t) (j.a t),mul_comm (l.b t) (j.b t)]
    using (show coeff t i j l k ≤ 0 by
      simpa only [coeff,mul_assoc,mul_comm (l.a t) (k.a t),mul_comm (l.b t) (k.b t)] using h)

lemma Block.noP (h : 2*j.U < i.x) (hij : i.x ≠ j.x) : ¬ i.x ∣ j.P := by
  intro hd
  rcases i.prime.dvd_mul.mp hd with hu|hm
  · have := Nat.le_of_dvd (show 0<j.U by have := j.hu; omega) hu
    omega
  · exact hij ((Nat.prime_dvd_prime_iff_eq i.prime j.prime).mp
      (i.prime.dvd_of_dvd_pow hm))

lemma onlyOne (hf : Full i j k l) (ha : Approx t i j k l)
    (hi : t ≤ i.M) (hj : ¬t ≤ j.M) (hk : ¬t ≤ k.M) (hl : ¬t ≤ l.M)
    (hij : i.x ≠ j.x) (hik : i.x ≠ k.x) (hil : i.x ≠ l.x) : False := by
  have he : coeff t i j k l = 0 := by
    apply (mul_eq_zero.mp (show i.δ t * coeff t i j k l = 0 from ?_)).resolve_left (i.dp hi).ne'
    unfold coeff
    unfold Full at hf
    rw [←(j.inactive hj).1,←(k.inactive hk).1,←(l.inactive hl).1,
      ←(j.inactive hj).2,←(k.inactive hk).2,←(l.inactive hl).2,
      (i.expansion t).1] at hf
    have eb := (i.expansion t).2
    unfold Block.ε at eb
    unfold Approx at ha
    linear_combination hf - ha + (j.b t*k.b t*l.b t)*eb
  have h : (i.x:ℚ)*(j.b t*k.b t*l.b t) = 2 := by
    unfold coeff at he
    unfold Approx at ha
    linear_combination ha - i.a t * he - (j.b t*k.b t*l.b t)*(i.active hi).1
  rw [(j.inactive hj).2,(k.inactive hk).2,(l.inactive hl).2] at h
  have hp := j.hp
  have hq := k.hp
  have hr := l.hp
  unfold Block.β at h
  field_simp at h
  have hnat : 2*(j.P*k.P*l.P) = i.x*(j.B*k.B*l.B) := by
    have hh : (2:ℚ)*(j.P*k.P*l.P) = i.x*((j.B:ℚ)*k.B*l.B) := by linarith only [h]
    exact_mod_cast hh
  have hd : i.x ∣ 2*(j.P*k.P*l.P) := hnat ▸ dvd_mul_right _ _
  have hx := i.prime
  simp only [hx.dvd_mul] at hd
  rcases hd with hd|((hd|hd)|hd)
  · have := Nat.le_of_dvd (by decide : 0<2) hd
    have := i.large
    omega
  · exact Block.noP (force he.le) hij hd
  · exact Block.noP (force2 he.le) hik hd
  · exact Block.noP (force3 he.le) hil hd

lemma impossible (hf : Full i j k l) (ha : Approx t i j k l)
    (hi : t ≤ i.M → i.x ≤ i.U)
    (hj : t ≤ j.M → j.x ≤ i.U)
    (hk : t ≤ k.M → k.x ≤ i.U)
    (hl : t ≤ l.M → l.x ≤ i.U)
    (hij : i.x ≠ j.x) (hik : i.x ≠ k.x) (hil : i.x ≠ l.x)
    (active : t ≤ i.M ∨ t ≤ j.M ∨ t ≤ k.M ∨ t ≤ l.M) : False := by
  have H := difference hf ha
  have hj' := positiveCost t j i k l hj
  have hk' := positiveCost t k i j l hk
  have hl' := positiveCost t l i j k hl
  have h₁ := j.d0 t
  have h₂ := k.d0 t
  have h₃ := l.d0 t
  by_cases a : t ≤ i.M
  · have bad : coeff t i j k l ≤ 0 := by
      by_contra! h
      have hp : 0 < cost t i j k l := mul_pos (i.dp a) h
      linarith only [H,hj',hk',hl',hp,h₁,h₂,h₃]
    have hb := costBound t i j k l a
    by_cases b : t ≤ j.M
    · linarith only [H,hj',hk',hl',hb,h₂,h₃,dominates a b (hi a) (hj b) (force bad)]
    by_cases c : t ≤ k.M
    · linarith only [H,hj',hk',hl',hb,h₁,h₃,dominates a c (hi a) (hk c) (force2 bad)]
    by_cases d : t ≤ l.M
    · linarith only [H,hj',hk',hl',hb,h₁,h₂,dominates a d (hi a) (hl d) (force3 bad)]
    exact onlyOne hf ha a b c d hij hik hil
  · have hn : cost t i j k l = 0 := by simp [cost,Block.δ,a]
    rcases active with e|e|e|e
    · exact a e
    · linarith only [H,hj',hk',hl',hn,h₂,h₃,j.dp e]
    · linarith only [H,hj',hk',hl',hn,h₁,h₃,k.dp e]
    · linarith only [H,hj',hk',hl',hn,h₁,h₂,l.dp e]


lemma pivot (hr : Rounded t i j k l) (hij : i.x < j.x) (hjk : j.x < k.x) (hkl : k.x < l.x)
    (ht : t ≤ i.M ∨ t ≤ j.M ∨ t ≤ k.M ∨ t ≤ l.M) :
    ∃ X : ℕ, (t ≤ i.M → i.x ≤ X) ∧ (t ≤ j.M → j.x ≤ X) ∧
      (t ≤ k.M → k.x ≤ X) ∧ (t ≤ l.M → l.x ≤ X) ∧
      (X ≤ i.U ∨ X ≤ j.U ∨ X ≤ k.U ∨ X ≤ l.U) := by
  obtain ⟨X,hx,hx3,hit,hi,hj,hk,hl⟩ :
      ∃ X : ℕ, X.Prime ∧ 3 ≤ X ∧
      ((X=i.x ∧ t ≤ i.M) ∨ (X=j.x ∧ t ≤ j.M) ∨ (X=k.x ∧ t ≤ k.M) ∨ (X=l.x ∧ t ≤ l.M)) ∧
      (t ≤ i.M → i.x ≤ X) ∧ (t ≤ j.M → j.x ≤ X) ∧
      (t ≤ k.M → k.x ≤ X) ∧ (t ≤ l.M → l.x ≤ X) := by
    by_cases h : t ≤ l.M
    · exact ⟨l.x,l.prime,l.large,by omega,by omega,by omega,by omega,by omega⟩
    by_cases g : t ≤ k.M
    · exact ⟨k.x,k.prime,k.large,by omega,by omega,by omega,by omega,by omega⟩
    by_cases f : t ≤ j.M
    · exact ⟨j.x,j.prime,j.large,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨i.x,i.prime,i.large,by omega,by omega,by omega,by omega,by omega⟩
  have div (F : Block → ℕ) (h : ∀ s, t ≤ s.M → s.x ∣ F s) :
      X ∣ F i*F j*F k*F l := by
    simp only [hx.dvd_mul]
    rcases hit with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
    · exact Or.inl (Or.inl (Or.inl (h i e)))
    · exact Or.inl (Or.inl (Or.inr (h j e)))
    · exact Or.inl (Or.inr (h k e))
    · exact Or.inr (h l e)
  have hc := div (fun s => s.C t) (fun s hs => by
    rw [Block.C,if_pos hs]; exact dvd_mul_right _ _)
  have he := div (fun s => s.E t) (fun s hs => by
    rw [Block.E,if_pos hs]; exact dvd_mul_right _ _)
  have hd : X ∣ 2*(i.D t*j.D t*k.D t*l.D t) := hr ▸ dvd_add hc he
  refine ⟨X,hi,hj,hk,hl,?_⟩
  simp only [hx.dvd_mul] at hd
  have bound (s : Block) (h : s.x = X → t ≤ s.M) (h' : t ≤ s.M → s.x ≤ X)
      (hd : X ∣ s.D t) : X ≤ s.U :=
    Nat.le_of_dvd (show 0<s.U by have := s.hu; omega) (Block.primeD hx h h' hd)
  rcases hd with hd|(((hd|hd)|hd)|hd)
  · have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  · exact Or.inl (bound i (by omega) hi hd)
  · exact Or.inr (Or.inl (bound j (by omega) hj hd))
  · exact Or.inr (Or.inr (Or.inl (bound k (by omega) hk hd)))
  · exact Or.inr (Or.inr (Or.inr (bound l (by omega) hl hd)))

lemma height (he : Exact i j k l) (hij : i.x < j.x) (hjk : j.x < k.x) (hkl : k.x < l.x)
    (hs : t ≤ i.M ∨ t ≤ j.M ∨ t ≤ k.M ∨ t ≤ l.M) :
    t ≤ 4*(i.Q t*j.Q t*k.Q t*l.Q t) := by
  by_contra! h
  have hf := he.full
  have hr := hf.rounded h
  have ha := hr.approx
  obtain ⟨X,hi,hj,hk,hl,hu⟩ := pivot hr hij hjk hkl hs
  rcases hu with hu|hu|hu|hu
  · exact impossible hf ha (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hs
  · apply impossible (t := t) (i := j) (j := i) (k := k) (l := l)
    · simpa only [Full,mul_comm j.α i.α,mul_comm j.β i.β] using hf
    · simpa only [Approx,mul_comm (j.a t) (i.a t),mul_comm (j.b t) (i.b t)] using ha
    all_goals omega
  · apply impossible (t := t) (i := k) (j := i) (k := j) (l := l)
    · simpa only [Full,mul_assoc,mul_comm,mul_left_comm] using hf
    · simpa only [Approx,mul_assoc,mul_comm,mul_left_comm] using ha
    all_goals omega
  · apply impossible (t := t) (i := l) (j := i) (k := j) (l := k)
    · simpa only [Full,mul_assoc,mul_comm,mul_left_comm] using hf
    · simpa only [Approx,mul_assoc,mul_comm,mul_left_comm] using ha
    all_goals omega

end A245212Scale

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a p q r k e f g ha hp hq hr h₀ h₁ h₂ h₃ hk he hf hg
  dsimp only
  intro eq t ht
  exact A245212Scale.height
    (i := ⟨a,k,ha,h₀,hk⟩) (j := ⟨p,e,hp,by omega,he⟩)
    (k := ⟨q,f,hq,by omega,hf⟩) (l := ⟨r,g,hr,by omega,hg⟩) eq h₁ h₂ h₃ ht
