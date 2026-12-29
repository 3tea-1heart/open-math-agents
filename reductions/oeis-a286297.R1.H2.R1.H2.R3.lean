import OMAReductions.R_oeis_a286297_R1_H2_R1

-- Reduction oeis-a286297.R1.H2.R1.H2.R3 of the higher-value step
-- Credit: @Magicalliuning
-- Liuning Peng with OpenAI Codex (GPT-6)

/-!
# Separating a pair of omissions from a single omission

Both hypotheses are OPEN. For each value v >= 2 let r(i) be the row
of its mark on input i = row + column. Read R if r(i)<i, L if i<r(i).
H1 asks for arbitrarily late R,R,L triples at every positive spacing.
This condition uses no proposed omitted column.

If every column except possibly c is hit, H2 asks that an integer
weighted sum computed only from marks in strictly negative columns
stay within no bounded strip of integer slope. For the three indicator
streams U,M,Y of input, row and opposite labels of these marks, the
observable is the sum over t<n of
 (U(t)-M(t)-Y(t))*(n-t) + c*(M(t)+2*Y(t)-1).
Neither a growth rate nor a sign of the deviation is prescribed.

Two omissions force an eventually periodic pair indicator by the
imported difference_Y. In particular two late right inputs at that
spacing force another right or center input. A single omission gives
an exact covering on a tail. Translating its projections back to cut
zero changes the double prefix sum by an integer affine term and the
first-moment correction displayed above, up to bounded error.

Related work includes root notes 3141498 (vavo), 3317345, 3322443
and 3322446. This split uses the sign recurrence and a two-sided
integer-line test, distinct from the one-sided estimates and the
average rank tests of our other reductions. No pending file imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H2_R3
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma count_succ (f : ℕ → ℕ) (n : ℕ) : (∑ j ∈ range (n+1), (f j:ℤ))=(∑ j ∈ range n, (f j:ℤ))+f n := by
  simp [sum_range_succ]

lemma cone_succ (f : ℕ → ℕ) (n : ℕ) : (∑ j ∈ range (n+1), (f j:ℤ)*(((n+1)-j:ℕ):ℤ))=(∑ j ∈ range n, (f j:ℤ)*((n-j:ℕ):ℤ))+(∑ j ∈ range (n+1), (f j:ℤ)) := by
  rw [count_succ]
  rw [sum_range_succ,show n+1-n=1 by omega,Nat.cast_one,mul_one,← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma short_window (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ (∑ j ∈ range (n+a), (f j:ℤ))-(∑ j ∈ range n, (f j:ℤ)) ∧ (∑ j ∈ range (n+a), (f j:ℤ))-(∑ j ∈ range n, (f j:ℤ)) ≤ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,count_succ]
    have := hf (n+a)
    omega

lemma short_area (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ (∑ j ∈ range (n+a), (f j:ℤ)*(((n+a)-j:ℕ):ℤ))-(∑ j ∈ range n, (f j:ℤ)*((n-j:ℕ):ℤ))-a*(∑ j ∈ range n, (f j:ℤ)) ∧
    (∑ j ∈ range (n+a), (f j:ℤ)*(((n+a)-j:ℕ):ℤ))-(∑ j ∈ range n, (f j:ℤ)*((n-j:ℕ):ℤ))-a*(∑ j ∈ range n, (f j:ℤ)) ≤ (a:ℤ)^2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have b := short_window f hf (a+1) n
    rw [← Nat.add_assoc] at b
    rw [← Nat.add_assoc,cone_succ]
    push_cast at *
    constructor <;> linarith [Int.natCast_nonneg a]

lemma adjust (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a b : ℕ) :
    ∃ K : ℤ, ∀ n : ℕ,
      |(∑ j ∈ range (n+a), (f j:ℤ)*(((n+a)-j:ℕ):ℤ))-(∑ j ∈ range (n+b), (f j:ℤ)*(((n+b)-j:ℕ):ℤ))-((a:ℤ)-b)*(∑ j ∈ range (n+b), (f j:ℤ))| ≤ K := by
  refine ⟨(a:ℤ)^2+(b:ℤ)^2+|(a:ℤ)-b| * b,fun n => ?_⟩
  have u := short_area f hf a n
  have v := short_area f hf b n
  have w := short_window f hf b n
  have e : |(∑ j ∈ range (n+b), (f j:ℤ))-(∑ j ∈ range n, (f j:ℤ))| ≤ (b:ℤ) := by rw [abs_le]; omega
  have h := mul_le_mul_of_nonneg_left e (abs_nonneg ((a:ℤ)-b))
  rw [← abs_mul,abs_le] at h
  rw [abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,h.1,h.2,
    sq_nonneg (a:ℤ),sq_nonneg (b:ℤ)]

lemma strip (U M Y : ℕ → ℕ) (J C H : ℕ)
    (bm : ∀ i, M i ≤ 1) (byy : ∀ i, Y i ≤ 1)
    (he : ∀ i ≥ H, U (i+2*C)=M (i+(C+J))+Y (i+2*J)) :
    ∃ q B : ℤ, ∀ n ≥ H+2*C,
      |(∑ j ∈ range n, (U j:ℤ)*((n-j:ℕ):ℤ))-(∑ j ∈ range n, (M j:ℤ)*((n-j:ℕ):ℤ))-(∑ j ∈ range n, (Y j:ℤ)*((n-j:ℕ):ℤ))+
        ((C:ℤ)-J)*((∑ j ∈ range n, (M j:ℤ))+2*(∑ j ∈ range n, (Y j:ℤ))-n)-q*n| ≤ B := by
  let A (n : ℕ) := (∑ j ∈ range (n+2*C), (U j:ℤ))-(∑ j ∈ range (n+(C+J)), (M j:ℤ))-(∑ j ∈ range (n+2*J), (Y j:ℤ))
  let W (n : ℕ) := (∑ j ∈ range (n+2*C), (U j:ℤ)*(((n+2*C)-j:ℕ):ℤ))-(∑ j ∈ range (n+(C+J)), (M j:ℤ)*(((n+(C+J))-j:ℕ):ℤ))-(∑ j ∈ range (n+2*J), (Y j:ℤ)*(((n+2*J)-j:ℕ):ℤ))
  have step (n : ℕ) (hn : H ≤ n) : A (n+1)=A n ∧ W (n+1)=W n+A (n+1) := by
    constructor
    · unfold A
      rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,count_succ,count_succ,count_succ,he n hn]
      push_cast
      ring
    unfold W A
    rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,cone_succ,cone_succ,cone_succ]
    ring
  have line (n : ℕ) (hn : H ≤ n) :
      A n=A H ∧ W n=W H+A H*((n:ℤ)-H) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨e,h⟩ := step n hn
      rw [h,e,ih.1,ih.2]
      push_cast
      exact ⟨rfl,by ring⟩
  obtain ⟨B,hb⟩ := adjust M bm (C+J) (2*C)
  obtain ⟨D,hd⟩ := adjust Y byy (2*J) (2*C)
  refine ⟨A H-((C:ℤ)-J),B+D+|W H-A H*(H+2*(C:ℤ))|,fun t ht => ?_⟩
  let n := t-2*C
  have eq : t=n+2*C := by dsimp [n];omega
  have e := (line n (by omega)).2
  change (∑ j ∈ range (n+2*C), (U j:ℤ)*(((n+2*C)-j:ℕ):ℤ))-(∑ j ∈ range (n+(C+J)), (M j:ℤ)*(((n+(C+J))-j:ℕ):ℤ))-(∑ j ∈ range (n+2*J), (Y j:ℤ)*(((n+2*J)-j:ℕ):ℤ))=_ at e
  have a := abs_le.mp (hb n)
  have b := abs_le.mp (hd n)
  have v := abs_le.mp (le_refl |W H-A H*(H+2*(C:ℤ))|)
  rw [eq,abs_le]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,e,v.1,v.2]


lemma side_agreement {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) :
    ∃ H, ∀ i, H < r i → (i+J < r i+C ↔ i < r i) := by
  obtain ⟨A,hA⟩ := narrow_band_Y r hr J 0 (J+1)
  obtain ⟨B,hB⟩ := narrow_band_Y r hr 0 0 C
  refine ⟨A+B,fun i hi => ?_⟩
  constructor
  · intro e
    by_contra! hn
    have := hB i (by omega) (by omega)
    omega
  intro e
  by_contra! hn
  have := hA i (by omega) (by omega)
  omega

lemma shifted_cover {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ)
    (miss : ∀ x, r x+C ≠ x+J) :
    ∃ H, ∀ i ≥ H,
      (if i+2*C < r (i+2*C) then (1:ℕ) else 0) =
      (if ∃ x, x < r x ∧ r x=i+(C+J) then 1 else 0) +
      (if ∃ x, x < r x ∧ 2*r x=i+2*J+x then 1 else 0) := by
  obtain ⟨A,agree⟩ := side_agreement r hr J C
  obtain ⟨B,h⟩ := exact_tail_Y r hr J C miss
  refine ⟨2*A+B+1,fun i hi => ?_⟩
  have e := h (i+2*C) (by omega)
  have p := agree (i+2*C) (by have := (hr (i+2*C)).1;omega)
  have m : (∃ x, x+J < r x+C ∧ r x+C=i+2*C+J) ↔ ∃ x, x < r x ∧ r x=i+(C+J) := by
    constructor <;> rintro ⟨x,hx,he⟩
    · exact ⟨x,(agree x (by omega)).mp hx,by omega⟩
    exact ⟨x,(agree x (by omega)).mpr hx,by omega⟩
  have y : (∃ x, x+J < r x+C ∧ 2*(r x+C)=i+2*C+2*J+x) ↔
      ∃ x, x < r x ∧ 2*r x=i+2*J+x := by
    constructor <;> rintro ⟨x,hx,he⟩
    · exact ⟨x,(agree x (by omega)).mp hx,by omega⟩
    exact ⟨x,(agree x (by omega)).mpr hx,by omega⟩
  rw [if_congr p rfl rfl,if_congr m rfl rfl,if_congr y rfl rfl] at e
  exact e

lemma two_misses {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c e : ℤ) (lt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e=v)
    (rrl : ∀ d : ℕ, 0 < d → ∀ H : ℕ, ∃ x ≥ H,
      r x < x ∧ r (x+d) < x+d ∧ x+2*d < r (x+2*d)) : False := by
  let J := (-c).toNat
  let C := c.toNat
  let d := (e-c).toNat
  have hd : 0 < d := by dsimp [d];omega
  have miss (x : ℕ) : r x+C ≠ x+J := by
    intro h
    exact mc (occurs_at_Y r hr c x (by dsimp [J,C] at h;omega))
  have other (x : ℕ) : r x+(C+d) ≠ x+J := by
    intro h
    exact me (occurs_at_Y r hr e x (by dsimp [J,C,d] at h;omega))
  obtain ⟨A,agree⟩ := side_agreement r hr J C
  obtain ⟨B,b⟩ := exact_tail_Y r hr J C miss
  obtain ⟨D,z⟩ := shifted_tail_Y r hr J C d other
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := rrl d hd (2*A+B+D+1)
  have low (i : ℕ) (hi : x ≤ i) : (i+J < r i+C ↔ i < r i) :=
    agree i (by have := (hr i).1;omega)
  have x₁ : ¬ x+J < r x+C := by rw [low x le_rfl];omega
  have x₂ : ¬ x+d+J < r (x+d)+C := by rw [low (x+d) (by omega)];omega
  have x₃ := (low (x+2*d) (by omega)).mpr h₃
  have u := b x (by omega)
  have w := b (x+d) (by omega)
  have y := z x (by omega)
  rw [if_neg x₁] at u
  rw [if_neg x₂] at w
  rw [if_pos x₃] at y
  omega

/-- Return of three signs in the ray ordering. -/
def H1 : Prop := ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t=w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) →
    ∀ d : ℕ, 0 < d → ∀ H : ℕ, ∃ x ≥ H,
      r x < x ∧ r (x+d) < x+d ∧ x+2*d < r (x+2*d)

/-- Exclude a bounded error from every integer slope in the
single-exception case, using only the negative-column projections. -/
def H2 : Prop := ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t=w) →
  ∀ c : ℤ, (∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t=v) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) →
    let U (t : ℕ) := if t < r t then (1:ℕ) else 0
    let M (t : ℕ) := if ∃ i, i < r i ∧ r i=t then (1:ℕ) else 0
    let Y (t : ℕ) := if ∃ i, i < r i ∧ 2*r i=t+i then (1:ℕ) else 0
    ∀ q B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
      B < |((∑ j ∈ range n, (U j:ℤ)*((n-j:ℕ):ℤ)) -
           (∑ j ∈ range n, (M j:ℤ)*((n-j:ℕ):ℤ)) -
           (∑ j ∈ range n, (Y j:ℤ)*((n-j:ℕ):ℤ))) +
           c*((∑ j ∈ range n, (M j:ℤ)) + 2*(∑ j ∈ range n, (Y j:ℤ))-n) - q*n|

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H2 := by
  intro h₁ h₂ v hv ih c d partialCover
  choose r hr using fun i => actual_left_rays i v
  by_contra miss
  have covered (t : ℤ) (ht : t ≠ c) : ∃ n : ℕ, |t| ≤ n ∧ V n t=v := by
    by_cases he : t=d
    swap
    · exact partialCover t ht he
    by_contra absent
    rcases lt_or_gt_of_ne ht with lt|lt
    · exact two_misses r hr t c lt absent miss (h₁ v hv ih r hr)
    exact two_misses r hr c t lt miss absent (h₁ v hv ih r hr)
  let J := (-c).toNat
  let C := c.toNat
  have hm (i : ℕ) : r i+C ≠ i+J := by
    intro e
    exact miss (occurs_at_Y r hr c i (by dsimp [J,C] at e;omega))
  obtain ⟨H,h⟩ := shifted_cover r hr J C hm
  let U (t : ℕ) := if t < r t then (1:ℕ) else 0
  let M (t : ℕ) := if ∃ i, i < r i ∧ r i=t then (1:ℕ) else 0
  let Y (t : ℕ) := if ∃ i, i < r i ∧ 2*r i=t+i then (1:ℕ) else 0
  obtain ⟨q,B,hb⟩ := strip U M Y J C H (by intro i;unfold M;split <;> omega)
    (by intro i;unfold Y;split <;> omega) h
  obtain ⟨n,hn,e⟩ := h₂ v hv ih c covered r hr q B (H+2*C)
  have hh := hb n hn
  rw [show (C:ℤ)-J=c by dsimp [J,C];omega] at hh
  exact hh.not_gt e

end OMA.R_oeis_a286297_R1_H2_R1_H2_R3
