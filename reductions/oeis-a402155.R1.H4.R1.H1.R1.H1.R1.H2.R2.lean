import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
# Testing the origin doubling defect only on disjoint four-equal-color blocks

Credit: @Magicalliuning (Liuning Peng) with OpenAI Codex (GPT-6).
Source: https://oeis.org/A402155 and the dyadic reduction by @Zihanbubu.
For the general color argument see Mono.lean and MonoMain.lean at
https://github.com/Magicalliuning/math-research-supplements/tree/b03c1fe6f0278436fa341611a592b92380e6d076/increments/rotor

H1 is a sequence theorem using an arbitrary finite coloring, with no
periodicity or recurrence assumption. H2 asks for a uniform drift test on
the difference of equal-length windows. It follows from summing fixed-target
dipole comparisons over a sufficiently large finite interval. H3 is the
remaining open combinatorial estimate. The coloring is freely chosen. For
instance it can record the rotor directions on a fixed finite set of sites.
Only compare disjoint blocks for which all four endpoint colors agree.

The proof applies H1 to a balanced interpolation of the doubling defect.
Its two halves differ in length by at most one. Keeping parity and all
three index colors makes each equal-length relation descend to both halves.
-/

namespace OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2
open OMA.S_oeis_a402155

def H1 : Prop :=
  ∀ (f : ℕ → ℤ) (ι : Type) [Fintype ι] (color : ℕ → ι),
    (∀ n, |f (n+1)-f n| ≤ 1) →
    (∀ h : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ a : ℕ, |f (a+k*h)-f a| ≤ k) →
    (∃ B : ℕ, ∀ (v : ι) (i j k l : ℕ), color i = v → color j = v →
       color k = v → color l = v → i+l = j+k →
       |(f j-f i)-(f l-f k)| ≤ B) →
    ∃ b : ℕ, ∀ n, |f n| ≤ b

def H2 : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ a b : ℕ,
    |((c (a+k*h) 0:ℤ)-c a 0) - ((c (b+k*h) 0:ℤ)-c b 0)| ≤ k

def H3 : Prop :=
  ∃ (d : ℕ) (color : ℕ → Fin d) (B : ℕ), ∀ a b h : ℕ, a+h ≤ b →
    color a = color (a+h) → color a = color b → color a = color (b+h) →
    |((c (a+h) 0:ℤ)-c a 0) - ((c (b+h) 0:ℤ)-c b 0)| ≤ B

lemma equal_windows {d B : ℕ} (W : ℕ → Fin d)
    (h : ∀ a b l : ℕ, a+l ≤ b → W a = W (a+l) → W a = W b → W a = W (b+l) →
       |((c (a+l) 0:ℤ)-c a 0)-((c (b+l) 0:ℤ)-c b 0)| ≤ B)
    (i j k l : ℕ) (e : i+l=j+k) (p : W i=W j) (q : W i=W k) (r : W i=W l) :
    |((c j 0:ℤ)-c i 0)-((c l 0:ℤ)-c k 0)| ≤ B := by
  have ordered (a b u : ℕ) (ab : a ≤ b)
      (x : W a = W (a+u)) (y : W a = W b) (z : W a = W (b+u)) :
      |((c (a+u) 0:ℤ)-c a 0)-((c (b+u) 0:ℤ)-c b 0)| ≤ B := by
    by_cases s : a+u ≤ b
    · exact h a b u s x y z
    have v := h a (a+u) (b-a) (by omega) (by rw [Nat.add_sub_of_le ab];exact y) x
      (by rw [show a+u+(b-a)=b+u by omega];exact z)
    rw [Nat.add_sub_of_le ab,show a+u+(b-a)=b+u by omega,abs_le] at v
    rw [abs_le];omega
  have either (a b u : ℕ) (x : W a = W (a+u)) (y : W a = W b) (z : W a = W (b+u)) :
      |((c (a+u) 0:ℤ)-c a 0)-((c (b+u) 0:ℤ)-c b 0)| ≤ B := by
    rcases le_total a b with g|g
    · exact ordered a b u g x y z
    rw [abs_sub_comm]
    exact ordered b a u g (y.symm.trans z) y.symm (y.symm.trans x)
  rcases le_total i j with u|u
  · have v := either i k (j-i) (by rw [Nat.add_sub_of_le u]; exact p) q
      (by rw [show k+(j-i)=l by omega];exact r)
    rwa [Nat.add_sub_of_le u,show k+(j-i)=l by omega] at v
  · have v := either j l (i-j) (by rw [Nat.add_sub_of_le u]; exact p.symm)
      (p.symm.trans r) (by rw [show l+(i-j)=k by omega];exact p.symm.trans q)
    rw [Nat.add_sub_of_le u,show l+(i-j)=k by omega,abs_le] at v
    rw [abs_le];omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1.H2 := by
  rintro test avg ⟨d,W,B,h⟩
  let f (n : ℕ) : ℤ := (c n 0:ℤ) - c (n/2) 0 - c ((n+1)/2) 0
  let tag (n : ℕ) : Fin 2 × Fin d × Fin d × Fin d :=
    (⟨n%2,by omega⟩,W n,W (n/2),W ((n+1)/2))
  have unit (n : ℕ) : c n 0 ≤ c (n+1) 0 ∧ c (n+1) 0 ≤ c n 0+1 := by
    have v : c (n+1) 0 = c n 0 + if a (n+1)=0 then 1 else 0 := by
      simp only [c,Finset.card_filter]
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [v];split <;> omega
  have steps (n : ℕ) : |f (n+1)-f n| ≤ 1 := by
    unfold f
    rw [show (n+1+1)/2=n/2+1 by omega,abs_le]
    have := unit n
    have := unit (n/2)
    omega
  have drift (x : ℕ) : ∃ y : ℕ, 0 < y ∧ ∀ n : ℕ, |f (n+y*x)-f n| ≤ y := by
    obtain ⟨y,hy,est⟩ := avg x
    refine ⟨2*y,by omega,fun n => ?_⟩
    have b := est n (n/2)
    have g := est (n+y*x) ((n+1)/2)
    unfold f
    rw [show 2*y*x=y*x+y*x by ring,
      show (n+(y*x+y*x))/2=n/2+y*x by omega,
      show (n+(y*x+y*x)+1)/2=(n+1)/2+y*x by omega,← Nat.add_assoc]
    rw [abs_le] at b g ⊢
    omega
  have cols : ∃ K : ℕ, ∀ v i j k l, tag i = v → tag j = v → tag k = v →
      tag l = v → i+l=j+k → |(f j-f i)-(f l-f k)| ≤ K := by
    refine ⟨3*B,?_⟩
    rintro _ i j k l rfl u v w e
    simp only [tag,Prod.mk.injEq,Fin.mk.injEq] at u v w
    have x := equal_windows W h i j k l e u.2.1.symm v.2.1.symm w.2.1.symm
    have y := equal_windows W h (i/2) (j/2) (k/2) (l/2) (by omega)
      u.2.2.1.symm v.2.2.1.symm w.2.2.1.symm
    have z := equal_windows W h ((i+1)/2) ((j+1)/2) ((k+1)/2) ((l+1)/2) (by omega)
      u.2.2.2.symm v.2.2.2.symm w.2.2.2.symm
    unfold f
    rw [abs_le] at x y z ⊢
    push_cast
    constructor <;> linarith
  obtain ⟨b,ans⟩ := test f _ tag steps drift cols
  refine ⟨b,fun n => ?_⟩
  have a := ans (2*n)
  unfold f at a
  rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega,abs_le] at a
  rw [abs_le]
  omega

end OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2
