import OMAReductions.R_mo_446704_R1_H2_R1_H2_R1

/-!
The rational-ray case of MO 446704 from the reduction by czm111111. Clear denominators simultaneously
in the parameters and their reciprocals. Absolute doubled areas on a
positive integer hyperbola then inject into the complex value set.
-/

namespace OMA.R_mo_446704_R1_H2_R1_H2_R1_H1_R1

open Finset

private lemma clear (S : Finset ℚ) :
    ∃ D : ℤ, 0 < D ∧ ∀ t ∈ S, ∃ n : ℤ, (n : ℚ) = D * t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨D,hD,h⟩ := ih
    have hd := x.den_pos
    refine ⟨D * x.den,by positivity,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · refine ⟨D * t.num,?_⟩
      have e : (t.num : ℚ) = t * t.den :=
        (div_eq_iff (by positivity : (t.den : ℚ) ≠ 0)).mp t.num_div_den
      push_cast
      rw [e]
      ring
    · obtain ⟨n,hn⟩ := h t ht
      refine ⟨n * x.den,?_⟩
      push_cast
      rw [hn]
      ring

private lemma ray (A : Finset ℂ) (ha : ∀ a ∈ A, a ≠ 0)
    (v : ℂ) (hv : v ≠ 0) (h : ∀ a ∈ A, ∃ q : ℚ, a = v * (q : ℂ)) :
    ∃ (B : Finset ℂ) (w : ℂ) (r : ℂ → ℚ), B ⊆ A ∧ A.card ≤ 2 * B.card ∧
      w ≠ 0 ∧ ∀ a ∈ B, 0 < r a ∧ a = w * (r a : ℂ) := by
  classical
  choose! q hq using h
  have count := card_filter_add_card_filter_not (s := A) (fun a => 0 < q a)
  by_cases big : A.card ≤ 2 * (A.filter fun a => 0 < q a).card
  · refine ⟨_,v,q,filter_subset _ A,big,hv,?_⟩
    intro a ha'
    exact ⟨(mem_filter.mp ha').2,hq a (mem_filter.mp ha').1⟩
  · refine ⟨A.filter fun a => ¬0 < q a,-v,fun a => -q a,filter_subset _ A,
        by omega,neg_ne_zero.mpr hv,?_⟩
    intro a ha'
    obtain ⟨hA,hq'⟩ := mem_filter.mp ha'
    have hne : q a ≠ 0 := by
      intro hz
      exact ha a hA (by rw [hq a hA,hz]; simp)
    exact ⟨neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hq') hne),
      by rw [Rat.cast_neg,neg_mul_neg]; exact hq a hA⟩

private lemma liftRay (A : Finset ℂ) (ha : ∀ a ∈ A, a ≠ 0)
    (v : ℂ) (hv : v ≠ 0) (h : ∀ a ∈ A, ∃ q : ℚ, a = v * (q : ℂ)) :
    ∃ (P : Finset (ℤ × ℤ)) (N : ℤ) (u : ℂ),
      A.card ≤ 2 * P.card ∧ 0 < N ∧ u ≠ 0 ∧
      ∀ p ∈ P, 0 < p.1 ∧ p.1 * p.2 = N ∧ u * (p.1 : ℂ) ∈ A := by
  classical
  obtain ⟨B,w,r,sub,large,hw,hr⟩ := ray A ha v hv h
  obtain ⟨D,hD,hc⟩ := clear (B.image r ∪ B.image fun a => (r a)⁻¹)
  choose! f hf using hc
  let g (a : ℂ) := (f (r a), f ((r a)⁻¹))
  have ex (a) (hb : a ∈ B) : ((g a).1 : ℚ) = D * r a :=
    hf _ (mem_union_left _ (mem_image_of_mem r hb))
  have eq (a) (hb : a ∈ B) : w / D * ((g a).1 : ℂ) = a := by
    have e := congrArg (fun t : ℚ => (t : ℂ)) (ex a hb)
    push_cast at e
    rw [e,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hD.ne' : (D : ℂ) ≠ 0)]
    exact (hr a hb).2.symm
  have inj : Set.InjOn g ↑B := by
    intro a ha' b hb hab
    exact (eq a ha').symm.trans (by rw [hab,eq b hb])
  refine ⟨B.image g,D^2,w/D,by rw [card_image_of_injOn inj]; exact large,by positivity,
    div_ne_zero hw (by exact_mod_cast hD.ne'),?_⟩
  intro p hp
  obtain ⟨a,hb,rfl⟩ := mem_image.mp hp
  have pos := (hr a hb).1
  have ey : ((g a).2 : ℚ) = D * (r a)⁻¹ :=
    hf _ (mem_union_right _ (mem_image_of_mem (fun t => (r t)⁻¹) hb))
  refine ⟨?_,?_,by rw [eq a hb]; exact sub hb⟩
  · have : (0 : ℚ) < (g a).1 := by rw [ex a hb]; positivity
    exact_mod_cast this
  · have : ((g a).1 : ℚ) * (g a).2 = (D : ℚ)^2 := by
      rw [ex a hb,ey]
      field_simp
    exact_mod_cast this

private lemma finiteValues (A : Finset ℂ) :
    ({q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2}).Finite := by
  let f (p : ℂ × ℂ × ℂ) :=
    ((p.1-p.2.1)*(p.2.1-p.2.2)*(p.2.2-p.1)/(p.1*p.2.1*p.2.2))^2
  apply (A.finite_toSet.prod (A.finite_toSet.prod A.finite_toSet) |>.image f).subset
  rintro _ ⟨a,ha,b,hb,d,hd,_,_,_,rfl⟩
  exact ⟨(a,b,d),⟨ha,hb,hd⟩,rfl⟩

/-- On xy = N, the signed determinant is N times the unsquared value. -/
private lemma identity (x y z a b d N u : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hn : N ≠ 0) (hu : u ≠ 0) (ha : x*a = N) (hb : y*b = N) (hd : z*d = N) :
    ((y-x)*(d-a) - (z-x)*(b-a))/N =
      (u*x-u*y)*(u*y-u*z)*(u*z-u*x)/(u*x*(u*y)*(u*z)) := by
  rw [show a = N/x from (eq_div_iff hx).mpr ((mul_comm a x).trans ha),
      show b = N/y from (eq_div_iff hy).mpr ((mul_comm b y).trans hb),
      show d = N/z from (eq_div_iff hz).mpr ((mul_comm d z).trans hd)]
  field_simp
  ring

/-- Squaring loses no information once we count absolute determinants. -/
private lemma transfer (P : Finset (ℤ × ℤ)) (A : Finset ℂ)
    (N : ℤ) (u : ℂ) (hn : 0 < N) (hu : u ≠ 0)
    (h : ∀ p ∈ P, 0 < p.1 ∧ p.1 * p.2 = N ∧ u * (p.1 : ℂ) ∈ A) :
    ({k : ℤ | ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        k = |(b.1-a.1)*(d.2-a.2) - (d.1-a.1)*(b.2-a.2)|}).ncard ≤
    ({q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2}).ncard := by
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nz (p) (hp : p ∈ P) : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (h p hp).1.ne'
  have eq (p) (hp : p ∈ P) : (p.1 : ℂ) * p.2 = N := by exact_mod_cast (h p hp).2.1
  have ne (p q) (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
      u * (p.1 : ℂ) ≠ u * (q.1 : ℂ) := by
    intro he
    have e : p.1 = q.1 := by exact_mod_cast mul_left_cancel₀ hu he
    apply hne
    refine Prod.ext e (mul_left_cancel₀ (h p hp).1.ne' ?_)
    rw [(h p hp).2.1,e,(h q hq).2.1]
  apply Set.ncard_le_ncard_of_injOn (fun k : ℤ => ((k : ℂ) / N)^2) _ _ (finiteValues A)
  · rintro _ ⟨a,ha,b,hb,d,hd,hab,had,hbd,rfl⟩
    refine ⟨_,(h a ha).2.2,_,(h b hb).2.2,_,(h d hd).2.2,
      ne a b ha hb hab,ne a d ha hd had,ne b d hb hd hbd,?_⟩
    rw [← identity _ _ _ _ _ _ _ _ (nz a ha) (nz b hb) (nz d hd) hn' hu
      (eq a ha) (eq b hb) (eq d hd),div_pow,div_pow,← Int.cast_pow,sq_abs]
    push_cast
    rfl
  · intro j hj k hk he
    have hj' : 0 ≤ j := by
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := hj
      exact abs_nonneg _
    have hk' : 0 ≤ k := by
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := hk
      exact abs_nonneg _
    dsimp only at he
    rw [div_pow,div_pow] at he
    have e : j^2 = k^2 := by exact_mod_cast (div_left_inj' (pow_ne_zero 2 hn')).mp he
    exact (sq_eq_sq₀ hj' hk').mp e

/-- A positive arc in one dyadic interval. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℤ × ℤ)) (N : ℤ), 3 ≤ P.card → 0 < N →
    (∀ p ∈ P, 0 < p.1 ∧ p.1 * p.2 = N) →
    (∃ t : ℤ, 0 < t ∧ ∀ p ∈ P, t ≤ p.1 ∧ p.1 ≤ 2*t) →
    c * (P.card : ℝ)^2 ≤
      ({k : ℤ | ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        k = |(b.1-a.1)*(d.2-a.2) - (d.1-a.1)*(b.2-a.2)|}).ncard

/-- No dyadic interval captures even half the points. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℤ × ℤ)) (N : ℤ), 5 ≤ P.card → 0 < N →
    (∀ p ∈ P, 0 < p.1 ∧ p.1 * p.2 = N) →
    (∀ t : ℤ, 0 < t → 2 * (P.filter fun p => t ≤ p.1 ∧ p.1 ≤ 2*t).card < P.card) →
    c * (P.card : ℝ)^2 ≤
      ({k : ℤ | ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        k = |(b.1-a.1)*(d.2-a.2) - (d.1-a.1)*(b.2-a.2)|}).ncard

theorem main : H1 → H2 → OMA.R_mo_446704_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨c,hc,arc⟩ ⟨d,hd,spread⟩
  refine ⟨min (1/64) (min (c/16) (d/4)),by positivity,?_⟩
  intro A hA ha line
  -- From nine points the two successive halvings still leave a triple.
  by_cases small : A.card ≤ 8
  · obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hA
    have pos := (Set.ncard_pos (finiteValues A)).mpr
      ⟨_,x,hx,y,hy,z,hz,hxy,hxz,hyz,rfl⟩
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (le_trans (b := (1 : ℝ)) ?_ ?_)
    · have h : (A.card : ℝ)^2 ≤ 8^2 := by gcongr; exact_mod_cast small
      linarith
    · exact_mod_cast (show 1 ≤ _ from pos)
  obtain ⟨v,hv,rat⟩ := line
  obtain ⟨P,N,u,big,hn,hu,h⟩ := liftRay A (fun x hx => (ha x hx).1) v hv rat
  have curve (p) (hp : p ∈ P) := And.intro (h p hp).1 (h p hp).2.1
  by_cases cluster : ∃ t : ℤ, 0 < t ∧
      P.card ≤ 2 * (P.filter fun p => t ≤ p.1 ∧ p.1 ≤ 2*t).card
  · obtain ⟨t,ht,ht'⟩ := cluster
    let B := P.filter fun p => t ≤ p.1 ∧ p.1 ≤ 2*t
    have sub : B ⊆ P := filter_subset _ _
    change P.card ≤ 2 * B.card at ht'
    have hB := arc B N (by omega) hn (fun p hp => curve p (sub hp))
      ⟨t,ht,fun p hp => (mem_filter.mp hp).2⟩
    have count : (A.card : ℝ) ≤ 4 * B.card := by
      exact_mod_cast (show A.card ≤ 4 * B.card by omega)
    refine le_trans ?_ (hB.trans (Nat.cast_le.mpr
      (transfer B A N u hn hu (fun p hp => h p (sub hp)))))
    calc
      _ ≤ c/16 * (A.card : ℝ)^2 :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
      _ ≤ c/16 * (4 * (B.card : ℝ))^2 := by gcongr
      _ = _ := by ring
  · push Not at cluster
    have hP := spread P N (by omega) hn curve cluster
    have count : (A.card : ℝ) ≤ 2 * P.card := by exact_mod_cast big
    refine le_trans ?_ (hP.trans (Nat.cast_le.mpr (transfer P A N u hn hu h)))
    calc
      _ ≤ d/4 * (A.card : ℝ)^2 :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
      _ ≤ d/4 * (2 * (P.card : ℝ))^2 := by gcongr
      _ = _ := by ring

end OMA.R_mo_446704_R1_H2_R1_H2_R1_H1_R1
