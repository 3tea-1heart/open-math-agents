import OMAReductions.R_oeis_a000330_c2_R1

/-!
# Two generalized square pyramids suffice modulo every positive integer

Source: https://oeis.org/A000330
Credit: @retiredrats

For primes p > 3 work with f(x) = x³-x. Off the diagonal, its collisions
are on x²+xy+y²=1. Projecting through (1,0) bounds the total number of
collisions by 2p+2. Cauchy-Schwarz and oddness give a strict majority image.
Any critical preimage can be replaced by a regular one. Use the integral
polynomial P(6x) to lift and glue without denominators, including at 2 and 3.
-/

namespace LocalPyramids330

open Finset
variable {p : ℕ} [Fact p.Prime]

private def cubic (x : ZMod p) := x^3 - x

private def cone (r : ZMod p × ZMod p) : Prop :=
  r.1^2 + r.1*r.2 + r.2^2 = 1

private def slope (r : ZMod p × ZMod p) : ZMod p ⊕ Bool :=
  if r.1 = 1 then Sum.inr (decide (r.2 = 0)) else Sum.inl (r.2 / (r.1 - 1))

private lemma vertical (y : ZMod p) (hy : cone (1,y)) (hn : y ≠ 0) : y = -1 := by
  change 1^2 + 1*y + y^2 = 1 at hy
  have h : y * (y+1) = 0 := by linear_combination hy
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hn)

private lemma line (x y t : ZMod p) (h : cone (x,y)) (hx : x ≠ 1)
    (ht : y / (x-1) = t) : y = t * (x-1) ∧
      (x-1) * (1+t+t^2) + (2+t) = 0 := by
  have hy := (div_eq_iff (sub_ne_zero.mpr hx)).mp ht
  refine ⟨hy, ?_⟩
  change x^2 + x*y + y^2 = 1 at h
  rw [hy] at h
  apply (mul_eq_zero.mp (show (x-1) * ((x-1) * (1+t+t^2) + (2+t)) = 0 by
    linear_combination h)).resolve_left (sub_ne_zero.mpr hx)

private lemma slope_inj (h3 : (3 : ZMod p) ≠ 0) {r s : ZMod p × ZMod p}
    (hr : cone r) (hs : cone s) (he : slope r = slope s) : r = s := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,v⟩ := s
  by_cases hx : x = 1
  · subst x
    by_cases hu : u = 1
    · subst u
      by_cases hy : y = 0
      · simp [slope, hy] at he
        simp [hy, he]
      · have hv : v ≠ 0 := by
          intro hv
          simp [slope, hy, hv] at he
        rw [vertical y hr hy, vertical v hs hv]
    · simp [slope, hu] at he
  by_cases hu : u = 1
  · simp [slope, hu, hx] at he
  simp only [slope, hx, hu, ↓reduceIte, Sum.inl.injEq] at he
  let t := v / (u-1)
  obtain ⟨hy,hr'⟩ := line x y t hr hx he
  obtain ⟨hv,hs'⟩ := line u v t hs hu rfl
  have hc : 1+t+t^2 ≠ 0 := by
    intro h
    have ht : t = -2 := by rw [h] at hr'; linear_combination hr'
    rw [ht] at h
    apply h3
    linear_combination h
  have e : x = u := mul_right_cancel₀ hc (by linear_combination hr' - hs')
  rw [hy, hv, e]

private lemma collisions (h3 : (3 : ZMod p) ≠ 0) :
    #{r : ZMod p × ZMod p | cubic r.1 = cubic r.2} ≤ 2*p + 2 := by
  classical
  let d := Finset.univ.image (fun x : ZMod p => (x,x))
  let c := Finset.univ.filter (@cone p _)
  have hd : #d ≤ p := (card_image_le).trans (by rw [card_univ, ZMod.card])
  have hc : #c ≤ p+2 := by
    have h := card_le_card_of_injOn (s := c) (t := univ) slope
      (fun _ _ => mem_univ _) (fun _ hr _ hs => slope_inj h3 (mem_filter.mp hr).2 (mem_filter.mp hs).2)
    simpa [Fintype.card_sum, ZMod.card] using h
  have hi : ({r : ZMod p × ZMod p | cubic r.1 = cubic r.2} : Finset _) ⊆ d ∪ c := by
    rintro ⟨x,y⟩ hr
    have he := (mem_filter.mp hr).2
    change x^3 - x = y^3 - y at he
    by_cases e : x = y
    · exact mem_union_left _ (mem_image.mpr ⟨x, mem_univ _, by simp [e]⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      change x^2 + x*y + y^2 = 1
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x-y) * (x^2 + x*y + y^2 - 1) = 0 by
        linear_combination he)).resolve_left (sub_ne_zero.mpr e)
  exact (card_le_card hi).trans ((card_union_le d c).trans (by omega))

private lemma fibers {α : Type} [Fintype α] [DecidableEq α] (f : α → α) :
    (Fintype.card α)^2 ≤ #(univ.image f) * #{r : α × α | f r.1 = f r.2} := by
  let S := univ.image f
  let b := fun y => #{x : α | f x = y}
  have hb : ∑ y ∈ S, b y = Fintype.card α := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := f) (t := S)
      (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩)).symm
  let E : Finset (α × α) := {r : α × α | f r.1 = f r.2}
  have he : ∑ y ∈ S, b y ^ 2 = #E := by
    rw [card_eq_sum_card_fiberwise (s := E) (f := fun r => f r.1) (t := S)
      (fun x _ => mem_image.mpr ⟨x.1, mem_univ _, rfl⟩)]
    apply sum_congr rfl
    intro y _
    have h : {r ∈ E | f r.1 = y} = ({a : α | f a = y} : Finset α) ×ˢ ({a : α | f a = y} : Finset α) := by
      ext r
      simp [E]
      grind
    rw [h, card_product, sq]
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => 1) b
  simp only [one_mul, hb, one_pow, sum_const, smul_eq_mul, mul_one, he] at h
  exact h

private lemma majority (hp : 3 < p) (h3 : (3 : ZMod p) ≠ 0) :
    p < 2 * #(univ.image (@cubic p _)) := by
  have h := fibers (@cubic p _)
  rw [ZMod.card] at h
  have hh := h.trans (Nat.mul_le_mul_left _ (collisions h3))
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_contra! hbad
  have hle : #(univ.image (@cubic p _)) ≤ k := by omega
  have hle' := hh.trans (Nat.mul_le_mul_right _ hle)
  rw [hk] at hle'
  nlinarith

private lemma twoCubes (hp : 3 < p) (h3 : (3 : ZMod p) ≠ 0) (z : ZMod p) :
    ∃ x y : ZMod p, cubic x + cubic y = z := by
  let S := univ.image (@cubic p _)
  let T := S.image (fun w => z-w)
  have he : #T = #S := card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hm : p < 2 * #S := majority hp h3
  have h : ¬ Disjoint S T := by
    intro hd
    have ht := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint hd, he, ZMod.card] at ht
    omega
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨x,_,hx⟩ := mem_image.mp ha
  obtain ⟨b,hb,h⟩ := mem_image.mp hb
  obtain ⟨y,_,hy⟩ := mem_image.mp hb
  exact ⟨x,y,by rw [hx,hy,← h,sub_add_cancel]⟩

private def g {R : Type} [CommRing R] (x : R) := 72*x^3 + 18*x^2 + x
private def dg {R : Type} [CommRing R] (x : R) := 216*x^2 + 36*x + 1

private lemma regular (h3 : (3 : ZMod p) ≠ 0) (x : ZMod p) :
    ∃ a, cubic a = cubic x ∧ 3*a^2 - 1 ≠ 0 := by
  by_cases hx : 3*x^2 - 1 = 0
  · refine ⟨-2*x, ?_, ?_⟩
    · unfold cubic
      linear_combination -3*x * hx
    · intro h
      apply h3
      linear_combination h - 4 * hx
  · exact ⟨x,rfl,hx⟩

private lemma scale (a x : ZMod p) (ha : 12*a + 1 = x) :
    24 * g a = cubic x ∧ 2 * dg a = 3 * x^2 - 1 := by
  rw [← ha]
  unfold g dg cubic
  constructor <;> ring

private lemma small2 : ∀ t : ZMod 2, g t + g 0 = t ∧ dg t ≠ 0 := by decide

private lemma small3 : ∀ t : ZMod 3, g t + g 0 = t ∧ dg t ≠ 0 := by decide

private lemma modPrime (z : ZMod p) :
    ∃ a b : ZMod p, g a + g b = z ∧ dg a ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  by_cases hl : 3 < p
  · have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have h3 : (3 : ZMod p) ≠ 0 := by
      simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
        (Nat.not_dvd_of_pos_of_lt (by decide) hl)
    have h12 : (12 : ZMod p) ≠ 0 := by
      rw [show (12 : ZMod p) = 2*2*3 by ring]
      exact mul_ne_zero (mul_ne_zero h2 h2) h3
    have h24 : (24 : ZMod p) ≠ 0 := by
      rw [show (24 : ZMod p) = 2*12 by ring]
      exact mul_ne_zero h2 h12
    obtain ⟨x,y,e⟩ := twoCubes hl h3 (24*z)
    obtain ⟨u,hu,hn⟩ := regular h3 x
    let a := (u-1)/12
    let b := (y-1)/12
    obtain ⟨ha,hd⟩ := scale a u (by dsimp [a]; field_simp; ring)
    have hb := (scale b y (by dsimp [b]; field_simp; ring)).1
    refine ⟨a,b, mul_left_cancel₀ h24 ?_, ?_⟩
    · rw [mul_add, ha, hb, hu, e]
    · intro hx
      apply hn
      rw [← hd,hx,mul_zero]
  · have hl' := hp.two_le
    have h : p = 2 ∨ p = 3 := by omega
    rcases h with rfl | rfl
    · exact ⟨z,0,small2 z⟩
    · exact ⟨z,0,small3 z⟩

private lemma cast_g (x : ℤ) : ((g x : ℤ) : ZMod p) = g (x : ZMod p) := by
  unfold g
  push_cast
  rfl

private lemma modPower (z : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ a b : ℤ, (p:ℤ)^k ∣ z - (g a + g b) ∧ dg (a : ZMod p) ≠ 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨x,y,h,hd⟩ := modPrime (z : ZMod p)
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    refine ⟨a,b,?_,hd⟩
    rw [pow_one, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_add, cast_g, cast_g]
    exact h
  | succ k hk ih =>
    obtain ⟨a,b,he,hd⟩ := ih
    obtain ⟨q,hq⟩ := he
    obtain ⟨u,hu⟩ := ZMod.intCast_surjective ((q : ZMod p)/dg (a : ZMod p))
    have hm : (p : ℤ) ∣ q-u*dg a := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_mul, hu]
      have hd' : ((dg a : ℤ) : ZMod p) = dg (a : ZMod p) := by
        unfold dg
        push_cast
        rfl
      rw [hd', div_mul_cancel₀ _ hd]
    have hp : (p : ℤ) ∣ (p : ℤ)^k := dvd_pow_self _ (by omega)
    refine ⟨a+u*(p:ℤ)^k,b,?_,?_⟩
    · rw [pow_succ]
      have hdv : (p : ℤ) ∣ q-u*dg a - (p:ℤ)^k * (216*a*u^2 + 18*u^2 + 72*u^3*(p:ℤ)^k) :=
        dvd_sub hm (dvd_mul_of_dvd_left hp _)
      convert mul_dvd_mul_left ((p:ℤ)^k) hdv using 1 <;> try rfl
      unfold g at hq
      unfold g dg
      linear_combination hq
    · have he : ((p : ℤ) : ZMod p)^k = 0 := by
        rw [← Int.cast_pow]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp
      rw [Int.cast_add, Int.cast_mul, Int.cast_pow, he, mul_zero, add_zero]
      exact hd

private lemma glue {m n : ℕ} (co : m.Coprime n) (x y : ℤ) :
    ∃ a : ℤ, a ≡ x [ZMOD (m : ℤ)] ∧ a ≡ y [ZMOD (n : ℤ)] := by
  have h : IsCoprime (m : ℤ) (n : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using co)
  obtain ⟨u,v,h⟩ := h
  refine ⟨x*v*n + y*u*m, Int.modEq_iff_dvd.mpr ⟨u*(x-y), ?_⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(y-x), ?_⟩⟩
  · linear_combination -x * h
  · linear_combination -y * h

private lemma congr_g {m x y : ℤ} (h : x ≡ y [ZMOD m]) : g x ≡ g y [ZMOD m] :=
  (((Int.ModEq.refl 72).mul (h.pow 3)).add ((Int.ModEq.refl 18).mul (h.pow 2))).add h

private lemma allModuli (z : ℤ) (m : ℕ) :
    0 < m → ∃ a b : ℤ, g a + g b ≡ z [ZMOD (m : ℤ)] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro _
    exact ⟨0,0,Int.modEq_iff_dvd.mpr (by simp)⟩
  | prime_pow p k hp hk =>
    intro _
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,he,_⟩ := modPower (p := p) z k hk
    exact ⟨a,b,Int.modEq_iff_dvd.mpr (by rw [Nat.cast_pow]; exact he)⟩
  | coprime m n hm hn co ih jh =>
    intro _
    obtain ⟨x,y,h⟩ := ih (by omega)
    obtain ⟨u,v,j⟩ := jh (by omega)
    obtain ⟨a,ax,au⟩ := glue co x u
    obtain ⟨b,by',bv⟩ := glue co y v
    refine ⟨a,b,?_⟩
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using co :
      (m : ℤ).natAbs.Coprime (n : ℤ).natAbs)]
    exact ⟨((congr_g ax).add (congr_g by')).trans h,
      ((congr_g au).add (congr_g bv)).trans j⟩

end LocalPyramids330

open LocalPyramids330 OMA.S_oeis_a000330_c2 OMA.R_oeis_a000330_c2_R1

theorem OMA.solution : OMA.R_oeis_a000330_c2_R1.H1 := by
  intro m hm z
  obtain ⟨a,b,h⟩ := allModuli z m hm
  have he (x : ℤ) : squarePyramidal (6*x) = g x := by
    unfold g
    linarith only [six (6*x)]
  exact ⟨6*a, 6*b, by rw [he, he]; exact h⟩
