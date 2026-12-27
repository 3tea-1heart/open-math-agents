import OMAReductions.R_arxiv_2608_16086_R1

-- Reduction arxiv-2608.16086.R1.H2.R1 of step arxiv-2608.16086.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_2608_16086_R1_H2_R1

open OMA.S_arxiv_2608_16086 Finset PowerSeries

/-!
## A finite label test and a character-free recurrence

Write d = a+b. The cyclic partial sums count directed chords between
the prefix residues of a composition of d. Reversing chords explains
reflection. A nonzero translation cannot permute all a vertices since
a and d are coprime. This gives nonnegativity for every positive label.

A product of geometric series has a coefficient recurrence obtained
by formal differentiation. At degree k its newest weight occurs with
coefficient k. Thus agreement through degree floor(d/2) identifies
all the weights of a reflected periodic recurrence. The recurrence
then propagates agreement to every degree. Its weights on the sum side
may be arbitrary integers subject to the symmetry and zero residue.
No infinite products or additional bounds on the gap cone are used.

The statement and its notation come from the parent reduction by
@dynamicwebpaige and the formalization of Conjecture 1.8, (9.2) in
https://arxiv.org/abs/2608.16086.
-/

-- Prefix residues identify the vertices of the cyclic composition.
private lemma arc {a b : ℕ} (ha : 0 < a) (j : ℕ → ℕ)
    (hj : ∀ v < a, 0 < j v) (hs : (∑ v ∈ range a, j v) = a+b) :
    ∃ p : ℕ → ZMod (a+b),
      (∀ x < a, ∀ y < a, p x = p y → x = y) ∧
      ∀ x < a, ∀ s < a, p ((x+s)%a) =
        p x + ((∑ h ∈ range s, j ((x+h)%a) : ℕ) : ZMod (a+b)) := by
  let f (h : ℕ) := j (h%a)
  let P (v : ℕ) := ∑ h ∈ range v, f h
  have hP : P a = a+b := by
    refine Eq.trans (sum_congr rfl ?_) hs
    intro x hx
    exact congrArg j (Nat.mod_eq_of_lt (mem_range.mp hx))
  have hmono : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [P]
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_right (hj _ (Nat.mod_lt _ ha))
  have per (z : ℕ) : P (a+z) = (a+b)+P z := by
    rw [← hP]
    dsimp only [P]
    rw [sum_range_add]
    simp [f]
  refine ⟨fun x => (P x : ZMod (a+b)), ?_, ?_⟩
  · intro x hx y hy h
    have hx' := hmono hx
    have hy' := hmono hy
    rw [hP] at hx' hy'
    have ht := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at ht
    exact hmono.injective ht
  · intro x hx s hs'
    have h : (P ((x+s)%a) : ZMod (a+b)) = P (x+s) := by
      by_cases h0 : x+s < a
      · rw [Nat.mod_eq_of_lt h0]
      · have h1 : x+s-a < a := by omega
        rw [Nat.mod_eq_sub_mod (by omega : a ≤ x+s), Nat.mod_eq_of_lt h1]
        have he := per (x+s-a)
        rw [Nat.add_sub_of_le (by omega : a ≤ x+s)] at he
        rw [he, Nat.cast_add, ZMod.natCast_self, zero_add]
    exact h.trans (by dsimp only [P,f]; rw [sum_range_add, Nat.cast_add])

-- If every vertex had a translate by c, summing over all vertices
-- would give a*c = 0 in ZMod (a+b), contrary to coprimality.
private lemma deficient {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b)
    (p : ℕ → ZMod (a+b)) (hp : ∀ x < a, ∀ y < a, p x = p y → x = y)
    (c : ZMod (a+b)) (S : Finset (ℕ × ℕ))
    (hs : ∀ t ∈ S, 1 ≤ t.1 ∧ t.1 < a ∧ t.2 < a ∧ p ((t.2+t.1)%a) = p t.2+c) :
    S.card < a ∧ (c = 0 → S.card = 0) := by
  let L : ↥S → Fin a := fun t => ⟨t.val.2,(hs t.val t.property).2.2.1⟩
  let R : ↥S → Fin a := fun t => ⟨(t.val.2+t.val.1)%a,Nat.mod_lt _ ha⟩
  have step (t : ↥S) : p (R t) = p (L t) + c := (hs t.val t.property).2.2.2
  have both (t u : ↥S) (hl : L t = L u) (hr : R t = R u) : t = u := by
    have hv : t.val.2 = u.val.2 := congrArg Fin.val hl
    have he : (t.val.2+t.val.1)%a = (u.val.2+u.val.1)%a := congrArg Fin.val hr
    have hm := congrArg (fun n : ℕ => (n : ZMod a)) he
    simp only [ZMod.natCast_mod, Nat.cast_add, hv, add_right_inj] at hm
    have hz := congrArg ZMod.val hm
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hs _ t.property).2.1,
      Nat.mod_eq_of_lt (hs _ u.property).2.1] at hz
    exact Subtype.ext (Prod.ext hz hv)
  have il : Function.Injective L := by
    intro t u h
    apply both t u h
    apply Fin.ext
    apply hp _ (R t).isLt _ (R u).isLt
    rw [step,step,h]
  have ir : Function.Injective R := by
    intro t u h
    refine both t u ?_ h
    apply Fin.ext
    apply hp _ (L t).isLt _ (L u).isLt
    exact add_right_cancel (show p (L t) + c = p (L u) + c by rw [← step, ← step, h])
  have hz : c = 0 → S.card = 0 := by
    intro he
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    let t : ↥S := ⟨x,hx⟩
    have e := step t
    rw [he, add_zero] at e
    have e' : (x.2+x.1)%a = x.2 := hp _ (R t).isLt _ (L t).isLt e
    have e'' := congrArg (fun n : ℕ => (n : ZMod a)) e'
    rw [ZMod.natCast_mod,Nat.cast_add] at e''
    have hh : (x.1 : ZMod a) = 0 := add_left_cancel (e''.trans (add_zero _).symm)
    have room := Nat.mod_eq_of_lt (hs x hx).2.1
    have h0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    have h1 := (hs x hx).1
    omega
  refine ⟨?_,hz⟩
  have hle := Fintype.card_le_of_injective L il
  rw [Fintype.card_coe,Fintype.card_fin] at hle
  by_contra! he
  have eq : Fintype.card ↥S = Fintype.card (Fin a) := by
    rw [Fintype.card_coe,Fintype.card_fin];omega
  let l := Equiv.ofBijective L ((Fintype.bijective_iff_injective_and_card L).mpr ⟨il,eq⟩)
  let r := Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨ir,eq⟩)
  have hsum : (∑ t : ↥S, (p (L t) + c)) = ∑ t : ↥S, p (L t) := by
    simp_rw [← step]
    exact (r.sum_comp (fun v => p v.val)).trans (l.sum_comp (fun v => p v.val)).symm
  rw [sum_add_distrib, sum_const, card_univ, eq, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hu : IsUnit (a : ZMod (a+b)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_self_add_right.mpr hc)
  have h0 := hu.mul_right_eq_zero.mp (add_left_cancel (hsum.trans (add_zero _).symm))
  have := hz h0
  omega

private lemma as_chords {a b : ℕ} (j : ℕ → ℕ) (p : ℕ → ZMod (a+b))
    (step : ∀ x < a, ∀ s < a, p ((x+s)%a) =
      p x + ((∑ h ∈ range s, j ((x+h)%a) : ℕ) : ZMod (a+b))) (i : ℕ) :
    characterExponent a b j i = (a:ℤ)-1 -
      (if (i : ZMod (a+b)) = 0 then (a:ℤ)-1 else 0) -
      ((((Ico 1 a) ×ˢ range a).filter fun t =>
        p ((t.2+t.1)%a) = p t.2 + i).card:ℤ) := by
  unfold characterExponent
  dsimp only
  simp only [ZMod.natCast_eq_zero_iff]
  congr 3
  apply Finset.filter_congr
  rintro ⟨s,v⟩ h
  obtain ⟨hs,hv⟩ := mem_product.mp h
  have hstep := step v (mem_range.mp hv) s (mem_Ico.mp hs).2
  dsimp only
  rw [hstep, add_right_inj]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).symm

lemma exponent_pos {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b)
    (j : ℕ → ℕ) (hj : ∀ v < a, 0 < j v)
    (hs : (∑ v ∈ range a, j v) = a+b) (i : ℕ) :
    0 ≤ characterExponent a b j i ∧ (a+b ∣ i → characterExponent a b j i = 0) := by
  obtain ⟨p,hp,step⟩ := arc ha j hj hs
  let S := ((Ico 1 a) ×ˢ range a).filter fun t => p ((t.2+t.1)%a) = p t.2 + i
  have hr : ∀ t ∈ S, 1 ≤ t.1 ∧ t.1 < a ∧ t.2 < a ∧ p ((t.2+t.1)%a) = p t.2 + i := by
    simp [S,and_assoc]
  obtain ⟨hlt,hz⟩ := deficient ha hc p hp i S hr
  rw [as_chords j p step i, ← ZMod.natCast_eq_zero_iff]
  by_cases e : (i : ZMod (a+b)) = 0
  · rw [if_pos e,hz e];simp
  · rw [if_neg e]
    exact ⟨by change 0 ≤ (a:ℤ)-1-0-(S.card:ℤ);omega,fun h => (e h).elim⟩

private lemma reverse_chords {a b : ℕ} (p : ℕ → ZMod (a+b)) (c : ZMod (a+b)) :
    (((Ico 1 a) ×ˢ range a).filter fun t =>
      p ((t.2+t.1)%a) = p t.2 + c).card =
    (((Ico 1 a) ×ˢ range a).filter fun t =>
      p ((t.2+t.1)%a) = p t.2 + -c).card := by
  let S := fun z : ZMod (a+b) => ((Ico 1 a) ×ˢ range a).filter fun t =>
    p ((t.2+t.1)%a) = p t.2 + z
  let f := fun t : ℕ × ℕ => (a-t.1,(t.2+t.1)%a)
  have h (z) (t : ℕ × ℕ) (ht : t ∈ S z) : f t ∈ S (-z) ∧ f (f t) = t := by
    rcases t with ⟨s,v⟩
    simp only [S, mem_filter, mem_product, mem_range, mem_Ico] at ht
    obtain ⟨⟨⟨h1,h2⟩,hv⟩,he⟩ := ht
    have e : ((v+s)%a+(a-s))%a = v := by
      rw [Nat.mod_add_mod, show v+s+(a-s) = v+a by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    simp only [f,S,mem_filter,mem_product,mem_range,mem_Ico,e,Prod.mk.injEq]
    refine ⟨⟨⟨⟨by omega,by omega⟩,Nat.mod_lt _ (by omega)⟩,?_⟩,by omega, True.intro⟩
    rw [he,add_assoc,add_neg_cancel,add_zero]
  change (S c).card = (S (-c)).card
  refine card_bij (fun t _ => f t) (fun t ht => (h c t ht).1) ?_ ?_
  · intro t ht u hu he
    exact (h c t ht).2.symm.trans ((congrArg f he).trans (h c u hu).2)
  · intro t ht
    obtain ⟨hm,he⟩ := h (-c) t ht
    rw [neg_neg] at hm
    exact ⟨f t,hm,he⟩

lemma folded {a b : ℕ} (ha : 0 < a) (j : ℕ → ℕ) (hj : ∀ v < a, 0 < j v)
    (hs : (∑ v ∈ range a, j v) = a+b) (i : ℕ) :
    characterExponent a b j i =
    characterExponent a b j (min (i%(a+b)) (a+b-i%(a+b))) := by
  obtain ⟨p,_,step⟩ := arc ha j hj hs
  rw [as_chords j p step i,as_chords j p step]
  rcases le_total (i%(a+b)) (a+b-i%(a+b)) with h|h
  · rw [min_eq_left h,ZMod.natCast_mod]
  · have he : ((a+b-i%(a+b) : ℕ) : ZMod (a+b)) = -(i:ZMod (a+b)) := by
      rw [Nat.cast_sub (Nat.mod_lt _ (by omega : 0 < a+b)).le, ZMod.natCast_self,
        zero_sub,ZMod.natCast_mod]
    rw [min_eq_right h, he, reverse_chords p (i:ZMod (a+b))]
    simp only [neg_eq_zero]

private lemma geom_unit (i : ℕ) :
    geometric (i+1) * (1 - X^(i+1)) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [geometric, coeff_mk]
  by_cases h : i+1 ≤ n
  · simp only [if_pos h, Nat.dvd_sub_iff_left h (dvd_refl _), if_neg (by omega : n ≠ 0), sub_self]
  · rw [if_neg h, sub_zero]
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · simp
    · rw [if_neg (fun h' => h (Nat.le_of_dvd hp h')), if_neg (by omega : n ≠ 0)]

private lemma geom_deriv (i : ℕ) :
    derivative ℤ (geometric (i+1)) =
      geometric (i+1) * (C ((i:ℤ)+1) * (X^i * geometric (i+1))) := by
  have h := geom_unit i
  have he := congrArg (derivative ℤ) h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub,
    Derivation.map_one_eq_zero, zero_sub, derivative_pow, derivative_X, mul_one,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at he
  rw [map_add,map_natCast,map_one]
  linear_combination geometric (i+1) * he - derivative ℤ (geometric (i+1)) * h

private lemma geom_power (i m : ℕ) :
    derivative ℤ (geometric (i+1)^m) = geometric (i+1)^m *
      (C (((i:ℤ)+1)*m) * (X^i * geometric (i+1))) := by
  rw [derivative_pow, geom_deriv, map_mul, map_natCast]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

private lemma product_deriv (e : ℕ → ℕ) (k : ℕ) :
    derivative ℤ (∏ i ∈ range k, geometric (i+1)^e (i+1)) =
      (∏ i ∈ range k, geometric (i+1)^e (i+1)) *
        (∑ i ∈ range k, C (((i:ℤ)+1)*e (i+1)) * (X^i * geometric (i+1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, ih, geom_power]
    ring

private lemma geom_low (F : PowerSeries ℤ) (k i : ℕ) (hi : k ≤ i) :
    coeff k (F * geometric (i+1)) = coeff k F := by
  have h : F * geometric (i+1) - F * geometric (i+1) * X^(i+1) = F := by
    linear_combination F * geom_unit i
  have hh := congrArg (coeff k) h
  rwa [map_sub,coeff_mul_X_pow',if_neg (by omega : ¬ i+1 ≤ k),sub_zero] at hh

private lemma stable (e : ℕ → ℕ) (k n : ℕ) (hk : k ≤ n) :
    coeff k (∏ i ∈ range n, geometric (i+1)^e (i+1)) =
      coeff k (∏ i ∈ range k, geometric (i+1)^e (i+1)) := by
  have h (F : PowerSeries ℤ) (i m : ℕ) (hi : k ≤ i) :
      coeff k (F * geometric (i+1)^m) = coeff k F := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, geom_low _ _ _ hi, ih]
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [prod_range_succ,h _ _ _ hn,ih]

-- The logarithmic derivative of a truncated product determines its
-- coefficients, without any convergence argument.
private lemma euler (e : ℕ → ℕ) (k : ℕ) :
    let F := fun n => coeff n (∏ i ∈ range n, geometric (i+1)^e (i+1))
    ((k:ℤ)+1)*F (k+1) =
      ∑ i ∈ range (k+1), ((i:ℤ)+1)*e (i+1) *
        (∑ t ∈ range (k-i+1), if i+1 ∣ k-i-t then F t else 0) := by
  intro F
  let G := ∏ i ∈ range (k+1), geometric (i+1)^e (i+1)
  have he := congrArg (coeff k) (product_deriv e (k+1))
  rw [coeff_derivative, mul_comm, Finset.mul_sum, map_sum] at he
  refine he.trans (sum_congr rfl ?_)
  intro i hi
  have hi' : i ≤ k := by have := mem_range.mp hi; omega
  have h := show G * (C (((i:ℤ)+1)*e (i+1)) * (X^i * geometric (i+1))) =
      C (((i:ℤ)+1)*e (i+1)) * (X^i * (G * geometric (i+1))) by ring
  rw [h, coeff_C_mul, coeff_X_pow_mul', if_pos hi', coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => coeff u G * coeff v (geometric (i+1))) (k-i)]
  congr 1
  apply sum_congr rfl
  intro t ht
  have htk : t ≤ k+1 := by have := mem_range.mp ht;omega
  have ht' : coeff t G = F t := stable e t (k+1) htk
  rw [ht']
  simp only [geometric, coeff_mk, mul_ite, mul_one, mul_zero]

private lemma determine (d : ℕ) (hd : 0 < d) (F G E W : ℕ → ℤ)
    (hF : ∀ k : ℕ, ((k:ℤ)+1)*F (k+1) =
      ∑ i ∈ range (k+1), ((i:ℤ)+1)*E (i+1) *
        (∑ t ∈ range (k-i+1), if i+1 ∣ k-i-t then F t else 0))
    (hG : ∀ k : ℕ, ((k:ℤ)+1)*G (k+1) =
      ∑ i ∈ range (k+1), ((i:ℤ)+1)*W (i+1) *
        (∑ t ∈ range (k-i+1), if i+1 ∣ k-i-t then G t else 0))
    (hE : ∀ i, E i = E (min (i%d) (d-i%d)))
    (hW : ∀ i, W i = W (min (i%d) (d-i%d)))
    (hzero : E 0 = W 0) (hunit : G 0 = 1)
    (initial : ∀ k ≤ d/2, F k = G k) : ∀ k, F k = G k := by
  have h0 : F 0 = 1 := (initial 0 (Nat.zero_le _)).trans hunit
  have lo : ∀ n ≤ d/2, E n = W n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      cases n with
      | zero => exact hzero
      | succ k =>
        have hf := hF k
        rw [initial (k+1) hn,hG k,sum_range_succ _ k,sum_range_succ _ k] at hf
        have lower : (∑ i ∈ range k, ((i:ℤ)+1)*W (i+1) *
            (∑ t ∈ range (k-i+1), if i+1 ∣ k-i-t then G t else 0)) =
            ∑ i ∈ range k, ((i:ℤ)+1)*E (i+1) *
              (∑ t ∈ range (k-i+1), if i+1 ∣ k-i-t then F t else 0) := by
          apply sum_congr rfl
          intro i hi
          have hi' := mem_range.mp hi
          rw [ih (i+1) (by omega) (by omega)]
          congr 1
          apply sum_congr rfl
          intro t ht
          have ht' := mem_range.mp ht
          rw [initial t (by omega)]
        rw [lower] at hf
        have hdiag := add_left_cancel hf
        simp only [Nat.sub_self,zero_add,sum_range_one,dvd_zero,if_true,
          h0,hunit,mul_one] at hdiag
        exact mul_left_cancel₀ (by positivity : (k:ℤ)+1 ≠ 0) hdiag.symm
  have all : ∀ i, E i = W i := by
    intro i
    rw [hE i, hW i]
    apply lo
    have := Nat.mod_lt i hd
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact initial 0 (Nat.zero_le _)
    | succ k =>
      apply mul_left_cancel₀ (by positivity : (k:ℤ)+1 ≠ 0)
      rw [hF k,hG k]
      apply sum_congr rfl
      intro i _
      rw [all (i+1)]
      congr 1
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [ih t (by omega)]

private lemma constant (a b r : ℕ) : sumCoeff a b r 0 = 1 := by
  classical
  unfold sumCoeff
  let _ : Unique (Gap a b → Fin (0+1)) :=
    { default := fun _ => 0, uniq := fun f => by
        funext x
        apply Fin.ext
        have h := (f x).isLt
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h) }
  rw [Fintype.sum_unique]
  simp [InCone,dinv,smallestGapSum,gapMultinomial,pochhammer,invPochhammer,coeff_one]

/-- For each input find a positive label by testing just the first
floor((a+b)/2) positive degrees. -/
def H1 : Prop := ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    ∀ r : ℕ, r ≤ (a-1)*(b-1)/2 →
      ∃ j : ℕ → ℕ, (∀ v < a, 0 < j v) ∧
        (∑ v ∈ range a, j v) = a+b ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ (a+b)/2 → sumCoeff a b r k = productCoeff a b j k

/-- A Lambert series for the logarithmic derivative of the gap sum.
This is an integer recurrence with no label or positivity condition. -/
def H2 : Prop := ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    ∀ r : ℕ, r ≤ (a-1)*(b-1)/2 →
      let d := a+b
      let F := sumCoeff a b r
      ∃ E : ℕ → ℤ, E 0 = 0 ∧ (∀ i, E i = E (min (i%d) (d-i%d))) ∧
        ∀ k : ℕ, ((k:ℤ)+1)*F (k+1) =
          ∑ i ∈ range (k+1), ((i:ℤ)+1)*E (i+1) *
            (∑ t ∈ range (k-i+1), if i+1 ∣ k-i-t then F t else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2608_16086_R1.H2 := by
  intro h₁ h₂ a b ha hab hc r hr
  obtain ⟨j,hj,hs,hinit⟩ := h₁ a b ha hab hc r hr
  obtain ⟨E,hE0,hE,hF⟩ := h₂ a b ha hab hc r hr
  have ha' : 0 < a := by omega
  have hw := exponent_pos ha' hc j hj hs
  refine ⟨j,hj,hs,fun i => (hw i).1,?_⟩
  let w := fun i => (characterExponent a b j i).toNat
  have hcast (i : ℕ) : (w i : ℤ) = characterExponent a b j i :=
    Int.toNat_of_nonneg (hw i).1
  have hu : productCoeff a b j 0 = 1 := by simp [productCoeff,coeff_one]
  refine determine (a+b) (by omega) (sumCoeff a b r) (productCoeff a b j)
    E (characterExponent a b j) hF ?_ hE (folded ha' j hj hs) ?_ hu ?_
  · intro k
    have he := euler w k
    dsimp only at he
    simp_rw [hcast] at he
    exact he
  · exact hE0.trans ((hw 0).2 (dvd_zero _)).symm
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl|hp
    · exact (constant a b r).trans hu.symm
    · exact hinit k hp hk

end OMA.R_arxiv_2608_16086_R1_H2_R1
