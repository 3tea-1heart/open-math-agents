import OMAReductions.R_mo_395188_R1_H1_R1
import Mathlib

-- Reduction mo-395188.R1.H1.R1.H1.R1 of step mo-395188.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_395188_R1_H1_R1_H1_R1

open OMA.S_mo_395188
open MvPolynomial

/-!
Short intervals and a denominator criterion for the iterated rational problem.

The arithmetic inputs below are specializations of ingredients in Bhargava
and Burungale, A Diophantine definition of Z in Q, arXiv 2611.16130v2.
We use their split sextic and the method of Sections 2 and 6. We prove
the valuation obstruction and the short interval argument here.

Here the indices of pairs of consecutive triangular numbers need only
realize every difference at arbitrarily large offsets. A signed sum of
four outputs gives the desired arbitrary integer. No integer variable
is needed in the polynomial equations.

The rational certificates need not themselves consist of natural numbers.
Signed numerators share a denominator equal to one plus an extra variable.
The first iterate makes that variable nonnegative, so all later iterates
test the intended rational equations. This gives the bound already from
the second application onwards, with stride one.
-/

private lemma scale_poly {I J : Type} (P : MvPolynomial I ℤ)
    (X' : I → MvPolynomial J ℤ) (D : MvPolynomial J ℤ) :
    ∃ (Q : MvPolynomial J ℤ) (e : ℕ), ∀ a : J → ℚ,
      eval₂ (Int.castRingHom ℚ) a D ≠ 0 →
      eval₂ (Int.castRingHom ℚ) a Q =
        eval₂ (Int.castRingHom ℚ)
          (fun i => eval₂ (Int.castRingHom ℚ) a (X' i) / eval₂ (Int.castRingHom ℚ) a D) P *
          eval₂ (Int.castRingHom ℚ) a D ^ e := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, 0, ?_⟩
    intro a ha
    rw [eval₂_C, eval₂_C, pow_zero, mul_one]
  | add P R hP hR =>
    obtain ⟨Q, e, hQ⟩ := hP
    obtain ⟨S, f, hS⟩ := hR
    refine ⟨Q * D^f + S * D^e, e+f, ?_⟩
    intro a ha
    rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow,
        hQ a ha, hS a ha, eval₂_add, pow_add]
    ring
  | mul_X P i hP =>
    obtain ⟨Q, e, hQ⟩ := hP
    refine ⟨Q * X' i, e+1, ?_⟩
    intro a ha
    rw [eval₂_mul, eval₂_mul, eval₂_X, hQ a ha, pow_succ]
    field_simp

private lemma signed_scale {k : ℕ} (u : Fin k → ℚ) :
    ∃ y : Fin (2*k+1) → ℕ, ∀ i : Fin k,
      ((y (finProdFinEquiv ((0:Fin 2), i)).succ : ℚ) -
        (y (finProdFinEquiv ((1:Fin 2), i)).succ : ℚ)) / (y 0 + 1 : ℚ) = u i := by
  let D := ∏ i, (u i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (u i).den_pos)
  have h (i : Fin k) : ∃ a : ℤ, (a : ℚ) = D * u i := by
    obtain ⟨m, hm⟩ : (u i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (u j).den) (Finset.mem_univ i)
    refine ⟨m * (u i).num, ?_⟩
    rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    ring
  choose a ha using h
  let pair : Fin 2 × Fin k → ℕ :=
    fun p => if p.1 = 0 then (a p.2).toNat else (-(a p.2)).toNat
  refine ⟨Fin.cases (D-1) (fun j => pair (finProdFinEquiv.symm j)), ?_⟩
  intro i
  simp only [Fin.cases_succ, Equiv.symm_apply_apply, Fin.cases_zero]
  have e : ((a i).toNat : ℚ) - ((-(a i)).toNat : ℚ) = (a i : ℚ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg (a i)
  have f : ((D-1:ℕ) : ℚ) + 1 = D := by exact_mod_cast Nat.sub_add_cancel hD
  change ((a i).toNat - ((-(a i)).toNat : ℚ)) / (((D-1:ℕ) : ℚ) + 1) = u i
  rw [e, f, ha, mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne')]

private lemma eval_of_values {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ)
    {x : ℚ} {y : Fin k → ℚ} (a : Option (Fin k) → ℚ)
    (hx : a none = x) (hy : ∀ i, a (some i) = y i) :
    evalAt P x y = eval₂ (Int.castRingHom ℚ) a P := by
  unfold evalAt
  congr 1
  funext i
  cases i with
  | none => exact hx.symm
  | some i => exact (hy i).symm

private lemma scaled_equation {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) :
    ∃ Q : MvPolynomial (Option (Fin (2*k+1))) ℤ, ∀ (x : ℚ) (y : Fin (2*k+1) → ℚ),
      0 ≤ y 0 →
      ∃ a : ℚ, 0 < a ∧ evalAt Q x y = evalAt P x
        (fun i => (y (finProdFinEquiv ((0:Fin 2), i)).succ -
                   y (finProdFinEquiv ((1:Fin 2), i)).succ) / (y 0+1)) * a := by
  let D : MvPolynomial (Option (Fin (2*k+1))) ℤ := X (some 0) + 1
  let F : Option (Fin k) → MvPolynomial (Option (Fin (2*k+1))) ℤ
    | none => X none * D
    | some i => X (some (finProdFinEquiv ((0:Fin 2), i)).succ) -
                X (some (finProdFinEquiv ((1:Fin 2), i)).succ)
  obtain ⟨Q,e,h⟩ := scale_poly P F D
  refine ⟨Q, ?_⟩
  intro x y hy
  let a : Option (Fin (2*k+1)) → ℚ := fun
    | none => x
    | some i => y i
  have d : eval₂ (Int.castRingHom ℚ) a D = y 0 + 1 := by
    unfold D
    rw [eval₂_add, eval₂_X, eval₂_one]
  have hp : 0 < y 0 + 1 := by linarith
  have he := h a (by rw [d]; exact hp.ne')
  let b : Option (Fin k) → ℚ := fun
    | none => x
    | some i => (y (finProdFinEquiv ((0:Fin 2), i)).succ -
                  y (finProdFinEquiv ((1:Fin 2), i)).succ) / (y 0+1)
  have hb : (fun i => eval₂ (Int.castRingHom ℚ) a (F i) /
      eval₂ (Int.castRingHom ℚ) a D) = b := by
    funext i
    cases i with
    | none =>
      change eval₂ (Int.castRingHom ℚ) a (X none * D) / _ = x
      rw [eval₂_mul, eval₂_X, d, mul_div_cancel_right₀ _ hp.ne']
    | some i =>
      simp only [F, eval₂_sub, eval₂_X, d]
      rfl
  rw [hb, d] at he
  refine ⟨(y 0+1)^e, pow_pos hp e, ?_⟩
  rw [eval_of_values Q a rfl (fun _ => rfl), eval_of_values P b rfl (fun _ => rfl)]
  exact he

private lemma from_rational_system {k m p : ℕ}
    (Q : Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (R : Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (cover : ∀ z : ℕ, ∃ u : Fin k → ℚ,
      (∀ i, evalAt (Q i) (z : ℚ) u = 0) ∧ (∀ i, 0 ≤ evalAt (R i) (z : ℚ) u))
    (sound : ∀ (x : ℚ) (u : Fin k → ℚ), 0 < x →
      (∀ i, evalAt (Q i) x u = 0) → (∀ i, 0 ≤ evalAt (R i) x u) →
      ∃ z : ℤ, (z : ℚ) = x) : OMA.R_mo_395188_R1_H1_R1.H1 := by
  choose Q' hQ using fun i => scaled_equation (Q i)
  choose R' hR using fun i => scaled_equation (R i)
  refine ⟨2*k+1, 1, m, p, 1, 0, fun _ => Q', fun _ => R', by omega, by decide, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hq, hr⟩ := cover z.toNat
    have zq : (z.toNat : ℚ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [zq] at hq hr
    obtain ⟨y, hy⟩ := signed_scale u
    refine ⟨y, 0, ?_, ?_⟩
    · intro i
      obtain ⟨a,_,ha⟩ := hQ i z (fun j => (y j : ℚ)) (by positivity)
      rw [ha, funext hy, hq, zero_mul]
    · intro i
      obtain ⟨a,hpos,ha⟩ := hR i z (fun j => (y j : ℚ)) (by positivity)
      rw [ha, funext hy]
      exact mul_nonneg (hr i) hpos.le
  · intro d
    refine ⟨1, ?_⟩
    intro n hn x hx hne
    rw [one_mul, Function.iterate_succ_apply'] at hx
    rcases hx with ⟨z,_,_,hz⟩ | ⟨hx,y,hy,_,hq,hr⟩
    · exact (hne z hz).elim
    have h0 := hy 0
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Function.iterate_succ_apply'] at h0
    have hpos : 0 ≤ y 0 := by
      rcases h0 with ⟨v,hv,_,hv'⟩ | ⟨hv,_⟩
      · rw [← hv']
        exact_mod_cast hv
      · simpa using hv.le
    let u := fun i : Fin k => (y (finProdFinEquiv ((0:Fin 2), i)).succ -
      y (finProdFinEquiv ((1:Fin 2), i)).succ) / (y 0+1)
    apply False.elim
    suffices ∃ z : ℤ, (z : ℚ) = x from this.elim fun z hz => hne z hz
    apply sound x u (by simpa using hx)
    · intro i
      obtain ⟨a,ha,he⟩ := hQ i x y hpos
      exact (mul_eq_zero.mp (he.symm.trans (hq i))).resolve_right ha.ne'
    · intro i
      obtain ⟨a,ha,he⟩ := hR i x y hpos
      exact (mul_nonneg_iff_of_pos_right ha).mp ((hr i).trans_eq he)

-- Write T(i) for i choose 2. Four values suffice to recover an arbitrary n.
-- T(B+n+1) - T(B+n) - T(B+1) + T(B) = n, even if B is very large.
private lemma four_blocks {k m p : ℕ}
    (Q : Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (R : Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (cover : ∀ n : ℕ, ∃ B : ℕ, ∀ z ∈ ({B+n+1,B+n,B+1,B} : Finset ℕ),
      ∃ u : Fin k → ℚ,
      (∀ i, evalAt (Q i) ((z.choose 2):ℚ) u = 0) ∧ (∀ i, 0 ≤ evalAt (R i) ((z.choose 2):ℚ) u))
    (sound : ∀ (x : ℚ) (u : Fin k → ℚ), 0 ≤ x →
      (∀ i, evalAt (Q i) x u = 0) → (∀ i, 0 ≤ evalAt (R i) x u) →
      ∃ z : ℤ, (z : ℚ) = x) : OMA.R_mo_395188_R1_H1_R1.H1 := by
  let N := Fintype.card (Fin 4 × Option (Fin k))
  let e : (Fin 4 × Option (Fin k)) ≃ Fin N := Fintype.equivFin _
  let f := Fintype.equivFin (Option (Fin 4 × Fin m))
  let g := Fintype.equivFin (Fin 4 × Option (Fin p))
  let J (i : Fin 4) (j : Option (Fin k)) := some (e (i,j))
  let A (i : Fin 4) : MvPolynomial (Option (Fin N)) ℤ := X (J i none)
  let F : Option (Fin 4 × Fin m) → MvPolynomial (Option (Fin N)) ℤ
    | none => (A 0 - A 1 - A 2 + A 3) - X none
    | some (i,j) => rename (J i) (Q j)
  let G : Fin 4 × Option (Fin p) → MvPolynomial (Option (Fin N)) ℤ
    | (i, none) => A i
    | (i, some j) => rename (J i) (R j)
  let S (y : Fin N → ℚ) (i : Fin 4) := y (e (i,none))
  let W (y : Fin N → ℚ) (i : Fin 4) (j : Fin k) := y (e (i,some j))
  have block (x : ℚ) (y : Fin N → ℚ) (i : Fin 4) (P : MvPolynomial (Option (Fin k)) ℤ) :
      evalAt (rename (J i) P) x y = evalAt P (S y i) (W y i) := by
    unfold evalAt
    rw [eval₂_rename]
    congr 1
    funext j
    cases j <;> rfl
  have eq (x : ℚ) (y : Fin N → ℚ) :
      (∀ l, evalAt ((F ∘ f.symm) l) x y = 0) ↔
        S y 0 - S y 1 - S y 2 + S y 3 = x ∧ ∀ i j, evalAt (Q j) (S y i) (W y i) = 0 := by
    have top : evalAt (F none) x y = (S y 0 - S y 1 - S y 2 + S y 3) - x := by
      change evalAt ((A 0 - A 1 - A 2 + A 3) - X none) x y = _
      unfold evalAt
      simp only [eval₂_sub,eval₂_add,A,eval₂_X,J,S]
    constructor
    · intro h
      have hs := h (f none)
      rw [Function.comp_apply, Equiv.symm_apply_apply, top] at hs
      refine ⟨sub_eq_zero.mp hs, fun i j => ?_⟩
      have hq := h (f (some (i,j)))
      rw [Function.comp_apply, Equiv.symm_apply_apply] at hq
      exact (block x y i (Q j)).symm.trans hq
    · rintro ⟨hs,hq⟩ l
      rw [Function.comp_apply]
      cases f.symm l with
      | none => rw [top,hs,sub_self]
      | some ij => exact (block x y ij.1 (Q ij.2)).trans (hq _ _)
  have ineq (x : ℚ) (y : Fin N → ℚ) :
      (∀ l, 0 ≤ evalAt ((G ∘ g.symm) l) x y) ↔
        ∀ i, 0 ≤ S y i ∧ ∀ j, 0 ≤ evalAt (R j) (S y i) (W y i) := by
    have front (i : Fin 4) : evalAt (G (i,none)) x y = S y i := by
      change evalAt (X (J i none)) x y = _
      unfold evalAt
      rw [eval₂_X]
    constructor
    · intro h i
      have hs := h (g (i,none))
      rw [Function.comp_apply, Equiv.symm_apply_apply, front] at hs
      refine ⟨hs, fun j => ?_⟩
      have hr := h (g (i,some j))
      rw [Function.comp_apply, Equiv.symm_apply_apply] at hr
      exact hr.trans_eq (block x y i (R j))
    · intro h l
      rw [Function.comp_apply]
      obtain ⟨i,_ | j⟩ := g.symm l
      · rw [front]
        exact (h i).1
      · exact ((h i).2 j).trans_eq (block x y i (R j)).symm
  apply from_rational_system (F ∘ f.symm) (G ∘ g.symm)
  · intro n
    obtain ⟨B,hB⟩ := cover n
    let z : Fin 4 → ℕ := ![B+n+1,B+n,B+1,B]
    have hz (i : Fin 4) : z i ∈ ({B+n+1,B+n,B+1,B} : Finset ℕ) := by
      fin_cases i <;> simp [z]
    choose v hv hw using fun i => hB (z i) (hz i)
    let y : Fin N → ℚ := fun l =>
      let ij := e.symm l
      Option.elim ij.2 (((z ij.1).choose 2):ℚ) (v ij.1)
    have hs (i : Fin 4) : S y i = (((z i).choose 2):ℚ) := by simp [S,y]
    have he (i : Fin 4) : W y i = v i := by funext j; simp [W,y]
    refine ⟨y, (eq n y).mpr ⟨?_, ?_⟩, (ineq n y).mpr ?_⟩
    · rw [hs, hs, hs, hs]
      change (((B+n+1).choose 2:ℕ):ℚ) - ((B+n).choose 2:ℚ) -
        ((B+1).choose 2:ℚ) + (B.choose 2:ℚ) = (n:ℚ)
      rw [Nat.choose_succ_succ (B+n) 1, Nat.choose_succ_succ B 1,
          Nat.choose_one_right,Nat.choose_one_right]
      push_cast
      ring
    · intro i
      rw [hs,he]
      exact hv i
    · intro i
      rw [hs,he]
      exact ⟨Nat.cast_nonneg _,hw i⟩
  · intro x y _ hf hg
    obtain ⟨hs,hq⟩ := (eq x y).mp hf
    have hr := (ineq x y).mp hg
    choose z hz using fun i => sound (S y i) (W y i) (hr i).1 (hq i) (hr i).2
    refine ⟨z 0 - z 1 - z 2 + z 3, ?_⟩
    simpa only [Int.cast_add,Int.cast_sub,hz] using hs

-- Valuation obstruction in Bhargava and Burungale, arXiv 2611.16130v2, Lemma 2.2.
private lemma val_diff {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : padicValRat p a ≠ padicValRat p b) :
    a - b ≠ 0 ∧ padicValRat p (a-b) = min (padicValRat p a) (padicValRat p b) := by
  have hh : a - b ≠ 0 := fun h => hne (congrArg (padicValRat p) (sub_eq_zero.mp h))
  refine ⟨hh, ?_⟩
  rw [sub_eq_add_neg] at hh ⊢
  have hv : padicValRat p a ≠ padicValRat p (-b) := by rwa [padicValRat.neg]
  rw [padicValRat.add_eq_min hh ha (neg_ne_zero.mpr hb) hv, padicValRat.neg]

private lemma fourth_factor {p : ℕ} [Fact p.Prime] {c : ℚ}
    (hc : c ≠ 0) (ho : padicValRat p c % 2 = 1) (s : ℚ) :
    s^4 - c^2 ≠ 0 ∧ padicValRat p (s^4 - c^2) % 2 = 0 := by
  by_cases hs : s = 0
  · subst s
    rw [zero_pow (by decide : 4 ≠ 0), zero_sub, padicValRat.neg, padicValRat.pow]
    exact ⟨neg_ne_zero.mpr (pow_ne_zero _ hc), by norm_num⟩
  have hne : padicValRat p (s^4) ≠ padicValRat p (c^2) := by
    rw [padicValRat.pow, padicValRat.pow]
    norm_num
    omega
  obtain ⟨hn,hv⟩ := val_diff (pow_ne_zero _ hs) (pow_ne_zero _ hc) hne
  refine ⟨hn, ?_⟩
  rw [hv, padicValRat.pow, padicValRat.pow]
  norm_num
  omega

private lemma denominator_test {p : ℕ} [Fact p.Prime] {c s t z : ℚ}
    (hc : c ≠ 0) (he : (1-c)*(s^4-c^2)*(t^4-c^2) = z^2)
    (ho : padicValRat p c % 2 = 1) : 0 ≤ padicValRat p c := by
  by_contra! hn
  obtain ⟨h1, hv⟩ := val_diff (p := p) one_ne_zero hc (by rw [padicValRat.one]; omega)
  obtain ⟨hs, es⟩ := fourth_factor hc ho s
  obtain ⟨ht, et⟩ := fourth_factor hc ho t
  have hz := congrArg (padicValRat p) he
  rw [padicValRat.mul (mul_ne_zero h1 hs) ht, padicValRat.mul h1 hs,
      hv, padicValRat.one, min_eq_right hn.le, padicValRat.pow] at hz
  norm_num at hz
  omega

private lemma prime_capture {p : ℕ} [Fact p.Prime] {g u c s t z : ℚ}
    (hu : 0 < u) (hg : 0 < g) (hc : c*g = u^2) (he : (1-c)*(s^4-c^2)*(t^4-c^2) = z^2)
    (hp : 0 < padicValRat p g) (ho : padicValRat p g % 2 = 1) :
    p ∣ u.num.natAbs := by
  have cn : c ≠ 0 := by
    intro h
    rw [h,zero_mul] at hc
    exact (pow_ne_zero 2 hu.ne') hc.symm
  have e := congrArg (padicValRat p) hc
  rw [padicValRat.mul cn hg.ne', padicValRat.pow] at e
  norm_num at e
  have hc' := denominator_test (p := p) cn he (by omega)
  have hpos : 0 < padicValRat p u := by omega
  by_contra hh
  rw [padicValRat_def] at hpos
  change 0 < (padicValNat p u.num.natAbs : ℤ) - padicValNat p u.den at hpos
  rw [padicValNat.eq_zero_of_not_dvd hh] at hpos
  omega

private lemma sextic_pos (x : ℚ) (hx : 0 ≤ x) :
    0 < ((16*x+8)^2-1)*((16*x+8)^2-9)*((16*x+8)^2-25) := by
  have h : 25 < (16*x+8)^2 := by nlinarith
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private lemma sextic_nat (n : ℕ) :
    ∃ g : ℕ, 0 < g ∧ g % 8 = 7 ∧
      (g : ℚ) = ((16*(n : ℚ)+8)^2-1)*((16*(n : ℚ)+8)^2-9)*((16*(n : ℚ)+8)^2-25) := by
  let x := 16*n+8
  have h : x^2 > 25 := by
    have h' : 8^2 ≤ x^2 := Nat.pow_le_pow_left (by unfold x; omega) 2
    omega
  have h0 : x^2 % 8 = 0 := by
    exact Nat.mod_eq_zero_of_dvd ⟨8*(2*n+1)^2, by unfold x; ring⟩
  refine ⟨(x^2-1)*(x^2-9)*(x^2-25), mul_pos (mul_pos (by omega) (by omega)) (by omega), ?_, ?_⟩
  · have h1 : (x^2-1) % 8 = 7 := by omega
    have h2 : (x^2-9) % 8 = 7 := by omega
    have h3 : (x^2-25) % 8 = 7 := by omega
    rw [Nat.mul_mod, Nat.mul_mod (x^2-1), h1, h2, h3]
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x^2),
      Nat.cast_sub (by omega : 9 ≤ x^2), Nat.cast_sub (by omega : 25 ≤ x^2)]
    unfold x
    push_cast
    rfl

private lemma squeeze_integer {x a b : ℚ} {D : ℕ} {k : ℤ}
    (ha : a ≤ x) (hb : x ≤ b) (hka : a ≤ k) (hkb : (k : ℚ) ≤ b)
    (hden : x.den ≤ D) (hlen : (b-a) * (D : ℚ) < 1) : (k : ℚ) = x := by
  by_contra hn
  have he : (x.num : ℚ) - (k : ℚ)*x.den = (x-k)*x.den := by
    rw [sub_mul, Rat.mul_den_eq_num]
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have hne : x.num - k*(x.den : ℤ) ≠ 0 := by
    intro e
    have ee : (x.num : ℚ) - (k : ℚ)*x.den = 0 := by exact_mod_cast e
    rw [he] at ee
    exact hn (sub_eq_zero.mp ((mul_eq_zero.mp ee).resolve_right hd.ne')).symm
  have low : (1:ℚ) ≤ |(x.num : ℚ) - (k : ℚ) * x.den| := by
    exact_mod_cast Int.one_le_abs hne
  rw [he, abs_mul, abs_of_pos hd] at low
  have dist : |x-(k : ℚ)| ≤ b-a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd' : (x.den : ℚ) ≤ D := by exact_mod_cast hden
  exact hlen.not_ge (low.trans (mul_le_mul dist hd' hd.le (by linarith)))

-- An elementary family also covers square 1-c (v = 0) and square 1+c (v = c).
private lemma one_factor {c v : ℚ} (h₁ : IsSquare (c*v))
    (h₂ : IsSquare (1+v)) (h₃ : IsSquare ((1-c)*(1-v))) :
    ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2) = z^2 := by
  obtain ⟨s,hs⟩ := h₁
  obtain ⟨a,ha⟩ := h₂
  obtain ⟨b,hb⟩ := h₃
  refine ⟨s,0,c^2*a*b,?_⟩
  have hs' : s^4 = (c*v)^2 := by rw [hs]; ring
  calc
    _ = c^4*(1+v)*((1-c)*(1-v)) := by rw [hs']; ring
    _ = _ := by rw [ha,hb]; ring

private lemma package_system {k : ℕ} (P : MvPolynomial (Fin 3 ⊕ Fin k) ℤ)
    (hP : ∀ d : ℕ, ∃ B : ℕ, ∀ n ∈ ({B+d+1,B+d,B+1,B} : Finset ℕ),
      ∃ (v : (Fin 3 ⊕ Fin k) → ℚ) (c s t z : ℚ),
      eval₂ (Int.castRingHom ℚ) v P = 0 ∧
      c * (((16*(n.choose 2:ℚ)+8)^2-1)*((16*(n.choose 2:ℚ)+8)^2-9)*((16*(n.choose 2:ℚ)+8)^2-25)) = v (.inl 0)^2 ∧
      (1-c)*(s^4-c^2)*(t^4-c^2) = z^2 ∧
      v (.inl 1) ≤ (n.choose 2:ℚ) ∧ (n.choose 2:ℚ) ≤ v (.inl 2))
    (hsound : ∀ x : ℚ, 0 ≤ x →
      (∃ (v : (Fin 3 ⊕ Fin k) → ℚ) (c s t z : ℚ),
        eval₂ (Int.castRingHom ℚ) v P = 0 ∧
        c * (((16*x+8)^2-1)*((16*x+8)^2-9)*((16*x+8)^2-25)) = v (.inl 0)^2 ∧
        (1-c)*(s^4-c^2)*(t^4-c^2) = z^2 ∧
        v (.inl 1) ≤ x ∧ x ≤ v (.inl 2)) → ∃ l : ℤ, (l : ℚ) = x) :
    OMA.R_mo_395188_R1_H1_R1.H1 := by
  let N := Fintype.card (Fin 4 ⊕ (Fin 3 ⊕ Fin k))
  let e : (Fin 4 ⊕ (Fin 3 ⊕ Fin k)) ≃ Fin N := Fintype.equivFin _
  let L (i : Fin 4) := e (.inl i)
  let J (i : Fin 3 ⊕ Fin k) := e (.inr i)
  let U (i : Fin 4) : MvPolynomial (Option (Fin N)) ℤ := X (some (L i))
  let V (i : Fin 3) : MvPolynomial (Option (Fin N)) ℤ := X (some (J (.inl i)))
  let W : MvPolynomial (Option (Fin N)) ℤ := (16 * X none + 8)^2
  let G := (W-1)*(W-9)*(W-25)
  let Q : Fin 3 → MvPolynomial (Option (Fin N)) ℤ :=
    ![rename (some ∘ J) P, U 0 * G - V 0 ^ 2,
      (1-U 0)*(U 1 ^ 4 - U 0 ^ 2)*(U 2 ^ 4 - U 0 ^ 2) - U 3 ^ 2]
  let R : Fin 2 → MvPolynomial (Option (Fin N)) ℤ := ![X none - V 1,V 2 - X none]
  have sys (x : ℚ) (y : Fin N → ℚ) :
      ((∀ i, evalAt (Q i) x y = 0) ∧ (∀ i, 0 ≤ evalAt (R i) x y)) ↔
      (eval₂ (Int.castRingHom ℚ) (y ∘ J) P = 0 ∧
       y (L 0)*(((16*x+8)^2-1)*((16*x+8)^2-9)*((16*x+8)^2-25)) = y (J (.inl 0))^2 ∧
       (1-y (L 0))*(y (L 1)^4-y (L 0)^2)*(y (L 2)^4-y (L 0)^2) = y (L 3)^2 ∧
       y (J (.inl 1)) ≤ x ∧ x ≤ y (J (.inl 2))) := by
    have q0 : evalAt (Q 0) x y = eval₂ (Int.castRingHom ℚ) (y ∘ J) P := by
      change evalAt (rename (some ∘ J) P) _ _ = _
      unfold evalAt
      rw [eval₂_rename]
      rfl
    have q1 : evalAt (Q 1) x y = y (L 0)*(((16*x+8)^2-1)*((16*x+8)^2-9)*((16*x+8)^2-25)) - y (J (.inl 0))^2 := by
      change evalAt (U 0 * G - V 0 ^ 2) _ _ = _
      simp only [evalAt, U, V, G, W, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow,
        eval₂_X, eval₂_one, eval₂_ofNat]
    have q2 : evalAt (Q 2) x y =
        (1-y (L 0))*(y (L 1)^4-y (L 0)^2)*(y (L 2)^4-y (L 0)^2) - y (L 3)^2 := by
      change evalAt ((1-U 0)*(U 1 ^ 4 - U 0 ^ 2)*(U 2 ^ 4 - U 0 ^ 2) - U 3 ^ 2) _ _ = _
      simp only [evalAt, U, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one]
    have r0 : evalAt (R 0) x y = x-y (J (.inl 1)) := by
      change evalAt (X none - V 1) _ _ = _
      simp only [evalAt, V, eval₂_sub, eval₂_X]
    have r1 : evalAt (R 1) x y = y (J (.inl 2))-x := by
      change evalAt (V 2 - X none) _ _ = _
      simp only [evalAt, V, eval₂_sub, eval₂_X]
    rw [show (∀ i, evalAt (Q i) x y = 0) ↔
          evalAt (Q 0) x y = 0 ∧ evalAt (Q 1) x y = 0 ∧ evalAt (Q 2) x y = 0 by
          simp [Fin.forall_fin_succ],
        show (∀ i, 0 ≤ evalAt (R i) x y) ↔
          0 ≤ evalAt (R 0) x y ∧ 0 ≤ evalAt (R 1) x y by simp [Fin.forall_fin_succ],
        q0, q1, q2, r0, r1, sub_eq_zero, sub_eq_zero, sub_nonneg, sub_nonneg]
    tauto
  apply four_blocks Q R
  · intro d
    obtain ⟨B,hB⟩ := hP d
    refine ⟨B, fun n hn => ?_⟩
    obtain ⟨v,c,s,t,z,hv,he,hw,hl,hr⟩ := hB n hn
    let y : Fin N → ℚ := Sum.elim ![c,s,t,z] v ∘ e.symm
    have hy (i : Fin 4) : y (L i) = ![c,s,t,z] i := by simp [y,L]
    have hj (i : Fin 3 ⊕ Fin k) : y (J i) = v i := by simp [y,J]
    refine ⟨y,(sys ((n.choose 2:ℚ)) y).mpr ?_⟩
    rw [show y ∘ J = v from funext hj, hy, hy, hy, hy, hj, hj, hj]
    exact ⟨hv,he,hw,hl,hr⟩
  · intro x y hx hq hr
    exact hsound x hx
      ⟨y ∘ J,y (L 0),y (L 1),y (L 2),y (L 3),(sys x y).mp ⟨hq,hr⟩⟩

-- Three ingredients specialized from Bhargava and Burungale, arXiv 2611.16130v2.
-- Intervals as in Definition 1.1. Only two pairs of consecutive triangular
-- numbers for each requested index gap are needed, at unbounded offsets.
def H1 : Prop :=
  ∀ C : ℕ, 2 ≤ C →
    ∃ (k : ℕ) (P : MvPolynomial (Fin 3 ⊕ Fin k) ℤ),
      (∀ v : (Fin 3 ⊕ Fin k) → ℚ, eval₂ (Int.castRingHom ℚ) v P = 0 →
        let u := v (.inl 0)
        let a := v (.inl 1)
        let b := v (.inl 2)
        0 < u ∧ (∃ z : ℤ, a ≤ z ∧ (z : ℚ) ≤ b) ∧
         (b-a)*((C^(u.num.natAbs^24) : ℕ) : ℚ) < 1) ∧
      ∀ d M : ℕ, ∃ B : ℕ, M ≤ B ∧ ∀ n ∈ ({B+d+1,B+d,B+1,B} : Finset ℕ),
        ∀ g : ℕ, (g:ℚ) = ((16*(n.choose 2:ℚ)+8)^2-1)*((16*(n.choose 2:ℚ)+8)^2-9)*((16*(n.choose 2:ℚ)+8)^2-25) →
        ∃ v : (Fin 3 ⊕ Fin k) → ℚ,
        let u := v (.inl 0)
        eval₂ (Int.castRingHom ℚ) v P = 0 ∧ 0 < u ∧ u < 1 ∧
        4*g ∣ u.num.natAbs ∧ v (.inl 1) ≤ (n.choose 2:ℚ) ∧ (n.choose 2:ℚ) ≤ v (.inl 2)

-- Only a denominator bound for the positive half-line, from Proposition 3.1.
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ x : ℚ, 0 < x → ∀ A : ℕ, 0 < A →
    (∀ p : ℕ, p.Prime → 25 < p →
      let g := ((16*x+8)^2-1)*((16*x+8)^2-9)*((16*x+8)^2-25)
      0 < padicValRat p g → padicValRat p g % 2 = 1 → p ∣ A) →
    x.den ≤ C^(A^24)

-- The existence direction of Lemma 2.2 for a restricted family of inputs.
def H3 : Prop :=
  ∃ N : ℕ, ∀ (n g : ℕ) (u : ℚ), N ≤ n →
    (g:ℚ) = ((16*(n.choose 2:ℚ)+8)^2-1)*((16*(n.choose 2:ℚ)+8)^2-9)*((16*(n.choose 2:ℚ)+8)^2-25) →
    0 < g → g % 8 = 7 → 0 < u → u < 1 →
    4*g ∣ u.num.natAbs →
    let c := u^2/(g : ℚ)
    (∀ v : ℚ, IsSquare (c*v) → IsSquare (1+v) → ¬ IsSquare ((1-c)*(1-v))) →
    ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2) = z^2

theorem main : H1 → H2 → H3 → OMA.R_mo_395188_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨C, hC, hd⟩ := h₂
  obtain ⟨k, P, hs, ha⟩ := h₁ C hC
  obtain ⟨M, hm₀⟩ := h₃
  apply package_system P
  · intro d
    obtain ⟨B,hMB,hB⟩ := ha d M
    refine ⟨B, fun n hn => ?_⟩
    have hn₂ : M ≤ n := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hn
      omega
    obtain ⟨g,hg,h7,eq⟩ := sextic_nat (n.choose 2)
    obtain ⟨v,hv,hu,h1,hm,h2,h3⟩ := hB n hn g eq
    let c := (v (.inl 0))^2/(g : ℚ)
    obtain ⟨s,t,z,he⟩ : ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2) = z^2 := by
      by_cases hsq : ∃ w : ℚ, IsSquare (c*w) ∧ IsSquare (1+w) ∧ IsSquare ((1-c)*(1-w))
      · obtain ⟨w,hw,hw₁,hw₂⟩ := hsq
        exact one_factor hw hw₁ hw₂
      · exact hm₀ n g (v (.inl 0)) hn₂ eq hg h7 hu h1 hm (fun w hw hw₁ hw₂ =>
          hsq ⟨w,hw,hw₁,hw₂⟩)
    refine ⟨v,c,s,t,z,hv,?_,he,h2,h3⟩
    unfold c
    rw [← eq, div_mul_cancel₀ _ (by exact_mod_cast hg.ne')]
  · rintro x hx ⟨v,c,s,t,z,hv,he,hw,hl,hr⟩
    rcases hx.eq_or_lt with h0 | h0
    · exact ⟨0, by simpa using h0⟩
    obtain ⟨hu, ⟨a,ha,hb⟩, hsmall⟩ := hs v hv
    have hp := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu.ne'))
    have hden := hd x h0 _ hp (fun p hpr _ => by
      let _ : Fact p.Prime := ⟨hpr⟩
      exact prime_capture hu (sextic_pos x hx) he hw)
    exact ⟨a,squeeze_integer hl hr ha hb hden hsmall⟩

end OMA.R_mo_395188_R1_H1_R1_H1_R1
