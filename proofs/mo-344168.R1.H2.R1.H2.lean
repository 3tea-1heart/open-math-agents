-- Credit: @longvvy
import OMAReductions.R_mo_344168_R1_H2_R1

/-!
# Elementary dilation

Use the Steinberg relations to control conjugation by one elementary factor.
Induction on the local factorization then gives an elementary lift of the
difference after dilation. A second dilation removes the localization kernel.
The base point is an indeterminate throughout these two steps.
-/

namespace SuslinDilation

open OMA.S_mo_344168 commutatorElement
open Matrix.GeneralLinearGroup renaming map → glMap
open Polynomial

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {a b i j k : Fin n}

private def tr (h : i ≠ j) (u : R) : GL (Fin n) R :=
  Matrix.SpecialLinearGroup.toGL (.transvection h u)

private lemma tr_add (h : i ≠ j) (u v : R) : tr h u * tr h v = tr h (u + v) :=
  Units.ext (Matrix.transvection_mul_transvection_same i j h u v)

private lemma tr_map (f : R →+* S) (h : i ≠ j) (u : R) :
    glMap f (tr h u) = tr h (f u) :=
  Units.ext <| show f.mapMatrix (1 + Matrix.single i j u) = 1 + Matrix.single i j (f u) by
    rw [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single]

private lemma tr_mem (h : i ≠ j) (u : R) : tr h u ∈ elementary R n :=
  Subgroup.subset_closure ⟨i, j, h, u, rfl⟩

private lemma elem_induction {P : GL (Fin n) R → Prop} (one : P 1)
    (step : ∀ {i j : Fin n} (h : i ≠ j) (u : R) (g), P g → P (tr h u * g))
    : ∀ g ∈ elementary R n, P g := fun _ hg => by
  refine Subgroup.closure_induction_left (p := fun x _ => P x) one ?_ ?_ hg <;>
    rintro x ⟨i, j, h, u, hx⟩ y _ hy <;>
    obtain rfl : x = tr h u := Units.ext hx
  swap
  · rw [show (tr h u)⁻¹ = tr h (-u) by simp [tr, ← map_inv,
      Matrix.SpecialLinearGroup.transvection_inv]]
    exact step h _ y hy
  exact step h u y hy

private lemma map_elem (f : R →+* S) : ∀ g ∈ elementary R n, glMap f g ∈ elementary S n :=
  elem_induction (by simp [one_mem]) fun h u g ih => by
    rw [map_mul, tr_map]
    exact mul_mem (tr_mem _ _) ih

private lemma tr_commutator (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : R) :
    ⁅tr hij u, tr hjk v⁆ = tr hik (u * v) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  exact Units.ext <| show Matrix.transvection i j u * Matrix.transvection j k v =
      Matrix.transvection i k (u * v) * Matrix.transvection j k v * Matrix.transvection i j u by
    simp [Matrix.transvection, add_mul, mul_add, hjk.symm, hik.symm, add_comm,
      add_left_comm, add_assoc]

private def Contains [Algebra R S] (H : Subgroup (GL (Fin n) S)) (d : R) : Prop :=
  ∀ {i j : Fin n} (h : i ≠ j) (v : R), tr h (algebraMap R S (d * v)) ∈ H

section Localization

variable (D : Submonoid R) [Algebra R S] [IsLocalization D S]

private lemma conj_level (hn : 3 ≤ n) {H : Subgroup (GL (Fin n) S)}
    (d : D) (hH : Contains H (d : R)) (hab : a ≠ b) (u : S) :
    ∃ e : D, Contains (H.comap (MulAut.conj (tr hab u)).toMonoidHom) (e : R) := by
  obtain ⟨⟨r, c⟩, hu⟩ := IsLocalization.surj D u
  have good {i j : Fin n} (h : i ≠ j) (hne : b ≠ i ∨ a ≠ j) (v : R) :
      tr hab u * tr h (algebraMap R S (d * c * v)) * (tr hab u)⁻¹ ∈ H := by
    have hw : tr h (algebraMap R S (d * c * v)) ∈ H := by
      rw [mul_assoc]
      exact hH h _
    have huw : u * algebraMap R S (d * c * v) = algebraMap R S (d * (r * v)) := by
      simp only [map_mul, ← hu]
      ring
    suffices ⁅tr hab u, tr h (algebraMap R S (d * c * v))⁆ ∈ H by
      simpa [commutatorElement_def] using mul_mem this hw
    by_cases hbi : b = i
    · subst i
      have haj := hne.resolve_left (not_not.mpr rfl)
      rw [tr_commutator hab h haj, huw]
      exact hH haj _
    by_cases haj : a = j
    · subst a
      rw [← inv_mem_iff, commutatorElement_inv, tr_commutator h hab (Ne.symm hbi),
        mul_comm _ u, huw]
      exact hH _ _
    rw [commutatorElement_eq_one_iff_mul_comm.2]
    · exact one_mem _
    exact Units.ext <| show Matrix.transvection a b u * Matrix.transvection i j _ =
        Matrix.transvection i j _ * Matrix.transvection a b u by
      simp [Matrix.transvection, add_mul, mul_add, hbi, Ne.symm haj, add_comm, add_assoc]
  refine ⟨d * c * (d * c), fun {i j} hij v => ?_⟩
  rw [Submonoid.coe_mul, mul_assoc]
  by_cases hne : b ≠ i ∨ a ≠ j
  · exact good hij hne _
  obtain ⟨rfl, rfl⟩ : b = i ∧ a = j := by simpa only [not_or, not_not] using hne
  obtain ⟨k, hka, hkb⟩ := Fin.exists_ne_and_ne_of_two_lt a b hn
  rw [show ((d * c : D) : R) * (((d * c : D) : R) * v) = d * c * 1 * (d * c * v) by simp,
    map_mul, ← tr_commutator hkb.symm hka hij]
  have h₁ := good hkb.symm (.inr hka.symm) 1
  have h₂ := good hka (.inl hkb.symm) v
  exact mul_mem (mul_mem (mul_mem h₁ h₂) (inv_mem h₁)) (inv_mem h₂)

private lemma small_diff (p : S[X]) (x : R) (d : D) :
    ∃ e : D, ∀ y : R, ∃ v : R,
      p.eval (algebraMap R S (x + e * y)) - p.eval (algebraMap R S x) =
        algebraMap R S (d * v) := by
  obtain ⟨c, hc, hq⟩ := IsLocalization.integerNormalization_spec D p
  set q := IsLocalization.integerNormalization D p
  have he (t : R) : algebraMap R S (q.eval t) = algebraMap R S c * p.eval (algebraMap R S t) := by
    rw [← eval₂_at_apply, ← eval_map, hq, eval_smul, Algebra.smul_def]
  refine ⟨d * ⟨c, hc⟩, fun y => ?_⟩
  obtain ⟨v, hv⟩ := sub_dvd_eval_sub (x + d * c * y) x q
  rw [add_sub_cancel_left] at hv
  refine ⟨y * v, (IsLocalization.map_units S (⟨c, hc⟩ : D)).mul_left_cancel ?_⟩
  rw [mul_sub, ← he, ← he, ← map_sub, ← map_mul]
  exact congrArg _ (hv.trans (by ring))

private lemma small_elem (hn : 3 ≤ n) (x : R) : ∀ g ∈ elementary S[X] n,
    ∀ (H : Subgroup (GL (Fin n) S)) (d : D), Contains H (d : R) → ∃ e : D, ∀ y : R,
      glMap (evalRingHom (algebraMap R S (x + e * y))) g *
        (glMap (evalRingHom (algebraMap R S x)) g)⁻¹ ∈ H := by
  refine elem_induction ?_ (fun h p g ih => ?_)
  · exact fun H d _ => ⟨d, fun y => by simp⟩
  intro H d hd
  obtain ⟨c, hc⟩ := conj_level D hn d hd h (p.eval (algebraMap R S x))
  obtain ⟨e, he⟩ := ih _ c hc
  obtain ⟨b, hb⟩ := small_diff D p x d
  refine ⟨b * e, fun y => ?_⟩
  obtain ⟨v, hv⟩ := hb (e * y)
  rw [Submonoid.coe_mul, mul_assoc, map_mul, map_mul, tr_map, tr_map, coe_evalRingHom,
    coe_evalRingHom, sub_eq_iff_eq_add.1 hv, ← tr_add]
  have := mul_mem (hd h v) (Subgroup.mem_comap.1 (he (b * y)))
  simpa [mul_assoc, mul_left_comm (b : R)] using this

private lemma stable {P b : GL (Fin n) R[X]}
    (h : glMap (mapRingHom (algebraMap R S)) b = glMap (mapRingHom (algebraMap R S)) P) :
    ∃ t : D, ∀ y : R, glMap (evalRingHom (t * y)) (P * b⁻¹) =
      glMap (evalRingHom 0) (P * b⁻¹) := by
  let := Polynomial.algebra R S
  let := Polynomial.isLocalization D S
  replace h : glMap (mapRingHom (algebraMap R S)) (P * b⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  generalize P * b⁻¹ = Q at h ⊢
  have he (p : Fin n × Fin n) : ∃ t : D, C (t : R) * (Q.val p.1 p.2).divX = 0 := by
    obtain ⟨⟨_, t, ht, rfl⟩, hc⟩ :=
      (IsLocalization.map_eq_zero_iff (D.map C) S[X] (Q.val p.1 p.2).divX).1 (by
        ext m
        have := congrArg (fun A => (A.val p.1 p.2).coeff (m + 1)) h
        change ((Q.val p.1 p.2).divX.map (algebraMap R S)).coeff m = 0
        simpa [Matrix.one_apply, apply_ite (coeff · (m + 1)), coeff_one] using this)
    exact ⟨⟨t, ht⟩, hc⟩
  choose c hc using he
  refine ⟨∏ p, c p, fun y => Units.ext <| Matrix.ext fun i j => ?_⟩
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ (i, j))
  have h' : C ((∏ p, c p : D) : R) * (Q.val i j).divX = 0 := by
    rw [hu, Submonoid.coe_mul, C_mul, mul_right_comm, hc, zero_mul]
  replace h' := congrArg (eval ((∏ p, c p : D) * y)) h'
  rw [eval_C_mul, eval_zero] at h'
  change eval _ (Q.val i j) = eval 0 (Q.val i j)
  rw [← X_mul_divX_add (Q.val i j)]
  simp only [eval_add, eval_mul, eval_X, eval_C, mul_right_comm _ y, h', zero_mul]

end Localization

private lemma extend (f : R →+* S) (g : GL (Fin n) R[X])
    (hg : glMap (mapRingHom f) g ∈ elementary S[X] n) :
    glMap (mapRingHom (mapRingHom f)) (glMap (mapRingHom C) g) ∈
      elementary S[X][X] n := by
  convert map_elem (mapRingHom (C : S →+* S[X])) _ hg using 1
  exact Units.ext <| Matrix.ext fun i j => by simp [Polynomial.map_map, mapRingHom_comp_C]

private lemma map_eval (f : R →+* S) (g : GL (Fin n) R[X]) (x : R) :
    glMap (evalRingHom (f x)) (glMap (mapRingHom f) g) =
      glMap f (glMap (evalRingHom x) g) :=
  Units.ext <| Matrix.ext fun _ _ => eval_map_apply f x

private lemma eval_path (g : GL (Fin n) R[X]) (p : R[X]) (z : R) :
    glMap (evalRingHom z) (glMap (evalRingHom p) (glMap (mapRingHom C) g)) =
      glMap (evalRingHom (p.eval z)) g :=
  Units.ext <| Matrix.ext fun _ _ => (congrArg (eval z) (eval_map C p)).trans eval_comp

private lemma uniform (D : Submonoid R) [Algebra R S] [IsLocalization D S]
    (hn : 3 ≤ n) (g : GL (Fin n) R[X])
    (hg : glMap (mapRingHom (algebraMap R S)) g ∈ elementary S[X] n) :
    ∃ s : D, ∀ x y : R, glMap (evalRingHom (x + s * y)) g *
      (glMap (evalRingHom x) g)⁻¹ ∈ elementary R n := by
  let := Polynomial.algebra R S
  let := Polynomial.isLocalization D S
  let := Polynomial.algebra R[X] S[X]
  let := Polynomial.isLocalization (D.map C) S[X]
  obtain ⟨⟨_, _, ⟨s, hs, rfl⟩, rfl⟩, hd⟩ := small_elem ((D.map C).map C) hn (C X)
    _ (extend _ _ (extend _ g hg))
    ((elementary R[X][X] n).map (glMap (algebraMap _ _))) 1
    (fun h v => ⟨_, tr_mem h v, by simp [tr_map]⟩)
  obtain ⟨b, hb, he⟩ := hd X
  rw [show algebraMap R[X][X] S[X][X] = mapRingHom (mapRingHom (algebraMap R S)) from rfl,
    map_eval, map_eval, ← map_inv, ← map_mul] at he
  obtain ⟨⟨_, t, ht, rfl⟩, hc⟩ := stable (D.map C) he
  refine ⟨⟨s * t, D.mul_mem hs ht⟩, fun x y => ?_⟩
  have h := congrArg (glMap (evalRingHom x)) (hc (C y))
  simp only [map_mul, map_inv, eval_path, eval_add, eval_mul, eval_C, eval_X, mul_zero,
    add_zero, mul_inv_cancel, one_mul] at h
  have hB (w : R[X]) := map_elem (evalRingHom x) _ (map_elem (evalRingHom w) _ hb)
  have := mul_mem (inv_mem (hB 0)) (hB (C t * C y))
  rwa [← mul_inv_eq_iff_eq_mul.1 h, ← mul_assoc] at this

end SuslinDilation

theorem OMA.solution : OMA.R_mo_344168_R1_H2_R1.H2 := by
  intro A _ n hn α M _ hα
  obtain ⟨s, hs⟩ := SuslinDilation.uniform M.primeCompl hn α hα
  exact ⟨s.val, s.property, hs⟩
