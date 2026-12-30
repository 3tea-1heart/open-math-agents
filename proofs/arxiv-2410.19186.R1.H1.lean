import OMAReductions.R_arxiv_2410_19186_R1

-- Credit: @asher-lanzone
noncomputable section
open Polynomial

abbrev K := RatFunc ℂ
abbrev e := algebraMap ℂ[X] K

abbrev W (p q : ℂ[X]) := derivative p * q - p * derivative q

def G (f : K) : Prop := ∃ P Q : ℂ[X], Q ≠ 0 ∧ e (W P Q) = f * e (Q^2)

theorem ga {f g : K} : G f → G g → G (f+g)
  | ⟨p,q,hq,h⟩, ⟨s,t,ht,h'⟩ => by
    refine ⟨p*t+s*q, q*t, mul_ne_zero hq ht, ?_⟩
    simp [W] at *
    linear_combination (e t)^2 * h + (e q)^2 * h'

theorem nz (q : ℂ[X]) (h : eval 2 q ≠ 0 := by norm_num) : e q ≠ 0 :=
  RatFunc.algebraMap_ne_zero (h <| by simp [·])

theorem gp (p q r : ℂ[X]) (hq : e q ≠ 0) : G (e (W p q) / e q^2 * aeval (e p / e q) r) :=
  r.induction_on' (fun _ _ h h' => by simpa [mul_add] using ga h h') fun j c => by
    refine ⟨C (c/(j+1)) * p^(j+1), q^(j+1), pow_ne_zero _ (hq <| by simp [·]), ?_⟩
    simp [W, derivative_pow, div_pow]
    field_simp
    ring

theorem gk (p q : ℂ[X]) (A B : ℂ) (m : ℕ) {f : K} (hq : e q ≠ 0 := by exact nz _)
    (h : e (W p q)^2 = e (C A * p^2 - C B * q^2) := by simp [W, derivative_pow, map_ofNat] <;> ring)
    (hf : f = e (W p q)^(↑(2*m+1):ℤ) / e q^(↑(2*m+2):ℤ) := by
      simp [W, div_eq_mul_inv, ← zpow_neg, derivative_pow, map_ofNat] <;> ring_nf <;> simp) : G f := by
  have k : aeval (e p / e q) (C A * X^2 - C B) = (e (W p q) / e q)^2 := by
    rw [div_pow, h]
    simp
    field_simp
  convert gp p q ((C A * X^2 - C B)^m) hq using 1
  rw [hf, map_pow, k, zpow_natCast, zpow_natCast]
  ring

theorem cert (P Q : ℂ[X]) {f : K} (hq : e Q ≠ 0 := by exact nz _)
    (h : e (W P Q) = f * e (Q^2) := by
      have := nz (1-X^2)
      have := nz (1+X-X^2)
      have := nz (1-X*4-X^2)
      have := nz X
      simp [W, derivative_pow, map_ofNat] at *
      field_simp
      ring) : G f :=
  ⟨P, Q, (hq <| by simp [·]), h⟩

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1.H1 := by
  intro a b c
  show _ → G _
  rintro (h|⟨m,h|h|h|h⟩)
  fin_cases h
  any_goals cases h
  exacts [cert (1+X^2) (X^2-X-1), cert (1+X^2) (-X), cert (1+X^2) (4-4*X^2), cert (1+X^2) (4-16*X-4*X^2),
    cert (5*X^3-6*X-2) (15*(X^2-X-1)^3),
    cert (30*X^4+30*X^2+3*X-1-X^6-3*X^5) (3*X^3),
    cert (6*X^5+21*X^4-66*X^2-6*X+29) (6*(X^2-1)^3),
    cert (1-12*X+30*X^2-20*X^3-15*X^4) (30*(X^2+4*X-1)^3),
    cert (2+8*X+4*X^2-16*X^3-5*X^4) (20*(X^2-X-1)^4),
    cert (X^8-4*X^7-2*X^6+32*X^5+32*X^3+2*X^2-4*X-1) (4*X^4),
    cert (29*X^2-X^6-8*X^5-21*X^4-8*X^3-7) (2*(X^2-1)^4),
    cert (10*X^7+55*X^6+110*X^5+35*X^4-98*X^3+37*X^2-6*X+1) (10*(X^2+4*X-1)^4),
    gk (-1-X^2) (1+X-X^2) 5 4 m, gk (-1-X^2) X 1 4 m, gk ((1+X^2)*C (1/4)) (1-X^2) 4 (1/4) m,
    gk ((1+X^2)*C (1/4)) (1-4*X-X^2) 20 (1/4) m]

end
