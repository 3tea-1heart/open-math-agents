import OMAReductions.R_surjective_ca_dense_periodic_R1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

open OMA.S_surjective_ca_dense_periodic

private lemma periodic_add_nat_mul {α : Type*} {L : ℕ} {u : Int → α}
    (hu : ∀ i, u (i + (L : Int)) = u i) :
    ∀ (k : ℕ) (a : Int), u (a + (k : Int) * (L : Int)) = u a := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    have h : a + ((k + 1 : ℕ) : Int) * (L : Int) = (a + (k : Int) * (L : Int)) + (L : Int) := by
      rw [show ((k + 1 : ℕ) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_assoc]
    rw [h, hu, ih]

private lemma periodic_add_int_mul {α : Type*} {L : ℕ} {u : Int → α}
    (hu : ∀ i, u (i + (L : Int)) = u i) (q a : Int) :
    u (a + q * (L : Int)) = u a := by
  cases q with
  | ofNat k => exact periodic_add_nat_mul hu k a
  | negSucc k =>
    have h : (a + Int.negSucc k * (L : Int)) + ((k + 1 : ℕ) : Int) * (L : Int) = a := by
      have hn : Int.negSucc k = -((k + 1 : ℕ) : Int) := by omega
      rw [hn, Int.neg_mul]; omega
    have h2 := periodic_add_nat_mul hu (k + 1) (a + Int.negSucc k * (L : Int))
    rw [h] at h2
    exact h2.symm

private lemma periodic_eq_of_eq_on_fin {α : Type*} {L : ℕ} (hL : 0 < L) {u v : Int → α}
    (hu : ∀ i, u (i + (L : Int)) = u i)
    (hv : ∀ i, v (i + (L : Int)) = v i)
    (hfin : ∀ j : Fin L, u (j : Int) = v (j : Int)) : u = v := by
  funext i
  have hdiv : i = i % (L : Int) + (i / (L : Int)) * (L : Int) := by
    rw [Int.mul_comm (i / (L : Int)) (L : Int), Int.emod_add_mul_ediv]
  have hmod_nonneg : 0 ≤ i % (L : Int) := Int.emod_nonneg i (by omega)
  have hmod_lt : i % (L : Int) < (L : Int) := Int.emod_lt_of_pos i (by omega)
  let j : Fin L := ⟨(i % (L : Int)).toNat, by omega⟩
  have hj : (j : Int) = i % (L : Int) := by
    change ((i % (L : Int)).toNat : Int) = i % (L : Int)
    omega
  calc u i = u (i % (L : Int) + (i / (L : Int)) * (L : Int)) := by rw [← hdiv]
    _ = u (i % (L : Int)) := periodic_add_int_mul hu (i / (L : Int)) (i % (L : Int))
    _ = u (j : Int) := by rw [hj]
    _ = v (j : Int) := hfin j
    _ = v (i % (L : Int)) := by rw [hj]
    _ = v (i % (L : Int) + (i / (L : Int)) * (L : Int)) :=
          (periodic_add_int_mul hv (i / (L : Int)) (i % (L : Int))).symm
    _ = v i := by rw [← hdiv]

theorem OMA.solution : OMA.R_surjective_ca_dense_periodic_R1.H1 := by
  constructor
  · intro n F _hn hca hinj x m
    obtain ⟨r, f, hf⟩ := hca
    let L : ℕ := 2 * m + 1
    have hL : 0 < L := by omega
    let y : Int → Fin n := fun i => x ((i + (m : Int)) % (L : Int) - (m : Int))
    have hy_per : ∀ i, y (i + (L : Int)) = y i := by
      intro i
      dsimp only [y]
      have h : i + (L : Int) + (m : Int) = (i + (m : Int)) + (L : Int) := by omega
      rw [h, Int.add_emod_right]
    have hF_per : ∀ z : Int → Fin n, (∀ i, z (i + (L : Int)) = z i) →
        ∀ i, F z (i + (L : Int)) = F z i := by
      intro z hz i
      rw [hf z (i + (L : Int)), hf z i]
      congr 1
      funext j
      have h : i + (L : Int) - (r : Int) + (j : Int) = (i - (r : Int) + (j : Int)) + (L : Int) := by
        omega
      rw [h, hz]
    have hiter_per : ∀ k : ℕ, ∀ i, (F^[k] y) (i + (L : Int)) = (F^[k] y) i := by
      intro k
      induction k with
      | zero => exact hy_per
      | succ k ih =>
        intro i
        rw [Function.iterate_succ_apply']
        exact hF_per (F^[k] y) ih i
    have hrep := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (fun j : Fin L => (F^[k] y) (j : Int)))
    obtain ⟨a, b, hab, hfab⟩ := hrep
    have hEq : F^[a] y = F^[b] y :=
      periodic_eq_of_eq_on_fin hL (hiter_per a) (hiter_per b) (fun j => congrFun hfab j)
    have hex : ∃ p : ℕ, 0 < p ∧ F^[p] y = y := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨b - a, by omega, ?_⟩
        apply hinj.iterate a
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
        exact hEq.symm
      · refine ⟨a - b, by omega, ?_⟩
        apply hinj.iterate b
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]
        exact hEq
    obtain ⟨p, hp, hFp⟩ := hex
    refine ⟨y, p, hp, hFp, ?_⟩
    intro i hi
    dsimp only [y]
    have h1 : 0 ≤ i + (m : Int) := by omega
    have h2 : i + (m : Int) < (L : Int) := by omega
    rw [Int.emod_eq_of_lt h1 h2]
    congr 1
    omega
  · intro n F _hn hsurj hcase
    rcases hcase with rfl | ⟨f, hf⟩
    · intro x y _
      funext i
      exact Subsingleton.elim _ _
    · let g : Fin n → Fin n := fun a => f (fun _ => a)
      have hg_surj : Function.Surjective g := by
        intro b
        obtain ⟨x, hx⟩ := hsurj (fun _ => b)
        refine ⟨x 0, ?_⟩
        have h0 := congrFun hx 0
        rw [hf x 0] at h0
        exact h0
      have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
      intro x y hxy
      funext i
      apply hg_inj
      have hi := congrFun hxy i
      rw [hf x i, hf y i] at hi
      exact hi
