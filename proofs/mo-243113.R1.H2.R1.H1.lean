import OMAReductions.R_mo_243113_R1_H2_R1

open OMA.S_mo_243113 (projLimRing)

private lemma lift_at_stage :
    ∀ (i : ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
      (φ : ∀ n : ℕ, R (n + 1) →+* R n),
      (∀ n, Function.Surjective (φ n)) →
      ∀ r : R i, ∃ x : projLimRing R φ, x.1 i = r
  | 0, R, _, φ, hsurj, r => by
    classical
    let seq : ∀ n : ℕ, R n := fun n =>
      Nat.rec r (fun k prev => Classical.choose (hsurj k prev)) n
    refine ⟨⟨seq, fun n => Classical.choose_spec (hsurj n (seq n))⟩, rfl⟩
  | i + 1, R, _, φ, hsurj, r => by
    let R' : ℕ → Type := fun n => R (n + 1)
    let φ' : ∀ n : ℕ, R' (n + 1) →+* R' n := fun n => φ (n + 1)
    obtain ⟨y, hy⟩ := lift_at_stage i R' φ' (fun n => hsurj (n + 1)) r
    let seq : ∀ n : ℕ, R n := fun n =>
      Nat.casesOn n (φ 0 (y.1 0)) (fun k => y.1 k)
    refine ⟨⟨seq, fun n => ?_⟩, hy⟩
    cases n with
    | zero => rfl
    | succ k => exact y.2 k

theorem OMA.solution : OMA.R_mo_243113_R1_H2_R1.H1 := by
  intro R _ φ hsurj i
  let π : projLimRing R φ →+* R i :=
    { toFun := fun x => x.1 i
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨π, fun r => lift_at_stage i R φ hsurj r, fun _ => rfl⟩
