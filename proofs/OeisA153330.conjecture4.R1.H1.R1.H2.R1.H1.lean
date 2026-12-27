import OMAReductions.R_OeisA153330_conjecture4_R1_H1_R1_H2_R1

-- Step OeisA153330.conjecture4.R1.H1.R1.H2.R1.H1
-- Credit: @benfavre

namespace OMA.P_OeisA153330_H2_H1

open OeisA153330

private def collatzAux : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, x, s, ev =>
    if x = 1 then some (s, ev)
    else if x % 2 = 0 then collatzAux fuel (x / 2) (s + 1) (ev + 1)
    else collatzAux fuel (3 * x + 1) (s + 1) ev

private def collatzFast (n : ℕ) : Option (ℕ × ℕ) :=
  collatzAux 150 n 0 0

private def allowedList : List ℕ := [0, 3, 5, 8, 10, 13, 16, 18, 21, 23, 26]

private def checkH2Pair (n : ℕ) : Bool :=
  match collatzFast n, collatzFast (n + 1) with
  | some (s1, ev1), some (s2, ev2) =>
    let do' : ℤ := ((s1 - ev1 : ℕ) : ℤ) - ((s2 - ev2 : ℕ) : ℤ)
    let de' : ℤ := (ev1 : ℤ) - (ev2 : ℤ)
    if do'.natAbs ≤ 10 then allowedList.contains (de' + do').natAbs else true
  | _, _ => false

private lemma checkH2_ok :
    (List.range 301).all (fun n => if n < 3 then true else checkH2Pair n) = true := by
  decide +kernel

private lemma mem_allowed_finset {x : ℕ} (hx : x ∈ allowedList) :
    x ∈ ({0, 3, 5, 8, 10, 13, 16, 18, 21, 23, 26} : Finset ℕ) := by
  unfold allowedList at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma collatzAux_spec (n : ℕ) (fuel x s ev res_s res_ev : ℕ)
    (hx : collatzStep^[s] n = x)
    (hne : ∀ i < s, collatzStep^[i] n ≠ 1)
    (hev : ((Finset.range s).filter (fun i => collatzStep^[i] n % 2 = 0)).card = ev)
    (hres : collatzAux fuel x s ev = some (res_s, res_ev)) :
    collatzStep^[res_s] n = 1 ∧
    (∀ i < res_s, collatzStep^[i] n ≠ 1) ∧
    ((Finset.range res_s).filter (fun i => collatzStep^[i] n % 2 = 0)).card = res_ev := by
  induction fuel generalizing x s ev with
  | zero => simp [collatzAux] at hres
  | succ fuel ih =>
    unfold collatzAux at hres
    split at hres
    · rename_i hx1
      injection hres with hpair
      have hs : s = res_s := congrArg Prod.fst hpair
      have he : ev = res_ev := congrArg Prod.snd hpair
      subst hs; subst he
      exact ⟨hx.trans hx1, hne, hev⟩
    · rename_i hx1
      have hne' : ∀ i < s + 1, collatzStep^[i] n ≠ 1 := by
        intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact hx ▸ hx1
        · exact hne i hlt
      split at hres
      · rename_i heven
        apply ih (x / 2) (s + 1) (ev + 1)
        · rw [Function.iterate_succ_apply', hx, collatzStep, if_pos heven]
        · exact hne'
        · rw [Finset.range_add_one, Finset.filter_insert, if_pos (hx ▸ heven),
              Finset.card_insert_of_notMem (by simp [Finset.mem_filter, Finset.mem_range]), hev]
        · exact hres
      · rename_i hodd
        apply ih (3 * x + 1) (s + 1) ev
        · rw [Function.iterate_succ_apply', hx, collatzStep, if_neg hodd]
        · exact hne'
        · rw [Finset.range_add_one, Finset.filter_insert, if_neg (hx ▸ hodd), hev]
        · exact hres

private lemma collatzFast_spec {n s ev : ℕ} (hn : n ≠ 0) (h : collatzFast n = some (s, ev)) :
    collatzSteps n = some s ∧
    ((Finset.range s).filter (fun i => collatzStep^[i] n % 2 = 0)).card = ev := by
  have hspec := collatzAux_spec n 150 n 0 0 s ev rfl (fun i hi => by omega) (by simp) h
  refine ⟨?_, hspec.2.2⟩
  have hleast : IsLeast {k : ℕ | collatzStep^[k] n = 1} s :=
    ⟨hspec.1, fun k hk => by
      by_contra hlt
      exact hspec.2.1 k (by omega) hk⟩
  have hex : ∃ k : ℕ, collatzStep^[k] n = 1 := ⟨s, hspec.1⟩
  rw [collatzSteps, if_neg hn, if_pos hex, hleast.csInf_eq]

theorem solve_H1 : OMA.R_OeisA153330_conjecture4_R1_H1_R1_H2_R1.H1 := by
  intro n s1 s2 ev1 od1 ev2 od2 hn300 hn3 hs1 hs2 hev1 hod1 hev2 hod2 hle10
  have hchk := List.all_eq_true.mp checkH2_ok n (List.mem_range.mpr (by omega))
  have hnotlt : ¬ (n < 3) := by omega
  simp only [hnotlt, ↓reduceIte] at hchk
  unfold checkH2Pair at hchk
  cases hf1 : collatzFast n with
  | none => simp [hf1] at hchk
  | some p1 =>
    rcases p1 with ⟨s1', ev1'⟩
    cases hf2 : collatzFast (n + 1) with
    | none => simp [hf1, hf2] at hchk
    | some p2 =>
      rcases p2 with ⟨s2', ev2'⟩
      have hsp1 := collatzFast_spec (by omega) hf1
      have hsp2 := collatzFast_spec (by omega) hf2
      have eq_s1 : s1 = s1' := Option.some.inj (hs1.symm.trans hsp1.1)
      have eq_s2 : s2 = s2' := Option.some.inj (hs2.symm.trans hsp2.1)
      subst eq_s1; subst eq_s2
      have eq_ev1 : ev1 = ev1' := hev1.trans hsp1.2
      have eq_ev2 : ev2 = ev2' := hev2.trans hsp2.2
      subst eq_ev1; subst eq_ev2
      subst hod1; subst hod2
      simp only [hf1, hf2, hle10, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact mem_allowed_finset hchk

end OMA.P_OeisA153330_H2_H1

theorem OMA.solution : OMA.R_OeisA153330_conjecture4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_OeisA153330_H2_H1.solve_H1
