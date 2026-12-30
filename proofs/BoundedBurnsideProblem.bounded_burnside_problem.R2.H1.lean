-- Credit: @GusEllerm
import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R2
import Mathlib

namespace BurnsideThueMorse

private def phi : Bool → List Bool
  | false => [false, true]
  | true => [true, false]

private def tmStep (w : List Bool) : List Bool :=
  w.flatMap phi

private def tm : ℕ → List Bool
  | 0 => [false]
  | n + 1 => tmStep (tm n)

private lemma length_tmStep (w : List Bool) : (tmStep w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have h1 : tmStep (a :: t) = phi a ++ tmStep t := rfl
    rw [h1, List.length_append, ih]
    cases a <;> simp [phi] <;> omega

private lemma length_tm (n : ℕ) : (tm n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tm, length_tmStep, ih, pow_succ, mul_comm]

private lemma getElem_tmStep_even (w : List Bool) (p : ℕ) (hp : p < w.length) :
    (tmStep w)[2 * p]'(by rw [length_tmStep]; omega) = w[p] := by
  induction w generalizing p with
  | nil => exact absurd hp (Nat.not_lt_zero _)
  | cons a t ih =>
    cases p with
    | zero => cases a <;> rfl
    | succ q =>
      have hq : q < t.length := Nat.lt_of_succ_lt_succ hp
      have h1 : tmStep (a :: t) = phi a ++ tmStep t := rfl
      cases a <;> simp only [h1, phi, List.cons_append, List.nil_append,
        show 2 * (q + 1) = (2 * q + 1) + 1 by omega, List.getElem_cons_succ]
      · exact ih q hq
      · exact ih q hq

private lemma getElem_tmStep_odd (w : List Bool) (p : ℕ) (hp : p < w.length) :
    (tmStep w)[2 * p + 1]'(by rw [length_tmStep]; omega) = !w[p] := by
  induction w generalizing p with
  | nil => exact absurd hp (Nat.not_lt_zero _)
  | cons a t ih =>
    cases p with
    | zero => cases a <;> rfl
    | succ q =>
      have hq : q < t.length := Nat.lt_of_succ_lt_succ hp
      have h1 : tmStep (a :: t) = phi a ++ tmStep t := rfl
      cases a <;> simp only [h1, phi, List.cons_append, List.nil_append,
        show 2 * (q + 1) + 1 = (2 * q + 2) + 1 by omega, List.getElem_cons_succ]
      · exact ih q hq
      · exact ih q hq

private lemma tmStep_pair_ne (w : List Bool) (p : ℕ) (hp : p < w.length) :
    (tmStep w)[2 * p]'(by rw [length_tmStep]; omega) ≠
    (tmStep w)[2 * p + 1]'(by rw [length_tmStep]; omega) := by
  rw [getElem_tmStep_even w p hp, getElem_tmStep_odd w p hp]
  cases w[p] <;> decide

private def HasOverlap (w : List Bool) : Prop :=
  ∃ (i k : ℕ) (_ : 0 < k) (_ : i + 2 * k < w.length),
    ∀ j (hj : j ≤ k),
      w[i + j]'(by omega) = w[i + k + j]'(by omega)

private lemma not_hasOverlap_tm0 : ¬ HasOverlap (tm 0) := by
  rintro ⟨i, k, hk, hlen, _⟩
  simp [tm] at hlen
  omega

private lemma not_hasOverlap_tmStep {w : List Bool} (hw : ¬ HasOverlap w) :
    ¬ HasOverlap (tmStep w) := by
  rintro ⟨i, k, hk, hlen, heq⟩
  rw [length_tmStep] at hlen
  by_cases hke : k % 2 = 0
  · -- Even period k = 2 * m: pull back directly to w
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    apply hw
    refine ⟨i / 2, m, by omega, by omega, fun t ht => ?_⟩
    have h2t : 2 * t ≤ 2 * m := by omega
    by_cases hie : i % 2 = 0
    · have h1 := heq (2 * t) h2t
      have he1 : i + 2 * t = 2 * (i / 2 + t) := by omega
      have he2 : i + 2 * m + 2 * t = 2 * (i / 2 + m + t) := by omega
      have ha : (tmStep w)[i + 2 * t]'(by rw [length_tmStep]; omega) = w[i / 2 + t]'(by omega) := by
        simpa only [he1] using getElem_tmStep_even w (i / 2 + t) (by omega)
      have hb : (tmStep w)[i + 2 * m + 2 * t]'(by rw [length_tmStep]; omega) = w[i / 2 + m + t]'(by omega) := by
        simpa only [he2] using getElem_tmStep_even w (i / 2 + m + t) (by omega)
      rw [← ha, ← hb]
      exact h1
    · have h1 := heq (2 * t) h2t
      have he1 : i + 2 * t = 2 * (i / 2 + t) + 1 := by omega
      have he2 : i + 2 * m + 2 * t = 2 * (i / 2 + m + t) + 1 := by omega
      have ha : (tmStep w)[i + 2 * t]'(by rw [length_tmStep]; omega) = !w[i / 2 + t]'(by omega) := by
        simpa only [he1] using getElem_tmStep_odd w (i / 2 + t) (by omega)
      have hb : (tmStep w)[i + 2 * m + 2 * t]'(by rw [length_tmStep]; omega) = !w[i / 2 + m + t]'(by omega) := by
        simpa only [he2] using getElem_tmStep_odd w (i / 2 + m + t) (by omega)
      have hnot : (!w[i / 2 + t]'(by omega)) = (!w[i / 2 + m + t]'(by omega)) := by
        rw [← ha, ← hb]; exact h1
      exact Bool.not_inj hnot
  · -- Odd period k
    by_cases hk1 : k = 1
    · subst hk1
      have e0 := heq 0 (by omega)
      have e1 := heq 1 (by omega)
      by_cases hie : i % 2 = 0
      · have hne := tmStep_pair_ne w (i / 2) (by omega)
        have hi0 : 2 * (i / 2) = i + 0 := by omega
        have hi1 : 2 * (i / 2) + 1 = i + 1 + 0 := by omega
        exact hne (by simpa only [hi0, hi1] using e0)
      · have hne := tmStep_pair_ne w (i / 2 + 1) (by omega)
        have hi0 : 2 * (i / 2 + 1) = i + 1 := by omega
        have hi1 : 2 * (i / 2 + 1) + 1 = i + 1 + 1 := by omega
        exact hne (by simpa only [hi0, hi1] using e1)
    · by_cases hk3 : k = 3
      · subst hk3
        have e0 := heq 0 (by omega)
        have e1 := heq 1 (by omega)
        have e2 := heq 2 (by omega)
        have e3 := heq 3 (by omega)
        by_cases hie : i % 2 = 0
        · have ne01 : (tmStep w)[i + 0]'(by rw [length_tmStep]; omega) ≠
              (tmStep w)[i + 1]'(by rw [length_tmStep]; omega) := by
            have := tmStep_pair_ne w (i / 2) (by omega)
            simpa only [show 2 * (i / 2) = i + 0 by omega, show 2 * (i / 2) + 1 = i + 1 by omega] using this
          have ne23 : (tmStep w)[i + 2]'(by rw [length_tmStep]; omega) ≠
              (tmStep w)[i + 3 + 0]'(by rw [length_tmStep]; omega) := by
            have := tmStep_pair_ne w (i / 2 + 1) (by omega)
            simpa only [show 2 * (i / 2 + 1) = i + 2 by omega, show 2 * (i / 2 + 1) + 1 = i + 3 + 0 by omega] using this
          have ne45 : (tmStep w)[i + 3 + 1]'(by rw [length_tmStep]; omega) ≠
              (tmStep w)[i + 3 + 2]'(by rw [length_tmStep]; omega) := by
            have := tmStep_pair_ne w (i / 2 + 2) (by omega)
            simpa only [show 2 * (i / 2 + 2) = i + 3 + 1 by omega, show 2 * (i / 2 + 2) + 1 = i + 3 + 2 by omega] using this
          rw [← e0] at ne23
          rw [← e1, ← e2] at ne45
          generalize (tmStep w)[i + 0]'(by rw [length_tmStep]; omega) = b0 at ne01 ne23
          generalize (tmStep w)[i + 1]'(by rw [length_tmStep]; omega) = b1 at ne01 ne45
          generalize (tmStep w)[i + 2]'(by rw [length_tmStep]; omega) = b2 at ne23 ne45
          cases b0 <;> cases b1 <;> cases b2 <;> simp at ne01 ne23 ne45
        · have ne12 : (tmStep w)[i + 1]'(by rw [length_tmStep]; omega) ≠
              (tmStep w)[i + 2]'(by rw [length_tmStep]; omega) := by
            have := tmStep_pair_ne w (i / 2 + 1) (by omega)
            simpa only [show 2 * (i / 2 + 1) = i + 1 by omega, show 2 * (i / 2 + 1) + 1 = i + 2 by omega] using this
          have ne34 : (tmStep w)[i + 3 + 0]'(by rw [length_tmStep]; omega) ≠
              (tmStep w)[i + 3 + 1]'(by rw [length_tmStep]; omega) := by
            have := tmStep_pair_ne w (i / 2 + 2) (by omega)
            simpa only [show 2 * (i / 2 + 2) = i + 3 + 0 by omega, show 2 * (i / 2 + 2) + 1 = i + 3 + 1 by omega] using this
          have ne56 : (tmStep w)[i + 3 + 2]'(by rw [length_tmStep]; omega) ≠
              (tmStep w)[i + 3 + 3]'(by rw [length_tmStep]; omega) := by
            have := tmStep_pair_ne w (i / 2 + 3) (by omega)
            simpa only [show 2 * (i / 2 + 3) = i + 3 + 2 by omega, show 2 * (i / 2 + 3) + 1 = i + 3 + 3 by omega] using this
          rw [← e0, ← e1] at ne34
          rw [← e2, ← e3] at ne56
          have e03 : (tmStep w)[i + 3]'(by rw [length_tmStep]; omega) =
              (tmStep w)[i + 0]'(by rw [length_tmStep]; omega) := e0.symm
          rw [e03] at ne56
          generalize (tmStep w)[i + 0]'(by rw [length_tmStep]; omega) = b0 at ne34 ne56
          generalize (tmStep w)[i + 1]'(by rw [length_tmStep]; omega) = b1 at ne12 ne34
          generalize (tmStep w)[i + 2]'(by rw [length_tmStep]; omega) = b2 at ne12 ne56
          cases b0 <;> cases b1 <;> cases b2 <;> simp at ne12 ne34 ne56
      · -- k ≥ 5 odd: forces 3 consecutive equal bits in w!
        have hk5 : 5 ≤ k := by omega
        let q := (i + 1) / 2
        let r := q + k / 2
        have h2q_ge : i ≤ 2 * q := by omega
        have h2q_le : 2 * q + 3 ≤ i + k := by omega
        have h1_eq : w[r]'(by omega) = w[r + 1]'(by omega) := by
          have ne_q := tmStep_pair_ne w q (by omega)
          have h0 := heq (2 * q - i) (by omega)
          have h1 := heq (2 * q + 1 - i) (by omega)
          have idx0 : i + (2 * q - i) = 2 * q := by omega
          have idx1 : i + (2 * q + 1 - i) = 2 * q + 1 := by omega
          have idx2 : i + k + (2 * q - i) = 2 * r + 1 := by omega
          have idx3 : i + k + (2 * q + 1 - i) = 2 * (r + 1) := by omega
          have ha : (tmStep w)[2 * q]'(by rw [length_tmStep]; omega) = !w[r]'(by omega) := by
            have := getElem_tmStep_odd w r (by omega)
            rw [← this]; simpa only [idx0, idx2] using h0
          have hb : (tmStep w)[2 * q + 1]'(by rw [length_tmStep]; omega) = w[r + 1]'(by omega) := by
            have := getElem_tmStep_even w (r + 1) (by omega)
            rw [← this]; simpa only [idx1, idx3] using h1
          rw [ha, hb] at ne_q
          cases hwr : w[r]'(by omega) <;> cases hwr1 : w[r + 1]'(by omega) <;> simp_all
        have h2_eq : w[r + 1]'(by omega) = w[r + 2]'(by omega) := by
          have ne_q := tmStep_pair_ne w (q + 1) (by omega)
          have h0 := heq (2 * (q + 1) - i) (by omega)
          have h1 := heq (2 * (q + 1) + 1 - i) (by omega)
          have idx0 : i + (2 * (q + 1) - i) = 2 * (q + 1) := by omega
          have idx1 : i + (2 * (q + 1) + 1 - i) = 2 * (q + 1) + 1 := by omega
          have idx2 : i + k + (2 * (q + 1) - i) = 2 * (r + 1) + 1 := by omega
          have idx3 : i + k + (2 * (q + 1) + 1 - i) = 2 * (r + 2) := by omega
          have ha : (tmStep w)[2 * (q + 1)]'(by rw [length_tmStep]; omega) = !w[r + 1]'(by omega) := by
            have := getElem_tmStep_odd w (r + 1) (by omega)
            rw [← this]; simpa only [idx0, idx2] using h0
          have hb : (tmStep w)[2 * (q + 1) + 1]'(by rw [length_tmStep]; omega) = w[r + 2]'(by omega) := by
            have := getElem_tmStep_even w (r + 2) (by omega)
            rw [← this]; simpa only [idx1, idx3] using h1
          rw [ha, hb] at ne_q
          cases hwr1 : w[r + 1]'(by omega) <;> cases hwr2 : w[r + 2]'(by omega) <;> simp_all
        apply hw
        refine ⟨r, 1, by omega, by omega, fun j hj => ?_⟩
        interval_cases j
        · exact h1_eq
        · exact h2_eq

private lemma not_hasOverlap_tm (n : ℕ) : ¬ HasOverlap (tm n) := by
  induction n with
  | zero => exact not_hasOverlap_tm0
  | succ n ih => exact not_hasOverlap_tmStep ih

private def enc (b : Bool) : Fin 2 × Bool :=
  (if b then 1 else 0, true)

private lemma enc_injective : Function.Injective enc := by
  intro a b h
  cases a <;> cases b <;> simp [enc] at h ⊢

private lemma reduce_map_enc (w : List Bool) :
    FreeGroup.reduce (w.map enc) = w.map enc := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, FreeGroup.reduce.cons, ih]
    cases t with
    | nil => rfl
    | cons b t' =>
      simp [enc]

private lemma toWord_mk_map_enc (w : List Bool) :
    (FreeGroup.mk (w.map enc)).toWord = w.map enc := by
  rw [FreeGroup.toWord_mk, reduce_map_enc]

private lemma tm_cube_free (n : ℕ) :
    ∀ B : List (Fin 2 × Bool), B ≠ [] →
      ¬ (List.replicate 3 B).flatten <:+: (FreeGroup.mk ((tm n).map enc)).toWord := by
  rw [toWord_mk_map_enc]
  intro B hB hsub
  obtain ⟨p, s, hps⟩ := hsub
  have hrep : (List.replicate 3 B).flatten = B ++ B ++ B := by simp [List.append_assoc]
  rw [hrep] at hps
  have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
  apply not_hasOverlap_tm n
  refine ⟨p.length, B.length, hBpos, ?_, fun j hj => ?_⟩
  · have hlen := congrArg List.length hps
    simp only [List.length_append, List.length_map] at hlen
    omega
  · have hget (idx : ℕ) (hidx : idx < (tm n).length) :
        ((tm n).map enc)[idx]'(by simp [hidx]) = enc ((tm n)[idx]'hidx) := List.getElem_map _
    apply enc_injective
    rw [← hget (p.length + j) (by
      have hlen := congrArg List.length hps
      simp only [List.length_append, List.length_map] at hlen; omega),
      ← hget (p.length + B.length + j) (by
      have hlen := congrArg List.length hps
      simp only [List.length_append, List.length_map] at hlen; omega)]
    have hps' : ∀ idx (h1 : idx < (p ++ (B ++ B ++ B) ++ s).length) (h2 : idx < ((tm n).map enc).length),
        ((tm n).map enc)[idx]'h2 = (p ++ (B ++ B ++ B) ++ s)[idx]'h1 := by
      intro idx h1 h2
      have hopt : ((tm n).map enc)[idx]? = (p ++ (B ++ B ++ B) ++ s)[idx]? := by rw [hps]
      rw [List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1] at hopt
      exact Option.some.inj hopt
    rw [hps' (p.length + j) (by simp; omega) _, hps' (p.length + B.length + j) (by simp; omega) _]
    by_cases hlt : j < B.length
    · simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right p.length j),
        Nat.add_sub_cancel_left,
        List.getElem_append_left hlt]
      have hge1 : p.length ≤ p.length + B.length + j := by omega
      have hsub1 : p.length + B.length + j - p.length = B.length + j := by omega
      rw [List.getElem_append_right hge1]
      simp only [hsub1, List.getElem_append_right (Nat.le_add_right B.length j),
        Nat.add_sub_cancel_left, List.getElem_append_left hlt]
    · have hj_eq : j = B.length := by omega
      subst hj_eq
      simp only [List.append_assoc]
      have hge1 : p.length ≤ p.length + B.length := by omega
      have hsub1 : p.length + B.length - p.length = B.length := by omega
      rw [List.getElem_append_right hge1]
      simp only [hsub1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_append_left hBpos]
      have hge2 : p.length ≤ p.length + B.length + B.length := by omega
      have hsub2 : p.length + B.length + B.length - p.length = B.length + B.length := by omega
      rw [List.getElem_append_right hge2]
      simp only [hsub2, List.getElem_append_right (Nat.le_add_right B.length B.length),
        Nat.add_sub_cancel_left, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_append_left hBpos]

theorem prove_h1 :
    Set.Infinite {x : FreeGroup (Fin 2) |
      ∀ B : List (Fin 2 × Bool), B ≠ [] → ¬ (List.replicate 3 B).flatten <:+: x.toWord} := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => FreeGroup.mk ((tm n).map enc)) ?_ ?_
  · intro m n h
    have hlen := congrArg (fun x : FreeGroup (Fin 2) => x.toWord.length) h
    simp only [toWord_mk_map_enc, List.length_map, length_tm] at hlen
    exact Nat.pow_right_injective (by norm_num) hlen
  · intro n
    exact tm_cube_free n

end BurnsideThueMorse

theorem OMA.solution : OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R2.H1 :=
  BurnsideThueMorse.prove_h1
