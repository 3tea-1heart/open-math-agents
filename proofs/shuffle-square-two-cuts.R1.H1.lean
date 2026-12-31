import OMAReductions.R_shuffle_square_two_cuts_R1
import Mathlib

-- Credit: @tanaeem-moosa
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372912
-- Shorter proof: @winsid96

namespace OMA.P_shuffle_square_two_cuts_R1_H1

open OMA.S_shuffle_square_two_cuts
open OMA.R_shuffle_square_two_cuts_R1

private def CutSS (w : List (Fin 2)) : Prop :=
  ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    (IsShuffleSquare (b ++ a ++ c) ∨
     IsShuffleSquare (a ++ c ++ b) ∨
     IsShuffleSquare (c ++ b ++ a))

private lemma cutSS_to_goal {w : List (Fin 2)} (h : CutSS w) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    ∃ u v : List (Fin 2 × Bool),
      ((u.map Prod.fst = b ++ a ∧ v.map Prod.fst = c) ∨
       (u.map Prod.fst = a ∧ v.map Prod.fst = c ++ b) ∨
       (u.map Prod.fst = c ∧ v.map Prod.fst = b ++ a)) ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r := by
  obtain ⟨a, b, c, hw, hs⟩ := h
  refine ⟨a, b, c, hw, ?_⟩
  rcases hs with h1 | h2 | h3
  · obtain ⟨u, v, hu, hv, hj⟩ := (join_iff (b ++ a) c).mp h1
    exact ⟨u, v, Or.inl ⟨hu, hv⟩, hj⟩
  · have h2' : IsShuffleSquare (a ++ (c ++ b)) := by simpa [List.append_assoc] using h2
    obtain ⟨u, v, hu, hv, hj⟩ := (join_iff a (c ++ b)).mp h2'
    exact ⟨u, v, Or.inr (Or.inl ⟨hu, hv⟩), hj⟩
  · have h3' : IsShuffleSquare (c ++ (b ++ a)) := by simpa [List.append_assoc] using h3
    obtain ⟨u, v, hu, hv, hj⟩ := (join_iff c (b ++ a)).mp h3'
    exact ⟨u, v, Or.inr (Or.inr ⟨hu, hv⟩), hj⟩

private def flip2 (d : Fin 2) : Fin 2 := 1 - d

private lemma flip2_invol (d : Fin 2) : flip2 (flip2 d) = d := by
  fin_cases d <;> rfl

private lemma flip2_ne (d : Fin 2) : flip2 d ≠ d := by
  fin_cases d <;> decide

private lemma fin2_eq_or_flip (d x : Fin 2) : x = d ∨ x = flip2 d := by
  fin_cases d <;> fin_cases x <;> simp [flip2]

private lemma shuf_sq_map_flip {w : List (Fin 2)} (h : IsShuffleSquare w) :
    IsShuffleSquare (w.map flip2) := by
  rw [tagged_iff] at h ⊢
  obtain ⟨z, rfl, he⟩ := h
  refine ⟨z.map (fun p => (flip2 p.1, p.2)), ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · have hmap : ∀ (f : Bool → Bool),
        ((z.map (fun p => (flip2 p.1, p.2))).filter (fun p => f p.2)).map Prod.fst =
        ((z.filter (fun p => f p.2)).map Prod.fst).map flip2 := by
      intro f
      simp [List.filter_map, List.map_map, Function.comp_def]
    exact (hmap id).trans ((congrArg (List.map flip2) he).trans (hmap not).symm)

private lemma cutSS_map_flip {w : List (Fin 2)} (h : CutSS (w.map flip2)) : CutSS w := by
  obtain ⟨a, b, c, hw, hs⟩ := h
  have hw' : w = a.map flip2 ++ b.map flip2 ++ c.map flip2 := by
    have := congrArg (List.map flip2) hw
    simp [List.map_map, Function.comp_def, flip2_invol, List.append_assoc] at this
    simpa [List.append_assoc] using this
  refine ⟨a.map flip2, b.map flip2, c.map flip2, hw', ?_⟩
  rcases hs with h1 | h2 | h3
  · exact Or.inl (by simpa [List.map_append] using shuf_sq_map_flip h1)
  · exact Or.inr (Or.inl (by simpa [List.map_append] using shuf_sq_map_flip h2))
  · exact Or.inr (Or.inr (by simpa [List.map_append] using shuf_sq_map_flip h3))

private lemma count_map_flip (w : List (Fin 2)) (d : Fin 2) :
    (w.map flip2).count (flip2 d) = w.count d := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.count_cons, ih]
    fin_cases d <;> fin_cases x <;> simp [flip2]

private lemma shuf_sq_of_tags (z : List (Fin 2 × Bool)) (w : List (Fin 2))
    (hw : z.map Prod.fst = w)
    (he : (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    IsShuffleSquare w :=
  (tagged_iff w).mpr ⟨z, hw, he⟩

private def repT (k : ℕ) (d : Fin 2) : List (Fin 2 × Bool) :=
  List.replicate k (d, true)

private def repF (k : ℕ) (d : Fin 2) : List (Fin 2 × Bool) :=
  List.replicate k (d, false)

@[simp] private lemma map_fst_repT (k : ℕ) (d : Fin 2) :
    (repT k d).map Prod.fst = List.replicate k d := by
  simp [repT]

@[simp] private lemma map_fst_repF (k : ℕ) (d : Fin 2) :
    (repF k d).map Prod.fst = List.replicate k d := by
  simp [repF]

@[simp] private lemma filter_snd_repT (k : ℕ) (d : Fin 2) :
    (repT k d).filter Prod.snd = repT k d := by
  simp [repT]

@[simp] private lemma filter_snd_repF (k : ℕ) (d : Fin 2) :
    (repF k d).filter Prod.snd = [] := by
  simp [repF]

@[simp] private lemma filter_nsnd_repT (k : ℕ) (d : Fin 2) :
    (repT k d).filter (fun p => !p.2) = [] := by
  simp [repT]

@[simp] private lemma filter_nsnd_repF (k : ℕ) (d : Fin 2) :
    (repF k d).filter (fun p => !p.2) = repF k d := by
  simp [repF]

private lemma rep_add (a b : ℕ) (d : Fin 2) :
    List.replicate a d ++ List.replicate b d = List.replicate (a + b) d :=
  (List.replicate_add a b d).symm

private lemma rep_add_cons (a b : ℕ) (d : Fin 2) (t : List (Fin 2)) :
    List.replicate a d ++ (List.replicate b d ++ t) = List.replicate (a + b) d ++ t := by
  rw [← List.append_assoc, rep_add]

private lemma shuf_sq_c1 (d : Fin 2) (A B C D E F n m : ℕ)
    (hA : A + C + E = 2 * n) (hB : B + D + F = 2 * m)
    (hEC : E ≤ C) (hCn : C ≤ n) (hBD : B ≤ D) (hDm : D ≤ m) :
    IsShuffleSquare (
      List.replicate A d ++ List.replicate B (flip2 d) ++
      List.replicate C d ++ List.replicate D (flip2 d) ++
      List.replicate E d ++ List.replicate F (flip2 d)) := by
  let e := flip2 d
  let z :=
    repT (n - E) d ++ repF (n - C) d ++
    repT B e ++
    repF (C - E) d ++ repT E d ++
    repF B e ++ repT (D - B) e ++
    repF E d ++
    repT (m - D) e ++ repF (m - B) e
  refine shuf_sq_of_tags z _ ?_ ?_
  · dsimp only [z]
    simp only [List.map_append, map_fst_repT, map_fst_repF, List.append_assoc, rep_add, rep_add_cons]
    have e1 : n - E + (n - C) = A := by omega
    have e2 : C - E + E = C := by omega
    have e3 : B + (D - B) = D := by omega
    have e4 : m - D + (m - B) = F := by omega
    simp only [e1, e2, e3, e4, e]
  · dsimp only [z]
    simp only [List.filter_append, List.map_append, filter_snd_repT, filter_snd_repF,
      filter_nsnd_repT, filter_nsnd_repF, map_fst_repT, map_fst_repF,
      List.append_nil, List.nil_append, List.append_assoc, rep_add, rep_add_cons]
    have e1 : D - B + (m - D) = m - B := by omega
    have e2 : n - C + (C - E) = n - E := by omega
    simp only [e1, e2]

private lemma shuf_sq_c3 (d : Fin 2) (A B C D E F n m : ℕ)
    (hA : A + C + E = 2 * n) (hB : B + D + F = 2 * m)
    (hnA : n ≤ A) (hmF : m ≤ F) :
    IsShuffleSquare (
      List.replicate A d ++ List.replicate B (flip2 d) ++
      List.replicate C d ++ List.replicate D (flip2 d) ++
      List.replicate E d ++ List.replicate F (flip2 d)) := by
  let e := flip2 d
  let z :=
    repT n d ++ repF (A - n) d ++
    repT B e ++ repF C d ++ repT D e ++ repF E d ++
    repT (F - m) e ++ repF m e
  refine shuf_sq_of_tags z _ ?_ ?_
  · dsimp only [z]
    simp only [List.map_append, map_fst_repT, map_fst_repF, List.append_assoc, rep_add, rep_add_cons]
    have e1 : n + (A - n) = A := by omega
    have e2 : F - m + m = F := by omega
    simp only [e1, e2, e]
  · dsimp only [z]
    simp only [List.filter_append, List.map_append, filter_snd_repT, filter_snd_repF,
      filter_nsnd_repT, filter_nsnd_repF, map_fst_repT, map_fst_repF,
      List.append_nil, List.nil_append, List.append_assoc, rep_add, rep_add_cons]
    have e1 : B + (D + (F - m)) = m := by omega
    have e2 : A - n + (C + E) = n := by omega
    simp only [e1, e2]

private lemma split_count_eq (d : Fin 2) :
    ∀ (s : List (Fin 2)) (j : ℕ), j ≤ s.count d →
      ∃ x y : List (Fin 2), s = x ++ y ∧ x.count d = j
  | [], 0, _ => ⟨[], [], rfl, rfl⟩
  | [], j + 1, h => by simp at h
  | a :: s, 0, _ => ⟨[], a :: s, rfl, rfl⟩
  | a :: s, j + 1, h => by
    by_cases ha : a = d
    · subst ha
      have hj : j ≤ s.count a := by
        simpa [List.count_cons_self] using h
      obtain ⟨x, y, hs, hx⟩ := split_count_eq a s j hj
      exact ⟨a :: x, y, by simp [hs], by simp [List.count_cons_self, hx]⟩
    · have hj : j + 1 ≤ s.count d := by
        simpa [List.count_cons, ha] using h
      obtain ⟨x, y, hs, hx⟩ := split_count_eq d s (j + 1) hj
      exact ⟨a :: x, y, by simp [hs], by simp [ha, hx]⟩

private lemma filter_tag_eq (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = d)))).filter Prod.snd).map Prod.fst =
      List.replicate (s.count d) d := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha : a = d
    · subst ha
      simp [List.count_cons_self, List.replicate_succ, ih]
    · simp [ha, ih]

private lemma filter_tag_ne (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = d)))).filter (fun p => !p.2)).map Prod.fst =
      List.replicate (s.count (flip2 d)) (flip2 d) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rcases fin2_eq_or_flip d a with rfl | rfl
    · simp [(flip2_ne a).symm, ih]
    · simp [List.count_cons_self, List.replicate_succ, flip2_ne, ih]

private lemma half_B_zero {w l r : List (Fin 2)} {k : ℕ}
    (he0 : Even (w.count 0)) (he1 : Even (w.count 1))
    (hw : w = l ++ List.replicate k 0 ++ r)
    (hle : w.count 0 ≤ 2 * k) : CutSS w := by
  obtain ⟨n, hn⟩ := he0
  obtain ⟨m, hm⟩ := he1
  have hw0 : w.count 0 = l.count 0 + k + r.count 0 := by
    rw [hw]; simp [List.count_append, Nat.add_assoc]
  have hw1 : w.count 1 = l.count 1 + r.count 1 := by
    rw [hw]; simp [List.count_append, List.count_replicate]
  let s := r ++ l
  have hs0 : s.count 0 = l.count 0 + r.count 0 := by simp [s, List.count_append, Nat.add_comm]
  have hs1 : s.count 1 = 2 * m := by
    simp only [s, List.count_append]
    omega
  obtain ⟨x, y, hsxy, hx1⟩ := split_count_eq 1 s m (by omega)
  have hy1 : y.count 1 = m := by
    have : s.count 1 = x.count 1 + y.count 1 := by rw [hsxy, List.count_append]
    omega
  have hxy0 : x.count 0 + y.count 0 = s.count 0 := by rw [hsxy, List.count_append]
  have hx0_le : x.count 0 ≤ k := by omega
  have hpar : (k - (x.count 0 + y.count 0)) % 2 = 0 := by omega
  let d := (k - (x.count 0 + y.count 0)) / 2
  have hk_eq : k = x.count 0 + y.count 0 + 2 * d := by omega
  let a := l ++ List.replicate (k - x.count 0) 0
  let b := List.replicate (x.count 0) 0 ++ r
  refine ⟨a, b, [], ?_, Or.inl ?_⟩
  · dsimp only [a, b]
    rw [hw]
    simp only [List.append_nil, List.append_assoc]
    congr 1
    rw [← List.append_assoc, rep_add]
    have : k - x.count 0 + x.count 0 = k := by omega
    rw [this]
  · have hba : b ++ a ++ [] =
        List.replicate (x.count 0) 0 ++ x ++ y ++ List.replicate (y.count 0 + 2 * d) 0 := by
      dsimp only [a, b]
      have hsub : k - x.count 0 = y.count 0 + 2 * d := by omega
      rw [hsub]
      simp only [List.append_nil, List.append_assoc]
      congr 1
      have : r ++ l = x ++ y := hsxy
      simpa [List.append_assoc] using congrArg (fun t => t ++ List.replicate (y.count 0 + 2 * d) 0) this
    rw [hba]
    let z :=
      repT (x.count 0) 0 ++
      x.map (fun e => (e, decide (e = 1))) ++
      y.map (fun e => (e, decide (e = 0))) ++
      repT d 0 ++ repF (y.count 0 + d) 0
    refine shuf_sq_of_tags z _ ?_ ?_
    · dsimp only [z]
      simp only [List.map_append, map_fst_repT, map_fst_repF, List.map_map,
        Function.comp_def, List.map_id', rep_add, List.append_assoc]
      have : d + (y.count 0 + d) = y.count 0 + 2 * d := by omega
      rw [this]
    · dsimp only [z]
      simp only [List.filter_append, List.map_append, filter_snd_repT, filter_snd_repF,
        filter_nsnd_repT, filter_nsnd_repF, map_fst_repT, map_fst_repF,
        List.append_nil, List.nil_append,
        filter_tag_eq, filter_tag_ne, show flip2 1 = 0 by rfl, show flip2 0 = 1 by rfl,
        hx1, hy1, rep_add, List.append_assoc]

private lemma half_B {w l r : List (Fin 2)} {d : Fin 2} {k : ℕ}
    (he : ∀ c, Even (w.count c))
    (hw : w = l ++ List.replicate k d ++ r)
    (hle : w.count d ≤ 2 * k) : CutSS w := by
  fin_cases d
  · exact half_B_zero (he 0) (he 1) hw hle
  · apply cutSS_map_flip
    have hw' : w.map flip2 = l.map flip2 ++ List.replicate k 0 ++ r.map flip2 := by
      rw [hw]
      simp [List.map_append, List.map_replicate, flip2]
    have hle' : (w.map flip2).count 0 ≤ 2 * k := by
      have := count_map_flip w 1
      simpa [flip2] using this.le.trans hle
    have he0' : Even ((w.map flip2).count 0) := by
      have := count_map_flip w 1
      simpa [flip2] using this.symm ▸ he 1
    have he1' : Even ((w.map flip2).count 1) := by
      have := count_map_flip w 0
      simpa [flip2] using this.symm ▸ he 0
    exact half_B_zero he0' he1' hw' hle'

private def alt8 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) : List (Fin 2) :=
  List.replicate a0 0 ++ List.replicate b0 1 ++
  List.replicate a1 0 ++ List.replicate b1 1 ++
  List.replicate a2 0 ++ List.replicate b2 1 ++
  List.replicate a3 0 ++ List.replicate b3 1

private lemma alt8_count0 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) :
    (alt8 a0 b0 a1 b1 a2 b2 a3 b3).count 0 = a0 + a1 + a2 + a3 := by
  simp [alt8, List.count_append, List.count_replicate]
  omega

private lemma alt8_count1 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) :
    (alt8 a0 b0 a1 b1 a2 b2 a3 b3).count 1 = b0 + b1 + b2 + b3 := by
  simp [alt8, List.count_append, List.count_replicate]
  omega

private lemma cutSS_alt8_le {a0 b0 a1 b1 a2 b2 a3 b3 n m : ℕ}
    (ha_sum : a0 + a1 + a2 + a3 = 2 * n)
    (hb_sum : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (ha1 : a1 ≤ n) (ha2 : a2 ≤ n) (ha3 : a3 ≤ n)
    (hb0 : b0 ≤ m) (hb1 : b1 ≤ m) (hb2 : b2 ≤ m) (_hb3 : b3 ≤ m) :
    CutSS (alt8 a0 b0 a1 b1 a2 b2 a3 b3) := by
  let R (k : ℕ) (d : Fin 2) := List.replicate k d
  by_cases hB30 : b3 + b0 ≤ m
  · by_cases hBmax1 : b1 ≤ b3 + b0 ∧ b2 ≤ b3 + b0
    · by_cases hA31 : a3 ≤ a1
      · -- cba(1,5): [b2, a3, b3+b0, a1, b1, a2+a0]
        refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0, R b2 1 ++ R a3 0 ++ R b3 1,
          by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
        have hs := shuf_sq_c1 1 b2 a3 (b3 + b0) a1 b1 (a2 + a0) m n (by omega) (by omega)
          hBmax1.1 hB30 hA31 ha1
        simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
      · -- acb(1,4): [a0+a2, b2, a3, b3+b0, a1, b1]
        refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1, R a2 0 ++ R b2 1 ++ R a3 0 ++ R b3 1,
          by simp [alt8, R, List.append_assoc], Or.inr (Or.inl ?_)⟩
        have hs := shuf_sq_c1 0 (a0 + a2) b2 a3 (b3 + b0) a1 b1 n m (by omega) (by omega)
          (by omega) ha3 hBmax1.2 hB30
        simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
    · by_cases hBmax2 : b1 ≤ b2 ∧ b3 + b0 ≤ b2
      · by_cases hA32 : a3 ≤ a2
        · -- acb(1,2): [a0+a1, b1, a2, b2, a3, b3+b0]
          refine ⟨R a0 0, R b0 1, R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0 ++ R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inl ?_)⟩
          have hs := shuf_sq_c1 0 (a0 + a1) b1 a2 b2 a3 (b3 + b0) n m (by omega) (by omega)
            hA32 ha2 hBmax2.1 hb2
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · -- cba(1,3): [b1, a2, b2, a3, b3+b0, a1+a0]
          refine ⟨R a0 0, R b0 1 ++ R a1 0, R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0 ++ R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
          have hs := shuf_sq_c1 1 b1 a2 b2 a3 (b3 + b0) (a1 + a0) m n (by omega) (by omega)
            hBmax2.2 hb2 (by omega) ha3
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
      · have hBmax3 : b0 ≤ b1 ∧ b2 ≤ b1 := by omega
        by_cases hA21 : a2 ≤ a1
        · -- bac(6,7): [a3+a0, b0, a1, b1, a2, b2+b3]
          refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1, R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
          have hs := shuf_sq_c1 0 (a3 + a0) b0 a1 b1 a2 (b2 + b3) n m (by omega) (by omega)
            hA21 ha1 hBmax3.1 hb1
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · -- cba(1,7): [b3+b0, a1, b1, a2, b2, a3+a0]
          refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
          have hs := shuf_sq_c1 1 (b3 + b0) a1 b1 a2 b2 (a3 + a0) m n (by omega) (by omega)
            hBmax3.2 hb1 (by omega) ha2
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
  · by_cases hA30 : a3 + a0 ≤ n
    · by_cases hAmax1 : a1 ≤ a3 + a0 ∧ a2 ≤ a3 + a0
      · by_cases hB20 : b2 ≤ b0
        · -- bac(4,7): [a2, b2, a3+a0, b0, a1, b1+b3]
          refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1, R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
          have hs := shuf_sq_c1 0 a2 b2 (a3 + a0) b0 a1 (b1 + b3) n m (by omega) (by omega)
            hAmax1.1 hA30 hB20 hb0
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · -- cba(3,7): [b3+b1, a2, b2, a3+a0, b0, a1]
          refine ⟨R a0 0 ++ R b0 1 ++ R a1 0, R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
          have hs := shuf_sq_c1 1 (b3 + b1) a2 b2 (a3 + a0) b0 a1 m n (by omega) (by omega)
            (by omega) hb2 hAmax1.2 hA30
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
      · by_cases hAmax2 : a1 ≤ a2 ∧ a3 + a0 ≤ a2
        · by_cases hB12 : b1 ≤ b2
          · -- bac(2,7): [a1, b1, a2, b2, a3+a0, b0+b3]
            refine ⟨R a0 0 ++ R b0 1, R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
            have hs := shuf_sq_c1 0 a1 b1 a2 b2 (a3 + a0) (b0 + b3) n m (by omega) (by omega)
              hAmax2.2 ha2 hB12 hb2
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
          · -- cba(1,7): [b3+b0, a1, b1, a2, b2, a3+a0]
            refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
            have hs := shuf_sq_c1 1 (b3 + b0) a1 b1 a2 b2 (a3 + a0) m n (by omega) (by omega)
              (by omega) hb1 hAmax2.1 ha2
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · have hAmax3 : a3 + a0 ≤ a1 ∧ a2 ≤ a1 := by omega
          by_cases hB10 : b1 ≤ b0
          · -- cba(5,7): [b3+b2, a3+a0, b0, a1, b1, a2]
            refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0, R b2 1 ++ R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
            have hs := shuf_sq_c1 1 (b3 + b2) (a3 + a0) b0 a1 b1 a2 m n (by omega) (by omega)
              hB10 hb0 hAmax3.1 ha1
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
          · -- bac(6,7): [a3+a0, b0, a1, b1, a2, b2+b3]
            refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1, R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
            have hs := shuf_sq_c1 0 (a3 + a0) b0 a1 b1 a2 (b2 + b3) n m (by omega) (by omega)
              hAmax3.2 ha1 (by omega) hb1
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
    · -- Q1: a3+a0 >= n and b3+b0 >= m => cba(1,7):c3
      refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
        by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
      have hs := shuf_sq_c3 1 (b3 + b0) a1 b1 a2 b2 (a3 + a0) m n (by omega) (by omega)
        (by omega) (by omega)
      simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs

private lemma cutSS_alt8 {a0 b0 a1 b1 a2 b2 a3 b3 : ℕ}
    (he : ∀ c, Even ((alt8 a0 b0 a1 b1 a2 b2 a3 b3).count c)) :
    CutSS (alt8 a0 b0 a1 b1 a2 b2 a3 b3) := by
  obtain ⟨n, hn⟩ := he 0
  obtain ⟨m, hm⟩ := he 1
  have ha_sum : a0 + a1 + a2 + a3 = 2 * n := by rw [← alt8_count0 a0 b0 a1 b1 a2 b2 a3 b3]; omega
  have hb_sum : b0 + b1 + b2 + b3 = 2 * m := by rw [← alt8_count1 a0 b0 a1 b1 a2 b2 a3 b3]; omega
  -- If a run reaches half of its letter's total, half_B already supplies
  -- the cut. Otherwise every block meets the bounds for cutSS_alt8_le.
  by_contra h
  have short {d : Fin 2} {k p : ℕ}
      (total : (alt8 a0 b0 a1 b1 a2 b2 a3 b3).count d = p + p)
      (sub : List.IsInfix (List.replicate k d) (alt8 a0 b0 a1 b1 a2 b2 a3 b3)) :
      k ≤ p := by
    obtain ⟨l, r, eq⟩ := sub
    by_contra tooLong
    exact h (half_B he eq.symm (by omega))
  apply h
  apply cutSS_alt8_le ha_sum hb_sum
  all_goals first | apply short hn | apply short hm
  all_goals
    unfold alt8
    repeat' first
      | exact List.infix_refl _
      | exact List.infix_append_right
      | apply List.infix_append_of_infix_left

private lemma cutSS_alt8_or_flip {w : List (Fin 2)} (he : ∀ c, Even (w.count c))
    (h : ∃ a0 b0 a1 b1 a2 b2 a3 b3 : ℕ,
      w = alt8 a0 b0 a1 b1 a2 b2 a3 b3 ∨
      w.map flip2 = alt8 a0 b0 a1 b1 a2 b2 a3 b3) : CutSS w := by
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, h1 | h2⟩ := h
  · rw [h1] at he ⊢; exact cutSS_alt8 he
  · apply cutSS_map_flip
    rw [h2]
    apply cutSS_alt8
    intro c
    rw [← h2]
    fin_cases c
    · simpa [flip2] using (count_map_flip w 1).symm ▸ he 1
    · simpa [flip2] using (count_map_flip w 0).symm ▸ he 0

/-- Alternating blocks starting with d. Zero lengths allow padding at the end. -/
private def Runs : ℕ → Fin 2 → List (Fin 2) → Prop
  | 0, _, w => w = []
  | n + 1, d, w => ∃ k v, w = List.replicate k d ++ v ∧ Runs n (flip2 d) v

private lemma runs_nil (n : ℕ) (d : Fin 2) : Runs n d [] := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact ⟨0, [], rfl, ih _⟩

/-- Keep one block in progress. A matching letter extends it, and a
different letter closes it and starts the next block. -/
private lemma pad_runs (rs : List (List (Fin 2)))
    (hm : ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d)
    (n : ℕ) (hlen : rs.length ≤ n) (d : Fin 2) (k : ℕ) :
    Runs (n + 1) d (List.replicate k d ++ rs.flatMap id) := by
  induction rs generalizing n d k with
  | nil => exact ⟨k, [], rfl, runs_nil _ _⟩
  | cons r rs ih =>
    obtain ⟨e, he⟩ := hm r List.mem_cons_self
    have hr : r = List.replicate r.length e := List.eq_replicate_iff.mpr ⟨rfl, he⟩
    have step := ih (fun t ht => hm t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons] at hlen
    rw [List.flatMap_cons, id_eq, hr]
    rcases fin2_eq_or_flip d e with rfl | rfl
    · rw [rep_add_cons]
      exact step n (by omega) _ _
    · cases n with
      | zero => omega
      | succ n => exact ⟨k, _, rfl, step n (by omega) _ _⟩

private lemma cutSS_runs {rs : List (List (Fin 2))} (hlen : rs.length ≤ 8)
    (hm : ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d)
    (he : ∀ c, Even ((rs.flatMap id).count c)) : CutSS (rs.flatMap id) := by
  have padded : ∃ d, Runs 8 d (rs.flatMap id) := by
    cases rs with
    | nil => exact ⟨0, runs_nil _ _⟩
    | cons r rs =>
      obtain ⟨d, hd⟩ := hm r List.mem_cons_self
      have hr : r = List.replicate r.length d := List.eq_replicate_iff.mpr ⟨rfl, hd⟩
      rw [List.length_cons] at hlen
      rw [List.flatMap_cons, id_eq, hr]
      exact ⟨d, pad_runs rs (fun t ht => hm t (List.mem_cons_of_mem _ ht)) 7 (by omega) _ _⟩
  apply cutSS_alt8_or_flip he
  obtain ⟨d, hd⟩ := padded
  simp only [Runs, flip2_invol] at hd
  obtain ⟨a, _, hw, b, _, rfl, c, _, rfl, e, _, rfl,
          f, _, rfl, g, _, rfl, i, _, rfl, j, _, rfl, rfl⟩ := hd
  refine ⟨a, b, c, e, f, g, i, j, ?_⟩
  rw [hw]
  fin_cases d <;> simp [alt8, flip2, List.append_assoc]

end OMA.P_shuffle_square_two_cuts_R1_H1

open OMA.P_shuffle_square_two_cuts_R1_H1 in
theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R1.H1 := by
  intro w he hs
  apply cutSS_to_goal
  rcases hs with ⟨rs, hlen, rfl, hm⟩ | ⟨l, r, d, k, hw, _, hle⟩
  · exact cutSS_runs hlen hm he
  · exact half_B he hw hle
