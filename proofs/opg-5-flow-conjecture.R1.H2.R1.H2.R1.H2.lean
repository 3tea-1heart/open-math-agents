import OMAReductions.R_opg_5_flow_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Orient the edges by the sign of the given circulation. From the target of
the prescribed edge, grow a reachable set while recording paths as edge
sets. Their boundary identities telescope against any vertex potential.
The cut of a maximal reachable set has no outflow and hence no inflow.
-/
open Finset

private theorem directed {V E : Type} [Fintype V] [Fintype E]
    (s t : E → V) (w : E → ℤ) (hw : ∀ e, 0 ≤ w e)
    (balance : ∀ g : V → ℤ, ∑ e, w e * (g (t e) - g (s e)) = 0)
    (a : E) (ha : 0 < w a) :
    ∃ C : Finset E, a ∈ C ∧ (∀ e ∈ C, 0 < w e) ∧
      ∀ g : V → ℤ, ∑ e ∈ C, (g (t e) - g (s e)) = 0 := by
  classical
  let good (U : Finset V) := t a ∈ U ∧ ∀ x ∈ U, ∃ P : Finset E,
    (∀ e ∈ P, 0 < w e ∧ t e ∈ U ∧ e ≠ a) ∧
    ∀ g : V → ℤ, ∑ e ∈ P, (g (t e) - g (s e)) = g x - g (t a)
  have base : good {t a} := by
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨U,hU,maxU⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  have u := (mem_filter.mp hU).2
  have closed (e : E) (he : 0 < w e) (hs : s e ∈ U) : t e ∈ U := by
    by_contra out
    have ne : e ≠ a := by rintro rfl; exact out u.1
    have bigger : good (insert (t e) U) := by
      refine ⟨mem_insert_of_mem u.1, ?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | old
      · obtain ⟨P,hP,hg⟩ := u.2 _ hs
        have fresh : e ∉ P := fun h => out (hP e h).2.1
        refine ⟨insert e P, ?_, ?_⟩
        · intro f hf
          rcases mem_insert.mp hf with rfl | h
          · exact ⟨he, mem_insert_self .., ne⟩
          · obtain ⟨p,q,r⟩ := hP f h
            exact ⟨p,mem_insert_of_mem q,r⟩
        · intro g
          rw [sum_insert fresh, hg]
          ring
      · obtain ⟨P,hP,hg⟩ := u.2 y old
        exact ⟨P, fun f hf => ⟨(hP f hf).1, mem_insert_of_mem (hP f hf).2.1,
          (hP f hf).2.2⟩, hg⟩
    have le := maxU _ (mem_filter.mpr ⟨mem_univ _,bigger⟩)
    rw [card_insert_of_notMem out] at le
    omega
  have inside : s a ∈ U := by
    by_contra outside
    let g (v : V) : ℤ := if v ∈ U then 1 else 0
    have pos : 0 < ∑ e, w e * (g (t e) - g (s e)) := by
      apply sum_pos'
      · intro e _
        by_cases he : 0 < w e
        · apply mul_nonneg he.le
          by_cases h : s e ∈ U
          · simp [g,h,closed e he h]
          · simp [g,h]; split <;> norm_num
        · simp [show w e = 0 by have := hw e; omega]
      · exact ⟨a,mem_univ _,by simpa [g,u.1,outside] using ha⟩
    exact (balance g).not_gt pos
  obtain ⟨P,hP,hg⟩ := u.2 _ inside
  have fresh : a ∉ P := fun h => (hP a h).2.2 rfl
  refine ⟨insert a P,mem_insert_self ..,?_,?_⟩
  · intro e h
    rcases mem_insert.mp h with rfl | h
    · exact ha
    · exact (hP e h).1
  · intro g
    rw [sum_insert fresh,hg]
    ring

private theorem fibers {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t : E → V) (f : E → ℤ) (g : V → ℤ) :
    ∑ e, f e * g (t e) = ∑ v, (∑ e ∈ univ.filter (fun e => t e = v), f e) * g v := by
  rw [← sum_fiberwise univ t (fun e => f e * g (t e))]
  apply sum_congr rfl
  intro v _
  rw [sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R1_H2_R1_H2_R1.H2 := by
  classical
  intro V E _ _ _ tail head f flow a nonzero
  let s e := if f e < 0 then head e else tail e
  let t e := if f e < 0 then tail e else head e
  have bal (g : V → ℤ) : ∑ e, |f e| * (g (t e) - g (s e)) = 0 := by
    calc
      _ = ∑ e, (f e * g (head e) - f e * g (tail e)) := by
        apply sum_congr rfl
        intro e _
        by_cases h : f e < 0
        · rw [abs_of_neg h]
          simp only [s,t,if_pos h]
          ring
        · rw [abs_of_nonneg (le_of_not_gt h)]
          simp only [s,t,if_neg h]
          ring
      _ = 0 := by
        rw [sum_sub_distrib, fibers head, fibers tail, sub_eq_zero]
        exact sum_congr rfl fun v _ => by rw [flow]
  obtain ⟨C,ha,hC,hg⟩ := directed s t (fun e => |f e|) (fun _ => abs_nonneg _) bal a
    (abs_pos.mpr nonzero)
  let d (e : E) : ℤ := if e ∈ C then (if f e < 0 then -1 else 1) else 0
  refine ⟨d, by simp [d,ha]; split <;> norm_num, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ C
    · have hn := abs_pos.mp (hC e he)
      simp only [d,if_pos he]
      split <;> omega
    · exact Or.inl (if_neg he)
  · intro v
    let g (x : V) : ℤ := if x = v then 1 else 0
    have eq : ∑ e, (d e * g (head e) - d e * g (tail e)) = 0 := by
      rw [← hg g]
      have idC : C = univ.filter (fun x => x ∈ C) := by ext; simp
      conv_rhs => rw [idC, sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases h : e ∈ C
      · by_cases neg : f e < 0 <;> simp [d,s,t,h,neg] <;> ring
      · simp [d,h]
    rw [sum_sub_distrib, sub_eq_zero] at eq
    simpa [g, sum_filter] using eq
