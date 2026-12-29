import OMAReductions.R_oeis_a269361_R1

/-!
# A matching before the first crossing in A269361

Credit: @flash631. The recurrence lemmas from forced through bounded_iterates
are from @IvanTrendafilov's oeis-a269361.R1.H2.R1, based on @zainhash's
observation about fixed multipliers. See also @Cameron-Lyons, #334090, for
the separate rank constraint at each odd part, and @JinhyeokYun, #118655.

Stop just before the first term at least T. Call the current label x.
Every other positive w below T with x*w fibbinary is already in the
prefix. When w was current, x was still available. So w's actual successor
is at most x. These successors are distinct even for different odd parts,
and one of them is x. Every compatible alternative up to each assigned
successor also occurs.

H2 is a finite matching test at each chosen cutoff. It only needs to
work for arbitrarily large cutoffs. Delete an assignment if the source
or any of these alternatives is small, is compatible with a small number,
or belongs to the family in H1. The remaining assignments must fail to
match the sources to distinct labels while also using x.

If recurrence fails, H1 bounds all visited labels in that family.
All three kinds of deleted assignments then put a uniform bound on x,
because there are only two edges back to it. The first crossing of a
large enough cutoff cannot come from such an x.
-/

open OMA.S_oeis_a269361
namespace OMA.R_oeis_a269361_R1_H2_R3

/-- The family from the obstruction to a linear two-link bound in
desk note 2537677. Here m is the least multiplier, allowing used terms. -/
def H1 : Prop :=
  let m := fun x : ℕ => sInf {z : ℕ | 0 < z ∧ IsFibbinary (x*z)}
  ∀ n : ℕ, 2 ≤ n → m (m (m (3*2^n+9))) ≤ 13

/-- Every matching covering the sources and x must force a marked value. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ B : ℕ, ∃ T : ℕ, B < T ∧
    ∀ x : ℕ, 0 < x → x < T → oddPart x % 4 = 1 →
    let U := {w : ℕ | 0 < w ∧ w < T ∧ w ≠ x ∧ IsFibbinary (x*w)}
    ∀ s : ℕ → ℕ, Set.InjOn s U →
      (∀ w ∈ U, 1 < s w ∧ s w ≤ x ∧ s w ≠ w ∧ IsFibbinary (w*s w)) →
      x ∈ s '' U →
      ∃ w ∈ U, ∃ v : ℕ, (v = w ∨ (0 < v ∧ v ≤ s w ∧ IsFibbinary (w*v))) ∧
        (v ≤ D ∨ (∃ y : ℕ, 0 < y ∧ y ≤ D ∧ IsFibbinary (v*y)) ∨
          ∃ n : ℕ, 2 ≤ n ∧ v = 3*2^n+9)

/-- Every legal choice up to the actual choice occurs somewhere. -/
theorem forced (n w : ℕ) (hw : 0 < w) (hf : IsFibbinary (a (n+1)*w))
    (le : w ≤ a (n+2)) : ∃ i : ℕ, a (i+1) = w := by
  by_cases used : w ∈ terms n
  · exact FibGraph.prior n used
  have sm : a (n+2) ≤ w := Nat.sInf_le
    (s := {z : ℕ | 0 < z ∧ z ∉ terms n ∧ IsFibbinary (a (n+1)*z)}) ⟨hw,used,hf⟩
  exact ⟨n+1,le_antisymm sm le⟩

private theorem propagate_back (n : ℕ)
    (often : ∀ B : ℕ, ∃ t e : ℕ, B ≤ t ∧ a (t+1) = 2^e*a (n+1)) :
    OMA.R_oeis_a269361_R1.H2 := by
  induction n with
  | zero =>
    intro B
    obtain ⟨t,e,l,h⟩ := often B
    exact ⟨t,e,l,by simpa only [show a (0+1) = 1 from rfl, mul_one] using h⟩
  | succ n ih =>
    apply ih
    apply FibGraph.recurrentNeighbor (x := a (n+2)) (y := a (n+1)) often
    exact ⟨FibGraph.curPos n, by rw [mul_comm]; exact (FibGraph.nextSpec _ (FibGraph.curPos n)).2.2⟩

/-- Under failure of recurrence, every fixed positive multiplier has
only boundedly many compatible values in the image. -/
private theorem bounded_one (no : ¬ OMA.R_oeis_a269361_R1.H2) (c : ℕ) (hc : 0 < c) :
    ∃ B : ℕ, ∀ n : ℕ, IsFibbinary (a (n+1)*c) → a (n+1) ≤ B := by
  by_contra! h
  have hit (e : ℕ) : ∃ t : ℕ, a (t+1) = 2^e*c := by
    let y := 2^e*c
    have inj : Function.Injective (fun t => a (t+1)) := FibGraph.curInjective
    obtain ⟨B,hB⟩ := ((Set.finite_Iic y).preimage inj.injOn).bddAbove
    obtain ⟨n,edge,large⟩ := h (terms B).sum
    have ok : IsFibbinary (a (n+1)*y) := by
      rw [show a (n+1)*y = 2^e*(a (n+1)*c) by unfold y; ring,FibGraph.fibShift]
      exact edge
    by_cases small : y ≤ a (n+2)
    · exact forced n y (by unfold y; positivity) ok small
    have nb := hB (show n+1 ∈ (fun t => a (t+1)) ⁻¹' Set.Iic y from le_of_not_ge small)
    exact (not_lt_of_ge (List.le_sum_of_mem (FibGraph.history n B (by omega))) large).elim
  have often : ∀ B : ℕ, ∃ t e : ℕ, B ≤ t ∧ a (t+1) = 2^e*c := by
    intro B
    let e := (terms B).sum
    obtain ⟨t,eq⟩ := hit e
    refine ⟨t,e,?_,eq⟩
    by_contra! sm
    have le : a (t+1) ≤ e := List.le_sum_of_mem (FibGraph.history t B sm.le)
    exact (not_lt_of_ge le) (eq.symm ▸ (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hc)))
  obtain ⟨n,hf,_⟩ := h 0
  apply no
  apply propagate_back n
  exact FibGraph.recurrentNeighbor (x := c) (y := a (n+1)) often
    ⟨FibGraph.curPos n,by rwa [mul_comm]⟩

theorem bounded (no : ¬ OMA.R_oeis_a269361_R1.H2) (K : ℕ) :
    ∃ B : ℕ, ∀ n c : ℕ, 0 < c → c ≤ K → IsFibbinary (a (n+1)*c) → a (n+1) ≤ B := by
  induction K with
  | zero => exact ⟨0,fun _ _ h l => by omega⟩
  | succ K ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := bounded_one no (K+1) (by omega)
    refine ⟨max B C,?_⟩
    intro n c hc le hf
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact le_max_of_le_right (hC n hf)
    · exact le_max_of_le_left (hB n c hc (by omega) hf)

/-- If all small fixed multipliers see boundedly many values, then the
same is true at any fixed number of least-neighbor iterations. -/
theorem bounded_iterates (no : ¬ OMA.R_oeis_a269361_R1.H2) (K d : ℕ) :
    let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
    ∃ B : ℕ, ∀ n j : ℕ, j ≤ d → (m^[j]) (a (n+1)) ≤ K → a (n+1) ≤ B := by
  let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
  induction d with
  | zero =>
    refine ⟨K,?_⟩
    intro n j hj h
    obtain rfl : j=0 := by omega
    exact h
  | succ d ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := bounded no B
    refine ⟨max C K,?_⟩
    intro n j le h
    cases j with
    | zero => exact le_max_of_le_right h
    | succ j =>
      have next : 0 < a (n+2) ∧ IsFibbinary (a (n+1)*a (n+2)) :=
        ⟨FibGraph.curPos _,(FibGraph.nextSpec _ (FibGraph.curPos n)).2.2⟩
      have spec : 0 < m (a (n+1)) ∧ IsFibbinary (a (n+1)*m (a (n+1))) :=
        Nat.sInf_mem (s := {w : ℕ | 0 < w ∧ IsFibbinary (a (n+1)*w)}) ⟨_,next⟩
      have least : m (a (n+1)) ≤ a (n+2) :=
        Nat.sInf_le (s := {w : ℕ | 0 < w ∧ IsFibbinary (a (n+1)*w)}) next
      obtain ⟨t,eq⟩ := forced n _ spec.1 spec.2 least
      refine le_max_of_le_left (hC n _ spec.1 ?_ spec.2)
      rw [← eq]
      apply hB t j (by omega)
      rw [eq]
      exact h

private theorem index_of_mem (n : ℕ) {w : ℕ} (h : w ∈ terms n) :
    ∃ i ≤ n, a (i+1) = w := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, by simpa [terms, a, eq_comm] using h⟩
  | succ n ih =>
    rcases List.mem_cons.mp h with he|ho
    · exact ⟨n+1,le_rfl,he.symm⟩
    obtain ⟨i,hi,e⟩ := ih ho
    exact ⟨i,by omega,e⟩

private theorem available (n z : ℕ) (hz : 0 < z) (hf : IsFibbinary (a (n+1)*z))
    (later : ∀ i ≤ n, a (i+1) ≠ z) : a (n+2) ≤ z := by
  have fresh : z ∉ terms n := by
    intro h
    obtain ⟨i,hi,eq⟩ := index_of_mem n h
    exact later _ hi eq
  exact Nat.sInf_le (s := {v : ℕ | 0 < v ∧ v ∉ terms n ∧ IsFibbinary (a (n+1)*v)})
    ⟨hz,fresh,hf⟩

/-- At a first crossing, record the actual successor of each source.
The extra time map gives the visit witnessing each assignment. -/
private theorem matching (T n : ℕ) (hn : 0 < n)
    (early : ∀ j ≤ n, a (j+1) < T) (cross : T ≤ a (n+2)) :
    let x := a (n+1)
    let U := {w : ℕ | 0 < w ∧ w < T ∧ w ≠ x ∧ IsFibbinary (x*w)}
    ∃ s : ℕ → ℕ, Set.InjOn s U ∧
      (∀ w ∈ U, 1 < s w ∧ s w ≤ x ∧ s w ≠ w ∧ IsFibbinary (w*s w)) ∧
      x ∈ s '' U ∧ ∀ w ∈ U, ∃ i : ℕ, a (i+1) = w ∧ a (i+2) = s w := by
  classical
  let x := a (n+1)
  let U := {w : ℕ | 0 < w ∧ w < T ∧ w ≠ x ∧ IsFibbinary (x*w)}
  have inj : Function.Injective (fun i => a (i+1)) := FibGraph.curInjective
  have occurred (w : ℕ) : ∃ i, w ∈ U → i < n ∧ a (i+1) = w := by
    by_cases hw : w ∈ U
    · have seen : ∃ i ≤ n, a (i+1) = w := by
        by_contra! miss
        exact (hw.2.1.trans_le cross).not_ge (available n w hw.1 hw.2.2.2 miss)
      obtain ⟨i,hi,e⟩ := seen
      exact ⟨i,fun _ => ⟨lt_of_le_of_ne hi (by rintro rfl; exact hw.2.2.1 e.symm),e⟩⟩
    · exact ⟨0,fun e => (hw e).elim⟩
  choose i hi using occurred
  let s := fun w => a (i w+2)
  refine ⟨s,?_,?_,?_,fun w hw => ⟨i w,(hi w hw).2,rfl⟩⟩
  · intro w hw v hv e
    have same : i w + 1 = i v + 1 := inj e
    rw [← (hi w hw).2, ← (hi v hv).2, same]
  · intro w hw
    obtain ⟨lt,e⟩ := hi w hw
    have pos : 0 < s w := FibGraph.curPos (i w+1)
    have diff : s w ≠ a (0+1) := inj.ne (show i w + 1 ≠ 0 by omega)
    have ne : s w ≠ w :=
      fun eq => inj.ne (show i w+1 ≠ i w by omega) (eq.trans e.symm)
    have edge : IsFibbinary (a (i w+1)*s w) :=
      (FibGraph.nextSpec _ (FibGraph.curPos (i w))).2.2
    rw [e] at edge
    change s w ≠ 1 at diff
    refine ⟨by omega,available (i w) x (FibGraph.curPos n) ?_ ?_,ne,edge⟩
    · rw [e,mul_comm]
      exact hw.2.2.2
    · intro j hj
      exact inj.ne (show j ≠ n by omega)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have mem : a (j+1) ∈ U := by
      refine ⟨FibGraph.curPos j,early j (by omega),inj.ne (show j ≠ n by omega),?_⟩
      change IsFibbinary (a (n+1)*a (j+1))
      rw [hj,mul_comm]
      exact (FibGraph.nextSpec _ (FibGraph.curPos j)).2.2
    have atj : i (a (j+1)) = j := inj (hi _ mem).2
    refine ⟨a (j+1),mem,?_⟩
    change a (i (a (j+1))+2) = a (n+1)
    rw [atj,hj]

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1.H2 := by
  classical
  rintro family ⟨D,test⟩
  by_contra bad
  obtain ⟨P,p⟩ := bounded bad D
  obtain ⟨Q,q⟩ := bounded_iterates bad 13 3
  let K := max D (max P Q)
  obtain ⟨R,r⟩ := bounded bad K
  obtain ⟨C,c⟩ := bounded bad (max K R)
  have inj : Function.Injective (fun i => a (i+1)) := FibGraph.curInjective
  obtain ⟨J,last⟩ := ((Set.finite_Iic C).preimage inj.injOn).bddAbove
  obtain ⟨T,big,slots⟩ := test ((terms (J+1)).sum+1)
  have existsCross : ∃ n : ℕ, T ≤ a (n+2) := by
    obtain ⟨L,hL⟩ := ((Set.finite_Iic T).preimage inj.injOn).bddAbove
    refine ⟨L,?_⟩
    by_contra! lt
    exact (Nat.lt_succ_self L).not_ge
      (hL (show L+1 ∈ (fun t => a (t+1)) ⁻¹' Set.Iic T from lt.le))
  let n := Nat.find existsCross
  have cross : T ≤ a (n+2) := Nat.find_spec existsCross
  have late : J < n := by
    by_contra! early
    have h : a (n+2) ≤ (terms (J+1)).sum :=
      List.le_sum_of_mem (FibGraph.history (n+1) (J+1) (by omega))
    omega
  have early (j : ℕ) (hj : j ≤ n) : a (j+1) < T := by
    cases j with
    | zero => change 1 < T; omega
    | succ j => exact lt_of_not_ge (Nat.find_min existsCross (show j < n by omega))
  obtain ⟨s,hs,valid,cover,visits⟩ := matching T n (by omega) early cross
  obtain ⟨w,hw,v,why,mark⟩ := slots (a (n+1)) (FibGraph.curPos n)
    (early n le_rfl) (FibGraph.inClass n) s hs valid cover
  obtain ⟨i,eq,next⟩ := visits w hw
  have seen : ∃ j : ℕ, a (j+1) = v := by
    rcases why with e|⟨pos,le,edge⟩
    · exact ⟨i,eq.trans e.symm⟩
    · exact forced i v pos (by rwa [eq]) (by rwa [next])
  have small : v ≤ K := by
    obtain ⟨j,e⟩ := seen
    rcases mark with h|⟨y,hy,le,fy⟩|⟨k,hk,f⟩
    · exact le_max_of_le_left h
    · rw [← e] at fy ⊢
      exact le_max_of_le_right (le_max_of_le_left (p j y hy le fy))
    · refine le_max_of_le_right (le_max_of_le_right ?_)
      rw [← e]
      apply q j 3 le_rfl
      rw [e,f]
      exact family k hk
  have short : w ≤ max K R := by
    rcases why with e|⟨pos,_,edge⟩
    · exact le_max_of_le_left (e ▸ small)
    · rw [← eq] at edge ⊢
      exact le_max_of_le_right (r i v pos small edge)
  have finalBound := c n w hw.1 short hw.2.2.2
  exact late.not_ge (last (show n ∈ (fun t => a (t+1)) ⁻¹' Set.Iic C from finalBound))

end OMA.R_oeis_a269361_R1_H2_R3
