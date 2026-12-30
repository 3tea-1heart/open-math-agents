import OMAReductions.R_oeis_a399903_R1

-- Reduction oeis-a399903.R1.H2.R1 of oeis-a399903.R1.H2
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# A finite capacity bound for missed sums in the greedy grasshopper barrycade

Source: https://oeis.org/A399903 and Dębski et al., arXiv:2609.18476,
Section 3.4, Conjecture 4. The parent reduction is due to @EN1AK.
See @billylubanski's note 2403364 on quiet windows, @vavo's notes
3182868 and 3183019 on missing differences, and @romechenko's earlier
observations on permanent misses, all on the Left to Solve boards.

Every row reaching column c must already have used many short differences,
possibly using its next entry when c is odd. We count a separate capacity
at every column. Rows touching a chosen set of vertices are charged once.
All other rows need distinct starting points for every selected difference.
The final reduction compares frequencies in [n,2n): individual windows
can fail the surplus test (for example, r = 1804 in finite computations).
-/

open Finset OMA.S_oeis_a399903
open scoped Classical
namespace OMA.R_oeis_a399903_R1_H2_R1

variable {rows cuts : ℕ → ℕ → ℕ}

private theorem next_sum (r j : ℕ) :
    sumPrefix rows r (j+1) = sumPrefix rows r j + rows r j :=
  Finset.sum_range_succ _ _

private theorem zero_sum (r : ℕ) : sumPrefix rows r 0 = 0 := by
  simp [sumPrefix]

private theorem first_sum (r : ℕ) : sumPrefix rows r 1 = rows r 0 := by
  rw [show (1 : ℕ) = 0+1 by rfl,next_sum,zero_sum,zero_add]

private theorem weaken {r i x : ℕ} (h : r ≤ i) (a : Available rows i x) :
    Available rows r x := fun j hj => a j (hj.trans_le h)

variable (h : IsConstruction rows cuts)
include h

/-- The b-th cut contains all differences 1,...,b and at most 2b entries. -/
private theorem stage (i b : ℕ) :
    b ≤ cuts i b ∧ cuts i b ≤ 2*b ∧
    (∀ j < cuts i b, 0 < rows i j ∧ Available rows i (sumPrefix rows i (j+1))) ∧
    ∀ d : ℕ, 0 < d → d ≤ b → ∃ j < cuts i b, rows i j = d := by
  induction b with
  | zero => simp [h.1]; omega
  | succ b ih =>
    obtain ⟨l,u,ok,all⟩ := ih
    obtain ⟨k,hk,a,g⟩ := h.2 i b
    have low : b < k := by
      by_contra! f
      obtain ⟨j,hj,e⟩ := all k hk.1.1 f
      exact hk.1.2 j hj e
    have finish (s : ℕ) (ge : cuts i b ≤ s) (mem : ∃ j < s, rows i j = k)
        (d : ℕ) (hd : 0 < d) (db : d ≤ b+1) : ∃ j < s, rows i j = d := by
      by_cases z : ∃ j < cuts i b, rows i j = d
      · obtain ⟨j,hj,e⟩ := z
        exact ⟨j,hj.trans_le ge,e⟩
      have le : k ≤ d := hk.2 (show Fresh (rows i) (cuts i b) d from
        ⟨hd,fun j hj e => z ⟨j,hj,e⟩⟩)
      rwa [show d=k by omega]
    by_cases e : Available rows i (sumPrefix rows i (cuts i b)+k)
    · obtain ⟨eq,step⟩ := a e
      rw [step]
      refine ⟨by omega,by omega,?_,finish _ (by omega) ⟨cuts i b,by omega,eq⟩⟩
      intro j hj
      by_cases m : j < cuts i b
      · exact ok j m
      rw [show j = cuts i b by omega,next_sum,eq]
      exact ⟨hk.1.1,e⟩
    obtain ⟨helper,eq,step⟩ := g e
    obtain ⟨fresh,_,one,two⟩ := helper.1
    rw [step]
    refine ⟨by omega,by omega,?_,finish _ (by omega) ⟨cuts i b+1,by omega,eq⟩⟩
    intro j hj
    by_cases m : j < cuts i b
    · exact ok j m
    by_cases v : j = cuts i b
    · rw [v,next_sum]
      exact ⟨fresh.1,one⟩
    rw [show j = cuts i b+1 by omega,next_sum,eq,next_sum]
    exact ⟨hk.1.1,two⟩

private theorem valid (i j : ℕ) :
    0 < rows i j ∧ Available rows i (sumPrefix rows i (j+1)) := by
  have z := stage h i (j+1)
  exact z.2.2.1 _ z.1

private theorem inc (i : ℕ) : StrictMono (sumPrefix rows i) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [next_sum]
  exact Nat.lt_add_of_pos_right (valid h i j).1

private theorem seen {i c : ℕ} (hc : 0 < c) : Available rows i (sumPrefix rows i c) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  exact (valid h i c).2

private theorem unique {i j c b : ℕ} (hc : 0 < c) (hb : 0 < b)
    (eq : sumPrefix rows i c = sumPrefix rows j b) : i = j := by
  rcases lt_trichotomy i j with f|f|f
  · exact False.elim (seen h hb i f c hc eq)
  · exact f
  exact False.elim (seen h hc j f b hb eq.symm)

private theorem start (i : ℕ) :
    (rows i 0 = 1 ∧ Available rows i 1) ∨
    (¬ Available rows i 1 ∧ IsLeast {x | Helper rows i 0 1 x} (rows i 0)) := by
  obtain ⟨k,hk,a,g⟩ := h.2 i 0
  rw [h.1 i] at hk a g
  have l : k ≤ 1 := hk.2 (show Fresh (rows i) 0 1 from ⟨by decide,by simp⟩)
  have := hk.1.1
  obtain rfl : k=1 := by omega
  rw [zero_sum,zero_add] at a g
  by_cases e : Available rows i 1
  · exact Or.inl ⟨(a e).1,e⟩
  exact Or.inr ⟨e,(g e).1⟩

theorem heads : StrictMono (fun i => rows i 0) := by
  intro i j ij
  have ne : rows i 0 ≠ rows j 0 := by
    intro e
    rw [← first_sum (rows := rows) i,← first_sum (rows := rows) j] at e
    exact ij.ne (unique h (by decide) (by decide) e)
  have pos := (valid h j 0).1
  rcases start h i with a|a
  · dsimp only
    omega
  rcases start h j with b|b
  · exact False.elim (a.1 (weaken ij.le b.2))
  obtain ⟨f,m,x,y⟩ := b.2.1
  have le : rows i 0 ≤ rows j 0 := a.2.2 (show Helper rows i 0 1 (rows j 0) from by
    rw [Helper,zero_sum]
    rw [zero_sum] at x y
    exact ⟨⟨f.1,by simp⟩,m,weaken ij.le x,weaken ij.le y⟩)
  exact lt_of_le_of_ne le ne

private theorem above {i r j : ℕ} (hi : r ≤ i) (hj : 0 < j) :
    rows r 0 ≤ sumPrefix rows i j := by
  have a : rows r 0 ≤ rows i 0 := (heads h).monotone hi
  rw [← first_sum (rows := rows) i] at a
  exact a.trans ((inc h i).monotone hj)

/-- In column c, each label d < the first head with 2d ≤ c+1
has already been used, or is the very next step of a two-entry block. -/
private theorem forced {r i c d : ℕ} (hi : r ≤ i)
    (hd : 0 < d ∧ d < rows r 0 ∧ 2*d ≤ c+1) :
    ∃ j : ℕ, 0 < j ∧ j ≤ c ∧ j+1 ≤ 2*d ∧
      sumPrefix rows i (j+1) = sumPrefix rows i j + d := by
  have s := stage h i d
  obtain ⟨j,l,e⟩ := s.2.2.2 d hd.1 le_rfl
  have u : rows r 0 ≤ rows i 0 := (heads h).monotone hi
  have pos : 0 < j := by
    by_contra! a
    rw [show j=0 by omega] at e
    omega
  have := s.2.1
  exact ⟨j,pos,by omega,by omega,by rw [next_sum,e]⟩

omit h in
private theorem union_count (A B : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (u : #{x ∈ A | P x} ≤ #B) :
    A.card ≤ B.card + #{x ∈ A | ¬ P x} := by
  have eq := card_filter_add_card_filter_not (s := A) P
  exact eq.symm.le.trans (Nat.add_le_add_right u _)

/-- A row at a fixed column can pay for a vertex only once,
and different rows cannot pay for the same vertex. -/
private theorem touched {X Z : Finset ℕ} {c : ℕ} (i : ℕ → ℕ)
    (eq : ∀ x ∈ X, sumPrefix rows (i x) c = x) :
    #{x ∈ X | ∃ j : ℕ, 0 < j ∧ sumPrefix rows (i x) j ∈ Z} ≤ #Z := by
  let A := {x ∈ X | ∃ j : ℕ, 0 < j ∧ sumPrefix rows (i x) j ∈ Z}
  have ex (x : ℕ) (hx : x ∈ A) : ∃ j : ℕ, 0 < j ∧ sumPrefix rows (i x) j ∈ Z :=
    (mem_filter.mp hx).2
  choose! j pos mem using ex
  apply card_le_card_of_injOn (fun x => sumPrefix rows (i x) (j x))
  · exact mem
  intro x hx y hy e
  have e₀ : i x = i y := unique h (pos x hx) (pos y hy) e
  exact (eq x (mem_filter.mp hx).1).symm.trans
    ((congrArg (fun a => sumPrefix rows a c) e₀).trans (eq y (mem_filter.mp hy).1))

/-- A length other than one cannot start before the opening pair is complete. -/
private theorem earlier {Z : Finset ℕ} {r i j d : ℕ} (hi : r ≤ i)
    (pos : 0 < j) (hd : 1 < d) (hq : d < rows r 0)
    (step : sumPrefix rows i (j+1) = sumPrefix rows i j + d)
    (avoid : ¬ ∃ l : ℕ, 0 < l ∧ sumPrefix rows i l ∈ Z) :
    ∃ a ∈ Ico (rows r 0) (sumPrefix rows i j),
      Available rows r a ∧ a ∉ Z ∧ Available rows r (a+1) ∧ a+1 ∉ Z := by
  obtain ⟨l,p,b,_,jump⟩ := forced h (c:=1) (d:=1) hi ⟨by decide,hd.trans hq,by decide⟩
  obtain rfl : l = 1 := by omega
  have ne : j ≠ 1 := by
    intro e
    rw [e] at step
    exact hd.ne (Nat.add_left_cancel (jump.symm.trans step))
  refine ⟨sumPrefix rows i 1,mem_Ico.mpr ⟨above h hi (by decide),
    inc h i (by omega)⟩,weaken hi (seen h (by decide)),fun m => avoid ⟨1,by decide,m⟩,?_⟩
  rw [← jump]
  exact ⟨weaken hi (seen h (by decide)),fun m => avoid ⟨_,by decide,m⟩⟩

/-- There must be enough later available vertices for the rest of the prefix. -/
private theorem room {Z : Finset ℕ} {r i b c u : ℕ} (hi : r ≤ i)
    (ub : sumPrefix rows i c ≤ u)
    (avoid : ¬ ∃ l : ℕ, 0 < l ∧ sumPrefix rows i l ∈ Z) :
    c-b ≤ #{v ∈ Ioc (sumPrefix rows i b) u | Available rows r v ∧ v ∉ Z} := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn (sumPrefix rows i) _ (inc h i).injective.injOn
  intro l hl
  obtain ⟨a,k⟩ := mem_Ioc.mp hl
  have pos : 0 < l := Nat.zero_le b |>.trans_lt a
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨inc h i a,((inc h i).monotone k).trans ub⟩,
    weaken hi (seen h pos),fun m => avoid ⟨l,pos,m⟩⟩

/-- Each row avoiding Z must provide a different starting point for
each selected length. The two endpoints are outside Z. If 2d ≤ c,
the second endpoint must also be inside the window. -/
private theorem starts {X D Z : Finset ℕ} {r c u : ℕ} (i : ℕ → ℕ)
    (bound : ∀ d ∈ D, 0 < d ∧ d < rows r 0 ∧ 2*d ≤ c+1)
    (rep : ∀ x ∈ X, r ≤ i x ∧ sumPrefix rows (i x) c = x ∧ x ≤ u ∧
      ¬ ∃ j : ℕ, 0 < j ∧ sumPrefix rows (i x) j ∈ Z) :
    X.card * D.card ≤
      #{y ∈ Icc (rows r 0) u | Available rows r y ∧ y ∉ Z ∧
        ∃ d ∈ D, Available rows r (y+d) ∧ y+d ∉ Z ∧
          (1 < d → ∃ a ∈ Ico (rows r 0) y, Available rows r a ∧ a ∉ Z ∧
            Available rows r (a+1) ∧ a+1 ∉ Z) ∧
          (2*d ≤ c → y+d ≤ u ∧
            c-2*d ≤ #{v ∈ Ioc (y+d) u | Available rows r v ∧ v ∉ Z})} := by
  have pair (z : ℕ × ℕ) (hz : z ∈ X ×ˢ D) : ∃ j : ℕ,
      0 < j ∧ j ≤ c ∧ j+1 ≤ 2*z.2 ∧
      sumPrefix rows (i z.1) (j+1) = sumPrefix rows (i z.1) j + z.2 :=
    forced h (rep z.1 (mem_product.mp hz).1).1 (bound _ (mem_product.mp hz).2)
  choose! j pos lo tight jump using pair
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => sumPrefix rows (i z.1) (j z))
  · intro z hz
    obtain ⟨memX,memD⟩ := mem_product.mp hz
    obtain ⟨hi,eq,le,avoid⟩ := rep _ memX
    have ub : sumPrefix rows (i z.1) c ≤ u := eq.trans_le le
    have mono := (inc h (i z.1)).monotone
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨above h hi (pos z hz),(mono (lo z hz)).trans ub⟩,
      weaken hi (seen h (pos z hz)),fun g => avoid ⟨_,pos z hz,g⟩,z.2,memD,?_⟩
    dsimp only
    rw [← jump z hz]
    refine ⟨weaken hi (seen h (Nat.succ_pos _)),fun g => avoid ⟨_,Nat.succ_pos _,g⟩,
      fun l => earlier h hi (pos z hz) l (bound _ memD).2.1 (jump z hz) avoid,?_⟩
    intro l
    exact ⟨(mono ((tight z hz).trans l)).trans ub,
      (Nat.sub_le_sub_left (tight z hz) c).trans (room h hi ub avoid)⟩
  intro z hz w hw e
  dsimp only at e
  have hi := unique h (pos z hz) (pos w hw) e
  have a := (rep z.1 (mem_product.mp hz).1).2.1
  have b := (rep w.1 (mem_product.mp hw).1).2.1
  have f := jump z hz
  have g := jump w hw
  rw [hi] at e a f
  have jj := (inc h (i w.1)).injective e
  rw [jj] at f
  exact Prod.ext (a.symm.trans b) (Nat.add_left_cancel (f.symm.trans g))

private theorem column {X D Z : Finset ℕ} {r c u : ℕ}
    (hd : D.Nonempty)
    (bound : ∀ d ∈ D, 0 < d ∧ d < rows r 0 ∧ 2*d ≤ c+1)
    (rep : ∀ x ∈ X, x ≤ u ∧ ∃ i, r ≤ i ∧ sumPrefix rows i c = x) :
    X.card ≤ Z.card +
      #{y ∈ Icc (rows r 0) u | Available rows r y ∧ y ∉ Z ∧
        ∃ d ∈ D, Available rows r (y+d) ∧ y+d ∉ Z ∧
          (1 < d → ∃ a ∈ Ico (rows r 0) y, Available rows r a ∧ a ∉ Z ∧
            Available rows r (a+1) ∧ a+1 ∉ Z) ∧
          (2*d ≤ c → y+d ≤ u ∧
            c-2*d ≤ #{v ∈ Ioc (y+d) u | Available rows r v ∧ v ∉ Z})} / D.card := by
  choose! i hi eq using fun x hx => (rep x hx).2
  let P := fun x => ∃ j : ℕ, 0 < j ∧ sumPrefix rows (i x) j ∈ Z
  have t := touched h (X:=X) (Z:=Z) (c:=c) i eq
  apply (union_count X Z P t).trans
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (card_pos.mpr hd)]
  apply starts h (c:=c) i bound
  intro x hx
  obtain ⟨hx,avoid⟩ := mem_filter.mp hx
  exact ⟨hi x hx,eq x hx,(rep x hx).1,avoid⟩

private theorem index_le {r i c u : ℕ} (hi : r ≤ i) (ub : sumPrefix rows i c ≤ u) :
    c ≤ #{y ∈ Icc (rows r 0) u | Available rows r y} := by
  suffices #(Icc 1 c) ≤ #{y ∈ Icc (rows r 0) u | Available rows r y} by
    simpa [Nat.card_Icc] using this
  apply card_le_card_of_injOn (sumPrefix rows i) _ (inc h i).injective.injOn
  intro j hj
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨above h hi a,((inc h i).monotone b).trans ub⟩,
    weaken hi (seen h a)⟩

/-- An unconditional lower bound on permanent misses in any finite window.
D c is a nonempty set of short lengths. Z c is an arbitrary set of vertices.
The division rounds down separately for each column. -/
theorem capacity (r u : ℕ) (D Z : ℕ → Finset ℕ) :
    let F := {y ∈ Icc (rows r 0) u | Available rows r y}
    let J := Icc 1 #F
    let E := fun c => {y ∈ Icc (rows r 0) u | Available rows r y ∧ y ∉ Z c ∧
      ∃ d ∈ D c, Available rows r (y+d) ∧ y+d ∉ Z c ∧
        (1 < d → ∃ a ∈ Ico (rows r 0) y, Available rows r a ∧ a ∉ Z c ∧
          Available rows r (a+1) ∧ a+1 ∉ Z c) ∧
        (2*d ≤ c → y+d ≤ u ∧
          c-2*d ≤ #{v ∈ Ioc (y+d) u | Available rows r v ∧ v ∉ Z c})}
    (∀ c ∈ J, (D c).Nonempty ∧ ∀ d ∈ D c, 0 < d ∧ d < rows r 0 ∧ 2*d ≤ c+1) →
    F.card ≤ #{x ∈ F | ∀ i j, 0 < j → sumPrefix rows i j ≠ x} +
      ∑ c ∈ J, ((Z c).card + (E c).card / (D c).card) := by
  intro F J E good
  let M := {x ∈ F | ∀ i j, 0 < j → sumPrefix rows i j ≠ x}
  let X := fun c => {x ∈ F | ∃ i, r ≤ i ∧ sumPrefix rows i c = x}
  have sub : F ⊆ M ∪ J.biUnion X := by
    intro x hx
    apply mem_union.mpr
    by_cases miss : ∀ i j, 0 < j → sumPrefix rows i j ≠ x
    · exact Or.inl (mem_filter.mpr ⟨hx,miss⟩)
    push Not at miss
    obtain ⟨i,c,hc,eq⟩ := miss
    obtain ⟨inWin,av⟩ := mem_filter.mp hx
    have hi : r ≤ i := le_of_not_gt (fun lt => av i lt c hc eq)
    have ub := (mem_Icc.mp inWin).2
    exact Or.inr (mem_biUnion.mpr ⟨c,mem_Icc.mpr ⟨hc,index_le h hi (eq.trans_le ub)⟩,
      mem_filter.mpr ⟨hx,i,hi,eq⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_biUnion_le).trans (sum_le_sum ?_)
  intro c hc
  apply column h (good c hc).1 (good c hc).2
  intro x hx
  obtain ⟨fx,rep⟩ := mem_filter.mp hx
  exact ⟨(mem_Icc.mp (mem_filter.mp fx).1).2,rep⟩

omit h in
/-- A simpler test involving only lengths 1, 2 and m. An edge of
length greater than one must start strictly after the head.
When m=2 this also gives the quiet-window budget 2P. -/
theorem gap_budget (r u m : ℕ) (low : 2 ≤ m) (high : m < rows r 0) :
    let F := {y ∈ Icc (rows r 0) u | Available rows r y}
    let J := Icc 1 #F
    let P := #{y ∈ F | Available rows r (y+1)}
    let B := #{y ∈ F | rows r 0 < y ∧ Available rows r (y+2)}
    (∀ y ∈ F, rows r 0 < y → ¬ Available rows r (y+m)) →
    ∃ D Z : ℕ → Finset ℕ,
      let E := fun c => {y ∈ Icc (rows r 0) u | Available rows r y ∧ y ∉ Z c ∧
        ∃ d ∈ D c, Available rows r (y+d) ∧ y+d ∉ Z c ∧
          (1 < d → ∃ a ∈ Ico (rows r 0) y, Available rows r a ∧ a ∉ Z c ∧
            Available rows r (a+1) ∧ a+1 ∉ Z c) ∧
          (2*d ≤ c → y+d ≤ u ∧
            c-2*d ≤ #{v ∈ Ioc (y+d) u | Available rows r v ∧ v ∉ Z c})}
      (∀ c ∈ J, (D c).Nonempty ∧ ∀ d ∈ D c, 0 < d ∧ d < rows r 0 ∧ 2*d ≤ c+1) ∧
      ∑ c ∈ J, ((Z c).card + (E c).card / (D c).card) ≤ 2*P + (2*m-4)*B := by
  intro F J P B absent
  let f := fun c : ℕ => if c ≤ 2 then 1 else if 2*m ≤ c+1 then m else 2
  refine ⟨fun c => {f c},fun _ => ∅,?_⟩
  intro E
  constructor
  · intro c hc
    refine ⟨singleton_nonempty _,?_⟩
    intro d hd
    obtain rfl := mem_singleton.mp hd
    have := (mem_Icc.mp hc).1
    dsimp only [f]
    split_ifs <;> omega
  let S := Icc 1 2
  let T := Icc 3 (2*m-2)
  have part (c : ℕ) (hc : c ∈ J) :
      (E c).card ≤ (if c ∈ S then P else 0) + (if c ∈ T then B else 0) := by
    have info (y : ℕ) (hy : y ∈ E c) :
        y ∈ F ∧ Available rows r (y+f c) ∧ (1 < f c → rows r 0 < y) := by
      obtain ⟨mem,av,_,d,hd,ok,_,prev,_⟩ := mem_filter.mp hy
      obtain rfl := mem_singleton.mp hd
      refine ⟨mem_filter.mpr ⟨mem,av⟩,ok,?_⟩
      intro lt
      obtain ⟨a,ha,_⟩ := prev lt
      exact (mem_Ico.mp ha).1.trans_lt (mem_Ico.mp ha).2
    have pos := (mem_Icc.mp hc).1
    by_cases small : c ≤ 2
    · rw [if_pos (show c ∈ S from mem_Icc.mpr ⟨pos,small⟩)]
      refine (show (E c).card ≤ P from card_le_card ?_).trans (Nat.le_add_right _ _)
      intro y hy
      exact mem_filter.mpr ⟨(info y hy).1,by simpa [f,small] using (info y hy).2.1⟩
    by_cases large : 2*m ≤ c+1
    · have e : E c = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have t := info y hy
        rw [show f c = m by simp [f,small,large]] at t
        exact absent y t.1 (t.2.2 (by omega)) t.2.1
      rw [e,card_empty]
      exact Nat.zero_le _
    rw [if_pos (show c ∈ T from mem_Icc.mpr ⟨by omega,by omega⟩)]
    refine (show (E c).card ≤ B from card_le_card ?_).trans (Nat.le_add_left _ _)
    intro y hy
    have t := info y hy
    rw [show f c = 2 by simp [f,small,large]] at t
    exact mem_filter.mpr ⟨t.1,t.2.2 (by decide),t.2.1⟩
  simp only [card_empty,zero_add,card_singleton,Nat.div_one]
  refine (sum_le_sum part).trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    exact (card_le_card (show {c ∈ J | c ∈ S} ⊆ S from fun _ hx => (mem_filter.mp hx).2)).trans
      (by simp [S,Nat.card_Icc])
  apply Nat.mul_le_mul_right
  refine (card_le_card (show {c ∈ J | c ∈ T} ⊆ T from fun _ hx => (mem_filter.mp hx).2)).trans ?_
  rw [Nat.card_Icc]
  omega

/-- In particular the absence of one longer distance suffices if
there are few available distance-two pairs strictly after the head. -/
theorem gap_bound (r u m : ℕ) (low : 2 ≤ m) (high : m < rows r 0) :
    let F := {y ∈ Icc (rows r 0) u | Available rows r y}
    let P := #{y ∈ F | Available rows r (y+1)}
    let B := #{y ∈ F | rows r 0 < y ∧ Available rows r (y+2)}
    (∀ y ∈ F, rows r 0 < y → ¬ Available rows r (y+m)) →
    F.card ≤ #{x ∈ F | ∀ i j, 0 < j → sumPrefix rows i j ≠ x} +
      (2*P + (2*m-4)*B) := by
  intro F P B absent
  obtain ⟨D,Z,good,small⟩ := gap_budget r u m low high absent
  exact (capacity h r u D Z good).trans (Nat.add_le_add_left small _)

/-- Simultaneously charge odd and even columns. A starting vertex
contributes at most twice across *all* the short lengths combined,
even when it offers several different jumps. -/
theorem shared_bound (r u m : ℕ) (low : 2 ≤ m) (high : m < rows r 0) :
    let F := {y ∈ Icc (rows r 0) u | Available rows r y}
    let G := {y ∈ F | ∃ d ∈ Ico 1 m, (1 < d → rows r 0 < y) ∧ Available rows r (y+d)}
    (F.card+1 < 2*m ∨ ∀ y ∈ F, rows r 0 < y → ¬ Available rows r (y+m)) →
    F.card ≤ #{x ∈ F | ∀ i j, 0 < j → sumPrefix rows i j ≠ x} + 2*G.card := by
  intro F G stop
  let P := fun x => ∀ i j, 0 < j → sumPrefix rows i j ≠ x
  let X := {x ∈ F | ¬ P x}
  have rep (x : ℕ) (hx : x ∈ X) :
      ∃ i c, r ≤ i ∧ 0 < c ∧ sumPrefix rows i c = x ∧ (c+1)/2 < m := by
    obtain ⟨fx,n⟩ := mem_filter.mp hx
    unfold P at n
    push Not at n
    obtain ⟨i,c,pos,eq⟩ := n
    obtain ⟨w,av⟩ := mem_filter.mp fx
    have hi : r ≤ i := le_of_not_gt (fun lt => av i lt c pos eq)
    have ub := eq.trans_le (mem_Icc.mp w).2
    refine ⟨i,c,hi,pos,eq,?_⟩
    rcases stop with few|absent
    · have le : c ≤ F.card := index_le h hi ub
      omega
    by_contra! big
    obtain ⟨j,p,l,_,e⟩ := forced h (c:=c) (d:=m) hi ⟨by omega,high,by omega⟩
    have mem : sumPrefix rows i j ∈ F := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨above h hi p,((inc h i).monotone l).trans ub⟩,weaken hi (seen h p)⟩
    obtain ⟨a,ha,_⟩ := earlier h (Z:=∅) hi p low high e (by simp)
    apply absent _ mem ((mem_Ico.mp ha).1.trans_lt (mem_Ico.mp ha).2)
    rw [← e]
    exact weaken hi (seen h (Nat.succ_pos _))
  choose! i c hi pos eq small using rep
  let d := fun x => (c x + 1)/2
  have edge (x : ℕ) (hx : x ∈ X) : ∃ j : ℕ, 0 < j ∧ j ≤ c x ∧ j+1 ≤ 2*d x ∧
      sumPrefix rows (i x) (j+1) = sumPrefix rows (i x) j + d x := by
    have := pos x hx
    exact forced h (hi x hx) ⟨by unfold d; omega,(small x hx).trans high,by unfold d; omega⟩
  choose! j p le _tight jump using edge
  have count : X.card ≤ #(range 2 ×ˢ G) := by
    apply card_le_card_of_injOn (fun x => (c x % 2,sumPrefix rows (i x) (j x)))
    · intro x hx
      have ub := (eq x hx).trans_le (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      have lt : d x < m := small x hx
      have := pos x hx
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨above h (hi x hx) (p x hx),
          ((inc h (i x)).monotone (le x hx)).trans ub⟩,weaken (hi x hx) (seen h (p x hx))⟩,
          d x,mem_Ico.mpr ⟨by unfold d; omega,lt⟩,?_,?_⟩⟩
      · intro one
        obtain ⟨a,ha,_⟩ := earlier h (Z:=∅) (hi x hx) (p x hx) one (lt.trans high)
          (jump x hx) (by simp)
        exact (mem_Ico.mp ha).1.trans_lt (mem_Ico.mp ha).2
      dsimp only
      rw [← jump x hx]
      exact weaken (hi x hx) (seen h (Nat.succ_pos _))
    intro x hx y hy e
    obtain ⟨par,same⟩ := Prod.mk.inj e
    have row := unique h (p x hx) (p y hy) same
    have ex := jump x hx
    have val := eq x hx
    rw [row] at same ex val
    rw [(inc h (i y)).injective same] at ex
    have len : d x = d y := Nat.add_left_cancel (ex.symm.trans (jump y hy))
    unfold d at len
    rw [show c x = c y by omega] at val
    exact val.symm.trans (eq y hy)
  rw [card_product,card_range] at count
  exact (card_filter_add_card_filter_not (s:=F) P).symm.le.trans (Nat.add_le_add_left count _)

omit h

/-- Eventually on each [n,2n), fewer than a quarter of the windows
have at most twice as many available points as adjacent pairs. -/
def H1 : Prop :=
  ∀ rows cuts : ℕ → ℕ → ℕ, IsConstruction rows cuts →
    let bad := fun r : ℕ =>
      let F := {y ∈ Icc (rows r 0) (rows r 0 + 3*r) | Available rows r y}
      F.card ≤ 2 * #{y ∈ F | Available rows r (y+1)}
    ∃ N, ∀ n ≥ N, 4 * #{r ∈ Ico n (2*n) | bad r} < n

/-- On arbitrarily late [n,2n), at least a quarter of the windows
admit certificates spending at most half of any positive surplus over 2P.
This test uses only earlier rows and allows distance-two pairs. -/
def H2 : Prop :=
  ∀ rows cuts : ℕ → ℕ → ℕ, IsConstruction rows cuts →
    let good := fun r : ℕ =>
      let u := rows r 0 + 3*r
      let F := {y ∈ Icc (rows r 0) u | Available rows r y}
      let J := Icc 1 #F
      let P := #{y ∈ F | Available rows r (y+1)}
      ∃ D Z : ℕ → Finset ℕ,
        let E := fun c => {y ∈ Icc (rows r 0) u | Available rows r y ∧ y ∉ Z c ∧
          ∃ d ∈ D c, Available rows r (y+d) ∧ y+d ∉ Z c ∧
            (1 < d → ∃ a ∈ Ico (rows r 0) y, Available rows r a ∧ a ∉ Z c ∧
              Available rows r (a+1) ∧ a+1 ∉ Z c) ∧
            (2*d ≤ c → y+d ≤ u ∧
              c-2*d ≤ #{v ∈ Ioc (y+d) u | Available rows r v ∧ v ∉ Z c})}
        (∀ c ∈ J, (D c).Nonempty ∧ ∀ d ∈ D c, 0 < d ∧ d < rows r 0 ∧ 2*d ≤ c+1) ∧
        ∑ c ∈ J, ((Z c).card + (E c).card / (D c).card) ≤ 2*P + (F.card-2*P)/2
    ∀ N, ∃ n ≥ N, n ≤ 4 * #{r ∈ Ico n (2*n) | good r}

/-- One row in the overlap of the two estimates yields a permanent miss.
The two estimates themselves are open. -/
theorem main : H1 → H2 → OMA.R_oeis_a399903_R1.H2 := by
  intro surplus budget rows cuts hc fin
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨N,hN⟩ := surplus rows cuts hc
  obtain ⟨n,hn,many⟩ := budget rows cuts hc (N+b+1)
  have few := hN n (by omega)
  refine (not_le.mpr few) (many.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
  intro r hr
  obtain ⟨inBlock,D,Z,good,small⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨inBlock,?_⟩
  by_contra! big
  have cap := capacity hc r (rows r 0 + 3*r) D Z good
  let F := {y ∈ Icc (rows r 0) (rows r 0 + 3*r) | Available rows r y}
  have pos : 0 < #{x ∈ F | ∀ i j, 0 < j → sumPrefix rows i j ≠ x} := by
    dsimp only at cap small
    unfold F
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨mem,miss⟩ := mem_filter.mp hx
  have lo : rows r 0 ≤ x := (mem_Icc.mp (mem_filter.mp mem).1).1
  have grow : r ≤ rows r 0 := (heads hc).id_le r
  have nr := (mem_Ico.mp inBlock).1
  have upper : x ≤ b := hb (show 0 < x ∧ ∀ i j, 0 < j → sumPrefix rows i j ≠ x from
    ⟨by omega,miss⟩)
  omega

end OMA.R_oeis_a399903_R1_H2_R1
