import OMAReductions.R_oeis_a132075_R1_H1_R1

-- Reduction oeis-a132075.R1.H1.R1.H1.R1 of step oeis-a132075.R1.H1.R1.H1
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Short descent via finite matchings and intervals skipped by jumps

Sources: https://oeis.org/A132075 and https://oeis.org/A088643.
The parent PR #391322 detects a cut by equality in a sum of prime edge
labels. A088643 board note 2467734 records the problem with cyclic
successor assignments. The test here includes diagonal edges to encode
chronology, independently of the strict improvements at each source.

S is a set of sources. An assignment f gives distinct prime neighbors
in the upper half below n. Every nonempty subset B of S has a source
x for which both x and all strictly better neighbors are accounted for
by n or the targets outside B. The last condition is maximality.

`certificate` and `greatest` give existence and uniqueness on the
source set. `matching_iff` gives a perfect matching interpretation.
`cut_iff` tests every position, even for an incomplete row. `necessary`
and `main` give both implications for the two open hypotheses below.
The bounds `row_count`, `early_count` and `sparse` use neither one.
-/

open Finset OMA.S_oeis_a132075
namespace OMA.R_oeis_a132075_R1_H1_R1_H1_R1

/-- All vertices strictly above the first target must be sources. -/
def H1 : Prop :=
  ∃ N, ∀ n ≥ N, let h := (n+1)/2
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f S →
    (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime) →
    (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)) →
    (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime) →
    n ∈ S ∧ Ioc (f n) n ⊆ S

/-- Once the initial band is covered, the open intervals skipped
downwards do not cover the entire remaining range of candidate cuts. -/
def H2 : Prop :=
  ∃ N, ∀ n ≥ N, let h := (n+1)/2
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f S →
    (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime) →
    (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)) →
    (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime) →
    n ∈ S → Ioc (f n) n ⊆ S →
    let U := (insert h (Icc h n \ S)).max' (insert_nonempty _ _)
    ¬ Icc U (f n) ⊆ S.biUnion (fun x => Ioo (f x) x)

variable {n d m h : ℕ} {r : List ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

private theorem hd (h : IsRow n r) : r.getD 0 0 = n ∧ 0 < r.length := by
  have e := h.2.1
  cases r with
  | nil => simp at e
  | cons x xs => simp_all only [List.head?_cons,Option.some.injEq,
      List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,
      List.length_cons,Nat.zero_lt_succ,and_self]

private theorem in_take {i k : ℕ} (hi : i < k) (v : i < r.length) :
    r.getD i 0 ∈ r.take k := by
  exact List.mem_take_iff_getElem.mpr ⟨i,lt_min hi v,(List.getD_eq_getElem r 0 v).symm⟩

private theorem distinct (h : IsRow n r) {i j : ℕ}
    (ij : i < j) (hj : j < r.length) : r.getD i 0 ≠ r.getD j 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro e
    exact (h.2.2.1 j hj).1.2.2.1 (e ▸ in_take ij (ij.trans hj))

private theorem bounds (h : IsRow n r) (i : ℕ) (hi : i < r.length) :
    0 < r.getD i 0 ∧ r.getD i 0 ≤ n := by
  cases i with
  | zero => rw [(hd h).1]; exact ⟨h.1,le_rfl⟩
  | succ j =>
    have e := (h.2.2.1 j hi).1
    exact ⟨e.1,e.2.1.le⟩

private theorem pos_unique (row : IsRow n r) {i j : ℕ}
    (hi : i < r.length) (hj : j < r.length) (same : r.getD i 0 = r.getD j 0) :
    i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (distinct row lt hj same)
  · exact eq
  exact False.elim (distinct row gt hi same.symm)

private theorem at_prefix {i y : ℕ} (hi : i ≤ r.length) :
    y ∈ (r.take i).toFinset ↔ ∃ j < i, r.getD j 0 = y := by
  rw [List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,v,e⟩
    exact ⟨j,by omega,by rw [List.getD_eq_getElem _ 0 (by omega),e]⟩
  rintro ⟨j,v,e⟩
  exact ⟨j,by omega,by rwa [← List.getD_eq_getElem _ 0 (by omega)]⟩

private theorem next_set (row : IsRow n r) {i : ℕ} (v : i < r.length) :
    (r.take (i+1)).toFinset = insert (r.getD i 0) (r.take i).toFinset ∧
    r.getD i 0 ∉ (r.take i).toFinset := by
  constructor
  · rw [List.take_add_one,List.getElem?_eq_getElem v,List.getD_eq_getElem _ 0 v]
    ext x
    simp only [List.mem_toFinset,mem_insert,Option.toList_some,List.mem_append,List.mem_singleton]
    tauto
  intro bad
  obtain ⟨j,hj,e⟩ := (at_prefix v.le).mp bad
  exact distinct row hj v e

private theorem count (row : IsRow n r) (i : ℕ) (hi : i ≤ r.length) :
    (r.take i).toFinset.card = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,b⟩ := next_set row (i:=i) hi
    rw [a,card_insert_of_notMem b,ih (by omega)]

private theorem seen (row : IsRow n r) (v : d < r.length)
    (steps : ∀ i < d, f (r.getD i 0) = r.getD (i+1) 0) :
    insert n ((r.take d).toFinset.image f) = (r.take (d+1)).toFinset := by
  ext x
  rw [mem_insert,mem_image,at_prefix v]
  constructor
  · rintro (rfl|⟨z,hz,rfl⟩)
    · exact ⟨0,by omega,(hd row).1⟩
    obtain ⟨j,hj,rfl⟩ := (at_prefix v.le).mp hz
    exact ⟨j+1,by omega,(steps _ hj).symm⟩
  rintro ⟨i,hi,rfl⟩
  cases i with
  | zero => exact Or.inl (hd row).1
  | succ j =>
    exact Or.inr ⟨_,(at_prefix v.le).mpr ⟨j,by omega,rfl⟩,steps j (by omega)⟩

private theorem take_forced (row : IsRow n r) {i y : ℕ} (v : i < r.length)
    (allowed : Eligible n r i y)
    (dom : ∀ z ∈ Ioo y n, (r.getD i 0 + z).Prime → z ∈ (r.take (i+1)).toFinset) :
    i+1 < r.length ∧ y = r.getD (i+1) 0 := by
  have len : i+1 < r.length := by
    by_contra bad
    rw [show i = r.length-1 by omega] at allowed
    exact row.2.2.2 _ allowed
  have g := row.2.2.1 i len
  refine ⟨len,le_antisymm (g.2 allowed) (le_of_not_gt (fun lt => ?_))⟩
  exact g.1.2.2.1 (List.mem_toFinset.mp (dom _ (mem_Ioo.mpr ⟨lt,g.1.2.1⟩) g.1.2.2.2))

/-- Reconstruction. Every assignment passing the subset test is forced
by the actual row, starting with the empty set of already played moves. -/
theorem reconstruct (row : IsRow n r) (pos : 0 < h)
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f))) :
    S.card < r.length ∧ (r.take S.card).toFinset = S ∧
      ∀ i < S.card, f (r.getD i 0) = r.getD (i+1) 0 := by
  have aux (i : ℕ) (le : i ≤ S.card) :
      i < r.length ∧ (r.take i).toFinset ⊆ S ∧
      ∀ j < i, f (r.getD j 0) = r.getD (j+1) 0 := by
    induction i with
    | zero => exact ⟨(hd row).2,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨v,sub,steps⟩ := ih (by omega)
      let P := (r.take i).toFinset
      have ne : (S \ P).Nonempty := by
        apply sdiff_nonempty.mpr
        intro wrong
        have a := (card_le_card wrong).trans_eq (count row i v.le)
        omega
      obtain ⟨x,hx,atX,block⟩ := peel _ sdiff_subset ne
      obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
      have diff : S \ (S \ P) = P := by
        ext u
        simp only [mem_sdiff]
        have : u ∈ P → u ∈ S := fun w => sub w
        tauto
      have played := seen row v steps
      rw [diff,played] at atX
      rw [diff,played] at block
      have a := next_set row v
      rw [a.1] at atX
      have eq := (mem_insert.mp atX).resolve_right xp
      subst x
      obtain ⟨lo,hi,prime⟩ := edge _ xs
      have unused : f (r.getD i 0) ∉ r.take (i+1) := by
        intro bad
        have present := List.mem_toFinset.mpr bad
        rw [← played,mem_insert,mem_image] at present
        rcases present with same|⟨u,hu,e⟩
        · omega
        exact xp ((inj (sub hu) xs e) ▸ hu)
      obtain ⟨len,next⟩ := take_forced row v ⟨by omega,hi,unused,prime⟩ block
      refine ⟨len,?_,?_⟩
      · rw [a.1]
        exact insert_subset xs sub
      intro j hj
      by_cases lt : j < i
      · exact steps j lt
      rwa [show j=i by omega]
  obtain ⟨len,sub,step⟩ := aux S.card le_rfl
  exact ⟨len,eq_of_subset_of_card_le sub (count row _ len.le).ge,step⟩

/-- The maximal certificate contains every partial one, even if the
latter has no requirement on how it ends. In particular the source
set and all assigned values on it are unique at maximality. -/
theorem greatest (row : IsRow n r) (pos : 0 < h)
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)))
    (stop : (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime))
    {T : Finset ℕ} {g : ℕ → ℕ} (gi : Set.InjOn g T)
    (ge : (∀ x ∈ T, h ≤ g x ∧ g x < n ∧ (x + g x).Prime))
    (gp : (∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((T \ B).image g) ∧
      ∀ y ∈ Ioo (g x) n, (x+y).Prime → y ∈ insert n ((T \ B).image g))) :
    T ⊆ S ∧ ∀ x ∈ T, g x = f x := by
  obtain ⟨ls,ss,sf⟩ := reconstruct row pos inj edge peel
  obtain ⟨lt,ts,tg⟩ := reconstruct row pos gi ge gp
  have le : T.card ≤ S.card := by
    by_contra! more
    have recd := seen row ls sf
    rw [ss] at recd
    have cur := next_set row ls
    have now : r.getD S.card 0 ∈ insert n (S.image f) \ S := by
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · rw [recd,cur.1]
        exact mem_insert_self _ _
      intro v
      apply cur.2
      rwa [ss]
    have next : r.getD S.card 0 ∈ T :=
      ts ▸ (at_prefix lt.le).mpr ⟨S.card,more,rfl⟩
    have edge' := ge _ next
    rw [tg S.card more] at edge'
    apply stop _ now (r.getD (S.card+1) 0) _ edge'.2.2
    refine mem_sdiff.mpr ⟨mem_Ico.mpr ⟨edge'.1,edge'.2.1⟩,?_⟩
    intro v
    apply (next_set row (show S.card+1 < r.length by omega)).2
    rw [← recd]
    exact mem_insert_of_mem v
  constructor
  · intro x hx
    rw [← ts] at hx
    obtain ⟨i,hi,rfl⟩ := (at_prefix lt.le).mp hx
    exact ss ▸ (at_prefix ls.le).mpr ⟨i,by omega,rfl⟩
  intro x hx
  rw [← ts] at hx
  obtain ⟨i,hi,rfl⟩ := (at_prefix lt.le).mp hx
  rw [tg _ hi,sf _ (by omega)]

private theorem initial (row : IsRow n r) (pos : 0 < h) (hn : h ≤ n) :
    ∃ d < r.length, (∀ i ≤ d, h ≤ r.getD i 0) ∧
      ∀ y ∈ Ico h n, (r.getD d 0 + y).Prime → y ∈ (r.take (d+1)).toFinset := by
  let good := fun d : ℕ => ∀ i ≤ d, h ≤ r.getD i 0
  have first : good 0 := by
    intro i hi
    rwa [show i=0 by omega,(hd row).1]
  let d := Nat.findGreatest good (r.length-1)
  have e : good d := Nat.findGreatest_spec (Nat.zero_le _) first
  have le : d ≤ r.length-1 := Nat.findGreatest_le _
  have len : d < r.length := by have := (hd row).2; omega
  refine ⟨d,len,e,?_⟩
  intro y hy hp
  obtain ⟨yl,yr⟩ := mem_Ico.mp hy
  by_contra missing
  have can : Eligible n r d y :=
    ⟨by omega,yr,fun t => missing (List.mem_toFinset.mpr t),hp⟩
  by_cases cont : d+1 < r.length
  · have next := (row.2.2.1 d cont).2 can
    apply Nat.findGreatest_is_greatest (P:=good) (n:=r.length-1)
      (show d < d+1 by omega) (by omega)
    intro i hi
    by_cases earlier : i ≤ d
    · exact e _ earlier
    rw [show i = d+1 by omega]
    exact yl.trans next
  rw [show d = r.length-1 by omega] at can
  exact row.2.2.2 _ can

/-- Existence at every positive floor h. The path is stopped immediately
before its first move below h, or when the unrestricted row stops. -/
theorem certificate (row : IsRow n r) (pos : 0 < h) (hn : h ≤ n) :
    ∃ (S : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f S ∧
      (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime) ∧
      (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)) ∧
      (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime) := by
  classical
  obtain ⟨d,len,high,stop⟩ := initial row pos hn
  let S := (r.take d).toFinset
  have succAt (x : ℕ) : ∃ y, ∀ i < d, r.getD i 0 = x → y = r.getD (i+1) 0 := by
    by_cases xS : x ∈ S
    · obtain ⟨j,hj,rfl⟩ := (at_prefix len.le).mp xS
      refine ⟨r.getD (j+1) 0,?_⟩
      intro i hi eq
      rw [pos_unique row (by omega) (by omega) eq]
    exact ⟨0,fun i hi eq => False.elim (xS ((at_prefix len.le).mpr ⟨i,hi,eq⟩))⟩
  choose f step using succAt
  have steps : ∀ i < d, f (r.getD i 0) = r.getD (i+1) 0 := fun i hi => step _ i hi rfl
  have recorded := seen row len steps
  refine ⟨S,f,?_,?_,?_,?_⟩
  · intro x hx y hy same
    obtain ⟨i,hi,rfl⟩ := (at_prefix len.le).mp hx
    obtain ⟨j,hj,rfl⟩ := (at_prefix len.le).mp hy
    rw [steps i hi,steps j hj] at same
    have ij := pos_unique row (by omega) (by omega) same
    rw [show i=j by omega]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (at_prefix len.le).mp hx
    rw [steps i hi]
    have ok := (row.2.2.1 i (by omega)).1
    exact ⟨high _ hi,ok.2.1,ok.2.2.2⟩
  · intro B sub ne
    let I := {i ∈ range d | r.getD i 0 ∈ B}
    have existsI : I.Nonempty := by
      obtain ⟨x,hx⟩ := ne
      obtain ⟨i,hi,rfl⟩ := (at_prefix len.le).mp (sub hx)
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hx⟩⟩
    let i := I.min' existsI
    have mem : i ∈ I := min'_mem I existsI
    obtain ⟨v,bi⟩ := mem_filter.mp mem
    have id := mem_range.mp v
    have earlier : (r.take i).toFinset ⊆ S \ B := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := (at_prefix (show i ≤ r.length by omega)).mp hz
      refine mem_sdiff.mpr ⟨(at_prefix len.le).mpr ⟨j,by omega,rfl⟩,?_⟩
      intro bad
      exact (not_le.mpr hj) (min'_le I j (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩))
    have track : (r.take (i+1)).toFinset ⊆ insert n ((S \ B).image f) := by
      rw [← seen row (show i < r.length by omega) (f:=f)
        (fun j hj => steps j (by omega))]
      exact insert_subset_insert n (image_mono f earlier)
    refine ⟨_,bi,track (List.mem_toFinset.mpr (in_take (by omega) (by omega))),?_⟩
    intro y hy prime
    apply track
    rw [List.mem_toFinset]
    rw [steps i id] at hy
    obtain ⟨lo,lt⟩ := mem_Ioo.mp hy
    by_contra absent
    exact (not_le.mpr lo) ((row.2.2.1 i (by omega)).2
      (show Eligible n r i y from ⟨by omega,lt,absent,prime⟩))
  intro t ht y hy prime
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp ht
  change t ∈ insert n ((r.take d).toFinset.image f) at mem
  rw [recorded,(next_set row len).1] at mem
  have eq := (mem_insert.mp mem).resolve_right fresh
  subst t
  obtain ⟨v,notin⟩ := mem_sdiff.mp hy
  have past := stop y v prime
  rw [← recorded] at past
  exact notin ((mem_insert.mp past).resolve_left (ne_of_lt (mem_Ico.mp v).2))

/-- Injectivity makes a cut closed on both sides. All target values in
[m,n) are used by the sources in (m,n], so lower sources cannot compete
for them. Consequently the subset test restricts to this interval. -/
theorem restrict_matching
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)))
    (top : Ioc m n ⊆ S) (bound : ∀ x ∈ Ioc m n, m ≤ f x) :
    (Ioc m n).image f = Ico m n ∧
      ∀ B ⊆ Ioc m n, B.Nonempty →
        ∃ x ∈ B, x ∈ insert n ((Ioc m n \ B).image f) ∧
          ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((Ioc m n \ B).image f) := by
  have full : (Ioc m n).image f = Ico m n := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_Ico.mpr ⟨bound x hx,(edge x (top hx)).2.1⟩
    rw [card_image_of_injOn (inj.mono (by exact top)),Nat.card_Ioc,Nat.card_Ico]
  refine ⟨full,?_⟩
  intro B sub ne
  obtain ⟨x,hx,xx,dom⟩ := peel B (sub.trans top) ne
  have lift (y : ℕ) (lo : m ≤ y) (e : y ∈ insert n ((S \ B).image f)) :
      y ∈ insert n ((Ioc m n \ B).image f) := by
    rw [mem_insert] at e ⊢
    refine e.imp_right ?_
    intro mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    obtain ⟨zs,zb⟩ := mem_sdiff.mp hz
    have u := mem_Ico.mpr ⟨lo,(edge z zs).2.1⟩
    rw [← full] at u
    obtain ⟨w,hw,eq⟩ := mem_image.mp u
    have wz := inj (top hw) zs eq
    subst z
    exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,zb⟩,rfl⟩
  exact ⟨x,hx,lift _ (mem_Ioc.mp (sub hx)).1.le xx,fun y hy pr =>
    lift y ((bound _ (sub hx)).trans (mem_Ioo.mp hy).1.le) (dom _ hy pr)⟩

/-- A threshold strictly below n is a restart whenever all sources
above it are present and no assigned edge jumps strictly across it. -/
theorem unskipped (row : IsRow n r)
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)))
    (pos : 0 < m) (lt : m < n)
    (top : Ioc m n ⊆ S) (bound : ∀ x ∈ Ioc m n, m ≤ f x) :
    n-m < r.length ∧
      (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 = n^2 := by
  obtain ⟨full,ready⟩ := restrict_matching inj edge peel top bound
  have moves : ∀ x ∈ Ioc m n, m ≤ f x ∧ f x < n ∧ (x + f x).Prime :=
    fun x hx => ⟨bound x hx,(edge x (top hx)).2⟩
  obtain ⟨len,set,step⟩ := reconstruct row pos (inj.mono (by exact top)) moves ready
  rw [Nat.card_Ioc] at len set step
  have e := OMA.R_oeis_a132075_R1_H1_R1.equality_iff row (d:=n-m) (by omega) len
  rw [show n-(n-m)=m by omega] at e
  refine ⟨len,e.mpr ⟨set,?_⟩⟩
  have used := seen row len step
  rw [set,full,(next_set row len).1,set] at used
  have a : m ∈ insert (r.getD (n-m) 0) (Ioc m n) := by
    rw [← used]
    exact mem_insert_of_mem (mem_Ico.mpr ⟨le_rfl,lt⟩)
  exact ((mem_insert.mp a).resolve_right (by simp)).symm

/-- Conversely, a true cut at m ≥ h must be detected by every
maximal certificate at floor h. This direction uses maximality. -/
theorem detected (row : IsRow n r) (pos : 0 < h)
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)))
    (stop : (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime))
    (hm : h ≤ m) (mn : m < n) (len : n-m < r.length)
    (eq : (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 = n^2) :
    Ioc m n ⊆ S ∧ ∀ x ∈ Ioc m n, m ≤ f x := by
  have e := OMA.R_oeis_a132075_R1_H1_R1.equality_iff row (d:=n-m) (by omega) len
  rw [show n-(n-m)=m by omega] at e
  obtain ⟨top,atM⟩ := e.mp eq
  have high (i : ℕ) (hi : i ≤ n-m) : m ≤ r.getD i 0 := by
    rcases hi.eq_or_lt with v|v
    · rw [v,atM]
    have b : r.getD i 0 ∈ Ioc m n := by
      rw [← top]
      exact (at_prefix len.le).mpr ⟨i,v,rfl⟩
    exact (mem_Ioc.mp b).1.le
  obtain ⟨v,set,st⟩ := reconstruct row pos inj edge peel
  have recorded := seen row v st
  rw [set] at recorded
  have ge : n-m ≤ S.card := by
    by_contra! early
    have a := next_set row v
    have mem : r.getD S.card 0 ∈ insert n (S.image f) \ S := by
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · rw [recorded,a.1]
        exact mem_insert_self _ _
      intro hx
      apply a.2
      rwa [set]
    have g := (row.2.2.1 S.card (by omega)).1
    apply stop _ mem (r.getD (S.card+1) 0) _ g.2.2.2
    refine mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hm.trans (high _ early),g.2.1⟩,?_⟩
    intro used
    apply g.2.2.1
    rw [← List.mem_toFinset,← recorded]
    exact mem_insert_of_mem used
  constructor
  · rw [← top]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (at_prefix len.le).mp hx
    exact set ▸ ((at_prefix v.le).mpr ⟨i,by omega,rfl⟩)
  intro x hx
  rw [← top] at hx
  obtain ⟨i,hi,rfl⟩ := (at_prefix len.le).mp hx
  rw [st i (by omega)]
  exact high _ hi

/-- The exact cut positions can be read as the complement of a union
of open intervals in a single range. This works for an arbitrary floor. -/
theorem cut_iff (row : IsRow n r) (pos : 0 < h)
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)))
    (stop : (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime))
    (hm : h ≤ m) (mn : m < n) :
    let U := (insert h (Icc h n \ S)).max' (insert_nonempty _ _)
    (n-m < r.length ∧
      (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 = n^2) ↔
    m ∈ Icc U (f n) ∧ m ∉ S.biUnion (fun x => Ioo (f x) x) := by
  intro U
  constructor
  · rintro ⟨len,eq⟩
    obtain ⟨top,bound⟩ := detected row pos inj edge peel stop hm mn len eq
    have um : U ≤ m := by
      apply max'_le
      intro t ht
      rcases mem_insert.mp ht with e|missing
      · rwa [e]
      obtain ⟨v,ne⟩ := mem_sdiff.mp missing
      exact le_of_not_gt fun gt => ne (top (mem_Ioc.mpr ⟨gt,(mem_Icc.mp v).2⟩))
    refine ⟨mem_Icc.mpr ⟨um,bound n (mem_Ioc.mpr ⟨mn,le_rfl⟩)⟩,?_⟩
    intro bad
    obtain ⟨x,hx,skips⟩ := mem_biUnion.mp bad
    have xs := (reconstruct row pos inj edge peel).2.1
    rw [← xs] at hx
    obtain ⟨i,hi,rfl⟩ := (at_prefix (reconstruct row pos inj edge peel).1.le).mp hx
    obtain ⟨a,b⟩ := mem_Ioo.mp skips
    exact (not_le.mpr a) (bound _ (mem_Ioc.mpr
      ⟨b,(bounds row i (hi.trans (reconstruct row pos inj edge peel).1)).2⟩))
  rintro ⟨mem,clear⟩
  have um := (mem_Icc.mp mem).1
  have top : Ioc m n ⊆ S := by
    intro x hx
    obtain ⟨gt,le⟩ := mem_Ioc.mp hx
    by_contra missing
    have xu : x ≤ U := le_max' _ _
      (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,le⟩,missing⟩))
    omega
  refine unskipped row inj edge peel (by omega) mn top ?_
  intro x hx
  exact le_of_not_gt fun lt => clear (mem_biUnion.mpr
    ⟨x,top hx,mem_Ioo.mpr ⟨lt,(mem_Ioc.mp hx).1⟩⟩)

/-- The subset test can be replaced by two one-vertex tests and
uniqueness of a perfect matching. The extra diagonal edges are
essential. The right class is the image of the original matching. -/
theorem matching_iff (inj : Set.InjOn f S)
    (edge : ∀ x ∈ S, f x < n ∧ (x + f x).Prime) :
    (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)) ↔
    (∀ x ∈ S, f x ≠ x ∧ x ∈ insert n (S.image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n (S.image f)) ∧
    (∀ g : ℕ → ℕ, S.image g = S.image f →
      (∀ x ∈ S, g x = x ∨ (f x ≤ g x ∧ (x + g x).Prime)) →
      ∀ x ∈ S, g x = f x) := by
  classical
  constructor
  · intro peel
    constructor
    · intro x hx
      obtain ⟨u,hu,prior,dom⟩ := peel {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
      have ux := mem_singleton.mp hu
      subst u
      have inc : insert n ((S \ {x}).image f) ⊆ insert n (S.image f) :=
        insert_subset_insert n (image_mono f sdiff_subset)
      refine ⟨?_,inc prior,fun y hy hp => inc (dom y hy hp)⟩
      intro self
      rcases mem_insert.mp prior with e|old
      · have := (edge x hx).1
        omega
      obtain ⟨v,hv,eq⟩ := mem_image.mp old
      have vv := inj (mem_sdiff.mp hv).1 hx (eq.trans self.symm)
      exact (mem_sdiff.mp hv).2 (mem_singleton.mpr vv)
    intro g same valid
    have gi : Set.InjOn g S := card_image_iff.mp (by rw [same,card_image_of_injOn inj])
    by_contra! bad
    let B := {x ∈ S | g x ≠ f x}
    have ne : B.Nonempty := by
      obtain ⟨x,hx,no⟩ := bad
      exact ⟨x,mem_filter.mpr ⟨hx,no⟩⟩
    obtain ⟨x,hx,prior,dom⟩ := peel B (filter_subset _ _) ne
    obtain ⟨xs,nequal⟩ := mem_filter.mp hx
    have gt : g x < n := by
      have mem : g x ∈ S.image f := by rw [← same]; exact mem_image_of_mem _ xs
      obtain ⟨z,hz,e⟩ := mem_image.mp mem
      rw [← e]
      exact (edge z hz).1
    have earlier : g x ∈ insert n ((S \ B).image f) := by
      rcases valid x xs with id|⟨le,pr⟩
      · rwa [id]
      exact dom _ (mem_Ioo.mpr ⟨lt_of_le_of_ne le nequal.symm,gt⟩) pr
    obtain ⟨v,hv,e⟩ := mem_image.mp ((mem_insert.mp earlier).resolve_left gt.ne)
    obtain ⟨vs,vb⟩ := mem_sdiff.mp hv
    have ve : g v = f v := Classical.byContradiction fun d => vb (mem_filter.mpr ⟨vs,d⟩)
    exact vb ((gi xs vs (ve.trans e).symm) ▸ hx)
  rintro ⟨fixed,unique⟩ B sub ne
  let blocked := fun (T : Finset ℕ) => ∀ x ∈ T, ∃ z ∈ T, z ≠ x ∧
    (f z = x ∨ (f x < f z ∧ (x+f z).Prime))
  by_contra fail
  have obstacle : blocked B := by
    intro x hx
    have xs := sub hx
    obtain ⟨no,prior,dom⟩ := fixed x xs
    by_contra none
    have back (v : ℕ) (mem : v ∈ insert n (S.image f))
        (alt : v = x ∨ (f x < v ∧ (x+v).Prime)) :
        v ∈ insert n ((S \ B).image f) := by
      rw [mem_insert] at mem ⊢
      refine mem.imp_right ?_
      rintro old
      obtain ⟨z,hz,rfl⟩ := mem_image.mp old
      have diff : z ≠ x := by
        intro eq
        subst z
        exact alt.elim no (fun p => (lt_irrefl _ p.1))
      exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,fun h => none ⟨z,h,diff,alt⟩⟩,rfl⟩
    exact fail ⟨x,hx,back x prior (Or.inl rfl),fun y hy pr =>
      back y (dom y hy pr) (Or.inr ⟨(mem_Ioo.mp hy).1,pr⟩)⟩
  let C := {T ∈ B.powerset | T.Nonempty ∧ blocked T}
  have has : C.Nonempty :=
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (by rfl),ne,obstacle⟩⟩
  obtain ⟨T,hT,least⟩ := exists_min_image C Finset.card has
  obtain ⟨tB,alive,arrows⟩ := mem_filter.mp hT
  have tS := (mem_powerset.mp tB).trans sub
  unfold blocked at arrows
  choose! q hq using arrows
  have smaller : T.image q ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hq _ hx).1
  have cycle : T.image q = T := by
    apply eq_of_subset_of_card_le smaller
    apply least
    refine mem_filter.mpr ⟨mem_powerset.mpr (smaller.trans (mem_powerset.mp tB)),
      alive.image q,?_⟩
    intro x hx
    exact ⟨_,mem_image_of_mem q (smaller hx),(hq x (smaller hx)).2⟩
  let g := fun x => if x ∈ T then f (q x) else f x
  have same : S.image g = S.image f := by
    ext z
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases v : x ∈ T
      · exact ⟨q x,tS (hq x v).1,by simp [g,v]⟩
      exact ⟨x,hx,by simp [g,v]⟩
    rintro ⟨x,hx,rfl⟩
    by_cases v : x ∈ T
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp (show x ∈ T.image q by rwa [cycle])
      exact ⟨u,tS hu,by simp [g,hu]⟩
    exact ⟨x,hx,by simp [g,v]⟩
  have ok : ∀ x ∈ S, g x = x ∨ (f x ≤ g x ∧ (x + g x).Prime) := by
    intro x hx
    by_cases v : x ∈ T
    · simp only [g,if_pos v]
      exact (hq x v).2.2.imp_right (fun a => ⟨a.1.le,a.2⟩)
    simp only [g,if_neg v]
    exact Or.inr ⟨le_rfl,(edge x hx).2⟩
  obtain ⟨x,hx⟩ := alive
  have e := unique g same ok x (tS hx)
  simp only [g,if_pos hx] at e
  exact (hq x hx).2.1 (inj (tS (hq x hx).1) (tS hx) e)

/-- Discarding every interval contained in a jump from a higher source
leaves the union unchanged. The surviving sources and their targets both
increase, so each prime label is used at most once in this test. -/
theorem compression (inj : Set.InjOn f S)
    (edge : ∀ x ∈ S, (x + f x).Prime) :
    let R := {x ∈ S | ∀ y ∈ S, x < y → f x < f y}
    S.biUnion (fun x => Ioo (f x) x) = R.biUnion (fun x => Ioo (f x) x) ∧
    Set.InjOn (fun x => x + f x) R ∧
    ∀ p ∈ R.image (fun x => x + f x), p.Prime := by
  classical
  intro R
  have dominates (x : ℕ) (hx : x ∈ S) : ∃ z ∈ R, x ≤ z ∧ f z ≤ f x := by
    let T := {z ∈ S | x ≤ z}
    have ne : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
    obtain ⟨z,hz,least⟩ := exists_min_image T f ne
    obtain ⟨mem,xz⟩ := mem_filter.mp hz
    refine ⟨z,mem_filter.mpr ⟨mem,?_⟩,xz,least x (mem_filter.mpr ⟨hx,le_rfl⟩)⟩
    intro y hy zy
    exact lt_of_le_of_ne (least y (mem_filter.mpr ⟨hy,by omega⟩))
      (fun eq => zy.ne (inj mem hy eq))
  have sub : R ⊆ S := filter_subset _ _
  refine ⟨?_,?_,?_⟩
  · ext m
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨x,hx,cross⟩
      obtain ⟨z,hz,v,w⟩ := dominates x hx
      rw [mem_Ioo] at cross
      exact ⟨z,hz,mem_Ioo.mpr (by omega)⟩
    rintro ⟨x,hx,cross⟩
    exact ⟨x,sub hx,cross⟩
  · intro x hx y hy e
    change x + f x = y + f y at e
    rcases lt_trichotomy x y with xy|xy|xy
    · have := (mem_filter.mp hx).2 y (sub hy) xy
      omega
    · exact xy
    have := (mem_filter.mp hy).2 x (sub hx) xy
    omega
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact edge x (sub hx)

/-- A numerical obstruction to a failed descent. If a row has no
restart at or above h, the retained jumps have to pay for every
threshold from the largest missing source up to n-1. -/
theorem obstruction (row : IsRow n r) (pos : 0 < h) (hn : h ≤ n)
    (inj : Set.InjOn f S) (edge : (∀ x ∈ S, h ≤ f x ∧ f x < n ∧ (x + f x).Prime))
    (peel : (∀ B ⊆ S, B.Nonempty → ∃ x ∈ B, x ∈ insert n ((S \ B).image f) ∧
      ∀ y ∈ Ioo (f x) n, (x+y).Prime → y ∈ insert n ((S \ B).image f)))
    (stop : (∀ t ∈ insert n (S.image f) \ S, ∀ y ∈ Ico h n \ S.image f, ¬ (t+y).Prime))
    (none : ∀ m ∈ Ico h n, n-m < r.length →
      (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 ≠ n^2) :
    let R := {x ∈ S | ∀ y ∈ S, x < y → f x < f y}
    let U := (insert h (Icc h n \ S)).max' (insert_nonempty _ _)
    R.card ≤ (2*n).primeCounting - (2*h-1).primeCounting ∧
      n-U ≤ ∑ x ∈ R, (x - f x - 1) := by
  intro R U
  obtain ⟨same,distinctPrimes,pr⟩ := compression inj (fun x hx => (edge x hx).2.2)
  have mems (x : ℕ) (xs : x ∈ S) : h ≤ x ∧ x ≤ n := by
    obtain ⟨y,hy,found,_⟩ := peel {x} (singleton_subset_iff.mpr xs) (singleton_nonempty _)
    have yx := mem_singleton.mp hy
    subst y
    rcases mem_insert.mp found with eq|inside
    · omega
    obtain ⟨w,hw,rfl⟩ := mem_image.mp inside
    have e := edge w (mem_sdiff.mp hw).1
    omega
  constructor
  · have inc : R.image (fun x => x + f x) ⊆ (2*n).primesLE \ (2*h-1).primesLE := by
      intro p hp
      have prime := pr p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      have xs := (mem_filter.mp hx).1
      have a := mems x xs
      have b := edge x xs
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,prime⟩,
        fun bad => by have := (Nat.mem_primesLE.mp bad).1; omega⟩
    have sub : (2*h-1).primesLE ⊆ (2*n).primesLE := by
      intro p hp
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega,pr⟩
    have a := card_le_card inc
    rw [card_image_of_injOn distinctPrimes,card_sdiff_of_subset sub,
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at a
    exact a
  have sub : Ico U n ⊆ S.biUnion (fun x => Ioo (f x) x) := by
    intro m hm
    obtain ⟨um,mn⟩ := mem_Ico.mp hm
    have low : h ≤ m := le_trans (le_max' _ _ (mem_insert_self _ _)) um
    have start : n ∈ S := by
      by_contra miss
      have u : n ≤ U := le_max' _ _
        (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,miss⟩))
      omega
    by_cases big : f n < m
    · exact mem_biUnion.mpr ⟨n,start,mem_Ioo.mpr ⟨big,mn⟩⟩
    by_contra notin
    obtain ⟨len,e⟩ := (cut_iff row pos inj edge peel stop low mn).mpr
      ⟨mem_Icc.mpr ⟨um,by omega⟩,notin⟩
    exact none m (mem_Ico.mpr ⟨low,mn⟩) len e
  rw [same] at sub
  have cost := (card_le_card sub).trans card_biUnion_le
  simpa only [Nat.card_Ico,Nat.card_Ioo] using cost

/-- A complementary bound inside one row. Charge each cut at m to
its incoming edge. If m < b are two cuts the endpoints of the edge
into m are at most b, whereas the edge into b comes from above b. -/
theorem row_count (row : IsRow n r) (pos : 0 < h) (hn : h ≤ n)
    (C : Finset ℕ) (spec : ∀ m ∈ C, h ≤ m ∧ m < n ∧ n-m < r.length ∧
      (∑ i ∈ range (n-m), (r.getD i 0 + r.getD (i+1) 0)) + m^2 = n^2) :
    C.card ≤ (2*n-1).primeCounting - (2*h).primeCounting := by
  let prev := fun m : ℕ => r.getD (n-m-1) 0
  let P := (2*n-1).primesLE \ (2*h).primesLE
  have hit (m : ℕ) (hm : m ∈ C) :
      (r.take (n-m)).toFinset = Ioc m n ∧ prev m ∈ Ioc m n ∧ (prev m + m).Prime := by
    obtain ⟨lo,lt,len,e⟩ := spec m hm
    have c := OMA.R_oeis_a132075_R1_H1_R1.equality_iff row (d:=n-m) (by omega) len
    rw [show n-(n-m)=m by omega] at c
    obtain ⟨top,atM⟩ := c.mp e
    refine ⟨top,?_,?_⟩
    · rw [← top]
      exact (at_prefix len.le).mpr ⟨n-m-1,by omega,rfl⟩
    have pr := (row.2.2.1 (n-m-1) (by omega)).1.2.2.2
    rwa [show n-m-1+1=n-m by omega,atM] at pr
  have ord (m b : ℕ) (hm : m ∈ C) (hb : b ∈ C) (lt : m < b) : prev m ≤ b := by
    have v := (spec m hm).2.2.1
    have w := spec b hb
    by_contra! large
    have mem : prev m ∈ (r.take (n-b)).toFinset := by
      rw [(hit b hb).1]
      exact mem_Ioc.mpr ⟨large,(mem_Ioc.mp (hit m hm).2.1).2⟩
    obtain ⟨j,hj,e⟩ := (at_prefix w.2.2.1.le).mp mem
    exact distinct row (i:=j) (j:=n-m-1) (by omega) (by omega) e
  have small : C.card ≤ P.card := by
    apply card_le_card_of_injOn (fun m => prev m + m)
    · intro m hm
      change prev m + m ∈ P
      have a := spec m hm
      obtain ⟨_,v,pr⟩ := hit m hm
      rw [mem_Ioc] at v
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
        fun bad => by have := (Nat.mem_primesLE.mp bad).1; omega⟩
    intro m hm b hb eq
    change prev m + m = prev b + b at eq
    rcases lt_trichotomy m b with lt|e|gt
    · have := ord m b hm hb lt
      have := (mem_Ioc.mp (hit b hb).2.1).1
      omega
    · exact e
    have := ord b m hb hm gt
    have := (mem_Ioc.mp (hit m hm).2.1).1
    omega
  by_cases t : h = n
  · have empty : C = ∅ := eq_empty_iff_forall_notMem.mpr fun m hm => by
      have := spec m hm
      omega
    simp [empty]
  have inc : (2*h).primesLE ⊆ (2*n-1).primesLE := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,pr⟩
  unfold P at small
  rwa [card_sdiff_of_subset inc,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at small

/-- A uniform counting bound for early descent, independent of both
hypotheses. Here K may depend on X. For K = 1, 2 or 3 the bounds coincide. -/
theorem early_count (X K : ℕ) (xp : 0 < X) (kp : 0 < K) (A : Finset ℕ)
    (spec : ∀ n, n ∈ A ↔ n ≤ X ∧ ∃ r, IsRow n r ∧ ∃ d,
      0 < d ∧ d ≤ K ∧ d < r.length ∧
      (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (n-d)^2 = n^2) :
    (2*X).primeCounting-1 ≤ A.card ∧
      A.card ≤ ((2*X).primeCounting-1) * max 1 (K/2) := by
  let P := (2*X).primesLE.erase 2
  have card : P.card = (2*X).primeCounting-1 := by
    have two : 2 ∈ (2*X).primesLE := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
    exact (card_erase_of_mem two).trans (by rw [Nat.primesLE_card_eq_primeCounting])
  have odd (p : ℕ) (hp : p ∈ P) : p ≤ 2*X ∧ 3 ≤ p ∧ p%2 = 1 ∧ p.Prime := by
    obtain ⟨ne,good⟩ := mem_erase.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp good
    exact ⟨le,by have := pr.two_le; omega,pr.eq_two_or_odd.resolve_left ne,pr⟩
  rw [← card]
  constructor
  · apply card_le_card_of_injOn (fun p => (p+1)/2)
    · intro p hp
      obtain ⟨le,ge,par,pr⟩ := odd p hp
      let n := (p+1)/2
      obtain ⟨r,row⟩ := OMA.R_oeis_a132075_R1_H1_R1.exists_row (n:=n) (by omega)
      have start := hd row
      have allowed : Eligible n r 0 (n-1) := by
        refine ⟨by omega,by omega,?_,?_⟩
        · intro mem
          obtain ⟨j,hj,e⟩ := (at_prefix start.2).mp (List.mem_toFinset.mpr mem)
          rw [show j=0 by omega,start.1] at e
          omega
        rwa [start.1,show n+(n-1)=p by omega]
      obtain ⟨len,next⟩ := take_forced row start.2 allowed
        (fun y hy => by rw [mem_Ioo] at hy; omega)
      refine (spec n).mpr ⟨by omega,r,row,1,by omega,kp,len,?_⟩
      rw [sum_range_one,start.1,zero_add,← next]
      have l : 1 ≤ n := by omega
      nlinarith [Nat.sub_add_cancel l]
    intro p hp q hq e
    have o := (odd p hp).2.2.1
    have t := (odd q hq).2.2.1
    dsimp at e
    omega
  let L := max 1 (K/2)
  let window := fun p : ℕ => Ico ((p+1)/2) ((p+1)/2+L)
  have inc : A ⊆ P.biUnion window := by
    intro n hn
    obtain ⟨nx,r,row,d,pos,dk,len,e⟩ := (spec n).mp hn
    have steps : Eligible n r 0 (r.getD 1 0) := (row.2.2.1 0 (by omega)).1
    have yl := steps.1
    have yn := steps.2.1
    have pr := steps.2.2.2
    rw [(hd row).1] at pr
    let p := n + r.getD 1 0
    have good : p ∈ P := mem_erase.mpr ⟨by omega,Nat.mem_primesLE.mpr ⟨by omega,pr⟩⟩
    have par := (odd p good).2.2.1
    have dn : d < n := by
      have v : (r.take r.length).toFinset ⊆ Icc 1 n := by
        intro y hy
        obtain ⟨i,hi,rfl⟩ := (at_prefix le_rfl).mp hy
        exact mem_Icc.mpr (bounds row i hi)
      have w := card_le_card v
      rw [count row _ le_rfl,Nat.card_Icc] at w
      omega
    have c := (OMA.R_oeis_a132075_R1_H1_R1.equality_iff row dn len).mp e
    refine mem_biUnion.mpr ⟨p,good,mem_Ico.mpr ?_⟩
    by_cases small : d=1
    · have g := c.2
      rw [small] at g
      omega
    have bound : r.getD 1 0 ∈ Ioc (n-d) n := by
      rw [← c.1]
      exact (at_prefix len.le).mpr ⟨1,by omega,rfl⟩
    rw [mem_Ioc] at bound
    omega
  exact (card_le_card inc).trans (card_biUnion_le.trans (by simp [window,L]))

open Filter in
/-- Even with a growing time allowance K(X) = o(log(2X)), the
proportion up to X that can restart within this allowance tends to 0. -/
theorem sparse (K : ℕ → ℕ) (kp : ∀ X, 0 < K X)
    (slow : Tendsto (fun X => (K X : ℝ) / Real.log (2*X)) atTop (nhds 0))
    (A : ℕ → Finset ℕ)
    (spec : ∀ X n, n ∈ A X ↔ n ≤ X ∧ ∃ r, IsRow n r ∧ ∃ d,
      0 < d ∧ d ≤ K X ∧ d < r.length ∧
      (∑ i ∈ range d, (r.getD i 0 + r.getD (i+1) 0)) + (n-d)^2 = n^2) :
    Tendsto (fun X => ((A X).card : ℝ) / X) atTop (nhds 0) := by
  have grows : Tendsto (fun X : ℕ => 2*(X : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have lim := slow.const_mul (2 * (Real.log 4 + 1))
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (by intro X; positivity)) ?_
  filter_upwards [eventually_ge_atTop 1,
    grows.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))] with X hx hx'
  have ub := (early_count X (K X) hx (kp X) (A X) (spec X)).2
  have size : (A X).card ≤ (2*X).primeCounting * K X :=
    ub.trans (Nat.mul_le_mul (Nat.sub_le _ _) (by have := kp X; omega))
  have eq : ⌊2*(X : ℝ)⌋₊ = 2*X := by
    simpa using (Nat.floor_natCast (R:=ℝ) (2*X))
  rw [eq] at hx'
  have x : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X from hx)
  calc
    _ ≤ ((2*X).primeCounting : ℝ) * K X / X :=
      div_le_div_of_nonneg_right (by exact_mod_cast size) x.le
    _ ≤ ((Real.log 4+1)*(2*X)/Real.log (2*X)) * K X / X :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx' (by positivity)) x.le
    _ = _ := by
      rw [div_eq_iff x.ne']
      ring

/-- Necessity of both tests, with no uniformity assumption on the
chosen cut beyond the quantifiers in the parent. -/
theorem necessary (short : OMA.R_oeis_a132075_R1_H1_R1.H1) : H1 ∧ H2 := by
  obtain ⟨N,hN⟩ := short
  constructor
  · refine ⟨N+1,?_⟩
    intro n hn h S f inj edge peel stop
    obtain ⟨r,row⟩ := OMA.R_oeis_a132075_R1_H1_R1.exists_row (n:=n) (by omega)
    obtain ⟨d,pos,half,len,e⟩ := hN n (by omega) r row
    have z : n-(n-d)=d := by omega
    obtain ⟨top,bd⟩ := detected row (by omega) inj edge peel stop
      (m:=n-d) (by omega) (by omega) (by rwa [z]) (by rwa [z])
    have here : n ∈ Ioc (n-d) n := mem_Ioc.mpr ⟨by omega,le_rfl⟩
    exact ⟨top here,fun x hx => top (mem_Ioc.mpr
      ⟨lt_of_le_of_lt (bd n here) (mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2⟩)⟩
  refine ⟨N+1,?_⟩
  intro n hn h S f inj edge peel stop _ _ U cover
  obtain ⟨r,row⟩ := OMA.R_oeis_a132075_R1_H1_R1.exists_row (n:=n) (by omega)
  obtain ⟨d,pos,half,len,e⟩ := hN n (by omega) r row
  have z : n-(n-d)=d := by omega
  obtain ⟨mem,clear⟩ := (cut_iff row (by omega) inj edge peel stop
    (m:=n-d) (by omega) (by omega)).mp ⟨by rwa [z],by rwa [z]⟩
  exact clear (cover mem)

theorem main : H1 → H2 → OMA.R_oeis_a132075_R1_H1_R1.H1 := by
  rintro ⟨N,band⟩ ⟨M,noCover⟩
  refine ⟨N+M+1,?_⟩
  intro n hn r row
  let h := (n+1)/2
  have pos : 0 < h := by omega
  obtain ⟨S,f,inj,edge,peel,stop⟩ := certificate row pos (by omega)
  obtain ⟨start,top⟩ := band n (by omega) S f inj edge peel stop
  have failure := noCover n (by omega) S f inj edge peel stop start top
  obtain ⟨m,mem,clear⟩ := not_subset.mp failure
  obtain ⟨um,hi⟩ := mem_Icc.mp mem
  have low : h ≤ m := le_trans (le_max' _ _ (mem_insert_self _ _)) um
  have lt := hi.trans_lt (edge n start).2.1
  obtain ⟨len,e⟩ := (cut_iff row pos inj edge peel stop low lt).mpr ⟨mem,clear⟩
  refine ⟨n-m,by omega,by omega,len,?_⟩
  rwa [show n-(n-m)=m by omega]

end OMA.R_oeis_a132075_R1_H1_R1_H1_R1
