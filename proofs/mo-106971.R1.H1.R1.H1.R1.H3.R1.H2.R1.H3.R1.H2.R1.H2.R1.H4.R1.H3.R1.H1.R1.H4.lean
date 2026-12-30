import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

-- Step mo-106971.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.R1.H4
-- Credit: @benfavre

noncomputable section

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.augmentationMul
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cube
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.box
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.cellDegree
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Word
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave_perm
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams_length
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams_length
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.innerFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridChain
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridInner
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

namespace MO106971H4

open scoped Classical

private abbrev Cell' := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
private abbrev Chains' := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
private abbrev Word' := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Word
private abbrev Row' := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row
private abbrev Grid' := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid
private abbrev Event' := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event
private abbrev sgn := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign
private abbrev shuf {A : Type} := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle (fun _ : A => 0)
private abbrev interl {A : Type} := @OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave A

private def toChain {α : Type} (l : List (α × ℤ)) : α →₀ ℤ :=
  (l.map fun p => Finsupp.single p.1 p.2).sum

private lemma single_eq_smul {α : Type} (x : α) (c : ℤ) :
    Finsupp.single x c = c • Finsupp.single x 1 := by
  simp [Finsupp.smul_single]

private lemma lmapDomain_single {α β : Type} (f : α → β) (a : α) (c : ℤ) :
    Finsupp.lmapDomain ℤ ℤ f (Finsupp.single a c) = Finsupp.single (f a) c := by
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma mem_support_single_add {α : Type} {l x : α} {c : ℤ} {f : α →₀ ℤ}
    (hl : l ∉ f.support) (hc : c ≠ 0) :
    x ∈ (Finsupp.single l c + f).support ↔ x = l ∨ x ∈ f.support := by
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
  by_cases hxl : x = l
  · subst hxl
    have hf0 : f x = 0 := Classical.not_not.mp (by simpa [Finsupp.mem_support_iff] using hl)
    simp [hf0, hc]
  · simp [Finsupp.single_eq_of_ne (Ne.symm hxl), hxl]

private lemma toChain_nil {α : Type} : toChain ([] : List (α × ℤ)) = 0 := rfl

private lemma toChain_cons {α : Type} (p : α × ℤ) (l : List (α × ℤ)) :
    toChain (p :: l) = Finsupp.single p.1 p.2 + toChain l := rfl

private lemma mem_of_mem_support_toChain {α : Type} {l : List (α × ℤ)} {x : α}
    (hx : x ∈ (toChain l).support) : ∃ c, (x, c) ∈ l := by
  by_contra h
  push Not at h
  have h0 : toChain l x = 0 := by
    clear hx
    induction l with
    | nil => simp [toChain]
    | cons p t ih =>
      rw [toChain_cons, Finsupp.add_apply, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), add_zero]
      exact Finsupp.single_eq_of_ne (fun he => h p.2 (he ▸ List.mem_cons_self))
  exact Finsupp.mem_support_iff.mp hx h0

private lemma toChain_append {α : Type} (l₁ l₂ : List (α × ℤ)) :
    toChain (l₁ ++ l₂) = toChain l₁ + toChain l₂ := by
  simp [toChain, List.map_append, List.sum_append]

private lemma toChain_flatMap {α β : Type} (l : List α) (g : α → List (β × ℤ)) :
    toChain (l.flatMap g) = (l.map fun x => toChain (g x)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, toChain_append, ih]

private lemma toChain_map_mul {α β : Type} (l : List (α × ℤ)) (f : α → β) (s : ℤ) :
    toChain (l.map fun p => (f p.1, s * p.2)) = s • Finsupp.lmapDomain ℤ ℤ f (toChain l) := by
  induction l with
  | nil => simp [toChain]
  | cons p t ih =>
    rcases p with ⟨a, c⟩
    simp only [List.map_cons, toChain_cons, map_add, smul_add, ih]
    simp [Finsupp.lmapDomain_apply, Finsupp.smul_single, smul_eq_mul]

private lemma toChain_map_mul_right {α β : Type} (l : List (α × ℤ)) (f : α → β) (s : ℤ) :
    toChain (l.map fun p => (f p.1, p.2 * s)) = s • Finsupp.lmapDomain ℤ ℤ f (toChain l) := by
  have h : (l.map fun p => (f p.1, p.2 * s)) = l.map fun p => (f p.1, s * p.2) := by
    refine List.map_congr_left fun p _ => ?_
    rcases p with ⟨l, c⟩
    dsimp only [Function.comp_def]
    ext <;> [rfl; ring]
  rw [h, toChain_map_mul]

private lemma toChain_map_id {α β : Type} (l : List (α × ℤ)) (f : α → β) :
    toChain (l.map fun p => (f p.1, p.2)) = Finsupp.lmapDomain ℤ ℤ f (toChain l) := by
  have h := toChain_map_mul l f 1
  simpa using h

private lemma linearCombination_toChain {α M : Type} [AddCommGroup M]
    (F : α → M) (l : List (α × ℤ)) :
    Finsupp.linearCombination ℤ F (toChain l) = (l.map fun p => p.2 • F p.1).sum := by
  induction l with
  | nil => simp [toChain]
  | cons p t ih =>
    rcases p with ⟨a, c⟩
    simp only [toChain_cons, map_add, Finsupp.linearCombination_single, List.map_cons, List.sum_cons, ih]

private lemma barWeight_zero {A : Type} (l : List A) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight (fun _ : A => 0) l = l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight, List.map_cons, List.sum_cons]
    change 1 + OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight (fun _ : A => 0) t = t.length + 1
    rw [ih]; omega

private lemma sgn_add (a b : ℕ) : sgn (a + b) = sgn a * sgn b := by
  simp [sgn, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign, pow_add]

private lemma sgn_succ (a : ℕ) : sgn (a + 1) = - sgn a := by
  simp [sgn, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign, pow_succ]

private lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]

private lemma shuf_nil_left {A : Type} (r : List A) : shuf [] r = [(r, 1)] := by
  simp [shuf, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]

private lemma shuf_nil_right {A : Type} (l : List A) : shuf l [] = [(l, 1)] := by
  cases l <;> simp [shuf, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]

private lemma shuf_cons_cons {A : Type} (a : A) (as : List A) (b : A) (bs : List A) :
    shuf (a :: as) (b :: bs) =
      ((shuf as (b :: bs)).map fun (l, c) => (a :: l, c)) ++
      ((shuf (a :: as) bs).map fun (l, c) => (b :: l, sgn (as.length + 1) * c)) := by
  rw [shuf, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]
  simp [barWeight_zero, sgn, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]

private lemma shuf_map {A B : Type} (f : A → B) (l r : List A) :
    shuf (l.map f) (r.map f) = (shuf l r).map fun (w, c) => (w.map f, c) := by
  generalize hn : l.length + r.length = n
  induction n using Nat.strong_induction_on generalizing l r with
  | h n ih =>
    cases l with
    | nil => simp [shuf_nil_left]
    | cons a as =>
      cases r with
      | nil => simp [shuf_nil_right]
      | cons b bs =>
        simp only [List.map_cons, shuf_cons_cons, List.length_map, List.map_append, List.map_map]
        have h1 := ih (as.length + (b :: bs).length) (by simp_all; omega) as (b :: bs) rfl
        have h2 := ih ((a :: as).length + bs.length) (by simp_all; omega) (a :: as) bs rfl
        rw [List.map_cons] at h1 h2
        rw [h1, h2]
        simp [List.map_map, Function.comp_def]

private lemma interleave_map {A B : Type} (f : A → B) (ss : List (List A)) :
    interl (ss.map (List.map f)) = (interl ss).map fun (w, c) => (w.map f, c) := by
  induction ss with
  | nil => simp [interl, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave]
  | cons s rest ih =>
    simp only [List.map_cons, interl,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave]
    change (interl (rest.map (List.map f))).flatMap _ = _
    rw [ih, List.flatMap_map, List.map_flatMap]
    congr 1
    funext ⟨tail, c⟩
    dsimp only
    change (shuf (s.map f) (tail.map f)).map (fun x => (x.1, x.2 * c)) =
      ((shuf s tail).map (fun x => (x.1, x.2 * c))).map (fun x => (x.1.map f, x.2))
    rw [shuf_map]
    simp [List.map_map, Function.comp_def]

-- Section 1: Universal simplicial bar differential and Eilenberg-Zilber identity for any AddCommGroup M

section BarEZ

variable {M : Type} [AddCommGroup M]

private def shufC (A B : List M) : List M →₀ ℤ := toChain (shuf A B)

private def shufBil : (List M →₀ ℤ) →ₗ[ℤ] (List M →₀ ℤ) →ₗ[ℤ] (List M →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun A => Finsupp.linearCombination ℤ fun B => shufC A B

private lemma shufBil_single (A B : List M) :
    shufBil (Finsupp.single A 1) (Finsupp.single B 1) = shufC A B := by
  simp [shufBil]

private lemma shufC_nil_left (B : List M) : shufC ([] : List M) B = Finsupp.single B 1 := by
  simp [shufC, shuf_nil_left, toChain]

private lemma shufC_nil_right (A : List M) : shufC A ([] : List M) = Finsupp.single A 1 := by
  simp [shufC, shuf_nil_right, toChain]

private lemma shufC_cons_cons (a : M) (as : List M) (b : M) (bs : List M) :
    shufC (a :: as) (b :: bs) =
      Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufC as (b :: bs)) +
      sgn (as.length + 1) • Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufC (a :: as) bs) := by
  simp [shufC, shuf_cons_cons, toChain_append, toChain_map_id, toChain_map_mul]

private def barDList : List M → List (List M × ℤ)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    [(b :: rest, 1), ((a + b) :: rest, -1), (a :: rest, 1)] ++
    (barDList (b :: rest)).map fun (l, c) => (a :: l, -c)

private def barD (L : List M) : List M →₀ ℤ := toChain (barDList L)

private def barDLin : (List M →₀ ℤ) →ₗ[ℤ] (List M →₀ ℤ) :=
  Finsupp.linearCombination ℤ barD

private lemma barDLin_single (L : List M) : barDLin (Finsupp.single L 1) = barD L := by
  simp [barDLin]

private lemma barD_nil : barD ([] : List M) = 0 := rfl

private lemma barD_singleton (a : M) : barD [a] = 0 := rfl

private lemma barD_cons_cons (a b : M) (rest : List M) :
    barD (a :: b :: rest) =
      Finsupp.single (b :: rest) 1 -
      Finsupp.single ((a + b) :: rest) 1 +
      Finsupp.single (a :: rest) 1 -
      Finsupp.lmapDomain ℤ ℤ (a :: ·) (barD (b :: rest)) := by
  simp only [barD, barDList, toChain_append, toChain_cons, toChain_nil, add_zero]
  have hneg : toChain ((barDList (b :: rest)).map fun (l, c) => (a :: l, -c)) =
      - Finsupp.lmapDomain ℤ ℤ (a :: ·) (toChain (barDList (b :: rest))) := by
    have h1 : ((barDList (b :: rest)).map fun (l, c) => (a :: l, -c)) =
        (barDList (b :: rest)).map fun p => (a :: p.1, (-1 : ℤ) * p.2) := by
      refine List.map_congr_left fun p _ => ?_
      ext <;> [rfl; ring]
    rw [h1, toChain_map_mul]
    simp
  rw [hneg]
  have hsingle : Finsupp.single ((a + b) :: rest) (-1 : ℤ) = - Finsupp.single ((a + b) :: rest) (1 : ℤ) := by
    rw [← Finsupp.single_neg]
  rw [hsingle]
  abel

private def mergeHead (a : M) : (List M →₀ ℤ) →ₗ[ℤ] (List M →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun
    | [] => 0
    | x :: xs => Finsupp.single ((a + x) :: xs) 1

private def replHead (a : M) : (List M →₀ ℤ) →ₗ[ℤ] (List M →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun
    | [] => 0
    | _ :: xs => Finsupp.single (a :: xs) 1

private lemma mergeHead_cons (a x : M) (xs : List M) :
    mergeHead a (Finsupp.single (x :: xs) 1) = Finsupp.single ((a + x) :: xs) 1 := by
  simp [mergeHead]

private lemma replHead_cons (a x : M) (xs : List M) :
    replHead a (Finsupp.single (x :: xs) 1) = Finsupp.single (a :: xs) 1 := by
  simp [replHead]

private lemma mergeHead_lmapDomain_cons (a x : M) (X : List M →₀ ℤ) :
    mergeHead a (Finsupp.lmapDomain ℤ ℤ (x :: ·) X) = Finsupp.lmapDomain ℤ ℤ ((a + x) :: ·) X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | single l c =>
    rw [lmapDomain_single, lmapDomain_single, single_eq_smul (x :: l) c,
      map_smul, mergeHead_cons, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma replHead_lmapDomain_cons (a x : M) (X : List M →₀ ℤ) :
    replHead a (Finsupp.lmapDomain ℤ ℤ (x :: ·) X) = Finsupp.lmapDomain ℤ ℤ (a :: ·) X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | single l c =>
    rw [lmapDomain_single, lmapDomain_single, single_eq_smul (x :: l) c,
      map_smul, replHead_cons, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma barDLin_lmapDomain_cons_of_nonempty (a : M) (X : List M →₀ ℤ)
    (hne : ∀ l ∈ X.support, l ≠ []) :
    barDLin (Finsupp.lmapDomain ℤ ℤ (a :: ·) X) =
      X - mergeHead a X + replHead a X - Finsupp.lmapDomain ℤ ℤ (a :: ·) (barDLin X) := by
  induction X using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc ih =>
    have hlne : l ≠ [] := hne l ((mem_support_single_add hl hc).mpr (Or.inl rfl))
    have hfne : ∀ y ∈ f.support, y ≠ [] := fun y hy =>
      hne y ((mem_support_single_add hl hc).mpr (Or.inr hy))
    simp only [map_add, ih hfne]
    rcases List.exists_cons_of_ne_nil hlne with ⟨x, xs, rfl⟩
    have h1 : barDLin (Finsupp.lmapDomain ℤ ℤ (a :: ·) (Finsupp.single (x :: xs) c)) =
        Finsupp.single (x :: xs) c - mergeHead a (Finsupp.single (x :: xs) c) +
        replHead a (Finsupp.single (x :: xs) c) -
        Finsupp.lmapDomain ℤ ℤ (a :: ·) (barDLin (Finsupp.single (x :: xs) c)) := by
      rw [single_eq_smul (x :: xs) c]
      simp only [map_smul, lmapDomain_single, barDLin_single, mergeHead_cons, replHead_cons,
        barD_cons_cons, smul_sub, smul_add]
    rw [h1]
    abel

private lemma shufC_support_nonempty_of_right {A B : List M} (hB : B ≠ []) :
    ∀ l ∈ (shufC A B).support, l ≠ [] := by
  intro l hl hnil
  subst hnil
  obtain ⟨c, hc⟩ := mem_of_mem_support_toChain hl
  cases A with
  | nil =>
    rw [shuf_nil_left] at hc
    exact hB (Prod.mk.inj (List.mem_singleton.mp hc)).1.symm
  | cons a as =>
    cases B with
    | nil => exact absurd rfl hB
    | cons b bs =>
      rw [shuf_cons_cons] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨⟨w, d⟩, _, hw⟩ := List.mem_map.mp h1
        exact List.cons_ne_nil _ _ (Prod.mk.inj hw).1
      · obtain ⟨⟨w, d⟩, _, hw⟩ := List.mem_map.mp h2
        exact List.cons_ne_nil _ _ (Prod.mk.inj hw).1

private lemma shufC_support_nonempty_of_left {A B : List M} (hA : A ≠ []) :
    ∀ l ∈ (shufC A B).support, l ≠ [] := by
  intro l hl hnil
  subst hnil
  obtain ⟨c, hc⟩ := mem_of_mem_support_toChain hl
  cases A with
  | nil => exact absurd rfl hA
  | cons a as =>
    cases B with
    | nil =>
      rw [shuf_nil_right] at hc
      exact List.cons_ne_nil _ _ (Prod.mk.inj (List.mem_singleton.mp hc)).1.symm
    | cons b bs =>
      rw [shuf_cons_cons] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨⟨w, d⟩, _, hw⟩ := List.mem_map.mp h1
        exact List.cons_ne_nil _ _ (Prod.mk.inj hw).1
      · obtain ⟨⟨w, d⟩, _, hw⟩ := List.mem_map.mp h2
        exact List.cons_ne_nil _ _ (Prod.mk.inj hw).1

private lemma shufBil_lmapDomain_cons_left (a : M) (X : List M →₀ ℤ) (b : M) (bs : List M)
    (hlen : ∀ l ∈ X.support, l.length = n) :
    shufBil (Finsupp.lmapDomain ℤ ℤ (a :: ·) X) (Finsupp.single (b :: bs) 1) =
      Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufBil X (Finsupp.single (b :: bs) 1)) +
      sgn (n + 1) • Finsupp.lmapDomain ℤ ℤ (b :: ·)
        (shufBil (Finsupp.lmapDomain ℤ ℤ (a :: ·) X) (Finsupp.single bs 1)) := by
  induction X using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc ih =>
    have hll : l.length = n := hlen l ((mem_support_single_add hl hc).mpr (Or.inl rfl))
    have hfl : ∀ y ∈ f.support, y.length = n := fun y hy =>
      hlen y ((mem_support_single_add hl hc).mpr (Or.inr hy))
    simp only [map_add, LinearMap.add_apply, ih hfl, smul_add]
    have h1 : shufBil (Finsupp.lmapDomain ℤ ℤ (a :: ·) (Finsupp.single l c)) (Finsupp.single (b :: bs) 1) =
        Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufBil (Finsupp.single l c) (Finsupp.single (b :: bs) 1)) +
        sgn (n + 1) • Finsupp.lmapDomain ℤ ℤ (b :: ·)
          (shufBil (Finsupp.lmapDomain ℤ ℤ (a :: ·) (Finsupp.single l c)) (Finsupp.single bs 1)) := by
      rw [single_eq_smul l c]
      simp only [map_smul, LinearMap.smul_apply, lmapDomain_single, shufBil_single, shufC_cons_cons,
        hll, smul_add]
      rw [smul_comm c (sgn (n + 1))]
    rw [h1]
    abel

private lemma shufBil_lmapDomain_cons_right (a : M) (as : List M) (b : M) (Y : List M →₀ ℤ) :
    shufBil (Finsupp.single (a :: as) 1) (Finsupp.lmapDomain ℤ ℤ (b :: ·) Y) =
      Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufBil (Finsupp.single as 1) (Finsupp.lmapDomain ℤ ℤ (b :: ·) Y)) +
      sgn (as.length + 1) • Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufBil (Finsupp.single (a :: as) 1) Y) := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv, smul_add]
    abel
  | single l c =>
    rw [single_eq_smul l c]
    simp only [map_smul, lmapDomain_single, shufBil_single, shufC_cons_cons, smul_add]
    rw [smul_comm c (sgn (as.length + 1))]

private lemma barDList_length {L x : List M} {c : ℤ} (hc : (x, c) ∈ barDList L) :
    x.length + 1 = L.length := by
  induction L generalizing x c with
  | nil => simp [barDList] at hc
  | cons a tail ih =>
    cases tail with
    | nil => simp [barDList] at hc
    | cons b rest =>
      rw [barDList] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · obtain ⟨⟨l, d⟩, hl, heq⟩ := List.mem_map.mp h2
        have hx' : x = a :: l := (Prod.mk.inj heq).1.symm
        subst hx'
        have := ih hl
        simp only [List.length_cons] at this ⊢
        omega

private lemma barD_support_length {L : List M} {x : List M} (hx : x ∈ (barD L).support) :
    x.length + 1 = L.length := by
  obtain ⟨c, hc⟩ := mem_of_mem_support_toChain hx
  exact barDList_length hc

private theorem barDLin_shufC (A B : List M) :
    barDLin (shufC A B) =
      shufBil (barD A) (Finsupp.single B 1) +
      sgn A.length • shufBil (Finsupp.single A 1) (barD B) := by
  generalize hn : A.length + B.length = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    cases A with
    | nil =>
      simp [shufC_nil_left, barD_nil, barDLin_single, sgn_zero, shufBil_single]
      have hlin : ∀ Y : List M →₀ ℤ, shufBil (Finsupp.single ([] : List M) 1) Y = Y := by
        intro Y
        induction Y using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => simp [map_add, hu, hv]
        | single l c =>
          rw [single_eq_smul l c, map_smul, shufBil_single, shufC_nil_left]
      exact (hlin (barD B)).symm
    | cons a as =>
      cases B with
      | nil =>
        simp [shufC_nil_right, barD_nil, barDLin_single]
        have hlin : ∀ X : List M →₀ ℤ, shufBil X (Finsupp.single ([] : List M) 1) = X := by
          intro X
          induction X using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => simp [map_add, LinearMap.add_apply, hu, hv]
          | single l c =>
            rw [single_eq_smul l c, map_smul, LinearMap.smul_apply, shufBil_single, shufC_nil_right]
        exact (hlin (barD (a :: as))).symm
      | cons b bs =>
        rw [shufC_cons_cons, map_add, map_smul]
        rw [barDLin_lmapDomain_cons_of_nonempty a _ (shufC_support_nonempty_of_right (List.cons_ne_nil _ _))]
        rw [barDLin_lmapDomain_cons_of_nonempty b _ (shufC_support_nonempty_of_left (List.cons_ne_nil _ _))]
        have ih1 := ih (as.length + (b :: bs).length) (by simp_all; omega) as (b :: bs) rfl
        have ih2 := ih ((a :: as).length + bs.length) (by simp_all; omega) (a :: as) bs rfl
        rw [ih1, ih2]
        -- Expand mergeHead and replHead on shufC as (b :: bs) and shufC (a :: as) bs
        cases as with
        | nil =>
          cases bs with
          | nil =>
            simp only [shufC_nil_left, shufC_nil_right, mergeHead_cons, replHead_cons,
              barD_nil, barD_singleton, map_zero, zero_add, add_zero, sub_zero, List.length_nil,
              List.length_cons, sgn_succ, sgn_zero, neg_smul, one_smul, LinearMap.zero_apply]
            rw [add_comm b a]
            abel
          | cons b' bs' =>
            have hlinL : ∀ Y : List M →₀ ℤ, shufBil (Finsupp.single ([] : List M) 1) Y = Y := by
              intro Y
              induction Y using Finsupp.induction_linear with
              | zero => simp
              | add u v hu hv => simp [map_add, hu, hv]
              | single l c => rw [single_eq_smul l c, map_smul, shufBil_single, shufC_nil_left]
            simp only [shufC_nil_left, shufC_cons_cons, map_add, map_sub, map_neg, map_smul,
              mergeHead_cons, replHead_cons, mergeHead_lmapDomain_cons, replHead_lmapDomain_cons,
              lmapDomain_single, barD_nil, barD_singleton, barD_cons_cons, map_zero,
              List.length_nil, List.length_cons, sgn_succ, sgn_zero, neg_smul, one_smul,
              LinearMap.zero_apply, zero_add, add_zero, shufBil_single, hlinL]
            rw [shufBil_lmapDomain_cons_right a [] b (barD (b' :: bs'))]
            simp only [shufBil_single, shufC_nil_left, shufC_cons_cons, List.length_nil,
              sgn_succ, sgn_zero, neg_smul, one_smul, map_add, map_sub, map_neg, map_smul,
              lmapDomain_single, hlinL]
            rw [add_comm b a]
            abel
        | cons a' as' =>
          cases bs with
          | nil =>
            have hlinR : ∀ X : List M →₀ ℤ, shufBil X (Finsupp.single ([] : List M) 1) = X := by
              intro X
              induction X using Finsupp.induction_linear with
              | zero => simp
              | add u v hu hv => simp [map_add, LinearMap.add_apply, hu, hv]
              | single l c => rw [single_eq_smul l c, map_smul, LinearMap.smul_apply, shufBil_single, shufC_nil_right]
            simp only [shufC_nil_right, shufC_cons_cons, map_add, map_sub, map_neg, map_smul,
              mergeHead_cons, replHead_cons, mergeHead_lmapDomain_cons, replHead_lmapDomain_cons,
              lmapDomain_single, barD_nil, barD_singleton, barD_cons_cons, map_zero,
              List.length_cons, List.length_nil, sgn_succ, sgn_zero, neg_smul, one_smul,
              LinearMap.zero_apply, zero_add, add_zero, shufBil_single,
              LinearMap.sub_apply, LinearMap.add_apply, hlinR]
            have hlenA : ∀ l ∈ (barD (a' :: as')).support, l.length = as'.length := fun l hl => by
              have := barD_support_length hl; simp at this; omega
            rw [shufBil_lmapDomain_cons_left a (barD (a' :: as')) b [] hlenA]
            simp only [shufBil_single, shufC_nil_right, shufC_cons_cons, List.length_cons,
              sgn_succ, neg_smul, map_add, map_sub, map_neg, map_smul, lmapDomain_single,
              smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, hlinR]
            rw [add_comm b a]
            abel
          | cons b' bs' =>
            -- General case: A = a :: a' :: as', B = b :: b' :: bs'
            have hshuf1 : shufC (a' :: as') (b :: b' :: bs') =
                Finsupp.lmapDomain ℤ ℤ (a' :: ·) (shufC as' (b :: b' :: bs')) +
                sgn (as'.length + 1) • Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufC (a' :: as') (b' :: bs')) :=
              shufC_cons_cons a' as' b (b' :: bs')
            have hshuf2 : shufC (a :: a' :: as') (b' :: bs') =
                Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufC (a' :: as') (b' :: bs')) +
                sgn (as'.length + 2) • Finsupp.lmapDomain ℤ ℤ (b' :: ·) (shufC (a :: a' :: as') bs') := by
              simpa [List.length_cons] using shufC_cons_cons a (a' :: as') b' bs'
            -- Compute mergeHead and replHead on both
            have hm1 : mergeHead a (shufC (a' :: as') (b :: b' :: bs')) =
                Finsupp.lmapDomain ℤ ℤ ((a + a') :: ·) (shufC as' (b :: b' :: bs')) +
                sgn (as'.length + 1) • Finsupp.lmapDomain ℤ ℤ ((a + b) :: ·) (shufC (a' :: as') (b' :: bs')) := by
              rw [hshuf1, map_add, map_smul, mergeHead_lmapDomain_cons, mergeHead_lmapDomain_cons]
            have hr1 : replHead a (shufC (a' :: as') (b :: b' :: bs')) =
                Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufC as' (b :: b' :: bs')) +
                sgn (as'.length + 1) • Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufC (a' :: as') (b' :: bs')) := by
              rw [hshuf1, map_add, map_smul, replHead_lmapDomain_cons, replHead_lmapDomain_cons]
            have hm2 : mergeHead b (shufC (a :: a' :: as') (b' :: bs')) =
                Finsupp.lmapDomain ℤ ℤ ((b + a) :: ·) (shufC (a' :: as') (b' :: bs')) +
                sgn (as'.length + 2) • Finsupp.lmapDomain ℤ ℤ ((b + b') :: ·) (shufC (a :: a' :: as') bs') := by
              rw [hshuf2, map_add, map_smul, mergeHead_lmapDomain_cons, mergeHead_lmapDomain_cons]
            have hr2 : replHead b (shufC (a :: a' :: as') (b' :: bs')) =
                Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufC (a' :: as') (b' :: bs')) +
                sgn (as'.length + 2) • Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufC (a :: a' :: as') bs') := by
              rw [hshuf2, map_add, map_smul, replHead_lmapDomain_cons, replHead_lmapDomain_cons]
            rw [hm1, hr1, hm2, hr2]
            -- Expand RHS
            rw [barD_cons_cons a a' as', barD_cons_cons b b' bs']
            simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, shufBil_single]
            have hlenA : ∀ l ∈ (barD (a' :: as')).support, l.length = as'.length := fun l hl => by
              have := barD_support_length hl; simp at this; omega
            rw [shufBil_lmapDomain_cons_left a (barD (a' :: as')) b (b' :: bs') hlenA]
            rw [shufBil_lmapDomain_cons_right a (a' :: as') b (barD (b' :: bs'))]
            -- Expand the remaining shufC terms on RHS using shufC_cons_cons
            rw [shufC_cons_cons (a + a') as' b (b' :: bs')]
            rw [shufC_cons_cons a as' b (b' :: bs')]
            rw [shufC_cons_cons a (a' :: as') (b + b') bs']
            rw [shufC_cons_cons a (a' :: as') b bs']
            simp only [List.length_cons, sgn_succ, map_add, map_sub, map_neg, map_smul, smul_add,
              smul_sub, neg_smul, smul_neg, neg_neg]
            rw [add_comm b a]
            have hmul : ∀ (s t : ℤ) (x : List M →₀ ℤ), s • (t • x) = (s * t) • x := fun s t x => smul_smul s t x
            have hss : sgn (as'.length + 1) * sgn (as'.length + 1) = 1 := by
              rw [← sgn_add]
              simp [sgn, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign,
                ← two_mul, pow_mul]
            simp only [hmul, mul_neg, neg_mul, neg_neg, hss, one_smul, neg_smul]
            set s := sgn (as'.length + 1)
            set t1 := Finsupp.lmapDomain ℤ ℤ (a' :: ·) (shufC as' (b :: b' :: bs'))
            set t2 := Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufC (a' :: as') (b' :: bs'))
            set t3 := Finsupp.lmapDomain ℤ ℤ ((a + a') :: ·) (shufC as' (b :: b' :: bs'))
            set t4 := Finsupp.lmapDomain ℤ ℤ ((a + b) :: ·) (shufC (a' :: as') (b' :: bs'))
            set t5 := Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufC as' (b :: b' :: bs'))
            set t6 := Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufC (a' :: as') (b' :: bs'))
            set t7 := Finsupp.lmapDomain ℤ ℤ (b' :: ·) (shufC (a :: a' :: as') bs')
            set t8 := Finsupp.lmapDomain ℤ ℤ ((b + b') :: ·) (shufC (a :: a' :: as') bs')
            set t9 := Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufC (a :: a' :: as') bs')
            set t10 := Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufBil (barD (a' :: as')) (Finsupp.single (b :: b' :: bs') 1))
            set t11 := Finsupp.lmapDomain ℤ ℤ (a :: ·) (shufBil (Finsupp.single (a' :: as') 1) (barD (b :: b' :: bs')))
            set t12 := Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufBil (barD (a :: a' :: as')) (Finsupp.single (b' :: bs') 1))
            set t13 := Finsupp.lmapDomain ℤ ℤ (b :: ·) (shufBil (Finsupp.single (a :: a' :: as') 1) (barD (b' :: bs')))
            abel

-- Section 2: Multi-stream interleave boundary

private def interlC (ss : List (List M)) : List M →₀ ℤ := toChain (interl ss)

private lemma interlC_nil : interlC ([] : List (List M)) = Finsupp.single [] 1 := by
  simp [interlC, interl, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave, toChain]

private lemma interlC_cons (s : List M) (rest : List (List M)) :
    interlC (s :: rest) = shufBil (Finsupp.single s 1) (interlC rest) := by
  unfold interlC
  rw [interl, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave]
  change toChain ((interl rest).flatMap fun (tail, c) =>
    (shuf s tail).map fun (output, d) => (output, d * c)) = _
  rw [toChain_flatMap]
  have hlin : shufBil (Finsupp.single s 1) (toChain (interl rest)) =
      ((interl rest).map fun p => p.2 • shufC s p.1).sum := by
    rw [shufBil, Finsupp.linearCombination_single, one_smul, linearCombination_toChain]
  rw [hlin]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rcases p with ⟨tail, c⟩
  have h := toChain_map_mul_right (shuf s tail) id c
  simpa [shufC] using h

private def dStreams : List (List M) → List (List (List M) × ℤ)
  | [] => []
  | s :: rest =>
    ((barDList s).map fun (s', c) => (s' :: rest, c)) ++
    ((dStreams rest).map fun (r', c) => (s :: r', sgn s.length * c))

private lemma dStreams_append (L₁ L₂ : List (List M)) :
    dStreams (L₁ ++ L₂) =
      ((dStreams L₁).map fun (l, c) => (l ++ L₂, c)) ++
      ((dStreams L₂).map fun (l, c) => (L₁ ++ l, sgn L₁.flatten.length * c)) := by
  induction L₁ with
  | nil =>
    simp [dStreams, sgn_zero]
  | cons s rest ih =>
    simp only [List.cons_append, dStreams, ih, List.map_append, List.map_map,
      List.flatten_cons, List.length_append, sgn_add, List.append_assoc]
    congr 1
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rcases p with ⟨l, c⟩
    dsimp only [Function.comp_def]
    ext <;> [rfl; ring]

private lemma barDLin_shufBil (X Y : List M →₀ ℤ) (n : ℕ)
    (hlen : ∀ l ∈ X.support, l.length = n) :
    barDLin (shufBil X Y) =
      shufBil (barDLin X) Y + sgn n • shufBil X (barDLin Y) := by
  induction X using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc ih =>
    have hll : l.length = n := hlen l ((mem_support_single_add hl hc).mpr (Or.inl rfl))
    have hfl : ∀ y ∈ f.support, y.length = n := fun y hy =>
      hlen y ((mem_support_single_add hl hc).mpr (Or.inr hy))
    simp only [map_add, LinearMap.add_apply, ih hfl, smul_add]
    have h1 : barDLin (shufBil (Finsupp.single l c) Y) =
        shufBil (barDLin (Finsupp.single l c)) Y + sgn n • shufBil (Finsupp.single l c) (barDLin Y) := by
      rw [single_eq_smul l c]
      simp only [map_smul, LinearMap.smul_apply, barDLin_single]
      rw [smul_comm (sgn n) c, ← smul_add]
      congr 1
      clear ih hlen hfl hl hc f c
      induction Y using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add, hu, hv, smul_add]
        abel
      | single r d =>
        rw [single_eq_smul r d]
        simp only [map_smul, shufBil_single, barDLin_single]
        rw [smul_comm (sgn n) d, ← smul_add]
        congr 1
        rw [← hll]
        exact barDLin_shufC l r
    rw [h1]
    abel

private theorem barDLin_interlC (ss : List (List M)) :
    barDLin (interlC ss) =
      ((dStreams ss).map fun (ss', c) => c • interlC ss').sum := by
  induction ss with
  | nil => simp [interlC_nil, barDLin_single, barD_nil, dStreams]
  | cons s rest ih =>
    rw [interlC_cons, barDLin_shufBil (Finsupp.single s 1) (interlC rest) s.length
      (fun l hl => by simp at hl; subst hl; rfl)]
    rw [barDLin_single, ih, dStreams, List.map_append, List.sum_append]
    congr 1
    · rw [barD]
      have hlin : shufBil (toChain (barDList s)) (interlC rest) =
          ((barDList s).map fun p => p.2 • shufBil (Finsupp.single p.1 1) (interlC rest)).sum := by
        clear ih
        induction (barDList s) with
        | nil => simp [toChain]
        | cons p t ih' =>
          rcases p with ⟨s', c⟩
          rw [toChain_cons, map_add, LinearMap.add_apply, List.map_cons, List.sum_cons, ih',
            single_eq_smul s' c, map_smul, LinearMap.smul_apply]
      rw [hlin, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp [interlC_cons]
    · simp only [map_list_sum, List.map_map, Function.comp_def]
      have hzsmul : ∀ (c : ℤ) (l : List (List M →₀ ℤ)), c • l.sum = (l.map (c • ·)).sum := by
        intro c l
        induction l with
        | nil => simp
        | cons a t ih' => simp [smul_add, ih']
      rw [hzsmul, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rcases p with ⟨r', c⟩
      simp [interlC_cons, map_smul, smul_smul]

end BarEZ

-- Section 3: Cube slice increments Inc p q and thirdFaces

private def IncSubgroup (p q : ℕ) : AddSubgroup (Fin (p + 1) → Fin (q + 1) → ℤ) where
  carrier := { f | (∀ j, f 0 j = 0) ∧ (∀ i, f i 0 = 0) }
  add_mem' := fun ha hb => ⟨fun j => by simp [ha.1, hb.1], fun i => by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  neg_mem' := fun ha => ⟨fun j => by simp [ha.1], fun i => by simp [ha.2]⟩

private abbrev Inc (p q : ℕ) := IncSubgroup p q

private lemma inc_add_val {p q : ℕ} (a b : Inc p q) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (a + b).val i j = a.val i j + b.val i j := rfl

private lemma inc_zero_val {p q : ℕ} (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (0 : Inc p q).val i j = 0 := rfl

private def evInc (p q : ℕ) (e : Event') : Inc p q :=
  ⟨fun i j => if e.1 < i.val ∧ e.2.1 < j.val then e.2.2 else 0,
    fun _ => by simp, fun _ => by simp⟩

private lemma evInc_zero (p q r c : ℕ) : evInc p q (r, c, 0) = 0 := by
  apply Subtype.ext; ext i j; simp [evInc, inc_zero_val]

private lemma evInc_add (p q r c : ℕ) (a b : ℤ) :
    evInc p q (r, c, a) + evInc p q (r, c, b) = evInc p q (r, c, a + b) := by
  apply Subtype.ext; ext i j
  change (if r < i.val ∧ c < j.val then a else 0) + (if r < i.val ∧ c < j.val then b else 0) =
    if r < i.val ∧ c < j.val then a + b else 0
  split_ifs <;> ring

private def incCell (p q : ℕ) (L : List (Inc p q)) : Cell' :=
  ⟨p, q, L.length, ⟨fun i j k => ((L.take k.val).map fun f => f.val i j).sum,
    fun j k => by
      dsimp only
      have h : ((L.take k.val).map fun f => f.val 0 j) = (L.take k.val).map fun _ => (0 : ℤ) :=
        List.map_congr_left fun f _ => f.property.1 j
      rw [h]; simp,
    fun i k => by
      dsimp only
      have h : ((L.take k.val).map fun f => f.val i 0) = (L.take k.val).map fun _ => (0 : ℤ) :=
        List.map_congr_left fun f _ => f.property.2 i
      rw [h]; simp,
    fun i j => by simp⟩⟩

private lemma cube_heq {p q r₁ r₂ : ℕ} (h : r₁ = r₂)
    (c₁ : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cube p q r₁)
    (c₂ : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cube p q r₂)
    (hval : ∀ i j (k : Fin (r₂ + 1)), c₁.val i j ⟨k.val, by omega⟩ = c₂.val i j k) :
    HEq c₁ c₂ := by
  subst h
  refine heq_of_eq (Subtype.ext ?_)
  funext i j k
  exact hval i j k

private lemma eventCell_eq_incCell (p q : ℕ) (events : List Event') :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q events =
      incCell p q (events.map (evInc p q)) := by
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell incCell
  have hlen : events.length = (events.map (evInc p q)).length := by simp
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  refine Sigma.ext hlen (cube_heq hlen _ _ fun i j k => ?_)
  dsimp only
  rw [← List.map_take, List.map_map]
  clear hlen
  induction (events.take k.val) with
  | nil => simp
  | cons e t ih =>
    rcases e with ⟨r, c, a⟩
    by_cases hrc : r < i.val ∧ c < j.val
    · have h1 : (List.filterMap (fun x : Event' => if x.1 < i.val ∧ x.2.1 < j.val then some x.2.2 else none)
          ((r, c, a) :: t)).sum = a + (List.filterMap (fun x : Event' => if x.1 < i.val ∧ x.2.1 < j.val then some x.2.2 else none) t).sum := by
        simp [hrc]
      have h2 : (List.map ((fun f : Inc p q => f.val i j) ∘ evInc p q) ((r, c, a) :: t)).sum =
          a + (List.map ((fun f : Inc p q => f.val i j) ∘ evInc p q) t).sum := by
        simp only [List.map_cons, List.sum_cons, Function.comp_def]
        congr 1
        change (if r < i.val ∧ c < j.val then a else 0) = a
        simp [hrc]
      rw [h1, h2, ih]
    · have h1 : (List.filterMap (fun x : Event' => if x.1 < i.val ∧ x.2.1 < j.val then some x.2.2 else none)
          ((r, c, a) :: t)).sum = (List.filterMap (fun x : Event' => if x.1 < i.val ∧ x.2.1 < j.val then some x.2.2 else none) t).sum := by
        simp [hrc]
      have h2 : (List.map ((fun f : Inc p q => f.val i j) ∘ evInc p q) ((r, c, a) :: t)).sum =
          (List.map ((fun f : Inc p q => f.val i j) ∘ evInc p q) t).sum := by
        simp only [List.map_cons, List.sum_cons, Function.comp_def]
        have hz : (evInc p q (r, c, a)).val i j = 0 := by
          change (if r < i.val ∧ c < j.val then a else 0) = 0
          simp [hrc]
        rw [hz, zero_add]
      rw [h1, h2, ih]

private lemma incCell_degenerate_of_zero_mem {p q : ℕ} {L : List (Inc p q)} (h0 : (0 : Inc p q) ∈ L) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate (incCell p q L) := by
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h0
  right; right
  refine ⟨⟨k, hk⟩, fun i j => ?_⟩
  change ((L.take k).map fun f => f.val i j).sum = ((L.take (k + 1)).map fun f => f.val i j).sum
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, heq]
  have h0ij : ((0 : Inc p q).val i j) = 0 := rfl
  rw [h0ij, add_zero]

private lemma incCell_deg {p q : ℕ} (L : List (Inc p q)) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.cellDegree (incCell p q L) =
      p + q + L.length := rfl

private lemma single_incCell_mem_degenerate {p q d : ℕ} {L : List (Inc p q)} (c : ℤ)
    (h0 : (0 : Inc p q) ∈ L) (hd : p + q + L.length = d) :
    Finsupp.single (incCell p q L) c ∈
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains d := by
  apply Finsupp.single_mem_supported
  exact ⟨by rw [incCell_deg, hd], incCell_degenerate_of_zero_mem h0⟩

-- Compute faceL and relate thirdFaces (incCell p q L) to barD L

private def faceL {M : Type} [AddCommGroup M] : (L : List M) → Fin (L.length + 1) → List M
  | [], _ => []
  | _ :: tail, ⟨0, _⟩ => tail
  | a :: [], ⟨1, _⟩ => []
  | a :: b :: rest, ⟨1, _⟩ => (a + b) :: rest
  | a :: b :: rest, ⟨k + 2, hk⟩ => a :: faceL (b :: rest) ⟨k + 1, by simp at hk ⊢; omega⟩

private lemma faceL_length {M : Type} [AddCommGroup M] (L : List M) (hL : L ≠ [])
    (i : Fin (L.length + 1)) : (faceL L i).length + 1 = L.length := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a tail ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [faceL]
    | succ idx' =>
      cases tail with
      | nil =>
        have : idx' = 0 := by simp at hidx; omega
        subst this
        simp [faceL]
      | cons b rest =>
        cases idx' with
        | zero => simp [faceL]
        | succ k =>
          simp only [faceL, List.length_cons]
          have := ih (List.cons_ne_nil b rest) ⟨k + 1, by simp at hidx ⊢; omega⟩
          simp only [List.length_cons] at this
          omega

private lemma take_sum_faceL {p q : ℕ} (x : Fin (p + 1)) (y : Fin (q + 1))
    (a : Inc p q) (tail : List (Inc p q)) (i : Fin (tail.length + 2)) (kv : ℕ)
    (hkv : kv ≤ tail.length) :
    (((a :: tail).take (i.succAbove ⟨kv, by omega⟩).val).map fun f => f.val x y).sum -
      (((a :: tail).take (i.succAbove 0).val).map fun f => f.val x y).sum =
      (((faceL (a :: tail) i).take kv).map fun f => f.val x y).sum := by
  induction tail generalizing a kv with
  | nil =>
    simp only [List.length_nil] at hkv
    have hkv0 : kv = 0 := by omega
    subst hkv0
    fin_cases i <;> simp [faceL, Fin.succAbove]
  | cons b rest ih =>
    rcases i with ⟨idx, hidx⟩
    simp only [List.length_cons] at hkv hidx
    cases idx with
    | zero =>
      have hs0 : (⟨0, hidx⟩ : Fin (rest.length + 3)).succAbove 0 = 1 := by
        simp [Fin.succAbove]
      have hsk : ((⟨0, hidx⟩ : Fin (rest.length + 3)).succAbove ⟨kv, by omega⟩).val = kv + 1 := by
        simp [Fin.succAbove]
      rw [hsk, hs0]
      simp [faceL]
    | succ idx' =>
      have hs0 : ((⟨idx' + 1, hidx⟩ : Fin (rest.length + 3)).succAbove 0).val = 0 := by
        simp [Fin.succAbove, Fin.lt_def]
      rw [hs0, List.take_zero, List.map_nil, List.sum_nil, sub_zero]
      cases idx' with
      | zero =>
        simp only [faceL]
        cases kv with
        | zero =>
          have hsk : ((⟨1, hidx⟩ : Fin (rest.length + 3)).succAbove ⟨0, by omega⟩).val = 0 := by
            simp [Fin.succAbove, Fin.lt_def]
          rw [hsk]; simp
        | succ kv' =>
          have hsk : ((⟨1, hidx⟩ : Fin (rest.length + 3)).succAbove ⟨kv' + 1, by omega⟩).val = kv' + 2 := by
            simp [Fin.succAbove, Fin.lt_def]
          rw [hsk]
          simp [inc_add_val, add_assoc]
      | succ m =>
        simp only [faceL]
        cases kv with
        | zero =>
          have hsk : ((⟨m + 2, hidx⟩ : Fin (rest.length + 3)).succAbove ⟨0, by omega⟩).val = 0 := by
            simp [Fin.succAbove, Fin.lt_def]
          rw [hsk]; simp
        | succ kv' =>
          have hsk_eq : ((⟨m + 2, hidx⟩ : Fin (rest.length + 3)).succAbove ⟨kv' + 1, by omega⟩).val =
              ((⟨m + 1, by omega⟩ : Fin (rest.length + 2)).succAbove ⟨kv', by omega⟩).val + 1 := by
            simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> simp <;> omega
          rw [hsk_eq, List.take_succ_cons, List.take_succ_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons]
          congr 1
          have hsub := ih b ⟨m + 1, by omega⟩ kv' (by omega)
          have hs0' : ((⟨m + 1, by omega⟩ : Fin (rest.length + 2)).succAbove 0).val = 0 := by
            simp [Fin.succAbove, Fin.lt_def]
          rw [hs0', List.take_zero, List.map_nil, List.sum_nil, sub_zero] at hsub
          exact hsub

private lemma pull_incCell_cons {p q : ℕ} (a : Inc p q) (tail : List (Inc p q))
    (i : Fin (tail.length + 2)) :
    (⟨p, q, tail.length,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
        (incCell p q (a :: tail)).2.2.2 id id i.succAbove⟩ : Cell') =
      incCell p q (faceL (a :: tail) i) := by
  have hlen : tail.length = (faceL (a :: tail) i).length := by
    have := faceL_length (a :: tail) (List.cons_ne_nil _ _) i
    simp at this; omega
  unfold incCell
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  refine Sigma.ext hlen (cube_heq hlen _ _ fun x y k => ?_)
  -- Evaluate pull box: since slice 0 in x and y is 0, box simplifies to val(h k) - val(h 0)
  have hbox : (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
      (incCell p q (a :: tail)).2.2.2 id id i.succAbove).val x y ⟨k.val, by omega⟩ =
      (((a :: tail).take (i.succAbove ⟨k.val, by omega⟩).val).map fun f => f.val x y).sum -
      (((a :: tail).take (i.succAbove 0).val).map fun f => f.val x y).sum := by
    simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.box, id_eq]
    have h0x : ∀ t : Fin (tail.length + 2), (incCell p q (a :: tail)).2.2.2.val 0 y t = 0 :=
      fun t => (incCell p q (a :: tail)).2.2.2.property.1 y t
    have h0y : ∀ t : Fin (tail.length + 2), (incCell p q (a :: tail)).2.2.2.val x 0 t = 0 :=
      fun t => (incCell p q (a :: tail)).2.2.2.property.2.1 x t
    have h00 : ∀ t : Fin (tail.length + 2), (incCell p q (a :: tail)).2.2.2.val 0 0 t = 0 :=
      fun t => (incCell p q (a :: tail)).2.2.2.property.1 0 t
    rw [h0x, h0x, h0y, h0y, h00, h00]
    simp only [sub_zero, add_zero]
    rfl
  change (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
      (incCell p q (a :: tail)).2.2.2 id id i.succAbove).val x y ⟨k.val, by omega⟩ = _
  rw [hbox]
  exact take_sum_faceL x y a tail i k.val (by omega)

private lemma barD_eq_sum_faceL {M : Type} [AddCommGroup M] (a : M) (tail : List M) :
    barD (a :: tail) =
      ∑ i : Fin (tail.length + 2), Finsupp.single (faceL (a :: tail) i) (sgn i.val) := by
  induction tail generalizing a with
  | nil =>
    rw [barD_singleton]
    change 0 = ∑ i : Fin 2, Finsupp.single (faceL [a] i) (sgn i.val)
    rw [Fin.sum_univ_two]
    simp [faceL, sgn_zero, sgn_succ]
  | cons b rest ih =>
    rw [barD_cons_cons, ih b]
    have hf0 : faceL (a :: b :: rest) 0 = b :: rest := rfl
    have hf1 : faceL (a :: b :: rest) (Fin.succ 0) = (a + b) :: rest := rfl
    have hf2 : ∀ (k : Fin (rest.length + 1)),
        faceL (a :: b :: rest) k.succ.succ = a :: faceL (b :: rest) k.succ := fun ⟨k, hk⟩ => rfl
    have hb0 : faceL (b :: rest) 0 = rest := rfl
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    conv_lhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hf0, hf1, hf2, hb0, sgn_zero, sgn_succ,
      map_add, map_sum, lmapDomain_single]
    have hneg : ∀ (k : Fin (rest.length + 1)),
        Finsupp.single (a :: faceL (b :: rest) k.succ) (- -sgn k.val) =
        - Finsupp.single (a :: faceL (b :: rest) k.succ) (-sgn k.val) := by
      intro k
      rw [← Finsupp.single_neg]
    simp only [hneg, Finset.sum_neg_distrib]
    have h1 : Finsupp.single ((a + b) :: rest) (-1 : ℤ) = - Finsupp.single ((a + b) :: rest) (1 : ℤ) := by
      rw [← Finsupp.single_neg]
    rw [h1]
    abel

private lemma thirdFaces_incCell {p q : ℕ} (L : List (Inc p q)) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces (incCell p q L) =
      sgn (p + q) • Finsupp.lmapDomain ℤ ℤ (incCell p q) (barD L) := by
  cases L with
  | nil =>
    simp [incCell, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces, barD_nil]
  | cons a tail =>
    rw [barD_eq_sum_faceL, map_sum, Finset.smul_sum]
    change ∑ i : Fin (tail.length + 2),
        Finsupp.single (⟨p, q, tail.length,
          OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
            (incCell p q (a :: tail)).2.2.2 id id i.succAbove⟩ : Cell') ((-1 : ℤ) ^ (p + q + i.val)) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_incCell_cons a tail i, lmapDomain_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    rw [← sgn_add]
    rfl

private lemma innerFaces_lmapDomain_incCell {p q : ℕ} (X : List (Inc p q) →₀ ℤ) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.innerFaces
      (Finsupp.lmapDomain ℤ ℤ (incCell p q) X) =
      sgn (p + q) • Finsupp.lmapDomain ℤ ℤ (incCell p q) (barDLin X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv, smul_add]
  | single L c =>
    rw [single_eq_smul L c]
    simp only [map_smul, lmapDomain_single, barDLin_single]
    rw [smul_comm (sgn (p + q)) c]
    congr 1
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.innerFaces,
      thirdFaces_incCell]

-- Section 4: Connect wordStep / rowStep / innerStep to dStreams modulo degenerate chains

private def wordInc (p q r c : ℕ) (w : Word') : List (Inc p q) :=
  w.map fun a => evInc p q (r, c, a)

private lemma rowStreams_map_evInc (p q r c : ℕ) (row : Row') :
    (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r c row).map
      (List.map (evInc p q)) =
    (row.zipIdx c).map fun (w, j) => wordInc p q r j w := by
  induction row generalizing c with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams]
  | cons w tail ih =>
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams,
      wordInc, List.map_map, Function.comp_def, ih]

private lemma wordStep_eq_neg_barD_plus_zeros (p q r c : ℕ) (w : Word') :
    ∃ Z : List (List (Inc p q) × ℤ),
      (∀ z ∈ Z, (0 : Inc p q) ∈ z.1 ∧ z.1.length + 1 = w.length) ∧
      toChain ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w).map
        fun (v, d) => (wordInc p q r c v, d)) +
      barD (wordInc p q r c w) = toChain Z := by
  induction w with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary, wordInc, barD_nil, toChain]
  | cons a tail ih =>
    cases tail with
    | nil =>
      refine ⟨[], by simp, ?_⟩
      simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary, wordInc, barD_singleton, toChain]
    | cons b rest =>
      obtain ⟨Z', hZ', hEq'⟩ := ih
      have hws : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep (a :: b :: rest) =
          ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep (b :: rest)).map
            fun (l, d) => (a :: l, -d)) ++
          ((if a + b = 0 then [] else [((a + b) :: rest, (1 : ℤ))]) ++
            [(a :: rest, (-1 : ℤ)), (b :: rest, (-1 : ℤ))]) := by
        simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
          OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
          OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary,
          OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.augmentationMul]
        split_ifs <;> simp
      let ea := evInc p q (r, c, a)
      let eb := evInc p q (r, c, b)
      let eab := evInc p q (r, c, a + b)
      have heab : ea + eb = eab := evInc_add p q r c a b
      let Ztop : List (List (Inc p q) × ℤ) :=
        if a + b = 0 then [(eab :: wordInc p q r c rest, -1)] else []
      let Z := Ztop ++ Z'.map fun (l, d) => (ea :: l, -d)
      refine ⟨Z, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · dsimp only [Ztop] at h1
          split_ifs at h1 with hab
          · simp only [List.mem_singleton] at h1
            subst h1
            refine ⟨?_, by simp [wordInc]⟩
            have h0e : eab = 0 := by dsimp [eab]; rw [hab]; exact evInc_zero p q r c
            rw [h0e]; exact List.mem_cons_self
          · cases h1
        · obtain ⟨⟨l, d⟩, hl, rfl⟩ := List.mem_map.mp h2
          obtain ⟨h0l, hlenl⟩ := hZ' (l, d) hl
          exact ⟨List.mem_cons_of_mem _ h0l, by simp at hlenl ⊢; omega⟩
      · rw [hws, List.map_append, toChain_append]
        have hsuf : toChain ((((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep (b :: rest)).map
            fun (l, d) => (a :: l, -d))).map fun (v, d) => (wordInc p q r c v, d)) =
            - Finsupp.lmapDomain ℤ ℤ (ea :: ·) (toChain
              ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep (b :: rest)).map
                fun (v, d) => (wordInc p q r c v, d))) := by
          have h1 : (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep (b :: rest)).map
              fun (l, d) => (a :: l, -d)).map fun (v, d) => (wordInc p q r c v, d)) =
              (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep (b :: rest)).map
                fun (v, d) => (wordInc p q r c v, d)).map fun p => (ea :: p.1, (-1 : ℤ) * p.2)) := by
            simp [List.map_map, Function.comp_def, wordInc, ea]
          rw [h1, toChain_map_mul]
          simp
        have hZsuf : toChain (Z'.map fun (l, d) => (ea :: l, -d)) =
            - Finsupp.lmapDomain ℤ ℤ (ea :: ·) (toChain Z') := by
          have h1 : (Z'.map fun (l, d) => (ea :: l, -d)) =
              Z'.map fun p => (ea :: p.1, (-1 : ℤ) * p.2) := by
            refine List.map_congr_left fun p _ => ?_; ext <;> [rfl; ring]
          rw [h1, toChain_map_mul]; simp
        have hbar : barD (wordInc p q r c (a :: b :: rest)) =
            Finsupp.single (wordInc p q r c (b :: rest)) 1 -
            Finsupp.single (eab :: wordInc p q r c rest) 1 +
            Finsupp.single (wordInc p q r c (a :: rest)) 1 -
            Finsupp.lmapDomain ℤ ℤ (ea :: ·) (barD (wordInc p q r c (b :: rest))) := by
          simpa [wordInc, ea, eb, heab] using barD_cons_cons ea eb (wordInc p q r c rest)
        rw [hsuf, hbar, toChain_append, hZsuf, ← hEq', map_add, neg_add]
        dsimp only [Ztop]
        split_ifs with hab
        · simp only [List.nil_append, List.map_cons, List.map_nil, toChain_cons, toChain_nil, add_zero]
          have hn1 : Finsupp.single (wordInc p q r c (a :: rest)) (-1 : ℤ) =
              - Finsupp.single (wordInc p q r c (a :: rest)) (1 : ℤ) := by rw [← Finsupp.single_neg]
          have hn2 : Finsupp.single (wordInc p q r c (b :: rest)) (-1 : ℤ) =
              - Finsupp.single (wordInc p q r c (b :: rest)) (1 : ℤ) := by rw [← Finsupp.single_neg]
          have hn3 : Finsupp.single (eab :: wordInc p q r c rest) (-1 : ℤ) =
              - Finsupp.single (eab :: wordInc p q r c rest) (1 : ℤ) := by rw [← Finsupp.single_neg]
          rw [hn1, hn2, hn3]
          abel
        · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, toChain_cons,
            toChain_nil, add_zero, zero_add]
          have hn1 : Finsupp.single (wordInc p q r c (a :: rest)) (-1 : ℤ) =
              - Finsupp.single (wordInc p q r c (a :: rest)) (1 : ℤ) := by rw [← Finsupp.single_neg]
          have hn2 : Finsupp.single (wordInc p q r c (b :: rest)) (-1 : ℤ) =
              - Finsupp.single (wordInc p q r c (b :: rest)) (1 : ℤ) := by rw [← Finsupp.single_neg]
          have hew : wordInc p q r c ((a + b) :: rest) = eab :: wordInc p q r c rest := rfl
          rw [hn1, hn2, hew]
          abel

private def ZeroSupp (p q m : ℕ) : Submodule ℤ (List (Inc p q) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { l : List (Inc p q) | (0 : Inc p q) ∈ l ∧ l.length = m }

private lemma lmapDomain_incCell_mem_degenerate {p q m d : ℕ} {X : List (Inc p q) →₀ ℤ}
    (hX : X ∈ ZeroSupp p q m) (hd : p + q + m = d) :
    Finsupp.lmapDomain ℤ ℤ (incCell p q) X ∈
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains d := by
  induction X using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc ih =>
    have hlP : (0 : Inc p q) ∈ l ∧ l.length = m :=
      hX ((mem_support_single_add hl hc).mpr (Or.inl rfl))
    have hfP : f ∈ ZeroSupp p q m := fun y hy =>
      hX ((mem_support_single_add hl hc).mpr (Or.inr hy))
    rw [map_add, lmapDomain_single]
    exact Submodule.add_mem _ (single_incCell_mem_degenerate c hlP.1 (by rw [hlP.2, hd])) (ih hfP)

private lemma shuf_perm_general {A : Type} (l r : List A) (term : List A × ℤ)
    (hm : term ∈ shuf l r) : term.1.Perm (l ++ r) := by
  generalize hn : l.length + r.length = n
  induction n using Nat.strong_induction_on generalizing l r term with
  | h n ih =>
    cases l with
    | nil =>
      rw [shuf_nil_left] at hm
      have ht := List.mem_singleton.mp hm
      simp [ht]
    | cons a as =>
      cases r with
      | nil =>
        rw [shuf_nil_right] at hm
        have ht := List.mem_singleton.mp hm
        simp [ht]
      | cons b bs =>
        rw [shuf_cons_cons] at hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp hm
          exact (ih (as.length + (b :: bs).length) (by simp_all; omega) _ _ _ hw rfl).cons a
        · obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp hm
          exact ((ih ((a :: as).length + bs.length) (by simp_all; omega) _ _ _ hw rfl).cons b).trans
            List.perm_middle.symm

private lemma shufC_mem_ZeroSupp_left {p q : ℕ} {A B : List (Inc p q)} (h0 : (0 : Inc p q) ∈ A) :
    shufC A B ∈ ZeroSupp p q (A.length + B.length) := by
  unfold shufC
  rw [toChain]
  apply (ZeroSupp p q (A.length + B.length)).list_sum_mem
  intro x hx
  obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp hx
  apply Finsupp.single_mem_supported
  have hperm := shuf_perm_general A B (w, c) hw
  exact ⟨hperm.mem_iff.mpr (List.mem_append_left B h0), by rw [hperm.length_eq, List.length_append]⟩

private lemma shufC_mem_ZeroSupp_right {p q : ℕ} {A B : List (Inc p q)} (h0 : (0 : Inc p q) ∈ B) :
    shufC A B ∈ ZeroSupp p q (A.length + B.length) := by
  unfold shufC
  rw [toChain]
  apply (ZeroSupp p q (A.length + B.length)).list_sum_mem
  intro x hx
  obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp hx
  apply Finsupp.single_mem_supported
  have hperm := shuf_perm_general A B (w, c) hw
  exact ⟨hperm.mem_iff.mpr (List.mem_append_right A h0), by rw [hperm.length_eq, List.length_append]⟩

private lemma shufBil_mem_ZeroSupp_left {p q m : ℕ} {X : List (Inc p q) →₀ ℤ}
    (ss : List (List (Inc p q))) (hX : X ∈ ZeroSupp p q m) :
    shufBil X (interlC ss) ∈ ZeroSupp p q (m + ss.flatten.length) := by
  induction X using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc ih =>
    have hlP : (0 : Inc p q) ∈ l ∧ l.length = m :=
      hX ((mem_support_single_add hl hc).mpr (Or.inl rfl))
    have hfP : f ∈ ZeroSupp p q m := fun y hy =>
      hX ((mem_support_single_add hl hc).mpr (Or.inr hy))
    rw [map_add, LinearMap.add_apply]
    refine Submodule.add_mem _ ?_ (ih hfP)
    rw [single_eq_smul l c, map_smul, LinearMap.smul_apply]
    apply Submodule.smul_mem
    rw [← interlC_cons]
    unfold interlC
    rw [toChain]
    apply (ZeroSupp p q (m + ss.flatten.length)).list_sum_mem
    intro x hx
    obtain ⟨⟨w, d⟩, hw, rfl⟩ := List.mem_map.mp hx
    apply Finsupp.single_mem_supported
    have hperm := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave_perm (l :: ss) (w, d) hw
    exact ⟨hperm.mem_iff.mpr (List.mem_flatten.mpr ⟨l, List.mem_cons_self, hlP.1⟩),
      by rw [hperm.length_eq, List.flatten_cons, List.length_append, hlP.2]⟩

private lemma shufBil_single_mem_ZeroSupp_right {p q m : ℕ} (s : List (Inc p q))
    {Y : List (Inc p q) →₀ ℤ} (hY : Y ∈ ZeroSupp p q m) :
    shufBil (Finsupp.single s 1) Y ∈ ZeroSupp p q (s.length + m) := by
  induction Y using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc ih =>
    have hlP : (0 : Inc p q) ∈ l ∧ l.length = m :=
      hY ((mem_support_single_add hl hc).mpr (Or.inl rfl))
    have hfP : f ∈ ZeroSupp p q m := fun y hy =>
      hY ((mem_support_single_add hl hc).mpr (Or.inr hy))
    rw [map_add]
    refine Submodule.add_mem _ ?_ (ih hfP)
    rw [single_eq_smul l c, map_smul, shufBil_single]
    apply Submodule.smul_mem
    rw [← hlP.2]
    exact shufC_mem_ZeroSupp_right hlP.1

private def evalStreams {p q : ℕ} (terms : List (List (List (Inc p q)) × ℤ)) : List (Inc p q) →₀ ℤ :=
  (terms.map fun (ss, c) => c • interlC ss).sum

private lemma evalStreams_append {p q : ℕ} (t₁ t₂ : List (List (List (Inc p q)) × ℤ)) :
    evalStreams (t₁ ++ t₂) = evalStreams t₁ + evalStreams t₂ := by
  simp [evalStreams, List.map_append, List.sum_append]

private lemma evalStreams_cons_left {p q : ℕ} (s : List (Inc p q))
    (terms : List (List (List (Inc p q)) × ℤ)) (c0 : ℤ) :
    evalStreams (terms.map fun (r, c) => (s :: r, c0 * c)) =
      c0 • shufBil (Finsupp.single s 1) (evalStreams terms) := by
  induction terms with
  | nil => simp [evalStreams]
  | cons a t ih =>
    rcases a with ⟨r, c⟩
    simp only [List.map_cons, evalStreams, List.sum_cons, map_add, smul_add] at ih ⊢
    rw [ih, interlC_cons, map_smul, smul_smul]

private def prependStreams {p q : ℕ} :
    List (List (Inc p q)) → (List (Inc p q) →₀ ℤ) →ₗ[ℤ] (List (Inc p q) →₀ ℤ)
  | [] => LinearMap.id
  | s :: rest => (shufBil (Finsupp.single s 1)).comp (prependStreams rest)

private lemma prependStreams_interlC {p q : ℕ} (L₁ L₂ : List (List (Inc p q))) :
    prependStreams L₁ (interlC L₂) = interlC (L₁ ++ L₂) := by
  induction L₁ with
  | nil => rfl
  | cons s rest ih =>
    simp [prependStreams, ih, interlC_cons]

private lemma prependStreams_mem_ZeroSupp {p q m : ℕ} (L₁ : List (List (Inc p q)))
    {Y : List (Inc p q) →₀ ℤ} (hY : Y ∈ ZeroSupp p q m) :
    prependStreams L₁ Y ∈ ZeroSupp p q (L₁.flatten.length + m) := by
  induction L₁ with
  | nil => simpa [prependStreams] using hY
  | cons s rest ih =>
    simp only [prependStreams, LinearMap.comp_apply, List.flatten_cons, List.length_append, add_assoc]
    exact shufBil_single_mem_ZeroSupp_right s ih

private lemma evalStreams_prepend {p q : ℕ} (L₁ : List (List (Inc p q)))
    (terms : List (List (List (Inc p q)) × ℤ)) (c0 : ℤ) :
    evalStreams (terms.map fun (r, c) => (L₁ ++ r, c0 * c)) =
      c0 • prependStreams L₁ (evalStreams terms) := by
  induction terms with
  | nil => simp [evalStreams]
  | cons a t ih =>
    rcases a with ⟨r, c⟩
    simp only [List.map_cons, evalStreams, List.sum_cons, map_add, smul_add] at ih ⊢
    rw [ih, map_smul, prependStreams_interlC, smul_smul]

private lemma dStreams_eq_nil_of_flatten_zero {M : Type} [AddCommGroup M]
    (L : List (List M)) (h : L.flatten.length = 0) : dStreams L = [] := by
  induction L with
  | nil => rfl
  | cons s t ih =>
    simp only [List.flatten_cons, List.length_append] at h
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs
    simp [dStreams, barDList, ih (by omega)]

private lemma rowStep_interl_diff_mem_ZeroSupp (p q r c : ℕ) (row : Row')
    (tail : List (List (Inc p q))) :
    let Rstreams (row' : Row') :=
      (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r c row').map
        (List.map (evInc p q))
    (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row).map
        fun (next, coeff) => coeff • interlC (Rstreams next ++ tail)).sum +
       evalStreams ((dStreams (Rstreams row)).map fun (ss', coeff) => (ss' ++ tail, coeff))) ∈
      ZeroSupp p q (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row +
        tail.flatten.length - 1) := by
  induction row generalizing c with
  | nil =>
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams,
      dStreams, evalStreams]
  | cons w row' ih =>
    dsimp only
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams]
    simp only [List.map_cons, List.map_append, List.sum_append, dStreams, evalStreams_append]
    let ws := wordInc p q r c w
    let rs := (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r (c + 1) row').map
      (List.map (evInc p q))
    have hws_len : ws.length = w.length := by simp [ws, wordInc]
    have hws_eq : (w.map (fun a => (r, c, a))).map (evInc p q) = ws := by
      simp [ws, wordInc, List.map_map, Function.comp_def]
    rw [hws_eq]
    have hsplit :
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w).map
            fun (v, coeff) => (v :: row', coeff)).map fun (next, coeff) =>
              coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r c next).map
                (List.map (evInc p q)) ++ tail)).sum +
        evalStreams (((barDList ws).map fun (s', coeff) => (s' :: rs, coeff)).map
          fun (ss', coeff) => (ss' ++ tail, coeff)) =
        shufBil
          (toChain ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w).map
            fun (v, coeff) => (wordInc p q r c v, coeff)) + barD ws)
          (interlC (rs ++ tail)) := by
      rw [map_add, LinearMap.add_apply]
      congr 1
      · rw [List.map_map]
        have hlin : ∀ l : List (List (Inc p q) × ℤ),
            shufBil (toChain l) (interlC (rs ++ tail)) =
              (l.map fun (x, coeff) => coeff • interlC (x :: (rs ++ tail))).sum := by
          intro l
          induction l with
          | nil => simp [toChain]
          | cons p' t' ih' =>
            rcases p' with ⟨x, coeff⟩
            rw [toChain_cons, map_add, LinearMap.add_apply, List.map_cons, List.sum_cons, ih',
              single_eq_smul x coeff, map_smul, LinearMap.smul_apply, ← interlC_cons]
        rw [hlin, List.map_map]
        congr 1
        refine List.map_congr_left fun p' _ => ?_
        rcases p' with ⟨v, coeff⟩
        simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams,
          wordInc, rs, List.map_map, Function.comp_def]
      · rw [barD]
        have hlin : ∀ l : List (List (Inc p q) × ℤ),
            shufBil (toChain l) (interlC (rs ++ tail)) =
              (l.map fun (x, coeff) => coeff • interlC (x :: (rs ++ tail))).sum := by
          intro l
          induction l with
          | nil => simp [toChain]
          | cons p' t' ih' =>
            rcases p' with ⟨x, coeff⟩
            rw [toChain_cons, map_add, LinearMap.add_apply, List.map_cons, List.sum_cons, ih',
              single_eq_smul x coeff, map_smul, LinearMap.smul_apply, ← interlC_cons]
        rw [hlin, evalStreams, List.map_map, List.map_map]
        congr 1
    have htail :
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row').map
            fun (row'', coeff) => (w :: row'', sgn w.length * coeff)).map fun (next, coeff) =>
              coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r c next).map
                (List.map (evInc p q)) ++ tail)).sum +
        evalStreams (((dStreams rs).map fun (r', coeff) => (ws :: r', sgn ws.length * coeff)).map
          fun (ss', coeff) => (ss' ++ tail, coeff)) =
        sgn w.length • shufBil (Finsupp.single ws 1)
          (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row').map
            fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r (c + 1) next).map
              (List.map (evInc p q)) ++ tail)).sum +
           evalStreams ((dStreams rs).map fun (ss', coeff) => (ss' ++ tail, coeff))) := by
      rw [map_add, smul_add]
      congr 1
      · rw [List.map_map, map_list_sum]
        have hzsmul : ∀ (s0 : ℤ) (l : List (List (Inc p q) →₀ ℤ)), s0 • l.sum = (l.map (s0 • ·)).sum := by
          intro s0 l; induction l with | nil => simp | cons a t ih' => simp [smul_add, ih']
        rw [hzsmul, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p' _ => ?_
        rcases p' with ⟨next, coeff⟩
        simp only [Function.comp_def, map_smul, smul_smul, ← interlC_cons]
        congr 2
        simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams,
          ws, wordInc, List.map_map, Function.comp_def]
      · rw [hws_len, List.map_map]
        have hmap : (((dStreams rs).map fun x => (ws :: (x.1 ++ tail), sgn w.length * x.2))) =
            ((dStreams rs).map fun (ss', coeff) => (ss' ++ tail, coeff)).map
              fun (r', coeff) => (ws :: r', sgn w.length * coeff) := by
          simp [List.map_map, Function.comp_def]
        change evalStreams ((dStreams rs).map fun x => (ws :: (x.1 ++ tail), sgn w.length * x.2)) = _
        rw [hmap, evalStreams_cons_left]
    have hrearr :
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w).map
            fun (v, coeff) => (v :: row', coeff)).map fun (next, coeff) =>
              coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r c next).map
                (List.map (evInc p q)) ++ tail)).sum +
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row').map
            fun (row'', coeff) => (w :: row'', sgn w.length * coeff)).map fun (next, coeff) =>
              coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r c next).map
                (List.map (evInc p q)) ++ tail)).sum +
        (evalStreams (((barDList ws).map fun (s', coeff) => (s' :: rs, coeff)).map
            fun (ss', coeff) => (ss' ++ tail, coeff)) +
         evalStreams (((dStreams rs).map fun (r', coeff) => (ws :: r', sgn ws.length * coeff)).map
            fun (ss', coeff) => (ss' ++ tail, coeff))) =
        (shufBil
          (toChain ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w).map
            fun (v, coeff) => (wordInc p q r c v, coeff)) + barD ws)
          (interlC (rs ++ tail))) +
        (sgn w.length • shufBil (Finsupp.single ws 1)
          (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row').map
            fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r (c + 1) next).map
              (List.map (evInc p q)) ++ tail)).sum +
           evalStreams ((dStreams rs).map fun (ss', coeff) => (ss' ++ tail, coeff)))) := by
      rw [← hsplit, ← htail]; abel
    rw [hrearr]
    have hrs_len : (rs ++ tail).flatten.length =
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' +
        tail.flatten.length := by
      rw [List.flatten_append, List.length_append]
      congr 1
      have h1 : (rs.flatten).length =
          (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r (c + 1) row').flatten.length := by
        dsimp only [rs]
        rw [← List.map_flatten, List.length_map]
      rw [h1, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams_length]
    have hrowlen : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength (w :: row') =
        w.length + OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' := by
      simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength]
    refine Submodule.add_mem _ ?_ ?_
    · obtain ⟨Z, hZ, hEq⟩ := wordStep_eq_neg_barD_plus_zeros p q r c w
      rw [hEq]
      by_cases hw0 : w.length = 0
      · have hZ0 : Z = [] := by
          cases Z with
          | nil => rfl
          | cons z _ => have := (hZ z List.mem_cons_self).2; omega
        rw [hZ0, toChain_nil, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      · have hZmem : toChain Z ∈ ZeroSupp p q (w.length - 1) := by
          rw [toChain]
          apply (ZeroSupp p q (w.length - 1)).list_sum_mem
          intro x hx
          obtain ⟨⟨l, coeff⟩, hl, rfl⟩ := List.mem_map.mp hx
          apply Finsupp.single_mem_supported
          obtain ⟨h0l, hlenl⟩ := hZ (l, coeff) hl
          exact ⟨h0l, by omega⟩
        have hmem := shufBil_mem_ZeroSupp_left (rs ++ tail) hZmem
        have heqlen : w.length - 1 + (rs ++ tail).flatten.length =
            OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength (w :: row') +
            tail.flatten.length - 1 := by
          rw [hrs_len, hrowlen]; omega
        rwa [heqlen] at hmem
    · apply Submodule.smul_mem
      by_cases hr0 : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' = 0
      · -- If rowLength row' = 0, every word in row' is [], so rowStep row' = [] and dStreams rs = []!
        have hzero_row : ∀ w' ∈ row', w' = [] := by
          intro w' hw'
          have hle : w'.length ≤ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨w', hw', rfl⟩)
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hrs_empty : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row' = [] := by
          clear ih hrs_len hrowlen hsplit htail hrearr hr0
          induction row' with
          | nil => rfl
          | cons u t ih' =>
            have hu : u = [] := hzero_row u List.mem_cons_self
            subst hu
            have ht := ih' (fun x hx => hzero_row x (List.mem_cons_of_mem _ hx))
            simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep,
              OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
              OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
              OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary, ht]
        have hds_empty : dStreams rs = [] := by
          apply dStreams_eq_nil_of_flatten_zero
          have h1 : rs.flatten.length =
              (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r (c + 1) row').flatten.length := by
            dsimp only [rs]
            rw [← List.map_flatten, List.length_map]
          rw [h1, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams_length, hr0]
        rw [hrs_empty, hds_empty]
        simp [evalStreams]
      · have hih := ih (c + 1)
        have hmem := shufBil_single_mem_ZeroSupp_right ws hih
        have heqlen : ws.length +
            (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' +
             tail.flatten.length - 1) =
            OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength (w :: row') +
            tail.flatten.length - 1 := by
          rw [hws_len, hrowlen]; omega
        rwa [heqlen] at hmem

private lemma innerStep_interl_diff_mem_ZeroSupp (p q r : ℕ) (grid : Grid') :
    let Gstreams (g : Grid') :=
      (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams r g).map
        (List.map (evInc p q))
    (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep grid).map
        fun (next, coeff) => coeff • interlC (Gstreams next)).sum +
       evalStreams (dStreams (Gstreams grid))) ∈
      ZeroSupp p q ((grid.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum - 1) := by
  induction grid generalizing r with
  | nil =>
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams,
      dStreams, evalStreams]
  | cons row rest ih =>
    dsimp only
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams]
    simp only [List.map_append, List.sum_append, dStreams_append, evalStreams_append]
    let L₁ := (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r 0 row).map
      (List.map (evInc p q))
    let L₂ := (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams (r + 1) rest).map
      (List.map (evInc p q))
    have hL₁_len : L₁.flatten.length =
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row := by
      dsimp only [L₁]
      rw [← List.map_flatten, List.length_map,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams_length]
    have hL₂_len : L₂.flatten.length =
        (rest.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum := by
      dsimp only [L₂]
      rw [← List.map_flatten, List.length_map,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams_length]
    -- Head part matches rowStep_interl_diff_mem_ZeroSupp with tail = L₂!
    have hhead_eq :
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row).map
            fun (next, coeff) => (next :: rest, coeff)).map fun (next, coeff) =>
              coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams r next).map
                (List.map (evInc p q)))).sum =
        ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row).map
          fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r 0 next).map
            (List.map (evInc p q)) ++ L₂)).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun p' _ => ?_
      rcases p' with ⟨next, coeff⟩
      simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams, L₂]
    -- Tail part matches sgn (rowLength row) • prependStreams L₁ (ih (r + 1))!
    have htail_eq :
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep rest).map
            fun (g', coeff) => (row :: g', sgn (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row) * coeff)).map
          fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams r next).map
            (List.map (evInc p q)))).sum +
        evalStreams ((dStreams L₂).map fun (l, coeff) => (L₁ ++ l, sgn L₁.flatten.length * coeff)) =
        sgn (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row) •
          prependStreams L₁
            (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep rest).map
              fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams (r + 1) next).map
                (List.map (evInc p q)))).sum +
             evalStreams (dStreams L₂)) := by
      rw [map_add, smul_add]
      congr 1
      · rw [List.map_map, map_list_sum]
        have hzsmul : ∀ (s0 : ℤ) (l : List (List (Inc p q) →₀ ℤ)), s0 • l.sum = (l.map (s0 • ·)).sum := by
          intro s0 l; induction l with | nil => simp | cons a t ih' => simp [smul_add, ih']
        rw [hzsmul, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p' _ => ?_
        rcases p' with ⟨g', coeff⟩
        simp only [Function.comp_def, map_smul, smul_smul, prependStreams_interlC]
        congr 2
        simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams, L₁]
      · rw [hL₁_len, evalStreams_prepend]
    have hrearr :
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row).map
            fun (next, coeff) => (next :: rest, coeff)).map fun (next, coeff) =>
              coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams r next).map
                (List.map (evInc p q)))).sum +
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep rest).map
            fun (g', coeff) => (row :: g', sgn (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row) * coeff)).map
          fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams r next).map
            (List.map (evInc p q)))).sum +
        (evalStreams ((dStreams L₁).map fun (l, coeff) => (l ++ L₂, coeff)) +
         evalStreams ((dStreams L₂).map fun (l, coeff) => (L₁ ++ l, sgn L₁.flatten.length * coeff))) =
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row).map
          fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams r 0 next).map
            (List.map (evInc p q)) ++ L₂)).sum +
         evalStreams ((dStreams L₁).map fun (l, coeff) => (l ++ L₂, coeff))) +
        sgn (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row) •
          prependStreams L₁
            (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep rest).map
              fun (next, coeff) => coeff • interlC ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams (r + 1) next).map
                (List.map (evInc p q)))).sum +
             evalStreams (dStreams L₂)) := by
      rw [← hhead_eq, ← htail_eq]; abel
    rw [hrearr]
    refine Submodule.add_mem _ ?_ ?_
    · have hmem := rowStep_interl_diff_mem_ZeroSupp p q r 0 row L₂
      have heqlen : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row +
          L₂.flatten.length - 1 =
          ((row :: rest).map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum - 1 := by
        rw [hL₂_len]; simp
      rwa [heqlen] at hmem
    · apply Submodule.smul_mem
      by_cases hrest0 : (rest.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum = 0
      · have hzero_rest : ∀ row' ∈ rest, ∀ w' ∈ row', w' = [] := by
          intro row' hrow' w' hw'
          have h1 : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' ≤
              (rest.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨row', hrow', rfl⟩)
          have h2 : w'.length ≤ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row' :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨w', hw', rfl⟩)
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hstep_empty : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep rest = [] := by
          clear ih hL₁_len hL₂_len hhead_eq htail_eq hrearr hrest0
          induction rest with
          | nil => rfl
          | cons r' t' ih' =>
            have hr' : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep r' = [] := by
              have hz : ∀ w' ∈ r', w' = [] := hzero_rest r' List.mem_cons_self
              clear ih' hzero_rest
              induction r' with
              | nil => rfl
              | cons u ts ihu =>
                have hu : u = [] := hz u List.mem_cons_self
                subst hu
                simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep,
                  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
                  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
                  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary,
                  ihu (fun x hx => hz x (List.mem_cons_of_mem _ hx))]
            have ht' := ih' (fun x hx => hzero_rest x (List.mem_cons_of_mem _ hx))
            simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep, hr', ht']
        have hd_empty : dStreams L₂ = [] :=
          dStreams_eq_nil_of_flatten_zero L₂ (by rw [hL₂_len, hrest0])
        rw [hstep_empty, hd_empty]
        simp [evalStreams]
      · have hih := ih (r + 1)
        have hmem := prependStreams_mem_ZeroSupp L₁ hih
        have heqlen : L₁.flatten.length +
            ((rest.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum - 1) =
            ((row :: rest).map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum - 1 := by
          rw [hL₁_len]; simp; omega
        rwa [heqlen] at hmem

-- Section 5: Assemble H4

private lemma wordStep_length {w v : Word'} {c : ℤ}
    (h : (v, c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w) :
    v.length + 1 = w.length := by
  induction w generalizing v c with
  | nil =>
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary] at h
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary] at h
    | cons b rest =>
      simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary,
        OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.augmentationMul,
        List.map_nil, List.nil_append, List.mem_append] at h
      rcases h with h1 | h2
      · obtain ⟨⟨l, d⟩, hl, heq⟩ := List.mem_map.mp h1
        have hv : v = a :: l := (Prod.mk.inj heq).1.symm
        subst hv
        have := ih hl
        simp at this ⊢; omega
      · obtain ⟨⟨x, d⟩, hx, heq⟩ := List.mem_map.mp h2
        have hv : v = x :: rest := (Prod.mk.inj heq).1.symm
        subst hv
        simp

private lemma rowStep_length {row next : Row'} {c : ℤ}
    (h : (next, c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep row) :
    next.length = row.length ∧
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength next + 1 =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row := by
  induction row generalizing next c with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep] at h
  | cons w tail ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep] at h
    rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨⟨v, d⟩, hv, heq⟩ := List.mem_map.mp h1
      have hnext : next = v :: tail := (Prod.mk.inj heq).1.symm
      subst hnext
      have hvl := wordStep_length hv
      refine ⟨by simp, ?_⟩
      simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength]
      omega
    · obtain ⟨⟨r', d⟩, hr', heq⟩ := List.mem_map.mp h2
      have hnext : next = w :: r' := (Prod.mk.inj heq).1.symm
      subst hnext
      obtain ⟨h1, h2⟩ := ih hr'
      refine ⟨by simp [h1], ?_⟩
      simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength,
        List.map_cons, List.sum_cons] at h2 ⊢
      omega

private lemma innerStep_dims {grid next : Grid'} {c : ℤ}
    (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid grid)
    (h : (next, c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep grid) :
    next.length = grid.length ∧
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width next =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width grid ∧
    (next.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum + 1 =
      (grid.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum := by
  cases grid with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep] at h
  | cons row rest =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep] at h
    rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨⟨r', d⟩, hr', heq⟩ := List.mem_map.mp h1
      have hnext : next = r' :: rest := (Prod.mk.inj heq).1.symm
      subst hnext
      obtain ⟨hl1, hl2⟩ := rowStep_length hr'
      refine ⟨by simp, ?_, ?_⟩
      · simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width, hl1]
      · simp only [List.map_cons, List.sum_cons]; omega
    · obtain ⟨⟨g', d⟩, hg', heq⟩ := List.mem_map.mp h2
      have hnext : next = row :: g' := (Prod.mk.inj heq).1.symm
      subst hnext
      -- Need only length and rowLength sum for innerStep rest (no valid needed!)
      have haux : ∀ (g g' : Grid') (d : ℤ),
          (g', d) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep g →
          g'.length = g.length ∧
          (g'.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum + 1 =
            (g.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum := by
        intro g
        induction g with
        | nil =>
          intro g' d h'; simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep] at h'
        | cons r0 t0 ih0 =>
          intro g' d h'
          rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep] at h'
          rcases List.mem_append.mp h' with ha | hb
          · obtain ⟨⟨r1, d1⟩, hr1, heq1⟩ := List.mem_map.mp ha
            have hg1 : g' = r1 :: t0 := (Prod.mk.inj heq1).1.symm
            subst hg1
            obtain ⟨_, hl⟩ := rowStep_length hr1
            exact ⟨by simp, by simp only [List.map_cons, List.sum_cons]; omega⟩
          · obtain ⟨⟨t1, d1⟩, ht1, heq1⟩ := List.mem_map.mp hb
            have hg1 : g' = r0 :: t1 := (Prod.mk.inj heq1).1.symm
            subst hg1
            obtain ⟨hl1, hl2⟩ := ih0 t1 d1 ht1
            exact ⟨by simp [hl1], by simp only [List.map_cons, List.sum_cons]; omega⟩
      obtain ⟨hl1, hl2⟩ := haux rest g' d hg'
      refine ⟨by simp [hl1], by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width], ?_⟩
      simp only [List.map_cons, List.sum_cons]; omega

private lemma innerShuffle_single_eq (grid : Grid') :
    let p := grid.length
    let q := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width grid
    let R := (grid.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum
    let ss := (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 grid).map
      (List.map (evInc p q))
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle (Finsupp.single grid 1) =
      sgn R • Finsupp.lmapDomain ℤ ℤ (incCell p q) (interlC ss) := by
  dsimp only
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle,
    Finsupp.linearCombination_single, one_smul]
  unfold interlC
  rw [interleave_map, toChain, map_list_sum]
  have hzsmul : ∀ (s0 : ℤ) (l : List Chains'), s0 • l.sum = (l.map (s0 • ·)).sum := by
    intro s0 l; induction l with | nil => simp | cons a t ih => simp [smul_add, ih]
  rw [hzsmul, List.map_map, List.map_map, List.map_map]
  dsimp only
  congr 1
  refine List.map_congr_left fun term hterm => ?_
  rcases term with ⟨events, c⟩
  have hlen := (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave_perm
    (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 grid) (events, c) hterm).length_eq
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams_length] at hlen
  simp only [Function.comp_def, lmapDomain_single, Finsupp.smul_single, smul_eq_mul,
    eventCell_eq_incCell, hlen]

private lemma valid_rowLength_sum_pos {grid : Grid'}
    (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid grid)
    (hd : 4 ≤ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree grid) :
    1 ≤ (grid.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum := by
  cases grid with
  | nil =>
    change 4 ≤ 0 + ([] : Row').length + 0 at hd
    simp at hd
  | cons row rest =>
    obtain ⟨_, ⟨w, hw, hwne⟩, _⟩ := hv.1 row List.mem_cons_self
    have hpos : 1 ≤ w.length := List.length_pos_iff.mpr hwne
    have hle : w.length ≤ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength row :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem main_H4 : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro grid hv hd
  let p := grid.length
  let q := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width grid
  let R := (grid.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum
  let ss := (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 grid).map
    (List.map (evInc p q))
  have hR : 1 ≤ R := valid_rowLength_sum_pos hv hd
  -- Compute LHS: innerFaces (innerShuffle (single grid 1))
  have hLHS :
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.innerFaces
        (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle (Finsupp.single grid 1)) =
      (sgn R * sgn (p + q)) • Finsupp.lmapDomain ℤ ℤ (incCell p q) (evalStreams (dStreams ss)) := by
    rw [innerShuffle_single_eq grid, map_smul, innerFaces_lmapDomain_incCell, smul_smul, barDLin_interlC]
    rfl
  -- Compute RHS: innerShuffle (gridInner (single grid 1))
  have hRHS :
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
        (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridInner (Finsupp.single grid 1)) =
      (sgn (R - 1) * sgn (p + q)) • Finsupp.lmapDomain ℤ ℤ (incCell p q)
        (((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep grid).map
          fun (next, coeff) => coeff • interlC
            ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 next).map
              (List.map (evInc p q)))).sum) := by
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridInner,
      Finsupp.linearCombination_single, one_smul,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridChain,
      map_list_sum, map_list_sum]
    have hzsmul : ∀ (s0 : ℤ) (l : List Chains'), s0 • l.sum = (l.map (s0 • ·)).sum := by
      intro s0 l; induction l with | nil => simp | cons a t ih => simp [smul_add, ih]
    rw [hzsmul, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun term hterm => ?_
    rcases term with ⟨next, coeff⟩
    obtain ⟨hp', hq', hR'⟩ := innerStep_dims hv hterm
    have hRnext : (next.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum = R - 1 := by
      dsimp only [R]; omega
    simp only [Function.comp_def]
    change OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
      (Finsupp.single next (sgn (p + q) * coeff)) = _
    rw [single_eq_smul next (sgn (p + q) * coeff), map_smul, innerShuffle_single_eq next,
      hp', hq', hRnext, map_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [hLHS, hRHS]
  have hsgn : sgn (R - 1) = - sgn R := by
    have hR1 : R - 1 + 1 = R := by omega
    have h := sgn_succ (R - 1)
    rw [hR1] at h
    omega
  rw [hsgn, neg_mul, neg_smul, sub_neg_eq_add, ← smul_add, ← map_add]
  apply Submodule.smul_mem
  have hmem := innerStep_interl_diff_mem_ZeroSupp p q 0 grid
  rw [add_comm (evalStreams (dStreams ss))]
  refine lmapDomain_incCell_mem_degenerate hmem ?_
  change p + q + (R - 1) =
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree grid - 1
  simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree]
  dsimp only [p, q, R]
  omega

end MO106971H4

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 :=
  MO106971H4.main_H4

end
