import OMAReductions.R_mo_487456_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_487456_R1_H3_R1_H3_R1_H2_R1

namespace OMA.P_mo_487456_R1_H3_R1_H3_R1_H2_R1_H1

private structure FischerQuandle (Q : Type) where
  op : Q → Q → Q
  idem : ∀ x, op x x = x
  invol : ∀ x y, op x (op x y) = y
  ldist : ∀ x y z, op x (op y z) = op (op x y) (op x z)
  fischer : ∀ x y, op x y = y ∨ op x y = op y x

private def QGenerates (Q : Type) (fq : FischerQuandle Q) {n : ℕ} (d : Fin n → Q) : Prop :=
  ∀ S : Set Q, (∀ i, d i ∈ S) → (∀ x y, x ∈ S → y ∈ S → fq.op x y ∈ S) → S = Set.univ

private def GenConnected {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q) : Prop :=
  ∀ P : Fin 5 → Prop, (∃ i, P i) → (∃ j, ¬ P j) →
    ∃ i j, P i ∧ ¬ P j ∧ fq.op (d i) (d j) ≠ d j

private def AtMostEdges {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q) (k : ℕ) : Prop :=
  ∃ E : Finset (Fin 5 × Fin 5), E.card ≤ k ∧
    ∀ i j : Fin 5, i < j → fq.op (d i) (d j) ≠ d j → (i, j) ∈ E

private lemma FischerQuandle.comm_symm {Q : Type} (fq : FischerQuandle Q) {x y : Q}
    (h : fq.op x y = y) : fq.op y x = x := by
  rcases fq.fischer y x with h1 | h2
  · exact h1
  · have h3 : fq.op y x = y := h2.trans h
    have h4 : x = y := by have := fq.invol y x; rw [h3, fq.idem] at this; exact this.symm
    rw [h3, h4]


private lemma fiv {Q : Type} (fq : FischerQuandle Q) {x y z : Q} (h : fq.op x y = z) :
    fq.op x z = y := h ▸ fq.invol x y

private lemma fcr {Q : Type} (fq : FischerQuandle Q) {x y : Q} (h : fq.op x y = y) :
    fq.op y x = x := fq.comm_symm h

private lemma fsw {Q : Type} (_fq : FischerQuandle Q) {x y z : Q}
    (hs : _fq.op x y = _fq.op y x) (h : _fq.op x y = z) : _fq.op y x = z := hs.symm.trans h

private lemma fsr {Q : Type} (_fq : FischerQuandle Q) {x y z : Q}
    (hs : _fq.op x y = _fq.op y x) (h : _fq.op y x = z) : _fq.op x y = z := hs.trans h

private lemma fst {Q : Type} (fq : FischerQuandle Q) {x y z : Q}
    (hs : fq.op x y = fq.op y x) (h : fq.op x y = z) : fq.op z x = y := by
  calc fq.op z x = fq.op (fq.op x y) (fq.op x x) := by rw [h, fq.idem]
    _ = fq.op x (fq.op y x) := (fq.ldist x y x).symm
    _ = fq.op x (fq.op x y) := by rw [hs]
    _ = y := fq.invol x y

private lemma fls {Q : Type} (fq : FischerQuandle Q) {x y z : Q}
    (hs : fq.op x y = fq.op y x) (h : fq.op x y = z) : fq.op x z = fq.op z x := by
  rw [fiv fq h, fst fq hs h]

private lemma fdf {Q : Type} (fq : FischerQuandle Q) {x y z xy xz yz w : Q}
    (h1 : fq.op x y = xy) (h2 : fq.op x z = xz) (h3 : fq.op y z = yz) (h4 : fq.op x yz = w) :
    fq.op xy xz = w := by rw [← h1, ← h2, ← fq.ldist, h3, h4]

private lemma fdb {Q : Type} (fq : FischerQuandle Q) {x y z xy xz yz w : Q}
    (h1 : fq.op x y = xy) (h2 : fq.op x z = xz) (h3 : fq.op y z = yz) (h4 : fq.op xy xz = w) :
    fq.op x yz = w := by rw [← h3, fq.ldist, h1, h2, h4]

private lemma fcp {Q : Type} (fq : FischerQuandle Q) {x y z xy xz : Q}
    (h1 : fq.op x y = xy) (h2 : fq.op x z = xz) (hc : fq.op y z = z) : fq.op xy xz = xz := by
  rw [← h1, ← h2, ← fq.ldist, hc]

private lemma fsp {Q : Type} (fq : FischerQuandle Q) {x y z xy xz : Q}
    (h1 : fq.op x y = xy) (h2 : fq.op x z = xz) (hs : fq.op y z = fq.op z y) :
    fq.op xy xz = fq.op xz xy := by rw [← h1, ← h2, ← fq.ldist, hs, fq.ldist]

private lemma fcl {Q : Type} (fq : FischerQuandle Q) {x y z xy xz : Q}
    (h1 : fq.op x y = xy) (h2 : fq.op x z = xz) (hc : fq.op xy xz = xz) : fq.op y z = z :=
  fcp fq (fiv fq h1) (fiv fq h2) hc

private lemma fsl {Q : Type} (fq : FischerQuandle Q) {x y z xy xz : Q}
    (h1 : fq.op x y = xy) (h2 : fq.op x z = xz) (hs : fq.op xy xz = fq.op xz xy) :
    fq.op y z = fq.op z y :=
  fsp fq (fiv fq h1) (fiv fq h2) hs

private lemma fel {Q : Type} (fq : FischerQuandle Q) {x y : Q}
    (h : fq.op x y = x) : y = x := by
  have h1 := fiv fq h; rw [fq.idem] at h1; exact h1.symm

private lemma fcs {Q : Type} (fq : FischerQuandle Q) {x y : Q}
    (hc : fq.op x y = y) (hs : fq.op x y = fq.op y x) : y = x := by
  have h1 : fq.op y x = y := hs.symm.trans hc
  have h2 : fq.op y x = x := fq.comm_symm hc
  exact h1.symm.trans h2

private lemma fro {Q : Type} (_fq : FischerQuandle Q) {x y z x' y' z' : Q}
    (hx : x = x') (hy : y = y') (hz : z = z') (h : _fq.op x y = z) : _fq.op x' y' = z' := by
  subst hx; subst hy; subst hz; exact h

private lemma frc {Q : Type} (_fq : FischerQuandle Q) {x y x' y' : Q}
    (hx : x = x') (hy : y = y') (h : _fq.op x y = y) : _fq.op x' y' = y' := by
  subst hx; subst hy; exact h

private lemma frs {Q : Type} (_fq : FischerQuandle Q) {x y x' y' : Q}
    (hx : x = x') (hy : y = y') (h : _fq.op x y = _fq.op y x) : _fq.op x' y' = _fq.op y' x' := by
  subst hx; subst hy; exact h

private lemma foe {Q : Type} (_fq : FischerQuandle Q) {x y z1 z2 : Q}
    (h1 : _fq.op x y = z1) (h2 : _fq.op x y = z2) : z1 = z2 := h1.symm.trans h2

private def Rows {Q : Type} (fq : FischerQuandle Q) (S : List Q) (u : Q) (ys : List Q) : Prop :=
  ∀ v ∈ ys, fq.op u v ∈ S

private lemma rn {Q : Type} (fq : FischerQuandle Q) (S : List Q) (u : Q) : Rows fq S u [] :=
  fun _ h => nomatch h

private lemma rc {Q : Type} (fq : FischerQuandle Q) {S : List Q} {u y z : Q} {ys : List Q}
    (h : fq.op u y = z) (hm : z ∈ S) (hr : Rows fq S u ys) : Rows fq S u (y :: ys) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | ht
  · rwa [h]
  · exact hr v ht

private lemma cover_card {Q : Type} {n B : ℕ} (fq : FischerQuandle Q) (d : Fin n → Q)
    (hgen : QGenerates Q fq d) (xs : List Q) (hlen : xs.length ≤ B)
    (hd : ∀ i, d i ∈ xs) (hstab : ∀ i, ∀ v ∈ xs, fq.op (d i) v ∈ xs) :
    Nonempty (Q ↪ Fin B) := by
  have hall : ∀ u, (∀ v ∈ xs, fq.op u v ∈ xs) := by
    have hS := hgen {u : Q | ∀ v ∈ xs, fq.op u v ∈ xs} hstab (fun x y hx hy v hv => by
      have h := hx _ (hy _ (hx _ hv))
      rwa [fq.ldist, fq.invol] at h)
    intro u; have : u ∈ {u : Q | ∀ v ∈ xs, fq.op u v ∈ xs} := by rw [hS]; trivial
    exact this
  have hxs : {v : Q | v ∈ xs} = Set.univ := hgen {v : Q | v ∈ xs} hd (fun x y _ hy => hall x y hy)
  have hsurj : Function.Surjective (fun i : Fin xs.length => xs[i]) := by
    intro q
    have hq : q ∈ xs := by change q ∈ {v : Q | v ∈ xs}; rw [hxs]; trivial
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨⟨i, hi⟩, rfl⟩
  letI : Finite Q := Finite.of_surjective _ hsurj
  letI : Fintype Q := Fintype.ofFinite Q
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  exact le_trans (by simpa using Fintype.card_le_of_surjective _ hsurj) hlen

private lemma qgen_reindex {Q : Type} {n : ℕ} (fq : FischerQuandle Q) (d : Fin n → Q)
    (e : Equiv.Perm (Fin n)) (hgen : QGenerates Q fq d) : QGenerates Q fq (d ∘ e) := by
  intro S hS hop
  refine hgen S (fun i => ?_) hop
  simpa using hS (e.symm i)


private theorem case_3_G00 {Q : Type} (fq : FischerQuandle Q) (d : Fin 3 → Q)
    (hgen : QGenerates Q fq d)
    (h3 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h4 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h5 : fq.op (d 1) (d 2) = d 2) : Nonempty (Q ↪ Fin 9) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  have h6 := fcr fq h5
  let x3 := fq.op x0 x1; have h7 : fq.op x0 x1 = x3 := rfl
  have h9 := fsw fq h3 h7
  have h10 := fiv fq h7
  have h12 := fiv fq h9
  have h18 := fsp fq h9 h5 h4
  have h19 := h18.symm
  let x4 := fq.op x0 x2; have h20 : fq.op x0 x2 = x4 := rfl
  have h22 := fsw fq h4 h20
  have h23 := fiv fq h20
  have h25 := fiv fq h22
  let x5 := fq.op x1 x4; have h35 : fq.op x1 x4 = x5 := rfl
  have h38 := fiv fq h35
  have h46 := fdf fq h9 h5 h20 h35
  have h47 := fsr fq h19 h46
  have h48 := fiv fq h47
  have h56 := fdb fq h7 h23 h35 h46
  let xs : List Q := [x0, x1, x2, x3, x4, x5]
  have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
  have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
  have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
  have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
  have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
  have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
  refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
  · intro i; fin_cases i
    · exact m0
    · exact m1
    · exact m2
  · intro i; fin_cases i
    · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h7 m3 (rc fq h20 m4 (rc fq h10 m1 (rc fq h23 m2 (rc fq h56 m5 (rn fq xs _))))))
    · show Rows fq xs x1 xs; exact rc fq h9 m3 (rc fq h1 m1 (rc fq h5 m2 (rc fq h12 m0 (rc fq h35 m5 (rc fq h38 m4 (rn fq xs _))))))
    · show Rows fq xs x2 xs; exact rc fq h22 m4 (rc fq h6 m1 (rc fq h2 m2 (rc fq h47 m5 (rc fq h25 m0 (rc fq h48 m3 (rn fq xs _))))))

private theorem case_3_G01 {Q : Type} (fq : FischerQuandle Q) (d : Fin 3 → Q)
    (hgen : QGenerates Q fq d)
    (h3 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h4 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h5 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) : Nonempty (Q ↪ Fin 9) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := fq.op x0 x1; have h6 : fq.op x0 x1 = x3 := rfl
  have h8 := fsw fq h3 h6
  have h9 := fiv fq h6
  have h11 := fiv fq h8
  rcases fq.fischer x2 x3 with h17 | h17
  ·
    let x4 := fq.op x0 x2; have h19 : fq.op x0 x2 = x4 := rfl
    have h21 := fsw fq h4 h19
    have h22 := fiv fq h19
    have h24 := fiv fq h21
    have h31 := fcr fq h17
    have h32 := fcl fq h6 h22 h31
    let x5 := fq.op x1 x2; have h34 : fq.op x1 x2 = x5 := rfl
    have h36 := fsw fq h5 h34
    have h37 := fiv fq h34
    have h39 := fiv fq h36
    have h46 := fdf fq h8 h34 h19 h32
    have h48 := fiv fq h46
    have h55 := fdb fq h6 h19 h34 h48
    let xs : List Q := [x0, x1, x2, x3, x4, x5]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h6 m3 (rc fq h19 m4 (rc fq h9 m1 (rc fq h22 m2 (rc fq h55 m5 (rn fq xs _))))))
      · show Rows fq xs x1 xs; exact rc fq h8 m3 (rc fq h1 m1 (rc fq h34 m5 (rc fq h11 m0 (rc fq h32 m4 (rc fq h37 m2 (rn fq xs _))))))
      · show Rows fq xs x2 xs; exact rc fq h21 m4 (rc fq h36 m5 (rc fq h2 m2 (rc fq h17 m3 (rc fq h24 m0 (rc fq h39 m1 (rn fq xs _))))))
  ·
    let x4 := fq.op x0 x2; have h18 : fq.op x0 x2 = x4 := rfl
    have h20 := fsw fq h4 h18
    have h21 := fiv fq h18
    have h23 := fiv fq h20
    have h30 := h17.symm
    have h31 := fsl fq h6 h21 h30
    let x5 := fq.op x1 x2; have h32 : fq.op x1 x2 = x5 := rfl
    have h34 := fsw fq h5 h32
    have h35 := fiv fq h32
    have h37 := fiv fq h34
    let x6 := fq.op x0 x5; have h47 : fq.op x0 x5 = x6 := rfl
    have h50 := fiv fq h47
    let x7 := fq.op x1 x4; have h70 : fq.op x1 x4 = x7 := rfl
    have h72 := fsw fq h31 h70
    have h73 := fiv fq h70
    have h81 := fdf fq h8 h32 h18 h70
    have h94 := fdb fq h20 h37 h47 h72
    have h96 := fiv fq h94
    let x8 := fq.op x0 x7; have h103 : fq.op x0 x7 = x8 := rfl
    have h106 := fiv fq h103
    have h114 := fdf fq h6 h21 h70 h103
    have h115 := fsr fq h17 h114
    have h116 := fiv fq h115
    have h135 := fdf fq h9 h47 h81 h103
    have h137 := fiv fq h135
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
    have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h6 m3 (rc fq h18 m4 (rc fq h9 m1 (rc fq h21 m2 (rc fq h47 m6 (rc fq h50 m5 (rc fq h103 m8 (rc fq h106 m7 (rn fq xs _)))))))))
      · show Rows fq xs x1 xs; exact rc fq h8 m3 (rc fq h1 m1 (rc fq h32 m5 (rc fq h11 m0 (rc fq h70 m7 (rc fq h35 m2 (rc fq h135 m8 (rc fq h73 m4 (rc fq h137 m6 (rn fq xs _)))))))))
      · show Rows fq xs x2 xs; exact rc fq h20 m4 (rc fq h34 m5 (rc fq h2 m2 (rc fq h115 m8 (rc fq h23 m0 (rc fq h37 m1 (rc fq h94 m7 (rc fq h96 m6 (rc fq h116 m3 (rn fq xs _)))))))))

private theorem case_4_G00 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (h4 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h5 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h6 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h7 : fq.op (d 1) (d 2) = d 2) (h8 : fq.op (d 1) (d 3) = d 3) (h9 : fq.op (d 2) (d 3) = d 3) : Nonempty (Q ↪ Fin 81) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  have h10 := fcr fq h7
  have h11 := fcr fq h8
  have h12 := fcr fq h9
  let x4 := fq.op x0 x1; have h13 : fq.op x0 x1 = x4 := rfl
  have h15 := fsw fq h4 h13
  have h16 := fiv fq h13
  have h18 := fiv fq h15
  have h24 := fsp fq h15 h7 h5
  have h25 := h24.symm
  have h26 := fsp fq h15 h8 h6
  have h27 := h26.symm
  let x5 := fq.op x0 x2; have h28 : fq.op x0 x2 = x5 := rfl
  have h30 := fsw fq h5 h28
  have h31 := fiv fq h28
  have h33 := fiv fq h30
  have h39 := fcp fq h13 h28 h7
  have h43 := fsp fq h30 h9 h6
  have h44 := h43.symm
  let x6 := fq.op x0 x3; have h45 : fq.op x0 x3 = x6 := rfl
  have h47 := fsw fq h6 h45
  have h48 := fiv fq h45
  have h50 := fiv fq h47
  have h56 := fcp fq h13 h45 h8
  let x7 := fq.op x1 x5; have h64 : fq.op x1 x5 = x7 := rfl
  have h67 := fiv fq h64
  have h75 := fdf fq h15 h7 h28 h64
  have h76 := fsr fq h25 h75
  have h77 := fiv fq h76
  have h85 := fdb fq h13 h31 h64 h75
  let x8 := fq.op x1 x6; have h89 : fq.op x1 x6 = x8 := rfl
  have h92 := fiv fq h89
  have h100 := fdf fq h15 h8 h45 h89
  have h101 := fsr fq h27 h100
  have h102 := fiv fq h101
  have h110 := fdb fq h13 h48 h89 h100
  let x9 := fq.op x2 x6; have h116 : fq.op x2 x6 = x9 := rfl
  have h119 := fiv fq h116
  have h127 := fdf fq h30 h9 h45 h116
  have h128 := fsr fq h44 h127
  have h129 := fiv fq h128
  have h137 := fdb fq h28 h48 h116 h127
  have h141 := fcp fq h76 h116 h56
  have h143 := fcp fq h101 h128 h39
  let x10 := fq.op x1 x9; have h145 : fq.op x1 x9 = x10 := rfl
  have h148 := fiv fq h145
  have h156 := fcp fq h15 h145 h137
  have h159 := fdf fq h7 h89 h116 h145
  have h161 := fiv fq h159
  have h169 := fdf fq h8 h64 h128 h145
  have h171 := fiv fq h169
  have h179 := fcl fq h64 h148 h141
  have h181 := fcl fq h89 h148 h143
  let x11 := fq.op x0 x10; have h183 : fq.op x0 x10 = x11 := rfl
  have h186 := fiv fq h183
  have h204 := fcl fq h13 h186 h156
  have h216 := fcl fq h28 h186 h179
  have h228 := fcl fq h45 h186 h181
  let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11]
  have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
  have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
  have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
  have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
  have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
  have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
  have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
  have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
  have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
  have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
  have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
  have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
  refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
  · intro i; fin_cases i
    · exact m0
    · exact m1
    · exact m2
    · exact m3
  · intro i; fin_cases i
    · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h13 m4 (rc fq h28 m5 (rc fq h45 m6 (rc fq h16 m1 (rc fq h31 m2 (rc fq h48 m3 (rc fq h85 m7 (rc fq h110 m8 (rc fq h137 m9 (rc fq h183 m11 (rc fq h186 m10 (rn fq xs _))))))))))))
    · show Rows fq xs x1 xs; exact rc fq h15 m4 (rc fq h1 m1 (rc fq h7 m2 (rc fq h8 m3 (rc fq h18 m0 (rc fq h64 m7 (rc fq h89 m8 (rc fq h67 m5 (rc fq h92 m6 (rc fq h145 m10 (rc fq h148 m9 (rc fq h204 m11 (rn fq xs _))))))))))))
    · show Rows fq xs x2 xs; exact rc fq h30 m5 (rc fq h10 m1 (rc fq h2 m2 (rc fq h9 m3 (rc fq h76 m7 (rc fq h33 m0 (rc fq h116 m9 (rc fq h77 m4 (rc fq h159 m10 (rc fq h119 m6 (rc fq h161 m8 (rc fq h216 m11 (rn fq xs _))))))))))))
    · show Rows fq xs x3 xs; exact rc fq h47 m6 (rc fq h11 m1 (rc fq h12 m2 (rc fq h3 m3 (rc fq h101 m8 (rc fq h128 m9 (rc fq h50 m0 (rc fq h169 m10 (rc fq h102 m4 (rc fq h129 m5 (rc fq h171 m7 (rc fq h228 m11 (rn fq xs _))))))))))))

private theorem case_4_G01 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (h4 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h5 : fq.op (d 0) (d 2) = d 2) (h6 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h7 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h8 : fq.op (d 1) (d 3) = d 3) (h9 : fq.op (d 2) (d 3) = d 3) : Nonempty (Q ↪ Fin 81) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  have h10 := fcr fq h5
  have h11 := fcr fq h8
  have h12 := fcr fq h9
  let x4 := fq.op x0 x1; have h13 : fq.op x0 x1 = x4 := rfl
  have h15 := fsw fq h4 h13
  have h16 := fiv fq h13
  have h18 := fiv fq h15
  have h24 := fsp fq h13 h5 h7
  have h25 := h24.symm
  have h26 := fsp fq h15 h8 h6
  have h27 := h26.symm
  let x5 := fq.op x0 x3; have h28 : fq.op x0 x3 = x5 := rfl
  have h30 := fsw fq h6 h28
  have h31 := fiv fq h28
  have h33 := fiv fq h30
  have h41 := h27.symm
  have h42 := fsl fq h13 h31 h41
  have h43 := fcp fq h5 h28 h9
  let x6 := fq.op x1 x2; have h45 : fq.op x1 x2 = x6 := rfl
  have h47 := fsw fq h7 h45
  have h48 := fiv fq h45
  have h50 := fiv fq h47
  have h56 := fcp fq h15 h45 h5
  have h60 := fcp fq h45 h8 h9
  have h61 := fcr fq h60
  have h63 := fsp fq h47 h43 h42
  have h64 := h63.symm
  let x7 := fq.op x0 x6; have h65 : fq.op x0 x6 = x7 := rfl
  have h68 := fiv fq h65
  have h76 := fdf fq h13 h5 h45 h65
  have h77 := fsr fq h25 h76
  have h78 := fiv fq h77
  have h86 := fcl fq h13 h68 h56
  let x8 := fq.op x1 x5; have h91 : fq.op x1 x5 = x8 := rfl
  have h94 := fiv fq h91
  have h102 := fdf fq h15 h8 h28 h91
  have h103 := fsr fq h27 h102
  have h104 := fiv fq h103
  have h112 := fdb fq h13 h31 h91 h102
  let x9 := fq.op x2 x8; have h120 : fq.op x2 x8 = x9 := rfl
  have h123 := fiv fq h120
  have h131 := fdb fq h5 h112 h120 h120
  have h133 := fdf fq h47 h43 h91 h120
  have h134 := fsr fq h64 h133
  have h144 := fdf fq h31 h65 h134 h131
  have h146 := fiv fq h144
  have h153 := fdb fq h45 h94 h120 h133
  let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
  have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
  have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
  have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
  have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
  have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
  have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
  have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
  have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
  have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
  have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
  refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
  · intro i; fin_cases i
    · exact m0
    · exact m1
    · exact m2
    · exact m3
  · intro i; fin_cases i
    · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h13 m4 (rc fq h5 m2 (rc fq h28 m5 (rc fq h16 m1 (rc fq h31 m3 (rc fq h65 m7 (rc fq h68 m6 (rc fq h112 m8 (rc fq h131 m9 (rn fq xs _))))))))))
    · show Rows fq xs x1 xs; exact rc fq h15 m4 (rc fq h1 m1 (rc fq h45 m6 (rc fq h8 m3 (rc fq h18 m0 (rc fq h91 m8 (rc fq h48 m2 (rc fq h86 m7 (rc fq h94 m5 (rc fq h153 m9 (rn fq xs _))))))))))
    · show Rows fq xs x2 xs; exact rc fq h10 m0 (rc fq h47 m6 (rc fq h2 m2 (rc fq h9 m3 (rc fq h77 m7 (rc fq h43 m5 (rc fq h50 m1 (rc fq h78 m4 (rc fq h120 m9 (rc fq h123 m8 (rn fq xs _))))))))))
    · show Rows fq xs x3 xs; exact rc fq h30 m5 (rc fq h11 m1 (rc fq h12 m2 (rc fq h3 m3 (rc fq h103 m8 (rc fq h33 m0 (rc fq h61 m6 (rc fq h144 m9 (rc fq h104 m4 (rc fq h146 m7 (rn fq xs _))))))))))

private theorem case_4_G02 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (h4 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h5 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h6 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h7 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h8 : fq.op (d 1) (d 3) = d 3) (h9 : fq.op (d 2) (d 3) = d 3) : Nonempty (Q ↪ Fin 81) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  have h10 := fcr fq h8
  have h11 := fcr fq h9
  let x4 := fq.op x0 x1; have h12 : fq.op x0 x1 = x4 := rfl
  have h14 := fsw fq h4 h12
  have h15 := fiv fq h12
  have h17 := fiv fq h14
  have h23 := fsp fq h14 h8 h6
  have h24 := h23.symm
  rcases fq.fischer x2 x4 with h25 | h25
  ·
    let x5 := fq.op x0 x2; have h27 : fq.op x0 x2 = x5 := rfl
    have h29 := fsw fq h5 h27
    have h30 := fiv fq h27
    have h32 := fiv fq h29
    have h39 := fcr fq h25
    have h40 := fcl fq h12 h30 h39
    have h42 := fsp fq h29 h9 h6
    have h43 := h42.symm
    let x6 := fq.op x0 x3; have h44 : fq.op x0 x3 = x6 := rfl
    have h46 := fsw fq h6 h44
    have h47 := fiv fq h44
    have h49 := fiv fq h46
    let x7 := fq.op x1 x2; have h63 : fq.op x1 x2 = x7 := rfl
    have h65 := fsw fq h7 h63
    have h66 := fiv fq h63
    have h68 := fiv fq h65
    have h75 := fdf fq h14 h63 h27 h40
    have h77 := fiv fq h75
    have h84 := fdb fq h12 h27 h63 h77
    have h86 := fcp fq h63 h8 h9
    have h87 := fcr fq h86
    have h89 := fcp fq h44 h84 h87
    let x8 := fq.op x1 x6; have h91 : fq.op x1 x6 = x8 := rfl
    have h94 := fiv fq h91
    have h102 := fdf fq h14 h8 h44 h91
    have h103 := fsr fq h24 h102
    have h104 := fiv fq h103
    have h112 := fdb fq h12 h47 h91 h102
    have h115 := fcr fq h89
    have h116 := fcl fq h63 h94 h115
    let x9 := fq.op x2 x6; have h120 : fq.op x2 x6 = x9 := rfl
    have h123 := fiv fq h120
    have h131 := fdf fq h29 h9 h44 h120
    have h132 := fsr fq h43 h131
    have h133 := fiv fq h132
    have h141 := fdb fq h27 h47 h120 h131
    have h143 := fdb fq h8 h40 h132 h132
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
    have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
    have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h12 m4 (rc fq h27 m5 (rc fq h44 m6 (rc fq h15 m1 (rc fq h30 m2 (rc fq h47 m3 (rc fq h84 m7 (rc fq h112 m8 (rc fq h141 m9 (rn fq xs _))))))))))
      · show Rows fq xs x1 xs; exact rc fq h14 m4 (rc fq h1 m1 (rc fq h63 m7 (rc fq h8 m3 (rc fq h17 m0 (rc fq h40 m5 (rc fq h91 m8 (rc fq h66 m2 (rc fq h94 m6 (rc fq h143 m9 (rn fq xs _))))))))))
      · show Rows fq xs x2 xs; exact rc fq h29 m5 (rc fq h65 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h25 m4 (rc fq h32 m0 (rc fq h120 m9 (rc fq h68 m1 (rc fq h116 m8 (rc fq h123 m6 (rn fq xs _))))))))))
      · show Rows fq xs x3 xs; exact rc fq h46 m6 (rc fq h10 m1 (rc fq h11 m2 (rc fq h3 m3 (rc fq h103 m8 (rc fq h132 m9 (rc fq h49 m0 (rc fq h87 m7 (rc fq h104 m4 (rc fq h133 m5 (rn fq xs _))))))))))
  ·
    let x5 := fq.op x0 x2; have h26 : fq.op x0 x2 = x5 := rfl
    have h28 := fsw fq h5 h26
    have h29 := fiv fq h26
    have h31 := fiv fq h28
    have h38 := h25.symm
    have h39 := fsl fq h12 h29 h38
    have h40 := fsp fq h28 h9 h6
    have h41 := h40.symm
    let x6 := fq.op x0 x3; have h42 : fq.op x0 x3 = x6 := rfl
    have h44 := fsw fq h6 h42
    have h45 := fiv fq h42
    have h47 := fiv fq h44
    have h53 := fcp fq h12 h42 h8
    have h57 := fcp fq h26 h42 h9
    let x7 := fq.op x1 x2; have h61 : fq.op x1 x2 = x7 := rfl
    have h63 := fsw fq h7 h61
    have h64 := fiv fq h61
    have h66 := fiv fq h63
    have h73 := h25.symm
    have h74 := fsl fq h14 h64 h73
    have h75 := fcp fq h61 h8 h9
    have h76 := fcr fq h75
    have h79 := fsp fq h44 h76 h74
    let x8 := fq.op x0 x7; have h80 : fq.op x0 x7 = x8 := rfl
    have h83 := fiv fq h80
    let x9 := fq.op x1 x5; have h106 : fq.op x1 x5 = x9 := rfl
    have h108 := fsw fq h39 h106
    have h109 := fiv fq h106
    have h117 := fdf fq h14 h61 h26 h106
    have h131 := fdb fq h28 h66 h80 h108
    have h133 := fiv fq h131
    let x10 := fq.op x0 x9; have h141 : fq.op x0 x9 = x10 := rfl
    have h144 := fiv fq h141
    have h152 := fdf fq h12 h29 h106 h141
    have h153 := fsr fq h25 h152
    have h154 := fiv fq h153
    have h175 := fdf fq h15 h80 h117 h141
    have h177 := fiv fq h175
    let x11 := fq.op x1 x6; have h184 : fq.op x1 x6 = x11 := rfl
    have h187 := fiv fq h184
    have h195 := fdf fq h14 h8 h42 h184
    have h196 := fsr fq h24 h195
    have h197 := fiv fq h196
    have h205 := fdb fq h12 h45 h184 h195
    have h212 := fcp fq h106 h184 h57
    have h214 := fcp fq h141 h205 h212
    let x12 := fq.op x2 x6; have h216 : fq.op x2 x6 = x12 := rfl
    have h219 := fiv fq h216
    have h227 := fdf fq h28 h9 h42 h216
    have h228 := fsr fq h41 h227
    have h229 := fiv fq h228
    have h237 := fdb fq h26 h45 h216 h227
    have h244 := fcp fq h153 h216 h53
    have h246 := fcl fq h141 h237 h244
    let x13 := fq.op x1 x12; have h249 : fq.op x1 x12 = x13 := rfl
    have h252 := fiv fq h249
    have h260 := fcp fq h14 h249 h237
    have h274 := fdf fq h8 h106 h228 h249
    have h276 := fiv fq h274
    have h284 := fcl fq h106 h252 h246
    let x14 := fq.op x0 x13; have h290 : fq.op x0 x13 = x14 := rfl
    have h293 := fiv fq h290
    have h311 := fcl fq h12 h293 h260
    have h314 := fcl fq h26 h293 h284
    let x15 := fq.op x2 x11; have h340 : fq.op x2 x11 = x15 := rfl
    have h343 := fiv fq h340
    have h351 := fcp fq h28 h340 h205
    have h354 := fdf fq h63 h216 h184 h340
    have h365 := fdf fq h9 h153 h196 h340
    have h367 := fiv fq h365
    have h375 := fcl fq h153 h343 h214
    have h391 := fdf fq h44 h274 h141 h365
    let x16 := fq.op x0 x15; have h400 : fq.op x0 x15 = x16 := rfl
    have h403 := fiv fq h400
    have h412 := fcl fq h12 h403 h375
    have h424 := fcl fq h26 h403 h351
    have h437 := fdf fq h45 h290 h391 h400
    have h439 := fiv fq h437
    let x17 := fq.op x1 x15; have h468 : fq.op x1 x15 = x17 := rfl
    have h471 := fiv fq h468
    have h480 := fdf fq h14 h468 h400 h412
    have h482 := fiv fq h480
    have h489 := fdb fq h12 h400 h468 h482
    have h491 := fdf fq h61 h187 h340 h468
    have h492 := fsr fq h79 h491
    have h502 := fdf fq h45 h80 h492 h489
    have h504 := fiv fq h502
    have h527 := fdf fq h64 h249 h354 h468
    have h529 := fiv fq h527
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
    have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
    have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
    have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
    have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
    have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
    have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
    have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
    have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
    have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
    have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h12 m4 (rc fq h26 m5 (rc fq h42 m6 (rc fq h15 m1 (rc fq h29 m2 (rc fq h45 m3 (rc fq h80 m8 (rc fq h83 m7 (rc fq h141 m10 (rc fq h144 m9 (rc fq h205 m11 (rc fq h237 m12 (rc fq h290 m14 (rc fq h293 m13 (rc fq h400 m16 (rc fq h403 m15 (rc fq h489 m17 (rn fq xs _))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h14 m4 (rc fq h1 m1 (rc fq h61 m7 (rc fq h8 m3 (rc fq h17 m0 (rc fq h106 m9 (rc fq h184 m11 (rc fq h64 m2 (rc fq h175 m10 (rc fq h109 m5 (rc fq h177 m8 (rc fq h187 m6 (rc fq h249 m13 (rc fq h252 m12 (rc fq h311 m14 (rc fq h468 m17 (rc fq h412 m16 (rc fq h471 m15 (rn fq xs _))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h28 m5 (rc fq h63 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h153 m10 (rc fq h31 m0 (rc fq h216 m12 (rc fq h66 m1 (rc fq h131 m9 (rc fq h133 m8 (rc fq h154 m4 (rc fq h340 m15 (rc fq h219 m6 (rc fq h527 m17 (rc fq h314 m14 (rc fq h343 m11 (rc fq h424 m16 (rc fq h529 m13 (rn fq xs _))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h44 m6 (rc fq h10 m1 (rc fq h11 m2 (rc fq h3 m3 (rc fq h196 m11 (rc fq h228 m12 (rc fq h47 m0 (rc fq h76 m7 (rc fq h502 m17 (rc fq h274 m13 (rc fq h365 m15 (rc fq h197 m4 (rc fq h229 m5 (rc fq h276 m9 (rc fq h437 m16 (rc fq h367 m10 (rc fq h439 m14 (rc fq h504 m8 (rn fq xs _))))))))))))))))))

private theorem case_4_G03 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (h4 : fq.op (d 0) (d 1) = d 1) (h5 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h6 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h7 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h8 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h9 : fq.op (d 2) (d 3) = d 3) : Nonempty (Q ↪ Fin 81) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  have h10 := fcr fq h4
  have h11 := fcr fq h9
  let x4 := fq.op x0 x2; have h12 : fq.op x0 x2 = x4 := rfl
  have h14 := fsw fq h5 h12
  have h15 := fiv fq h12
  have h17 := fiv fq h14
  have h23 := fsp fq h4 h12 h7
  have h24 := fsp fq h14 h9 h6
  have h25 := h24.symm
  let x5 := fq.op x0 x3; have h26 : fq.op x0 x3 = x5 := rfl
  have h28 := fsw fq h6 h26
  have h29 := fiv fq h26
  have h31 := fiv fq h28
  have h37 := fsp fq h4 h26 h8
  have h40 := h25.symm
  have h41 := fsl fq h12 h29 h40
  let x6 := fq.op x1 x2; have h42 : fq.op x1 x2 = x6 := rfl
  have h44 := fsw fq h7 h42
  have h45 := fiv fq h42
  have h47 := fiv fq h44
  have h54 := fcp fq h14 h44 h4
  have h56 := fsp fq h44 h9 h8
  have h57 := h56.symm
  rcases fq.fischer x5 x6 with h58 | h58
  ·
    let x7 := fq.op x0 x6; have h60 : fq.op x0 x6 = x7 := rfl
    have h63 := fiv fq h60
    have h71 := fdf fq h4 h12 h42 h60
    have h73 := fiv fq h71
    have h81 := fcl fq h12 h63 h54
    have h84 := fcl fq h26 h63 h58
    let x8 := fq.op x1 x3; have h86 : fq.op x1 x3 = x8 := rfl
    have h88 := fsw fq h8 h86
    have h89 := fiv fq h86
    have h91 := fiv fq h88
    have h104 := fcp fq h86 h73 h84
    have h105 := fcr fq h104
    have h107 := fcp fq h28 h88 h4
    let x9 := fq.op x0 x8; have h109 : fq.op x0 x8 = x9 := rfl
    have h112 := fiv fq h109
    have h120 := fdf fq h4 h26 h86 h109
    have h122 := fiv fq h120
    have h131 := fcl fq h12 h112 h105
    have h133 := fcl fq h26 h112 h107
    let x10 := fq.op x2 x5; have h138 : fq.op x2 x5 = x10 := rfl
    have h141 := fiv fq h138
    have h149 := fdf fq h14 h9 h26 h138
    have h150 := fsr fq h25 h149
    have h151 := fiv fq h150
    have h159 := fdb fq h12 h29 h138 h149
    have h163 := fdf fq h44 h138 h120 h131
    have h165 := fiv fq h163
    have h181 := fdb fq h42 h120 h138 h165
    let x11 := fq.op x2 x8; have h183 : fq.op x2 x8 = x11 := rfl
    have h186 := fiv fq h183
    have h195 := fdf fq h14 h183 h109 h131
    have h197 := fiv fq h195
    have h204 := fdb fq h12 h109 h183 h197
    have h206 := fdf fq h44 h9 h86 h183
    have h207 := fsr fq h57 h206
    have h208 := fiv fq h207
    have h226 := fdb fq h42 h89 h183 h206
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
    have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
    have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
    have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
    have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h4 m1 (rc fq h12 m4 (rc fq h26 m5 (rc fq h15 m2 (rc fq h29 m3 (rc fq h60 m7 (rc fq h63 m6 (rc fq h109 m9 (rc fq h112 m8 (rc fq h159 m10 (rc fq h204 m11 (rn fq xs _))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h10 m0 (rc fq h1 m1 (rc fq h42 m6 (rc fq h86 m8 (rc fq h71 m7 (rc fq h120 m9 (rc fq h45 m2 (rc fq h73 m4 (rc fq h89 m3 (rc fq h122 m5 (rc fq h181 m10 (rc fq h226 m11 (rn fq xs _))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h14 m4 (rc fq h44 m6 (rc fq h2 m2 (rc fq h9 m3 (rc fq h17 m0 (rc fq h138 m10 (rc fq h47 m1 (rc fq h81 m7 (rc fq h183 m11 (rc fq h131 m9 (rc fq h141 m5 (rc fq h186 m8 (rn fq xs _))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h28 m5 (rc fq h88 m8 (rc fq h11 m2 (rc fq h3 m3 (rc fq h150 m10 (rc fq h31 m0 (rc fq h207 m11 (rc fq h84 m7 (rc fq h91 m1 (rc fq h133 m9 (rc fq h151 m4 (rc fq h208 m6 (rn fq xs _))))))))))))
  ·
    let x7 := fq.op x0 x6; have h59 : fq.op x0 x6 = x7 := rfl
    have h62 := fiv fq h59
    have h70 := fdf fq h4 h12 h42 h59
    have h72 := fiv fq h70
    have h80 := fcl fq h12 h62 h54
    have h83 := fsl fq h26 h62 h58
    let x8 := fq.op x1 x3; have h84 : fq.op x1 x3 = x8 := rfl
    have h86 := fsw fq h8 h84
    have h87 := fiv fq h84
    have h89 := fiv fq h86
    have h96 := fcp fq h42 h84 h9
    have h102 := fsp fq h84 h72 h83
    have h103 := h102.symm
    have h104 := fcp fq h28 h86 h4
    let x9 := fq.op x0 x8; have h106 : fq.op x0 x8 = x9 := rfl
    have h109 := fiv fq h106
    have h117 := fdf fq h4 h26 h84 h106
    have h118 := fsw fq h37 h117
    have h119 := fiv fq h117
    have h128 := fsl fq h12 h109 h103
    have h129 := fcl fq h26 h109 h104
    have h131 := fcp fq h59 h106 h96
    let x10 := fq.op x2 x5; have h134 : fq.op x2 x5 = x10 := rfl
    have h136 := fsw fq h41 h134
    have h137 := fiv fq h134
    have h139 := fiv fq h136
    have h145 := fdf fq h14 h9 h26 h134
    have h146 := fsr fq h25 h145
    have h147 := fiv fq h146
    have h155 := fdb fq h12 h29 h134 h145
    have h161 := fsp fq h86 h146 h23
    let x11 := fq.op x1 x10; have h163 : fq.op x1 x10 = x11 := rfl
    have h166 := fiv fq h163
    have h174 := fdb fq h4 h155 h163 h163
    have h176 := fdf fq h42 h117 h134 h163
    have h186 := fdf fq h59 h109 h176 h174
    let x12 := fq.op x2 x8; have h200 : fq.op x2 x8 = x12 := rfl
    have h203 := fiv fq h200
    have h213 := fdf fq h44 h9 h84 h200
    have h214 := fsr fq h57 h213
    have h215 := fiv fq h214
    have h223 := fdb fq h42 h87 h200 h213
    have h230 := h161.symm
    have h231 := fsl fq h134 h203 h230
    have h232 := fsp fq h117 h223 h231
    let x13 := fq.op x0 x12; have h233 : fq.op x0 x12 = x13 := rfl
    have h236 := fiv fq h233
    have h244 := fcp fq h4 h233 h223
    have h257 := fdf fq h26 h59 h214 h233
    have h269 := fsl fq h106 h236 h232
    let x14 := fq.op x2 x9; have h274 : fq.op x2 x9 = x14 := rfl
    have h276 := fsw fq h128 h274
    have h277 := fiv fq h274
    have h285 := fdf fq h14 h200 h106 h274
    have h296 := fdf fq h44 h134 h117 h274
    have h307 := fcp fq h9 h274 h129
    have h311 := fcp fq h80 h274 h131
    have h316 := fdb fq h118 h139 h163 h276
    have h325 := fdf fq h257 h104 h186 h316
    have h326 := fsr fq h269 h325
    let x15 := fq.op x0 x14; have h332 : fq.op x0 x14 = x15 := rfl
    have h335 := fiv fq h332
    have h358 := fdf fq h15 h233 h285 h332
    have h360 := fiv fq h358
    have h367 := fdf fq h29 h174 h316 h332
    have h369 := fiv fq h367
    let x16 := fq.op x1 x14; have h398 : fq.op x1 x14 = x16 := rfl
    have h401 := fiv fq h398
    have h410 := fdf fq h42 h119 h274 h398
    have h411 := fsr fq h58 h410
    have h434 := fcl fq h70 h401 h311
    have h446 := fdf fq h45 h163 h296 h398
    have h448 := fiv fq h446
    have h455 := fdf fq h87 h244 h326 h398
    have h457 := fiv fq h455
    let x17 := fq.op x0 x16; have h467 : fq.op x0 x16 = x17 := rfl
    have h470 := fiv fq h467
    have h478 := fdf fq h4 h332 h398 h467
    have h480 := fiv fq h478
    have h498 := fcl fq h12 h470 h434
    have h511 := fdf fq h29 h59 h411 h467
    have h513 := fiv fq h511
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
    have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
    have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
    have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
    have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
    have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
    have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
    have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
    have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
    have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
    have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h4 m1 (rc fq h12 m4 (rc fq h26 m5 (rc fq h15 m2 (rc fq h29 m3 (rc fq h59 m7 (rc fq h62 m6 (rc fq h106 m9 (rc fq h109 m8 (rc fq h155 m10 (rc fq h174 m11 (rc fq h233 m13 (rc fq h236 m12 (rc fq h332 m15 (rc fq h335 m14 (rc fq h467 m17 (rc fq h470 m16 (rn fq xs _))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h10 m0 (rc fq h1 m1 (rc fq h42 m6 (rc fq h84 m8 (rc fq h70 m7 (rc fq h117 m9 (rc fq h45 m2 (rc fq h72 m4 (rc fq h87 m3 (rc fq h119 m5 (rc fq h163 m11 (rc fq h166 m10 (rc fq h223 m12 (rc fq h244 m13 (rc fq h398 m16 (rc fq h478 m17 (rc fq h401 m14 (rc fq h480 m15 (rn fq xs _))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h14 m4 (rc fq h44 m6 (rc fq h2 m2 (rc fq h9 m3 (rc fq h17 m0 (rc fq h134 m10 (rc fq h47 m1 (rc fq h80 m7 (rc fq h200 m12 (rc fq h274 m14 (rc fq h137 m5 (rc fq h446 m16 (rc fq h203 m8 (rc fq h358 m15 (rc fq h277 m9 (rc fq h360 m13 (rc fq h448 m11 (rc fq h498 m17 (rn fq xs _))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h28 m5 (rc fq h86 m8 (rc fq h11 m2 (rc fq h3 m3 (rc fq h146 m10 (rc fq h31 m0 (rc fq h214 m12 (rc fq h511 m17 (rc fq h89 m1 (rc fq h129 m9 (rc fq h147 m4 (rc fq h367 m15 (rc fq h215 m6 (rc fq h455 m16 (rc fq h307 m14 (rc fq h369 m11 (rc fq h457 m13 (rc fq h513 m7 (rn fq xs _))))))))))))))))))

private theorem case_4_G04 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (h4 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h5 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h6 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h7 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h8 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h9 : fq.op (d 2) (d 3) = d 3) : Nonempty (Q ↪ Fin 81) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  have h10 := fcr fq h9
  let x4 := fq.op x0 x1; have h11 : fq.op x0 x1 = x4 := rfl
  have h13 := fsw fq h4 h11
  have h14 := fiv fq h11
  have h16 := fiv fq h13
  rcases fq.fischer x2 x4 with h22 | h22
  ·
    rcases fq.fischer x3 x4 with h24 | h24
    ·
      let x5 := fq.op x0 x2; have h26 : fq.op x0 x2 = x5 := rfl
      have h28 := fsw fq h5 h26
      have h29 := fiv fq h26
      have h31 := fiv fq h28
      have h38 := fcr fq h22
      have h39 := fcl fq h11 h29 h38
      have h41 := fsp fq h28 h9 h6
      have h42 := h41.symm
      let x6 := fq.op x0 x3; have h43 : fq.op x0 x3 = x6 := rfl
      have h45 := fsw fq h6 h43
      have h46 := fiv fq h43
      have h48 := fiv fq h45
      have h55 := fcr fq h24
      have h56 := fcl fq h11 h46 h55
      have h60 := h42.symm
      have h61 := fsl fq h26 h46 h60
      let x7 := fq.op x1 x2; have h62 : fq.op x1 x2 = x7 := rfl
      have h64 := fsw fq h7 h62
      have h65 := fiv fq h62
      have h67 := fiv fq h64
      have h74 := fdf fq h13 h62 h26 h39
      have h76 := fiv fq h74
      have h83 := fdb fq h11 h26 h62 h76
      have h85 := fsp fq h62 h56 h61
      have h86 := h85.symm
      have h87 := fsl fq h43 h83 h86
      let x8 := fq.op x1 x3; have h88 : fq.op x1 x3 = x8 := rfl
      have h90 := fsw fq h8 h88
      have h91 := fiv fq h88
      have h93 := fiv fq h90
      have h100 := fdf fq h13 h88 h43 h56
      have h102 := fiv fq h100
      have h109 := fdb fq h11 h43 h88 h102
      have h113 := h87.symm
      have h114 := fsl fq h62 h91 h113
      have h115 := fsp fq h26 h109 h114
      let x9 := fq.op x2 x6; have h116 : fq.op x2 x6 = x9 := rfl
      have h119 := fiv fq h116
      have h127 := fdf fq h28 h9 h43 h116
      have h128 := fsr fq h42 h127
      have h129 := fiv fq h128
      have h137 := fdb fq h26 h46 h116 h127
      have h139 := fcp fq h64 h116 h56
      have h144 := fcp fq h90 h128 h39
      let x10 := fq.op x1 x9; have h146 : fq.op x1 x9 = x10 := rfl
      have h149 := fiv fq h146
      have h157 := fcp fq h13 h146 h137
      have h160 := fdf fq h62 h56 h116 h146
      have h161 := fsr fq h86 h160
      have h170 := fcl fq h62 h149 h139
      have h172 := fdf fq h88 h39 h128 h146
      have h173 := fsr fq h115 h172
      have h182 := fcl fq h88 h149 h144
      let x11 := fq.op x0 x10; have h184 : fq.op x0 x10 = x11 := rfl
      have h187 := fiv fq h184
      have h205 := fcl fq h11 h187 h157
      have h213 := fdf fq h29 h109 h173 h184
      have h215 := fiv fq h213
      have h222 := fdf fq h46 h83 h161 h184
      have h224 := fiv fq h222
      let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11]
      have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
      have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
      have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
      have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
      have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
      have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
      have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
      have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
      have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
      have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
      have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
      have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
      refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
      · intro i; fin_cases i
        · exact m0
        · exact m1
        · exact m2
        · exact m3
      · intro i; fin_cases i
        · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h11 m4 (rc fq h26 m5 (rc fq h43 m6 (rc fq h14 m1 (rc fq h29 m2 (rc fq h46 m3 (rc fq h83 m7 (rc fq h109 m8 (rc fq h137 m9 (rc fq h184 m11 (rc fq h187 m10 (rn fq xs _))))))))))))
        · show Rows fq xs x1 xs; exact rc fq h13 m4 (rc fq h1 m1 (rc fq h62 m7 (rc fq h88 m8 (rc fq h16 m0 (rc fq h39 m5 (rc fq h56 m6 (rc fq h65 m2 (rc fq h91 m3 (rc fq h146 m10 (rc fq h149 m9 (rc fq h205 m11 (rn fq xs _))))))))))))
        · show Rows fq xs x2 xs; exact rc fq h28 m5 (rc fq h64 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h22 m4 (rc fq h31 m0 (rc fq h116 m9 (rc fq h67 m1 (rc fq h213 m11 (rc fq h119 m6 (rc fq h170 m10 (rc fq h215 m8 (rn fq xs _))))))))))))
        · show Rows fq xs x3 xs; exact rc fq h45 m6 (rc fq h90 m8 (rc fq h10 m2 (rc fq h3 m3 (rc fq h24 m4 (rc fq h128 m9 (rc fq h48 m0 (rc fq h222 m11 (rc fq h93 m1 (rc fq h129 m5 (rc fq h182 m10 (rc fq h224 m7 (rn fq xs _))))))))))))
    ·
      let x5 := fq.op x0 x2; have h25 : fq.op x0 x2 = x5 := rfl
      have h27 := fsw fq h5 h25
      have h28 := fiv fq h25
      have h30 := fiv fq h27
      have h37 := fcr fq h22
      have h38 := fcl fq h11 h28 h37
      have h40 := fsp fq h27 h9 h6
      have h41 := h40.symm
      let x6 := fq.op x0 x3; have h42 : fq.op x0 x3 = x6 := rfl
      have h44 := fsw fq h6 h42
      have h45 := fiv fq h42
      have h47 := fiv fq h44
      have h54 := h24.symm
      have h55 := fsl fq h11 h45 h54
      have h56 := fcp fq h25 h42 h9
      let x7 := fq.op x1 x2; have h60 : fq.op x1 x2 = x7 := rfl
      have h62 := fsw fq h7 h60
      have h63 := fiv fq h60
      have h65 := fiv fq h62
      have h72 := fdf fq h13 h60 h25 h38
      have h74 := fiv fq h72
      have h81 := fdb fq h11 h25 h60 h74
      have h83 := fsp fq h62 h9 h8
      have h84 := h83.symm
      let x8 := fq.op x1 x3; have h86 : fq.op x1 x3 = x8 := rfl
      have h88 := fsw fq h8 h86
      have h89 := fiv fq h86
      have h91 := fiv fq h88
      have h104 := fsp fq h86 h38 h41
      have h105 := h104.symm
      have h106 := fsp fq h44 h88 h4
      let x9 := fq.op x0 x8; have h107 : fq.op x0 x8 = x9 := rfl
      have h110 := fiv fq h107
      let x10 := fq.op x1 x6; have h134 : fq.op x1 x6 = x10 := rfl
      have h136 := fsw fq h55 h134
      have h137 := fiv fq h134
      have h145 := fdf fq h13 h86 h42 h134
      have h161 := fcp fq h38 h134 h56
      have h163 := fdb fq h44 h91 h107 h136
      have h165 := fiv fq h163
      let x11 := fq.op x0 x10; have h172 : fq.op x0 x10 = x11 := rfl
      have h175 := fiv fq h172
      have h183 := fdf fq h11 h45 h134 h172
      have h184 := fsr fq h24 h183
      have h185 := fiv fq h184
      have h195 := fcl fq h25 h175 h161
      have h197 := fdf fq h42 h110 h163 h172
      have h207 := fdf fq h14 h107 h145 h172
      have h209 := fiv fq h207
      let x12 := fq.op x2 x6; have h217 : fq.op x2 x6 = x12 := rfl
      have h220 := fiv fq h217
      have h228 := fdf fq h27 h9 h42 h217
      have h229 := fsr fq h41 h228
      have h230 := fiv fq h229
      have h238 := fdb fq h25 h45 h217 h228
      have h247 := fcp fq h88 h229 h38
      let x13 := fq.op x1 x12; have h251 : fq.op x1 x12 = x13 := rfl
      have h254 := fiv fq h251
      have h262 := fcp fq h13 h251 h238
      have h276 := fdf fq h86 h38 h229 h251
      have h277 := fsr fq h105 h276
      have h286 := fcl fq h86 h254 h247
      let x14 := fq.op x0 x13; have h292 : fq.op x0 x13 = x14 := rfl
      have h295 := fiv fq h292
      have h313 := fcl fq h11 h295 h262
      have h320 := fdf fq h28 h107 h277 h292
      have h322 := fiv fq h320
      let x15 := fq.op x2 x8; have h342 : fq.op x2 x8 = x15 := rfl
      have h345 := fiv fq h342
      have h354 := fdf fq h27 h342 h107 h320
      have h356 := fiv fq h354
      have h363 := fdb fq h38 h313 h356 h356
      have h365 := fdf fq h60 h89 h342 h363
      have h366 := fsr fq h84 h365
      have h367 := fiv fq h366
      have h377 := fsp fq h217 h342 h106
      have h379 := fdf fq h217 h342 h197 h195
      have h382 := fst fq h377 h379
      have h387 := fdf fq h209 h251 h382 h363
      have h394 := fcr fq h247
      have h395 := fcl fq h217 h345 h394
      let x16 := fq.op x0 x15; have h399 : fq.op x0 x15 = x16 := rfl
      have h402 := fiv fq h399
      have h413 := fdf fq h25 h107 h342 h399
      have h434 := fcl fq h42 h402 h395
      have h436 := fdf fq h28 h295 h356 h399
      have h438 := fiv fq h436
      have h446 := fdf fq h110 h292 h387 h399
      let x17 := fq.op x1 x16; have h467 : fq.op x1 x16 = x17 := rfl
      have h470 := fiv fq h467
      have h478 := fdf fq h13 h363 h399 h467
      have h488 := fdb fq h11 h402 h467 h478
      have h508 := fdf fq h38 h207 h413 h467
      have h517 := fdf fq h28 h175 h508 h488
      have h519 := fiv fq h517
      have h526 := fdf fq h89 h313 h446 h467
      have h528 := fiv fq h526
      let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
      have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
      have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
      have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
      have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
      have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
      have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
      have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
      have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
      have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
      have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
      have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
      have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
      have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
      have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
      have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
      have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
      have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
      have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
      refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
      · intro i; fin_cases i
        · exact m0
        · exact m1
        · exact m2
        · exact m3
      · intro i; fin_cases i
        · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h11 m4 (rc fq h25 m5 (rc fq h42 m6 (rc fq h14 m1 (rc fq h28 m2 (rc fq h45 m3 (rc fq h81 m7 (rc fq h107 m9 (rc fq h110 m8 (rc fq h172 m11 (rc fq h175 m10 (rc fq h238 m12 (rc fq h292 m14 (rc fq h295 m13 (rc fq h399 m16 (rc fq h402 m15 (rc fq h488 m17 (rn fq xs _))))))))))))))))))
        · show Rows fq xs x1 xs; exact rc fq h13 m4 (rc fq h1 m1 (rc fq h60 m7 (rc fq h86 m8 (rc fq h16 m0 (rc fq h38 m5 (rc fq h134 m10 (rc fq h63 m2 (rc fq h89 m3 (rc fq h207 m11 (rc fq h137 m6 (rc fq h209 m9 (rc fq h251 m13 (rc fq h254 m12 (rc fq h313 m14 (rc fq h363 m15 (rc fq h467 m17 (rc fq h470 m16 (rn fq xs _))))))))))))))))))
        · show Rows fq xs x2 xs; exact rc fq h27 m5 (rc fq h62 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h22 m4 (rc fq h30 m0 (rc fq h217 m12 (rc fq h65 m1 (rc fq h342 m15 (rc fq h320 m14 (rc fq h517 m17 (rc fq h195 m11 (rc fq h220 m6 (rc fq h436 m16 (rc fq h322 m9 (rc fq h345 m8 (rc fq h438 m13 (rc fq h519 m10 (rn fq xs _))))))))))))))))))
        · show Rows fq xs x3 xs; exact rc fq h44 m6 (rc fq h88 m8 (rc fq h10 m2 (rc fq h3 m3 (rc fq h184 m11 (rc fq h229 m12 (rc fq h47 m0 (rc fq h366 m15 (rc fq h91 m1 (rc fq h163 m10 (rc fq h165 m9 (rc fq h185 m4 (rc fq h230 m5 (rc fq h286 m13 (rc fq h526 m17 (rc fq h367 m7 (rc fq h434 m16 (rc fq h528 m14 (rn fq xs _))))))))))))))))))
  ·
    rcases fq.fischer x3 x4 with h23 | h23
    ·
      let x5 := fq.op x0 x2; have h25 : fq.op x0 x2 = x5 := rfl
      have h27 := fsw fq h5 h25
      have h28 := fiv fq h25
      have h30 := fiv fq h27
      have h37 := h22.symm
      have h38 := fsl fq h11 h28 h37
      have h39 := fsp fq h27 h9 h6
      have h40 := h39.symm
      let x6 := fq.op x0 x3; have h41 : fq.op x0 x3 = x6 := rfl
      have h43 := fsw fq h6 h41
      have h44 := fiv fq h41
      have h46 := fiv fq h43
      have h53 := fcr fq h23
      have h54 := fcl fq h11 h44 h53
      have h56 := fcp fq h25 h41 h9
      have h58 := h40.symm
      have h59 := fsl fq h25 h44 h58
      let x7 := fq.op x1 x2; have h60 : fq.op x1 x2 = x7 := rfl
      have h62 := fsw fq h7 h60
      have h63 := fiv fq h60
      have h65 := fiv fq h62
      have h74 := fsp fq h60 h54 h59
      have h75 := h74.symm
      have h77 := fsp fq h62 h9 h8
      have h78 := h77.symm
      let x8 := fq.op x0 x7; have h79 : fq.op x0 x7 = x8 := rfl
      have h82 := fiv fq h79
      let x9 := fq.op x1 x3; have h104 : fq.op x1 x3 = x9 := rfl
      have h106 := fsw fq h8 h104
      have h107 := fiv fq h104
      have h109 := fiv fq h106
      have h116 := fdf fq h13 h104 h41 h54
      have h118 := fiv fq h116
      have h125 := fdb fq h11 h41 h104 h118
      have h131 := h78.symm
      have h132 := fsl fq h60 h107 h131
      have h133 := fsp fq h25 h125 h132
      let x10 := fq.op x1 x5; have h134 : fq.op x1 x5 = x10 := rfl
      have h136 := fsw fq h38 h134
      have h137 := fiv fq h134
      have h145 := fdf fq h13 h60 h25 h134
      have h159 := h133.symm
      have h160 := fsl fq h104 h137 h159
      have h161 := fcp fq h134 h54 h56
      have h162 := fcr fq h161
      have h164 := fdb fq h27 h65 h79 h136
      have h166 := fiv fq h164
      let x11 := fq.op x0 x10; have h173 : fq.op x0 x10 = x11 := rfl
      have h176 := fiv fq h173
      have h184 := fdf fq h11 h28 h134 h173
      have h185 := fsr fq h22 h184
      have h186 := fiv fq h185
      have h206 := fcl fq h41 h176 h162
      have h208 := fdf fq h14 h79 h145 h173
      have h210 := fiv fq h208
      let x12 := fq.op x2 x6; have h218 : fq.op x2 x6 = x12 := rfl
      have h221 := fiv fq h218
      have h229 := fdf fq h27 h9 h41 h218
      have h230 := fsr fq h40 h229
      have h231 := fiv fq h230
      have h239 := fdb fq h25 h44 h218 h229
      have h241 := fcp fq h62 h218 h54
      let x13 := fq.op x1 x12; have h251 : fq.op x1 x12 = x13 := rfl
      have h254 := fiv fq h251
      have h262 := fcp fq h13 h251 h239
      have h265 := fdf fq h60 h54 h218 h251
      have h266 := fsr fq h75 h265
      have h275 := fcl fq h60 h254 h241
      let x14 := fq.op x0 x13; have h292 : fq.op x0 x13 = x14 := rfl
      have h295 := fiv fq h292
      have h313 := fcl fq h11 h295 h262
      have h320 := fdf fq h44 h79 h266 h292
      have h322 := fiv fq h320
      let x15 := fq.op x2 x9; have h342 : fq.op x2 x9 = x15 := rfl
      have h345 := fiv fq h342
      have h353 := fcp fq h27 h342 h125
      have h356 := fdf fq h62 h9 h104 h342
      have h357 := fsr fq h78 h356
      have h358 := fiv fq h357
      have h366 := fdb fq h60 h107 h342 h356
      have h371 := fdf fq h185 h218 h118 h342
      have h382 := fdf fq h210 h251 h371 h366
      have h393 := fdf fq h43 h357 h79 h320
      have h395 := fiv fq h393
      let x16 := fq.op x0 x15; have h402 : fq.op x0 x15 = x16 := rfl
      have h405 := fiv fq h402
      have h416 := fdf fq h25 h125 h342 h402
      have h426 := fcl fq h25 h405 h353
      have h439 := fdf fq h44 h295 h395 h402
      have h441 := fiv fq h439
      have h449 := fdf fq h82 h292 h382 h402
      let x17 := fq.op x1 x16; have h470 : fq.op x1 x16 = x17 := rfl
      have h473 := fiv fq h470
      have h481 := fdf fq h13 h366 h402 h470
      have h491 := fdb fq h11 h405 h470 h481
      have h511 := fdf fq h134 h107 h416 h470
      have h512 := fsr fq h160 h511
      have h513 := fiv fq h512
      have h529 := fdf fq h63 h313 h449 h470
      have h531 := fiv fq h529
      let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
      have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
      have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
      have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
      have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
      have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
      have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
      have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
      have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
      have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
      have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
      have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
      have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
      have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
      have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
      have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
      have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
      have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
      have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
      refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
      · intro i; fin_cases i
        · exact m0
        · exact m1
        · exact m2
        · exact m3
      · intro i; fin_cases i
        · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h11 m4 (rc fq h25 m5 (rc fq h41 m6 (rc fq h14 m1 (rc fq h28 m2 (rc fq h44 m3 (rc fq h79 m8 (rc fq h82 m7 (rc fq h125 m9 (rc fq h173 m11 (rc fq h176 m10 (rc fq h239 m12 (rc fq h292 m14 (rc fq h295 m13 (rc fq h402 m16 (rc fq h405 m15 (rc fq h491 m17 (rn fq xs _))))))))))))))))))
        · show Rows fq xs x1 xs; exact rc fq h13 m4 (rc fq h1 m1 (rc fq h60 m7 (rc fq h104 m9 (rc fq h16 m0 (rc fq h134 m10 (rc fq h54 m6 (rc fq h63 m2 (rc fq h208 m11 (rc fq h107 m3 (rc fq h137 m5 (rc fq h210 m8 (rc fq h251 m13 (rc fq h254 m12 (rc fq h313 m14 (rc fq h366 m15 (rc fq h470 m17 (rc fq h473 m16 (rn fq xs _))))))))))))))))))
        · show Rows fq xs x2 xs; exact rc fq h27 m5 (rc fq h62 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h185 m11 (rc fq h30 m0 (rc fq h218 m12 (rc fq h65 m1 (rc fq h164 m10 (rc fq h342 m15 (rc fq h166 m8 (rc fq h186 m4 (rc fq h221 m6 (rc fq h275 m13 (rc fq h529 m17 (rc fq h345 m9 (rc fq h426 m16 (rc fq h531 m14 (rn fq xs _))))))))))))))))))
        · show Rows fq xs x3 xs; exact rc fq h43 m6 (rc fq h106 m9 (rc fq h10 m2 (rc fq h3 m3 (rc fq h23 m4 (rc fq h230 m12 (rc fq h46 m0 (rc fq h357 m15 (rc fq h320 m14 (rc fq h109 m1 (rc fq h512 m17 (rc fq h206 m11 (rc fq h231 m5 (rc fq h439 m16 (rc fq h322 m8 (rc fq h358 m7 (rc fq h441 m13 (rc fq h513 m10 (rn fq xs _))))))))))))))))))
    ·
      let x5 := fq.op x0 x2; have h24 : fq.op x0 x2 = x5 := rfl
      have h26 := fsw fq h5 h24
      have h27 := fiv fq h24
      have h29 := fiv fq h26
      have h35 := fsp fq h11 h24 h7
      have h36 := h22.symm
      have h37 := fsl fq h11 h27 h36
      have h38 := fsp fq h26 h9 h6
      have h39 := h38.symm
      let x6 := fq.op x0 x3; have h40 : fq.op x0 x3 = x6 := rfl
      have h42 := fsw fq h6 h40
      have h43 := fiv fq h40
      have h45 := fiv fq h42
      have h51 := fsp fq h11 h40 h8
      have h52 := h23.symm
      have h53 := fsl fq h11 h43 h52
      have h54 := fcp fq h24 h40 h9
      have h56 := h39.symm
      have h57 := fsl fq h24 h43 h56
      let x7 := fq.op x1 x2; have h58 : fq.op x1 x2 = x7 := rfl
      have h60 := fsw fq h7 h58
      have h61 := fiv fq h58
      have h63 := fiv fq h60
      have h69 := fsp fq h13 h58 h5
      have h72 := fsp fq h26 h60 h4
      have h73 := fsp fq h60 h9 h8
      have h74 := h73.symm
      rcases fq.fischer x6 x7 with h75 | h75
      ·
        let x8 := fq.op x0 x7; have h77 : fq.op x0 x7 = x8 := rfl
        have h80 := fiv fq h77
        have h99 := fsl fq h24 h80 h72
        have h101 := fcl fq h40 h80 h75
        let x9 := fq.op x1 x3; have h103 : fq.op x1 x3 = x9 := rfl
        have h105 := fsw fq h8 h103
        have h106 := fiv fq h103
        have h108 := fiv fq h105
        have h117 := fcp fq h58 h103 h9
        rcases fq.fischer x5 x9 with h124 | h124
        ·
          let x10 := fq.op x0 x9; have h126 : fq.op x0 x9 = x10 := rfl
          have h129 := fiv fq h126
          have h149 := fcl fq h24 h129 h124
          let x11 := fq.op x1 x5; have h155 : fq.op x1 x5 = x11 := rfl
          have h157 := fsw fq h37 h155
          have h158 := fiv fq h155
          have h166 := fdf fq h13 h58 h24 h155
          have h176 := fsl fq h13 h158 h35
          have h180 := fcr fq h124
          have h181 := fcl fq h103 h158 h180
          have h183 := fdb fq h26 h63 h77 h157
          have h185 := fiv fq h183
          have h195 := fsp fq h42 h181 h176
          let x12 := fq.op x0 x11; have h196 : fq.op x0 x11 = x12 := rfl
          have h199 := fiv fq h196
          have h207 := fdf fq h11 h27 h155 h196
          have h208 := fsr fq h22 h207
          have h209 := fiv fq h208
          have h231 := fdf fq h14 h77 h166 h196
          have h233 := fiv fq h231
          let x13 := fq.op x1 x6; have h243 : fq.op x1 x6 = x13 := rfl
          have h245 := fsw fq h53 h243
          have h246 := fiv fq h243
          have h254 := fdf fq h13 h103 h40 h243
          have h266 := fcr fq h75
          have h267 := fcl fq h58 h246 h266
          have h280 := fdb fq h42 h108 h126 h245
          have h282 := fiv fq h280
          let x14 := fq.op x0 x13; have h289 : fq.op x0 x13 = x14 := rfl
          have h292 := fiv fq h289
          have h300 := fdf fq h11 h43 h243 h289
          have h301 := fsr fq h23 h300
          have h302 := fiv fq h301
          have h324 := fdf fq h14 h126 h254 h289
          have h326 := fiv fq h324
          let x15 := fq.op x2 x6; have h339 : fq.op x2 x6 = x15 := rfl
          have h342 := fiv fq h339
          have h350 := fdf fq h26 h9 h40 h339
          have h351 := fsr fq h39 h350
          have h352 := fiv fq h351
          have h360 := fdb fq h24 h43 h339 h350
          have h364 := fdf fq h60 h339 h243 h267
          have h366 := fiv fq h364
          have h382 := fdb fq h58 h243 h339 h366
          let x16 := fq.op x2 x9; have h406 : fq.op x2 x9 = x16 := rfl
          have h409 := fiv fq h406
          have h418 := fdf fq h26 h406 h126 h149
          have h420 := fiv fq h418
          have h427 := fdb fq h24 h126 h406 h420
          have h429 := fdf fq h60 h9 h103 h406
          have h430 := fsr fq h74 h429
          have h431 := fiv fq h430
          have h449 := fdb fq h58 h106 h406 h429
          let x17 := fq.op x2 x14; have h474 : fq.op x2 x14 = x17 := rfl
          have h477 := fiv fq h474
          have h485 := fdf fq h26 h267 h289 h474
          have h495 := fdb fq h24 h292 h474 h485
          have h497 := fdf fq h60 h149 h324 h474
          have h517 := fdb fq h58 h326 h474 h497
          have h523 := fdf fq h155 h246 h485 h517
          have h524 := fsr fq h195 h523
          have h532 := fdf fq h43 h196 h524 h495
          have h534 := fiv fq h532
          let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
          have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
          have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
          have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
          have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
          have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
          have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
          have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
          have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
          have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
          have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
          have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
          have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
          have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · exact m1
            · exact m2
            · exact m3
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h11 m4 (rc fq h24 m5 (rc fq h40 m6 (rc fq h14 m1 (rc fq h27 m2 (rc fq h43 m3 (rc fq h77 m8 (rc fq h80 m7 (rc fq h126 m10 (rc fq h129 m9 (rc fq h196 m12 (rc fq h199 m11 (rc fq h289 m14 (rc fq h292 m13 (rc fq h360 m15 (rc fq h427 m16 (rc fq h495 m17 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x1 xs; exact rc fq h13 m4 (rc fq h1 m1 (rc fq h58 m7 (rc fq h103 m9 (rc fq h16 m0 (rc fq h155 m11 (rc fq h243 m13 (rc fq h61 m2 (rc fq h231 m12 (rc fq h106 m3 (rc fq h324 m14 (rc fq h158 m5 (rc fq h233 m8 (rc fq h246 m6 (rc fq h326 m10 (rc fq h382 m15 (rc fq h449 m16 (rc fq h517 m17 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h60 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h208 m12 (rc fq h29 m0 (rc fq h339 m15 (rc fq h63 m1 (rc fq h183 m11 (rc fq h406 m16 (rc fq h149 m10 (rc fq h185 m8 (rc fq h209 m4 (rc fq h267 m13 (rc fq h474 m17 (rc fq h342 m6 (rc fq h409 m9 (rc fq h477 m14 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x3 xs; exact rc fq h42 m6 (rc fq h105 m9 (rc fq h10 m2 (rc fq h3 m3 (rc fq h301 m14 (rc fq h351 m15 (rc fq h45 m0 (rc fq h430 m16 (rc fq h101 m8 (rc fq h108 m1 (rc fq h280 m13 (rc fq h181 m11 (rc fq h532 m17 (rc fq h282 m10 (rc fq h302 m4 (rc fq h352 m5 (rc fq h431 m7 (rc fq h534 m12 (rn fq xs _))))))))))))))))))
        ·
          let x11 := fq.op x1 x5; have h153 : fq.op x1 x5 = x11 := rfl
          have h155 := fsw fq h37 h153
          have h156 := fiv fq h153
          have h178 := h124.symm
          have h179 := fsl fq h103 h156 h178
          have h180 := fdb fq h26 h63 h77 h155
          have h182 := fiv fq h180
          have h183 := fst fq h99 h180
          have h189 := fdf fq h9 h180 h101 h180
          have h190 := fsw fq h179 h189
          have h191 := fel fq h190
          have h192 := h191.symm
          have h207 := fro fq rfl h192 rfl h156
          have h208 := foe fq h103 h207
          have h220 := fro fq rfl h192 rfl h182
          have h221 := foe fq h9 h220
          have h222 := h221.symm
          have h223 := fro fq h192 rfl h222 h183
          have h224 := foe fq h10 h223
          have h225 := h224.symm
          have h269 := frc fq rfl h208 h117
          have h270 := fcr fq h269
          have h271 := fcs fq h270 h72
          have h338 := fro fq rfl h271 rfl h63
          have h339 := foe fq h29 h338
          have h340 := h339.symm
          have h439 := fq.idem x0
          have h440 := fq.idem x2
          let xs : List Q := [x0, x2, x5]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · show x1 ∈ xs; rw [show x1 = x0 from h340]; exact m0
            · exact m2
            · show x3 ∈ xs; rw [show x3 = x2 from h225]; exact m2
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h439 m0 (rc fq h24 m5 (rc fq h27 m2 (rn fq xs _)))
            · show Rows fq xs x1 xs; rw [show x1 = x0 from h340]; exact rc fq h439 m0 (rc fq h24 m5 (rc fq h27 m2 (rn fq xs _)))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h440 m2 (rc fq h29 m0 (rn fq xs _)))
            · show Rows fq xs x3 xs; rw [show x3 = x2 from h225]; exact rc fq h26 m5 (rc fq h440 m2 (rc fq h29 m0 (rn fq xs _)))
      ·
        let x8 := fq.op x0 x7; have h76 : fq.op x0 x7 = x8 := rfl
        have h79 := fiv fq h76
        have h98 := fsl fq h24 h79 h72
        have h100 := fsl fq h40 h79 h75
        let x9 := fq.op x1 x3; have h101 : fq.op x1 x3 = x9 := rfl
        have h103 := fsw fq h8 h101
        have h104 := fiv fq h101
        have h106 := fiv fq h103
        have h115 := fcp fq h58 h101 h9
        rcases fq.fischer x5 x9 with h121 | h121
        ·
          let x10 := fq.op x0 x9; have h123 : fq.op x0 x9 = x10 := rfl
          have h134 := fdf fq h11 h40 h101 h123
          let x11 := fq.op x1 x5; have h152 : fq.op x1 x5 = x11 := rfl
          have h154 := fsw fq h37 h152
          have h155 := fiv fq h152
          have h163 := fdf fq h13 h58 h24 h152
          have h177 := fcr fq h121
          have h178 := fcl fq h101 h155 h177
          have h180 := fdb fq h26 h63 h76 h154
          have h181 := fsw fq h98 h180
          have h182 := fiv fq h180
          have h189 := fdf fq h9 h182 h178 h182
          have h190 := fsw fq h100 h189
          have h191 := fel fq h190
          have h192 := h191.symm
          have h207 := fro fq rfl h192 rfl h79
          have h208 := foe fq h40 h207
          have h209 := h208.symm
          have h223 := fro fq rfl h209 rfl h163
          have h224 := foe fq h134 h223
          have h225 := h224.symm
          have h233 := fro fq rfl h192 h225 h180
          have h234 := foe fq h9 h233
          have h235 := h234.symm
          have h236 := h225.trans h235
          have h237 := fro fq h192 rfl h236 h181
          have h238 := foe fq h10 h237
          have h239 := h238.symm
          have h272 := frs fq rfl h209 h72
          have h273 := fcs fq h54 h272
          have h408 := h209.trans h273
          have h409 := fro fq rfl h408 rfl h63
          have h410 := foe fq h29 h409
          have h411 := h410.symm
          have h506 := fq.idem x0
          have h507 := fq.idem x2
          let xs : List Q := [x0, x2, x5]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · show x1 ∈ xs; rw [show x1 = x0 from h411]; exact m0
            · exact m2
            · show x3 ∈ xs; rw [show x3 = x2 from h239]; exact m2
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h506 m0 (rc fq h24 m5 (rc fq h27 m2 (rn fq xs _)))
            · show Rows fq xs x1 xs; rw [show x1 = x0 from h411]; exact rc fq h506 m0 (rc fq h24 m5 (rc fq h27 m2 (rn fq xs _)))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h507 m2 (rc fq h29 m0 (rn fq xs _)))
            · show Rows fq xs x3 xs; rw [show x3 = x2 from h239]; exact rc fq h26 m5 (rc fq h507 m2 (rc fq h29 m0 (rn fq xs _)))
        ·
          let x10 := fq.op x0 x9; have h122 : fq.op x0 x9 = x10 := rfl
          have h125 := fiv fq h122
          have h133 := fdf fq h11 h40 h101 h122
          have h134 := fsw fq h51 h133
          have h137 := fiv fq h134
          have h147 := fcp fq h76 h122 h115
          let x11 := fq.op x1 x5; have h150 : fq.op x1 x5 = x11 := rfl
          have h152 := fsw fq h37 h150
          have h153 := fiv fq h150
          have h161 := fdf fq h13 h58 h24 h150
          have h174 := fsp fq h101 h150 h39
          have h175 := h121.symm
          have h176 := fsl fq h101 h153 h175
          have h177 := fdb fq h26 h63 h76 h152
          have h179 := fiv fq h177
          let x12 := fq.op x0 x11; have h189 : fq.op x0 x11 = x12 := rfl
          have h192 := fiv fq h189
          have h200 := fdf fq h11 h27 h150 h189
          have h201 := fsr fq h22 h200
          have h202 := fiv fq h201
          have h204 := fiv fq h200
          have h223 := fdf fq h14 h76 h161 h189
          have h225 := fiv fq h223
          let x13 := fq.op x1 x6; have h234 : fq.op x1 x6 = x13 := rfl
          have h236 := fsw fq h53 h234
          have h237 := fiv fq h234
          have h245 := fdf fq h13 h101 h40 h234
          have h261 := fcp fq h150 h234 h54
          have h269 := fdb fq h42 h106 h122 h236
          have h271 := fiv fq h269
          let x14 := fq.op x0 x13; have h278 : fq.op x0 x13 = x14 := rfl
          have h281 := fiv fq h278
          have h289 := fdf fq h11 h43 h234 h278
          have h290 := fsr fq h23 h289
          have h291 := fiv fq h290
          have h293 := fiv fq h289
          have h302 := fdf fq h40 h125 h269 h278
          have h304 := fiv fq h302
          have h312 := fdf fq h14 h122 h245 h278
          have h314 := fiv fq h312
          have h323 := fcp fq h189 h278 h261
          let x15 := fq.op x2 x6; have h326 : fq.op x2 x6 = x15 := rfl
          have h328 := fsw fq h57 h326
          have h329 := fiv fq h326
          have h337 := fdf fq h26 h9 h40 h326
          have h338 := fsr fq h39 h337
          have h339 := fiv fq h338
          have h347 := fdb fq h24 h43 h326 h337
          have h351 := h75.symm
          have h352 := fsl fq h60 h329 h351
          have h353 := fsp fq h11 h347 h352
          have h358 := fsp fq h290 h338 h35
          let x16 := fq.op x1 x15; have h360 : fq.op x1 x15 = x16 := rfl
          have h363 := fiv fq h360
          have h371 := fcp fq h13 h360 h347
          have h374 := fdf fq h58 h234 h326 h360
          have h385 := fdf fq h101 h150 h338 h360
          have h388 := fst fq h174 h385
          let x17 := fq.op x0 x16; have h402 : fq.op x0 x16 = x17 := rfl
          have h405 := fiv fq h402
          have h413 := fdf fq h11 h347 h360 h402
          have h414 := fsw fq h353 h413
          have h423 := fcl fq h11 h405 h371
          have h429 := fdf fq h76 h278 h374 h402
          let x18 := fq.op x2 x9; have h453 : fq.op x2 x9 = x18 := rfl
          have h456 := fiv fq h453
          have h466 := fdf fq h60 h9 h101 h453
          have h467 := fsr fq h74 h466
          have h468 := fiv fq h467
          have h476 := fdb fq h58 h104 h453 h466
          have h487 := fsp fq h290 h467 h69
          have h488 := fsl fq h312 h476 h487
          rcases fq.fischer x17 x18 with h489 | h489
          ·
            let x19 := fq.op x0 x18; have h491 : fq.op x0 x18 = x19 := rfl
            have h494 := fiv fq h491
            have h516 := fdf fq h40 h76 h467 h491
            have h528 := fsl fq h122 h494 h488
            let x20 := fq.op x1 x19; have h537 : fq.op x1 x19 = x20 := rfl
            have h540 := fiv fq h537
            have h548 := fdf fq h13 h476 h491 h537
            have h558 := fdb fq h11 h494 h537 h548
            let x21 := fq.op x2 x10; have h592 : fq.op x2 x10 = x21 := rfl
            have h595 := fiv fq h592
            have h603 := fdf fq h26 h453 h122 h592
            have h617 := fdf fq h201 h326 h133 h592
            have h631 := fcp fq h177 h592 h147
            have h638 := fdb fq h328 h137 h592 h414
            have h640 := fiv fq h638
            have h647 := fcp fq h236 h640 h423
            have h649 := fdf fq h516 h304 h429 h640
            have h650 := fsr fq h528 h649
            let x22 := fq.op x0 x21; have h659 : fq.op x0 x21 = x22 := rfl
            have h662 := fiv fq h659
            have h672 := fdf fq h24 h125 h592 h659
            have h685 := fdf fq h27 h491 h603 h659
            have h687 := fiv fq h685
            have h694 := fdf fq h43 h405 h640 h659
            have h696 := fiv fq h694
            have h705 := fdf fq h122 h494 h650 h659
            have h718 := fdf fq h192 h347 h617 h659
            let x23 := fq.op x1 x21; have h732 : fq.op x1 x21 = x23 := rfl
            have h735 := fiv fq h732
            have h745 := fdf fq h58 h312 h592 h732
            have h768 := fcl fq h150 h735 h631
            have h780 := fcl fq h234 h735 h647
            have h784 := fdf fq h104 h537 h650 h732
            have h786 := fiv fq h784
            let x24 := fq.op x0 x23; have h806 : fq.op x0 x23 = x24 := rfl
            have h809 := fiv fq h806
            have h829 := fcl fq h24 h809 h768
            have h841 := fcl fq h40 h809 h780
            have h843 := fdf fq h76 h281 h745 h806
            let x25 := fq.op x1 x22; have h889 : fq.op x1 x22 = x25 := rfl
            have h892 := fiv fq h889
            have h900 := fdf fq h13 h732 h659 h889
            have h933 := fdf fq h150 h104 h672 h889
            have h934 := fsr fq h176 h933
            have h935 := fiv fq h934
            have h948 := fdf fq h312 h476 h705 h889
            have h960 := fdf fq h153 h360 h718 h889
            let x26 := fq.op x0 x25; have h982 : fq.op x0 x25 = x26 := rfl
            have h985 := fiv fq h982
            have h1017 := fdf fq h14 h806 h900 h982
            have h1019 := fiv fq h1017
            have h1026 := fdf fq h27 h402 h960 h982
            have h1028 := fiv fq h1026
            let x27 := fq.op x2 x13; have h1083 : fq.op x2 x13 = x27 := rfl
            have h1086 := fiv fq h1083
            have h1096 := fdf fq h60 h326 h234 h1083
            have h1107 := fdf fq h9 h592 h269 h1083
            have h1109 := fiv fq h1107
            have h1117 := fdf fq h201 h453 h245 h1083
            have h1131 := fdf fq h177 h1083 h843 h829
            have h1133 := fiv fq h1131
            have h1140 := fcl fq h177 h1086 h261
            have h1144 := fcr fq h647
            have h1145 := fcl fq h592 h1086 h1144
            have h1160 := fdf fq h42 h1107 h659 h696
            have h1162 := fiv fq h1160
            have h1169 := fdf fq h103 h1107 h732 h786
            have h1171 := fiv fq h1169
            let x28 := fq.op x0 x27; have h1189 : fq.op x0 x27 = x28 := rfl
            have h1192 := fiv fq h1189
            have h1224 := fdf fq h43 h402 h1162 h1189
            have h1226 := fiv fq h1224
            have h1243 := fcl fq h76 h1192 h1140
            have h1255 := fcl fq h122 h1192 h1145
            have h1268 := fdf fq h192 h491 h1117 h1189
            let x29 := fq.op x1 x27; have h1301 : fq.op x1 x27 = x29 := rfl
            have h1304 := fiv fq h1301
            have h1314 := fdf fq h58 h237 h1083 h1301
            have h1315 := fsr fq h75 h1314
            have h1338 := fdf fq h234 h363 h1162 h1301
            have h1348 := fdf fq h61 h360 h1096 h1301
            have h1350 := fiv fq h1348
            have h1360 := fdf fq h104 h540 h1171 h1301
            have h1362 := fiv fq h1360
            have h1372 := fdf fq h153 h1017 h1133 h1301
            let x30 := fq.op x0 x29; have h1414 : fq.op x0 x29 = x30 := rfl
            have h1417 := fiv fq h1414
            have h1458 := fdf fq h27 h985 h1372 h1414
            have h1460 := fiv fq h1458
            have h1467 := fdf fq h43 h76 h1315 h1414
            have h1469 := fiv fq h1467
            have h1500 := fdf fq h278 h347 h1338 h1414
            let x31 := fq.op x1 x28; have h1536 : fq.op x1 x28 = x31 := rfl
            have h1539 := fiv fq h1536
            have h1547 := fdf fq h13 h1301 h1189 h1536
            have h1559 := fcl fq h58 h1539 h1243
            have h1571 := fcl fq h101 h1539 h1255
            have h1616 := fdf fq h153 h537 h1268 h1536
            let x32 := fq.op x0 x31; have h1668 : fq.op x0 x31 = x32 := rfl
            have h1671 := fiv fq h1668
            have h1696 := fdf fq h14 h1414 h1547 h1668
            have h1698 := fiv fq h1696
            have h1705 := fdf fq h27 h558 h1616 h1668
            have h1707 := fiv fq h1705
            let x33 := fq.op x2 x14; have h1808 : fq.op x2 x14 = x33 := rfl
            have h1811 := fiv fq h1808
            have h1819 := fdf fq h26 h1083 h278 h1808
            have h1830 := fdf fq h60 h592 h312 h1808
            have h1841 := fdf fq h9 h201 h290 h1808
            have h1843 := fiv fq h1841
            have h1851 := fcl fq h201 h1811 h323
            have h1863 := h358.symm
            have h1864 := fsl fq h326 h1811 h1863
            have h1876 := h487.symm
            have h1877 := fsl fq h453 h1811 h1876
            have h1891 := fdf fq h1808 h329 h1500 h1460
            have h1892 := fsr fq h1864 h1891
            have h1893 := fiv fq h1892
            have h1909 := fdf fq h1808 h456 h948 h1458
            have h1910 := fsr fq h1877 h1909
            have h1911 := fiv fq h1910
            let x34 := fq.op x0 x33; have h1964 : fq.op x0 x33 = x34 := rfl
            have h1967 := fiv fq h1964
            have h1976 := fcl fq h11 h1967 h1851
            have h2000 := fdf fq h27 h1189 h1819 h1964
            have h2002 := fiv fq h2000
            have h2009 := fdf fq h43 h982 h1893 h1964
            have h2011 := fiv fq h2009
            let x35 := fq.op x1 x33; have h2122 : fq.op x1 x33 = x35 := rfl
            have h2125 := fiv fq h2122
            have h2134 := fdf fq h13 h2122 h1964 h1976
            have h2136 := fiv fq h2134
            have h2143 := fdb fq h11 h1964 h2122 h2136
            have h2209 := fdf fq h61 h732 h1830 h2122
            have h2211 := fiv fq h2209
            have h2227 := fdf fq h104 h1696 h1911 h2122
            have h2229 := fiv fq h2227
            let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
            have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
            have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
            have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
            have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
            have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
            have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
            have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
            have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
            have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
            have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
            have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
            have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
            have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
            have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
            have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
            have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
            have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
            have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
            have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
            have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
            have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
            have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
            have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
            have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
            have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
            have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
            have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
            have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
            have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
            have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
            have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
            have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · exact m1
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h11 m4 (rc fq h24 m5 (rc fq h40 m6 (rc fq h14 m1 (rc fq h27 m2 (rc fq h43 m3 (rc fq h76 m8 (rc fq h79 m7 (rc fq h122 m10 (rc fq h125 m9 (rc fq h189 m12 (rc fq h192 m11 (rc fq h278 m14 (rc fq h281 m13 (rc fq h347 m15 (rc fq h402 m17 (rc fq h405 m16 (rc fq h491 m19 (rc fq h494 m18 (rc fq h558 m20 (rc fq h659 m22 (rc fq h662 m21 (rc fq h806 m24 (rc fq h809 m23 (rc fq h982 m26 (rc fq h985 m25 (rc fq h1189 m28 (rc fq h1192 m27 (rc fq h1414 m30 (rc fq h1417 m29 (rc fq h1668 m32 (rc fq h1671 m31 (rc fq h1964 m34 (rc fq h1967 m33 (rc fq h2143 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x1 xs; exact rc fq h13 m4 (rc fq h1 m1 (rc fq h58 m7 (rc fq h101 m9 (rc fq h16 m0 (rc fq h150 m11 (rc fq h234 m13 (rc fq h61 m2 (rc fq h223 m12 (rc fq h104 m3 (rc fq h312 m14 (rc fq h153 m5 (rc fq h225 m8 (rc fq h237 m6 (rc fq h314 m10 (rc fq h360 m16 (rc fq h363 m15 (rc fq h423 m17 (rc fq h476 m18 (rc fq h537 m20 (rc fq h540 m19 (rc fq h732 m23 (rc fq h889 m25 (rc fq h735 m21 (rc fq h1017 m26 (rc fq h892 m22 (rc fq h1019 m24 (rc fq h1301 m29 (rc fq h1536 m31 (rc fq h1304 m27 (rc fq h1696 m32 (rc fq h1539 m28 (rc fq h1698 m30 (rc fq h2122 m35 (rc fq h1976 m34 (rc fq h2125 m33 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h60 m7 (rc fq h2 m2 (rc fq h9 m3 (rc fq h201 m12 (rc fq h29 m0 (rc fq h326 m15 (rc fq h63 m1 (rc fq h177 m11 (rc fq h453 m18 (rc fq h592 m21 (rc fq h179 m8 (rc fq h202 m4 (rc fq h1083 m27 (rc fq h1808 m33 (rc fq h329 m6 (rc fq h1348 m29 (rc fq h1026 m26 (rc fq h456 m9 (rc fq h685 m22 (rc fq h1705 m32 (rc fq h595 m10 (rc fq h687 m19 (rc fq h2209 m35 (rc fq h829 m24 (rc fq h1458 m30 (rc fq h1028 m17 (rc fq h1086 m13 (rc fq h2000 m34 (rc fq h1350 m16 (rc fq h1460 m25 (rc fq h1559 m31 (rc fq h1707 m20 (rc fq h1811 m14 (rc fq h2002 m28 (rc fq h2211 m23 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x3 xs; exact rc fq h42 m6 (rc fq h103 m9 (rc fq h10 m2 (rc fq h3 m3 (rc fq h290 m14 (rc fq h338 m15 (rc fq h45 m0 (rc fq h467 m18 (rc fq h1467 m30 (rc fq h106 m1 (rc fq h269 m13 (rc fq h934 m25 (rc fq h1841 m33 (rc fq h271 m10 (rc fq h291 m4 (rc fq h339 m5 (rc fq h694 m22 (rc fq h1224 m28 (rc fq h468 m7 (rc fq h1360 m29 (rc fq h784 m23 (rc fq h1107 m27 (rc fq h696 m16 (rc fq h786 m20 (rc fq h841 m24 (rc fq h935 m11 (rc fq h2009 m34 (rc fq h1109 m21 (rc fq h1226 m17 (rc fq h1362 m19 (rc fq h1469 m8 (rc fq h1571 m31 (rc fq h2227 m35 (rc fq h1843 m12 (rc fq h2011 m26 (rc fq h2229 m32 (rn fq xs _))))))))))))))))))))))))))))))))))))
          ·
            let x19 := fq.op x0 x18; have h490 : fq.op x0 x18 = x19 := rfl
            have h493 := fiv fq h490
            have h504 := fdf fq h24 h122 h453 h490
            have h515 := fdf fq h40 h76 h467 h490
            have h527 := fsl fq h122 h493 h488
            have h534 := fsl fq h402 h493 h489
            let x20 := fq.op x1 x19; have h535 : fq.op x1 x19 = x20 := rfl
            have h546 := fdf fq h13 h476 h490 h535
            have h556 := fdb fq h11 h493 h535 h546
            have h566 := fdf fq h150 h312 h504 h535
            have h576 := fdf fq h189 h281 h566 h556
            have h578 := fiv fq h576
            let x21 := fq.op x2 x10; have h589 : fq.op x2 x10 = x21 := rfl
            have h614 := fdf fq h201 h326 h133 h589
            have h628 := fcp fq h177 h589 h147
            have h635 := fdb fq h328 h137 h589 h414
            have h637 := fiv fq h635
            have h646 := fdf fq h515 h304 h429 h637
            have h647 := fsr fq h527 h646
            have h648 := fiv fq h647
            have h655 := fdf fq h385 h648 h628 h648
            have h656 := fsw fq h534 h655
            have h657 := fel fq h656
            have h658 := h657.symm
            have h703 := fro fq rfl h658 rfl h535
            have h704 := foe fq h363 h703
            have h705 := h704.symm
            have h727 := fro fq rfl h705 rfl h578
            have h737 := foe fq h727 h614
            have h738 := h737.symm
            have h756 := fro fq h658 rfl h738 h646
            have h757 := foe fq h388 h756
            have h758 := h757.symm
            have h1011 := fro fq rfl h758 rfl h278
            have h1012 := foe fq h189 h1011
            have h1013 := h1012.symm
            have h1023 := fro fq rfl h1013 rfl h293
            have h1024 := foe fq h204 h1023
            have h1025 := h1024.symm
            have h1295 := fq.idem x0
            have h1296 := fq.idem x1
            have h1297 := fq.idem x2
            let xs : List Q := [x0, x1, x2, x4, x5, x7, x8, x11, x12]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
            have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
            have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
            have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
            have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
            have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · exact m1
              · exact m2
              · show x3 ∈ xs; rw [show x3 = x2 from h1025]; exact m2
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h1295 m0 (rc fq h11 m4 (rc fq h24 m5 (rc fq h14 m1 (rc fq h27 m2 (rc fq h76 m8 (rc fq h79 m7 (rc fq h189 m12 (rc fq h192 m11 (rn fq xs _)))))))))
              · show Rows fq xs x1 xs; exact rc fq h13 m4 (rc fq h1296 m1 (rc fq h58 m7 (rc fq h16 m0 (rc fq h150 m11 (rc fq h61 m2 (rc fq h223 m12 (rc fq h153 m5 (rc fq h225 m8 (rn fq xs _)))))))))
              · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h60 m7 (rc fq h1297 m2 (rc fq h201 m12 (rc fq h29 m0 (rc fq h63 m1 (rc fq h177 m11 (rc fq h179 m8 (rc fq h202 m4 (rn fq xs _)))))))))
              · show Rows fq xs x3 xs; rw [show x3 = x2 from h1025]; exact rc fq h26 m5 (rc fq h60 m7 (rc fq h1297 m2 (rc fq h201 m12 (rc fq h29 m0 (rc fq h63 m1 (rc fq h177 m11 (rc fq h179 m8 (rc fq h202 m4 (rn fq xs _)))))))))

private theorem case_4_G05 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (h4 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h5 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h6 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h7 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h8 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h9 : fq.op (d 2) (d 3) = fq.op (d 3) (d 2)) : Nonempty (Q ↪ Fin 81) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := fq.op x0 x1; have h10 : fq.op x0 x1 = x4 := rfl
  have h12 := fsw fq h4 h10
  have h13 := fiv fq h10
  have h15 := fiv fq h12
  rcases fq.fischer x2 x4 with h21 | h21
  ·
    rcases fq.fischer x3 x4 with h23 | h23
    ·
      let x5 := fq.op x0 x2; have h25 : fq.op x0 x2 = x5 := rfl
      have h27 := fsw fq h5 h25
      have h28 := fiv fq h25
      have h30 := fiv fq h27
      have h37 := fcr fq h21
      have h38 := fcl fq h10 h28 h37
      rcases fq.fischer x3 x5 with h40 | h40
      ·
        let x6 := fq.op x0 x3; have h42 : fq.op x0 x3 = x6 := rfl
        have h44 := fsw fq h6 h42
        have h45 := fiv fq h42
        have h47 := fiv fq h44
        have h54 := fcr fq h23
        have h55 := fcl fq h10 h45 h54
        have h58 := fcr fq h40
        have h59 := fcl fq h25 h45 h58
        let x7 := fq.op x1 x2; have h61 : fq.op x1 x2 = x7 := rfl
        have h63 := fsw fq h7 h61
        have h64 := fiv fq h61
        have h66 := fiv fq h63
        have h73 := fdf fq h12 h61 h25 h38
        have h75 := fiv fq h73
        have h82 := fdb fq h10 h25 h61 h75
        have h84 := fcp fq h61 h55 h59
        have h85 := fcr fq h84
        have h87 := fcl fq h42 h82 h85
        let x8 := fq.op x1 x3; have h89 : fq.op x1 x3 = x8 := rfl
        have h91 := fsw fq h8 h89
        have h92 := fiv fq h89
        have h94 := fiv fq h91
        have h101 := fdf fq h12 h89 h42 h55
        have h103 := fiv fq h101
        have h110 := fdb fq h10 h42 h89 h103
        have h113 := fcr fq h87
        have h114 := fcl fq h61 h92 h113
        let x9 := fq.op x2 x3; have h118 : fq.op x2 x3 = x9 := rfl
        have h120 := fsw fq h9 h118
        have h121 := fiv fq h118
        have h123 := fiv fq h120
        have h130 := fdf fq h27 h118 h42 h59
        have h132 := fiv fq h130
        have h139 := fdb fq h25 h42 h118 h132
        have h141 := fdb fq h38 h55 h132 h132
        let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
        have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
        have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
        have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
        have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
        have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
        have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
        have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
        have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
        have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
        have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · exact m2
          · exact m3
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h25 m5 (rc fq h42 m6 (rc fq h13 m1 (rc fq h28 m2 (rc fq h45 m3 (rc fq h82 m7 (rc fq h110 m8 (rc fq h139 m9 (rn fq xs _))))))))))
          · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h61 m7 (rc fq h89 m8 (rc fq h15 m0 (rc fq h38 m5 (rc fq h55 m6 (rc fq h64 m2 (rc fq h92 m3 (rc fq h141 m9 (rn fq xs _))))))))))
          · show Rows fq xs x2 xs; exact rc fq h27 m5 (rc fq h63 m7 (rc fq h2 m2 (rc fq h118 m9 (rc fq h21 m4 (rc fq h30 m0 (rc fq h59 m6 (rc fq h66 m1 (rc fq h114 m8 (rc fq h121 m3 (rn fq xs _))))))))))
          · show Rows fq xs x3 xs; exact rc fq h44 m6 (rc fq h91 m8 (rc fq h120 m9 (rc fq h3 m3 (rc fq h23 m4 (rc fq h40 m5 (rc fq h47 m0 (rc fq h87 m7 (rc fq h94 m1 (rc fq h123 m2 (rn fq xs _))))))))))
      ·
        let x6 := fq.op x0 x3; have h41 : fq.op x0 x3 = x6 := rfl
        have h43 := fsw fq h6 h41
        have h44 := fiv fq h41
        have h46 := fiv fq h43
        have h53 := fcr fq h23
        have h54 := fcl fq h10 h44 h53
        have h57 := h40.symm
        have h58 := fsl fq h25 h44 h57
        let x7 := fq.op x1 x2; have h59 : fq.op x1 x2 = x7 := rfl
        have h61 := fsw fq h7 h59
        have h62 := fiv fq h59
        have h64 := fiv fq h61
        have h71 := fdf fq h12 h59 h25 h38
        have h73 := fiv fq h71
        have h80 := fdb fq h10 h25 h59 h73
        have h82 := fsp fq h59 h54 h58
        have h83 := h82.symm
        have h84 := fsl fq h41 h80 h83
        let x8 := fq.op x1 x3; have h85 : fq.op x1 x3 = x8 := rfl
        have h87 := fsw fq h8 h85
        have h88 := fiv fq h85
        have h90 := fiv fq h87
        have h97 := fdf fq h12 h85 h41 h54
        have h99 := fiv fq h97
        have h106 := fdb fq h10 h41 h85 h99
        have h109 := h84.symm
        have h110 := fsl fq h59 h88 h109
        have h111 := fsp fq h25 h106 h110
        let x9 := fq.op x2 x3; have h112 : fq.op x2 x3 = x9 := rfl
        have h114 := fsw fq h9 h112
        have h115 := fiv fq h112
        have h117 := fiv fq h114
        have h129 := fcp fq h112 h21 h23
        have h130 := fcr fq h129
        let x10 := fq.op x0 x9; have h134 : fq.op x0 x9 = x10 := rfl
        have h137 := fiv fq h134
        have h146 := fcl fq h10 h137 h130
        let x11 := fq.op x1 x9; have h162 : fq.op x1 x9 = x11 := rfl
        have h165 := fiv fq h162
        have h174 := fdf fq h12 h162 h134 h146
        have h176 := fiv fq h174
        have h183 := fdb fq h10 h134 h162 h176
        let x12 := fq.op x2 x6; have h199 : fq.op x2 x6 = x12 := rfl
        have h201 := fsw fq h58 h199
        have h202 := fiv fq h199
        have h210 := fdf fq h27 h112 h41 h199
        have h221 := fcp fq h61 h199 h54
        have h228 := fdb fq h43 h117 h134 h201
        have h230 := fiv fq h228
        have h237 := fcp fq h87 h228 h146
        let x13 := fq.op x0 x12; have h241 : fq.op x0 x12 = x13 := rfl
        have h244 := fiv fq h241
        have h254 := fdf fq h25 h44 h199 h241
        have h255 := fsr fq h40 h254
        have h256 := fiv fq h255
        have h265 := fdf fq h41 h137 h228 h241
        have h275 := fdf fq h28 h134 h210 h241
        have h277 := fiv fq h275
        have h284 := fcp fq h80 h241 h221
        have h286 := fcp fq h106 h241 h237
        let x14 := fq.op x1 x12; have h290 : fq.op x1 x12 = x14 := rfl
        have h293 := fiv fq h290
        have h303 := fdf fq h59 h54 h199 h290
        have h304 := fsr fq h83 h303
        have h313 := fcl fq h59 h293 h221
        have h325 := fcl fq h85 h293 h237
        have h327 := fdf fq h38 h162 h210 h290
        let x15 := fq.op x0 x14; have h340 : fq.op x0 x14 = x15 := rfl
        have h343 := fiv fq h340
        have h368 := fdf fq h28 h183 h327 h340
        have h370 := fiv fq h368
        have h377 := fdf fq h44 h80 h304 h340
        have h379 := fiv fq h377
        let x16 := fq.op x1 x13; have h399 : fq.op x1 x13 = x16 := rfl
        have h402 := fiv fq h399
        have h410 := fdf fq h12 h290 h241 h399
        have h431 := fcl fq h59 h402 h284
        have h433 := fdf fq h85 h38 h255 h399
        have h434 := fsr fq h111 h433
        have h443 := fcl fq h85 h402 h286
        have h445 := fdf fq h54 h162 h265 h399
        let x17 := fq.op x0 x16; have h468 : fq.op x0 x16 = x17 := rfl
        have h471 := fiv fq h468
        have h496 := fdf fq h13 h340 h410 h468
        have h498 := fiv fq h496
        have h505 := fdf fq h28 h106 h434 h468
        have h507 := fiv fq h505
        have h514 := fdf fq h44 h183 h445 h468
        have h516 := fiv fq h514
        let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
        have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
        have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
        have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
        have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
        have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
        have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
        have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
        have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
        have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
        have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
        have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
        have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
        have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
        have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
        have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
        have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
        have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
        have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · exact m2
          · exact m3
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h25 m5 (rc fq h41 m6 (rc fq h13 m1 (rc fq h28 m2 (rc fq h44 m3 (rc fq h80 m7 (rc fq h106 m8 (rc fq h134 m10 (rc fq h137 m9 (rc fq h183 m11 (rc fq h241 m13 (rc fq h244 m12 (rc fq h340 m15 (rc fq h343 m14 (rc fq h468 m17 (rc fq h471 m16 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h59 m7 (rc fq h85 m8 (rc fq h15 m0 (rc fq h38 m5 (rc fq h54 m6 (rc fq h62 m2 (rc fq h88 m3 (rc fq h162 m11 (rc fq h146 m10 (rc fq h165 m9 (rc fq h290 m14 (rc fq h399 m16 (rc fq h293 m12 (rc fq h496 m17 (rc fq h402 m13 (rc fq h498 m15 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x2 xs; exact rc fq h27 m5 (rc fq h61 m7 (rc fq h2 m2 (rc fq h112 m9 (rc fq h21 m4 (rc fq h30 m0 (rc fq h199 m12 (rc fq h64 m1 (rc fq h505 m17 (rc fq h115 m3 (rc fq h275 m13 (rc fq h368 m15 (rc fq h202 m6 (rc fq h277 m10 (rc fq h313 m14 (rc fq h370 m11 (rc fq h431 m16 (rc fq h507 m8 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x3 xs; exact rc fq h43 m6 (rc fq h87 m8 (rc fq h114 m9 (rc fq h3 m3 (rc fq h23 m4 (rc fq h255 m13 (rc fq h46 m0 (rc fq h377 m15 (rc fq h90 m1 (rc fq h117 m2 (rc fq h228 m12 (rc fq h514 m17 (rc fq h230 m10 (rc fq h256 m5 (rc fq h325 m14 (rc fq h379 m7 (rc fq h443 m16 (rc fq h516 m11 (rn fq xs _))))))))))))))))))
    ·
      let x5 := fq.op x0 x2; have h24 : fq.op x0 x2 = x5 := rfl
      have h26 := fsw fq h5 h24
      have h27 := fiv fq h24
      have h29 := fiv fq h26
      have h36 := fcr fq h21
      have h37 := fcl fq h10 h27 h36
      rcases fq.fischer x3 x5 with h39 | h39
      ·
        let x6 := fq.op x0 x3; have h41 : fq.op x0 x3 = x6 := rfl
        have h43 := fsw fq h6 h41
        have h44 := fiv fq h41
        have h46 := fiv fq h43
        have h53 := h23.symm
        have h54 := fsl fq h10 h44 h53
        have h56 := fcr fq h39
        have h57 := fcl fq h24 h44 h56
        let x7 := fq.op x1 x2; have h59 : fq.op x1 x2 = x7 := rfl
        have h61 := fsw fq h7 h59
        have h62 := fiv fq h59
        have h64 := fiv fq h61
        have h71 := fdf fq h12 h59 h24 h37
        have h73 := fiv fq h71
        have h80 := fdb fq h10 h24 h59 h73
        have h82 := fsp fq h61 h57 h54
        have h83 := h82.symm
        have h84 := fsl fq h41 h80 h83
        let x8 := fq.op x1 x3; have h85 : fq.op x1 x3 = x8 := rfl
        have h87 := fsw fq h8 h85
        have h88 := fiv fq h85
        have h90 := fiv fq h87
        have h102 := fcp fq h85 h37 h39
        have h103 := fcr fq h102
        let x9 := fq.op x0 x8; have h106 : fq.op x0 x8 = x9 := rfl
        have h109 := fiv fq h106
        have h129 := fcl fq h24 h109 h103
        let x10 := fq.op x1 x6; have h133 : fq.op x1 x6 = x10 := rfl
        have h135 := fsw fq h54 h133
        have h136 := fiv fq h133
        have h144 := fdf fq h12 h85 h41 h133
        have h162 := fdb fq h43 h90 h106 h135
        have h164 := fiv fq h162
        let x11 := fq.op x0 x10; have h171 : fq.op x0 x10 = x11 := rfl
        have h174 := fiv fq h171
        have h182 := fdf fq h10 h44 h133 h171
        have h183 := fsr fq h23 h182
        have h184 := fiv fq h183
        have h195 := fdf fq h41 h109 h162 h171
        have h205 := fdf fq h13 h106 h144 h171
        have h207 := fiv fq h205
        let x12 := fq.op x2 x3; have h216 : fq.op x2 x3 = x12 := rfl
        have h218 := fsw fq h9 h216
        have h219 := fiv fq h216
        have h221 := fiv fq h218
        have h228 := fdf fq h26 h216 h41 h57
        have h230 := fiv fq h228
        have h237 := fdb fq h24 h41 h216 h230
        have h246 := fcp fq h218 h183 h21
        have h247 := fcr fq h246
        have h249 := fcl fq h171 h237 h247
        let x13 := fq.op x1 x12; have h251 : fq.op x1 x12 = x13 := rfl
        have h254 := fiv fq h251
        have h262 := fcp fq h12 h251 h237
        have h277 := fdf fq h37 h133 h230 h251
        have h287 := fcl fq h133 h254 h249
        have h290 := fcl fq h205 h254 h247
        let x14 := fq.op x0 x13; have h292 : fq.op x0 x13 = x14 := rfl
        have h295 := fiv fq h292
        have h313 := fcl fq h10 h295 h262
        have h318 := fcl fq h41 h295 h287
        have h320 := fdf fq h27 h171 h277 h292
        have h322 := fiv fq h320
        have h339 := fcl fq h106 h295 h290
        let x15 := fq.op x2 x8; have h342 : fq.op x2 x8 = x15 := rfl
        have h345 := fiv fq h342
        have h354 := fdf fq h26 h342 h106 h129
        have h356 := fiv fq h354
        have h363 := fdb fq h24 h106 h342 h356
        have h365 := fdf fq h61 h216 h85 h342
        have h380 := fdf fq h57 h342 h195 h320
        have h382 := fiv fq h380
        have h389 := fdf fq h44 h295 h382 h363
        have h391 := fiv fq h389
        have h398 := fcp fq h342 h322 h339
        have h399 := fcr fq h398
        have h401 := fcl fq h171 h363 h399
        let x16 := fq.op x1 x15; have h403 : fq.op x1 x15 = x16 := rfl
        have h406 := fiv fq h403
        have h414 := fcp fq h12 h403 h363
        have h417 := fdf fq h59 h88 h342 h403
        have h418 := fsr fq h84 h417
        have h419 := fiv fq h418
        have h438 := fdf fq h37 h205 h356 h403
        have h458 := fcl fq h133 h406 h401
        have h460 := fdf fq h62 h251 h365 h403
        have h462 := fiv fq h460
        let x17 := fq.op x0 x16; have h471 : fq.op x0 x16 = x17 := rfl
        have h474 := fiv fq h471
        have h492 := fcl fq h10 h474 h414
        have h515 := fcl fq h41 h474 h458
        have h517 := fdf fq h27 h174 h438 h471
        have h519 := fiv fq h517
        let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
        have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
        have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
        have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
        have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
        have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
        have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
        have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
        have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
        have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
        have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
        have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
        have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
        have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
        have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
        have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
        have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
        have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
        have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · exact m2
          · exact m3
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h24 m5 (rc fq h41 m6 (rc fq h13 m1 (rc fq h27 m2 (rc fq h44 m3 (rc fq h80 m7 (rc fq h106 m9 (rc fq h109 m8 (rc fq h171 m11 (rc fq h174 m10 (rc fq h237 m12 (rc fq h292 m14 (rc fq h295 m13 (rc fq h363 m15 (rc fq h471 m17 (rc fq h474 m16 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h59 m7 (rc fq h85 m8 (rc fq h15 m0 (rc fq h37 m5 (rc fq h133 m10 (rc fq h62 m2 (rc fq h88 m3 (rc fq h205 m11 (rc fq h136 m6 (rc fq h207 m9 (rc fq h251 m13 (rc fq h254 m12 (rc fq h313 m14 (rc fq h403 m16 (rc fq h406 m15 (rc fq h492 m17 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h61 m7 (rc fq h2 m2 (rc fq h216 m12 (rc fq h21 m4 (rc fq h29 m0 (rc fq h57 m6 (rc fq h64 m1 (rc fq h342 m15 (rc fq h129 m9 (rc fq h517 m17 (rc fq h320 m14 (rc fq h219 m3 (rc fq h460 m16 (rc fq h322 m11 (rc fq h345 m8 (rc fq h462 m13 (rc fq h519 m10 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x3 xs; exact rc fq h43 m6 (rc fq h87 m8 (rc fq h218 m12 (rc fq h3 m3 (rc fq h183 m11 (rc fq h39 m5 (rc fq h46 m0 (rc fq h418 m16 (rc fq h90 m1 (rc fq h162 m10 (rc fq h164 m9 (rc fq h184 m4 (rc fq h221 m2 (rc fq h389 m15 (rc fq h318 m14 (rc fq h391 m13 (rc fq h419 m7 (rc fq h515 m17 (rn fq xs _))))))))))))))))))
      ·
        let x6 := fq.op x0 x3; have h40 : fq.op x0 x3 = x6 := rfl
        have h42 := fsw fq h6 h40
        have h43 := fiv fq h40
        have h45 := fiv fq h42
        have h52 := h23.symm
        have h53 := fsl fq h10 h43 h52
        have h55 := h39.symm
        have h56 := fsl fq h24 h43 h55
        let x7 := fq.op x1 x2; have h57 : fq.op x1 x2 = x7 := rfl
        have h59 := fsw fq h7 h57
        have h60 := fiv fq h57
        have h62 := fiv fq h59
        have h69 := fdf fq h12 h57 h24 h37
        have h71 := fiv fq h69
        have h78 := fdb fq h10 h24 h57 h71
        rcases fq.fischer x3 x7 with h80 | h80
        ·
          have h82 := fcp fq h40 h78 h80
          let x8 := fq.op x1 x3; have h84 : fq.op x1 x3 = x8 := rfl
          have h86 := fsw fq h8 h84
          have h87 := fiv fq h84
          have h89 := fiv fq h86
          have h99 := fcr fq h80
          have h100 := fcl fq h57 h87 h99
          have h102 := fsp fq h84 h37 h39
          have h103 := h102.symm
          have h104 := fsp fq h42 h86 h4
          let x9 := fq.op x0 x8; have h105 : fq.op x0 x8 = x9 := rfl
          have h108 := fiv fq h105
          let x10 := fq.op x1 x6; have h132 : fq.op x1 x6 = x10 := rfl
          have h134 := fsw fq h53 h132
          have h135 := fiv fq h132
          have h143 := fdf fq h12 h84 h40 h132
          have h155 := fcr fq h82
          have h156 := fcl fq h57 h135 h155
          have h158 := h104.symm
          have h159 := fsl fq h84 h135 h158
          have h161 := fdb fq h42 h89 h105 h134
          have h163 := fiv fq h161
          let x11 := fq.op x0 x10; have h170 : fq.op x0 x10 = x11 := rfl
          have h173 := fiv fq h170
          have h181 := fdf fq h10 h43 h132 h170
          have h182 := fsr fq h23 h181
          have h183 := fiv fq h182
          have h195 := fdf fq h40 h108 h161 h170
          have h205 := fdf fq h13 h105 h143 h170
          have h207 := fiv fq h205
          let x12 := fq.op x2 x3; have h215 : fq.op x2 x3 = x12 := rfl
          have h217 := fsw fq h9 h215
          have h218 := fiv fq h215
          have h220 := fiv fq h217
          have h230 := fdf fq h59 h215 h84 h100
          have h232 := fiv fq h230
          have h239 := fdb fq h57 h84 h215 h232
          have h242 := fsp fq h215 h156 h159
          have h243 := h242.symm
          have h244 := fsl fq h132 h239 h243
          have h245 := fcp fq h217 h182 h21
          have h246 := fcr fq h245
          have h248 := fcl fq h205 h239 h246
          let x13 := fq.op x0 x12; have h250 : fq.op x0 x12 = x13 := rfl
          have h253 := fiv fq h250
          have h264 := fdf fq h24 h40 h215 h250
          have h286 := fcl fq h105 h253 h248
          let x14 := fq.op x1 x13; have h291 : fq.op x1 x13 = x14 := rfl
          have h294 := fiv fq h291
          have h302 := fdf fq h12 h239 h250 h291
          have h312 := fdb fq h10 h253 h291 h302
          have h319 := fcl fq h84 h294 h286
          have h321 := fcp fq h40 h312 h319
          have h323 := fdf fq h37 h132 h264 h291
          have h332 := fdf fq h27 h170 h323 h312
          have h334 := fiv fq h332
          let x15 := fq.op x2 x6; have h341 : fq.op x2 x6 = x15 := rfl
          have h344 := fiv fq h341
          have h352 := fdf fq h26 h215 h40 h341
          have h362 := fdb fq h37 h239 h352 h352
          have h376 := h244.symm
          have h377 := fsl fq h215 h344 h376
          have h378 := fsp fq h84 h362 h377
          have h379 := fdf fq h341 h100 h195 h332
          have h380 := fsr fq h378 h379
          have h381 := fiv fq h380
          have h388 := fdf fq h87 h294 h381 h362
          have h390 := fiv fq h388
          have h397 := fcp fq h341 h334 h321
          have h398 := fcr fq h397
          have h400 := fcl fq h205 h362 h398
          let x16 := fq.op x0 x15; have h402 : fq.op x0 x15 = x16 := rfl
          have h405 := fiv fq h402
          have h416 := fdf fq h24 h43 h341 h402
          have h417 := fsr fq h39 h416
          have h418 := fiv fq h417
          have h437 := fdf fq h27 h250 h352 h402
          have h439 := fiv fq h437
          have h466 := fcl fq h105 h405 h400
          let x17 := fq.op x1 x16; have h470 : fq.op x1 x16 = x17 := rfl
          have h473 := fiv fq h470
          have h481 := fdf fq h12 h362 h402 h470
          have h491 := fdb fq h10 h405 h470 h481
          have h505 := fdf fq h84 h37 h417 h470
          have h506 := fsr fq h103 h505
          have h514 := fdf fq h27 h105 h506 h491
          have h516 := fiv fq h514
          have h523 := fcl fq h84 h473 h466
          let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
          have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
          have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
          have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
          have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
          have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
          have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
          have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
          have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
          have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
          have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
          have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
          have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
          have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · exact m1
            · exact m2
            · exact m3
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h24 m5 (rc fq h40 m6 (rc fq h13 m1 (rc fq h27 m2 (rc fq h43 m3 (rc fq h78 m7 (rc fq h105 m9 (rc fq h108 m8 (rc fq h170 m11 (rc fq h173 m10 (rc fq h250 m13 (rc fq h253 m12 (rc fq h312 m14 (rc fq h402 m16 (rc fq h405 m15 (rc fq h491 m17 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h57 m7 (rc fq h84 m8 (rc fq h15 m0 (rc fq h37 m5 (rc fq h132 m10 (rc fq h60 m2 (rc fq h87 m3 (rc fq h205 m11 (rc fq h135 m6 (rc fq h207 m9 (rc fq h239 m12 (rc fq h291 m14 (rc fq h294 m13 (rc fq h362 m15 (rc fq h470 m17 (rc fq h473 m16 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h215 m12 (rc fq h21 m4 (rc fq h29 m0 (rc fq h341 m15 (rc fq h62 m1 (rc fq h100 m8 (rc fq h514 m17 (rc fq h156 m10 (rc fq h332 m14 (rc fq h218 m3 (rc fq h437 m16 (rc fq h334 m11 (rc fq h344 m6 (rc fq h439 m13 (rc fq h516 m9 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x3 xs; exact rc fq h42 m6 (rc fq h86 m8 (rc fq h217 m12 (rc fq h3 m3 (rc fq h182 m11 (rc fq h417 m16 (rc fq h45 m0 (rc fq h80 m7 (rc fq h89 m1 (rc fq h161 m10 (rc fq h163 m9 (rc fq h183 m4 (rc fq h220 m2 (rc fq h388 m15 (rc fq h319 m14 (rc fq h390 m13 (rc fq h418 m5 (rc fq h523 m17 (rn fq xs _))))))))))))))))))
        ·
          have h81 := fsp fq h40 h78 h80
          let x8 := fq.op x1 x3; have h82 : fq.op x1 x3 = x8 := rfl
          have h84 := fsw fq h8 h82
          have h85 := fiv fq h82
          have h87 := fiv fq h84
          have h97 := h80.symm
          have h98 := fsl fq h57 h85 h97
          have h99 := fsp fq h82 h37 h39
          have h100 := h99.symm
          let x9 := fq.op x0 x8; have h102 : fq.op x0 x8 = x9 := rfl
          have h105 := fiv fq h102
          have h125 := fsl fq h24 h105 h100
          let x10 := fq.op x1 x6; have h128 : fq.op x1 x6 = x10 := rfl
          have h130 := fsw fq h53 h128
          have h131 := fiv fq h128
          have h139 := fdf fq h12 h82 h40 h128
          have h151 := h81.symm
          have h152 := fsl fq h57 h131 h151
          have h156 := fdb fq h42 h87 h102 h130
          have h158 := fiv fq h156
          let x11 := fq.op x0 x10; have h165 : fq.op x0 x10 = x11 := rfl
          have h168 := fiv fq h165
          have h176 := fdf fq h10 h43 h128 h165
          have h177 := fsr fq h23 h176
          have h178 := fiv fq h177
          have h199 := fdf fq h13 h102 h139 h165
          have h201 := fiv fq h199
          let x12 := fq.op x2 x3; have h209 : fq.op x2 x3 = x12 := rfl
          have h211 := fsw fq h9 h209
          have h212 := fiv fq h209
          have h214 := fiv fq h211
          have h220 := fsp fq h26 h209 h6
          have h224 := h80.symm
          have h225 := fsl fq h59 h212 h224
          have h226 := fsp fq h209 h21 h23
          have h227 := h226.symm
          have h230 := fcp fq h211 h177 h21
          have h231 := fcr fq h230
          have h233 := fsp fq h211 h156 h125
          have h234 := h233.symm
          have h235 := fsp fq h211 h158 h152
          have h236 := h235.symm
          let x13 := fq.op x0 x12; have h237 : fq.op x0 x12 = x13 := rfl
          have h240 := fiv fq h237
          have h249 := fsl fq h10 h240 h227
          have h250 := fdf fq h24 h40 h209 h237
          have h264 := fsl fq h102 h240 h236
          have h265 := fsp fq h165 h237 h234
          have h266 := fcl fq h165 h240 h231
          let x14 := fq.op x1 x12; have h268 : fq.op x1 x12 = x14 := rfl
          have h270 := fsw fq h225 h268
          have h271 := fiv fq h268
          have h297 := fcl fq h199 h271 h231
          let x15 := fq.op x0 x14; have h300 : fq.op x0 x14 = x15 := rfl
          have h303 := fiv fq h300
          have h311 := fdf fq h10 h237 h268 h300
          let x16 := fq.op x1 x13; have h341 : fq.op x1 x13 = x16 := rfl
          have h344 := fiv fq h341
          have h352 := fdf fq h12 h268 h237 h341
          have h366 := fsl fq h82 h344 h264
          have h367 := fdf fq h37 h128 h250 h341
          have h377 := fcl fq h128 h344 h266
          have h380 := fsl fq h199 h344 h265
          let x17 := fq.op x0 x16; have h391 : fq.op x0 x16 = x17 := rfl
          have h394 := fiv fq h391
          have h415 := fsp fq h40 h391 h366
          have h416 := fcl fq h40 h394 h377
          have h418 := fdf fq h13 h300 h352 h391
          have h420 := fiv fq h418
          have h427 := fdf fq h27 h165 h367 h391
          have h429 := fiv fq h427
          have h438 := fsl fq h102 h394 h380
          let x18 := fq.op x2 x6; have h450 : fq.op x2 x6 = x18 := rfl
          have h452 := fsw fq h56 h450
          have h453 := fiv fq h450
          have h461 := fdf fq h26 h209 h40 h450
          have h462 := fsw fq h220 h461
          have h482 := fdb fq h42 h214 h237 h452
          have h484 := fiv fq h482
          have h491 := fsp fq h84 h482 h249
          have h493 := fcl fq h156 h484 h266
          have h497 := fcp fq h270 h462 h37
          let x19 := fq.op x0 x18; have h499 : fq.op x0 x18 = x19 := rfl
          have h502 := fiv fq h499
          have h512 := fdf fq h24 h43 h450 h499
          have h513 := fsr fq h39 h512
          have h514 := fiv fq h513
          have h523 := fdf fq h40 h240 h482 h499
          have h533 := fdf fq h27 h237 h461 h499
          have h535 := fiv fq h533
          have h544 := fcl fq h102 h502 h493
          have h548 := fcp fq h300 h499 h497
          let x20 := fq.op x1 x18; have h553 : fq.op x1 x18 = x20 := rfl
          have h556 := fiv fq h553
          have h588 := fdf fq h37 h268 h461 h553
          let x21 := fq.op x0 x20; have h608 : fq.op x0 x20 = x21 := rfl
          have h611 := fiv fq h608
          have h634 := fdf fq h27 h300 h588 h608
          have h636 := fiv fq h634
          let x22 := fq.op x1 x19; have h672 : fq.op x1 x19 = x22 := rfl
          have h675 := fiv fq h672
          have h683 := fdf fq h12 h553 h499 h672
          have h705 := fdf fq h82 h37 h513 h672
          have h706 := fsr fq h100 h705
          have h715 := fcl fq h82 h675 h544
          have h717 := fdf fq h128 h268 h523 h672
          let x23 := fq.op x0 x22; have h745 : fq.op x0 x22 = x23 := rfl
          have h748 := fiv fq h745
          have h772 := fdf fq h13 h608 h683 h745
          have h774 := fiv fq h772
          have h781 := fdf fq h27 h102 h706 h745
          have h783 := fiv fq h781
          let x24 := fq.op x2 x8; have h827 : fq.op x2 x8 = x24 := rfl
          have h829 := fsw fq h98 h827
          have h830 := fiv fq h827
          have h839 := fdf fq h26 h827 h102 h781
          have h841 := fiv fq h839
          have h849 := fdf fq h59 h209 h82 h827
          have h878 := fsp fq h827 h429 h438
          have h879 := h878.symm
          have h887 := fdb fq h84 h214 h268 h829
          have h889 := fiv fq h887
          have h896 := fcp fq h156 h887 h297
          have h898 := fdf fq h158 h887 h717 h715
          have h900 := fiv fq h898
          let x25 := fq.op x0 x24; have h909 : fq.op x0 x24 = x25 := rfl
          have h912 := fiv fq h909
          have h922 := fdf fq h24 h102 h827 h909
          have h944 := fdf fq h27 h748 h841 h909
          have h946 := fiv fq h944
          have h953 := fdf fq h78 h237 h849 h909
          have h964 := fdf fq h105 h745 h900 h909
          let x26 := fq.op x1 x24; have h994 : fq.op x1 x24 = x26 := rfl
          have h997 := fiv fq h994
          have h1007 := fdf fq h57 h85 h827 h994
          have h1008 := fsr fq h80 h1007
          have h1009 := fiv fq h1008
          have h1028 := fdf fq h37 h774 h841 h994
          have h1039 := fcl fq h128 h997 h896
          have h1041 := fdf fq h60 h268 h849 h994
          have h1043 := fiv fq h1041
          let x27 := fq.op x0 x26; have h1081 : fq.op x0 x26 = x27 := rfl
          have h1084 := fiv fq h1081
          have h1124 := fcl fq h40 h1084 h1039
          have h1126 := fdf fq h27 h611 h1028 h1081
          have h1128 := fiv fq h1126
          let x28 := fq.op x1 x25; have h1176 : fq.op x1 x25 = x28 := rfl
          have h1179 := fiv fq h1176
          have h1187 := fdf fq h12 h994 h909 h1176
          have h1211 := fdf fq h37 h199 h922 h1176
          have h1232 := fdf fq h60 h341 h953 h1176
          have h1234 := fiv fq h1232
          have h1241 := fdf fq h85 h774 h964 h1176
          have h1243 := fiv fq h1241
          let x29 := fq.op x0 x28; have h1281 : fq.op x0 x28 = x29 := rfl
          have h1284 := fiv fq h1281
          have h1325 := fdf fq h13 h1081 h1187 h1281
          have h1327 := fiv fq h1325
          have h1334 := fdf fq h27 h168 h1211 h1281
          have h1336 := fiv fq h1334
          let x30 := fq.op x3 x15; have h1394 : fq.op x3 x15 = x30 := rfl
          have h1397 := fiv fq h1394
          have h1405 := fdf fq h42 h887 h300 h1394
          have h1417 := fdf fq h84 h1394 h418 h416
          have h1419 := fiv fq h1417
          have h1426 := fdb fq h82 h418 h1394 h1419
          have h1461 := fdf fq h177 h482 h311 h1394
          have h1472 := fdf fq h201 h553 h1461 h1426
          have h1501 := fcr fq h548
          have h1502 := fcl fq h513 h1397 h1501
          let x31 := fq.op x0 x30; have h1524 : fq.op x0 x30 = x31 := rfl
          have h1527 := fiv fq h1524
          have h1539 := fcl fq h24 h1527 h1502
          have h1552 := fdf fq h43 h909 h1405 h1524
          have h1554 := fiv fq h1552
          have h1573 := fdf fq h105 h608 h1472 h1524
          let x32 := fq.op x1 x31; have h1662 : fq.op x1 x31 = x32 := rfl
          have h1665 := fiv fq h1662
          have h1673 := fdf fq h12 h1426 h1524 h1662
          have h1683 := fdb fq h10 h1527 h1662 h1673
          have h1731 := fdf fq h85 h772 h1573 h1662
          have h1733 := fiv fq h1731
          let x33 := fq.op x2 x30; have h1809 : fq.op x2 x30 = x33 := rfl
          have h1812 := fiv fq h1809
          have h1821 := fdf fq h26 h1809 h1524 h1539
          have h1823 := fiv fq h1821
          have h1830 := fdb fq h24 h1524 h1809 h1823
          have h1832 := fcp fq h59 h1809 h1426
          have h1858 := fdf fq h450 h830 h1405 h1809
          have h1859 := fsr fq h491 h1858
          have h1878 := fdf fq h827 h429 h1419 h1809
          have h1879 := fsr fq h879 h1878
          have h1889 := fdf fq h168 h909 h1879 h1830
          have h1938 := fdf fq h427 h453 h1461 h1809
          have h1939 := fsr fq h415 h1938
          have h1947 := fdf fq h43 h394 h1939 h1830
          have h1949 := fiv fq h1947
          let x34 := fq.op x1 x33; have h1959 : fq.op x1 x33 = x34 := rfl
          have h1962 := fiv fq h1959
          have h1970 := fcp fq h12 h1959 h1830
          have h1983 := fcl fq h57 h1962 h1832
          have h1996 := fdf fq h37 h1662 h1823 h1959
          have h2017 := fdf fq h85 h553 h1859 h1959
          have h2019 := fiv fq h2017
          have h2037 := fdf fq h131 h1176 h1889 h1959
          let x35 := fq.op x0 x34; have h2117 : fq.op x0 x34 = x35 := rfl
          have h2120 := fiv fq h2117
          have h2138 := fcl fq h10 h2120 h1970
          have h2154 := fdf fq h27 h1683 h1996 h2117
          have h2156 := fiv fq h2154
          have h2163 := fdf fq h43 h1281 h2037 h2117
          have h2165 := fiv fq h2163
          let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
          have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
          have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
          have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
          have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
          have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
          have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
          have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
          have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
          have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
          have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
          have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
          have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
          have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
          have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
          have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
          have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
          have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
          have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
          have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
          have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
          have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
          have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
          have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
          have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
          have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
          have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
          have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
          have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
          have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
          have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
          have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · exact m1
            · exact m2
            · exact m3
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h24 m5 (rc fq h40 m6 (rc fq h13 m1 (rc fq h27 m2 (rc fq h43 m3 (rc fq h78 m7 (rc fq h102 m9 (rc fq h105 m8 (rc fq h165 m11 (rc fq h168 m10 (rc fq h237 m13 (rc fq h240 m12 (rc fq h300 m15 (rc fq h303 m14 (rc fq h391 m17 (rc fq h394 m16 (rc fq h499 m19 (rc fq h502 m18 (rc fq h608 m21 (rc fq h611 m20 (rc fq h745 m23 (rc fq h748 m22 (rc fq h909 m25 (rc fq h912 m24 (rc fq h1081 m27 (rc fq h1084 m26 (rc fq h1281 m29 (rc fq h1284 m28 (rc fq h1524 m31 (rc fq h1527 m30 (rc fq h1683 m32 (rc fq h1830 m33 (rc fq h2117 m35 (rc fq h2120 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
            · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h57 m7 (rc fq h82 m8 (rc fq h15 m0 (rc fq h37 m5 (rc fq h128 m10 (rc fq h60 m2 (rc fq h85 m3 (rc fq h199 m11 (rc fq h131 m6 (rc fq h201 m9 (rc fq h268 m14 (rc fq h341 m16 (rc fq h271 m12 (rc fq h418 m17 (rc fq h344 m13 (rc fq h420 m15 (rc fq h553 m20 (rc fq h672 m22 (rc fq h556 m18 (rc fq h772 m23 (rc fq h675 m19 (rc fq h774 m21 (rc fq h994 m26 (rc fq h1176 m28 (rc fq h997 m24 (rc fq h1325 m29 (rc fq h1179 m25 (rc fq h1327 m27 (rc fq h1426 m30 (rc fq h1662 m32 (rc fq h1665 m31 (rc fq h1959 m34 (rc fq h1962 m33 (rc fq h2138 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h209 m12 (rc fq h21 m4 (rc fq h29 m0 (rc fq h450 m18 (rc fq h62 m1 (rc fq h827 m24 (rc fq h781 m23 (rc fq h1334 m29 (rc fq h427 m17 (rc fq h212 m3 (rc fq h533 m19 (rc fq h1041 m26 (rc fq h634 m21 (rc fq h1232 m28 (rc fq h429 m11 (rc fq h453 m6 (rc fq h535 m13 (rc fq h1126 m27 (rc fq h636 m15 (rc fq h944 m25 (rc fq h783 m9 (rc fq h830 m8 (rc fq h946 m22 (rc fq h1043 m14 (rc fq h1128 m20 (rc fq h1234 m16 (rc fq h1336 m10 (rc fq h1809 m33 (rc fq h1539 m31 (rc fq h2154 m35 (rc fq h1812 m30 (rc fq h1983 m34 (rc fq h2156 m32 (rn fq xs _))))))))))))))))))))))))))))))))))))
            · show Rows fq xs x3 xs; exact rc fq h42 m6 (rc fq h84 m8 (rc fq h211 m12 (rc fq h3 m3 (rc fq h177 m11 (rc fq h513 m19 (rc fq h45 m0 (rc fq h1008 m26 (rc fq h87 m1 (rc fq h156 m10 (rc fq h158 m9 (rc fq h178 m4 (rc fq h214 m2 (rc fq h482 m18 (rc fq h887 m24 (rc fq h1394 m30 (rc fq h1947 m33 (rc fq h416 m17 (rc fq h484 m13 (rc fq h514 m5 (rc fq h2017 m34 (rc fq h1241 m28 (rc fq h715 m22 (rc fq h1731 m32 (rc fq h889 m14 (rc fq h1552 m31 (rc fq h1009 m7 (rc fq h1124 m27 (rc fq h1243 m21 (rc fq h2163 m35 (rc fq h1397 m15 (rc fq h1554 m25 (rc fq h1733 m23 (rc fq h1949 m16 (rc fq h2019 m20 (rc fq h2165 m29 (rn fq xs _))))))))))))))))))))))))))))))))))))
  ·
    rcases fq.fischer x3 x4 with h22 | h22
    ·
      let x5 := fq.op x0 x2; have h24 : fq.op x0 x2 = x5 := rfl
      have h26 := fsw fq h5 h24
      have h27 := fiv fq h24
      have h29 := fiv fq h26
      have h36 := h21.symm
      have h37 := fsl fq h10 h27 h36
      rcases fq.fischer x3 x5 with h38 | h38
      ·
        let x6 := fq.op x0 x3; have h40 : fq.op x0 x3 = x6 := rfl
        have h42 := fsw fq h6 h40
        have h43 := fiv fq h40
        have h44 := fst fq h6 h40
        have h45 := fiv fq h42
        have h52 := fcr fq h22
        have h53 := fcl fq h10 h43 h52
        have h55 := fsp fq h24 h40 h9
        have h56 := fcr fq h38
        have h57 := fcl fq h24 h43 h56
        let x7 := fq.op x1 x2; have h59 : fq.op x1 x2 = x7 := rfl
        have h61 := fsw fq h7 h59
        have h62 := fiv fq h59
        have h64 := fiv fq h61
        have h71 := h21.symm
        have h72 := fsl fq h12 h62 h71
        have h73 := fcp fq h59 h53 h57
        have h74 := fcr fq h73
        have h77 := fsp fq h44 h74 h72
        let x8 := fq.op x0 x7; have h78 : fq.op x0 x7 = x8 := rfl
        have h81 := fiv fq h78
        have h102 := fcl fq h40 h81 h74
        let x9 := fq.op x1 x3; have h104 : fq.op x1 x3 = x9 := rfl
        have h106 := fsw fq h8 h104
        have h107 := fiv fq h104
        have h109 := fiv fq h106
        have h116 := fdf fq h12 h104 h40 h53
        have h118 := fiv fq h116
        have h125 := fdb fq h10 h40 h104 h118
        have h129 := h77.symm
        have h130 := fsl fq h59 h107 h129
        have h131 := fsp fq h24 h125 h130
        let x10 := fq.op x1 x5; have h132 : fq.op x1 x5 = x10 := rfl
        have h134 := fsw fq h37 h132
        have h135 := fiv fq h132
        have h143 := fdf fq h12 h59 h24 h132
        have h156 := fcp fq h104 h132 h38
        have h158 := h131.symm
        have h159 := fsl fq h104 h135 h158
        have h160 := fsp fq h132 h53 h55
        have h161 := h160.symm
        have h162 := fdb fq h26 h64 h78 h134
        have h164 := fiv fq h162
        let x11 := fq.op x0 x10; have h171 : fq.op x0 x10 = x11 := rfl
        have h174 := fiv fq h171
        have h182 := fdf fq h10 h27 h132 h171
        have h183 := fsr fq h21 h182
        have h184 := fiv fq h183
        have h203 := fsp fq h40 h171 h159
        have h205 := fdf fq h13 h78 h143 h171
        have h207 := fiv fq h205
        have h214 := fcp fq h125 h171 h156
        let x12 := fq.op x2 x3; have h216 : fq.op x2 x3 = x12 := rfl
        have h218 := fsw fq h9 h216
        have h219 := fiv fq h216
        have h221 := fiv fq h218
        have h228 := fdf fq h26 h216 h40 h57
        have h230 := fiv fq h228
        have h237 := fdb fq h24 h40 h216 h230
        have h244 := fcp fq h216 h183 h22
        have h245 := fcr fq h244
        have h247 := fcl fq h171 h237 h245
        let x13 := fq.op x1 x12; have h250 : fq.op x1 x12 = x13 := rfl
        have h253 := fiv fq h250
        have h261 := fcp fq h12 h250 h237
        have h276 := fdf fq h132 h53 h230 h250
        have h277 := fsr fq h161 h276
        have h286 := fcl fq h132 h253 h247
        let x14 := fq.op x0 x13; have h291 : fq.op x0 x13 = x14 := rfl
        have h294 := fiv fq h291
        have h312 := fcl fq h10 h294 h261
        have h315 := fcl fq h24 h294 h286
        have h319 := fdf fq h43 h171 h277 h291
        have h321 := fiv fq h319
        let x15 := fq.op x2 x9; have h341 : fq.op x2 x9 = x15 := rfl
        have h344 := fiv fq h341
        have h352 := fcp fq h26 h341 h125
        have h355 := fdf fq h61 h216 h104 h341
        have h368 := fdf fq h183 h57 h118 h341
        have h369 := fsr fq h203 h368
        have h378 := fcr fq h214
        have h379 := fcl fq h183 h344 h378
        have h394 := fdb fq h42 h321 h294 h369
        have h396 := fiv fq h394
        let x16 := fq.op x0 x15; have h403 : fq.op x0 x15 = x16 := rfl
        have h406 := fiv fq h403
        have h415 := fcl fq h10 h406 h379
        have h427 := fcl fq h24 h406 h352
        have h440 := fdf fq h43 h174 h369 h403
        have h442 := fiv fq h440
        let x17 := fq.op x1 x15; have h471 : fq.op x1 x15 = x17 := rfl
        have h474 := fiv fq h471
        have h483 := fdf fq h12 h471 h403 h415
        have h485 := fiv fq h483
        have h492 := fdb fq h10 h403 h471 h485
        have h494 := fdf fq h59 h107 h341 h471
        have h495 := fsr fq h77 h494
        have h496 := fiv fq h495
        have h530 := fdf fq h62 h250 h355 h471
        have h532 := fiv fq h530
        let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
        have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
        have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
        have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
        have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
        have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
        have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
        have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
        have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
        have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
        have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
        have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
        have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
        have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
        have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
        have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
        have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
        have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
        have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · exact m2
          · exact m3
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h24 m5 (rc fq h40 m6 (rc fq h13 m1 (rc fq h27 m2 (rc fq h43 m3 (rc fq h78 m8 (rc fq h81 m7 (rc fq h125 m9 (rc fq h171 m11 (rc fq h174 m10 (rc fq h237 m12 (rc fq h291 m14 (rc fq h294 m13 (rc fq h403 m16 (rc fq h406 m15 (rc fq h492 m17 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h59 m7 (rc fq h104 m9 (rc fq h15 m0 (rc fq h132 m10 (rc fq h53 m6 (rc fq h62 m2 (rc fq h205 m11 (rc fq h107 m3 (rc fq h135 m5 (rc fq h207 m8 (rc fq h250 m13 (rc fq h253 m12 (rc fq h312 m14 (rc fq h471 m17 (rc fq h415 m16 (rc fq h474 m15 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h61 m7 (rc fq h2 m2 (rc fq h216 m12 (rc fq h183 m11 (rc fq h29 m0 (rc fq h57 m6 (rc fq h64 m1 (rc fq h162 m10 (rc fq h341 m15 (rc fq h164 m8 (rc fq h184 m4 (rc fq h219 m3 (rc fq h530 m17 (rc fq h315 m14 (rc fq h344 m9 (rc fq h427 m16 (rc fq h532 m13 (rn fq xs _))))))))))))))))))
          · show Rows fq xs x3 xs; exact rc fq h42 m6 (rc fq h106 m9 (rc fq h218 m12 (rc fq h3 m3 (rc fq h22 m4 (rc fq h38 m5 (rc fq h45 m0 (rc fq h495 m17 (rc fq h102 m8 (rc fq h109 m1 (rc fq h440 m16 (rc fq h319 m14 (rc fq h221 m2 (rc fq h394 m15 (rc fq h321 m11 (rc fq h396 m13 (rc fq h442 m10 (rc fq h496 m7 (rn fq xs _))))))))))))))))))
      ·
        let x6 := fq.op x0 x3; have h39 : fq.op x0 x3 = x6 := rfl
        have h41 := fsw fq h6 h39
        have h42 := fiv fq h39
        have h44 := fiv fq h41
        have h51 := fcr fq h22
        have h52 := fcl fq h10 h42 h51
        have h54 := fsp fq h24 h39 h9
        have h55 := h38.symm
        have h56 := fsl fq h24 h42 h55
        let x7 := fq.op x1 x2; have h57 : fq.op x1 x2 = x7 := rfl
        have h59 := fsw fq h7 h57
        have h60 := fiv fq h57
        have h62 := fiv fq h59
        have h71 := fsp fq h57 h52 h56
        have h72 := h71.symm
        rcases fq.fischer x3 x7 with h74 | h74
        ·
          let x8 := fq.op x0 x7; have h76 : fq.op x0 x7 = x8 := rfl
          have h79 := fiv fq h76
          let x9 := fq.op x1 x3; have h102 : fq.op x1 x3 = x9 := rfl
          have h104 := fsw fq h8 h102
          have h105 := fiv fq h102
          have h107 := fiv fq h104
          have h114 := fdf fq h12 h102 h39 h52
          have h116 := fiv fq h114
          have h123 := fdb fq h10 h39 h102 h116
          have h127 := fcr fq h74
          have h128 := fcl fq h57 h105 h127
          have h130 := fcp fq h24 h123 h128
          let x10 := fq.op x1 x5; have h132 : fq.op x1 x5 = x10 := rfl
          have h134 := fsw fq h37 h132
          have h135 := fiv fq h132
          have h143 := fdf fq h12 h57 h24 h132
          have h157 := fcr fq h130
          have h158 := fcl fq h102 h135 h157
          have h160 := fsp fq h132 h52 h54
          have h161 := h160.symm
          have h162 := fdb fq h26 h62 h76 h134
          have h164 := fiv fq h162
          let x11 := fq.op x0 x10; have h171 : fq.op x0 x10 = x11 := rfl
          have h174 := fiv fq h171
          have h182 := fdf fq h10 h27 h132 h171
          have h183 := fsr fq h21 h182
          have h184 := fiv fq h183
          have h203 := fcp fq h39 h171 h158
          have h206 := fdf fq h13 h76 h143 h171
          have h208 := fiv fq h206
          let x12 := fq.op x2 x3; have h216 : fq.op x2 x3 = x12 := rfl
          have h218 := fsw fq h9 h216
          have h219 := fiv fq h216
          have h221 := fiv fq h218
          have h231 := fdf fq h59 h216 h102 h128
          have h233 := fiv fq h231
          have h240 := fdb fq h57 h102 h216 h233
          have h244 := fcp fq h216 h183 h22
          have h245 := fcr fq h244
          have h247 := fcl fq h206 h240 h245
          let x13 := fq.op x0 x12; have h250 : fq.op x0 x12 = x13 := rfl
          have h253 := fiv fq h250
          have h264 := fdf fq h24 h39 h216 h250
          have h286 := fcl fq h76 h253 h247
          let x14 := fq.op x1 x13; have h291 : fq.op x1 x13 = x14 := rfl
          have h294 := fiv fq h291
          have h302 := fdf fq h12 h240 h250 h291
          have h312 := fdb fq h10 h253 h291 h302
          have h316 := fcl fq h57 h294 h286
          have h323 := fdf fq h132 h52 h264 h291
          have h324 := fsr fq h161 h323
          have h332 := fdf fq h42 h171 h324 h312
          have h334 := fiv fq h332
          let x15 := fq.op x2 x6; have h341 : fq.op x2 x6 = x15 := rfl
          have h343 := fsw fq h56 h341
          have h344 := fiv fq h341
          have h352 := fdf fq h26 h216 h39 h341
          have h363 := fcp fq h59 h341 h52
          have h377 := fcr fq h203
          have h378 := fcl fq h183 h344 h377
          have h394 := fdb fq h41 h221 h250 h343
          have h396 := fiv fq h394
          let x16 := fq.op x0 x15; have h403 : fq.op x0 x15 = x16 := rfl
          have h406 := fiv fq h403
          have h415 := fcl fq h10 h406 h378
          have h417 := fdf fq h24 h42 h341 h403
          have h418 := fsr fq h38 h417
          have h419 := fiv fq h418
          have h438 := fdf fq h27 h250 h352 h403
          have h440 := fiv fq h438
          let x17 := fq.op x1 x15; have h471 : fq.op x1 x15 = x17 := rfl
          have h474 := fiv fq h471
          have h483 := fdf fq h12 h471 h403 h415
          have h485 := fiv fq h483
          have h492 := fdb fq h10 h403 h471 h485
          have h494 := fdf fq h57 h52 h341 h471
          have h495 := fsr fq h72 h494
          have h505 := fdf fq h42 h76 h495 h492
          have h507 := fiv fq h505
          have h514 := fcl fq h57 h474 h363
          let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
          have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
          have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
          have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
          have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
          have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
          have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
          have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
          have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
          have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
          have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
          have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
          have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
          have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · exact m1
            · exact m2
            · exact m3
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h24 m5 (rc fq h39 m6 (rc fq h13 m1 (rc fq h27 m2 (rc fq h42 m3 (rc fq h76 m8 (rc fq h79 m7 (rc fq h123 m9 (rc fq h171 m11 (rc fq h174 m10 (rc fq h250 m13 (rc fq h253 m12 (rc fq h312 m14 (rc fq h403 m16 (rc fq h406 m15 (rc fq h492 m17 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h57 m7 (rc fq h102 m9 (rc fq h15 m0 (rc fq h132 m10 (rc fq h52 m6 (rc fq h60 m2 (rc fq h206 m11 (rc fq h105 m3 (rc fq h135 m5 (rc fq h208 m8 (rc fq h240 m12 (rc fq h291 m14 (rc fq h294 m13 (rc fq h471 m17 (rc fq h415 m16 (rc fq h474 m15 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h216 m12 (rc fq h183 m11 (rc fq h29 m0 (rc fq h341 m15 (rc fq h62 m1 (rc fq h162 m10 (rc fq h128 m9 (rc fq h164 m8 (rc fq h184 m4 (rc fq h219 m3 (rc fq h438 m16 (rc fq h316 m14 (rc fq h344 m6 (rc fq h440 m13 (rc fq h514 m17 (rn fq xs _))))))))))))))))))
            · show Rows fq xs x3 xs; exact rc fq h41 m6 (rc fq h104 m9 (rc fq h218 m12 (rc fq h3 m3 (rc fq h22 m4 (rc fq h418 m16 (rc fq h44 m0 (rc fq h74 m7 (rc fq h505 m17 (rc fq h107 m1 (rc fq h158 m10 (rc fq h332 m14 (rc fq h221 m2 (rc fq h394 m15 (rc fq h334 m11 (rc fq h396 m13 (rc fq h419 m5 (rc fq h507 m8 (rn fq xs _))))))))))))))))))
        ·
          let x8 := fq.op x0 x7; have h75 : fq.op x0 x7 = x8 := rfl
          have h78 := fiv fq h75
          let x9 := fq.op x1 x3; have h100 : fq.op x1 x3 = x9 := rfl
          have h102 := fsw fq h8 h100
          have h103 := fiv fq h100
          have h105 := fiv fq h102
          have h112 := fdf fq h12 h100 h39 h52
          have h114 := fiv fq h112
          have h121 := fdb fq h10 h39 h100 h114
          have h125 := h74.symm
          have h126 := fsl fq h57 h103 h125
          have h127 := fsp fq h24 h121 h126
          let x10 := fq.op x1 x5; have h128 : fq.op x1 x5 = x10 := rfl
          have h130 := fsw fq h37 h128
          have h131 := fiv fq h128
          have h139 := fdf fq h12 h57 h24 h128
          have h153 := h127.symm
          have h154 := fsl fq h100 h131 h153
          have h155 := fsp fq h128 h52 h54
          have h156 := h155.symm
          have h157 := fdb fq h26 h62 h75 h130
          have h159 := fiv fq h157
          let x11 := fq.op x0 x10; have h166 : fq.op x0 x10 = x11 := rfl
          have h169 := fiv fq h166
          have h177 := fdf fq h10 h27 h128 h166
          have h178 := fsr fq h21 h177
          have h179 := fiv fq h178
          have h199 := fsl fq h39 h169 h156
          have h200 := fdf fq h13 h75 h139 h166
          have h202 := fiv fq h200
          let x12 := fq.op x2 x3; have h210 : fq.op x2 x3 = x12 := rfl
          have h212 := fsw fq h9 h210
          have h213 := fiv fq h210
          have h215 := fiv fq h212
          have h221 := fsp fq h26 h210 h6
          have h222 := h38.symm
          have h223 := fsl fq h26 h213 h222
          have h225 := h74.symm
          have h226 := fsl fq h59 h213 h225
          have h227 := fcp fq h210 h178 h22
          have h228 := fcr fq h227
          have h234 := fsp fq h210 h179 h199
          have h235 := h234.symm
          let x13 := fq.op x0 x12; have h238 : fq.op x0 x12 = x13 := rfl
          have h240 := fsw fq h223 h238
          have h241 := fiv fq h238
          have h250 := fsl fq h10 h241 h235
          have h251 := fdf fq h24 h39 h210 h238
          have h267 := fcl fq h166 h241 h228
          let x14 := fq.op x1 x12; have h269 : fq.op x1 x12 = x14 := rfl
          have h271 := fsw fq h226 h269
          have h272 := fiv fq h269
          have h274 := fiv fq h271
          let x15 := fq.op x0 x14; have h301 : fq.op x0 x14 = x15 := rfl
          have h304 := fiv fq h301
          have h312 := fdf fq h10 h238 h269 h301
          let x16 := fq.op x1 x13; have h342 : fq.op x1 x13 = x16 := rfl
          have h344 := fsw fq h250 h342
          have h345 := fiv fq h342
          have h353 := fdf fq h12 h269 h238 h342
          have h368 := fdf fq h128 h52 h251 h342
          have h369 := fsr fq h156 h368
          have h378 := fcl fq h128 h345 h267
          have h385 := fdb fq h240 h274 h301 h344
          have h387 := fiv fq h385
          let x17 := fq.op x0 x16; have h392 : fq.op x0 x16 = x17 := rfl
          have h395 := fiv fq h392
          have h415 := fcl fq h24 h395 h378
          have h419 := fdf fq h13 h301 h353 h392
          have h421 := fiv fq h419
          have h428 := fdf fq h42 h166 h369 h392
          have h430 := fiv fq h428
          let x18 := fq.op x2 x6; have h451 : fq.op x2 x6 = x18 := rfl
          have h453 := fsw fq h56 h451
          have h454 := fiv fq h451
          have h462 := fdf fq h26 h210 h39 h451
          have h463 := fsw fq h221 h462
          have h473 := fcp fq h59 h451 h52
          have h488 := fdb fq h41 h215 h238 h453
          have h490 := fiv fq h488
          have h501 := fcp fq h463 h387 h378
          have h502 := fcr fq h501
          let x19 := fq.op x0 x18; have h504 : fq.op x0 x18 = x19 := rfl
          have h507 := fiv fq h504
          have h517 := fdf fq h24 h42 h451 h504
          have h518 := fsr fq h38 h517
          have h519 := fiv fq h518
          have h528 := fdf fq h39 h241 h488 h504
          have h538 := fdf fq h27 h238 h462 h504
          have h540 := fiv fq h538
          have h547 := fcp fq h75 h504 h473
          let x20 := fq.op x1 x18; have h558 : fq.op x1 x18 = x20 := rfl
          have h561 := fiv fq h558
          have h571 := fdf fq h57 h52 h451 h558
          have h572 := fsr fq h72 h571
          have h581 := fcl fq h57 h561 h473
          let x21 := fq.op x0 x20; have h613 : fq.op x0 x20 = x21 := rfl
          have h616 := fiv fq h613
          have h640 := fdf fq h42 h75 h572 h613
          have h642 := fiv fq h640
          let x22 := fq.op x1 x19; have h677 : fq.op x1 x19 = x22 := rfl
          have h680 := fiv fq h677
          have h688 := fdf fq h12 h558 h504 h677
          have h722 := fdf fq h52 h269 h528 h677
          have h732 := fcp fq h200 h677 h547
          let x23 := fq.op x0 x22; have h750 : fq.op x0 x22 = x23 := rfl
          have h753 := fiv fq h750
          have h776 := fdf fq h13 h613 h688 h750
          have h778 := fiv fq h776
          have h785 := fdf fq h42 h301 h722 h750
          have h787 := fiv fq h785
          have h815 := fcl fq h166 h753 h732
          let x24 := fq.op x2 x9; have h832 : fq.op x2 x9 = x24 := rfl
          have h834 := fsw fq h126 h832
          have h835 := fiv fq h832
          have h843 := fcp fq h26 h832 h121
          have h846 := fdf fq h59 h210 h100 h832
          have h859 := fdf fq h178 h451 h114 h832
          have h884 := fdb fq h102 h215 h269 h834
          have h886 := fiv fq h884
          have h893 := fdf fq h41 h884 h301 h785
          have h895 := fiv fq h893
          have h906 := fcp fq h369 h895 h815
          let x25 := fq.op x0 x24; have h916 : fq.op x0 x24 = x25 := rfl
          have h919 := fiv fq h916
          have h929 := fdf fq h24 h121 h832 h916
          have h939 := fcl fq h24 h919 h843
          have h941 := fdf fq h39 h301 h884 h916
          have h952 := fdf fq h42 h753 h895 h916
          have h954 := fiv fq h952
          have h974 := fdf fq h169 h504 h859 h916
          let x26 := fq.op x1 x24; have h1001 : fq.op x1 x24 = x26 := rfl
          have h1004 := fiv fq h1001
          have h1014 := fdf fq h57 h103 h832 h1001
          have h1015 := fsr fq h74 h1014
          have h1016 := fiv fq h1015
          have h1038 := fdf fq h52 h778 h895 h1001
          have h1048 := fdf fq h60 h269 h846 h1001
          have h1050 := fiv fq h1048
          let x27 := fq.op x0 x26; have h1088 : fq.op x0 x26 = x27 := rfl
          have h1091 := fiv fq h1088
          have h1132 := fdf fq h42 h616 h1038 h1088
          have h1134 := fiv fq h1132
          let x28 := fq.op x1 x25; have h1183 : fq.op x1 x25 = x28 := rfl
          have h1186 := fiv fq h1183
          have h1194 := fdf fq h12 h1001 h916 h1183
          have h1219 := fdf fq h128 h103 h929 h1183
          have h1220 := fsr fq h154 h1219
          have h1221 := fiv fq h1220
          have h1229 := fdf fq h52 h419 h941 h1183
          have h1250 := fdf fq h131 h677 h974 h1183
          let x29 := fq.op x0 x28; have h1288 : fq.op x0 x28 = x29 := rfl
          have h1291 := fiv fq h1288
          have h1323 := fdf fq h13 h1088 h1194 h1288
          have h1325 := fiv fq h1323
          have h1332 := fdf fq h27 h750 h1250 h1288
          have h1334 := fiv fq h1332
          have h1341 := fdf fq h42 h395 h1229 h1288
          have h1343 := fiv fq h1341
          let x30 := fq.op x2 x15; have h1401 : fq.op x2 x15 = x30 := rfl
          have h1404 := fiv fq h1401
          have h1412 := fdf fq h26 h1048 h301 h1401
          have h1424 := fdf fq h59 h1401 h419 h415
          have h1426 := fiv fq h1424
          have h1433 := fdb fq h57 h419 h1401 h1426
          have h1468 := fdf fq h178 h538 h312 h1401
          have h1479 := fdf fq h202 h677 h1468 h1433
          have h1508 := fcr fq h502
          have h1509 := fcl fq h451 h1404 h1508
          let x31 := fq.op x0 x30; have h1531 : fq.op x0 x30 = x31 := rfl
          have h1534 := fiv fq h1531
          have h1557 := fcl fq h39 h1534 h1509
          have h1559 := fdf fq h27 h1088 h1412 h1531
          have h1561 := fiv fq h1559
          have h1579 := fdf fq h78 h750 h1479 h1531
          let x32 := fq.op x1 x31; have h1669 : fq.op x1 x31 = x32 := rfl
          have h1672 := fiv fq h1669
          have h1680 := fdf fq h12 h1433 h1531 h1669
          have h1690 := fdb fq h10 h1534 h1669 h1680
          have h1738 := fdf fq h60 h778 h1579 h1669
          have h1740 := fiv fq h1738
          let x33 := fq.op x2 x16; have h1816 : fq.op x2 x16 = x33 := rfl
          have h1819 := fiv fq h1816
          have h1828 := fdf fq h26 h1816 h392 h415
          have h1830 := fiv fq h1828
          have h1837 := fdb fq h24 h392 h1816 h1830
          have h1839 := fdf fq h59 h538 h342 h1816
          have h1883 := fdf fq h178 h1048 h353 h1816
          have h1894 := fdf fq h169 h1088 h1883 h1837
          have h1920 := fcr fq h906
          have h1921 := fcl fq h832 h1819 h1920
          have h1923 := fdf fq h213 h1401 h385 h1816
          have h1925 := fiv fq h1923
          have h1932 := fdf fq h39 h1531 h1923 h1837
          let x34 := fq.op x1 x33; have h1963 : fq.op x1 x33 = x34 := rfl
          have h1966 := fiv fq h1963
          have h1974 := fcp fq h12 h1963 h1837
          have h1998 := fcl fq h100 h1966 h1921
          have h2011 := fdf fq h52 h1669 h1932 h1963
          have h2021 := fdf fq h60 h677 h1839 h1963
          have h2023 := fiv fq h2021
          have h2041 := fdf fq h131 h1323 h1894 h1963
          let x35 := fq.op x0 x34; have h2121 : fq.op x0 x34 = x35 := rfl
          have h2124 := fiv fq h2121
          have h2142 := fcl fq h10 h2124 h1974
          have h2158 := fdf fq h27 h1291 h2041 h2121
          have h2160 := fiv fq h2158
          have h2167 := fdf fq h42 h1690 h2011 h2121
          have h2169 := fiv fq h2167
          let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
          have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
          have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
          have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
          have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
          have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
          have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
          have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
          have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
          have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
          have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
          have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
          have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
          have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
          have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
          have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
          have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
          have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
          have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
          have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
          have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
          have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
          have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
          have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
          have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
          have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
          have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
          have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
          have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
          have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
          have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
          have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
          have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
          have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
          have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
          have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
          have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
          refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
          · intro i; fin_cases i
            · exact m0
            · exact m1
            · exact m2
            · exact m3
          · intro i; fin_cases i
            · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h24 m5 (rc fq h39 m6 (rc fq h13 m1 (rc fq h27 m2 (rc fq h42 m3 (rc fq h75 m8 (rc fq h78 m7 (rc fq h121 m9 (rc fq h166 m11 (rc fq h169 m10 (rc fq h238 m13 (rc fq h241 m12 (rc fq h301 m15 (rc fq h304 m14 (rc fq h392 m17 (rc fq h395 m16 (rc fq h504 m19 (rc fq h507 m18 (rc fq h613 m21 (rc fq h616 m20 (rc fq h750 m23 (rc fq h753 m22 (rc fq h916 m25 (rc fq h919 m24 (rc fq h1088 m27 (rc fq h1091 m26 (rc fq h1288 m29 (rc fq h1291 m28 (rc fq h1531 m31 (rc fq h1534 m30 (rc fq h1690 m32 (rc fq h1837 m33 (rc fq h2121 m35 (rc fq h2124 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
            · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h57 m7 (rc fq h100 m9 (rc fq h15 m0 (rc fq h128 m10 (rc fq h52 m6 (rc fq h60 m2 (rc fq h200 m11 (rc fq h103 m3 (rc fq h131 m5 (rc fq h202 m8 (rc fq h269 m14 (rc fq h342 m16 (rc fq h272 m12 (rc fq h419 m17 (rc fq h345 m13 (rc fq h421 m15 (rc fq h558 m20 (rc fq h677 m22 (rc fq h561 m18 (rc fq h776 m23 (rc fq h680 m19 (rc fq h778 m21 (rc fq h1001 m26 (rc fq h1183 m28 (rc fq h1004 m24 (rc fq h1323 m29 (rc fq h1186 m25 (rc fq h1325 m27 (rc fq h1433 m30 (rc fq h1669 m32 (rc fq h1672 m31 (rc fq h1963 m34 (rc fq h1966 m33 (rc fq h2142 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
            · show Rows fq xs x2 xs; exact rc fq h26 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h210 m12 (rc fq h178 m11 (rc fq h29 m0 (rc fq h451 m18 (rc fq h62 m1 (rc fq h157 m10 (rc fq h832 m24 (rc fq h159 m8 (rc fq h179 m4 (rc fq h213 m3 (rc fq h538 m19 (rc fq h1048 m26 (rc fq h1401 m30 (rc fq h1816 m33 (rc fq h415 m17 (rc fq h454 m6 (rc fq h540 m13 (rc fq h581 m20 (rc fq h1738 m32 (rc fq h2021 m34 (rc fq h1332 m29 (rc fq h835 m9 (rc fq h939 m25 (rc fq h1050 m14 (rc fq h1559 m31 (rc fq h2158 m35 (rc fq h1334 m23 (rc fq h1404 m15 (rc fq h1561 m27 (rc fq h1740 m21 (rc fq h1819 m16 (rc fq h2023 m22 (rc fq h2160 m28 (rn fq xs _))))))))))))))))))))))))))))))))))))
            · show Rows fq xs x3 xs; exact rc fq h41 m6 (rc fq h102 m9 (rc fq h212 m12 (rc fq h3 m3 (rc fq h22 m4 (rc fq h518 m19 (rc fq h44 m0 (rc fq h1015 m26 (rc fq h640 m21 (rc fq h105 m1 (rc fq h1220 m28 (rc fq h428 m17 (rc fq h215 m2 (rc fq h488 m18 (rc fq h884 m24 (rc fq h785 m23 (rc fq h1341 m29 (rc fq h430 m11 (rc fq h490 m13 (rc fq h519 m5 (rc fq h1132 m27 (rc fq h642 m8 (rc fq h952 m25 (rc fq h787 m15 (rc fq h886 m14 (rc fq h954 m22 (rc fq h1016 m7 (rc fq h1134 m20 (rc fq h1221 m10 (rc fq h1343 m16 (rc fq h1923 m33 (rc fq h1557 m31 (rc fq h2167 m35 (rc fq h1925 m30 (rc fq h1998 m34 (rc fq h2169 m32 (rn fq xs _))))))))))))))))))))))))))))))))))))
    ·
      let x5 := fq.op x0 x2; have h23 : fq.op x0 x2 = x5 := rfl
      have h25 := fsw fq h5 h23
      have h26 := fiv fq h23
      have h27 := fst fq h5 h23
      have h28 := fiv fq h25
      have h29 := h5.symm
      have h30 := fst fq h29 h25
      have h34 := fsp fq h10 h23 h7
      have h35 := h21.symm
      have h36 := fsl fq h10 h26 h35
      rcases fq.fischer x3 x5 with h37 | h37
      ·
        let x6 := fq.op x0 x3; have h39 : fq.op x0 x3 = x6 := rfl
        have h41 := fsw fq h6 h39
        have h42 := fiv fq h39
        have h44 := fiv fq h41
        have h51 := h22.symm
        have h52 := fsl fq h10 h42 h51
        have h53 := fsp fq h23 h39 h9
        have h54 := fcr fq h37
        have h55 := fcl fq h23 h42 h54
        have h56 := fcr fq h55
        let x7 := fq.op x1 x2; have h57 : fq.op x1 x2 = x7 := rfl
        have h59 := fsw fq h7 h57
        have h60 := fiv fq h57
        have h62 := fiv fq h59
        have h71 := fsp fq h25 h59 h4
        have h72 := fsp fq h59 h55 h52
        have h73 := h72.symm
        rcases fq.fischer x3 x7 with h74 | h74
        ·
          let x8 := fq.op x0 x7; have h76 : fq.op x0 x7 = x8 := rfl
          have h79 := fiv fq h76
          have h99 := fcp fq h39 h76 h74
          let x9 := fq.op x1 x3; have h102 : fq.op x1 x3 = x9 := rfl
          have h104 := fsw fq h8 h102
          have h105 := fiv fq h102
          have h107 := fiv fq h104
          have h114 := h22.symm
          have h115 := fsl fq h12 h105 h114
          have h117 := fcr fq h74
          have h118 := fcl fq h57 h105 h117
          have h120 := fsp fq h25 h118 h115
          have h121 := fsp fq h41 h104 h4
          rcases fq.fischer x8 x9 with h122 | h122
          ·
            let x10 := fq.op x0 x9; have h124 : fq.op x0 x9 = x10 := rfl
            have h127 := fiv fq h124
            let x11 := fq.op x1 x5; have h153 : fq.op x1 x5 = x11 := rfl
            have h155 := fsw fq h36 h153
            have h156 := fiv fq h153
            have h164 := fdf fq h12 h57 h23 h153
            have h179 := h120.symm
            have h180 := fsl fq h102 h156 h179
            have h181 := fdb fq h25 h62 h76 h155
            have h183 := fiv fq h181
            have h190 := fcp fq h55 h181 h99
            let x12 := fq.op x0 x11; have h193 : fq.op x0 x11 = x12 := rfl
            have h196 := fiv fq h193
            have h204 := fdf fq h10 h26 h153 h193
            have h205 := fsr fq h21 h204
            have h206 := fiv fq h205
            have h226 := fcl fq h39 h196 h190
            have h228 := fdf fq h13 h76 h164 h193
            have h230 := fiv fq h228
            let x13 := fq.op x1 x6; have h240 : fq.op x1 x6 = x13 := rfl
            have h242 := fsw fq h52 h240
            have h243 := fiv fq h240
            have h251 := fdf fq h12 h102 h39 h240
            have h269 := fcr fq h190
            have h270 := fcl fq h153 h243 h269
            have h277 := fdb fq h41 h107 h124 h242
            have h279 := fiv fq h277
            let x14 := fq.op x0 x13; have h286 : fq.op x0 x13 = x14 := rfl
            have h289 := fiv fq h286
            have h297 := fdf fq h10 h42 h240 h286
            have h298 := fsr fq h22 h297
            have h299 := fiv fq h298
            have h309 := fcl fq h23 h289 h270
            have h321 := fdf fq h13 h124 h251 h286
            have h323 := fiv fq h321
            let x15 := fq.op x2 x3; have h336 : fq.op x2 x3 = x15 := rfl
            have h338 := fsw fq h9 h336
            have h339 := fiv fq h336
            have h341 := fiv fq h338
            have h348 := fdf fq h25 h336 h39 h55
            have h350 := fiv fq h348
            have h357 := fdb fq h23 h39 h336 h350
            have h361 := fdf fq h59 h336 h102 h118
            have h363 := fiv fq h361
            have h379 := fdb fq h57 h102 h336 h363
            let x16 := fq.op x2 x10; have h403 : fq.op x2 x10 = x16 := rfl
            have h406 := fiv fq h403
            have h414 := fdf fq h25 h118 h124 h403
            have h424 := fdb fq h23 h127 h403 h414
            have h428 := fdf fq h59 h403 h321 h309
            have h430 := fiv fq h428
            have h446 := fdb fq h57 h321 h403 h430
            have h452 := fdf fq h153 h105 h414 h446
            have h453 := fsr fq h180 h452
            have h454 := fiv fq h453
            let x17 := fq.op x2 x13; have h471 : fq.op x2 x13 = x17 := rfl
            have h474 := fiv fq h471
            have h483 := fdf fq h25 h471 h286 h309
            have h485 := fiv fq h483
            have h492 := fdb fq h23 h286 h471 h485
            have h494 := fdf fq h59 h55 h240 h471
            have h495 := fsr fq h73 h494
            have h505 := fdf fq h42 h76 h495 h492
            have h507 := fiv fq h505
            have h514 := fdb fq h57 h243 h471 h494
            let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
            have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
            have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
            have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
            have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
            have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
            have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
            have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
            have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
            have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
            have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
            have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
            have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
            have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
            have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · exact m1
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h39 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h42 m3 (rc fq h76 m8 (rc fq h79 m7 (rc fq h124 m10 (rc fq h127 m9 (rc fq h193 m12 (rc fq h196 m11 (rc fq h286 m14 (rc fq h289 m13 (rc fq h357 m15 (rc fq h424 m16 (rc fq h492 m17 (rn fq xs _))))))))))))))))))
              · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h57 m7 (rc fq h102 m9 (rc fq h15 m0 (rc fq h153 m11 (rc fq h240 m13 (rc fq h60 m2 (rc fq h228 m12 (rc fq h105 m3 (rc fq h321 m14 (rc fq h156 m5 (rc fq h230 m8 (rc fq h243 m6 (rc fq h323 m10 (rc fq h379 m15 (rc fq h446 m16 (rc fq h514 m17 (rn fq xs _))))))))))))))))))
              · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h336 m15 (rc fq h205 m12 (rc fq h28 m0 (rc fq h55 m6 (rc fq h62 m1 (rc fq h181 m11 (rc fq h118 m9 (rc fq h403 m16 (rc fq h183 m8 (rc fq h206 m4 (rc fq h471 m17 (rc fq h309 m14 (rc fq h339 m3 (rc fq h406 m10 (rc fq h474 m13 (rn fq xs _))))))))))))))))))
              · show Rows fq xs x3 xs; exact rc fq h41 m6 (rc fq h104 m9 (rc fq h338 m15 (rc fq h3 m3 (rc fq h298 m14 (rc fq h37 m5 (rc fq h44 m0 (rc fq h74 m7 (rc fq h505 m17 (rc fq h107 m1 (rc fq h277 m13 (rc fq h453 m16 (rc fq h226 m12 (rc fq h279 m10 (rc fq h299 m4 (rc fq h341 m2 (rc fq h454 m11 (rc fq h507 m8 (rn fq xs _))))))))))))))))))
          ·
            let x10 := fq.op x0 x9; have h123 : fq.op x0 x9 = x10 := rfl
            have h126 := fiv fq h123
            have h145 := fcp fq h23 h123 h118
            have h148 := fsl fq h39 h126 h121
            let x11 := fq.op x1 x5; have h151 : fq.op x1 x5 = x11 := rfl
            have h153 := fsw fq h36 h151
            have h175 := fcp fq h102 h151 h37
            have h179 := fdb fq h25 h62 h76 h153
            have h181 := fiv fq h179
            have h190 := fdf fq h118 h181 h175 h181
            have h191 := fsr fq h122 h190
            have h192 := fel fq h191
            have h213 := fro fq rfl h192 rfl h123
            have h214 := foe fq h79 h213
            have h215 := h214.symm
            have h339 := frc fq rfl h215 h145
            have h340 := fcs fq h339 h71
            have h343 := h215.trans h340
            have h344 := frs fq rfl h343 h148
            have h345 := fcs fq h37 h344
            have h408 := fro fq rfl rfl h345 h23
            have h409 := fro fq rfl rfl h345 h25
            have h410 := fro fq rfl h345 rfl h26
            have h411 := fro fq h345 rfl rfl h27
            have h412 := fro fq rfl h345 rfl h28
            have h413 := fro fq h345 rfl rfl h30
            have h432 := h340.trans h345
            have h433 := fro fq rfl h432 rfl h62
            have h434 := foe fq h412 h433
            have h435 := h434.symm
            have h552 := fq.idem x0
            have h553 := fq.idem x2
            have h554 := fq.idem x3
            let xs : List Q := [x0, x2, x3]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · show x1 ∈ xs; rw [show x1 = x0 from h435]; exact m0
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h552 m0 (rc fq h408 m3 (rc fq h410 m2 (rn fq xs _)))
              · show Rows fq xs x1 xs; rw [show x1 = x0 from h435]; exact rc fq h552 m0 (rc fq h408 m3 (rc fq h410 m2 (rn fq xs _)))
              · show Rows fq xs x2 xs; exact rc fq h409 m3 (rc fq h553 m2 (rc fq h412 m0 (rn fq xs _)))
              · show Rows fq xs x3 xs; exact rc fq h411 m2 (rc fq h413 m0 (rc fq h554 m3 (rn fq xs _)))
        ·
          let x8 := fq.op x0 x7; have h75 : fq.op x0 x7 = x8 := rfl
          have h78 := fiv fq h75
          have h97 := fsl fq h23 h78 h71
          have h98 := fsp fq h39 h75 h74
          let x9 := fq.op x1 x3; have h100 : fq.op x1 x3 = x9 := rfl
          have h102 := fsw fq h8 h100
          have h103 := fiv fq h100
          have h105 := fiv fq h102
          have h115 := h74.symm
          have h116 := fsl fq h57 h103 h115
          have h118 := fsp fq h102 h37 h36
          have h119 := h118.symm
          rcases fq.fischer x8 x9 with h120 | h120
          ·
            let x10 := fq.op x0 x9; have h122 : fq.op x0 x9 = x10 := rfl
            have h125 := fiv fq h122
            have h133 := fdf fq h10 h39 h100 h122
            have h135 := fiv fq h133
            have h148 := fcl fq h75 h125 h120
            let x11 := fq.op x1 x5; have h150 : fq.op x1 x5 = x11 := rfl
            have h152 := fsw fq h36 h150
            have h161 := fdf fq h12 h57 h23 h150
            have h178 := fdb fq h25 h62 h75 h152
            have h180 := fiv fq h178
            have h181 := fst fq h97 h178
            have h187 := fsp fq h55 h178 h98
            have h189 := fdf fq h161 h135 h148 h135
            have h190 := fsr fq h187 h189
            have h191 := fel fq h190
            have h221 := fro fq rfl h191 rfl h180
            have h222 := foe fq h55 h221
            have h223 := h222.symm
            have h224 := fro fq h191 rfl h223 h181
            have h225 := foe fq h56 h224
            have h226 := h225.symm
            have h268 := h223.trans h226
            have h269 := frc fq h268 rfl h120
            have h270 := fcs fq h269 h116
            have h326 := fro fq rfl h226 rfl h42
            have h327 := foe fq h23 h326
            have h329 := fro fq rfl h226 rfl h44
            have h366 := fro fq rfl h270 rfl h105
            have h367 := foe fq h329 h366
            have h368 := h367.symm
            have h450 := fq.idem x0
            have h451 := fq.idem x2
            have h452 := fq.idem x3
            have h463 := fro fq rfl rfl h327 h23
            have h464 := fro fq rfl rfl h327 h25
            have h465 := fro fq rfl h327 rfl h26
            have h466 := fro fq h327 rfl rfl h27
            have h467 := fro fq rfl h327 rfl h28
            have h468 := fro fq h327 rfl rfl h30
            let xs : List Q := [x0, x2, x3]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · show x1 ∈ xs; rw [show x1 = x0 from h368]; exact m0
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h450 m0 (rc fq h463 m3 (rc fq h465 m2 (rn fq xs _)))
              · show Rows fq xs x1 xs; rw [show x1 = x0 from h368]; exact rc fq h450 m0 (rc fq h463 m3 (rc fq h465 m2 (rn fq xs _)))
              · show Rows fq xs x2 xs; exact rc fq h464 m3 (rc fq h451 m2 (rc fq h467 m0 (rn fq xs _)))
              · show Rows fq xs x3 xs; exact rc fq h466 m2 (rc fq h468 m0 (rc fq h452 m3 (rn fq xs _)))
          ·
            let x10 := fq.op x0 x9; have h121 : fq.op x0 x9 = x10 := rfl
            have h124 := fiv fq h121
            have h132 := fdf fq h10 h39 h100 h121
            let x11 := fq.op x1 x5; have h148 : fq.op x1 x5 = x11 := rfl
            have h150 := fsw fq h36 h148
            have h151 := fiv fq h148
            have h159 := fdf fq h12 h57 h23 h148
            have h172 := fcp fq h100 h148 h37
            have h174 := h119.symm
            have h175 := fsl fq h100 h151 h174
            have h176 := fdb fq h25 h62 h75 h150
            have h178 := fiv fq h176
            have h185 := fsp fq h55 h176 h98
            let x12 := fq.op x0 x11; have h187 : fq.op x0 x11 = x12 := rfl
            have h190 := fiv fq h187
            have h198 := fdf fq h10 h26 h148 h187
            have h199 := fsr fq h21 h198
            have h200 := fiv fq h199
            have h219 := fsp fq h39 h187 h175
            have h221 := fdf fq h13 h75 h159 h187
            have h223 := fiv fq h221
            have h230 := fcp fq h121 h187 h172
            let x13 := fq.op x1 x6; have h233 : fq.op x1 x6 = x13 := rfl
            have h235 := fsw fq h52 h233
            have h236 := fiv fq h233
            have h244 := fdf fq h12 h100 h39 h233
            have h246 := fiv fq h244
            have h255 := fcp fq h57 h233 h55
            have h261 := fsp fq h148 h233 h53
            have h268 := fdb fq h41 h105 h121 h235
            have h270 := fiv fq h268
            let x14 := fq.op x0 x13; have h277 : fq.op x0 x13 = x14 := rfl
            have h280 := fiv fq h277
            have h288 := fdf fq h10 h42 h233 h277
            have h289 := fsr fq h22 h288
            have h290 := fiv fq h289
            have h301 := fdf fq h39 h124 h268 h277
            have h311 := fdf fq h13 h121 h244 h277
            have h313 := fiv fq h311
            have h320 := fcp fq h75 h277 h255
            let x15 := fq.op x2 x3; have h325 : fq.op x2 x3 = x15 := rfl
            have h327 := fsw fq h9 h325
            have h328 := fiv fq h325
            have h330 := fiv fq h327
            have h337 := fdf fq h25 h325 h39 h55
            have h339 := fiv fq h337
            have h346 := fdb fq h23 h39 h325 h339
            have h353 := fsp fq h325 h199 h22
            have h354 := h353.symm
            let x16 := fq.op x1 x15; have h361 : fq.op x1 x15 = x16 := rfl
            have h364 := fiv fq h361
            have h372 := fcp fq h12 h361 h346
            have h375 := fdf fq h57 h100 h325 h361
            have h387 := fdf fq h148 h233 h339 h361
            have h388 := fsw fq h261 h387
            have h395 := h261.symm
            have h396 := fls fq h395 h388
            let x17 := fq.op x0 x16; have h403 : fq.op x0 x16 = x17 := rfl
            have h406 := fiv fq h403
            have h424 := fcl fq h10 h406 h372
            have h430 := fdf fq h75 h121 h375 h403
            let x18 := fq.op x2 x9; have h454 : fq.op x2 x9 = x18 := rfl
            have h456 := fsw fq h116 h454
            have h457 := fiv fq h454
            have h467 := fdf fq h59 h325 h100 h454
            have h485 := fcr fq h172
            have h486 := fcl fq h176 h457 h485
            have h488 := fdb fq h102 h330 h361 h456
            have h490 := fiv fq h488
            have h497 := fcp fq h289 h488 h372
            have h500 := fsl fq h268 h490 h396
            let x19 := fq.op x0 x18; have h502 : fq.op x0 x18 = x19 := rfl
            have h505 := fiv fq h502
            have h515 := fdf fq h23 h121 h454 h502
            have h526 := fdf fq h39 h403 h488 h502
            have h547 := fcl fq h75 h505 h486
            have h553 := fcl fq h277 h505 h497
            let x20 := fq.op x1 x18; have h556 : fq.op x1 x18 = x20 := rfl
            have h559 := fiv fq h556
            have h569 := fdf fq h57 h103 h454 h556
            have h570 := fsr fq h74 h569
            have h571 := fiv fq h570
            have h594 := fdf fq h60 h361 h467 h556
            have h596 := fiv fq h594
            let x21 := fq.op x0 x20; have h612 : fq.op x0 x20 = x21 := rfl
            have h615 := fiv fq h612
            have h623 := fdf fq h10 h502 h556 h612
            have h625 := fiv fq h623
            have h645 := fdf fq h39 h75 h570 h612
            let x22 := fq.op x1 x19; have h676 : fq.op x1 x19 = x22 := rfl
            have h679 := fiv fq h676
            have h687 := fdf fq h12 h556 h502 h676
            have h699 := fcl fq h57 h679 h547
            have h703 := fdf fq h148 h311 h515 h676
            have h714 := fdf fq h233 h424 h526 h676
            have h724 := fcl fq h233 h679 h553
            let x23 := fq.op x0 x22; have h749 : fq.op x0 x22 = x23 := rfl
            have h752 := fiv fq h749
            have h775 := fcl fq h39 h752 h724
            have h777 := fdf fq h13 h612 h687 h749
            have h779 := fiv fq h777
            let x24 := fq.op x2 x10; have h831 : fq.op x2 x10 = x24 := rfl
            have h834 := fiv fq h831
            have h842 := fdf fq h25 h454 h121 h831
            have h858 := fdf fq h199 h55 h132 h831
            have h859 := fsr fq h219 h858
            have h868 := fcr fq h230
            have h869 := fcl fq h199 h834 h868
            have h874 := h500.symm
            have h875 := fsl fq h454 h834 h874
            have h893 := fsp fq h244 h869 h875
            have h897 := fdf fq h235 h645 h221 h859
            have h904 := fdf fq h246 h625 h897 h869
            let x25 := fq.op x0 x24; have h911 : fq.op x0 x24 = x25 := rfl
            have h914 := fiv fq h911
            have h923 := fcl fq h10 h914 h869
            have h938 := fdf fq h26 h502 h842 h911
            have h940 := fiv fq h938
            have h947 := fdf fq h42 h190 h859 h911
            have h949 := fiv fq h947
            let x26 := fq.op x1 x24; have h995 : fq.op x1 x24 = x26 := rfl
            have h998 := fiv fq h995
            have h1007 := fdf fq h12 h995 h911 h923
            have h1009 := fiv fq h1007
            have h1016 := fdb fq h10 h911 h995 h1009
            have h1064 := fdf fq h103 h676 h904 h995
            have h1066 := fiv fq h1064
            let x27 := fq.op x2 x13; have h1088 : fq.op x2 x13 = x27 := rfl
            have h1091 := fiv fq h1088
            have h1101 := fdf fq h59 h55 h233 h1088
            have h1102 := fsr fq h73 h1101
            have h1111 := fdb fq h57 h236 h1088 h1101
            have h1138 := fdf fq h199 h454 h244 h1088
            have h1149 := fdf fq h223 h556 h1138 h1111
            have h1158 := h893.symm
            have h1159 := fsl fq h831 h1091 h1158
            have h1160 := fsp fq h311 h1111 h1159
            have h1167 := fdb fq h41 h571 h612 h1102
            have h1169 := fiv fq h1167
            let x28 := fq.op x0 x27; have h1188 : fq.op x0 x27 = x28 := rfl
            have h1191 := fiv fq h1188
            have h1224 := fdf fq h42 h75 h1102 h1188
            have h1226 := fiv fq h1224
            have h1234 := fdf fq h78 h612 h1149 h1188
            have h1265 := fsl fq h277 h1191 h1160
            let x29 := fq.op x1 x28; have h1292 : fq.op x1 x28 = x29 := rfl
            have h1295 := fiv fq h1292
            have h1303 := fdf fq h12 h1111 h1188 h1292
            have h1313 := fdb fq h10 h1191 h1292 h1303
            have h1361 := fdf fq h60 h777 h1234 h1292
            have h1363 := fiv fq h1361
            let x30 := fq.op x2 x14; have h1405 : fq.op x2 x14 = x30 := rfl
            have h1408 := fiv fq h1405
            have h1416 := fdf fq h25 h1088 h277 h1405
            have h1427 := fdf fq h59 h831 h311 h1405
            have h1438 := fdf fq h325 h199 h289 h1405
            have h1439 := fsr fq h354 h1438
            have h1451 := fdf fq h55 h454 h301 h1405
            have h1461 := fcp fq h176 h1405 h320
            have h1464 := fcr fq h497
            have h1465 := fcl fq h454 h1408 h1464
            have h1469 := fdf fq h178 h1405 h703 h699
            have h1471 := fiv fq h1469
            have h1511 := fdb fq h41 h488 h403 h1451
            have h1513 := fiv fq h1511
            have h1520 := fdf fq h1224 h268 h430 h1511
            have h1521 := fsr fq h1265 h1520
            have h1529 := fdf fq h270 h1511 h714 h1064
            have h1531 := fiv fq h1529
            let x31 := fq.op x0 x30; have h1541 : fq.op x0 x30 = x31 := rfl
            have h1544 := fiv fq h1541
            have h1554 := fdf fq h23 h280 h1405 h1541
            have h1576 := fdf fq h26 h1188 h1416 h1541
            have h1578 := fiv fq h1576
            have h1585 := fdf fq h42 h502 h1451 h1541
            have h1587 := fiv fq h1585
            have h1605 := fdf fq h78 h749 h1471 h1541
            have h1617 := fdf fq h124 h1016 h1531 h1541
            have h1629 := fdf fq h190 h346 h1439 h1541
            let x32 := fq.op x1 x30; have h1680 : fq.op x1 x30 = x32 := rfl
            have h1683 := fiv fq h1680
            have h1714 := fcl fq h100 h1683 h1465
            have h1726 := fcl fq h148 h1683 h1461
            have h1739 := fdf fq h60 h995 h1427 h1680
            have h1741 := fiv fq h1739
            have h1778 := fdf fq h236 h1292 h1521 h1680
            let x33 := fq.op x0 x32; have h1821 : fq.op x0 x32 = x33 := rfl
            have h1824 := fiv fq h1821
            have h1853 := fcl fq h23 h1824 h1726
            have h1858 := fdf fq h42 h1313 h1778 h1821
            have h1860 := fiv fq h1858
            let x34 := fq.op x1 x31; have h1970 : fq.op x1 x31 = x34 := rfl
            have h1973 := fiv fq h1970
            have h1981 := fdf fq h12 h1680 h1541 h1970
            have h2014 := fdf fq h148 h236 h1554 h1970
            have h2015 := fsr fq h185 h2014
            have h2035 := fdf fq h60 h779 h1605 h1970
            have h2037 := fiv fq h2035
            have h2056 := fdf fq h103 h998 h1617 h1970
            have h2058 := fiv fq h2056
            have h2068 := fdf fq h151 h361 h1629 h1970
            let x35 := fq.op x0 x34; have h2129 : fq.op x0 x34 = x35 := rfl
            have h2132 := fiv fq h2129
            have h2173 := fdf fq h13 h1821 h1981 h2129
            have h2175 := fiv fq h2173
            have h2182 := fdf fq h26 h403 h2068 h2129
            have h2184 := fiv fq h2182
            have h2191 := fdf fq h42 h187 h2015 h2129
            have h2193 := fiv fq h2191
            let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
            have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
            have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
            have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
            have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
            have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
            have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
            have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
            have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
            have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
            have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
            have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
            have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
            have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
            have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
            have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
            have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
            have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
            have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
            have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
            have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
            have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
            have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
            have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
            have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
            have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
            have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
            have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
            have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
            have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
            have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
            have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
            have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · exact m1
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h39 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h42 m3 (rc fq h75 m8 (rc fq h78 m7 (rc fq h121 m10 (rc fq h124 m9 (rc fq h187 m12 (rc fq h190 m11 (rc fq h277 m14 (rc fq h280 m13 (rc fq h346 m15 (rc fq h403 m17 (rc fq h406 m16 (rc fq h502 m19 (rc fq h505 m18 (rc fq h612 m21 (rc fq h615 m20 (rc fq h749 m23 (rc fq h752 m22 (rc fq h911 m25 (rc fq h914 m24 (rc fq h1016 m26 (rc fq h1188 m28 (rc fq h1191 m27 (rc fq h1313 m29 (rc fq h1541 m31 (rc fq h1544 m30 (rc fq h1821 m33 (rc fq h1824 m32 (rc fq h2129 m35 (rc fq h2132 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h57 m7 (rc fq h100 m9 (rc fq h15 m0 (rc fq h148 m11 (rc fq h233 m13 (rc fq h60 m2 (rc fq h221 m12 (rc fq h103 m3 (rc fq h311 m14 (rc fq h151 m5 (rc fq h223 m8 (rc fq h236 m6 (rc fq h313 m10 (rc fq h361 m16 (rc fq h364 m15 (rc fq h424 m17 (rc fq h556 m20 (rc fq h676 m22 (rc fq h559 m18 (rc fq h777 m23 (rc fq h679 m19 (rc fq h779 m21 (rc fq h995 m26 (rc fq h923 m25 (rc fq h998 m24 (rc fq h1111 m27 (rc fq h1292 m29 (rc fq h1295 m28 (rc fq h1680 m32 (rc fq h1970 m34 (rc fq h1683 m30 (rc fq h2173 m35 (rc fq h1973 m31 (rc fq h2175 m33 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h325 m15 (rc fq h199 m12 (rc fq h28 m0 (rc fq h55 m6 (rc fq h62 m1 (rc fq h176 m11 (rc fq h454 m18 (rc fq h831 m24 (rc fq h178 m8 (rc fq h200 m4 (rc fq h1088 m27 (rc fq h1405 m30 (rc fq h328 m3 (rc fq h594 m20 (rc fq h2182 m35 (rc fq h457 m9 (rc fq h938 m25 (rc fq h596 m16 (rc fq h2035 m34 (rc fq h699 m22 (rc fq h1361 m29 (rc fq h834 m10 (rc fq h940 m19 (rc fq h1739 m32 (rc fq h1091 m13 (rc fq h1576 m31 (rc fq h1363 m23 (rc fq h1408 m14 (rc fq h1578 m28 (rc fq h1741 m26 (rc fq h1853 m33 (rc fq h2037 m21 (rc fq h2184 m17 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x3 xs; exact rc fq h41 m6 (rc fq h102 m9 (rc fq h327 m15 (rc fq h3 m3 (rc fq h289 m14 (rc fq h37 m5 (rc fq h44 m0 (rc fq h570 m20 (rc fq h1224 m28 (rc fq h105 m1 (rc fq h268 m13 (rc fq h947 m25 (rc fq h2191 m35 (rc fq h270 m10 (rc fq h290 m4 (rc fq h330 m2 (rc fq h488 m18 (rc fq h1511 m30 (rc fq h490 m16 (rc fq h1585 m31 (rc fq h571 m7 (rc fq h1167 m27 (rc fq h1064 m26 (rc fq h775 m23 (rc fq h2056 m34 (rc fq h949 m11 (rc fq h1066 m22 (rc fq h1169 m21 (rc fq h1226 m8 (rc fq h1858 m33 (rc fq h1513 m17 (rc fq h1587 m19 (rc fq h1714 m32 (rc fq h1860 m29 (rc fq h2058 m24 (rc fq h2193 m12 (rn fq xs _))))))))))))))))))))))))))))))))))))
      ·
        let x6 := fq.op x0 x3; have h38 : fq.op x0 x3 = x6 := rfl
        have h40 := fsw fq h6 h38
        have h41 := fiv fq h38
        have h43 := fiv fq h40
        have h49 := fsp fq h10 h38 h8
        have h50 := h22.symm
        have h51 := fsl fq h10 h41 h50
        have h52 := fsp fq h23 h38 h9
        have h53 := h37.symm
        have h54 := fsl fq h23 h41 h53
        let x7 := fq.op x1 x2; have h55 : fq.op x1 x2 = x7 := rfl
        have h57 := fsw fq h7 h55
        have h58 := fiv fq h55
        have h60 := fiv fq h57
        have h66 := fsp fq h12 h55 h5
        have h67 := h21.symm
        have h68 := fsl fq h12 h58 h67
        have h69 := fsp fq h25 h57 h4
        rcases fq.fischer x3 x7 with h70 | h70
        ·
          have h72 := fsp fq h40 h70 h68
          let x8 := fq.op x0 x7; have h73 : fq.op x0 x7 = x8 := rfl
          have h76 := fiv fq h73
          have h96 := fcp fq h38 h73 h70
          let x9 := fq.op x1 x3; have h99 : fq.op x1 x3 = x9 := rfl
          have h101 := fsw fq h8 h99
          have h102 := fiv fq h99
          have h104 := fiv fq h101
          have h111 := h22.symm
          have h112 := fsl fq h12 h102 h111
          have h114 := fcr fq h70
          have h115 := fcl fq h55 h102 h114
          have h117 := fsp fq h25 h115 h112
          have h118 := fsp fq h40 h101 h4
          rcases fq.fischer x8 x9 with h119 | h119
          ·
            let x11 := fq.op x1 x5; have h150 : fq.op x1 x5 = x11 := rfl
            have h152 := fsw fq h36 h150
            have h153 := fiv fq h150
            have h174 := fsp fq h99 h150 h37
            have h177 := fdb fq h25 h60 h73 h152
            have h186 := fdf fq h177 h115 h119 h115
            have h187 := fsr fq h174 h186
            have h188 := fel fq h187
            have h203 := fro fq rfl h188 rfl h153
            have h204 := foe fq h102 h203
            have h205 := h204.symm
            have h246 := frs fq h205 rfl h69
            have h247 := fcs fq h70 h246
            have h339 := fro fq rfl rfl h205 h23
            have h340 := fro fq rfl rfl h205 h25
            have h341 := fro fq rfl h205 rfl h26
            have h342 := fro fq h205 rfl rfl h27
            have h343 := fro fq rfl h205 rfl h28
            have h344 := fro fq h205 rfl rfl h30
            have h355 := fro fq rfl h247 rfl h60
            have h356 := foe fq h343 h355
            have h357 := h356.symm
            have h466 := fq.idem x0
            have h467 := fq.idem x2
            have h468 := fq.idem x3
            let xs : List Q := [x0, x2, x3]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · show x1 ∈ xs; rw [show x1 = x0 from h357]; exact m0
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h466 m0 (rc fq h339 m3 (rc fq h341 m2 (rn fq xs _)))
              · show Rows fq xs x1 xs; rw [show x1 = x0 from h357]; exact rc fq h466 m0 (rc fq h339 m3 (rc fq h341 m2 (rn fq xs _)))
              · show Rows fq xs x2 xs; exact rc fq h340 m3 (rc fq h467 m2 (rc fq h343 m0 (rn fq xs _)))
              · show Rows fq xs x3 xs; exact rc fq h342 m2 (rc fq h344 m0 (rc fq h468 m3 (rn fq xs _)))
          ·
            let x10 := fq.op x0 x9; have h120 : fq.op x0 x9 = x10 := rfl
            have h123 := fiv fq h120
            have h131 := fdf fq h10 h38 h99 h120
            have h147 := fsl fq h73 h123 h119
            let x11 := fq.op x1 x5; have h148 : fq.op x1 x5 = x11 := rfl
            have h150 := fsw fq h36 h148
            have h151 := fiv fq h148
            have h159 := fdf fq h12 h55 h23 h148
            have h161 := fiv fq h159
            have h173 := h117.symm
            have h174 := fsl fq h99 h151 h173
            have h175 := fdb fq h25 h60 h73 h150
            have h177 := fiv fq h175
            have h185 := h147.symm
            have h186 := fsl fq h131 h161 h185
            let x12 := fq.op x0 x11; have h187 : fq.op x0 x11 = x12 := rfl
            have h190 := fiv fq h187
            have h198 := fdf fq h10 h26 h148 h187
            have h199 := fsr fq h21 h198
            have h200 := fiv fq h199
            have h221 := fdf fq h13 h73 h159 h187
            have h223 := fiv fq h221
            let x13 := fq.op x1 x6; have h232 : fq.op x1 x6 = x13 := rfl
            have h234 := fsw fq h51 h232
            have h235 := fiv fq h232
            have h243 := fdf fq h12 h99 h38 h232
            have h255 := h72.symm
            have h256 := fsl fq h55 h235 h255
            have h262 := fcp fq h232 h221 h96
            have h263 := fcr fq h262
            have h267 := fdb fq h40 h104 h120 h234
            have h269 := fiv fq h267
            let x14 := fq.op x0 x13; have h276 : fq.op x0 x13 = x14 := rfl
            have h279 := fiv fq h276
            have h287 := fdf fq h10 h41 h232 h276
            have h288 := fsr fq h22 h287
            have h289 := fiv fq h288
            have h300 := fdf fq h38 h123 h267 h276
            have h310 := fdf fq h13 h120 h243 h276
            have h312 := fiv fq h310
            have h322 := fcl fq h187 h279 h263
            let x15 := fq.op x2 x3; have h324 : fq.op x2 x3 = x15 := rfl
            have h326 := fsw fq h9 h324
            have h327 := fiv fq h324
            have h329 := fiv fq h326
            have h339 := fdf fq h57 h324 h99 h115
            have h341 := fiv fq h339
            have h348 := fdb fq h55 h99 h324 h341
            have h352 := fsp fq h324 h199 h22
            have h353 := h352.symm
            let x16 := fq.op x0 x15; have h360 : fq.op x0 x15 = x16 := rfl
            have h363 := fiv fq h360
            have h371 := fcp fq h10 h360 h348
            have h374 := fdf fq h23 h38 h324 h360
            let x17 := fq.op x1 x16; have h402 : fq.op x1 x16 = x17 := rfl
            have h405 := fiv fq h402
            have h413 := fdf fq h12 h348 h360 h402
            have h423 := fdb fq h10 h363 h402 h413
            have h433 := fdf fq h148 h232 h374 h402
            let x18 := fq.op x2 x6; have h453 : fq.op x2 x6 = x18 := rfl
            have h455 := fsw fq h54 h453
            have h456 := fiv fq h453
            have h458 := fiv fq h455
            have h464 := fdf fq h25 h324 h38 h453
            have h474 := fsl fq h25 h456 h52
            have h483 := fcp fq h453 h175 h96
            have h484 := fcr fq h483
            have h486 := fsp fq h453 h115 h118
            have h487 := h486.symm
            have h490 := fdb fq h40 h329 h360 h455
            have h492 := fiv fq h490
            have h499 := fcp fq h288 h490 h371
            let x19 := fq.op x0 x18; have h504 : fq.op x0 x18 = x19 := rfl
            have h507 := fiv fq h504
            have h517 := fdf fq h23 h41 h453 h504
            have h518 := fsr fq h37 h517
            have h519 := fiv fq h518
            have h538 := fdf fq h26 h360 h464 h504
            have h540 := fiv fq h538
            have h555 := fcl fq h276 h507 h499
            let x20 := fq.op x1 x18; have h558 : fq.op x1 x18 = x20 := rfl
            have h561 := fiv fq h558
            have h569 := fsp fq h12 h558 h474
            have h571 := fdf fq h55 h232 h453 h558
            have h582 := fdf fq h99 h402 h490 h558
            have h603 := fcl fq h148 h561 h484
            let x21 := fq.op x0 x20; have h613 : fq.op x0 x20 = x21 := rfl
            have h616 := fiv fq h613
            have h636 := fcl fq h23 h616 h603
            have h640 := fdf fq h73 h276 h571 h613
            have h651 := fdf fq h120 h423 h582 h613
            let x22 := fq.op x1 x19; have h677 : fq.op x1 x19 = x22 := rfl
            have h680 := fiv fq h677
            have h688 := fdf fq h12 h558 h504 h677
            have h695 := fls fq h569 h688
            have h732 := fcl fq h232 h680 h555
            let x23 := fq.op x0 x22; have h750 : fq.op x0 x22 = x23 := rfl
            have h753 := fiv fq h750
            have h775 := fcl fq h38 h753 h732
            have h777 := fdf fq h13 h613 h688 h750
            have h779 := fiv fq h777
            let x24 := fq.op x2 x10; have h832 : fq.op x2 x10 = x24 := rfl
            have h835 := fiv fq h832
            have h843 := fdf fq h25 h115 h120 h832
            have h844 := fsw fq h117 h843
            have h853 := fdb fq h23 h123 h832 h843
            have h864 := fdf fq h199 h453 h131 h832
            have h875 := fdf fq h190 h504 h864 h853
            have h887 := fdb fq h101 h519 h677 h844
            have h889 := fiv fq h887
            have h905 := fsp fq h288 h887 h695
            let x25 := fq.op x1 x24; have h910 : fq.op x1 x24 = x25 := rfl
            have h913 := fiv fq h910
            have h921 := fcp fq h12 h910 h853
            have h946 := fdf fq h148 h102 h843 h910
            have h947 := fsr fq h174 h946
            have h948 := fiv fq h947
            have h969 := fsl fq h310 h913 h905
            have h970 := fdf fq h151 h677 h875 h910
            let x26 := fq.op x0 x25; have h994 : fq.op x0 x25 = x26 := rfl
            have h997 := fiv fq h994
            have h1015 := fcl fq h10 h997 h921
            have h1030 := fdf fq h26 h750 h970 h994
            have h1032 := fiv fq h1030
            let x27 := fq.op x2 x13; have h1087 : fq.op x2 x13 = x27 := rfl
            have h1089 := fsw fq h256 h1087
            have h1090 := fiv fq h1087
            have h1100 := fdf fq h57 h453 h232 h1087
            have h1133 := fcl fq h199 h1090 h263
            have h1168 := fdb fq h234 h458 h558 h1089
            let x28 := fq.op x0 x27; have h1188 : fq.op x0 x27 = x28 := rfl
            have h1191 := fiv fq h1188
            have h1200 := fcl fq h10 h1191 h1133
            have h1215 := fdf fq h41 h613 h1168 h1188
            have h1217 := fiv fq h1215
            let x29 := fq.op x1 x27; have h1292 : fq.op x1 x27 = x29 := rfl
            have h1295 := fiv fq h1292
            have h1304 := fdf fq h12 h1292 h1188 h1200
            have h1306 := fiv fq h1304
            have h1313 := fdb fq h10 h1188 h1292 h1306
            have h1315 := fdf fq h55 h235 h1087 h1292
            have h1316 := fsr fq h72 h1315
            have h1326 := fdf fq h41 h73 h1316 h1313
            have h1328 := fiv fq h1326
            have h1361 := fdf fq h58 h558 h1100 h1292
            have h1363 := fiv fq h1361
            let x30 := fq.op x2 x14; have h1405 : fq.op x2 x14 = x30 := rfl
            have h1408 := fiv fq h1405
            have h1416 := fdf fq h25 h1087 h276 h1405
            have h1427 := fdf fq h57 h832 h310 h1405
            have h1438 := fdf fq h324 h199 h288 h1405
            have h1439 := fsr fq h353 h1438
            have h1451 := fdf fq h453 h115 h300 h1405
            have h1452 := fsr fq h487 h1451
            have h1461 := fcr fq h499
            have h1462 := fcl fq h453 h1408 h1461
            have h1465 := fdf fq h175 h1405 h640 h636
            have h1467 := fiv fq h1465
            have h1474 := fcl fq h175 h1408 h322
            have h1511 := fdb fq h101 h490 h402 h1452
            have h1513 := fiv fq h1511
            have h1520 := fdf fq h267 h1511 h651 h1215
            have h1522 := fiv fq h1520
            have h1529 := fdf fq h947 h269 h433 h1511
            have h1530 := fsr fq h969 h1529
            let x31 := fq.op x0 x30; have h1541 : fq.op x0 x30 = x31 := rfl
            have h1544 := fiv fq h1541
            have h1554 := fdf fq h23 h279 h1405 h1541
            have h1575 := fcl fq h38 h1544 h1462
            have h1577 := fdf fq h26 h1188 h1416 h1541
            have h1579 := fiv fq h1577
            have h1596 := fcl fq h73 h1544 h1474
            have h1609 := fdf fq h123 h994 h1530 h1541
            have h1629 := fdf fq h190 h360 h1439 h1541
            let x32 := fq.op x1 x30; have h1680 : fq.op x1 x30 = x32 := rfl
            have h1683 := fiv fq h1680
            have h1729 := fdf fq h58 h910 h1427 h1680
            have h1731 := fiv fq h1729
            have h1741 := fdf fq h102 h558 h1452 h1680
            have h1743 := fiv fq h1741
            have h1760 := fdf fq h151 h777 h1467 h1680
            have h1778 := fdf fq h235 h1200 h1522 h1680
            let x33 := fq.op x0 x32; have h1821 : fq.op x0 x32 = x33 := rfl
            have h1824 := fiv fq h1821
            have h1865 := fdf fq h26 h753 h1760 h1821
            have h1867 := fiv fq h1865
            have h1874 := fdf fq h41 h1191 h1778 h1821
            have h1876 := fiv fq h1874
            let x34 := fq.op x1 x31; have h1970 : fq.op x1 x31 = x34 := rfl
            have h1973 := fiv fq h1970
            have h1981 := fdf fq h12 h1680 h1541 h1970
            have h2002 := fcl fq h55 h1973 h1596
            have h2007 := fdf fq h148 h235 h1554 h1970
            have h2008 := fsr fq h186 h2007
            have h2039 := fdf fq h102 h1015 h1609 h1970
            have h2041 := fiv fq h2039
            have h2059 := fdf fq h151 h402 h1629 h1970
            let x35 := fq.op x0 x34; have h2129 : fq.op x0 x34 = x35 := rfl
            have h2132 := fiv fq h2129
            have h2165 := fdf fq h13 h1821 h1981 h2129
            have h2167 := fiv fq h2165
            have h2174 := fdf fq h26 h423 h2059 h2129
            have h2176 := fiv fq h2174
            have h2183 := fdf fq h41 h187 h2008 h2129
            have h2185 := fiv fq h2183
            let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
            have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
            have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
            have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
            have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
            have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
            have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
            have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
            have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
            have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
            have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
            have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
            have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
            have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
            have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
            have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
            have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
            have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
            have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
            have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
            have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
            have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
            have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
            have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
            have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
            have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
            have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
            have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
            have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
            have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
            have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
            have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
            have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
            have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
            have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
            have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
            have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
            refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
            · intro i; fin_cases i
              · exact m0
              · exact m1
              · exact m2
              · exact m3
            · intro i; fin_cases i
              · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h38 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h41 m3 (rc fq h73 m8 (rc fq h76 m7 (rc fq h120 m10 (rc fq h123 m9 (rc fq h187 m12 (rc fq h190 m11 (rc fq h276 m14 (rc fq h279 m13 (rc fq h360 m16 (rc fq h363 m15 (rc fq h423 m17 (rc fq h504 m19 (rc fq h507 m18 (rc fq h613 m21 (rc fq h616 m20 (rc fq h750 m23 (rc fq h753 m22 (rc fq h853 m24 (rc fq h994 m26 (rc fq h997 m25 (rc fq h1188 m28 (rc fq h1191 m27 (rc fq h1313 m29 (rc fq h1541 m31 (rc fq h1544 m30 (rc fq h1821 m33 (rc fq h1824 m32 (rc fq h2129 m35 (rc fq h2132 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h55 m7 (rc fq h99 m9 (rc fq h15 m0 (rc fq h148 m11 (rc fq h232 m13 (rc fq h58 m2 (rc fq h221 m12 (rc fq h102 m3 (rc fq h310 m14 (rc fq h151 m5 (rc fq h223 m8 (rc fq h235 m6 (rc fq h312 m10 (rc fq h348 m15 (rc fq h402 m17 (rc fq h405 m16 (rc fq h558 m20 (rc fq h677 m22 (rc fq h561 m18 (rc fq h777 m23 (rc fq h680 m19 (rc fq h779 m21 (rc fq h910 m25 (rc fq h913 m24 (rc fq h1015 m26 (rc fq h1292 m29 (rc fq h1200 m28 (rc fq h1295 m27 (rc fq h1680 m32 (rc fq h1970 m34 (rc fq h1683 m30 (rc fq h2165 m35 (rc fq h1973 m31 (rc fq h2167 m33 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2 m2 (rc fq h324 m15 (rc fq h199 m12 (rc fq h28 m0 (rc fq h453 m18 (rc fq h60 m1 (rc fq h175 m11 (rc fq h115 m9 (rc fq h832 m24 (rc fq h177 m8 (rc fq h200 m4 (rc fq h1087 m27 (rc fq h1405 m30 (rc fq h327 m3 (rc fq h538 m19 (rc fq h2174 m35 (rc fq h456 m6 (rc fq h540 m16 (rc fq h1361 m29 (rc fq h636 m21 (rc fq h1865 m33 (rc fq h1030 m26 (rc fq h835 m10 (rc fq h1729 m32 (rc fq h1032 m23 (rc fq h1090 m13 (rc fq h1577 m31 (rc fq h1363 m20 (rc fq h1408 m14 (rc fq h1579 m28 (rc fq h1731 m25 (rc fq h1867 m22 (rc fq h2002 m34 (rc fq h2176 m17 (rn fq xs _))))))))))))))))))))))))))))))))))))
              · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h101 m9 (rc fq h326 m15 (rc fq h3 m3 (rc fq h288 m14 (rc fq h518 m19 (rc fq h43 m0 (rc fq h70 m7 (rc fq h1326 m29 (rc fq h104 m1 (rc fq h267 m13 (rc fq h947 m25 (rc fq h2183 m35 (rc fq h269 m10 (rc fq h289 m4 (rc fq h329 m2 (rc fq h490 m18 (rc fq h1511 m30 (rc fq h492 m16 (rc fq h519 m5 (rc fq h1741 m32 (rc fq h1215 m28 (rc fq h887 m24 (rc fq h775 m23 (rc fq h889 m22 (rc fq h948 m11 (rc fq h2039 m34 (rc fq h1874 m33 (rc fq h1217 m21 (rc fq h1328 m8 (rc fq h1513 m17 (rc fq h1575 m31 (rc fq h1743 m20 (rc fq h1876 m27 (rc fq h2041 m26 (rc fq h2185 m12 (rn fq xs _))))))))))))))))))))))))))))))))))))
        ·
          rcases fq.fischer x6 x7 with h71 | h71
          ·
            let x8 := fq.op x0 x7; have h73 : fq.op x0 x7 = x8 := rfl
            have h76 := fiv fq h73
            have h94 := fsl fq h10 h76 h66
            have h95 := fsl fq h23 h76 h69
            have h97 := fcl fq h38 h76 h71
            let x9 := fq.op x1 x3; have h99 : fq.op x1 x3 = x9 := rfl
            have h101 := fsw fq h8 h99
            have h102 := fiv fq h99
            have h104 := fiv fq h101
            have h114 := h70.symm
            have h115 := fsl fq h55 h102 h114
            have h116 := fsp fq h40 h101 h4
            have h117 := fsp fq h101 h97 h94
            have h118 := h117.symm
            rcases fq.fischer x5 x9 with h119 | h119
            ·
              let x11 := fq.op x1 x5; have h149 : fq.op x1 x5 = x11 := rfl
              have h151 := fsw fq h36 h149
              have h152 := fiv fq h149
              have h174 := fcr fq h119
              have h175 := fcl fq h99 h152 h174
              have h177 := fdb fq h25 h60 h73 h151
              have h178 := fsw fq h95 h177
              have h181 := fiv fq h178
              have h189 := fdb fq h97 h175 h181 h181
              have h190 := fsr fq h9 h189
              have h191 := fel fq h190
              have h204 := fro fq rfl h191 rfl h38
              have h205 := foe fq h23 h204
              have h206 := h205.symm
              have h271 := frc fq h206 rfl h71
              have h272 := fcs fq h271 h69
              have h382 := fro fq rfl h272 rfl h60
              have h383 := foe fq h28 h382
              have h384 := h383.symm
              have h446 := fq.idem x0
              have h447 := fq.idem x2
              let xs : List Q := [x0, x2, x5]
              have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
              have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
              have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
              refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
              · intro i; fin_cases i
                · exact m0
                · show x1 ∈ xs; rw [show x1 = x0 from h384]; exact m0
                · exact m2
                · show x3 ∈ xs; rw [show x3 = x2 from h191]; exact m2
              · intro i; fin_cases i
                · show Rows fq xs x0 xs; exact rc fq h446 m0 (rc fq h23 m5 (rc fq h26 m2 (rn fq xs _)))
                · show Rows fq xs x1 xs; rw [show x1 = x0 from h384]; exact rc fq h446 m0 (rc fq h23 m5 (rc fq h26 m2 (rn fq xs _)))
                · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h447 m2 (rc fq h28 m0 (rn fq xs _)))
                · show Rows fq xs x3 xs; rw [show x3 = x2 from h191]; exact rc fq h25 m5 (rc fq h447 m2 (rc fq h28 m0 (rn fq xs _)))
            ·
              let x10 := fq.op x0 x9; have h120 : fq.op x0 x9 = x10 := rfl
              have h123 := fiv fq h120
              have h131 := fdf fq h10 h38 h99 h120
              have h144 := fsl fq h38 h123 h116
              have h146 := fsl fq h73 h123 h118
              let x11 := fq.op x1 x5; have h147 : fq.op x1 x5 = x11 := rfl
              have h149 := fsw fq h36 h147
              have h150 := fiv fq h147
              have h158 := fdf fq h12 h55 h23 h147
              have h160 := fiv fq h158
              have h172 := h119.symm
              have h173 := fsl fq h99 h150 h172
              have h174 := fdb fq h25 h60 h73 h149
              have h176 := fiv fq h174
              have h183 := fcp fq h131 h158 h71
              have h185 := h146.symm
              have h186 := fsl fq h131 h160 h185
              let x12 := fq.op x0 x11; have h187 : fq.op x0 x11 = x12 := rfl
              have h190 := fiv fq h187
              have h198 := fdf fq h10 h26 h147 h187
              have h199 := fsr fq h21 h198
              have h200 := fiv fq h199
              have h221 := fdf fq h13 h73 h158 h187
              have h223 := fiv fq h221
              have h231 := fcl fq h120 h190 h183
              let x13 := fq.op x1 x6; have h233 : fq.op x1 x6 = x13 := rfl
              have h235 := fsw fq h51 h233
              have h236 := fiv fq h233
              have h244 := fdf fq h12 h99 h38 h233
              have h256 := fcr fq h71
              have h257 := fcl fq h55 h236 h256
              have h268 := fdb fq h40 h104 h120 h235
              have h270 := fiv fq h268
              let x14 := fq.op x0 x13; have h277 : fq.op x0 x13 = x14 := rfl
              have h280 := fiv fq h277
              have h288 := fdf fq h10 h41 h233 h277
              have h289 := fsr fq h22 h288
              have h290 := fiv fq h289
              have h302 := fdf fq h38 h123 h268 h277
              have h304 := fiv fq h302
              have h312 := fdf fq h13 h120 h244 h277
              have h314 := fiv fq h312
              let x15 := fq.op x2 x3; have h325 : fq.op x2 x3 = x15 := rfl
              have h327 := fsw fq h9 h325
              have h328 := fiv fq h325
              have h330 := fiv fq h327
              have h342 := fsp fq h325 h199 h22
              have h343 := h342.symm
              have h344 := fcp fq h325 h174 h97
              have h345 := fcr fq h344
              have h354 := fsp fq h101 h327 h7
              have h355 := fsp fq h327 h289 h21
              have h356 := h355.symm
              have h357 := fcp fq h327 h270 h257
              have h358 := fcr fq h357
              let x16 := fq.op x0 x15; have h360 : fq.op x0 x15 = x16 := rfl
              have h363 := fiv fq h360
              have h387 := fsp fq h120 h360 h354
              have h388 := fcl fq h120 h363 h358
              let x17 := fq.op x1 x15; have h395 : fq.op x1 x15 = x17 := rfl
              have h398 := fiv fq h395
              have h408 := fdf fq h55 h99 h325 h395
              have h421 := fcl fq h147 h398 h345
              let x18 := fq.op x0 x17; have h431 : fq.op x0 x17 = x18 := rfl
              have h434 := fiv fq h431
              have h454 := fcl fq h23 h434 h421
              have h458 := fdf fq h73 h120 h408 h431
              let x19 := fq.op x1 x16; have h476 : fq.op x1 x16 = x19 := rfl
              have h479 := fiv fq h476
              have h487 := fdf fq h12 h395 h360 h476
              have h501 := fcl fq h99 h479 h388
              have h518 := fsp fq h312 h476 h387
              let x20 := fq.op x0 x19; have h530 : fq.op x0 x19 = x20 := rfl
              have h533 := fiv fq h530
              have h557 := fdf fq h13 h431 h487 h530
              have h559 := fiv fq h557
              let x21 := fq.op x2 x6; have h593 : fq.op x2 x6 = x21 := rfl
              have h595 := fsw fq h54 h593
              have h596 := fiv fq h593
              have h604 := fdf fq h25 h325 h38 h593
              have h616 := fdf fq h57 h593 h233 h257
              have h618 := fiv fq h616
              have h625 := fdb fq h55 h233 h593 h618
              have h646 := fdb fq h40 h330 h360 h595
              have h648 := fiv fq h646
              let x22 := fq.op x0 x21; have h666 : fq.op x0 x21 = x22 := rfl
              have h669 := fiv fq h666
              have h680 := fdf fq h23 h41 h593 h666
              have h681 := fsr fq h37 h680
              have h682 := fiv fq h681
              have h691 := fdf fq h38 h363 h646 h666
              have h693 := fiv fq h691
              have h701 := fdf fq h26 h360 h604 h666
              have h703 := fiv fq h701
              let x23 := fq.op x1 x22; have h746 : fq.op x1 x22 = x23 := rfl
              have h749 := fiv fq h746
              have h757 := fdf fq h12 h625 h666 h746
              have h767 := fdb fq h10 h669 h746 h757
              have h813 := fdf fq h233 h395 h691 h746
              have h823 := fdf fq h277 h431 h813 h767
              let x24 := fq.op x2 x9; have h835 : fq.op x2 x9 = x24 := rfl
              have h837 := fsw fq h115 h835
              have h838 := fiv fq h835
              have h848 := fdf fq h57 h325 h99 h835
              have h871 := fcr fq h231
              have h872 := fcl fq h199 h838 h871
              have h887 := fdb fq h101 h330 h395 h837
              have h889 := fiv fq h887
              have h897 := fdf fq h289 h887 h487 h501
              have h899 := fiv fq h897
              let x25 := fq.op x0 x24; have h917 : fq.op x0 x24 = x25 := rfl
              have h920 := fiv fq h917
              have h929 := fcl fq h10 h920 h872
              have h942 := fdf fq h38 h431 h887 h917
              let x26 := fq.op x1 x24; have h1001 : fq.op x1 x24 = x26 := rfl
              have h1004 := fiv fq h1001
              have h1013 := fdf fq h12 h1001 h917 h929
              have h1015 := fiv fq h1013
              have h1022 := fdb fq h10 h917 h1001 h1015
              have h1024 := fdf fq h55 h102 h835 h1001
              have h1025 := fsr fq h70 h1024
              have h1026 := fiv fq h1025
              have h1070 := fdf fq h58 h395 h848 h1001
              have h1072 := fiv fq h1070
              let x27 := fq.op x2 x10; have h1094 : fq.op x2 x10 = x27 := rfl
              have h1097 := fiv fq h1094
              have h1105 := fdf fq h25 h835 h120 h1094
              have h1118 := fsp fq h325 h1094 h144
              have h1119 := fdf fq h325 h1094 h268 h257
              have h1122 := fst fq h1118 h1119
              have h1126 := fcr fq h358
              have h1127 := fcl fq h325 h1097 h1126
              have h1129 := fdf fq h199 h593 h131 h1094
              have h1144 := fdf fq h174 h1094 h458 h454
              have h1146 := fiv fq h1144
              have h1153 := fcr fq h183
              have h1154 := fcl fq h174 h1097 h1153
              have h1173 := fdb fq h235 h693 h746 h1122
              have h1190 := fdf fq h304 h942 h823 h1173
              let x28 := fq.op x0 x27; have h1199 : fq.op x0 x27 = x28 := rfl
              have h1202 := fiv fq h1199
              have h1212 := fdf fq h23 h123 h1094 h1199
              have h1226 := fdf fq h26 h917 h1105 h1199
              have h1228 := fiv fq h1226
              have h1235 := fdf fq h41 h767 h1173 h1199
              have h1237 := fiv fq h1235
              have h1245 := fcl fq h73 h1202 h1154
              have h1268 := fdf fq h190 h666 h1129 h1199
              let x29 := fq.op x1 x27; have h1311 : fq.op x1 x27 = x29 := rfl
              have h1314 := fiv fq h1311
              have h1349 := fdf fq h233 h749 h1173 h1311
              have h1363 := fdf fq h102 h929 h1190 h1311
              have h1365 := fiv fq h1363
              have h1373 := fdf fq h150 h557 h1146 h1311
              have h1391 := fdf fq h236 h395 h1122 h1311
              let x30 := fq.op x0 x29; have h1424 : fq.op x0 x29 = x30 := rfl
              have h1427 := fiv fq h1424
              have h1459 := fdf fq h26 h533 h1373 h1424
              have h1461 := fiv fq h1459
              have h1468 := fdf fq h41 h431 h1391 h1424
              have h1470 := fiv fq h1468
              have h1512 := fdf fq h277 h669 h1349 h1424
              let x31 := fq.op x1 x28; have h1546 : fq.op x1 x28 = x31 := rfl
              have h1549 := fiv fq h1546
              have h1557 := fdf fq h12 h1311 h1199 h1546
              have h1578 := fcl fq h55 h1549 h1245
              have h1591 := fdf fq h147 h102 h1212 h1546
              have h1592 := fsr fq h173 h1591
              have h1593 := fiv fq h1592
              have h1617 := fdf fq h150 h746 h1268 h1546
              let x32 := fq.op x0 x31; have h1678 : fq.op x0 x31 = x32 := rfl
              have h1681 := fiv fq h1678
              have h1714 := fdf fq h13 h1424 h1557 h1678
              have h1716 := fiv fq h1714
              have h1723 := fdf fq h26 h767 h1617 h1678
              have h1725 := fiv fq h1723
              let x33 := fq.op x2 x14; have h1818 : fq.op x2 x14 = x33 := rfl
              have h1821 := fiv fq h1818
              have h1829 := fdf fq h25 h257 h277 h1818
              have h1839 := fdb fq h23 h280 h1818 h1829
              have h1841 := fdf fq h57 h1094 h312 h1818
              have h1863 := fdf fq h325 h199 h289 h1818
              have h1864 := fsr fq h343 h1863
              have h1874 := fdf fq h190 h360 h1864 h1839
              have h1883 := h356.symm
              have h1884 := fsl fq h325 h1821 h1883
              have h1885 := fsp fq h38 h1839 h1884
              have h1933 := fsp fq h1818 h1459 h518
              have h1934 := h1933.symm
              have h1936 := fdf fq h1818 h1459 h899 h838
              have h1937 := fsr fq h1934 h1936
              have h1939 := fst fq h1934 h1937
              have h1949 := fdf fq h1818 h596 h1512 h1461
              have h1950 := fsr fq h1885 h1949
              have h1951 := fiv fq h1950
              have h1958 := fdf fq h41 h530 h1951 h1839
              have h1960 := fiv fq h1958
              let x34 := fq.op x1 x33; have h1970 : fq.op x1 x33 = x34 := rfl
              have h1973 := fiv fq h1970
              have h1981 := fcp fq h12 h1970 h1839
              have h2006 := fdf fq h147 h236 h1829 h1970
              have h2007 := fsr fq h186 h2006
              have h2027 := fdf fq h58 h1311 h1841 h1970
              have h2029 := fiv fq h2027
              have h2047 := fdf fq h102 h1714 h1939 h1970
              have h2049 := fiv fq h2047
              have h2066 := fdf fq h150 h476 h1874 h1970
              let x35 := fq.op x0 x34; have h2128 : fq.op x0 x34 = x35 := rfl
              have h2131 := fiv fq h2128
              have h2149 := fcl fq h10 h2131 h1981
              have h2173 := fdf fq h26 h530 h2066 h2128
              have h2175 := fiv fq h2173
              have h2182 := fdf fq h41 h187 h2007 h2128
              have h2184 := fiv fq h2182
              let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
              have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
              have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
              have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
              have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
              have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
              have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
              have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
              have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
              have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
              have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
              have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
              have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
              have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
              have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
              have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
              have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
              have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
              have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
              have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
              have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
              have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
              have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
              have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
              have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
              have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
              have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
              have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
              have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
              have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
              have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
              have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
              have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
              have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
              have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
              have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
              have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
              refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
              · intro i; fin_cases i
                · exact m0
                · exact m1
                · exact m2
                · exact m3
              · intro i; fin_cases i
                · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h38 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h41 m3 (rc fq h73 m8 (rc fq h76 m7 (rc fq h120 m10 (rc fq h123 m9 (rc fq h187 m12 (rc fq h190 m11 (rc fq h277 m14 (rc fq h280 m13 (rc fq h360 m16 (rc fq h363 m15 (rc fq h431 m18 (rc fq h434 m17 (rc fq h530 m20 (rc fq h533 m19 (rc fq h666 m22 (rc fq h669 m21 (rc fq h767 m23 (rc fq h917 m25 (rc fq h920 m24 (rc fq h1022 m26 (rc fq h1199 m28 (rc fq h1202 m27 (rc fq h1424 m30 (rc fq h1427 m29 (rc fq h1678 m32 (rc fq h1681 m31 (rc fq h1839 m33 (rc fq h2128 m35 (rc fq h2131 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
                · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h55 m7 (rc fq h99 m9 (rc fq h15 m0 (rc fq h147 m11 (rc fq h233 m13 (rc fq h58 m2 (rc fq h221 m12 (rc fq h102 m3 (rc fq h312 m14 (rc fq h150 m5 (rc fq h223 m8 (rc fq h236 m6 (rc fq h314 m10 (rc fq h395 m17 (rc fq h476 m19 (rc fq h398 m15 (rc fq h557 m20 (rc fq h479 m16 (rc fq h559 m18 (rc fq h625 m21 (rc fq h746 m23 (rc fq h749 m22 (rc fq h1001 m26 (rc fq h929 m25 (rc fq h1004 m24 (rc fq h1311 m29 (rc fq h1546 m31 (rc fq h1314 m27 (rc fq h1714 m32 (rc fq h1549 m28 (rc fq h1716 m30 (rc fq h1970 m34 (rc fq h1973 m33 (rc fq h2149 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
                · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2 m2 (rc fq h325 m15 (rc fq h199 m12 (rc fq h28 m0 (rc fq h593 m21 (rc fq h60 m1 (rc fq h174 m11 (rc fq h835 m24 (rc fq h1094 m27 (rc fq h176 m8 (rc fq h200 m4 (rc fq h257 m13 (rc fq h1818 m33 (rc fq h328 m3 (rc fq h701 m22 (rc fq h1070 m26 (rc fq h454 m18 (rc fq h1459 m30 (rc fq h2173 m35 (rc fq h596 m6 (rc fq h703 m16 (rc fq h1723 m32 (rc fq h838 m9 (rc fq h1226 m28 (rc fq h1072 m17 (rc fq h1097 m10 (rc fq h1228 m25 (rc fq h2027 m34 (rc fq h1461 m19 (rc fq h1578 m31 (rc fq h1725 m23 (rc fq h1821 m14 (rc fq h2029 m29 (rc fq h2175 m20 (rn fq xs _))))))))))))))))))))))))))))))))))))
                · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h101 m9 (rc fq h327 m15 (rc fq h3 m3 (rc fq h289 m14 (rc fq h681 m22 (rc fq h43 m0 (rc fq h1025 m26 (rc fq h97 m8 (rc fq h104 m1 (rc fq h268 m13 (rc fq h1592 m31 (rc fq h2182 m35 (rc fq h270 m10 (rc fq h290 m4 (rc fq h330 m2 (rc fq h646 m21 (rc fq h887 m24 (rc fq h1468 m30 (rc fq h501 m19 (rc fq h1958 m33 (rc fq h648 m16 (rc fq h682 m5 (rc fq h1235 m28 (rc fq h889 m17 (rc fq h1363 m29 (rc fq h1026 m7 (rc fq h1127 m27 (rc fq h1237 m23 (rc fq h1365 m25 (rc fq h1470 m18 (rc fq h1593 m11 (rc fq h2047 m34 (rc fq h1960 m20 (rc fq h2049 m32 (rc fq h2184 m12 (rn fq xs _))))))))))))))))))))))))))))))))))))
          ·
            let x8 := fq.op x0 x7; have h72 : fq.op x0 x7 = x8 := rfl
            have h75 := fiv fq h72
            have h83 := fdf fq h10 h23 h55 h72
            have h84 := fsw fq h34 h83
            have h85 := fiv fq h83
            have h94 := fsl fq h23 h75 h69
            let x9 := fq.op x1 x3; have h97 : fq.op x1 x3 = x9 := rfl
            have h99 := fsw fq h8 h97
            have h100 := fiv fq h97
            have h102 := fiv fq h99
            have h111 := fsp fq h55 h97 h9
            have h112 := h70.symm
            have h113 := fsl fq h55 h100 h112
            have h114 := fsp fq h40 h99 h4
            rcases fq.fischer x5 x9 with h115 | h115
            ·
              let x10 := fq.op x0 x9; have h118 : fq.op x0 x9 = x10 := rfl
              have h121 := fiv fq h118
              have h141 := fcl fq h23 h121 h115
              have h143 := fsl fq h38 h121 h114
              let x11 := fq.op x1 x5; have h146 : fq.op x1 x5 = x11 := rfl
              have h148 := fsw fq h36 h146
              have h149 := fiv fq h146
              have h157 := fdf fq h12 h55 h23 h146
              have h167 := fsl fq h12 h149 h34
              have h171 := fcr fq h115
              have h172 := fcl fq h97 h149 h171
              have h174 := fdb fq h25 h60 h72 h148
              have h176 := fiv fq h174
              have h185 := fsp fq h40 h172 h167
              let x12 := fq.op x0 x11; have h186 : fq.op x0 x11 = x12 := rfl
              have h189 := fiv fq h186
              have h197 := fdf fq h10 h26 h146 h186
              have h198 := fsr fq h21 h197
              have h199 := fiv fq h198
              have h218 := fcp fq h38 h186 h172
              have h221 := fdf fq h13 h72 h157 h186
              have h223 := fiv fq h221
              let x13 := fq.op x1 x6; have h232 : fq.op x1 x6 = x13 := rfl
              have h234 := fsw fq h51 h232
              have h235 := fiv fq h232
              have h243 := fdf fq h12 h97 h38 h232
              have h255 := h71.symm
              have h256 := fsl fq h55 h235 h255
              have h264 := fcp fq h232 h223 h218
              have h265 := fcr fq h264
              have h267 := fdb fq h40 h102 h118 h234
              have h269 := fiv fq h267
              let x14 := fq.op x0 x13; have h276 : fq.op x0 x13 = x14 := rfl
              have h279 := fiv fq h276
              have h287 := fdf fq h10 h41 h232 h276
              have h288 := fsr fq h22 h287
              have h289 := fiv fq h288
              have h300 := fdf fq h38 h121 h267 h276
              have h302 := fiv fq h300
              have h310 := fdf fq h13 h118 h243 h276
              have h312 := fiv fq h310
              let x15 := fq.op x2 x3; have h324 : fq.op x2 x3 = x15 := rfl
              have h326 := fsw fq h9 h324
              have h327 := fiv fq h324
              have h329 := fiv fq h326
              have h336 := h37.symm
              have h337 := fsl fq h25 h327 h336
              have h341 := fsp fq h324 h198 h22
              have h342 := h341.symm
              have h345 := fsp fq h324 h141 h143
              have h346 := h345.symm
              have h347 := fcp fq h324 h176 h172
              have h348 := fcr fq h347
              have h352 := fsp fq h40 h326 h5
              have h354 := fsp fq h326 h288 h21
              have h355 := h354.symm
              have h356 := fcp fq h326 h267 h141
              have h357 := fcr fq h356
              let x16 := fq.op x0 x15; have h359 : fq.op x0 x15 = x16 := rfl
              have h362 := fiv fq h359
              have h372 := fdf fq h23 h38 h324 h359
              have h385 := fcl fq h72 h362 h348
              let x17 := fq.op x1 x15; have h394 : fq.op x1 x15 = x17 := rfl
              have h397 := fiv fq h394
              have h405 := fsp fq h12 h394 h337
              have h421 := fsp fq h232 h394 h352
              have h422 := fcl fq h232 h397 h357
              let x18 := fq.op x0 x17; have h430 : fq.op x0 x17 = x18 := rfl
              have h433 := fiv fq h430
              have h441 := fdf fq h10 h359 h394 h430
              have h455 := fcl fq h38 h433 h422
              have h472 := fsp fq h276 h430 h421
              let x19 := fq.op x1 x16; have h475 : fq.op x1 x16 = x19 := rfl
              have h478 := fiv fq h475
              have h486 := fdf fq h12 h394 h359 h475
              have h498 := fcl fq h55 h478 h385
              have h502 := fdf fq h146 h232 h372 h475
              let x20 := fq.op x0 x19; have h529 : fq.op x0 x19 = x20 := rfl
              have h532 := fiv fq h529
              have h556 := fdf fq h13 h430 h486 h529
              have h558 := fiv fq h556
              let x21 := fq.op x2 x6; have h592 : fq.op x2 x6 = x21 := rfl
              have h594 := fsw fq h54 h592
              have h595 := fiv fq h592
              have h597 := fiv fq h594
              have h603 := fdf fq h25 h324 h38 h592
              have h627 := fcr fq h218
              have h628 := fcl fq h198 h595 h627
              have h636 := fdb fq h40 h329 h359 h594
              have h638 := fiv fq h636
              have h647 := fdf fq h288 h636 h441 h455
              have h649 := fiv fq h647
              let x22 := fq.op x0 x21; have h667 : fq.op x0 x21 = x22 := rfl
              have h670 := fiv fq h667
              have h679 := fcl fq h10 h670 h628
              have h681 := fdf fq h23 h41 h592 h667
              have h682 := fsr fq h37 h681
              have h683 := fiv fq h682
              have h702 := fdf fq h26 h359 h603 h667
              have h704 := fiv fq h702
              let x23 := fq.op x1 x21; have h747 : fq.op x1 x21 = x23 := rfl
              have h750 := fiv fq h747
              have h759 := fdf fq h12 h747 h667 h679
              have h761 := fiv fq h759
              have h768 := fdb fq h10 h667 h747 h761
              have h770 := fdf fq h55 h232 h592 h747
              have h780 := fdf fq h72 h276 h770 h768
              let x24 := fq.op x2 x9; have h836 : fq.op x2 x9 = x24 := rfl
              have h838 := fsw fq h113 h836
              have h839 := fiv fq h836
              have h848 := fdf fq h25 h836 h118 h141
              have h850 := fiv fq h848
              have h857 := fdb fq h23 h118 h836 h850
              have h859 := fdf fq h57 h324 h97 h836
              have h891 := fdb fq h99 h329 h394 h838
              have h893 := fiv fq h891
              have h909 := fsp fq h288 h891 h405
              let x25 := fq.op x1 x24; have h913 : fq.op x1 x24 = x25 := rfl
              have h916 := fiv fq h913
              have h924 := fcp fq h12 h913 h857
              have h927 := fdf fq h55 h100 h836 h913
              have h928 := fsr fq h70 h927
              have h929 := fiv fq h928
              have h970 := fdf fq h58 h394 h859 h913
              have h972 := fiv fq h970
              have h990 := fsl fq h310 h916 h909
              let x26 := fq.op x0 x25; have h997 : fq.op x0 x25 = x26 := rfl
              have h1000 := fiv fq h997
              have h1018 := fcl fq h10 h1000 h924
              have h1031 := fdf fq h38 h72 h928 h997
              have h1053 := fsl fq h118 h1000 h990
              let x27 := fq.op x2 x13; have h1090 : fq.op x2 x13 = x27 := rfl
              have h1092 := fsw fq h256 h1090
              have h1093 := fiv fq h1090
              have h1103 := fdf fq h57 h592 h232 h1090
              have h1114 := fdf fq h324 h141 h267 h1090
              have h1115 := fsr fq h346 h1114
              have h1124 := fcr fq h357
              have h1125 := fcl fq h324 h1093 h1124
              have h1127 := fdf fq h198 h836 h243 h1090
              have h1140 := fcp fq h174 h1090 h265
              have h1145 := fdf fq h176 h1090 h502 h498
              have h1147 := fiv fq h1145
              have h1168 := fdb fq h234 h597 h747 h1092
              have h1177 := fdf fq h1031 h302 h780 h1168
              have h1178 := fsr fq h1053 h1177
              let x28 := fq.op x0 x27; have h1198 : fq.op x0 x27 = x28 := rfl
              have h1201 := fiv fq h1198
              have h1225 := fdf fq h41 h768 h1168 h1198
              have h1227 := fiv fq h1225
              have h1245 := fdf fq h75 h529 h1147 h1198
              have h1254 := fdf fq h118 h1000 h1178 h1198
              have h1265 := fdf fq h121 h359 h1115 h1198
              have h1277 := fdf fq h189 h857 h1127 h1198
              let x29 := fq.op x1 x27; have h1310 : fq.op x1 x27 = x29 := rfl
              have h1313 := fiv fq h1310
              have h1323 := fdf fq h55 h235 h1090 h1310
              have h1324 := fsr fq h71 h1323
              have h1338 := fcl fq h146 h1313 h1140
              have h1350 := fdf fq h58 h747 h1103 h1310
              have h1352 := fiv fq h1350
              have h1370 := fdf fq h100 h1018 h1178 h1310
              have h1372 := fiv fq h1370
              let x30 := fq.op x0 x29; have h1423 : fq.op x0 x29 = x30 := rfl
              have h1426 := fiv fq h1423
              have h1455 := fcl fq h23 h1426 h1338
              have h1468 := fdf fq h41 h72 h1324 h1423
              have h1470 := fiv fq h1468
              let x31 := fq.op x1 x28; have h1545 : fq.op x1 x28 = x31 := rfl
              have h1548 := fiv fq h1545
              have h1556 := fdf fq h12 h1310 h1198 h1545
              have h1594 := fdf fq h58 h558 h1245 h1545
              have h1596 := fiv fq h1594
              have h1615 := fdf fq h100 h475 h1265 h1545
              have h1617 := fiv fq h1615
              have h1624 := fdf fq h310 h916 h1254 h1545
              have h1634 := fdf fq h149 h913 h1277 h1545
              let x32 := fq.op x0 x31; have h1677 : fq.op x0 x31 = x32 := rfl
              have h1680 := fiv fq h1677
              have h1721 := fdf fq h13 h1423 h1556 h1677
              have h1723 := fiv fq h1721
              have h1730 := fdf fq h26 h997 h1634 h1677
              have h1732 := fiv fq h1730
              let x33 := fq.op x2 x14; have h1817 : fq.op x2 x14 = x33 := rfl
              have h1820 := fiv fq h1817
              have h1828 := fdf fq h25 h1090 h276 h1817
              have h1839 := fdf fq h57 h141 h310 h1817
              have h1849 := fdb fq h55 h312 h1817 h1839
              have h1862 := fdf fq h324 h198 h288 h1817
              have h1863 := fsr fq h342 h1862
              have h1873 := fdf fq h223 h394 h1863 h1849
              have h1882 := h355.symm
              have h1883 := fsl fq h324 h1820 h1882
              have h1884 := fsp fq h97 h1849 h1883
              have h1911 := fsp fq h1817 h1594 h472
              have h1912 := h1911.symm
              have h1914 := fdf fq h1817 h1594 h649 h595
              have h1915 := fsr fq h1912 h1914
              have h1917 := fst fq h1912 h1915
              have h1948 := fdf fq h1817 h839 h1624 h1596
              have h1949 := fsr fq h1884 h1948
              have h1950 := fiv fq h1949
              have h1957 := fdf fq h100 h556 h1950 h1849
              have h1959 := fiv fq h1957
              let x34 := fq.op x0 x33; have h1969 : fq.op x0 x33 = x34 := rfl
              have h1972 := fiv fq h1969
              have h1983 := fdf fq h23 h279 h1817 h1969
              have h2005 := fdf fq h26 h1198 h1828 h1969
              have h2007 := fiv fq h2005
              have h2014 := fdf fq h41 h1677 h1917 h1969
              have h2016 := fiv fq h2014
              have h2034 := fdf fq h75 h430 h1873 h1969
              let x35 := fq.op x1 x34; have h2127 : fq.op x1 x34 = x35 := rfl
              have h2130 := fiv fq h2127
              have h2138 := fdf fq h12 h1849 h1969 h2127
              have h2148 := fdb fq h10 h1972 h2127 h2138
              have h2194 := fdf fq h146 h235 h1983 h2127
              have h2195 := fsr fq h185 h2194
              have h2203 := fdf fq h41 h186 h2195 h2148
              have h2205 := fiv fq h2203
              have h2232 := fdf fq h58 h556 h2034 h2127
              have h2234 := fiv fq h2232
              let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
              have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
              have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
              have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
              have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
              have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
              have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
              have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
              have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
              have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
              have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
              have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
              have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
              have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
              have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
              have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
              have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
              have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
              have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
              have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
              have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
              have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
              have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
              have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
              have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
              have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
              have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
              have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
              have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
              have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
              have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
              have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
              have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
              have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
              have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
              have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
              have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
              refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
              · intro i; fin_cases i
                · exact m0
                · exact m1
                · exact m2
                · exact m3
              · intro i; fin_cases i
                · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h38 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h41 m3 (rc fq h72 m8 (rc fq h75 m7 (rc fq h118 m10 (rc fq h121 m9 (rc fq h186 m12 (rc fq h189 m11 (rc fq h276 m14 (rc fq h279 m13 (rc fq h359 m16 (rc fq h362 m15 (rc fq h430 m18 (rc fq h433 m17 (rc fq h529 m20 (rc fq h532 m19 (rc fq h667 m22 (rc fq h670 m21 (rc fq h768 m23 (rc fq h857 m24 (rc fq h997 m26 (rc fq h1000 m25 (rc fq h1198 m28 (rc fq h1201 m27 (rc fq h1423 m30 (rc fq h1426 m29 (rc fq h1677 m32 (rc fq h1680 m31 (rc fq h1969 m34 (rc fq h1972 m33 (rc fq h2148 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
                · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h55 m7 (rc fq h97 m9 (rc fq h15 m0 (rc fq h146 m11 (rc fq h232 m13 (rc fq h58 m2 (rc fq h221 m12 (rc fq h100 m3 (rc fq h310 m14 (rc fq h149 m5 (rc fq h223 m8 (rc fq h235 m6 (rc fq h312 m10 (rc fq h394 m17 (rc fq h475 m19 (rc fq h397 m15 (rc fq h556 m20 (rc fq h478 m16 (rc fq h558 m18 (rc fq h747 m23 (rc fq h679 m22 (rc fq h750 m21 (rc fq h913 m25 (rc fq h916 m24 (rc fq h1018 m26 (rc fq h1310 m29 (rc fq h1545 m31 (rc fq h1313 m27 (rc fq h1721 m32 (rc fq h1548 m28 (rc fq h1723 m30 (rc fq h1849 m33 (rc fq h2127 m35 (rc fq h2130 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
                · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2 m2 (rc fq h324 m15 (rc fq h198 m12 (rc fq h28 m0 (rc fq h592 m21 (rc fq h60 m1 (rc fq h174 m11 (rc fq h836 m24 (rc fq h141 m10 (rc fq h176 m8 (rc fq h199 m4 (rc fq h1090 m27 (rc fq h1817 m33 (rc fq h327 m3 (rc fq h702 m22 (rc fq h970 m25 (rc fq h1594 m31 (rc fq h498 m19 (rc fq h2232 m35 (rc fq h595 m6 (rc fq h704 m16 (rc fq h1350 m29 (rc fq h839 m9 (rc fq h972 m17 (rc fq h1730 m32 (rc fq h1093 m13 (rc fq h2005 m34 (rc fq h1352 m23 (rc fq h1455 m30 (rc fq h1596 m18 (rc fq h1732 m26 (rc fq h1820 m14 (rc fq h2007 m28 (rc fq h2234 m20 (rn fq xs _))))))))))))))))))))))))))))))))))))
                · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h99 m9 (rc fq h326 m15 (rc fq h3 m3 (rc fq h288 m14 (rc fq h682 m22 (rc fq h43 m0 (rc fq h928 m25 (rc fq h1468 m30 (rc fq h102 m1 (rc fq h267 m13 (rc fq h172 m11 (rc fq h2203 m35 (rc fq h269 m10 (rc fq h289 m4 (rc fq h329 m2 (rc fq h636 m21 (rc fq h891 m24 (rc fq h455 m18 (rc fq h1615 m31 (rc fq h1957 m33 (rc fq h638 m16 (rc fq h683 m5 (rc fq h1225 m28 (rc fq h893 m17 (rc fq h929 m7 (rc fq h1370 m29 (rc fq h1125 m27 (rc fq h1227 m23 (rc fq h1372 m26 (rc fq h1470 m8 (rc fq h1617 m19 (rc fq h2014 m34 (rc fq h1959 m20 (rc fq h2016 m32 (rc fq h2205 m12 (rn fq xs _))))))))))))))))))))))))))))))))))))
            ·
              rcases fq.fischer x8 x9 with h116 | h116
              ·
                let x10 := fq.op x0 x9; have h118 : fq.op x0 x9 = x10 := rfl
                have h121 := fiv fq h118
                have h129 := fdf fq h10 h38 h97 h118
                have h141 := fsl fq h23 h121 h115
                have h144 := fcl fq h72 h121 h116
                let x11 := fq.op x1 x5; have h146 : fq.op x1 x5 = x11 := rfl
                have h148 := fsw fq h36 h146
                have h149 := fiv fq h146
                have h157 := fdf fq h12 h55 h23 h146
                have h159 := fiv fq h157
                have h170 := fsp fq h97 h146 h37
                have h171 := h115.symm
                have h172 := fsl fq h97 h149 h171
                have h173 := fdb fq h25 h60 h72 h148
                have h175 := fiv fq h173
                have h183 := fcr fq h144
                have h184 := fcl fq h129 h159 h183
                let x12 := fq.op x0 x11; have h186 : fq.op x0 x11 = x12 := rfl
                have h189 := fiv fq h186
                have h197 := fdf fq h10 h26 h146 h186
                have h198 := fsr fq h21 h197
                have h199 := fiv fq h198
                have h219 := fcl fq h38 h189 h184
                have h221 := fdf fq h13 h72 h157 h186
                have h223 := fiv fq h221
                let x13 := fq.op x1 x6; have h232 : fq.op x1 x6 = x13 := rfl
                have h234 := fsw fq h51 h232
                have h235 := fiv fq h232
                have h243 := fdf fq h12 h97 h38 h232
                have h255 := h71.symm
                have h256 := fsl fq h55 h235 h255
                have h259 := fsp fq h146 h232 h52
                have h260 := fcr fq h184
                have h261 := fcl fq h146 h235 h260
                have h267 := fdb fq h40 h102 h118 h234
                have h269 := fiv fq h267
                let x14 := fq.op x0 x13; have h276 : fq.op x0 x13 = x14 := rfl
                have h279 := fiv fq h276
                have h287 := fdf fq h10 h41 h232 h276
                have h288 := fsr fq h22 h287
                have h289 := fiv fq h288
                have h299 := fcl fq h23 h279 h261
                have h301 := fdf fq h38 h121 h267 h276
                have h311 := fdf fq h13 h118 h243 h276
                have h313 := fiv fq h311
                let x15 := fq.op x2 x3; have h324 : fq.op x2 x3 = x15 := rfl
                have h326 := fsw fq h9 h324
                have h327 := fiv fq h324
                have h329 := fiv fq h326
                have h341 := fsp fq h324 h198 h22
                have h342 := h341.symm
                have h343 := fdf fq h324 h198 h288 h299
                have h344 := fsr fq h342 h343
                have h345 := fiv fq h344
                have h356 := fcp fq h324 h199 h219
                have h357 := fcr fq h356
                have h361 := fsp fq h326 h267 h141
                have h362 := h361.symm
                have h363 := fsp fq h326 h269 h256
                have h364 := h363.symm
                let x16 := fq.op x0 x15; have h365 : fq.op x0 x15 = x16 := rfl
                have h368 := fiv fq h365
                have h377 := fcl fq h10 h368 h357
                have h397 := fdf fq h189 h279 h345 h365
                have h398 := fsw fq h259 h397
                have h404 := h259.symm
                have h405 := fls fq h404 h398
                let x17 := fq.op x1 x15; have h407 : fq.op x1 x15 = x17 := rfl
                have h410 := fiv fq h407
                have h419 := fdf fq h12 h407 h365 h377
                have h421 := fiv fq h419
                have h428 := fdb fq h10 h365 h407 h421
                let x18 := fq.op x2 x6; have h458 : fq.op x2 x6 = x18 := rfl
                have h460 := fsw fq h54 h458
                have h461 := fiv fq h458
                have h469 := fdf fq h25 h324 h38 h458
                have h490 := fcp fq h458 h175 h184
                have h491 := fcr fq h490
                have h495 := fdb fq h40 h329 h365 h460
                have h497 := fiv fq h495
                have h504 := fcp fq h99 h495 h377
                have h507 := fsl fq h267 h497 h405
                let x19 := fq.op x0 x18; have h509 : fq.op x0 x18 = x19 := rfl
                have h512 := fiv fq h509
                have h522 := fdf fq h23 h41 h458 h509
                have h523 := fsr fq h37 h522
                have h524 := fiv fq h523
                have h543 := fdf fq h26 h365 h469 h509
                have h545 := fiv fq h543
                have h553 := fcl fq h72 h512 h491
                let x20 := fq.op x1 x18; have h563 : fq.op x1 x18 = x20 := rfl
                have h566 := fiv fq h563
                have h587 := fdf fq h97 h377 h495 h563
                have h597 := fcl fq h97 h566 h504
                have h614 := fsp fq h311 h563 h507
                let x21 := fq.op x0 x20; have h618 : fq.op x0 x20 = x21 := rfl
                have h621 := fiv fq h618
                have h656 := fdf fq h118 h368 h587 h618
                have h679 := fsl fq h276 h621 h614
                let x22 := fq.op x1 x19; have h682 : fq.op x1 x19 = x22 := rfl
                have h685 := fiv fq h682
                have h693 := fdf fq h12 h563 h509 h682
                have h714 := fcl fq h55 h685 h553
                have h716 := fdf fq h97 h146 h523 h682
                let x23 := fq.op x0 x22; have h755 : fq.op x0 x22 = x23 := rfl
                have h758 := fiv fq h755
                have h782 := fdf fq h13 h618 h693 h755
                have h784 := fiv fq h782
                let x24 := fq.op x2 x9; have h837 : fq.op x2 x9 = x24 := rfl
                have h839 := fsw fq h113 h837
                have h840 := fiv fq h837
                have h850 := fdf fq h57 h324 h97 h837
                have h866 := fsp fq h458 h837 h114
                have h867 := fdf fq h458 h837 h301 h299
                have h870 := fst fq h866 h867
                have h874 := fcr fq h504
                have h875 := fcl fq h458 h840 h874
                have h877 := fcp fq h173 h837 h116
                have h879 := h170.symm
                have h880 := fsl fq h173 h840 h879
                have h881 := fdf fq h837 h175 h716 h714
                have h882 := fsr fq h880 h881
                have h883 := fiv fq h882
                have h894 := fdb fq h99 h329 h407 h839
                have h896 := fiv fq h894
                let x25 := fq.op x0 x24; have h917 : fq.op x0 x24 = x25 := rfl
                have h920 := fiv fq h917
                have h941 := fdf fq h38 h428 h894 h917
                have h951 := fcl fq h38 h920 h875
                have h964 := fdf fq h75 h755 h883 h917
                have h979 := fdf fq h279 h509 h870 h917
                let x26 := fq.op x1 x24; have h1002 : fq.op x1 x24 = x26 := rfl
                have h1005 := fiv fq h1002
                have h1015 := fdf fq h55 h100 h837 h1002
                have h1016 := fsr fq h70 h1015
                have h1017 := fiv fq h1016
                have h1037 := fcl fq h146 h1005 h877
                have h1042 := fdf fq h58 h407 h850 h1002
                have h1044 := fiv fq h1042
                let x27 := fq.op x0 x26; have h1089 : fq.op x0 x26 = x27 := rfl
                have h1092 := fiv fq h1089
                have h1121 := fcl fq h23 h1092 h1037
                let x28 := fq.op x1 x25; have h1184 : fq.op x1 x25 = x28 := rfl
                have h1187 := fiv fq h1184
                have h1195 := fdf fq h12 h1002 h917 h1184
                have h1222 := fdf fq h232 h410 h941 h1184
                have h1233 := fdf fq h58 h784 h964 h1184
                have h1235 := fiv fq h1233
                have h1255 := fdf fq h235 h682 h979 h1184
                let x29 := fq.op x0 x28; have h1289 : fq.op x0 x28 = x29 := rfl
                have h1292 := fiv fq h1289
                have h1324 := fdf fq h13 h1089 h1195 h1289
                have h1326 := fiv fq h1324
                have h1333 := fdf fq h41 h755 h1255 h1289
                have h1335 := fiv fq h1333
                let x30 := fq.op x2 x10; have h1402 : fq.op x2 x10 = x30 := rfl
                have h1405 := fiv fq h1402
                have h1413 := fdf fq h25 h837 h118 h1402
                have h1425 := fdf fq h57 h1402 h311 h299
                have h1427 := fiv fq h1425
                have h1434 := fdb fq h55 h311 h1402 h1427
                have h1449 := h364.symm
                have h1450 := fsl fq h324 h1405 h1449
                have h1452 := fdf fq h198 h458 h129 h1402
                have h1463 := fdf fq h223 h563 h1452 h1434
                have h1475 := fdf fq h1402 h327 h656 h1233
                have h1476 := fsr fq h1450 h1475
                have h1477 := fiv fq h1476
                have h1520 := fdf fq h40 h1477 h1289 h1335
                have h1522 := fiv fq h1520
                have h1527 := fdf fq h232 h784 h1522 h1434
                let x31 := fq.op x0 x30; have h1534 : fq.op x0 x30 = x31 := rfl
                have h1537 := fiv fq h1534
                have h1548 := fdf fq h23 h121 h1402 h1534
                have h1570 := fdf fq h26 h917 h1413 h1534
                have h1572 := fiv fq h1570
                have h1579 := fdf fq h41 h758 h1522 h1534
                have h1581 := fiv fq h1579
                have h1599 := fdf fq h75 h618 h1463 h1534
                let x32 := fq.op x1 x31; have h1672 : fq.op x1 x31 = x32 := rfl
                have h1675 := fiv fq h1672
                have h1683 := fdf fq h12 h1434 h1534 h1672
                have h1693 := fdb fq h10 h1537 h1672 h1683
                have h1739 := fdf fq h146 h100 h1548 h1672
                have h1740 := fsr fq h172 h1739
                have h1741 := fiv fq h1740
                have h1777 := fdf fq h58 h782 h1599 h1672
                have h1779 := fiv fq h1777
                let x33 := fq.op x2 x13; have h1819 : fq.op x2 x13 = x33 := rfl
                have h1822 := fiv fq h1819
                have h1831 := fdf fq h25 h1819 h276 h299
                have h1833 := fiv fq h1831
                have h1840 := fdb fq h23 h276 h1819 h1833
                have h1842 := fdf fq h57 h458 h232 h1819
                have h1884 := h362.symm
                have h1885 := fsl fq h324 h1822 h1884
                have h1887 := fdf fq h198 h837 h243 h1819
                have h1898 := fdf fq h189 h917 h1887 h1840
                have h1910 := fdf fq h1819 h327 h1222 h1235
                have h1911 := fsr fq h1885 h1910
                have h1912 := fiv fq h1911
                have h1946 := fsp fq h1819 h1233 h679
                have h1947 := h1946.symm
                have h1949 := fdf fq h1819 h1233 h1527 h1405
                have h1950 := fsr fq h1947 h1949
                have h1952 := fst fq h1947 h1950
                have h1955 := fdf fq h121 h1289 h1952 h1840
                let x34 := fq.op x1 x33; have h1968 : fq.op x1 x33 = x34 := rfl
                have h1971 := fiv fq h1968
                have h1979 := fcp fq h12 h1968 h1840
                have h1982 := fdf fq h55 h235 h1819 h1968
                have h1983 := fsr fq h71 h1982
                have h2025 := fdf fq h58 h563 h1842 h1968
                have h2027 := fiv fq h2025
                have h2045 := fdf fq h100 h1326 h1955 h1968
                have h2047 := fiv fq h2045
                have h2064 := fdf fq h149 h1184 h1898 h1968
                let x35 := fq.op x0 x34; have h2126 : fq.op x0 x34 = x35 := rfl
                have h2129 := fiv fq h2126
                have h2147 := fcl fq h10 h2129 h1979
                have h2171 := fdf fq h26 h1289 h2064 h2126
                have h2173 := fiv fq h2171
                have h2180 := fdf fq h41 h72 h1983 h2126
                have h2182 := fiv fq h2180
                let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35]
                have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
                have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
                have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
                have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
                have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
                have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
                have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
                have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
                have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
                have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
                have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
                have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
                have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
                have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
                have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
                have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
                have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
                have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
                have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
                have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
                have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
                have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
                have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
                have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
                have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
                have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
                have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
                have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
                have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
                have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
                have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
                have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
                have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
                have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
                have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
                have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
                refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
                · intro i; fin_cases i
                  · exact m0
                  · exact m1
                  · exact m2
                  · exact m3
                · intro i; fin_cases i
                  · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h38 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h41 m3 (rc fq h72 m8 (rc fq h75 m7 (rc fq h118 m10 (rc fq h121 m9 (rc fq h186 m12 (rc fq h189 m11 (rc fq h276 m14 (rc fq h279 m13 (rc fq h365 m16 (rc fq h368 m15 (rc fq h428 m17 (rc fq h509 m19 (rc fq h512 m18 (rc fq h618 m21 (rc fq h621 m20 (rc fq h755 m23 (rc fq h758 m22 (rc fq h917 m25 (rc fq h920 m24 (rc fq h1089 m27 (rc fq h1092 m26 (rc fq h1289 m29 (rc fq h1292 m28 (rc fq h1534 m31 (rc fq h1537 m30 (rc fq h1693 m32 (rc fq h1840 m33 (rc fq h2126 m35 (rc fq h2129 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
                  · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h55 m7 (rc fq h97 m9 (rc fq h15 m0 (rc fq h146 m11 (rc fq h232 m13 (rc fq h58 m2 (rc fq h221 m12 (rc fq h100 m3 (rc fq h311 m14 (rc fq h149 m5 (rc fq h223 m8 (rc fq h235 m6 (rc fq h313 m10 (rc fq h407 m17 (rc fq h377 m16 (rc fq h410 m15 (rc fq h563 m20 (rc fq h682 m22 (rc fq h566 m18 (rc fq h782 m23 (rc fq h685 m19 (rc fq h784 m21 (rc fq h1002 m26 (rc fq h1184 m28 (rc fq h1005 m24 (rc fq h1324 m29 (rc fq h1187 m25 (rc fq h1326 m27 (rc fq h1434 m30 (rc fq h1672 m32 (rc fq h1675 m31 (rc fq h1968 m34 (rc fq h1971 m33 (rc fq h2147 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
                  · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2 m2 (rc fq h324 m15 (rc fq h198 m12 (rc fq h28 m0 (rc fq h458 m18 (rc fq h60 m1 (rc fq h173 m11 (rc fq h837 m24 (rc fq h1402 m30 (rc fq h175 m8 (rc fq h199 m4 (rc fq h1819 m33 (rc fq h299 m14 (rc fq h327 m3 (rc fq h543 m19 (rc fq h1042 m26 (rc fq h461 m6 (rc fq h545 m16 (rc fq h2025 m34 (rc fq h1233 m28 (rc fq h714 m22 (rc fq h1777 m32 (rc fq h840 m9 (rc fq h1570 m31 (rc fq h1044 m17 (rc fq h1121 m27 (rc fq h1235 m21 (rc fq h2171 m35 (rc fq h1405 m10 (rc fq h1572 m25 (rc fq h1779 m23 (rc fq h1822 m13 (rc fq h2027 m20 (rc fq h2173 m29 (rn fq xs _))))))))))))))))))))))))))))))))))))
                  · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h99 m9 (rc fq h326 m15 (rc fq h3 m3 (rc fq h288 m14 (rc fq h523 m19 (rc fq h43 m0 (rc fq h1016 m26 (rc fq h2180 m35 (rc fq h102 m1 (rc fq h267 m13 (rc fq h1740 m32 (rc fq h219 m12 (rc fq h269 m10 (rc fq h289 m4 (rc fq h329 m2 (rc fq h495 m18 (rc fq h894 m24 (rc fq h497 m16 (rc fq h524 m5 (rc fq h597 m20 (rc fq h1912 m33 (rc fq h1579 m31 (rc fq h1333 m29 (rc fq h896 m17 (rc fq h951 m25 (rc fq h1017 m7 (rc fq h2045 m34 (rc fq h1477 m30 (rc fq h1335 m23 (rc fq h1476 m28 (rc fq h1581 m22 (rc fq h1741 m11 (rc fq h1911 m21 (rc fq h2047 m27 (rc fq h2182 m8 (rn fq xs _))))))))))))))))))))))))))))))))))))
              ·
                let x10 := fq.op x0 x9; have h117 : fq.op x0 x9 = x10 := rfl
                have h120 := fiv fq h117
                have h128 := fdf fq h10 h38 h97 h117
                have h129 := fsw fq h49 h128
                have h130 := fiv fq h128
                have h132 := fiv fq h129
                have h139 := fsp fq h23 h117 h113
                have h140 := fsl fq h23 h120 h115
                have h141 := fsl fq h38 h120 h114
                have h142 := fsp fq h72 h117 h111
                have h143 := fsl fq h72 h120 h116
                let x11 := fq.op x1 x5; have h144 : fq.op x1 x5 = x11 := rfl
                have h146 := fsw fq h36 h144
                have h147 := fiv fq h144
                have h155 := fdf fq h12 h55 h23 h144
                have h157 := fiv fq h155
                have h168 := fsp fq h97 h144 h37
                have h169 := h115.symm
                have h170 := fsl fq h97 h147 h169
                have h171 := fdb fq h25 h60 h72 h146
                have h172 := fsw fq h94 h171
                have h173 := fiv fq h171
                have h175 := fiv fq h172
                have h181 := h143.symm
                have h182 := fsl fq h128 h157 h181
                let x12 := fq.op x0 x11; have h183 : fq.op x0 x11 = x12 := rfl
                have h186 := fiv fq h183
                have h194 := fdf fq h10 h26 h144 h183
                have h195 := fsr fq h21 h194
                have h196 := fiv fq h195
                have h215 := fsp fq h38 h183 h170
                have h216 := fsl fq h38 h186 h182
                have h217 := fdf fq h13 h72 h155 h183
                have h219 := fiv fq h217
                have h226 := fsp fq h117 h183 h168
                let x13 := fq.op x1 x6; have h228 : fq.op x1 x6 = x13 := rfl
                have h230 := fsw fq h51 h228
                have h231 := fiv fq h228
                have h239 := fdf fq h12 h97 h38 h228
                have h251 := h71.symm
                have h252 := fsl fq h55 h231 h251
                have h256 := h182.symm
                have h257 := fsl fq h144 h231 h256
                have h262 := fdb fq h40 h102 h117 h230
                have h263 := fsw fq h141 h262
                have h264 := fiv fq h262
                have h266 := fiv fq h263
                let x14 := fq.op x0 x13; have h271 : fq.op x0 x13 = x14 := rfl
                have h274 := fiv fq h271
                have h282 := fdf fq h10 h41 h228 h271
                have h283 := fsr fq h22 h282
                have h284 := fiv fq h283
                have h295 := fdf fq h38 h120 h262 h271
                have h297 := fiv fq h295
                have h305 := fdf fq h13 h117 h239 h271
                have h307 := fiv fq h305
                let x15 := fq.op x2 x3; have h318 : fq.op x2 x3 = x15 := rfl
                have h320 := fsw fq h9 h318
                have h321 := fiv fq h318
                have h323 := fiv fq h320
                have h329 := fsp fq h25 h318 h6
                have h330 := h37.symm
                have h331 := fsl fq h25 h321 h330
                have h332 := fsp fq h57 h318 h8
                have h333 := h70.symm
                have h334 := fsl fq h57 h321 h333
                have h335 := fsp fq h318 h195 h22
                have h336 := h335.symm
                have h341 := fsp fq h318 h196 h216
                have h342 := h341.symm
                have h344 := fsp fq h99 h320 h7
                let x16 := fq.op x0 x15; have h351 : fq.op x0 x15 = x16 := rfl
                have h353 := fsw fq h331 h351
                have h354 := fiv fq h351
                have h362 := fsp fq h10 h351 h334
                have h363 := fsl fq h10 h354 h342
                have h364 := fdf fq h23 h38 h318 h351
                have h365 := fsw fq h52 h364
                have h374 := fsl fq h23 h354 h329
                have h378 := fsp fq h117 h351 h344
                have h381 := fsl fq h183 h354 h336
                let x17 := fq.op x1 x15; have h384 : fq.op x1 x15 = x17 := rfl
                have h386 := fsw fq h334 h384
                have h387 := fiv fq h384
                have h389 := fiv fq h386
                have h395 := fsp fq h12 h384 h331
                have h397 := fdf fq h55 h97 h318 h384
                have h398 := fsw fq h111 h397
                have h407 := fsl fq h55 h387 h332
                have h409 := fsp fq h144 h384 h329
                have h417 := fsp fq h353 h386 h4
                let x18 := fq.op x0 x17; have h418 : fq.op x0 x17 = x18 := rfl
                have h421 := fiv fq h418
                have h429 := fdf fq h10 h351 h384 h418
                have h440 := fsp fq h23 h418 h407
                have h444 := fdf fq h72 h117 h397 h418
                have h456 := fsp fq h183 h418 h409
                let x19 := fq.op x1 x16; have h461 : fq.op x1 x16 = x19 := rfl
                have h463 := fsw fq h363 h461
                have h464 := fiv fq h461
                have h472 := fdf fq h12 h384 h351 h461
                have h483 := fsp fq h55 h461 h374
                have h487 := fdf fq h144 h228 h364 h461
                have h497 := fsl fq h144 h464 h381
                have h501 := fsp fq h305 h461 h378
                have h503 := h417.symm
                have h504 := fsl fq h384 h464 h503
                have h506 := fdb fq h353 h389 h418 h463
                have h508 := fiv fq h506
                let x20 := fq.op x0 x19; have h513 : fq.op x0 x19 = x20 := rfl
                have h516 := fiv fq h513
                have h524 := fdf fq h10 h354 h461 h513
                have h525 := fsw fq h342 h524
                have h536 := fsl fq h23 h516 h497
                have h539 := fdf fq h13 h418 h472 h513
                have h541 := fiv fq h539
                let x21 := fq.op x2 x6; have h574 : fq.op x2 x6 = x21 := rfl
                have h576 := fsw fq h54 h574
                have h577 := fiv fq h574
                have h579 := fiv fq h576
                have h585 := fdf fq h25 h318 h38 h574
                have h586 := fsw fq h329 h585
                have h595 := fsl fq h25 h577 h52
                have h597 := h71.symm
                have h598 := fsl fq h57 h577 h597
                have h602 := h215.symm
                have h603 := fsl fq h195 h577 h602
                have h608 := fdb fq h40 h323 h351 h576
                have h610 := fiv fq h608
                have h617 := fsp fq h99 h608 h363
                have h618 := fsp fq h283 h608 h362
                have h623 := fsp fq h586 h506 h440
                have h624 := h623.symm
                have h625 := fsp fq h586 h508 h497
                have h626 := h625.symm
                let x22 := fq.op x0 x21; have h627 : fq.op x0 x21 = x22 := rfl
                have h629 := fsw fq h595 h627
                have h630 := fiv fq h627
                have h639 := fsl fq h10 h630 h603
                have h640 := fdf fq h23 h41 h574 h627
                have h641 := fsr fq h37 h640
                have h642 := fiv fq h641
                have h651 := fdf fq h38 h354 h608 h627
                have h661 := fdf fq h26 h351 h585 h627
                have h663 := fiv fq h661
                let x23 := fq.op x1 x21; have h682 : fq.op x1 x21 = x23 := rfl
                have h684 := fsw fq h598 h682
                have h685 := fiv fq h682
                have h687 := fiv fq h684
                have h693 := fsp fq h12 h682 h595
                have h706 := fdf fq h97 h461 h608 h682
                have h717 := fdf fq h144 h384 h585 h682
                let x24 := fq.op x0 x23; have h738 : fq.op x0 x23 = x24 := rfl
                have h741 := fiv fq h738
                have h749 := fdf fq h10 h627 h682 h738
                have h775 := fdf fq h117 h513 h706 h738
                have h786 := fdf fq h183 h418 h717 h738
                let x25 := fq.op x1 x22; have h803 : fq.op x1 x22 = x25 := rfl
                have h805 := fsw fq h639 h803
                have h806 := fiv fq h803
                have h814 := fdf fq h12 h682 h627 h803
                have h821 := fls fq h693 h814
                have h825 := fdf fq h55 h461 h661 h803
                have h827 := fiv fq h825
                have h836 := fdf fq h97 h144 h641 h803
                have h838 := fiv fq h836
                have h848 := fdf fq h228 h384 h651 h803
                have h870 := fdb fq h629 h687 h738 h805
                let x26 := fq.op x0 x25; have h877 : fq.op x0 x25 = x26 := rfl
                have h880 := fiv fq h877
                have h888 := fdf fq h10 h630 h803 h877
                have h889 := fsw fq h603 h888
                have h898 := fsl fq h10 h880 h821
                have h903 := fdf fq h13 h738 h814 h877
                have h905 := fiv fq h903
                have h935 := fdf fq h271 h418 h848 h877
                let x27 := fq.op x2 x9; have h960 : fq.op x2 x9 = x27 := rfl
                have h962 := fsw fq h113 h960
                have h963 := fiv fq h960
                have h972 := fsl fq h25 h963 h115
                have h973 := fdf fq h57 h318 h97 h960
                have h974 := fsw fq h332 h973
                have h983 := fsl fq h57 h963 h111
                have h999 := fdb fq h99 h323 h384 h962
                have h1001 := fiv fq h999
                have h1008 := fsp fq h283 h999 h395
                have h1012 := fsp fq h973 h825 h504
                have h1013 := h1012.symm
                have h1016 := fsp fq h525 h974 h66
                have h1017 := fsp fq h974 h508 h483
                have h1018 := h1017.symm
                rcases fq.fischer x24 x27 with h1019 | h1019
                ·
                  let x28 := fq.op x0 x27; have h1022 : fq.op x0 x27 = x28 := rfl
                  have h1025 := fiv fq h1022
                  have h1046 := fdf fq h38 h418 h999 h1022
                  have h1080 := fcl fq h738 h1025 h1019
                  have h1082 := fsp fq h877 h1022 h1013
                  let x29 := fq.op x1 x27; have h1084 : fq.op x1 x27 = x29 := rfl
                  have h1097 := fdf fq h55 h100 h960 h1084
                  have h1098 := fsr fq h70 h1097
                  have h1099 := fiv fq h1098
                  have h1122 := fdf fq h58 h384 h973 h1084
                  have h1124 := fiv fq h1122
                  let x30 := fq.op x0 x29; have h1147 : fq.op x0 x29 = x30 := rfl
                  have h1169 := fdf fq h23 h418 h1122 h1147
                  let x31 := fq.op x1 x28; have h1219 : fq.op x1 x28 = x31 := rfl
                  have h1222 := fiv fq h1219
                  have h1230 := fdf fq h12 h1084 h1022 h1219
                  have h1232 := fiv fq h1230
                  have h1289 := fsl fq h903 h1222 h1082
                  let x32 := fq.op x0 x31; have h1300 : fq.op x0 x31 = x32 := rfl
                  have h1303 := fiv fq h1300
                  have h1311 := fdf fq h10 h1025 h1219 h1300
                  have h1313 := fiv fq h1311
                  have h1326 := fdf fq h13 h1147 h1230 h1300
                  have h1328 := fiv fq h1326
                  have h1377 := fsl fq h738 h1303 h1289
                  let x33 := fq.op x2 x10; have h1390 : fq.op x2 x10 = x33 := rfl
                  have h1393 := fiv fq h1390
                  have h1401 := fdf fq h25 h960 h117 h1390
                  have h1411 := fsl fq h25 h1393 h139
                  have h1413 := fsl fq h57 h1393 h143
                  have h1414 := fsp fq h318 h1390 h141
                  have h1417 := fdf fq h195 h574 h128 h1390
                  have h1427 := h226.symm
                  have h1428 := fsl fq h195 h1393 h1427
                  have h1448 := fdb fq h576 h132 h1390 h889
                  have h1450 := fiv fq h1448
                  have h1459 := fdf fq h297 h1046 h935 h1450
                  have h1461 := fiv fq h1459
                  have h1468 := fcl fq h706 h1461 h1080
                  let x34 := fq.op x0 x33; have h1476 : fq.op x0 x33 = x34 := rfl
                  have h1478 := fsw fq h1411 h1476
                  have h1479 := fiv fq h1476
                  have h1488 := fsl fq h10 h1479 h1428
                  have h1489 := fdf fq h23 h120 h1390 h1476
                  have h1502 := fdf fq h26 h1022 h1401 h1476
                  have h1504 := fiv fq h1502
                  have h1511 := fdf fq h41 h880 h1450 h1476
                  have h1513 := fiv fq h1511
                  let x35 := fq.op x1 x33; have h1560 : fq.op x1 x33 = x35 := rfl
                  have h1562 := fsw fq h1413 h1560
                  have h1563 := fiv fq h1560
                  have h1565 := fiv fq h1562
                  have h1597 := fdf fq h228 h905 h1450 h1560
                  have h1610 := fdf fq h100 h1219 h1459 h1560
                  have h1620 := fdf fq h219 h682 h1417 h1560
                  have h1632 := fcl fq h461 h1563 h1468
                  let x36 := fq.op x0 x35; have h1645 : fq.op x0 x35 = x36 := rfl
                  have h1648 := fiv fq h1645
                  have h1669 := fdf fq h38 h1300 h1610 h1645
                  have h1671 := fiv fq h1669
                  have h1691 := fdf fq h75 h738 h1620 h1645
                  have h1713 := fdf fq h271 h741 h1597 h1645
                  have h1724 := fcl fq h351 h1648 h1632
                  let x37 := fq.op x1 x34; have h1739 : fq.op x1 x34 = x37 := rfl
                  have h1741 := fsw fq h1488 h1739
                  have h1761 := fdf fq h55 h1219 h1502 h1739
                  have h1763 := fiv fq h1761
                  have h1772 := fdf fq h97 h806 h1511 h1739
                  have h1774 := fiv fq h1772
                  have h1783 := fdf fq h144 h100 h1489 h1739
                  have h1784 := fsr fq h170 h1783
                  have h1785 := fiv fq h1784
                  have h1835 := fdb fq h1478 h1565 h1645 h1741
                  have h1837 := fiv fq h1835
                  let x39 := fq.op x2 x13; have h1954 : fq.op x2 x13 = x39 := rfl
                  have h1956 := fsw fq h252 h1954
                  have h1957 := fiv fq h1954
                  have h1967 := fdf fq h57 h574 h228 h1954
                  have h1969 := fiv fq h1967
                  have h1978 := fdf fq h318 h1390 h262 h1954
                  have h1979 := fsw fq h1414 h1978
                  have h1980 := fiv fq h1978
                  have h1981 := fst fq h1414 h1978
                  have h1982 := fiv fq h1979
                  have h2025 := fdb fq h230 h579 h682 h1956
                  have h2036 := fdf fq h297 h2025 h1713 h1671
                  have h2048 := fsp fq h2025 h1669 h1377
                  have h2049 := h2048.symm
                  have h2054 := fdf fq h1967 h1691 h870 h827
                  have h2055 := fsr fq h2049 h2054
                  have h2056 := fiv fq h2055
                  have h2057 := fst fq h2049 h2055
                  have h2068 := fdf fq h508 h1724 h2057 h1980
                  have h2070 := fiv fq h2068
                  have h2072 := fdf fq h421 h1476 h2070 h1648
                  have h2074 := fiv fq h2072
                  have h2076 := fdb fq h384 h1560 h1978 h2074
                  have h2081 := fdf fq h55 h231 h1954 h2076
                  have h2082 := fsr fq h71 h2081
                  have h2088 := fdf fq h41 h72 h2082 h1479
                  have h2090 := fiv fq h2088
                  have h2109 := fdf fq h228 h58 h2082 h1739
                  have h2110 := foe fq h2109 h1956
                  have h2111 := h2110.symm
                  have h2152 := fro fq rfl rfl h2111 h1954
                  have h2154 := fro fq rfl h2111 rfl h1957
                  have h2160 := fro fq rfl h2111 rfl h1969
                  have h2161 := foe fq h1763 h2160
                  have h2168 := fro fq h2111 rfl rfl h1981
                  have h2169 := fro fq rfl h2111 rfl h1982
                  have h2170 := foe fq h1837 h2169
                  have h2184 := fro fq rfl h2111 rfl h2036
                  have h2185 := foe fq h1774 h2184
                  have h2186 := h2185.symm
                  have h2194 := fro fq h2111 h2170 rfl h2054
                  have h2195 := foe fq h2168 h2194
                  have h2197 := fro fq h2170 rfl h2111 h2056
                  have h2198 := foe fq h508 h2197
                  have h2199 := h2198.symm
                  have h2215 := h2111.trans h2199
                  have h2216 := fro fq rfl h2215 rfl h2076
                  have h2217 := foe fq h539 h2216
                  have h2218 := h2217.symm
                  have h2231 := fro fq rfl rfl h2195 h2088
                  have h2233 := fro fq rfl h2195 rfl h2090
                  have h2672 := fro fq rfl h2161 rfl h1222
                  have h2673 := foe fq h682 h2672
                  have h2674 := h2673.symm
                  have h2680 := fro fq rfl h2161 rfl h1232
                  have h2681 := foe fq h888 h2680
                  have h2682 := h2681.symm
                  have h2720 := fro fq rfl h2186 rfl h1313
                  have h2721 := foe fq h749 h2720
                  have h2722 := h2721.symm
                  have h2728 := fro fq rfl h2186 rfl h1328
                  have h2729 := foe fq h803 h2728
                  have h2730 := h2729.symm
                  have h2760 := fro fq rfl rfl h2195 h1390
                  have h2762 := fro fq rfl h2195 rfl h1393
                  have h2804 := fro fq rfl h2674 h2218 h1502
                  have h2806 := fro fq rfl h2218 h2674 h1504
                  have h2810 := fro fq rfl rfl h2218 h1511
                  have h2812 := fro fq rfl h2218 rfl h1513
                  have h2939 := fro fq rfl rfl h2199 h1784
                  have h2940 := fro fq rfl h2199 rfl h1785
                  have h3022 := fro fq rfl rfl h2199 h2152
                  have h3024 := fro fq rfl h2199 rfl h2154
                  have h3270 := fq.idem x0
                  have h3271 := fq.idem x1
                  have h3272 := fq.idem x2
                  have h3273 := fq.idem x3
                  have h3303 := fro fq rfl rfl h2722 h960
                  have h3305 := fro fq rfl h2722 rfl h963
                  have h3315 := fro fq rfl rfl h2722 h999
                  have h3317 := fro fq rfl h2722 rfl h1001
                  have h3356 := fro fq rfl rfl h2682 h1098
                  have h3357 := fro fq rfl h2682 rfl h1099
                  have h3367 := fro fq rfl rfl h2682 h1122
                  have h3369 := fro fq rfl h2682 rfl h1124
                  have h3387 := fro fq rfl rfl h2730 h1169
                  have h3428 := fdb fq h25 h3022 h271 h3387
                  have h3430 := fiv fq h3428
                  have h3435 := fdf fq h23 h274 h3428 h877
                  have h3456 := fdf fq h144 h231 h3435 h905
                  have h3457 := fsr fq h182 h3456
                  have h3463 := fdf fq h41 h183 h3457 h741
                  have h3465 := fiv fq h3463
                  let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26]
                  have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
                  have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
                  have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
                  have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
                  have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
                  have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
                  have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
                  have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
                  have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
                  have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
                  have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
                  have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
                  have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
                  have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
                  have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
                  have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
                  have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
                  have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
                  have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
                  have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
                  have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
                  have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
                  have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
                  have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
                  have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
                  have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
                  have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
                  refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
                  · intro i; fin_cases i
                    · exact m0
                    · exact m1
                    · exact m2
                    · exact m3
                  · intro i; fin_cases i
                    · show Rows fq xs x0 xs; exact rc fq h3270 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h38 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h41 m3 (rc fq h72 m8 (rc fq h75 m7 (rc fq h117 m10 (rc fq h120 m9 (rc fq h183 m12 (rc fq h186 m11 (rc fq h271 m14 (rc fq h274 m13 (rc fq h351 m16 (rc fq h354 m15 (rc fq h418 m18 (rc fq h421 m17 (rc fq h513 m20 (rc fq h516 m19 (rc fq h627 m22 (rc fq h630 m21 (rc fq h738 m24 (rc fq h741 m23 (rc fq h877 m26 (rc fq h880 m25 (rn fq xs _)))))))))))))))))))))))))))
                    · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h3271 m1 (rc fq h55 m7 (rc fq h97 m9 (rc fq h15 m0 (rc fq h144 m11 (rc fq h228 m13 (rc fq h58 m2 (rc fq h217 m12 (rc fq h100 m3 (rc fq h305 m14 (rc fq h147 m5 (rc fq h219 m8 (rc fq h231 m6 (rc fq h307 m10 (rc fq h384 m17 (rc fq h461 m19 (rc fq h387 m15 (rc fq h539 m20 (rc fq h464 m16 (rc fq h541 m18 (rc fq h682 m23 (rc fq h803 m25 (rc fq h685 m21 (rc fq h903 m26 (rc fq h806 m22 (rc fq h905 m24 (rn fq xs _)))))))))))))))))))))))))))
                    · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h3272 m2 (rc fq h318 m15 (rc fq h195 m12 (rc fq h28 m0 (rc fq h574 m21 (rc fq h60 m1 (rc fq h171 m11 (rc fq h3303 m24 (rc fq h2760 m19 (rc fq h173 m8 (rc fq h196 m4 (rc fq h3022 m18 (rc fq h3428 m25 (rc fq h321 m3 (rc fq h661 m22 (rc fq h3367 m26 (rc fq h3024 m13 (rc fq h2762 m10 (rc fq h2806 m23 (rc fq h577 m6 (rc fq h663 m16 (rc fq h2804 m20 (rc fq h3305 m9 (rc fq h3430 m14 (rc fq h3369 m17 (rn fq xs _)))))))))))))))))))))))))))
                    · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h99 m9 (rc fq h320 m15 (rc fq h3273 m3 (rc fq h283 m14 (rc fq h641 m22 (rc fq h43 m0 (rc fq h3356 m26 (rc fq h2231 m19 (rc fq h102 m1 (rc fq h262 m13 (rc fq h2939 m18 (rc fq h3463 m23 (rc fq h264 m10 (rc fq h284 m4 (rc fq h323 m2 (rc fq h608 m21 (rc fq h3315 m24 (rc fq h2940 m11 (rc fq h2233 m8 (rc fq h2812 m25 (rc fq h610 m16 (rc fq h642 m5 (rc fq h3465 m12 (rc fq h3317 m17 (rc fq h2810 m20 (rc fq h3357 m7 (rn fq xs _)))))))))))))))))))))))))))
                ·
                  rcases fq.fischer x26 x27 with h1020 | h1020
                  ·
                    let x28 := fq.op x0 x27; have h1022 : fq.op x0 x27 = x28 := rfl
                    have h1025 := fiv fq h1022
                    have h1046 := fdf fq h38 h418 h999 h1022
                    have h1082 := fcl fq h877 h1025 h1020
                    let x33 := fq.op x2 x10; have h1390 : fq.op x2 x10 = x33 := rfl
                    have h1393 := fiv fq h1390
                    have h1431 := fsp fq h171 h1390 h142
                    have h1448 := fdb fq h576 h132 h1390 h889
                    have h1450 := fiv fq h1448
                    have h1459 := fdf fq h297 h1046 h935 h1450
                    have h1469 := fdf fq h838 h1459 h1082 h1459
                    have h1470 := fsw fq h1431 h1469
                    have h1471 := fel fq h1470
                    have h1472 := h1471.symm
                    have h1509 := fro fq rfl h1472 rfl h1393
                    have h1510 := foe fq h173 h1509
                    have h1511 := h1510.symm
                    have h1816 := fro fq rfl h1511 rfl h130
                    have h1817 := foe fq h85 h1816
                    have h1818 := h1817.symm
                    have h1822 := fro fq rfl h1818 rfl h228
                    have h1823 := foe fq h144 h1822
                    have h1824 := h1823.symm
                    have h1840 := fro fq h1511 h1824 rfl h266
                    have h1841 := foe fq h175 h1840
                    have h1842 := h1841.symm
                    have h2975 := fq.idem x0
                    have h2976 := fq.idem x1
                    have h2977 := fq.idem x2
                    let xs : List Q := [x0, x1, x2, x4, x5, x7, x8, x11, x12]
                    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
                    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
                    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
                    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
                    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
                    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
                    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
                    have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
                    have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
                    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
                    · intro i; fin_cases i
                      · exact m0
                      · exact m1
                      · exact m2
                      · show x3 ∈ xs; rw [show x3 = x2 from h1842]; exact m2
                    · intro i; fin_cases i
                      · show Rows fq xs x0 xs; exact rc fq h2975 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h13 m1 (rc fq h26 m2 (rc fq h72 m8 (rc fq h75 m7 (rc fq h183 m12 (rc fq h186 m11 (rn fq xs _)))))))))
                      · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h2976 m1 (rc fq h55 m7 (rc fq h15 m0 (rc fq h144 m11 (rc fq h58 m2 (rc fq h217 m12 (rc fq h147 m5 (rc fq h219 m8 (rn fq xs _)))))))))
                      · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2977 m2 (rc fq h195 m12 (rc fq h28 m0 (rc fq h60 m1 (rc fq h171 m11 (rc fq h173 m8 (rc fq h196 m4 (rn fq xs _)))))))))
                      · show Rows fq xs x3 xs; rw [show x3 = x2 from h1842]; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2977 m2 (rc fq h195 m12 (rc fq h28 m0 (rc fq h60 m1 (rc fq h171 m11 (rc fq h173 m8 (rc fq h196 m4 (rn fq xs _)))))))))
                  ·
                    let x28 := fq.op x0 x27; have h1021 : fq.op x0 x27 = x28 := rfl
                    have h1023 := fsw fq h972 h1021
                    have h1024 := fiv fq h1021
                    have h1045 := fdf fq h38 h418 h999 h1021
                    have h1056 := fdf fq h72 h351 h973 h1021
                    have h1075 := fsl fq h513 h1024 h1016
                    have h1079 := fsl fq h738 h1024 h1019
                    have h1080 := fsp fq h877 h1021 h1013
                    let x29 := fq.op x1 x27; have h1082 : fq.op x1 x27 = x29 := rfl
                    have h1084 := fsw fq h983 h1082
                    have h1085 := fiv fq h1082
                    have h1095 := fdf fq h55 h100 h960 h1082
                    have h1096 := fsr fq h70 h1095
                    have h1097 := fiv fq h1096
                    have h1120 := fdf fq h58 h384 h973 h1082
                    have h1122 := fiv fq h1120
                    have h1136 := fsl fq h539 h1085 h1016
                    have h1143 := fsp fq h1023 h1084 h4
                    let x30 := fq.op x0 x29; have h1144 : fq.op x0 x29 = x30 := rfl
                    have h1147 := fiv fq h1144
                    have h1166 := fdf fq h23 h418 h1120 h1144
                    have h1214 := fsl fq h1021 h1147 h1143
                    let x31 := fq.op x1 x28; have h1215 : fq.op x1 x28 = x31 := rfl
                    have h1218 := fiv fq h1215
                    have h1226 := fdf fq h12 h1082 h1021 h1215
                    have h1252 := fdf fq h228 h539 h1045 h1215
                    have h1263 := fdf fq h217 h461 h1056 h1215
                    have h1284 := fsl fq h903 h1218 h1080
                    let x32 := fq.op x0 x31; have h1295 : fq.op x0 x31 = x32 := rfl
                    have h1298 := fiv fq h1295
                    have h1306 := fdf fq h10 h1024 h1215 h1295
                    have h1321 := fdf fq h13 h1144 h1226 h1295
                    have h1323 := fiv fq h1321
                    have h1354 := fdf fq h271 h516 h1252 h1295
                    have h1371 := fsl fq h738 h1298 h1284
                    let x33 := fq.op x2 x10; have h1384 : fq.op x2 x10 = x33 := rfl
                    have h1386 := fsw fq h140 h1384
                    have h1387 := fiv fq h1384
                    have h1395 := fdf fq h25 h960 h117 h1384
                    have h1397 := fiv fq h1395
                    have h1405 := fsl fq h25 h1387 h139
                    have h1407 := fsl fq h57 h1387 h143
                    have h1408 := fsp fq h318 h1384 h141
                    have h1411 := fdf fq h195 h574 h128 h1384
                    have h1421 := h226.symm
                    have h1422 := fsl fq h195 h1387 h1421
                    have h1440 := h1214.symm
                    have h1441 := fsl fq h1166 h1397 h1440
                    have h1442 := fdb fq h576 h132 h1384 h889
                    have h1444 := fiv fq h1442
                    have h1451 := fsp fq h230 h1444 h898
                    have h1453 := fdf fq h297 h1045 h935 h1444
                    have h1455 := fiv fq h1453
                    have h1462 := fsl fq h706 h1455 h1079
                    have h1463 := fsp fq h1386 h775 h536
                    have h1464 := h1463.symm
                    have h1468 := fsp fq h1263 h1411 h624
                    let x34 := fq.op x0 x33; have h1469 : fq.op x0 x33 = x34 := rfl
                    have h1471 := fsw fq h1405 h1469
                    have h1472 := fiv fq h1469
                    have h1481 := fsl fq h10 h1472 h1422
                    have h1482 := fdf fq h23 h120 h1384 h1469
                    have h1483 := fsw fq h115 h1482
                    have h1495 := fdf fq h26 h1021 h1395 h1469
                    have h1497 := fiv fq h1495
                    have h1504 := fdf fq h41 h880 h1444 h1469
                    have h1506 := fiv fq h1504
                    have h1527 := fdf fq h186 h627 h1411 h1469
                    have h1550 := fsp fq h1295 h1469 h1468
                    let x35 := fq.op x1 x33; have h1552 : fq.op x1 x33 = x35 := rfl
                    have h1554 := fsw fq h1407 h1552
                    have h1555 := fiv fq h1552
                    have h1557 := fiv fq h1554
                    have h1589 := fdf fq h228 h905 h1444 h1552
                    have h1602 := fdf fq h100 h1215 h1453 h1552
                    have h1604 := fiv fq h1602
                    have h1612 := fdf fq h219 h682 h1411 h1552
                    have h1621 := fsp fq h384 h1552 h1408
                    have h1625 := fsp fq h539 h1552 h1441
                    let x36 := fq.op x0 x35; have h1636 : fq.op x0 x35 = x36 := rfl
                    have h1639 := fiv fq h1636
                    have h1660 := fdf fq h38 h1295 h1602 h1636
                    have h1662 := fiv fq h1660
                    have h1682 := fdf fq h75 h738 h1612 h1636
                    have h1704 := fdf fq h271 h741 h1589 h1636
                    have h1716 := fsp fq h418 h1636 h1621
                    have h1719 := fsl fq h513 h1639 h1625
                    let x37 := fq.op x1 x34; have h1729 : fq.op x1 x34 = x37 := rfl
                    have h1731 := fsw fq h1481 h1729
                    have h1732 := fiv fq h1729
                    have h1740 := fdf fq h12 h1552 h1469 h1729
                    have h1773 := fdf fq h144 h100 h1482 h1729
                    have h1774 := fsr fq h170 h1773
                    have h1775 := fiv fq h1774
                    have h1798 := fdf fq h147 h803 h1527 h1729
                    have h1824 := fdb fq h1471 h1557 h1636 h1731
                    let x38 := fq.op x0 x37; have h1831 : fq.op x0 x37 = x38 := rfl
                    have h1834 := fiv fq h1831
                    have h1866 := fdf fq h13 h1636 h1740 h1831
                    have h1868 := fiv fq h1866
                    have h1875 := fdf fq h26 h877 h1798 h1831
                    have h1877 := fiv fq h1875
                    let x39 := fq.op x2 x13; have h1942 : fq.op x2 x13 = x39 := rfl
                    have h1944 := fsw fq h252 h1942
                    have h1945 := fiv fq h1942
                    have h1955 := fdf fq h57 h574 h228 h1942
                    have h1966 := fdf fq h318 h1384 h262 h1942
                    have h1969 := fst fq h1408 h1966
                    have h1978 := fdf fq h195 h960 h239 h1942
                    have h1995 := h1451.symm
                    have h1996 := fsl fq h1384 h1945 h1995
                    have h2013 := fdb fq h230 h579 h682 h1944
                    have h2015 := fiv fq h2013
                    have h2024 := fdf fq h297 h2013 h1704 h1662
                    have h2026 := fiv fq h2024
                    have h2033 := h1079.symm
                    have h2034 := fsl fq h1045 h2015 h2033
                    have h2035 := fsp fq h2013 h1660 h1371
                    have h2036 := h2035.symm
                    have h2041 := fdf fq h1955 h1682 h870 h827
                    have h2042 := fsr fq h2036 h2041
                    have h2044 := fst fq h2036 h2042
                    have h2046 := fst fq h1719 h2044
                    have h2054 := fdb fq h1969 h2046 h508 h1824
                    have h2055 := fsr fq h2034 h2054
                    have h2056 := fiv fq h2055
                    let x40 := fq.op x0 x39; have h2061 : fq.op x0 x39 = x40 := rfl
                    have h2064 := fiv fq h2061
                    have h2087 := fdf fq h41 h738 h2013 h2061
                    have h2089 := fiv fq h2087
                    have h2120 := fdf fq h186 h1021 h1978 h2061
                    have h2130 := fdf fq h351 h1469 h1966 h2061
                    let x41 := fq.op x1 x39; have h2174 : fq.op x1 x39 = x41 := rfl
                    have h2177 := fiv fq h2174
                    have h2187 := fdf fq h55 h231 h1942 h2174
                    have h2188 := fsr fq h71 h2187
                    have h2212 := fdf fq h58 h682 h1955 h2174
                    have h2214 := fiv fq h2212
                    have h2223 := fdf fq h100 h1323 h2026 h2174
                    have h2225 := fiv fq h2223
                    have h2232 := fsp fq h305 h2174 h1996
                    have h2234 := fdf fq h219 h1082 h1978 h2174
                    have h2243 := fdf fq h384 h1552 h1966 h2174
                    have h2256 := fdf fq h539 h1732 h2056 h2174
                    let x42 := fq.op x0 x41; have h2288 : fq.op x0 x41 = x42 := rfl
                    have h2291 := fiv fq h2288
                    have h2310 := fdf fq h23 h738 h2212 h2288
                    have h2332 := fdf fq h41 h72 h2188 h2288
                    have h2334 := fiv fq h2332
                    have h2342 := fdf fq h75 h1144 h2234 h2288
                    have h2344 := fiv fq h2342
                    have h2365 := fsl fq h271 h2291 h2232
                    have h2377 := fdf fq h418 h1636 h2243 h2288
                    have h2384 := fls fq h1716 h2377
                    have h2390 := fdf fq h516 h1472 h2256 h2288
                    let x43 := fq.op x1 x40; have h2411 : fq.op x1 x40 = x43 := rfl
                    have h2414 := fiv fq h2411
                    have h2422 := fdf fq h12 h2174 h2061 h2411
                    have h2480 := fdf fq h147 h1215 h2120 h2411
                    have h2491 := fdf fq h461 h1729 h2130 h2411
                    let x44 := fq.op x0 x43; have h2543 : fq.op x0 x43 = x44 := rfl
                    have h2546 := fiv fq h2543
                    have h2569 := fdf fq h13 h2288 h2422 h2543
                    have h2571 := fiv fq h2569
                    have h2578 := fdf fq h26 h1295 h2480 h2543
                    have h2580 := fiv fq h2578
                    let x45 := fq.op x2 x14; have h2684 : fq.op x2 x14 = x45 := rfl
                    have h2687 := fiv fq h2684
                    have h2695 := fdf fq h25 h1942 h271 h2684
                    have h2706 := fdf fq h57 h1384 h305 h2684
                    have h2717 := fdf fq h318 h195 h283 h2684
                    have h2718 := fsr fq h336 h2717
                    have h2740 := h618.symm
                    have h2741 := fsl fq h574 h2687 h2740
                    have h2774 := fdb fq h320 h284 h2684 h525
                    have h2776 := fiv fq h2774
                    have h2784 := fdf fq h262 h2776 h775 h2087
                    have h2786 := fiv fq h2784
                    have h2794 := fdf fq h264 h2776 h1252 h1602
                    have h2796 := fiv fq h2794
                    have h2826 := fsp fq h1682 h2706 h1464
                    let x46 := fq.op x0 x45; have h2827 : fq.op x0 x45 = x46 := rfl
                    have h2830 := fiv fq h2827
                    have h2840 := fdf fq h23 h274 h2684 h2827
                    have h2841 := fsw fq h257 h2840
                    have h2862 := fdf fq h26 h2061 h2695 h2827
                    have h2864 := fiv fq h2862
                    have h2884 := fdf fq h120 h1636 h2796 h2827
                    have h2895 := fdf fq h186 h351 h2718 h2827
                    have h2904 := fdf fq h271 h2064 h2786 h2827
                    have h2955 := fsl fq h1636 h2830 h2826
                    let x47 := fq.op x1 x45; have h2962 : fq.op x1 x45 = x47 := rfl
                    have h2965 := fiv fq h2962
                    have h3010 := fdf fq h58 h1552 h2706 h2962
                    have h3012 := fiv fq h3010
                    have h3040 := fdf fq h231 h2411 h2786 h2962
                    let x48 := fq.op x0 x47; have h3099 : fq.op x0 x47 = x48 := rfl
                    have h3102 := fiv fq h3099
                    have h3134 := fdf fq h41 h2543 h3040 h3099
                    have h3136 := fiv fq h3134
                    let x49 := fq.op x1 x46; have h3244 : fq.op x1 x46 = x49 := rfl
                    have h3247 := fiv fq h3244
                    have h3255 := fdf fq h12 h2962 h2827 h3244
                    have h3279 := fdf fq h144 h231 h2840 h3244
                    have h3280 := fsr fq h182 h3279
                    have h3311 := fdf fq h100 h1866 h2884 h3244
                    have h3313 := fiv fq h3311
                    have h3322 := fdf fq h147 h461 h2895 h3244
                    have h3331 := fdf fq h307 h2174 h2904 h3244
                    let x50 := fq.op x0 x49; have h3399 : fq.op x0 x49 = x50 := rfl
                    have h3402 := fiv fq h3399
                    have h3434 := fdf fq h13 h3099 h3255 h3399
                    have h3436 := fiv fq h3434
                    have h3443 := fdf fq h26 h513 h3322 h3399
                    have h3445 := fiv fq h3443
                    have h3452 := fdf fq h41 h183 h3280 h3399
                    have h3454 := fiv fq h3452
                    have h3474 := fdf fq h120 h2288 h3331 h3399
                    let x51 := fq.op x2 x18; have h3562 : fq.op x2 x18 = x51 := rfl
                    have h3565 := fiv fq h3562
                    have h3573 := fdf fq h25 h1120 h418 h3562
                    have h3585 := fdf fq h57 h3562 h539 h3443
                    have h3587 := fiv fq h3585
                    have h3597 := fdf fq h195 h661 h429 h3562
                    have h3618 := h626.symm
                    have h3619 := fsl fq h574 h3565 h3618
                    have h3620 := fdf fq h171 h1384 h444 h3562
                    have h3641 := h1018.symm
                    have h3642 := fsl fq h960 h3565 h3641
                    have h3682 := fdf fq h84 h3573 h1226 h2480
                    have h3684 := fiv fq h3682
                    have h3726 := fdf fq h397 h2344 h3474 h3587
                    let x52 := fq.op x0 x51; have h3747 : fq.op x0 x51 = x52 := rfl
                    have h3750 := fiv fq h3747
                    have h3773 := fdf fq h26 h1144 h3573 h3747
                    have h3775 := fiv fq h3773
                    have h3793 := fdf fq h75 h2543 h3684 h3747
                    have h3815 := fdf fq h186 h630 h3597 h3747
                    have h3837 := fdf fq h418 h1147 h3726 h3747
                    let x53 := fq.op x1 x51; have h3928 : fq.op x1 x51 = x53 := rfl
                    have h3931 := fiv fq h3928
                    have h3941 := fdf fq h55 h539 h3562 h3928
                    have h3965 := fsp fq h228 h3928 h3619
                    have h3967 := fdf fq h58 h3436 h3587 h3928
                    have h3969 := fiv fq h3967
                    have h3989 := fdf fq h147 h1552 h3620 h3928
                    let x54 := fq.op x0 x53; have h4110 : fq.op x0 x53 = x54 := rfl
                    have h4113 := fiv fq h4110
                    have h4145 := fdf fq h26 h1636 h3989 h4110
                    have h4147 := fiv fq h4145
                    have h4154 := fdf fq h72 h516 h3941 h4110
                    have h4196 := fsp fq h271 h4110 h3965
                    let x55 := fq.op x1 x52; have h4301 : fq.op x1 x52 = x55 := rfl
                    have h4304 := fiv fq h4301
                    have h4312 := fdf fq h12 h3928 h3747 h4301
                    have h4349 := fdf fq h58 h2571 h3793 h4301
                    have h4351 := fiv fq h4349
                    have h4371 := fdf fq h147 h682 h3815 h4301
                    have h4401 := fdf fq h539 h1085 h3837 h4301
                    let x56 := fq.op x0 x55; have h4502 : fq.op x0 x55 = x56 := rfl
                    have h4505 := fiv fq h4502
                    have h4537 := fdf fq h13 h4110 h4312 h4502
                    have h4539 := fiv fq h4537
                    have h4546 := fdf fq h26 h738 h4371 h4502
                    have h4548 := fiv fq h4546
                    have h4622 := fdf fq h516 h1021 h4401 h4502
                    let x57 := fq.op x2 x19; have h4711 : fq.op x2 x19 = x57 := rfl
                    have h4714 := fiv fq h4711
                    have h4723 := fdf fq h25 h4711 h513 h3443
                    have h4725 := fiv fq h4723
                    have h4733 := fdf fq h57 h661 h461 h4711
                    have h4746 := fdf fq h195 h1120 h472 h4711
                    have h4767 := h624.symm
                    have h4768 := fsl fq h574 h4714 h4767
                    have h4770 := fdf fq h171 h4711 h4154 h4147
                    have h4772 := fiv fq h4770
                    have h4793 := h1462.symm
                    have h4794 := fsl fq h1384 h4714 h4793
                    have h4795 := fdf fq h173 h1942 h487 h4711
                    have h4806 := fsp fq h2684 h4711 h501
                    have h4807 := fdf fq h2684 h4711 h1354 h2578
                    have h4810 := fst fq h4806 h4807
                    have h4816 := fdf fq h321 h3562 h506 h4711
                    have h4818 := fiv fq h4816
                    have h4844 := fsp fq h4711 h1495 h1075
                    have h4845 := h4844.symm
                    have h4846 := fdf fq h4711 h1495 h4622 h4548
                    have h4847 := fsr fq h4845 h4846
                    have h4849 := fst fq h4845 h4847
                    have h4855 := fdf fq h4711 h1387 h2390 h4349
                    have h4856 := fsr fq h4794 h4855
                    have h4857 := fiv fq h4856
                    have h4868 := fsp fq h4711 h4145 h1719
                    have h4869 := h4868.symm
                    have h4870 := fdf fq h4711 h4145 h2044 h1945
                    have h4871 := fsr fq h4869 h4870
                    have h4873 := fst fq h4869 h4871
                    let x58 := fq.op x0 x57; have h4928 : fq.op x0 x57 = x58 := rfl
                    have h4931 := fiv fq h4928
                    have h4952 := fdf fq h38 h3747 h4816 h4928
                    have h4962 := fsl fq h38 h4931 h4768
                    have h4963 := fdf fq h26 h3402 h4725 h4928
                    have h4965 := fiv fq h4963
                    have h4983 := fdf fq h75 h2061 h4795 h4928
                    have h4994 := fdf fq h120 h4502 h4857 h4928
                    have h5014 := fdf fq h186 h1144 h4746 h4928
                    let x59 := fq.op x1 x57; have h5139 : fq.op x1 x57 = x59 := rfl
                    have h5142 := fiv fq h5139
                    have h5163 := fdf fq h97 h3928 h4816 h5139
                    have h5187 := fdf fq h58 h803 h4733 h5139
                    have h5189 := fiv fq h5187
                    have h5218 := fdf fq h147 h1866 h4772 h5139
                    have h5236 := fdf fq h231 h4537 h4873 h5139
                    have h5288 := fdf fq h903 h1729 h4849 h5139
                    have h5336 := fdf fq h2571 h2962 h4810 h5139
                    let x60 := fq.op x0 x59; have h5352 : fq.op x0 x59 = x60 := rfl
                    have h5355 := fiv fq h5352
                    have h5387 := fdf fq h26 h1834 h5218 h5352
                    have h5389 := fiv fq h5387
                    have h5396 := fdf fq h41 h4505 h5236 h5352
                    have h5398 := fiv fq h5396
                    have h5425 := fdf fq h117 h4110 h5163 h5352
                    let x61 := fq.op x1 x58; have h5573 : fq.op x1 x58 = x61 := rfl
                    have h5576 := fiv fq h5573
                    have h5584 := fdf fq h12 h5139 h4928 h5573
                    have h5606 := fsp fq h97 h5573 h4962
                    have h5619 := fdf fq h228 h4301 h4952 h5573
                    have h5630 := fdf fq h58 h2411 h4983 h5573
                    have h5632 := fiv fq h5630
                    have h5650 := fdf fq h100 h4539 h4994 h5573
                    have h5652 := fiv fq h5650
                    have h5661 := fdf fq h147 h1321 h5014 h5573
                    let x62 := fq.op x0 x61; have h5804 : fq.op x0 x61 = x62 := rfl
                    have h5807 := fiv fq h5804
                    have h5848 := fdf fq h13 h5352 h5584 h5804
                    have h5850 := fiv fq h5848
                    have h5857 := fdf fq h26 h1298 h5661 h5804
                    have h5859 := fiv fq h5857
                    have h5886 := fsp fq h117 h5804 h5606
                    let x63 := fq.op x3 x18; have h6043 : fq.op x3 x18 = x63 := rfl
                    have h6046 := fiv fq h6043
                    have h6054 := fdf fq h40 h999 h418 h6043
                    have h6066 := fdf fq h99 h6043 h539 h2776
                    have h6068 := fiv fq h6066
                    have h6077 := fdf fq h320 h6043 h3562 h4816
                    have h6079 := fiv fq h6077
                    have h6087 := fdf fq h283 h608 h429 h6043
                    have h6099 := fdf fq h641 h6043 h1166 h2223
                    have h6101 := fiv fq h6099
                    have h6120 := h1136.symm
                    have h6121 := fsl fq h1096 h6046 h6120
                    have h6122 := fdf fq h2332 h262 h444 h6043
                    have h6123 := fsr fq h2365 h6122
                    have h6132 := h2384.symm
                    have h6133 := fsl fq h2332 h6046 h6132
                    have h6147 := fsp fq h3452 h6043 h456
                    have h6148 := fdf fq h3452 h6043 h786 h2087
                    have h6151 := fst fq h6147 h6148
                    have h6189 := fdf fq h129 h6054 h1306 h1660
                    have h6191 := fiv fq h6189
                    have h6198 := fdf fq h365 h6054 h1395 h1442
                    have h6200 := fiv fq h6198
                    have h6252 := fdf fq h1483 h2024 h2695 h6068
                    have h6253 := fsr fq h1550 h6252
                    have h6259 := fdf fq h398 h1455 h2706 h6068
                    have h6280 := fdf fq h1386 h6191 h4145 h5425
                    have h6282 := fiv fq h6280
                    have h6301 := fdf fq h1944 h6123 h4349 h5619
                    have h6303 := fiv fq h6301
                    have h6308 := fdf fq h2841 h1589 h2310 h6123
                    have h6309 := fsr fq h2955 h6308
                    let x64 := fq.op x0 x63; have h6336 : fq.op x0 x63 = x64 := rfl
                    have h6339 := fiv fq h6336
                    have h6362 := fdf fq h41 h1021 h6054 h6336
                    have h6364 := fiv fq h6362
                    have h6371 := fsp fq h72 h6336 h6121
                    have h6384 := fdf fq h120 h1639 h6191 h6336
                    have h6406 := fdf fq h274 h627 h6087 h6336
                    have h6426 := fdf fq h354 h880 h6200 h6336
                    have h6435 := fdf fq h418 h1024 h6259 h6336
                    have h6466 := fdf fq h630 h2288 h6101 h6336
                    have h6536 := fdf fq h1298 h1472 h6253 h6336
                    have h6555 := fdf fq h1636 h2830 h6309 h6336
                    have h6586 := fdf fq h2064 h3402 h6151 h6336
                    let x65 := fq.op x1 x63; have h6625 : fq.op x1 x63 = x65 := rfl
                    have h6628 := fiv fq h6625
                    have h6666 := fdf fq h100 h2962 h6068 h6625
                    have h6668 := fiv fq h6666
                    have h6686 := fdf fq h231 h2569 h6123 h6625
                    let x66 := fq.op x0 x65; have h6915 : fq.op x0 x65 = x66 := rfl
                    have h6918 := fiv fq h6915
                    have h6926 := fdf fq h10 h6336 h6625 h6915
                    have h6950 := fdf fq h41 h2546 h6686 h6915
                    have h6952 := fiv fq h6950
                    let x67 := fq.op x1 x64; have h7214 : fq.op x1 x64 = x67 := rfl
                    have h7217 := fiv fq h7214
                    have h7225 := fdf fq h12 h6625 h6336 h7214
                    have h7262 := fsp fq h217 h7214 h6371
                    have h7264 := fdf fq h100 h1555 h6384 h7214
                    have h7266 := fiv fq h7264
                    have h7284 := fdf fq h231 h803 h6406 h7214
                    let x68 := fq.op x0 x67; have h7523 : fq.op x0 x67 = x68 := rfl
                    have h7526 := fiv fq h7523
                    have h7558 := fdf fq h13 h6915 h7225 h7523
                    have h7560 := fiv fq h7558
                    have h7567 := fdf fq h41 h877 h7284 h7523
                    have h7569 := fiv fq h7567
                    have h7599 := fsl fq h183 h7526 h7262
                    let x69 := fq.op x2 x63; have h7840 : fq.op x2 x63 = x69 := rfl
                    have h7843 := fiv fq h7840
                    have h7868 := fdf fq h574 h963 h6054 h7840
                    have h7869 := fsr fq h617 h7868
                    have h7879 := fsp fq h171 h7840 h6133
                    have h7881 := fdf fq h960 h2687 h6068 h7840
                    have h7882 := fsr fq h1008 h7881
                    have h7913 := fdf fq h2684 h577 h6087 h7840
                    have h7914 := fsr fq h2741 h7913
                    have h7922 := fdf fq h321 h4714 h6079 h7840
                    have h7924 := fiv fq h7922
                    have h8054 := fdf fq h1387 h5389 h6282 h7840
                    have h8083 := fdf fq h1945 h5632 h6303 h7840
                    have h8133 := fsp fq h7922 h7264 h1462
                    have h8134 := h8133.symm
                    have h8135 := fdf fq h7922 h7264 h2390 h2334
                    have h8136 := fsr fq h8134 h8135
                    have h8138 := fst fq h8134 h8136
                    have h8141 := fdf fq h7922 h1775 h2491 h6950
                    have h8142 := fsr fq h7879 h8141
                    have h8143 := fiv fq h8142
                    let x70 := fq.op x0 x69; have h8152 : fq.op x0 x69 = x70 := rfl
                    have h8155 := fiv fq h8152
                    have h8187 := fdf fq h41 h2827 h7914 h8152
                    have h8189 := fiv fq h8187
                    have h8198 := fdf fq h75 h7523 h8138 h8152
                    have h8218 := fdf fq h120 h1831 h8054 h8152
                    have h8249 := fdf fq h274 h1021 h7882 h8152
                    let x71 := fq.op x1 x69; have h8471 : fq.op x1 x69 = x71 := rfl
                    have h8474 := fiv fq h8471
                    have h8530 := fdf fq h100 h682 h7869 h8471
                    have h8532 := fiv fq h8530
                    have h8550 := fdf fq h147 h7558 h8143 h8471
                    have h8559 := fdf fq h231 h2414 h8083 h8471
                    let x72 := fq.op x0 x71; have h8792 : fq.op x0 x71 = x72 := rfl
                    have h8795 := fiv fq h8792
                    have h8827 := fdf fq h26 h7526 h8550 h8792
                    have h8829 := fiv fq h8827
                    have h8836 := fdf fq h41 h2064 h8559 h8792
                    have h8838 := fiv fq h8836
                    let x73 := fq.op x1 x70; have h9121 : fq.op x1 x70 = x73 := rfl
                    have h9124 := fiv fq h9121
                    have h9132 := fdf fq h12 h8471 h8152 h9121
                    have h9178 := fdf fq h58 h7560 h8198 h9121
                    have h9180 := fiv fq h9178
                    have h9189 := fdf fq h100 h1868 h8218 h9121
                    have h9191 := fiv fq h9189
                    have h9218 := fdf fq h231 h1215 h8249 h9121
                    let x74 := fq.op x0 x73; have h9460 : fq.op x0 x73 = x74 := rfl
                    have h9463 := fiv fq h9460
                    have h9504 := fdf fq h13 h8792 h9132 h9460
                    have h9506 := fiv fq h9504
                    have h9513 := fdf fq h41 h1295 h9218 h9460
                    have h9515 := fiv fq h9513
                    let x75 := fq.op x2 x64; have h9807 : fq.op x2 x64 = x75 := rfl
                    have h9810 := fiv fq h9807
                    have h9818 := fdf fq h25 h7840 h6336 h9807
                    have h9830 := fdf fq h57 h9807 h7214 h8827
                    have h9832 := fiv fq h9830
                    have h9852 := fdf fq h195 h9807 h6926 h9178
                    have h9854 := fiv fq h9852
                    have h9919 := fdf fq h321 h5187 h6426 h9807
                    have h9921 := fiv fq h9919
                    have h9939 := fdf fq h3562 h963 h6435 h9807
                    have h9940 := fsr fq h3642 h9939
                    have h9971 := fdf fq h577 h4349 h6466 h9807
                    have h10032 := fdf fq h5857 h1387 h6536 h9807
                    have h10033 := fsr fq h5886 h10032
                    have h10061 := fdf fq h4145 h2687 h6555 h9807
                    have h10062 := fsr fq h4196 h10061
                    have h10079 := fdf fq h1945 h4963 h6586 h9807
                    have h10143 := fdf fq h7567 h1775 h5288 h9919
                    have h10144 := fsr fq h7599 h10143
                    have h10161 := fdf fq h2334 h6666 h5336 h9919
                    let x76 := fq.op x0 x75; have h10170 : fq.op x0 x75 = x76 := rfl
                    have h10173 := fiv fq h10170
                    have h10205 := fdf fq h26 h8152 h9818 h10170
                    have h10207 := fiv fq h10205
                    have h10214 := fdf fq h41 h4502 h9971 h10170
                    have h10216 := fiv fq h10214
                    have h10234 := fdf fq h75 h6915 h10161 h10170
                    have h10254 := fdf fq h120 h5807 h10033 h10170
                    have h10274 := fdf fq h186 h9460 h9854 h10170
                    have h10294 := fdf fq h274 h4113 h10062 h10170
                    let x77 := fq.op x1 x75; have h10543 : fq.op x1 x75 = x77 := rfl
                    have h10546 := fiv fq h10543
                    have h10600 := fdf fq h58 h9504 h9832 h10543
                    have h10602 := fiv fq h10600
                    have h10620 := fdf fq h100 h3928 h9940 h10543
                    have h10622 := fiv fq h10620
                    have h10640 := fdf fq h147 h7560 h10144 h10543
                    have h10658 := fdf fq h231 h5573 h10079 h10543
                    let x78 := fq.op x0 x77; have h10917 : fq.op x0 x77 = x78 := rfl
                    have h10920 := fiv fq h10917
                    have h10961 := fdf fq h26 h6918 h10640 h10917
                    have h10963 := fiv fq h10961
                    have h10970 := fdf fq h41 h5804 h10658 h10917
                    have h10972 := fiv fq h10970
                    let x79 := fq.op x1 x76; have h11300 : fq.op x1 x76 = x79 := rfl
                    have h11303 := fiv fq h11300
                    have h11311 := fdf fq h12 h10543 h10170 h11300
                    have h11366 := fdf fq h58 h7558 h10234 h11300
                    have h11368 := fiv fq h11366
                    have h11386 := fdf fq h100 h5576 h10254 h11300
                    have h11388 := fiv fq h11386
                    have h11406 := fdf fq h147 h9506 h10274 h11300
                    have h11424 := fdf fq h231 h3931 h10294 h11300
                    let x80 := fq.op x0 x79; have h11693 : fq.op x0 x79 = x80 := rfl
                    have h11696 := fiv fq h11693
                    have h11737 := fdf fq h13 h10917 h11311 h11693
                    have h11739 := fiv fq h11737
                    have h11746 := fdf fq h26 h8795 h11406 h11693
                    have h11748 := fiv fq h11746
                    have h11755 := fdf fq h41 h3747 h11424 h11693
                    have h11757 := fiv fq h11755
                    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80]
                    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
                    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
                    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
                    have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
                    have m4 : x4 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
                    have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
                    have m6 : x6 ∈ xs := List.getElem_mem (l := xs) (n := 6) (by simp [xs])
                    have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 7) (by simp [xs])
                    have m8 : x8 ∈ xs := List.getElem_mem (l := xs) (n := 8) (by simp [xs])
                    have m9 : x9 ∈ xs := List.getElem_mem (l := xs) (n := 9) (by simp [xs])
                    have m10 : x10 ∈ xs := List.getElem_mem (l := xs) (n := 10) (by simp [xs])
                    have m11 : x11 ∈ xs := List.getElem_mem (l := xs) (n := 11) (by simp [xs])
                    have m12 : x12 ∈ xs := List.getElem_mem (l := xs) (n := 12) (by simp [xs])
                    have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 13) (by simp [xs])
                    have m14 : x14 ∈ xs := List.getElem_mem (l := xs) (n := 14) (by simp [xs])
                    have m15 : x15 ∈ xs := List.getElem_mem (l := xs) (n := 15) (by simp [xs])
                    have m16 : x16 ∈ xs := List.getElem_mem (l := xs) (n := 16) (by simp [xs])
                    have m17 : x17 ∈ xs := List.getElem_mem (l := xs) (n := 17) (by simp [xs])
                    have m18 : x18 ∈ xs := List.getElem_mem (l := xs) (n := 18) (by simp [xs])
                    have m19 : x19 ∈ xs := List.getElem_mem (l := xs) (n := 19) (by simp [xs])
                    have m20 : x20 ∈ xs := List.getElem_mem (l := xs) (n := 20) (by simp [xs])
                    have m21 : x21 ∈ xs := List.getElem_mem (l := xs) (n := 21) (by simp [xs])
                    have m22 : x22 ∈ xs := List.getElem_mem (l := xs) (n := 22) (by simp [xs])
                    have m23 : x23 ∈ xs := List.getElem_mem (l := xs) (n := 23) (by simp [xs])
                    have m24 : x24 ∈ xs := List.getElem_mem (l := xs) (n := 24) (by simp [xs])
                    have m25 : x25 ∈ xs := List.getElem_mem (l := xs) (n := 25) (by simp [xs])
                    have m26 : x26 ∈ xs := List.getElem_mem (l := xs) (n := 26) (by simp [xs])
                    have m27 : x27 ∈ xs := List.getElem_mem (l := xs) (n := 27) (by simp [xs])
                    have m28 : x28 ∈ xs := List.getElem_mem (l := xs) (n := 28) (by simp [xs])
                    have m29 : x29 ∈ xs := List.getElem_mem (l := xs) (n := 29) (by simp [xs])
                    have m30 : x30 ∈ xs := List.getElem_mem (l := xs) (n := 30) (by simp [xs])
                    have m31 : x31 ∈ xs := List.getElem_mem (l := xs) (n := 31) (by simp [xs])
                    have m32 : x32 ∈ xs := List.getElem_mem (l := xs) (n := 32) (by simp [xs])
                    have m33 : x33 ∈ xs := List.getElem_mem (l := xs) (n := 33) (by simp [xs])
                    have m34 : x34 ∈ xs := List.getElem_mem (l := xs) (n := 34) (by simp [xs])
                    have m35 : x35 ∈ xs := List.getElem_mem (l := xs) (n := 35) (by simp [xs])
                    have m36 : x36 ∈ xs := List.getElem_mem (l := xs) (n := 36) (by simp [xs])
                    have m37 : x37 ∈ xs := List.getElem_mem (l := xs) (n := 37) (by simp [xs])
                    have m38 : x38 ∈ xs := List.getElem_mem (l := xs) (n := 38) (by simp [xs])
                    have m39 : x39 ∈ xs := List.getElem_mem (l := xs) (n := 39) (by simp [xs])
                    have m40 : x40 ∈ xs := List.getElem_mem (l := xs) (n := 40) (by simp [xs])
                    have m41 : x41 ∈ xs := List.getElem_mem (l := xs) (n := 41) (by simp [xs])
                    have m42 : x42 ∈ xs := List.getElem_mem (l := xs) (n := 42) (by simp [xs])
                    have m43 : x43 ∈ xs := List.getElem_mem (l := xs) (n := 43) (by simp [xs])
                    have m44 : x44 ∈ xs := List.getElem_mem (l := xs) (n := 44) (by simp [xs])
                    have m45 : x45 ∈ xs := List.getElem_mem (l := xs) (n := 45) (by simp [xs])
                    have m46 : x46 ∈ xs := List.getElem_mem (l := xs) (n := 46) (by simp [xs])
                    have m47 : x47 ∈ xs := List.getElem_mem (l := xs) (n := 47) (by simp [xs])
                    have m48 : x48 ∈ xs := List.getElem_mem (l := xs) (n := 48) (by simp [xs])
                    have m49 : x49 ∈ xs := List.getElem_mem (l := xs) (n := 49) (by simp [xs])
                    have m50 : x50 ∈ xs := List.getElem_mem (l := xs) (n := 50) (by simp [xs])
                    have m51 : x51 ∈ xs := List.getElem_mem (l := xs) (n := 51) (by simp [xs])
                    have m52 : x52 ∈ xs := List.getElem_mem (l := xs) (n := 52) (by simp [xs])
                    have m53 : x53 ∈ xs := List.getElem_mem (l := xs) (n := 53) (by simp [xs])
                    have m54 : x54 ∈ xs := List.getElem_mem (l := xs) (n := 54) (by simp [xs])
                    have m55 : x55 ∈ xs := List.getElem_mem (l := xs) (n := 55) (by simp [xs])
                    have m56 : x56 ∈ xs := List.getElem_mem (l := xs) (n := 56) (by simp [xs])
                    have m57 : x57 ∈ xs := List.getElem_mem (l := xs) (n := 57) (by simp [xs])
                    have m58 : x58 ∈ xs := List.getElem_mem (l := xs) (n := 58) (by simp [xs])
                    have m59 : x59 ∈ xs := List.getElem_mem (l := xs) (n := 59) (by simp [xs])
                    have m60 : x60 ∈ xs := List.getElem_mem (l := xs) (n := 60) (by simp [xs])
                    have m61 : x61 ∈ xs := List.getElem_mem (l := xs) (n := 61) (by simp [xs])
                    have m62 : x62 ∈ xs := List.getElem_mem (l := xs) (n := 62) (by simp [xs])
                    have m63 : x63 ∈ xs := List.getElem_mem (l := xs) (n := 63) (by simp [xs])
                    have m64 : x64 ∈ xs := List.getElem_mem (l := xs) (n := 64) (by simp [xs])
                    have m65 : x65 ∈ xs := List.getElem_mem (l := xs) (n := 65) (by simp [xs])
                    have m66 : x66 ∈ xs := List.getElem_mem (l := xs) (n := 66) (by simp [xs])
                    have m67 : x67 ∈ xs := List.getElem_mem (l := xs) (n := 67) (by simp [xs])
                    have m68 : x68 ∈ xs := List.getElem_mem (l := xs) (n := 68) (by simp [xs])
                    have m69 : x69 ∈ xs := List.getElem_mem (l := xs) (n := 69) (by simp [xs])
                    have m70 : x70 ∈ xs := List.getElem_mem (l := xs) (n := 70) (by simp [xs])
                    have m71 : x71 ∈ xs := List.getElem_mem (l := xs) (n := 71) (by simp [xs])
                    have m72 : x72 ∈ xs := List.getElem_mem (l := xs) (n := 72) (by simp [xs])
                    have m73 : x73 ∈ xs := List.getElem_mem (l := xs) (n := 73) (by simp [xs])
                    have m74 : x74 ∈ xs := List.getElem_mem (l := xs) (n := 74) (by simp [xs])
                    have m75 : x75 ∈ xs := List.getElem_mem (l := xs) (n := 75) (by simp [xs])
                    have m76 : x76 ∈ xs := List.getElem_mem (l := xs) (n := 76) (by simp [xs])
                    have m77 : x77 ∈ xs := List.getElem_mem (l := xs) (n := 77) (by simp [xs])
                    have m78 : x78 ∈ xs := List.getElem_mem (l := xs) (n := 78) (by simp [xs])
                    have m79 : x79 ∈ xs := List.getElem_mem (l := xs) (n := 79) (by simp [xs])
                    have m80 : x80 ∈ xs := List.getElem_mem (l := xs) (n := 80) (by simp [xs])
                    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
                    · intro i; fin_cases i
                      · exact m0
                      · exact m1
                      · exact m2
                      · exact m3
                    · intro i; fin_cases i
                      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h10 m4 (rc fq h23 m5 (rc fq h38 m6 (rc fq h13 m1 (rc fq h26 m2 (rc fq h41 m3 (rc fq h72 m8 (rc fq h75 m7 (rc fq h117 m10 (rc fq h120 m9 (rc fq h183 m12 (rc fq h186 m11 (rc fq h271 m14 (rc fq h274 m13 (rc fq h351 m16 (rc fq h354 m15 (rc fq h418 m18 (rc fq h421 m17 (rc fq h513 m20 (rc fq h516 m19 (rc fq h627 m22 (rc fq h630 m21 (rc fq h738 m24 (rc fq h741 m23 (rc fq h877 m26 (rc fq h880 m25 (rc fq h1021 m28 (rc fq h1024 m27 (rc fq h1144 m30 (rc fq h1147 m29 (rc fq h1295 m32 (rc fq h1298 m31 (rc fq h1469 m34 (rc fq h1472 m33 (rc fq h1636 m36 (rc fq h1639 m35 (rc fq h1831 m38 (rc fq h1834 m37 (rc fq h2061 m40 (rc fq h2064 m39 (rc fq h2288 m42 (rc fq h2291 m41 (rc fq h2543 m44 (rc fq h2546 m43 (rc fq h2827 m46 (rc fq h2830 m45 (rc fq h3099 m48 (rc fq h3102 m47 (rc fq h3399 m50 (rc fq h3402 m49 (rc fq h3747 m52 (rc fq h3750 m51 (rc fq h4110 m54 (rc fq h4113 m53 (rc fq h4502 m56 (rc fq h4505 m55 (rc fq h4928 m58 (rc fq h4931 m57 (rc fq h5352 m60 (rc fq h5355 m59 (rc fq h5804 m62 (rc fq h5807 m61 (rc fq h6336 m64 (rc fq h6339 m63 (rc fq h6915 m66 (rc fq h6918 m65 (rc fq h7523 m68 (rc fq h7526 m67 (rc fq h8152 m70 (rc fq h8155 m69 (rc fq h8792 m72 (rc fq h8795 m71 (rc fq h9460 m74 (rc fq h9463 m73 (rc fq h10170 m76 (rc fq h10173 m75 (rc fq h10917 m78 (rc fq h10920 m77 (rc fq h11693 m80 (rc fq h11696 m79 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      · show Rows fq xs x1 xs; exact rc fq h12 m4 (rc fq h1 m1 (rc fq h55 m7 (rc fq h97 m9 (rc fq h15 m0 (rc fq h144 m11 (rc fq h228 m13 (rc fq h58 m2 (rc fq h217 m12 (rc fq h100 m3 (rc fq h305 m14 (rc fq h147 m5 (rc fq h219 m8 (rc fq h231 m6 (rc fq h307 m10 (rc fq h384 m17 (rc fq h461 m19 (rc fq h387 m15 (rc fq h539 m20 (rc fq h464 m16 (rc fq h541 m18 (rc fq h682 m23 (rc fq h803 m25 (rc fq h685 m21 (rc fq h903 m26 (rc fq h806 m22 (rc fq h905 m24 (rc fq h1082 m29 (rc fq h1215 m31 (rc fq h1085 m27 (rc fq h1321 m32 (rc fq h1218 m28 (rc fq h1323 m30 (rc fq h1552 m35 (rc fq h1729 m37 (rc fq h1555 m33 (rc fq h1866 m38 (rc fq h1732 m34 (rc fq h1868 m36 (rc fq h2174 m41 (rc fq h2411 m43 (rc fq h2177 m39 (rc fq h2569 m44 (rc fq h2414 m40 (rc fq h2571 m42 (rc fq h2962 m47 (rc fq h3244 m49 (rc fq h2965 m45 (rc fq h3434 m50 (rc fq h3247 m46 (rc fq h3436 m48 (rc fq h3928 m53 (rc fq h4301 m55 (rc fq h3931 m51 (rc fq h4537 m56 (rc fq h4304 m52 (rc fq h4539 m54 (rc fq h5139 m59 (rc fq h5573 m61 (rc fq h5142 m57 (rc fq h5848 m62 (rc fq h5576 m58 (rc fq h5850 m60 (rc fq h6625 m65 (rc fq h7214 m67 (rc fq h6628 m63 (rc fq h7558 m68 (rc fq h7217 m64 (rc fq h7560 m66 (rc fq h8471 m71 (rc fq h9121 m73 (rc fq h8474 m69 (rc fq h9504 m74 (rc fq h9124 m70 (rc fq h9506 m72 (rc fq h10543 m77 (rc fq h11300 m79 (rc fq h10546 m75 (rc fq h11737 m80 (rc fq h11303 m76 (rc fq h11739 m78 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      · show Rows fq xs x2 xs; exact rc fq h25 m5 (rc fq h57 m7 (rc fq h2 m2 (rc fq h318 m15 (rc fq h195 m12 (rc fq h28 m0 (rc fq h574 m21 (rc fq h60 m1 (rc fq h171 m11 (rc fq h960 m27 (rc fq h1384 m33 (rc fq h173 m8 (rc fq h196 m4 (rc fq h1942 m39 (rc fq h2684 m45 (rc fq h321 m3 (rc fq h661 m22 (rc fq h1120 m29 (rc fq h3562 m51 (rc fq h4711 m57 (rc fq h3443 m50 (rc fq h577 m6 (rc fq h663 m16 (rc fq h2212 m41 (rc fq h4546 m56 (rc fq h5187 m59 (rc fq h1875 m38 (rc fq h963 m9 (rc fq h1495 m34 (rc fq h1122 m17 (rc fq h3773 m52 (rc fq h5857 m62 (rc fq h2578 m44 (rc fq h1387 m10 (rc fq h1497 m28 (rc fq h3010 m47 (rc fq h4145 m54 (rc fq h5387 m60 (rc fq h1877 m26 (rc fq h1945 m13 (rc fq h2862 m46 (rc fq h2214 m23 (rc fq h4349 m55 (rc fq h5630 m61 (rc fq h2580 m32 (rc fq h2687 m14 (rc fq h2864 m40 (rc fq h3012 m35 (rc fq h3967 m53 (rc fq h4963 m58 (rc fq h3445 m20 (rc fq h3565 m18 (rc fq h3775 m30 (rc fq h3969 m48 (rc fq h4147 m36 (rc fq h4351 m42 (rc fq h4548 m24 (rc fq h4714 m19 (rc fq h4965 m49 (rc fq h5189 m25 (rc fq h5389 m37 (rc fq h5632 m43 (rc fq h5859 m31 (rc fq h7840 m69 (rc fq h9807 m75 (rc fq h10961 m78 (rc fq h9178 m73 (rc fq h8827 m72 (rc fq h11366 m79 (rc fq h7843 m63 (rc fq h10205 m76 (rc fq h11746 m80 (rc fq h8829 m67 (rc fq h9180 m66 (rc fq h10600 m77 (rc fq h9810 m64 (rc fq h10207 m70 (rc fq h10602 m74 (rc fq h10963 m65 (rc fq h11368 m68 (rc fq h11748 m71 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h99 m9 (rc fq h320 m15 (rc fq h3 m3 (rc fq h283 m14 (rc fq h641 m22 (rc fq h43 m0 (rc fq h1096 m29 (rc fq h2332 m42 (rc fq h102 m1 (rc fq h262 m13 (rc fq h1774 m37 (rc fq h3452 m50 (rc fq h264 m10 (rc fq h284 m4 (rc fq h323 m2 (rc fq h608 m21 (rc fq h999 m27 (rc fq h6043 m63 (rc fq h7922 m69 (rc fq h2776 m45 (rc fq h610 m16 (rc fq h642 m5 (rc fq h8530 m71 (rc fq h2087 m40 (rc fq h1504 m34 (rc fq h7567 m68 (rc fq h1001 m17 (rc fq h6362 m64 (rc fq h1097 m7 (rc fq h2223 m41 (rc fq h1602 m35 (rc fq h9513 m74 (rc fq h7264 m67 (rc fq h1506 m25 (rc fq h1604 m31 (rc fq h9189 m73 (rc fq h1775 m11 (rc fq h3311 m49 (rc fq h8836 m72 (rc fq h2089 m24 (rc fq h2225 m30 (rc fq h2334 m8 (rc fq h6950 m66 (rc fq h3134 m48 (rc fq h2774 m20 (rc fq h8187 m70 (rc fq h6666 m65 (rc fq h3136 m44 (rc fq h3313 m38 (rc fq h3454 m12 (rc fq h4816 m57 (rc fq h11755 m80 (rc fq h10620 m77 (rc fq h5650 m61 (rc fq h5396 m60 (rc fq h10214 m76 (rc fq h4818 m51 (rc fq h11386 m79 (rc fq h9919 m75 (rc fq h5398 m55 (rc fq h5652 m54 (rc fq h10970 m78 (rc fq h6046 m18 (rc fq h6364 m28 (rc fq h6668 m47 (rc fq h6952 m43 (rc fq h7266 m33 (rc fq h7569 m26 (rc fq h7924 m19 (rc fq h8189 m46 (rc fq h8532 m23 (rc fq h8838 m39 (rc fq h9191 m36 (rc fq h9515 m32 (rc fq h9921 m59 (rc fq h10216 m56 (rc fq h10622 m53 (rc fq h10972 m62 (rc fq h11388 m58 (rc fq h11757 m52 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


private lemma bound_2 {Q : Type} (fq : FischerQuandle Q) (d : Fin 2 → Q)
    (hgen : QGenerates Q fq d) : Nonempty (Q ↪ Fin 3) := by
  let x0 := d 0; let x1 := d 1
  rcases fq.fischer x0 x1 with h01 | h01
  · have h10 := fcr fq h01
    let xs : List Q := [x0, x1]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i; exact m0; exact m1
    · intro i; fin_cases i
      · exact rc fq (fq.idem x0) m0 (rc fq h01 m1 (rn fq xs _))
      · exact rc fq h10 m0 (rc fq (fq.idem x1) m1 (rn fq xs _))
  · let x2 := fq.op x0 x1
    have h_01 : fq.op x0 x1 = x2 := rfl
    have h_10 := fsw fq h01 h_01
    have h_02 := fiv fq h_01
    have h_12 := fiv fq h_10
    let xs : List Q := [x0, x1, x2]
    have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
    have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
    have m2 : x2 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i; exact m0; exact m1
    · intro i; fin_cases i
      · exact rc fq (fq.idem x0) m0 (rc fq h_01 m2 (rc fq h_02 m1 (rn fq xs _)))
      · exact rc fq h_10 m2 (rc fq (fq.idem x1) m1 (rc fq h_12 m0 (rn fq xs _)))



private lemma disc_split_3 {Q : Type} (fq : FischerQuandle Q) (d : Fin 3 → Q)
    (hgen : QGenerates Q fq d)
    (P : Fin 3 → Prop) (hP1 : ∃ i, P i) (hP0 : ∃ j, ¬ P j)
    (hcomm : ∀ i j, P i → ¬ P j → fq.op (d i) (d j) = d j)
    (hsub : ∀ (R : Type) (fr : FischerQuandle R) (g : Fin 2 → R),
      QGenerates R fr g → Nonempty (R ↪ Fin 3)) :
    Nonempty (Q ↪ Fin 9) := by
  classical
  obtain ⟨i0, hi0⟩ := hP1
  obtain ⟨j0, hj0⟩ := hP0
  let A : Set Q := ⋂ (S : Set Q) (_ : ∀ i, P i → d i ∈ S)
    (_ : ∀ x y, x ∈ S → y ∈ S → fq.op x y ∈ S), S
  let B : Set Q := ⋂ (S : Set Q) (_ : ∀ j, ¬ P j → d j ∈ S)
    (_ : ∀ x y, x ∈ S → y ∈ S → fq.op x y ∈ S), S
  have hA_mem : ∀ i, P i → d i ∈ A := fun i hi => by
    simp only [A, Set.mem_iInter]; intro S hS _; exact hS i hi
  have hB_mem : ∀ j, ¬ P j → d j ∈ B := fun j hj => by
    simp only [B, Set.mem_iInter]; intro S hS _; exact hS j hj
  have hA_op : ∀ x y, x ∈ A → y ∈ A → fq.op x y ∈ A := fun x y hx hy => by
    simp only [A, Set.mem_iInter] at hx hy ⊢
    intro S hS hop; exact hop x y (hx S hS hop) (hy S hS hop)
  have hB_op : ∀ x y, x ∈ B → y ∈ B → fq.op x y ∈ B := fun x y hx hy => by
    simp only [B, Set.mem_iInter] at hx hy ⊢
    intro S hS hop; exact hop x y (hx S hS hop) (hy S hS hop)
  have hAB : ∀ x ∈ A, ∀ y ∈ B, fq.op x y = y := by
    intro x hx
    have hAx : x ∈ {u : Q | ∀ j, ¬ P j → fq.op u (d j) = d j} := by
      simp only [A, Set.mem_iInter] at hx
      refine hx _ (fun i hi j hj => hcomm i j hi hj) ?_
      intro u v hu hv j hj
      calc fq.op (fq.op u v) (d j) = fq.op (fq.op u v) (fq.op u (d j)) := by rw [hu j hj]
        _ = fq.op u (fq.op v (d j)) := (fq.ldist u v (d j)).symm
        _ = fq.op u (d j) := by rw [hv j hj]
        _ = d j := hu j hj
    intro y hy
    simp only [B, Set.mem_iInter] at hy
    refine hy {v : Q | fq.op x v = v} (fun j hj => hAx j hj) ?_
    intro u v hu hv; show fq.op x (fq.op u v) = fq.op u v; rw [fq.ldist, hu, hv]
  have hBA : ∀ y ∈ B, ∀ x ∈ A, fq.op y x = x := fun y hy x hx => fq.comm_symm (hAB x hx y hy)
  have huniv : A ∪ B = Set.univ := by
    refine hgen (A ∪ B) (fun i => by by_cases h : P i; exact Or.inl (hA_mem i h); exact Or.inr (hB_mem i h)) ?_
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (hA_op x y hx hy)
    · rw [hAB x hx y hy]; exact Or.inr hy
    · rw [hBA x hx y hy]; exact Or.inl hy
    · exact Or.inr (hB_op x y hx hy)
  have hA_sub : Nonempty (A ↪ Fin 3) := by
    let fqA : FischerQuandle A :=
      { op := fun x y => ⟨fq.op x.1 y.1, hA_op x.1 y.1 x.2 y.2⟩
        idem := fun x => Subtype.ext (fq.idem x.1)
        invol := fun x y => Subtype.ext (fq.invol x.1 y.1)
        ldist := fun x y z => Subtype.ext (fq.ldist x.1 y.1 z.1)
        fischer := fun x y => (fq.fischer x.1 y.1).imp Subtype.ext Subtype.ext }
    let gA : Fin 2 → A := fun m =>
      let idx : Fin 3 := j0.succAbove m
      if h : P idx then ⟨d idx, hA_mem idx h⟩ else ⟨d i0, hA_mem i0 hi0⟩
    refine hsub A fqA gA ?_
    intro S hS hop; apply Set.eq_univ_of_forall; intro x
    have hxA : x.1 ∈ A := x.2; simp only [A, Set.mem_iInter] at hxA
    have hmem := hxA {u : Q | ∃ h : u ∈ A, (⟨u, h⟩ : A) ∈ S} ?_ ?_
    · exact hmem.2
    · intro i hi
      have hne : i ≠ j0 := fun heq => hj0 (heq ▸ hi)
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
      refine ⟨hA_mem i hi, ?_⟩
      have hgm := hS m; dsimp only [gA] at hgm; rw [hm, dif_pos hi] at hgm; exact hgm
    · rintro u v ⟨hu, huS⟩ ⟨hv, hvS⟩; exact ⟨hA_op u v hu hv, hop ⟨u, hu⟩ ⟨v, hv⟩ huS hvS⟩
  have hB_sub : Nonempty (B ↪ Fin 3) := by
    let fqB : FischerQuandle B :=
      { op := fun x y => ⟨fq.op x.1 y.1, hB_op x.1 y.1 x.2 y.2⟩
        idem := fun x => Subtype.ext (fq.idem x.1)
        invol := fun x y => Subtype.ext (fq.invol x.1 y.1)
        ldist := fun x y z => Subtype.ext (fq.ldist x.1 y.1 z.1)
        fischer := fun x y => (fq.fischer x.1 y.1).imp Subtype.ext Subtype.ext }
    let gB : Fin 2 → B := fun m =>
      let idx : Fin 3 := i0.succAbove m
      if h : ¬ P idx then ⟨d idx, hB_mem idx h⟩ else ⟨d j0, hB_mem j0 hj0⟩
    refine hsub B fqB gB ?_
    intro S hS hop; apply Set.eq_univ_of_forall; intro x
    have hxB : x.1 ∈ B := x.2; simp only [B, Set.mem_iInter] at hxB
    have hmem := hxB {u : Q | ∃ h : u ∈ B, (⟨u, h⟩ : B) ∈ S} ?_ ?_
    · exact hmem.2
    · intro j hj
      have hne : j ≠ i0 := fun heq => hj (heq ▸ hi0)
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
      refine ⟨hB_mem j hj, ?_⟩
      have hgm := hS m; dsimp only [gB] at hgm; rw [hm, dif_pos hj] at hgm; exact hgm
    · rintro u v ⟨hu, huS⟩ ⟨hv, hvS⟩; exact ⟨hB_op u v hu hv, hop ⟨u, hu⟩ ⟨v, hv⟩ huS hvS⟩
  obtain ⟨eA⟩ := hA_sub; obtain ⟨eB⟩ := hB_sub
  refine ⟨⟨fun x => if h : x ∈ A then ⟨(eA ⟨x, h⟩).val, by omega⟩
      else ⟨3 + (eB ⟨x, (by rw [huniv]; trivial : x ∈ A ∪ B).resolve_left h⟩).val, by omega⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [dif_pos hx, dif_pos hy, Fin.mk.injEq] at hxy
    exact congrArg Subtype.val (eA.injective (Fin.ext hxy))
  · simp only [dif_pos hx, dif_neg hy, Fin.mk.injEq] at hxy; omega
  · simp only [dif_neg hx, dif_pos hy, Fin.mk.injEq] at hxy; omega
  · simp only [dif_neg hx, dif_neg hy, Fin.mk.injEq] at hxy
    have hxB : x ∈ B := (by rw [huniv]; trivial : x ∈ A ∪ B).resolve_left hx
    have hyB : y ∈ B := (by rw [huniv]; trivial : y ∈ A ∪ B).resolve_left hy
    have hval : (eB ⟨x, hxB⟩).val = (eB ⟨y, hyB⟩).val := by omega
    exact congrArg Subtype.val (eB.injective (Fin.ext hval))



private lemma disc_split_4 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d)
    (P : Fin 4 → Prop) (hP1 : ∃ i, P i) (hP0 : ∃ j, ¬ P j)
    (hcomm : ∀ i j, P i → ¬ P j → fq.op (d i) (d j) = d j)
    (hsub : ∀ (R : Type) (fr : FischerQuandle R) (g : Fin 3 → R),
      QGenerates R fr g → Nonempty (R ↪ Fin 9)) :
    Nonempty (Q ↪ Fin 81) := by
  classical
  obtain ⟨i0, hi0⟩ := hP1
  obtain ⟨j0, hj0⟩ := hP0
  let A : Set Q := ⋂ (S : Set Q) (_ : ∀ i, P i → d i ∈ S)
    (_ : ∀ x y, x ∈ S → y ∈ S → fq.op x y ∈ S), S
  let B : Set Q := ⋂ (S : Set Q) (_ : ∀ j, ¬ P j → d j ∈ S)
    (_ : ∀ x y, x ∈ S → y ∈ S → fq.op x y ∈ S), S
  have hA_mem : ∀ i, P i → d i ∈ A := fun i hi => by
    simp only [A, Set.mem_iInter]; intro S hS _; exact hS i hi
  have hB_mem : ∀ j, ¬ P j → d j ∈ B := fun j hj => by
    simp only [B, Set.mem_iInter]; intro S hS _; exact hS j hj
  have hA_op : ∀ x y, x ∈ A → y ∈ A → fq.op x y ∈ A := fun x y hx hy => by
    simp only [A, Set.mem_iInter] at hx hy ⊢
    intro S hS hop; exact hop x y (hx S hS hop) (hy S hS hop)
  have hB_op : ∀ x y, x ∈ B → y ∈ B → fq.op x y ∈ B := fun x y hx hy => by
    simp only [B, Set.mem_iInter] at hx hy ⊢
    intro S hS hop; exact hop x y (hx S hS hop) (hy S hS hop)
  have hAB : ∀ x ∈ A, ∀ y ∈ B, fq.op x y = y := by
    intro x hx
    have hAx : x ∈ {u : Q | ∀ j, ¬ P j → fq.op u (d j) = d j} := by
      simp only [A, Set.mem_iInter] at hx
      refine hx _ (fun i hi j hj => hcomm i j hi hj) ?_
      intro u v hu hv j hj
      calc fq.op (fq.op u v) (d j) = fq.op (fq.op u v) (fq.op u (d j)) := by rw [hu j hj]
        _ = fq.op u (fq.op v (d j)) := (fq.ldist u v (d j)).symm
        _ = fq.op u (d j) := by rw [hv j hj]
        _ = d j := hu j hj
    intro y hy
    simp only [B, Set.mem_iInter] at hy
    refine hy {v : Q | fq.op x v = v} (fun j hj => hAx j hj) ?_
    intro u v hu hv; show fq.op x (fq.op u v) = fq.op u v; rw [fq.ldist, hu, hv]
  have hBA : ∀ y ∈ B, ∀ x ∈ A, fq.op y x = x := fun y hy x hx => fq.comm_symm (hAB x hx y hy)
  have huniv : A ∪ B = Set.univ := by
    refine hgen (A ∪ B) (fun i => by by_cases h : P i; exact Or.inl (hA_mem i h); exact Or.inr (hB_mem i h)) ?_
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (hA_op x y hx hy)
    · rw [hAB x hx y hy]; exact Or.inr hy
    · rw [hBA x hx y hy]; exact Or.inl hy
    · exact Or.inr (hB_op x y hx hy)
  have hA_sub : Nonempty (A ↪ Fin 9) := by
    let fqA : FischerQuandle A :=
      { op := fun x y => ⟨fq.op x.1 y.1, hA_op x.1 y.1 x.2 y.2⟩
        idem := fun x => Subtype.ext (fq.idem x.1)
        invol := fun x y => Subtype.ext (fq.invol x.1 y.1)
        ldist := fun x y z => Subtype.ext (fq.ldist x.1 y.1 z.1)
        fischer := fun x y => (fq.fischer x.1 y.1).imp Subtype.ext Subtype.ext }
    let gA : Fin 3 → A := fun m =>
      let idx : Fin 4 := j0.succAbove m
      if h : P idx then ⟨d idx, hA_mem idx h⟩ else ⟨d i0, hA_mem i0 hi0⟩
    refine hsub A fqA gA ?_
    intro S hS hop; apply Set.eq_univ_of_forall; intro x
    have hxA : x.1 ∈ A := x.2; simp only [A, Set.mem_iInter] at hxA
    have hmem := hxA {u : Q | ∃ h : u ∈ A, (⟨u, h⟩ : A) ∈ S} ?_ ?_
    · exact hmem.2
    · intro i hi
      have hne : i ≠ j0 := fun heq => hj0 (heq ▸ hi)
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
      refine ⟨hA_mem i hi, ?_⟩
      have hgm := hS m; dsimp only [gA] at hgm; rw [hm, dif_pos hi] at hgm; exact hgm
    · rintro u v ⟨hu, huS⟩ ⟨hv, hvS⟩; exact ⟨hA_op u v hu hv, hop ⟨u, hu⟩ ⟨v, hv⟩ huS hvS⟩
  have hB_sub : Nonempty (B ↪ Fin 9) := by
    let fqB : FischerQuandle B :=
      { op := fun x y => ⟨fq.op x.1 y.1, hB_op x.1 y.1 x.2 y.2⟩
        idem := fun x => Subtype.ext (fq.idem x.1)
        invol := fun x y => Subtype.ext (fq.invol x.1 y.1)
        ldist := fun x y z => Subtype.ext (fq.ldist x.1 y.1 z.1)
        fischer := fun x y => (fq.fischer x.1 y.1).imp Subtype.ext Subtype.ext }
    let gB : Fin 3 → B := fun m =>
      let idx : Fin 4 := i0.succAbove m
      if h : ¬ P idx then ⟨d idx, hB_mem idx h⟩ else ⟨d j0, hB_mem j0 hj0⟩
    refine hsub B fqB gB ?_
    intro S hS hop; apply Set.eq_univ_of_forall; intro x
    have hxB : x.1 ∈ B := x.2; simp only [B, Set.mem_iInter] at hxB
    have hmem := hxB {u : Q | ∃ h : u ∈ B, (⟨u, h⟩ : B) ∈ S} ?_ ?_
    · exact hmem.2
    · intro j hj
      have hne : j ≠ i0 := fun heq => hj (heq ▸ hi0)
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
      refine ⟨hB_mem j hj, ?_⟩
      have hgm := hS m; dsimp only [gB] at hgm; rw [hm, dif_pos hj] at hgm; exact hgm
    · rintro u v ⟨hu, huS⟩ ⟨hv, hvS⟩; exact ⟨hB_op u v hu hv, hop ⟨u, hu⟩ ⟨v, hv⟩ huS hvS⟩
  obtain ⟨eA⟩ := hA_sub; obtain ⟨eB⟩ := hB_sub
  refine ⟨⟨fun x => if h : x ∈ A then ⟨(eA ⟨x, h⟩).val, by omega⟩
      else ⟨9 + (eB ⟨x, (by rw [huniv]; trivial : x ∈ A ∪ B).resolve_left h⟩).val, by omega⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [dif_pos hx, dif_pos hy, Fin.mk.injEq] at hxy
    exact congrArg Subtype.val (eA.injective (Fin.ext hxy))
  · simp only [dif_pos hx, dif_neg hy, Fin.mk.injEq] at hxy; omega
  · simp only [dif_neg hx, dif_pos hy, Fin.mk.injEq] at hxy; omega
  · simp only [dif_neg hx, dif_neg hy, Fin.mk.injEq] at hxy
    have hxB : x ∈ B := (by rw [huniv]; trivial : x ∈ A ∪ B).resolve_left hx
    have hyB : y ∈ B := (by rw [huniv]; trivial : y ∈ A ∪ B).resolve_left hy
    have hval : (eB ⟨x, hxB⟩).val = (eB ⟨y, hyB⟩).val := by omega
    exact congrArg Subtype.val (eB.injective (Fin.ext hval))


private lemma bound_3 {Q : Type} (fq : FischerQuandle Q) (d : Fin 3 → Q)
    (hgen : QGenerates Q fq d) : Nonempty (Q ↪ Fin 9) := by
  rcases fq.fischer (d 0) (d 1) with he0 | he0
  ·
    rcases fq.fischer (d 0) (d 2) with he1 | he1
    ·
      rcases fq.fischer (d 1) (d 2) with he2 | he2
      ·
        refine disc_split_3 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_2 fr g hg
        intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
        · exact he0
        · exact he1
      ·
        refine disc_split_3 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_2 fr g hg
        intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
        · exact he0
        · exact he1
    ·
      rcases fq.fischer (d 1) (d 2) with he2 | he2
      ·
        refine disc_split_3 fq d hgen (fun i => i = 0 ∨ i = 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_2 fr g hg
        intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
        · exact he0
        · exact fcr fq he2
      ·
        let e : Equiv.Perm (Fin 3) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
        exact case_3_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he1.symm he2.symm he0
  ·
    rcases fq.fischer (d 0) (d 2) with he1 | he1
    ·
      rcases fq.fischer (d 1) (d 2) with he2 | he2
      ·
        refine disc_split_3 fq d hgen (fun i => i = 0 ∨ i = 1) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_2 fr g hg
        intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
        · exact he1
        · exact he2
      ·
        let e : Equiv.Perm (Fin 3) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
        exact case_3_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he0.symm he2 he1
    ·
      rcases fq.fischer (d 1) (d 2) with he2 | he2
      ·
        let e : Equiv.Perm (Fin 3) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
        exact case_3_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2
      ·
        let e : Equiv.Perm (Fin 3) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
        exact case_3_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2

lemma bound_4 {Q : Type} (fq : FischerQuandle Q) (d : Fin 4 → Q)
    (hgen : QGenerates Q fq d) : Nonempty (Q ↪ Fin 81) := by
  rcases fq.fischer (d 0) (d 1) with he0 | he0
  ·
    rcases fq.fischer (d 0) (d 2) with he1 | he1
    ·
      rcases fq.fischer (d 0) (d 3) with he2 | he2
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact he2
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact fcr fq he4
              · exact fcr fq he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 2 ∨ i = 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact fcr fq he3
              · exact fcr fq he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 3) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he1
              · exact he3
              · exact fcr fq he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he2.symm he4.symm he5.symm he0 he1 he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he1
              · exact fcr fq he4
              · exact fcr fq he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he5 (fcr fq he1) he3.symm he2.symm (fcr fq he4) he0
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he4 (fcr fq he0) he3 he2.symm (fcr fq he5) he1
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he4.symm he5.symm he2.symm he3 (fcr fq he0) (fcr fq he1)
    ·
      rcases fq.fischer (d 0) (d 3) with he2 | he2
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he2
              · exact fcr fq he3
              · exact he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 2 ∨ i = 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact fcr fq he3
              · exact fcr fq he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact he2
              · exact fcr fq he3
              · exact he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he5 (fcr fq he3) he1.symm he4.symm (fcr fq he2) (fcr fq he0)
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 2) ⟨0, by decide⟩ ⟨3, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he2
              · exact he4
              · exact he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he1.symm he3.symm he5 he0 he2 he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he3 (fcr fq he0) he4 he1.symm he5 he2
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he3.symm he5 he1.symm he4 (fcr fq he0) (fcr fq he2)
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 2 ∨ i = 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact fcr fq he3
              · exact fcr fq he4
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 2 ∨ i = 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he0
              · exact fcr fq he3
              · exact fcr fq he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he2 he0 he1 he4.symm (fcr fq he5) he3
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he2.symm he5.symm he4.symm he1 he0 (fcr fq he3)
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he1 he0 he2 he3.symm he5 he4
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he1.symm he5 he3.symm he2 he0 (fcr fq he4)
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G03 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2 he3 he4 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) he5 he1.symm he3.symm he2.symm he4.symm he0
  ·
    rcases fq.fischer (d 0) (d 2) with he1 | he1
    ·
      rcases fq.fischer (d 0) (d 3) with he2 | he2
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he1
              · exact he2
              · exact he3
              · exact he4
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he1
              · exact he2
              · exact he3
              · exact he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 3) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he1
              · exact he3
              · exact fcr fq he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he4 he3 he0.symm he5.symm (fcr fq he2) (fcr fq he1)
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 2) ⟨0, by decide⟩ ⟨3, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he2
              · exact he4
              · exact he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he3 he4 he0.symm he5 (fcr fq he1) (fcr fq he2)
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he0.symm he3 he4 he1 he2 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he3 he4 he0.symm he5 (fcr fq he1) (fcr fq he2)
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 3) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he1
              · exact he3
              · exact fcr fq he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he2 he1 he0 he5.symm (fcr fq he4) (fcr fq he3)
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 3) ⟨0, by decide⟩ ⟨2, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he1
              · exact he3
              · exact fcr fq he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he2.symm he4.symm he5.symm he0 he1 he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2 he3 he4 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G03 fq (d ∘ e) (qgen_reindex fq d e hgen) he1 he0 he2 he3.symm he5 he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he0.symm he4 he3 he2 he1 (fcr fq he5)
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) he4 he0.symm he3 he2.symm he5.symm he1
    ·
      rcases fq.fischer (d 0) (d 3) with he2 | he2
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 2) ⟨0, by decide⟩ ⟨3, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he2
              · exact he4
              · exact he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he1 he2 he0 he5 (fcr fq he3) (fcr fq he4)
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he2 he1 he4 he3 (fcr fq he5)
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G03 fq (d ∘ e) (qgen_reindex fq d e hgen) he2 he0 he1 he4.symm he5.symm he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              refine disc_split_4 fq d hgen (fun i => i = 0 ∨ i = 1 ∨ i = 2) ⟨0, by decide⟩ ⟨3, by decide⟩ ?_ fun _ fr g hg => bound_3 fr g hg
              intro i j hi hj; fin_cases i <;> fin_cases j <;> simp at hi hj
              · exact he2
              · exact he4
              · exact he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he1.symm he3.symm he5 he0 he2 he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he0.symm he3 he4 he1 he2 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) he3 he0.symm he4 he1.symm he5 he2
      ·
        rcases fq.fischer (d 1) (d 2) with he3 | he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2 he3 he4 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he1 he2 he0 he5 (fcr fq he3) (fcr fq he4)
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he2 he1 he4 he3 (fcr fq he5)
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) he2 he0 he1 he4.symm he5.symm he3
        ·
          rcases fq.fischer (d 1) (d 3) with he4 | he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2 he3 he4 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) he1 he0 he2 he3.symm he5 he4
          ·
            rcases fq.fischer (d 2) (d 3) with he5 | he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2 he3 he4 he5
            ·
              let e : Equiv.Perm (Fin 4) := ⟨fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, fun i => match i with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩, by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
              exact case_4_G05 fq (d ∘ e) (qgen_reindex fq d e hgen) he0 he1 he2 he3 he4 he5


end OMA.P_mo_487456_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_487456_R1_H3_R1_H3_R1_H2_R1.H1 :=
  fun _ op d idem invol ldist fischer hgen =>
    OMA.P_mo_487456_R1_H3_R1_H3_R1_H2_R1_H1.bound_4 ⟨op, idem, invol, ldist, fischer⟩ d hgen
