import OMAReductions.R_mo_487456_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_487456_R1_H3_R1_H3_R1_H2_R1

namespace OMA.P_mo_487456_R1_H3_R1_H3_R1_H2_R1_H2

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


private theorem case_5_G00 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h6 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h7 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = d 2) (h10 : fq.op (d 1) (d 3) = d 3) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = d 3) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h9
  have h16 := fcr fq h10
  have h17 := fcr fq h11
  have h18 := fcr fq h12
  have h19 := fcr fq h13
  have h20 := fcr fq h14
  let x5 := fq.op x0 x1; have h21 : fq.op x0 x1 = x5 := rfl
  have h23 := fsw fq h5 h21
  have h24 := fiv fq h21
  have h26 := fiv fq h23
  have h32 := fsp fq h23 h9 h6
  have h33 := h32.symm
  have h34 := fsp fq h23 h10 h7
  have h35 := h34.symm
  have h36 := fsp fq h23 h11 h8
  have h37 := h36.symm
  let x6 := fq.op x0 x2; have h38 : fq.op x0 x2 = x6 := rfl
  have h40 := fsw fq h6 h38
  have h41 := fiv fq h38
  have h43 := fiv fq h40
  have h49 := fcp fq h21 h38 h9
  have h53 := fsp fq h40 h12 h7
  have h54 := h53.symm
  have h55 := fsp fq h40 h13 h8
  have h56 := h55.symm
  let x7 := fq.op x0 x3; have h57 : fq.op x0 x3 = x7 := rfl
  have h59 := fsw fq h7 h57
  have h60 := fiv fq h57
  have h62 := fiv fq h59
  have h68 := fcp fq h21 h57 h10
  have h72 := fcp fq h38 h57 h12
  have h76 := fsp fq h59 h14 h8
  have h77 := h76.symm
  let x8 := fq.op x0 x4; have h78 : fq.op x0 x4 = x8 := rfl
  have h80 := fsw fq h8 h78
  have h81 := fiv fq h78
  have h83 := fiv fq h80
  have h89 := fcp fq h21 h78 h11
  have h91 := h37.symm
  have h92 := fsl fq h21 h81 h91
  have h93 := fcp fq h38 h78 h13
  have h95 := h56.symm
  have h96 := fsl fq h38 h81 h95
  have h97 := fcp fq h57 h78 h14
  let x9 := fq.op x1 x6; have h101 : fq.op x1 x6 = x9 := rfl
  have h104 := fiv fq h101
  have h112 := fdf fq h23 h9 h38 h101
  have h113 := fsr fq h33 h112
  have h114 := fiv fq h113
  have h122 := fdb fq h21 h41 h101 h112
  let x10 := fq.op x1 x7; have h128 : fq.op x1 x7 = x10 := rfl
  have h131 := fiv fq h128
  have h139 := fdf fq h23 h10 h57 h128
  have h140 := fsr fq h35 h139
  have h141 := fiv fq h140
  have h149 := fdb fq h21 h60 h128 h139
  let x11 := fq.op x1 x8; have h157 : fq.op x1 x8 = x11 := rfl
  have h160 := fiv fq h157
  have h168 := fdf fq h23 h11 h78 h157
  have h169 := fsr fq h37 h168
  have h170 := fiv fq h169
  have h178 := fdb fq h21 h81 h157 h168
  let x12 := fq.op x2 x7; have h188 : fq.op x2 x7 = x12 := rfl
  have h191 := fiv fq h188
  have h199 := fdf fq h40 h12 h57 h188
  have h200 := fsr fq h54 h199
  have h201 := fiv fq h200
  have h209 := fdb fq h38 h60 h188 h199
  have h215 := fcp fq h113 h188 h68
  have h217 := fcp fq h140 h200 h49
  rcases fq.fischer x11 x12 with h219 | h219
  ·
    let x13 := fq.op x1 x12; have h221 : fq.op x1 x12 = x13 := rfl
    have h224 := fiv fq h221
    have h232 := fcp fq h23 h221 h209
    have h235 := fdf fq h9 h128 h188 h221
    have h237 := fiv fq h235
    have h245 := fdf fq h10 h101 h200 h221
    have h247 := fiv fq h245
    have h256 := fcl fq h101 h224 h215
    have h258 := fcl fq h128 h224 h217
    have h261 := fcl fq h157 h224 h219
    let x14 := fq.op x0 x13; have h263 : fq.op x0 x13 = x14 := rfl
    have h266 := fiv fq h263
    have h284 := fcl fq h21 h266 h232
    have h296 := fcl fq h38 h266 h256
    have h308 := fcl fq h57 h266 h258
    have h311 := fcl fq h78 h266 h261
    let x15 := fq.op x2 x8; have h314 : fq.op x2 x8 = x15 := rfl
    have h317 := fiv fq h314
    have h325 := fdf fq h40 h13 h78 h314
    have h326 := fsr fq h56 h325
    have h327 := fiv fq h326
    have h335 := fdb fq h38 h81 h314 h325
    have h341 := fcp fq h113 h314 h89
    have h348 := fcp fq h314 h237 h261
    have h349 := fcr fq h348
    have h351 := fcp fq h169 h326 h49
    let x16 := fq.op x1 x15; have h353 : fq.op x1 x15 = x16 := rfl
    have h356 := fiv fq h353
    have h364 := fcp fq h23 h353 h335
    have h367 := fdf fq h9 h157 h314 h353
    have h369 := fiv fq h367
    have h378 := fdf fq h11 h101 h326 h353
    have h380 := fiv fq h378
    have h388 := fcl fq h101 h356 h341
    have h391 := fcl fq h128 h356 h349
    have h393 := fcl fq h157 h356 h351
    let x17 := fq.op x0 x16; have h399 : fq.op x0 x16 = x17 := rfl
    have h402 := fiv fq h399
    have h420 := fcl fq h21 h402 h364
    have h432 := fcl fq h38 h402 h388
    have h435 := fcl fq h57 h402 h391
    have h447 := fcl fq h78 h402 h393
    let x18 := fq.op x3 x8; have h454 : fq.op x3 x8 = x18 := rfl
    have h457 := fiv fq h454
    have h465 := fdf fq h59 h14 h78 h454
    have h466 := fsr fq h77 h465
    have h467 := fiv fq h466
    have h475 := fdb fq h57 h81 h454 h465
    have h481 := fcp fq h140 h454 h89
    have h483 := fcp fq h200 h454 h93
    have h506 := fcp fq h454 h247 h261
    have h507 := fcr fq h506
    have h509 := fcp fq h169 h466 h68
    have h511 := fcp fq h326 h466 h72
    let x19 := fq.op x1 x18; have h513 : fq.op x1 x18 = x19 := rfl
    have h516 := fiv fq h513
    have h524 := fcp fq h23 h513 h475
    have h528 := fdf fq h10 h157 h454 h513
    have h530 := fiv fq h528
    have h538 := fdf fq h11 h128 h466 h513
    have h540 := fiv fq h538
    have h549 := fcl fq h101 h516 h507
    have h551 := fcl fq h128 h516 h481
    have h553 := fcl fq h157 h516 h509
    let x20 := fq.op x0 x19; have h579 : fq.op x0 x19 = x20 := rfl
    have h582 := fiv fq h579
    have h600 := fcl fq h21 h582 h524
    have h603 := fcl fq h38 h582 h549
    have h615 := fcl fq h57 h582 h551
    have h627 := fcl fq h78 h582 h553
    let x21 := fq.op x2 x18; have h654 : fq.op x2 x18 = x21 := rfl
    have h657 := fiv fq h654
    have h665 := fcp fq h40 h654 h475
    have h669 := fdf fq h12 h314 h454 h654
    have h671 := fiv fq h669
    have h679 := fdf fq h13 h188 h466 h654
    have h681 := fiv fq h679
    have h699 := fcl fq h113 h657 h507
    have h701 := fcl fq h188 h657 h483
    have h703 := fcl fq h314 h657 h511
    let x22 := fq.op x0 x21; have h731 : fq.op x0 x21 = x22 := rfl
    have h734 := fiv fq h731
    have h743 := fcl fq h21 h734 h699
    have h755 := fcl fq h38 h734 h665
    have h767 := fcl fq h57 h734 h701
    have h779 := fcl fq h78 h734 h703
    let x23 := fq.op x1 x21; have h817 : fq.op x1 x21 = x23 := rfl
    have h820 := fiv fq h817
    have h829 := fdf fq h23 h817 h731 h743
    have h831 := fiv fq h829
    have h838 := fdb fq h21 h731 h817 h831
    have h840 := fdf fq h9 h513 h654 h817
    have h842 := fiv fq h840
    have h860 := fdf fq h10 h353 h669 h817
    have h862 := fiv fq h860
    have h880 := fdf fq h11 h221 h679 h817
    have h882 := fiv fq h880
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h21 m5 (rc fq h38 m6 (rc fq h57 m7 (rc fq h78 m8 (rc fq h24 m1 (rc fq h41 m2 (rc fq h60 m3 (rc fq h81 m4 (rc fq h122 m9 (rc fq h149 m10 (rc fq h178 m11 (rc fq h209 m12 (rc fq h263 m14 (rc fq h266 m13 (rc fq h335 m15 (rc fq h399 m17 (rc fq h402 m16 (rc fq h475 m18 (rc fq h579 m20 (rc fq h582 m19 (rc fq h731 m22 (rc fq h734 m21 (rc fq h838 m23 (rn fq xs _))))))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h23 m5 (rc fq h1 m1 (rc fq h9 m2 (rc fq h10 m3 (rc fq h11 m4 (rc fq h26 m0 (rc fq h101 m9 (rc fq h128 m10 (rc fq h157 m11 (rc fq h104 m6 (rc fq h131 m7 (rc fq h160 m8 (rc fq h221 m13 (rc fq h224 m12 (rc fq h284 m14 (rc fq h353 m16 (rc fq h356 m15 (rc fq h420 m17 (rc fq h513 m19 (rc fq h516 m18 (rc fq h600 m20 (rc fq h817 m23 (rc fq h743 m22 (rc fq h820 m21 (rn fq xs _))))))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h40 m6 (rc fq h15 m1 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h113 m9 (rc fq h43 m0 (rc fq h188 m12 (rc fq h314 m15 (rc fq h114 m5 (rc fq h235 m13 (rc fq h367 m16 (rc fq h191 m7 (rc fq h237 m10 (rc fq h296 m14 (rc fq h317 m8 (rc fq h369 m11 (rc fq h432 m17 (rc fq h654 m21 (rc fq h840 m23 (rc fq h603 m20 (rc fq h657 m18 (rc fq h755 m22 (rc fq h842 m19 (rn fq xs _))))))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h59 m7 (rc fq h16 m1 (rc fq h18 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h140 m10 (rc fq h200 m12 (rc fq h62 m0 (rc fq h454 m18 (rc fq h245 m13 (rc fq h141 m5 (rc fq h528 m19 (rc fq h201 m6 (rc fq h247 m9 (rc fq h308 m14 (rc fq h669 m21 (rc fq h860 m23 (rc fq h435 m17 (rc fq h457 m8 (rc fq h530 m11 (rc fq h615 m20 (rc fq h671 m15 (rc fq h767 m22 (rc fq h862 m16 (rn fq xs _))))))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h80 m8 (rc fq h17 m1 (rc fq h19 m2 (rc fq h20 m3 (rc fq h4 m4 (rc fq h169 m11 (rc fq h326 m15 (rc fq h466 m18 (rc fq h83 m0 (rc fq h378 m16 (rc fq h538 m19 (rc fq h170 m5 (rc fq h679 m21 (rc fq h880 m23 (rc fq h311 m14 (rc fq h327 m6 (rc fq h380 m9 (rc fq h447 m17 (rc fq h467 m7 (rc fq h540 m10 (rc fq h627 m20 (rc fq h681 m12 (rc fq h779 m22 (rc fq h882 m13 (rn fq xs _))))))))))))))))))))))))
  ·
    let x13 := fq.op x1 x12; have h220 : fq.op x1 x12 = x13 := rfl
    have h223 := fiv fq h220
    have h231 := fcp fq h23 h220 h209
    have h234 := fdf fq h9 h128 h188 h220
    have h236 := fiv fq h234
    have h244 := fdf fq h10 h101 h200 h220
    have h246 := fiv fq h244
    have h255 := fcl fq h101 h223 h215
    have h257 := fcl fq h128 h223 h217
    have h260 := fsl fq h157 h223 h219
    let x14 := fq.op x0 x13; have h261 : fq.op x0 x13 = x14 := rfl
    have h264 := fiv fq h261
    have h282 := fcl fq h21 h264 h231
    have h294 := fcl fq h38 h264 h255
    have h306 := fcl fq h57 h264 h257
    let x15 := fq.op x2 x8; have h311 : fq.op x2 x8 = x15 := rfl
    have h314 := fiv fq h311
    have h322 := fdf fq h40 h13 h78 h311
    have h323 := fsr fq h56 h322
    have h324 := fiv fq h323
    have h332 := fdb fq h38 h81 h311 h322
    have h338 := fcp fq h113 h311 h89
    have h340 := fcp fq h188 h311 h97
    have h347 := fcp fq h169 h323 h49
    let x16 := fq.op x1 x15; have h349 : fq.op x1 x15 = x16 := rfl
    have h352 := fiv fq h349
    have h360 := fcp fq h23 h349 h332
    have h363 := fdf fq h9 h157 h311 h349
    have h365 := fiv fq h363
    have h374 := fdf fq h11 h101 h323 h349
    have h376 := fiv fq h374
    have h384 := fcl fq h101 h352 h338
    have h388 := fcl fq h157 h352 h347
    have h390 := fcp fq h220 h349 h340
    let x17 := fq.op x0 x16; have h394 : fq.op x0 x16 = x17 := rfl
    have h397 := fiv fq h394
    have h415 := fcl fq h21 h397 h360
    have h427 := fcl fq h38 h397 h384
    have h441 := fcl fq h78 h397 h388
    have h445 := fcp fq h261 h394 h390
    let x18 := fq.op x3 x8; have h448 : fq.op x3 x8 = x18 := rfl
    have h451 := fiv fq h448
    have h459 := fdf fq h59 h14 h78 h448
    have h460 := fsr fq h77 h459
    have h461 := fiv fq h460
    have h469 := fdb fq h57 h81 h448 h459
    have h471 := fsp fq h16 h448 h92
    have h473 := fsp fq h18 h448 h96
    have h474 := fsp fq h38 h469 h473
    have h475 := fcp fq h140 h448 h89
    have h477 := fcp fq h200 h448 h93
    have h482 := fsp fq h448 h246 h260
    have h483 := h482.symm
    have h484 := fcp fq h169 h460 h68
    have h486 := fcp fq h323 h460 h72
    let x19 := fq.op x1 x18; have h491 : fq.op x1 x18 = x19 := rfl
    have h494 := fiv fq h491
    have h502 := fcp fq h23 h491 h469
    have h506 := fdf fq h10 h157 h448 h491
    have h508 := fiv fq h506
    have h516 := fdf fq h11 h128 h460 h491
    have h518 := fiv fq h516
    have h528 := fcl fq h128 h494 h475
    have h530 := fcl fq h157 h494 h484
    let x20 := fq.op x0 x19; have h540 : fq.op x0 x19 = x20 := rfl
    have h543 := fiv fq h540
    have h561 := fcl fq h21 h543 h502
    have h565 := fdf fq h57 h178 h506 h540
    have h567 := fiv fq h565
    have h575 := fcl fq h57 h543 h528
    have h587 := fcl fq h78 h543 h530
    let x21 := fq.op x2 x18; have h598 : fq.op x2 x18 = x21 := rfl
    have h601 := fiv fq h598
    have h609 := fcp fq h40 h598 h469
    have h611 := fsl fq h40 h601 h474
    have h612 := fsp fq h15 h598 h471
    have h613 := fdf fq h12 h311 h448 h598
    have h615 := fiv fq h613
    have h623 := fdf fq h13 h188 h460 h598
    have h625 := fiv fq h623
    have h634 := fsl fq h113 h601 h483
    have h635 := fcl fq h188 h601 h477
    have h637 := fcl fq h311 h601 h486
    let x22 := fq.op x0 x21; have h651 : fq.op x0 x21 = x22 := rfl
    have h653 := fsw fq h611 h651
    have h654 := fiv fq h651
    have h663 := fsl fq h21 h654 h634
    have h664 := fdf fq h38 h469 h598 h651
    have h666 := fiv fq h664
    have h674 := fcl fq h38 h654 h609
    have h686 := fcl fq h57 h654 h635
    have h698 := fcl fq h78 h654 h637
    let x23 := fq.op x1 x21; have h712 : fq.op x1 x21 = x23 := rfl
    have h714 := fsw fq h612 h712
    have h715 := fiv fq h712
    have h717 := fiv fq h714
    have h725 := fdf fq h9 h491 h598 h712
    have h727 := fiv fq h725
    have h735 := fdf fq h10 h349 h613 h712
    have h737 := fiv fq h735
    have h745 := fdf fq h11 h220 h623 h712
    have h747 := fiv fq h745
    let x24 := fq.op x0 x23; have h775 : fq.op x0 x23 = x24 := rfl
    have h778 := fiv fq h775
    let x25 := fq.op x1 x22; have h846 : fq.op x1 x22 = x25 := rfl
    have h848 := fsw fq h663 h846
    have h849 := fiv fq h846
    have h857 := fdf fq h23 h712 h651 h846
    have h868 := fcp fq h9 h846 h674
    have h870 := fcp fq h10 h846 h686
    have h872 := fcp fq h11 h846 h698
    have h919 := fdb fq h653 h717 h775 h848
    let x26 := fq.op x0 x25; have h926 : fq.op x0 x25 = x26 := rfl
    have h929 := fiv fq h926
    have h948 := fcp fq h38 h926 h868
    have h957 := fdf fq h24 h775 h857 h926
    have h959 := fiv fq h957
    have h1005 := fdf fq h651 h778 h919 h926
    let x27 := fq.op x2 x20; have h1015 : fq.op x2 x20 = x27 := rfl
    have h1018 := fiv fq h1015
    have h1026 := fdb fq h9 h561 h1015 h1015
    have h1028 := fdf fq h40 h725 h540 h1015
    have h1050 := fcp fq h12 h1015 h575
    have h1052 := fcp fq h13 h1015 h587
    have h1092 := fdf fq h666 h1028 h1005 h948
    have h1094 := fiv fq h1092
    have h1099 := fdf fq h491 h959 h1094 h1026
    let x28 := fq.op x0 x27; have h1106 : fq.op x0 x27 = x28 := rfl
    have h1109 := fiv fq h1106
    have h1131 := fcp fq h57 h1106 h1050
    have h1137 := fdf fq h41 h775 h1028 h1106
    have h1139 := fiv fq h1137
    have h1192 := fdf fq h540 h778 h1099 h1106
    let x29 := fq.op x1 x28; have h1206 : fq.op x1 x28 = x29 := rfl
    have h1209 := fiv fq h1206
    have h1217 := fdf fq h23 h1026 h1106 h1206
    have h1227 := fdb fq h21 h1109 h1206 h1217
    have h1229 := fdf fq h9 h957 h1137 h1206
    have h1231 := fiv fq h1229
    let x30 := fq.op x3 x17; have h1315 : fq.op x3 x17 = x30 := rfl
    have h1318 := fiv fq h1315
    have h1326 := fdb fq h10 h415 h1315 h1315
    have h1328 := fdb fq h12 h427 h1315 h1315
    have h1330 := fdf fq h59 h735 h394 h1315
    have h1374 := fcp fq h14 h1315 h441
    have h1381 := fcp fq h306 h1315 h445
    have h1397 := fdf fq h567 h1330 h1192 h1131
    have h1399 := fiv fq h1397
    have h1404 := fdf fq h160 h1206 h1399 h1326
    let x31 := fq.op x0 x30; have h1425 : fq.op x0 x30 = x31 := rfl
    have h1428 := fiv fq h1425
    have h1436 := fcp fq h21 h1425 h1326
    have h1442 := fdf fq h57 h397 h1315 h1425
    have h1456 := fdf fq h60 h775 h1330 h1425
    have h1458 := fiv fq h1456
    have h1465 := fdf fq h81 h1227 h1404 h1425
    have h1467 := fiv fq h1465
    have h1515 := fcl fq h261 h1428 h1381
    let x32 := fq.op x1 x31; have h1545 : fq.op x1 x31 = x32 := rfl
    have h1548 := fiv fq h1545
    have h1556 := fdf fq h23 h1326 h1425 h1545
    have h1566 := fdb fq h21 h1428 h1545 h1556
    have h1570 := fdf fq h10 h957 h1456 h1545
    have h1572 := fiv fq h1570
    have h1590 := fdf fq h11 h1209 h1465 h1545
    have h1592 := fiv fq h1590
    let x33 := fq.op x2 x31; have h1674 : fq.op x2 x31 = x33 := rfl
    have h1677 := fiv fq h1674
    have h1685 := fdf fq h40 h1328 h1425 h1674
    have h1695 := fdb fq h38 h1428 h1674 h1685
    have h1699 := fdf fq h12 h1137 h1456 h1674
    have h1701 := fiv fq h1699
    have h1719 := fdf fq h13 h1231 h1465 h1674
    have h1721 := fiv fq h1719
    have h1739 := fcp fq h113 h1674 h1436
    have h1741 := fdf fq h188 h365 h1442 h1674
    have h1742 := fsr fq h219 h1741
    have h1773 := fcl fq h234 h1677 h1515
    let x34 := fq.op x1 x33; have h1805 : fq.op x1 x33 = x34 := rfl
    have h1808 := fiv fq h1805
    have h1816 := fcp fq h23 h1805 h1695
    have h1819 := fdf fq h9 h1545 h1674 h1805
    have h1821 := fiv fq h1819
    have h1829 := fdf fq h10 h1206 h1699 h1805
    have h1831 := fiv fq h1829
    have h1839 := fdf fq h11 h959 h1719 h1805
    have h1841 := fiv fq h1839
    have h1859 := fcl fq h101 h1808 h1739
    have h1871 := fcl fq h128 h1808 h1773
    have h1884 := fdf fq h160 h220 h1742 h1805
    let x35 := fq.op x0 x34; have h1945 : fq.op x0 x34 = x35 := rfl
    have h1948 := fiv fq h1945
    have h1966 := fcl fq h21 h1948 h1816
    have h1978 := fcl fq h38 h1948 h1859
    have h1990 := fcl fq h57 h1948 h1871
    have h2003 := fdf fq h81 h261 h1884 h1945
    have h2005 := fiv fq h2003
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
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h21 m5 (rc fq h38 m6 (rc fq h57 m7 (rc fq h78 m8 (rc fq h24 m1 (rc fq h41 m2 (rc fq h60 m3 (rc fq h81 m4 (rc fq h122 m9 (rc fq h149 m10 (rc fq h178 m11 (rc fq h209 m12 (rc fq h261 m14 (rc fq h264 m13 (rc fq h332 m15 (rc fq h394 m17 (rc fq h397 m16 (rc fq h469 m18 (rc fq h540 m20 (rc fq h543 m19 (rc fq h651 m22 (rc fq h654 m21 (rc fq h775 m24 (rc fq h778 m23 (rc fq h926 m26 (rc fq h929 m25 (rc fq h1106 m28 (rc fq h1109 m27 (rc fq h1227 m29 (rc fq h1425 m31 (rc fq h1428 m30 (rc fq h1566 m32 (rc fq h1695 m33 (rc fq h1945 m35 (rc fq h1948 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h23 m5 (rc fq h1 m1 (rc fq h9 m2 (rc fq h10 m3 (rc fq h11 m4 (rc fq h26 m0 (rc fq h101 m9 (rc fq h128 m10 (rc fq h157 m11 (rc fq h104 m6 (rc fq h131 m7 (rc fq h160 m8 (rc fq h220 m13 (rc fq h223 m12 (rc fq h282 m14 (rc fq h349 m16 (rc fq h352 m15 (rc fq h415 m17 (rc fq h491 m19 (rc fq h494 m18 (rc fq h561 m20 (rc fq h712 m23 (rc fq h846 m25 (rc fq h715 m21 (rc fq h957 m26 (rc fq h849 m22 (rc fq h959 m24 (rc fq h1026 m27 (rc fq h1206 m29 (rc fq h1209 m28 (rc fq h1326 m30 (rc fq h1545 m32 (rc fq h1548 m31 (rc fq h1805 m34 (rc fq h1808 m33 (rc fq h1966 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h40 m6 (rc fq h15 m1 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h113 m9 (rc fq h43 m0 (rc fq h188 m12 (rc fq h311 m15 (rc fq h114 m5 (rc fq h234 m13 (rc fq h363 m16 (rc fq h191 m7 (rc fq h236 m10 (rc fq h294 m14 (rc fq h314 m8 (rc fq h365 m11 (rc fq h427 m17 (rc fq h598 m21 (rc fq h725 m23 (rc fq h1015 m27 (rc fq h601 m18 (rc fq h674 m22 (rc fq h727 m19 (rc fq h1137 m28 (rc fq h868 m25 (rc fq h1229 m29 (rc fq h1018 m20 (rc fq h1139 m24 (rc fq h1231 m26 (rc fq h1328 m30 (rc fq h1674 m33 (rc fq h1819 m34 (rc fq h1677 m31 (rc fq h1821 m32 (rc fq h1978 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h59 m7 (rc fq h16 m1 (rc fq h18 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h140 m10 (rc fq h200 m12 (rc fq h62 m0 (rc fq h448 m18 (rc fq h244 m13 (rc fq h141 m5 (rc fq h506 m19 (rc fq h201 m6 (rc fq h246 m9 (rc fq h306 m14 (rc fq h613 m21 (rc fq h735 m23 (rc fq h1315 m30 (rc fq h451 m8 (rc fq h508 m11 (rc fq h575 m20 (rc fq h615 m15 (rc fq h686 m22 (rc fq h737 m16 (rc fq h1456 m31 (rc fq h870 m25 (rc fq h1570 m32 (rc fq h1050 m27 (rc fq h1699 m33 (rc fq h1829 m34 (rc fq h1318 m17 (rc fq h1458 m24 (rc fq h1572 m26 (rc fq h1701 m28 (rc fq h1831 m29 (rc fq h1990 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h80 m8 (rc fq h17 m1 (rc fq h19 m2 (rc fq h20 m3 (rc fq h4 m4 (rc fq h169 m11 (rc fq h323 m15 (rc fq h460 m18 (rc fq h83 m0 (rc fq h374 m16 (rc fq h516 m19 (rc fq h170 m5 (rc fq h623 m21 (rc fq h745 m23 (rc fq h2003 m35 (rc fq h324 m6 (rc fq h376 m9 (rc fq h441 m17 (rc fq h461 m7 (rc fq h518 m10 (rc fq h587 m20 (rc fq h625 m12 (rc fq h698 m22 (rc fq h747 m13 (rc fq h1839 m34 (rc fq h872 m25 (rc fq h1719 m33 (rc fq h1052 m27 (rc fq h1590 m32 (rc fq h1465 m31 (rc fq h1374 m30 (rc fq h1467 m29 (rc fq h1592 m28 (rc fq h1721 m26 (rc fq h1841 m24 (rc fq h2005 m14 (rn fq xs _))))))))))))))))))))))))))))))))))))

private theorem case_5_G01 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h6 : fq.op (d 0) (d 2) = d 2) (h7 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = d 3) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = d 3) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h6
  have h16 := fcr fq h10
  have h17 := fcr fq h11
  have h18 := fcr fq h12
  have h19 := fcr fq h13
  have h20 := fcr fq h14
  let x5 := fq.op x0 x1; have h21 : fq.op x0 x1 = x5 := rfl
  have h23 := fsw fq h5 h21
  have h24 := fiv fq h21
  have h26 := fiv fq h23
  have h32 := fsp fq h21 h6 h9
  have h33 := h32.symm
  have h34 := fsp fq h23 h10 h7
  have h35 := h34.symm
  have h36 := fsp fq h23 h11 h8
  have h37 := h36.symm
  let x6 := fq.op x0 x3; have h38 : fq.op x0 x3 = x6 := rfl
  have h40 := fsw fq h7 h38
  have h41 := fiv fq h38
  have h43 := fiv fq h40
  have h49 := fcp fq h21 h38 h10
  have h51 := h35.symm
  have h52 := fsl fq h21 h41 h51
  have h53 := fcp fq h6 h38 h12
  have h55 := fsp fq h40 h14 h8
  have h56 := h55.symm
  let x7 := fq.op x0 x4; have h57 : fq.op x0 x4 = x7 := rfl
  have h59 := fsw fq h8 h57
  have h60 := fiv fq h57
  have h62 := fiv fq h59
  have h68 := fcp fq h21 h57 h11
  have h70 := h37.symm
  have h71 := fsl fq h21 h60 h70
  have h72 := fcp fq h6 h57 h13
  let x8 := fq.op x1 x2; have h78 : fq.op x1 x2 = x8 := rfl
  have h80 := fsw fq h9 h78
  have h81 := fiv fq h78
  have h83 := fiv fq h80
  have h89 := fcp fq h23 h78 h6
  have h93 := fcp fq h78 h10 h12
  have h94 := fcr fq h93
  have h96 := fcp fq h78 h11 h13
  have h97 := fcr fq h96
  have h99 := fsp fq h80 h53 h52
  have h100 := h99.symm
  have h101 := fsp fq h80 h72 h71
  have h102 := h101.symm
  let x9 := fq.op x0 x8; have h103 : fq.op x0 x8 = x9 := rfl
  have h106 := fiv fq h103
  have h114 := fdf fq h21 h6 h78 h103
  have h115 := fsr fq h33 h114
  have h116 := fiv fq h115
  have h124 := fcl fq h21 h106 h89
  let x10 := fq.op x1 x6; have h132 : fq.op x1 x6 = x10 := rfl
  have h135 := fiv fq h132
  have h143 := fdf fq h23 h10 h38 h132
  have h144 := fsr fq h35 h143
  have h145 := fiv fq h144
  have h153 := fdb fq h21 h41 h132 h143
  let x11 := fq.op x1 x7; have h163 : fq.op x1 x7 = x11 := rfl
  have h166 := fiv fq h163
  have h174 := fdf fq h23 h11 h57 h163
  have h175 := fsr fq h37 h174
  have h176 := fiv fq h175
  have h184 := fdb fq h21 h60 h163 h174
  let x12 := fq.op x2 x10; have h196 : fq.op x2 x10 = x12 := rfl
  have h199 := fiv fq h196
  have h207 := fdb fq h6 h153 h196 h196
  have h209 := fdf fq h80 h53 h132 h196
  have h210 := fsr fq h100 h209
  have h220 := fdf fq h41 h103 h210 h207
  have h222 := fiv fq h220
  have h229 := fdb fq h78 h135 h196 h209
  let x13 := fq.op x2 x11; have h236 : fq.op x2 x11 = x13 := rfl
  have h239 := fiv fq h236
  have h247 := fdb fq h6 h184 h236 h236
  have h249 := fdf fq h80 h72 h163 h236
  have h250 := fsr fq h102 h249
  have h260 := fdf fq h60 h103 h250 h247
  have h262 := fiv fq h260
  have h269 := fdb fq h78 h166 h236 h249
  let x14 := fq.op x3 x7; have h278 : fq.op x3 x7 = x14 := rfl
  have h281 := fiv fq h278
  have h289 := fdb fq h12 h72 h278 h278
  have h291 := fdf fq h40 h14 h57 h278
  have h292 := fsr fq h56 h291
  have h293 := fiv fq h292
  have h301 := fdb fq h38 h60 h278 h291
  have h307 := fcp fq h144 h278 h68
  have h311 := fcp fq h175 h292 h49
  let x15 := fq.op x1 x14; have h315 : fq.op x1 x14 = x15 := rfl
  have h318 := fiv fq h315
  have h326 := fcp fq h23 h315 h301
  have h332 := fdf fq h10 h163 h278 h315
  have h334 := fiv fq h332
  have h342 := fdf fq h11 h132 h292 h315
  have h344 := fiv fq h342
  have h352 := fcl fq h132 h318 h307
  have h354 := fcl fq h163 h318 h311
  let x16 := fq.op x0 x15; have h361 : fq.op x0 x15 = x16 := rfl
  have h364 := fiv fq h361
  have h382 := fcl fq h21 h364 h326
  have h395 := fcl fq h38 h364 h352
  have h407 := fcl fq h57 h364 h354
  let x17 := fq.op x2 x15; have h416 : fq.op x2 x15 = x17 := rfl
  have h419 := fiv fq h416
  have h428 := fdf fq h80 h289 h315 h416
  have h438 := fdb fq h78 h318 h416 h428
  have h441 := fdf fq h12 h236 h332 h416
  have h443 := fiv fq h441
  have h451 := fdf fq h13 h196 h342 h416
  have h453 := fiv fq h451
  have h461 := fcp fq h115 h416 h326
  have h463 := fcp fq h53 h416 h352
  have h467 := fcp fq h72 h416 h354
  let x18 := fq.op x0 x17; have h474 : fq.op x0 x17 = x18 := rfl
  have h477 := fiv fq h474
  have h488 := fdf fq h6 h361 h416 h474
  have h490 := fiv fq h488
  have h508 := fcl fq h38 h477 h463
  have h520 := fcl fq h57 h477 h467
  have h532 := fcl fq h103 h477 h461
  let x19 := fq.op x1 x18; have h540 : fq.op x1 x18 = x19 := rfl
  have h543 := fiv fq h540
  have h551 := fdf fq h23 h438 h474 h540
  have h561 := fdb fq h21 h477 h540 h551
  have h583 := fcl fq h78 h543 h532
  have h585 := fcp fq h10 h540 h508
  have h589 := fcp fq h11 h540 h520
  let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19]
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
  refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
  · intro i; fin_cases i
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  · intro i; fin_cases i
    · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h21 m5 (rc fq h6 m2 (rc fq h38 m6 (rc fq h57 m7 (rc fq h24 m1 (rc fq h41 m3 (rc fq h60 m4 (rc fq h103 m9 (rc fq h106 m8 (rc fq h153 m10 (rc fq h184 m11 (rc fq h207 m12 (rc fq h247 m13 (rc fq h301 m14 (rc fq h361 m16 (rc fq h364 m15 (rc fq h474 m18 (rc fq h477 m17 (rc fq h561 m19 (rn fq xs _))))))))))))))))))))
    · show Rows fq xs x1 xs; exact rc fq h23 m5 (rc fq h1 m1 (rc fq h78 m8 (rc fq h10 m3 (rc fq h11 m4 (rc fq h26 m0 (rc fq h132 m10 (rc fq h163 m11 (rc fq h81 m2 (rc fq h124 m9 (rc fq h135 m6 (rc fq h166 m7 (rc fq h229 m12 (rc fq h269 m13 (rc fq h315 m15 (rc fq h318 m14 (rc fq h382 m16 (rc fq h438 m17 (rc fq h540 m19 (rc fq h543 m18 (rn fq xs _))))))))))))))))))))
    · show Rows fq xs x2 xs; exact rc fq h15 m0 (rc fq h80 m8 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h115 m9 (rc fq h53 m6 (rc fq h72 m7 (rc fq h83 m1 (rc fq h116 m5 (rc fq h196 m12 (rc fq h236 m13 (rc fq h199 m10 (rc fq h239 m11 (rc fq h289 m14 (rc fq h416 m17 (rc fq h488 m18 (rc fq h419 m15 (rc fq h490 m16 (rc fq h583 m19 (rn fq xs _))))))))))))))))))))
    · show Rows fq xs x3 xs; exact rc fq h40 m6 (rc fq h16 m1 (rc fq h18 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h144 m10 (rc fq h43 m0 (rc fq h278 m14 (rc fq h94 m8 (rc fq h220 m12 (rc fq h145 m5 (rc fq h332 m15 (rc fq h222 m9 (rc fq h441 m17 (rc fq h281 m7 (rc fq h334 m11 (rc fq h395 m16 (rc fq h443 m13 (rc fq h508 m18 (rc fq h585 m19 (rn fq xs _))))))))))))))))))))
    · show Rows fq xs x4 xs; exact rc fq h59 m7 (rc fq h17 m1 (rc fq h19 m2 (rc fq h20 m3 (rc fq h4 m4 (rc fq h175 m11 (rc fq h292 m14 (rc fq h62 m0 (rc fq h97 m8 (rc fq h260 m13 (rc fq h342 m15 (rc fq h176 m5 (rc fq h451 m17 (rc fq h262 m9 (rc fq h293 m6 (rc fq h344 m10 (rc fq h407 m16 (rc fq h453 m12 (rc fq h520 m18 (rc fq h589 m19 (rn fq xs _))))))))))))))))))))

private theorem case_5_G02 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = d 1) (h6 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h7 : fq.op (d 0) (d 3) = d 3) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = d 3) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h5
  have h16 := fcr fq h7
  have h17 := fcr fq h11
  have h18 := fcr fq h12
  have h19 := fcr fq h13
  have h20 := fcr fq h14
  let x5 := fq.op x0 x2; have h21 : fq.op x0 x2 = x5 := rfl
  have h23 := fsw fq h6 h21
  have h24 := fiv fq h21
  have h26 := fiv fq h23
  have h33 := fcp fq h21 h7 h12
  have h34 := fcr fq h33
  have h36 := fsp fq h23 h13 h8
  have h37 := h36.symm
  let x6 := fq.op x0 x4; have h38 : fq.op x0 x4 = x6 := rfl
  have h40 := fsw fq h8 h38
  have h41 := fiv fq h38
  have h43 := fiv fq h40
  have h49 := fcp fq h5 h38 h11
  have h53 := h37.symm
  have h54 := fsl fq h21 h41 h53
  have h55 := fcp fq h7 h38 h14
  let x7 := fq.op x1 x2; have h57 : fq.op x1 x2 = x7 := rfl
  have h59 := fsw fq h9 h57
  have h60 := fiv fq h57
  have h62 := fiv fq h59
  have h69 := fcp fq h57 h11 h13
  have h70 := fcr fq h69
  have h72 := fsp fq h57 h49 h54
  have h73 := h72.symm
  have h74 := fcp fq h23 h59 h5
  have h76 := fsp fq h59 h12 h10
  have h77 := h76.symm
  let x8 := fq.op x0 x7; have h78 : fq.op x0 x7 = x8 := rfl
  have h81 := fiv fq h78
  have h89 := fdf fq h5 h21 h57 h78
  have h91 := fiv fq h89
  have h99 := fcl fq h21 h81 h74
  let x9 := fq.op x1 x3; have h105 : fq.op x1 x3 = x9 := rfl
  have h107 := fsw fq h10 h105
  have h108 := fiv fq h105
  have h110 := fiv fq h107
  have h116 := fdb fq h5 h7 h105 h105
  have h125 := fcp fq h105 h11 h14
  have h126 := fcr fq h125
  let x10 := fq.op x2 x6; have h130 : fq.op x2 x6 = x10 := rfl
  have h133 := fiv fq h130
  have h141 := fdf fq h23 h13 h38 h130
  have h142 := fsr fq h37 h141
  have h143 := fiv fq h142
  have h151 := fdb fq h21 h41 h130 h141
  have h153 := fcp fq h59 h130 h49
  have h157 := h73.symm
  have h158 := fsl fq h59 h133 h157
  have h159 := fcp fq h12 h130 h55
  have h161 := fsp fq h107 h159 h158
  let x11 := fq.op x1 x10; have h162 : fq.op x1 x10 = x11 := rfl
  have h165 := fiv fq h162
  have h173 := fdb fq h5 h151 h162 h162
  have h175 := fdf fq h57 h49 h130 h162
  have h176 := fsr fq h73 h175
  have h186 := fdf fq h41 h78 h176 h173
  have h188 := fiv fq h186
  have h195 := fcl fq h57 h165 h153
  let x12 := fq.op x2 x9; have h202 : fq.op x2 x9 = x12 := rfl
  have h205 := fiv fq h202
  have h213 := fcp fq h23 h202 h116
  have h216 := fdf fq h59 h12 h105 h202
  have h217 := fsr fq h77 h216
  have h218 := fiv fq h217
  have h226 := fdb fq h57 h108 h202 h216
  have h230 := fcp fq h13 h202 h126
  have h236 := h161.symm
  have h237 := fsl fq h130 h205 h236
  let x13 := fq.op x0 x12; have h238 : fq.op x0 x12 = x13 := rfl
  have h241 := fiv fq h238
  have h249 := fcp fq h5 h238 h226
  have h261 := fcl fq h21 h241 h213
  have h263 := fdf fq h7 h78 h217 h238
  have h265 := fiv fq h263
  let x14 := fq.op x3 x11; have h282 : fq.op x3 x11 = x14 := rfl
  have h285 := fiv fq h282
  have h293 := fdb fq h7 h173 h282 h282
  have h295 := fdb fq h12 h195 h282 h282
  have h299 := fdf fq h107 h159 h162 h282
  have h309 := fdb fq h105 h165 h282 h299
  have h317 := fdf fq h202 h133 h299 h295
  have h318 := fsr fq h237 h317
  have h326 := fdf fq h41 h238 h318 h293
  have h328 := fiv fq h326
  let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]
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
  refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
  · intro i; fin_cases i
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  · intro i; fin_cases i
    · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h5 m1 (rc fq h21 m5 (rc fq h7 m3 (rc fq h38 m6 (rc fq h24 m2 (rc fq h41 m4 (rc fq h78 m8 (rc fq h81 m7 (rc fq h116 m9 (rc fq h151 m10 (rc fq h173 m11 (rc fq h238 m13 (rc fq h241 m12 (rc fq h293 m14 (rn fq xs _)))))))))))))))
    · show Rows fq xs x1 xs; exact rc fq h15 m0 (rc fq h1 m1 (rc fq h57 m7 (rc fq h105 m9 (rc fq h11 m4 (rc fq h89 m8 (rc fq h49 m6 (rc fq h60 m2 (rc fq h91 m5 (rc fq h108 m3 (rc fq h162 m11 (rc fq h165 m10 (rc fq h226 m12 (rc fq h249 m13 (rc fq h309 m14 (rn fq xs _)))))))))))))))
    · show Rows fq xs x2 xs; exact rc fq h23 m5 (rc fq h59 m7 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h26 m0 (rc fq h130 m10 (rc fq h62 m1 (rc fq h99 m8 (rc fq h202 m12 (rc fq h133 m6 (rc fq h195 m11 (rc fq h205 m9 (rc fq h261 m13 (rc fq h295 m14 (rn fq xs _)))))))))))))))
    · show Rows fq xs x3 xs; exact rc fq h16 m0 (rc fq h107 m9 (rc fq h18 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h34 m5 (rc fq h55 m6 (rc fq h217 m12 (rc fq h263 m13 (rc fq h110 m1 (rc fq h159 m10 (rc fq h282 m14 (rc fq h218 m7 (rc fq h265 m8 (rc fq h285 m11 (rn fq xs _)))))))))))))))
    · show Rows fq xs x4 xs; exact rc fq h40 m6 (rc fq h17 m1 (rc fq h19 m2 (rc fq h20 m3 (rc fq h4 m4 (rc fq h142 m10 (rc fq h43 m0 (rc fq h70 m7 (rc fq h186 m11 (rc fq h126 m9 (rc fq h143 m5 (rc fq h188 m8 (rc fq h230 m12 (rc fq h326 m14 (rc fq h328 m13 (rn fq xs _)))))))))))))))

private theorem case_5_G03 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h6 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h7 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = d 3) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = d 3) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h10
  have h16 := fcr fq h11
  have h17 := fcr fq h12
  have h18 := fcr fq h13
  have h19 := fcr fq h14
  let x5 := fq.op x0 x1; have h20 : fq.op x0 x1 = x5 := rfl
  have h22 := fsw fq h5 h20
  have h23 := fiv fq h20
  have h25 := fiv fq h22
  have h31 := fsp fq h22 h10 h7
  have h32 := h31.symm
  have h33 := fsp fq h22 h11 h8
  have h34 := h33.symm
  rcases fq.fischer x2 x5 with h35 | h35
  ·
    let x6 := fq.op x0 x2; have h37 : fq.op x0 x2 = x6 := rfl
    have h39 := fsw fq h6 h37
    have h40 := fiv fq h37
    have h42 := fiv fq h39
    have h49 := fcr fq h35
    have h50 := fcl fq h20 h40 h49
    have h52 := fsp fq h39 h12 h7
    have h53 := h52.symm
    have h54 := fsp fq h39 h13 h8
    have h55 := h54.symm
    let x7 := fq.op x0 x3; have h56 : fq.op x0 x3 = x7 := rfl
    have h58 := fsw fq h7 h56
    have h59 := fiv fq h56
    have h61 := fiv fq h58
    have h67 := fcp fq h20 h56 h10
    have h71 := fcp fq h37 h56 h12
    have h75 := fsp fq h58 h14 h8
    have h76 := h75.symm
    let x8 := fq.op x0 x4; have h77 : fq.op x0 x4 = x8 := rfl
    have h79 := fsw fq h8 h77
    have h80 := fiv fq h77
    have h82 := fiv fq h79
    have h88 := fcp fq h20 h77 h11
    have h92 := fcp fq h37 h77 h13
    let x9 := fq.op x1 x2; have h100 : fq.op x1 x2 = x9 := rfl
    have h102 := fsw fq h9 h100
    have h103 := fiv fq h100
    have h105 := fiv fq h102
    have h112 := fdf fq h22 h100 h37 h50
    have h114 := fiv fq h112
    have h121 := fdb fq h20 h37 h100 h114
    have h123 := fcp fq h100 h10 h12
    have h124 := fcr fq h123
    have h126 := fcp fq h56 h121 h124
    have h128 := fcp fq h100 h11 h13
    have h129 := fcr fq h128
    have h131 := fcp fq h77 h121 h129
    let x10 := fq.op x1 x7; have h133 : fq.op x1 x7 = x10 := rfl
    have h136 := fiv fq h133
    have h144 := fdf fq h22 h10 h56 h133
    have h145 := fsr fq h32 h144
    have h146 := fiv fq h145
    have h154 := fdb fq h20 h59 h133 h144
    have h157 := fcr fq h126
    have h158 := fcl fq h100 h136 h157
    let x11 := fq.op x1 x8; have h164 : fq.op x1 x8 = x11 := rfl
    have h167 := fiv fq h164
    have h175 := fdf fq h22 h11 h77 h164
    have h176 := fsr fq h34 h175
    have h177 := fiv fq h176
    have h185 := fdb fq h20 h80 h164 h175
    have h188 := fcr fq h131
    have h189 := fcl fq h100 h167 h188
    let x12 := fq.op x2 x7; have h197 : fq.op x2 x7 = x12 := rfl
    have h200 := fiv fq h197
    have h208 := fdf fq h39 h12 h56 h197
    have h209 := fsr fq h53 h208
    have h210 := fiv fq h209
    have h218 := fdb fq h37 h59 h197 h208
    have h220 := fdb fq h10 h50 h209 h209
    let x13 := fq.op x2 x8; have h237 : fq.op x2 x8 = x13 := rfl
    have h240 := fiv fq h237
    have h248 := fdf fq h39 h13 h77 h237
    have h249 := fsr fq h55 h248
    have h250 := fiv fq h249
    have h258 := fdb fq h37 h80 h237 h248
    have h260 := fdb fq h11 h50 h249 h249
    let x14 := fq.op x3 x8; have h279 : fq.op x3 x8 = x14 := rfl
    have h282 := fiv fq h279
    have h290 := fdf fq h58 h14 h77 h279
    have h291 := fsr fq h76 h290
    have h292 := fiv fq h291
    have h300 := fdb fq h56 h80 h279 h290
    have h306 := fcp fq h145 h279 h88
    have h308 := fcp fq h209 h279 h92
    have h310 := fcp fq h279 h124 h131
    have h311 := fcr fq h310
    have h313 := fcp fq h176 h291 h67
    have h315 := fcp fq h249 h291 h71
    let x15 := fq.op x1 x14; have h317 : fq.op x1 x14 = x15 := rfl
    have h320 := fiv fq h317
    have h328 := fcp fq h22 h317 h300
    have h332 := fcl fq h100 h320 h311
    have h334 := fdf fq h10 h164 h279 h317
    have h336 := fiv fq h334
    have h344 := fdf fq h11 h133 h291 h317
    have h346 := fiv fq h344
    have h355 := fcl fq h133 h320 h306
    have h357 := fcl fq h164 h320 h313
    let x16 := fq.op x0 x15; have h363 : fq.op x0 x15 = x16 := rfl
    have h366 := fiv fq h363
    have h384 := fcl fq h20 h366 h328
    have h399 := fcl fq h56 h366 h355
    have h411 := fcl fq h77 h366 h357
    let x17 := fq.op x2 x14; have h418 : fq.op x2 x14 = x17 := rfl
    have h421 := fiv fq h418
    have h429 := fcp fq h39 h418 h300
    have h433 := fdf fq h102 h418 h317 h332
    have h435 := fiv fq h433
    have h442 := fdb fq h100 h317 h418 h435
    have h445 := fdf fq h12 h237 h279 h418
    have h447 := fiv fq h445
    have h455 := fdf fq h13 h197 h291 h418
    have h457 := fiv fq h455
    have h465 := fcl fq h197 h421 h308
    have h469 := fcl fq h237 h421 h315
    let x18 := fq.op x0 x17; have h476 : fq.op x0 x17 = x18 := rfl
    have h479 := fiv fq h476
    have h490 := fdf fq h37 h300 h418 h476
    have h500 := fcl fq h37 h479 h429
    have h512 := fcl fq h56 h479 h465
    have h524 := fcl fq h77 h479 h469
    let x19 := fq.op x1 x18; have h542 : fq.op x1 x18 = x19 := rfl
    have h545 := fiv fq h542
    have h553 := fdf fq h22 h442 h476 h542
    have h563 := fdb fq h20 h479 h542 h553
    have h569 := fcp fq h10 h542 h512
    have h573 := fcp fq h11 h542 h524
    have h577 := fdf fq h50 h317 h490 h542
    have h586 := fdf fq h40 h363 h577 h563
    have h588 := fiv fq h586
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h37 m6 (rc fq h56 m7 (rc fq h77 m8 (rc fq h23 m1 (rc fq h40 m2 (rc fq h59 m3 (rc fq h80 m4 (rc fq h121 m9 (rc fq h154 m10 (rc fq h185 m11 (rc fq h218 m12 (rc fq h258 m13 (rc fq h300 m14 (rc fq h363 m16 (rc fq h366 m15 (rc fq h476 m18 (rc fq h479 m17 (rc fq h563 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h100 m9 (rc fq h10 m3 (rc fq h11 m4 (rc fq h25 m0 (rc fq h50 m6 (rc fq h133 m10 (rc fq h164 m11 (rc fq h103 m2 (rc fq h136 m7 (rc fq h167 m8 (rc fq h220 m12 (rc fq h260 m13 (rc fq h317 m15 (rc fq h320 m14 (rc fq h384 m16 (rc fq h442 m17 (rc fq h542 m19 (rc fq h545 m18 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h39 m6 (rc fq h102 m9 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h35 m5 (rc fq h42 m0 (rc fq h197 m12 (rc fq h237 m13 (rc fq h105 m1 (rc fq h158 m10 (rc fq h189 m11 (rc fq h200 m7 (rc fq h240 m8 (rc fq h418 m17 (rc fq h332 m15 (rc fq h586 m19 (rc fq h421 m14 (rc fq h500 m18 (rc fq h588 m16 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h58 m7 (rc fq h15 m1 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h145 m10 (rc fq h209 m12 (rc fq h61 m0 (rc fq h279 m14 (rc fq h124 m9 (rc fq h146 m5 (rc fq h334 m15 (rc fq h210 m6 (rc fq h445 m17 (rc fq h282 m8 (rc fq h336 m11 (rc fq h399 m16 (rc fq h447 m13 (rc fq h512 m18 (rc fq h569 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h79 m8 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h176 m11 (rc fq h249 m13 (rc fq h291 m14 (rc fq h82 m0 (rc fq h129 m9 (rc fq h344 m15 (rc fq h177 m5 (rc fq h455 m17 (rc fq h250 m6 (rc fq h292 m7 (rc fq h346 m10 (rc fq h411 m16 (rc fq h457 m12 (rc fq h524 m18 (rc fq h573 m19 (rn fq xs _))))))))))))))))))))
  ·
    let x6 := fq.op x0 x2; have h36 : fq.op x0 x2 = x6 := rfl
    have h38 := fsw fq h6 h36
    have h39 := fiv fq h36
    have h41 := fiv fq h38
    have h47 := fsp fq h20 h36 h9
    have h48 := h35.symm
    have h49 := fsl fq h20 h39 h48
    have h50 := fsp fq h38 h12 h7
    have h51 := h50.symm
    have h52 := fsp fq h38 h13 h8
    have h53 := h52.symm
    let x7 := fq.op x0 x3; have h54 : fq.op x0 x3 = x7 := rfl
    have h56 := fsw fq h7 h54
    have h57 := fiv fq h54
    have h59 := fiv fq h56
    have h65 := fcp fq h20 h54 h10
    have h67 := h32.symm
    have h68 := fsl fq h20 h57 h67
    have h69 := fcp fq h36 h54 h12
    have h71 := h51.symm
    have h72 := fsl fq h36 h57 h71
    have h73 := fsp fq h56 h14 h8
    have h74 := h73.symm
    let x8 := fq.op x0 x4; have h75 : fq.op x0 x4 = x8 := rfl
    have h77 := fsw fq h8 h75
    have h78 := fiv fq h75
    have h80 := fiv fq h77
    have h86 := fcp fq h20 h75 h11
    have h88 := h34.symm
    have h89 := fsl fq h20 h78 h88
    have h90 := fcp fq h36 h75 h13
    have h92 := h53.symm
    have h93 := fsl fq h36 h78 h92
    have h94 := fcp fq h54 h75 h14
    let x9 := fq.op x1 x2; have h98 : fq.op x1 x2 = x9 := rfl
    have h100 := fsw fq h9 h98
    have h101 := fiv fq h98
    have h103 := fiv fq h100
    have h110 := h35.symm
    have h111 := fsl fq h22 h101 h110
    have h112 := fcp fq h98 h10 h12
    have h113 := fcr fq h112
    have h115 := fcp fq h98 h11 h13
    have h116 := fcr fq h115
    have h119 := fsp fq h56 h113 h111
    have h120 := fsp fq h77 h116 h111
    let x10 := fq.op x0 x9; have h121 : fq.op x0 x9 = x10 := rfl
    have h124 := fiv fq h121
    have h144 := fcp fq h54 h121 h113
    have h147 := fcp fq h75 h121 h116
    let x11 := fq.op x1 x6; have h150 : fq.op x1 x6 = x11 := rfl
    have h152 := fsw fq h49 h150
    have h153 := fiv fq h150
    have h161 := fdf fq h22 h98 h36 h150
    have h175 := fsp fq h11 h150 h53
    have h176 := fdb fq h38 h103 h121 h152
    have h178 := fiv fq h176
    have h185 := fsp fq h65 h161 h119
    let x12 := fq.op x0 x11; have h187 : fq.op x0 x11 = x12 := rfl
    have h190 := fiv fq h187
    have h198 := fdf fq h20 h39 h150 h187
    have h199 := fsr fq h35 h198
    have h200 := fiv fq h199
    have h220 := fsl fq h54 h190 h185
    have h221 := fsp fq h75 h187 h175
    have h223 := fdf fq h23 h121 h161 h187
    have h225 := fiv fq h223
    let x13 := fq.op x1 x7; have h232 : fq.op x1 x7 = x13 := rfl
    have h234 := fsw fq h68 h232
    have h235 := fiv fq h232
    have h237 := fiv fq h234
    have h243 := fdf fq h22 h10 h54 h232
    have h244 := fsr fq h32 h243
    have h245 := fiv fq h244
    have h253 := fdb fq h20 h57 h232 h243
    have h262 := fcp fq h150 h232 h69
    have h264 := fcp fq h187 h253 h262
    let x14 := fq.op x1 x8; have h266 : fq.op x1 x8 = x14 := rfl
    have h269 := fiv fq h266
    have h277 := fdf fq h22 h11 h75 h266
    have h278 := fsr fq h34 h277
    have h279 := fiv fq h278
    have h287 := fdb fq h20 h78 h266 h277
    have h296 := fcp fq h150 h266 h90
    have h298 := fcp fq h187 h287 h296
    have h300 := fcp fq h232 h266 h94
    let x15 := fq.op x2 x7; have h302 : fq.op x2 x7 = x15 := rfl
    have h304 := fsw fq h72 h302
    have h305 := fiv fq h302
    have h307 := fiv fq h304
    have h313 := fdf fq h38 h12 h54 h302
    have h314 := fsr fq h51 h313
    have h315 := fiv fq h314
    have h323 := fdb fq h36 h57 h302 h313
    have h332 := fcp fq h199 h302 h65
    have h334 := fcl fq h187 h323 h332
    have h336 := fsp fq h244 h314 h47
    rcases fq.fischer x14 x15 with h337 | h337
    ·
      let x16 := fq.op x1 x15; have h339 : fq.op x1 x15 = x16 := rfl
      have h342 := fiv fq h339
      have h350 := fcp fq h22 h339 h323
      have h364 := fdf fq h10 h150 h314 h339
      have h366 := fiv fq h364
      have h375 := fcl fq h150 h342 h334
      have h379 := fcl fq h266 h342 h337
      let x17 := fq.op x0 x16; have h384 : fq.op x0 x16 = x17 := rfl
      have h387 := fiv fq h384
      have h405 := fcl fq h20 h387 h350
      have h408 := fcl fq h36 h387 h375
      have h422 := fcl fq h75 h387 h379
      let x18 := fq.op x2 x8; have h438 : fq.op x2 x8 = x18 := rfl
      have h441 := fiv fq h438
      have h449 := fdf fq h38 h13 h75 h438
      have h450 := fsr fq h53 h449
      have h451 := fiv fq h450
      have h459 := fdb fq h36 h78 h438 h449
      have h468 := fcp fq h199 h438 h86
      have h470 := fcl fq h187 h459 h468
      have h472 := fcp fq h302 h438 h94
      have h477 := fsp fq h278 h450 h47
      rcases fq.fischer x13 x18 with h478 | h478
      ·
        let x19 := fq.op x1 x18; have h480 : fq.op x1 x18 = x19 := rfl
        have h483 := fiv fq h480
        have h491 := fcp fq h22 h480 h459
        have h506 := fdf fq h11 h150 h450 h480
        have h508 := fiv fq h506
        have h516 := fcl fq h150 h483 h470
        have h519 := fcl fq h232 h483 h478
        let x20 := fq.op x0 x19; have h529 : fq.op x0 x19 = x20 := rfl
        have h532 := fiv fq h529
        have h550 := fcl fq h20 h532 h491
        have h553 := fcl fq h36 h532 h516
        have h556 := fcl fq h54 h532 h519
        let x21 := fq.op x2 x13; have h587 : fq.op x2 x13 = x21 := rfl
        have h590 := fiv fq h587
        have h598 := fcp fq h38 h587 h253
        have h601 := fdf fq h100 h302 h232 h587
        have h612 := fdf fq h12 h199 h244 h587
        have h614 := fiv fq h612
        have h623 := fcl fq h199 h590 h264
        have h628 := fcr fq h478
        have h629 := fcl fq h438 h590 h628
        have h645 := fdf fq h56 h364 h187 h612
        let x22 := fq.op x0 x21; have h658 : fq.op x0 x21 = x22 := rfl
        have h661 := fiv fq h658
        have h670 := fcl fq h20 h661 h623
        have h682 := fcl fq h36 h661 h598
        have h696 := fcl fq h75 h661 h629
        have h698 := fdf fq h57 h384 h645 h658
        have h700 := fiv fq h698
        let x23 := fq.op x1 x21; have h734 : fq.op x1 x21 = x23 := rfl
        have h737 := fiv fq h734
        have h746 := fdf fq h22 h734 h658 h670
        have h748 := fiv fq h746
        have h755 := fdb fq h20 h658 h734 h748
        have h757 := fdf fq h98 h235 h587 h734
        have h758 := fsr fq h119 h757
        have h768 := fdf fq h57 h121 h758 h755
        have h770 := fiv fq h768
        have h797 := fdf fq h101 h339 h601 h734
        have h799 := fiv fq h797
        let x24 := fq.op x2 x14; have h819 : fq.op x2 x14 = x24 := rfl
        have h822 := fiv fq h819
        have h830 := fcp fq h38 h819 h287
        have h833 := fdf fq h100 h438 h266 h819
        have h845 := fdf fq h13 h199 h278 h819
        have h847 := fiv fq h845
        have h855 := fcl fq h199 h822 h298
        have h858 := fcr fq h337
        have h859 := fcl fq h302 h822 h858
        have h888 := fdf fq h77 h506 h187 h845
        let x25 := fq.op x0 x24; have h897 : fq.op x0 x24 = x25 := rfl
        have h900 := fiv fq h897
        have h909 := fcl fq h20 h900 h855
        have h921 := fcl fq h36 h900 h830
        have h924 := fcl fq h54 h900 h859
        have h937 := fdf fq h78 h529 h888 h897
        have h939 := fiv fq h937
        let x26 := fq.op x1 x24; have h977 : fq.op x1 x24 = x26 := rfl
        have h980 := fiv fq h977
        have h989 := fdf fq h22 h977 h897 h909
        have h991 := fiv fq h989
        have h998 := fdb fq h20 h897 h977 h991
        have h1000 := fdf fq h98 h269 h819 h977
        have h1001 := fsr fq h120 h1000
        have h1011 := fdf fq h78 h121 h1001 h998
        have h1013 := fiv fq h1011
        have h1040 := fdf fq h101 h480 h833 h977
        have h1042 := fiv fq h1040
        let x27 := fq.op x3 x8; have h1066 : fq.op x3 x8 = x27 := rfl
        have h1069 := fiv fq h1066
        have h1077 := fdf fq h56 h14 h75 h1066
        have h1078 := fsr fq h74 h1077
        have h1079 := fiv fq h1078
        have h1087 := fdb fq h54 h78 h1066 h1077
        have h1093 := fcp fq h244 h1066 h86
        have h1095 := fcp fq h314 h1066 h90
        have h1100 := fcp fq h1066 h768 h147
        have h1101 := fcr fq h1100
        have h1142 := fcp fq h1066 h366 h379
        have h1143 := fcr fq h1142
        have h1145 := fcp fq h187 h1087 h1143
        have h1147 := fcp fq h278 h1078 h65
        have h1149 := fcp fq h450 h1078 h69
        have h1151 := fcp fq h1078 h1011 h144
        have h1152 := fcr fq h1151
        let x28 := fq.op x1 x27; have h1154 : fq.op x1 x27 = x28 := rfl
        have h1157 := fiv fq h1154
        have h1165 := fcp fq h22 h1154 h1087
        have h1170 := fdf fq h10 h266 h1066 h1154
        have h1172 := fiv fq h1170
        have h1180 := fdf fq h11 h232 h1078 h1154
        have h1182 := fiv fq h1180
        have h1191 := fcl fq h150 h1157 h1143
        have h1193 := fcl fq h232 h1157 h1093
        have h1195 := fcl fq h266 h1157 h1147
        have h1244 := fcl fq h734 h1157 h1101
        have h1246 := fcl fq h977 h1157 h1152
        let x29 := fq.op x0 x28; have h1248 : fq.op x0 x28 = x29 := rfl
        have h1251 := fiv fq h1248
        have h1269 := fcl fq h20 h1251 h1165
        have h1272 := fcl fq h36 h1251 h1191
        have h1284 := fcl fq h54 h1251 h1193
        have h1296 := fcl fq h75 h1251 h1195
        let x30 := fq.op x2 x27; have h1351 : fq.op x2 x27 = x30 := rfl
        have h1354 := fiv fq h1351
        have h1362 := fcp fq h38 h1351 h1087
        have h1367 := fdf fq h12 h438 h1066 h1351
        have h1369 := fiv fq h1367
        have h1377 := fdf fq h13 h302 h1078 h1351
        have h1379 := fiv fq h1377
        have h1397 := fcl fq h199 h1354 h1145
        have h1399 := fcl fq h302 h1354 h1095
        have h1401 := fcl fq h438 h1354 h1149
        let x31 := fq.op x0 x30; have h1455 : fq.op x0 x30 = x31 := rfl
        have h1458 := fiv fq h1455
        have h1467 := fcl fq h20 h1458 h1397
        have h1479 := fcl fq h36 h1458 h1362
        have h1491 := fcl fq h54 h1458 h1399
        have h1503 := fcl fq h75 h1458 h1401
        let x32 := fq.op x1 x30; have h1568 : fq.op x1 x30 = x32 := rfl
        have h1571 := fiv fq h1568
        have h1580 := fdf fq h22 h1568 h1455 h1467
        have h1582 := fiv fq h1580
        have h1589 := fdb fq h20 h1455 h1568 h1582
        have h1613 := fdf fq h10 h480 h1367 h1568
        have h1615 := fiv fq h1613
        have h1633 := fdf fq h11 h339 h1377 h1568
        have h1635 := fiv fq h1633
        let x33 := fq.op x2 x28; have h1690 : fq.op x2 x28 = x33 := rfl
        have h1693 := fiv fq h1690
        have h1702 := fdf fq h38 h1690 h1248 h1272
        have h1704 := fiv fq h1702
        have h1711 := fdb fq h36 h1248 h1690 h1704
        have h1713 := fdf fq h100 h1351 h1154 h1690
        have h1735 := fdf fq h12 h819 h1170 h1690
        have h1737 := fiv fq h1735
        have h1755 := fdf fq h13 h587 h1180 h1690
        have h1757 := fiv fq h1755
        have h1775 := fcp fq h199 h1690 h1165
        have h1777 := fcl fq h187 h1711 h1775
        have h1783 := fcl fq h587 h1693 h1244
        have h1785 := fcl fq h819 h1693 h1246
        let x34 := fq.op x1 x33; have h1822 : fq.op x1 x33 = x34 := rfl
        have h1825 := fiv fq h1822
        have h1833 := fcp fq h22 h1822 h1711
        have h1847 := fdf fq h10 h977 h1735 h1822
        have h1849 := fiv fq h1847
        have h1857 := fdf fq h11 h734 h1755 h1822
        have h1859 := fiv fq h1857
        have h1877 := fcl fq h150 h1825 h1777
        have h1889 := fcl fq h232 h1825 h1783
        have h1901 := fcl fq h266 h1825 h1785
        have h1903 := fdf fq h101 h1568 h1713 h1822
        have h1905 := fiv fq h1903
        let x35 := fq.op x0 x34; have h1962 : fq.op x0 x34 = x35 := rfl
        have h1965 := fiv fq h1962
        have h1983 := fcl fq h20 h1965 h1833
        have h1995 := fcl fq h36 h1965 h1877
        have h2007 := fcl fq h54 h1965 h1889
        have h2019 := fcl fq h75 h1965 h1901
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
          · exact m4
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h36 m6 (rc fq h54 m7 (rc fq h75 m8 (rc fq h23 m1 (rc fq h39 m2 (rc fq h57 m3 (rc fq h78 m4 (rc fq h121 m10 (rc fq h124 m9 (rc fq h187 m12 (rc fq h190 m11 (rc fq h253 m13 (rc fq h287 m14 (rc fq h323 m15 (rc fq h384 m17 (rc fq h387 m16 (rc fq h459 m18 (rc fq h529 m20 (rc fq h532 m19 (rc fq h658 m22 (rc fq h661 m21 (rc fq h755 m23 (rc fq h897 m25 (rc fq h900 m24 (rc fq h998 m26 (rc fq h1087 m27 (rc fq h1248 m29 (rc fq h1251 m28 (rc fq h1455 m31 (rc fq h1458 m30 (rc fq h1589 m32 (rc fq h1711 m33 (rc fq h1962 m35 (rc fq h1965 m34 (rn fq xs _))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h98 m9 (rc fq h10 m3 (rc fq h11 m4 (rc fq h25 m0 (rc fq h150 m11 (rc fq h232 m13 (rc fq h266 m14 (rc fq h101 m2 (rc fq h223 m12 (rc fq h153 m6 (rc fq h225 m10 (rc fq h235 m7 (rc fq h269 m8 (rc fq h339 m16 (rc fq h342 m15 (rc fq h405 m17 (rc fq h480 m19 (rc fq h483 m18 (rc fq h550 m20 (rc fq h734 m23 (rc fq h670 m22 (rc fq h737 m21 (rc fq h977 m26 (rc fq h909 m25 (rc fq h980 m24 (rc fq h1154 m28 (rc fq h1157 m27 (rc fq h1269 m29 (rc fq h1568 m32 (rc fq h1467 m31 (rc fq h1571 m30 (rc fq h1822 m34 (rc fq h1825 m33 (rc fq h1983 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x2 xs; exact rc fq h38 m6 (rc fq h100 m9 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h199 m12 (rc fq h41 m0 (rc fq h302 m15 (rc fq h438 m18 (rc fq h103 m1 (rc fq h176 m11 (rc fq h178 m10 (rc fq h200 m5 (rc fq h587 m21 (rc fq h819 m24 (rc fq h305 m7 (rc fq h797 m23 (rc fq h408 m17 (rc fq h441 m8 (rc fq h1040 m26 (rc fq h553 m20 (rc fq h590 m13 (rc fq h682 m22 (rc fq h799 m16 (rc fq h822 m14 (rc fq h921 m25 (rc fq h1042 m19 (rc fq h1351 m30 (rc fq h1690 m33 (rc fq h1272 m29 (rc fq h1354 m27 (rc fq h1479 m31 (rc fq h1903 m34 (rc fq h1693 m28 (rc fq h1905 m32 (rc fq h1995 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x3 xs; exact rc fq h56 m7 (rc fq h15 m1 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h244 m13 (rc fq h314 m15 (rc fq h59 m0 (rc fq h1066 m27 (rc fq h113 m9 (rc fq h768 m23 (rc fq h364 m16 (rc fq h612 m21 (rc fq h245 m5 (rc fq h1170 m28 (rc fq h315 m6 (rc fq h366 m11 (rc fq h698 m22 (rc fq h1367 m30 (rc fq h1613 m32 (rc fq h556 m20 (rc fq h614 m12 (rc fq h700 m17 (rc fq h770 m10 (rc fq h1735 m33 (rc fq h924 m25 (rc fq h1847 m34 (rc fq h1069 m8 (rc fq h1172 m14 (rc fq h1284 m29 (rc fq h1369 m18 (rc fq h1491 m31 (rc fq h1615 m19 (rc fq h1737 m24 (rc fq h1849 m26 (rc fq h2007 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x4 xs; exact rc fq h77 m8 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h278 m14 (rc fq h450 m18 (rc fq h1078 m27 (rc fq h80 m0 (rc fq h116 m9 (rc fq h1011 m26 (rc fq h506 m19 (rc fq h845 m24 (rc fq h1180 m28 (rc fq h279 m5 (rc fq h1377 m30 (rc fq h1633 m32 (rc fq h422 m17 (rc fq h451 m6 (rc fq h508 m11 (rc fq h937 m25 (rc fq h1755 m33 (rc fq h696 m22 (rc fq h1857 m34 (rc fq h847 m12 (rc fq h939 m20 (rc fq h1013 m10 (rc fq h1079 m7 (rc fq h1182 m13 (rc fq h1296 m29 (rc fq h1379 m15 (rc fq h1503 m31 (rc fq h1635 m16 (rc fq h1757 m21 (rc fq h1859 m23 (rc fq h2019 m35 (rn fq xs _))))))))))))))))))))))))))))))))))))
      ·
        let x19 := fq.op x1 x18; have h479 : fq.op x1 x18 = x19 := rfl
        have h482 := fiv fq h479
        have h505 := fdf fq h11 h150 h450 h479
        have h519 := fsl fq h266 h482 h477
        let x20 := fq.op x0 x19; have h527 : fq.op x0 x19 = x20 := rfl
        have h530 := fiv fq h527
        have h555 := fdf fq h75 h187 h505 h527
        have h556 := fsw fq h221 h555
        have h565 := fsl fq h75 h530 h519
        let x21 := fq.op x2 x13; have h584 : fq.op x2 x13 = x21 := rfl
        have h587 := fiv fq h584
        have h609 := fdf fq h12 h199 h244 h584
        have h610 := fsw fq h220 h609
        have h613 := fiv fq h610
        have h625 := h478.symm
        have h626 := fsl fq h438 h587 h625
        have h641 := fdf fq h56 h364 h187 h609
        have h651 := fdf fq h94 h641 h379 h641
        have h652 := fsw fq h626 h651
        have h653 := fel fq h652
        have h654 := h653.symm
        have h679 := fro fq rfl h654 rfl h587
        have h680 := foe fq h438 h679
        have h696 := fro fq rfl h654 rfl h613
        have h697 := foe fq h556 h696
        have h799 := frc fq rfl h680 h472
        have h800 := fcr fq h799
        have h801 := fcs fq h800 h336
        have h838 := frs fq rfl h697 h565
        have h839 := h838.symm
        have h840 := fcs fq h14 h839
        have h978 := fro fq rfl h801 rfl h307
        have h979 := foe fq h237 h978
        have h980 := h979.symm
        have h1355 := fq.idem x0
        have h1356 := fq.idem x1
        have h1357 := fq.idem x3
        let xs : List Q := [x0, x1, x3, x5, x7, x13]
        have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
        have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
        have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
        have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
        have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
        have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · show x2 ∈ xs; rw [show x2 = x1 from h980]; exact m1
          · exact m3
          · show x4 ∈ xs; rw [show x4 = x3 from h840]; exact m3
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h1355 m0 (rc fq h20 m5 (rc fq h54 m7 (rc fq h23 m1 (rc fq h57 m3 (rc fq h253 m13 (rn fq xs _))))))
          · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1356 m1 (rc fq h10 m3 (rc fq h25 m0 (rc fq h232 m13 (rc fq h235 m7 (rn fq xs _))))))
          · show Rows fq xs x2 xs; rw [show x2 = x1 from h980]; exact rc fq h22 m5 (rc fq h1356 m1 (rc fq h10 m3 (rc fq h25 m0 (rc fq h232 m13 (rc fq h235 m7 (rn fq xs _))))))
          · show Rows fq xs x3 xs; exact rc fq h56 m7 (rc fq h15 m1 (rc fq h1357 m3 (rc fq h244 m13 (rc fq h59 m0 (rc fq h245 m5 (rn fq xs _))))))
          · show Rows fq xs x4 xs; rw [show x4 = x3 from h840]; exact rc fq h56 m7 (rc fq h15 m1 (rc fq h1357 m3 (rc fq h244 m13 (rc fq h59 m0 (rc fq h245 m5 (rn fq xs _))))))
    ·
      let x16 := fq.op x1 x15; have h338 : fq.op x1 x15 = x16 := rfl
      have h341 := fiv fq h338
      have h349 := fcp fq h22 h338 h323
      have h363 := fdf fq h10 h150 h314 h338
      have h365 := fiv fq h363
      have h374 := fcl fq h150 h341 h334
      have h376 := fsl fq h232 h341 h336
      have h378 := fsl fq h266 h341 h337
      let x17 := fq.op x0 x16; have h382 : fq.op x0 x16 = x17 := rfl
      have h385 := fiv fq h382
      have h403 := fcl fq h20 h385 h349
      have h406 := fcl fq h36 h385 h374
      have h418 := fsl fq h54 h385 h376
      let x18 := fq.op x2 x8; have h435 : fq.op x2 x8 = x18 := rfl
      have h438 := fiv fq h435
      have h446 := fdf fq h38 h13 h75 h435
      have h447 := fsr fq h53 h446
      have h448 := fiv fq h447
      have h456 := fdb fq h36 h78 h435 h446
      have h465 := fcp fq h199 h435 h86
      have h467 := fcl fq h187 h456 h465
      have h469 := fcp fq h302 h435 h94
      rcases fq.fischer x13 x18 with h475 | h475
      ·
        let x21 := fq.op x2 x13; have h584 : fq.op x2 x13 = x21 := rfl
        have h587 := fiv fq h584
        have h609 := fdf fq h12 h199 h244 h584
        have h625 := fcr fq h475
        have h626 := fcl fq h435 h587 h625
        have h642 := fdf fq h56 h363 h187 h609
        have h644 := fiv fq h642
        have h652 := fdf fq h94 h644 h626 h644
        have h653 := fsw fq h378 h652
        have h654 := fel fq h653
        have h655 := h654.symm
        have h680 := fro fq rfl h655 rfl h341
        have h681 := foe fq h266 h680
        have h682 := h681.symm
        have h704 := fro fq rfl h655 rfl h382
        have h705 := foe fq h78 h704
        have h706 := h705.symm
        have h824 := frs fq rfl h682 h336
        have h825 := fcs fq h300 h824
        have h885 := frs fq rfl h706 h418
        have h886 := fcs fq h14 h885
        have h1148 := h682.trans h825
        have h1149 := fro fq rfl h1148 rfl h307
        have h1150 := foe fq h237 h1149
        have h1151 := h1150.symm
        have h1505 := fq.idem x0
        have h1506 := fq.idem x1
        have h1507 := fq.idem x3
        let xs : List Q := [x0, x1, x3, x5, x7, x13]
        have m0 : x0 ∈ xs := List.getElem_mem (l := xs) (n := 0) (by simp [xs])
        have m1 : x1 ∈ xs := List.getElem_mem (l := xs) (n := 1) (by simp [xs])
        have m3 : x3 ∈ xs := List.getElem_mem (l := xs) (n := 2) (by simp [xs])
        have m5 : x5 ∈ xs := List.getElem_mem (l := xs) (n := 3) (by simp [xs])
        have m7 : x7 ∈ xs := List.getElem_mem (l := xs) (n := 4) (by simp [xs])
        have m13 : x13 ∈ xs := List.getElem_mem (l := xs) (n := 5) (by simp [xs])
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · show x2 ∈ xs; rw [show x2 = x1 from h1151]; exact m1
          · exact m3
          · show x4 ∈ xs; rw [show x4 = x3 from h886]; exact m3
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h1505 m0 (rc fq h20 m5 (rc fq h54 m7 (rc fq h23 m1 (rc fq h57 m3 (rc fq h253 m13 (rn fq xs _))))))
          · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1506 m1 (rc fq h10 m3 (rc fq h25 m0 (rc fq h232 m13 (rc fq h235 m7 (rn fq xs _))))))
          · show Rows fq xs x2 xs; rw [show x2 = x1 from h1151]; exact rc fq h22 m5 (rc fq h1506 m1 (rc fq h10 m3 (rc fq h25 m0 (rc fq h232 m13 (rc fq h235 m7 (rn fq xs _))))))
          · show Rows fq xs x3 xs; exact rc fq h56 m7 (rc fq h15 m1 (rc fq h1507 m3 (rc fq h244 m13 (rc fq h59 m0 (rc fq h245 m5 (rn fq xs _))))))
          · show Rows fq xs x4 xs; rw [show x4 = x3 from h886]; exact rc fq h56 m7 (rc fq h15 m1 (rc fq h1507 m3 (rc fq h244 m13 (rc fq h59 m0 (rc fq h245 m5 (rn fq xs _))))))
      ·
        let x19 := fq.op x1 x18; have h476 : fq.op x1 x18 = x19 := rfl
        have h479 := fiv fq h476
        have h487 := fcp fq h22 h476 h456
        have h502 := fdf fq h11 h150 h447 h476
        have h504 := fiv fq h502
        have h512 := fcl fq h150 h479 h467
        have h520 := fcp fq h338 h476 h469
        let x20 := fq.op x0 x19; have h524 : fq.op x0 x19 = x20 := rfl
        have h527 := fiv fq h524
        have h545 := fcl fq h20 h527 h487
        have h548 := fcl fq h36 h527 h512
        have h578 := fcp fq h382 h524 h520
        let x21 := fq.op x2 x13; have h581 : fq.op x2 x13 = x21 := rfl
        have h584 := fiv fq h581
        have h592 := fcp fq h38 h581 h253
        have h595 := fdf fq h100 h302 h232 h581
        have h606 := fdf fq h12 h199 h244 h581
        have h608 := fiv fq h606
        have h617 := fcl fq h199 h584 h264
        have h622 := h475.symm
        have h623 := fsl fq h435 h584 h622
        have h638 := fdf fq h56 h363 h187 h606
        let x22 := fq.op x0 x21; have h649 : fq.op x0 x21 = x22 := rfl
        have h652 := fiv fq h649
        have h661 := fcl fq h20 h652 h617
        have h673 := fcl fq h36 h652 h592
        have h688 := fdf fq h57 h382 h638 h649
        have h690 := fiv fq h688
        let x23 := fq.op x1 x21; have h723 : fq.op x1 x21 = x23 := rfl
        have h726 := fiv fq h723
        have h735 := fdf fq h22 h723 h649 h661
        have h737 := fiv fq h735
        have h744 := fdb fq h20 h649 h723 h737
        have h746 := fdf fq h98 h235 h581 h723
        have h747 := fsr fq h119 h746
        have h757 := fdf fq h57 h121 h747 h744
        have h759 := fiv fq h757
        have h785 := fdf fq h101 h338 h595 h723
        have h787 := fiv fq h785
        let x24 := fq.op x2 x14; have h806 : fq.op x2 x14 = x24 := rfl
        have h809 := fiv fq h806
        have h817 := fcp fq h38 h806 h287
        have h820 := fdf fq h100 h435 h266 h806
        have h832 := fdf fq h13 h199 h278 h806
        have h834 := fiv fq h832
        have h842 := fcl fq h199 h809 h298
        have h861 := fcp fq h581 h806 h300
        have h873 := fdf fq h77 h502 h187 h832
        let x25 := fq.op x0 x24; have h882 : fq.op x0 x24 = x25 := rfl
        have h885 := fiv fq h882
        have h894 := fcl fq h20 h885 h842
        have h906 := fcl fq h36 h885 h817
        have h921 := fdf fq h78 h524 h873 h882
        have h923 := fiv fq h921
        have h956 := fcp fq h649 h882 h861
        let x26 := fq.op x1 x24; have h960 : fq.op x1 x24 = x26 := rfl
        have h963 := fiv fq h960
        have h972 := fdf fq h22 h960 h882 h894
        have h974 := fiv fq h972
        have h981 := fdb fq h20 h882 h960 h974
        have h983 := fdf fq h98 h269 h806 h960
        have h984 := fsr fq h120 h983
        have h994 := fdf fq h78 h121 h984 h981
        have h996 := fiv fq h994
        have h1022 := fdf fq h101 h476 h820 h960
        have h1024 := fiv fq h1022
        let x27 := fq.op x3 x8; have h1047 : fq.op x3 x8 = x27 := rfl
        have h1050 := fiv fq h1047
        have h1058 := fdf fq h56 h14 h75 h1047
        have h1059 := fsr fq h74 h1058
        have h1060 := fiv fq h1059
        have h1068 := fdb fq h54 h78 h1047 h1058
        have h1070 := fsp fq h15 h1047 h89
        have h1071 := fsp fq h20 h1068 h1070
        have h1072 := fsp fq h17 h1047 h93
        have h1073 := fsp fq h36 h1068 h1072
        have h1074 := fcp fq h244 h1047 h86
        have h1076 := fcp fq h314 h1047 h90
        have h1078 := fsp fq h1047 h113 h120
        have h1079 := h1078.symm
        have h1081 := fcp fq h1047 h757 h147
        have h1082 := fcr fq h1081
        have h1090 := fsp fq h1047 h365 h378
        have h1091 := h1090.symm
        have h1092 := fsp fq h187 h1068 h1091
        have h1093 := fcp fq h278 h1059 h65
        have h1095 := fcp fq h447 h1059 h69
        have h1097 := fcp fq h1059 h994 h144
        have h1098 := fcr fq h1097
        let x28 := fq.op x1 x27; have h1106 : fq.op x1 x27 = x28 := rfl
        have h1109 := fiv fq h1106
        have h1117 := fcp fq h22 h1106 h1068
        have h1122 := fdf fq h10 h266 h1047 h1106
        have h1124 := fiv fq h1122
        have h1132 := fdf fq h11 h232 h1059 h1106
        have h1134 := fiv fq h1132
        have h1144 := fcl fq h232 h1109 h1074
        have h1146 := fcl fq h266 h1109 h1093
        have h1159 := fcl fq h723 h1109 h1082
        have h1163 := fcl fq h960 h1109 h1098
        let x29 := fq.op x0 x28; have h1166 : fq.op x0 x28 = x29 := rfl
        have h1169 := fiv fq h1166
        have h1177 := fdf fq h20 h1068 h1106 h1166
        have h1178 := fsw fq h1071 h1177
        have h1181 := fiv fq h1178
        have h1187 := fcl fq h20 h1169 h1117
        have h1191 := fdf fq h54 h287 h1122 h1166
        have h1193 := fiv fq h1191
        have h1201 := fcl fq h54 h1169 h1144
        have h1213 := fcl fq h75 h1169 h1146
        let x30 := fq.op x2 x27; have h1235 : fq.op x2 x27 = x30 := rfl
        have h1237 := fsw fq h1072 h1235
        have h1238 := fiv fq h1235
        have h1246 := fcp fq h38 h1235 h1068
        have h1248 := fsl fq h38 h1238 h1073
        have h1249 := fsp fq h100 h1235 h1070
        have h1250 := fsl fq h100 h1238 h1079
        have h1251 := fdf fq h12 h435 h1047 h1235
        have h1253 := fiv fq h1251
        have h1261 := fdf fq h13 h302 h1059 h1235
        have h1263 := fiv fq h1261
        have h1272 := fsl fq h199 h1238 h1092
        have h1273 := fcl fq h302 h1238 h1076
        have h1275 := fcl fq h435 h1238 h1095
        have h1286 := fcl fq h785 h1238 h1082
        have h1290 := fcl fq h1022 h1238 h1098
        let x31 := fq.op x0 x30; have h1298 : fq.op x0 x30 = x31 := rfl
        have h1300 := fsw fq h1248 h1298
        have h1301 := fiv fq h1298
        have h1310 := fsl fq h20 h1301 h1272
        have h1321 := fcl fq h36 h1301 h1246
        have h1333 := fcl fq h54 h1301 h1273
        have h1345 := fcl fq h75 h1301 h1275
        let x32 := fq.op x1 x30; have h1369 : fq.op x1 x30 = x32 := rfl
        have h1371 := fsw fq h1250 h1369
        have h1372 := fiv fq h1369
        have h1374 := fiv fq h1371
        have h1393 := fdf fq h10 h476 h1251 h1369
        have h1395 := fiv fq h1393
        have h1403 := fdf fq h11 h338 h1261 h1369
        have h1405 := fiv fq h1403
        have h1413 := fcp fq h150 h1369 h1246
        have h1424 := fcl fq h338 h1372 h1286
        have h1427 := fcl fq h476 h1372 h1290
        let x33 := fq.op x0 x32; have h1442 : fq.op x0 x32 = x33 := rfl
        have h1445 := fiv fq h1442
        have h1499 := fcp fq h187 h1442 h1413
        have h1506 := fcp fq h323 h1442 h1424
        have h1509 := fcp fq h456 h1442 h1427
        let x34 := fq.op x1 x31; have h1523 : fq.op x1 x31 = x34 := rfl
        have h1525 := fsw fq h1310 h1523
        have h1526 := fiv fq h1523
        have h1534 := fdf fq h22 h1369 h1298 h1523
        have h1545 := fcp fq h98 h1523 h1321
        have h1548 := fcp fq h10 h1523 h1333
        have h1550 := fcp fq h11 h1523 h1345
        have h1606 := fdb fq h1300 h1374 h1442 h1525
        have h1608 := fiv fq h1606
        let x35 := fq.op x0 x34; have h1613 : fq.op x0 x34 = x35 := rfl
        have h1616 := fiv fq h1613
        have h1624 := fdf fq h20 h1301 h1523 h1613
        have h1625 := fsw fq h1272 h1624
        have h1643 := fdf fq h23 h1442 h1534 h1613
        have h1645 := fiv fq h1643
        let x36 := fq.op x2 x28; have h1712 : fq.op x2 x28 = x36 := rfl
        have h1715 := fiv fq h1712
        have h1725 := fdf fq h100 h1235 h1106 h1712
        have h1726 := fsw fq h1249 h1725
        have h1736 := fdf fq h12 h806 h1122 h1712
        have h1738 := fiv fq h1736
        have h1746 := fdf fq h13 h581 h1132 h1712
        have h1748 := fiv fq h1746
        have h1756 := fcp fq h199 h1712 h1117
        have h1767 := fcl fq h581 h1715 h1159
        have h1769 := fcl fq h806 h1715 h1163
        have h1799 := fcp fq h1726 h1608 h1545
        have h1800 := fcr fq h1799
        let x37 := fq.op x0 x36; have h1802 : fq.op x0 x36 = x37 := rfl
        have h1805 := fiv fq h1802
        have h1826 := fdf fq h54 h882 h1736 h1802
        have h1860 := fcl fq h187 h1805 h1756
        have h1862 := fcp fq h253 h1802 h1767
        have h1864 := fcp fq h287 h1802 h1769
        have h1892 := fcl fq h1442 h1805 h1800
        let x38 := fq.op x1 x36; have h1896 : fq.op x1 x36 = x38 := rfl
        have h1899 := fiv fq h1896
        have h1920 := fdf fq h10 h960 h1736 h1896
        have h1922 := fiv fq h1920
        have h1930 := fdf fq h11 h723 h1746 h1896
        have h1932 := fiv fq h1930
        have h1943 := fcl fq h232 h1899 h1767
        have h1946 := fcl fq h266 h1899 h1769
        have h1948 := fdf fq h101 h1369 h1725 h1896
        have h1950 := fiv fq h1948
        let x39 := fq.op x0 x38; have h1991 : fq.op x0 x38 = x39 := rfl
        have h1994 := fiv fq h1991
        have h2034 := fcl fq h54 h1994 h1943
        have h2046 := fcl fq h75 h1994 h1946
        let x40 := fq.op x1 x37; have h2095 : fq.op x1 x37 = x40 := rfl
        have h2098 := fiv fq h2095
        have h2106 := fdf fq h22 h1896 h1802 h2095
        have h2131 := fcl fq h150 h2098 h1860
        have h2143 := fcl fq h232 h2098 h1862
        have h2155 := fcl fq h266 h2098 h1864
        let x41 := fq.op x0 x40; have h2208 : fq.op x0 x40 = x41 := rfl
        have h2211 := fiv fq h2208
        have h2231 := fcl fq h36 h2211 h2131
        have h2234 := fcl fq h54 h2211 h2143
        have h2237 := fcl fq h75 h2211 h2155
        have h2239 := fdf fq h23 h1991 h2106 h2208
        have h2241 := fiv fq h2239
        let x42 := fq.op x2 x29; have h2330 : fq.op x2 x29 = x42 := rfl
        have h2333 := fiv fq h2330
        have h2341 := fdf fq h38 h1712 h1166 h2330
        have h2352 := fcp fq h100 h2330 h1187
        have h2355 := fcp fq h12 h2330 h1201
        have h2357 := fcp fq h13 h2330 h1213
        have h2359 := fdf fq h199 h1235 h1177 h2330
        have h2438 := fdb fq h1237 h1181 h2330 h1625
        have h2440 := fiv fq h2438
        let x43 := fq.op x0 x42; have h2452 : fq.op x0 x42 = x43 := rfl
        have h2455 := fiv fq h2452
        have h2482 := fdf fq h39 h1802 h2341 h2452
        have h2484 := fiv fq h2482
        have h2496 := fdf fq h190 h1298 h2359 h2452
        let x44 := fq.op x1 x42; have h2577 : fq.op x1 x42 = x44 := rfl
        have h2580 := fiv fq h2577
        have h2600 := fcl fq h98 h2580 h2352
        have h2602 := fcp fq h10 h2577 h2355
        have h2604 := fcp fq h11 h2577 h2357
        have h2664 := fdf fq h1106 h1645 h2440 h2577
        let x45 := fq.op x0 x44; have h2703 : fq.op x0 x44 = x45 := rfl
        have h2706 := fiv fq h2703
        have h2728 := fcp fq h54 h2703 h2602
        have h2809 := fdf fq h1166 h1445 h2664 h2703
        let x46 := fq.op x1 x43; have h2838 : fq.op x1 x43 = x46 := rfl
        have h2841 := fiv fq h2838
        have h2849 := fdf fq h22 h2577 h2452 h2838
        have h2893 := fdf fq h153 h1523 h2496 h2838
        let x47 := fq.op x0 x46; have h2982 : fq.op x0 x46 = x47 := rfl
        have h2985 := fiv fq h2982
        have h3010 := fdf fq h23 h2703 h2849 h2982
        have h3012 := fiv fq h3010
        have h3019 := fdf fq h39 h1613 h2893 h2982
        have h3021 := fiv fq h3019
        let x48 := fq.op x2 x33; have h3135 : fq.op x2 x33 = x48 := rfl
        have h3138 := fiv fq h3135
        have h3146 := fdf fq h38 h1948 h1442 h3135
        have h3158 := fdf fq h100 h3135 h1643 h3019
        have h3160 := fiv fq h3158
        have h3180 := fcl fq h199 h3138 h1499
        have h3192 := fcl fq h302 h3138 h1506
        have h3204 := fcl fq h435 h3138 h1509
        let x49 := fq.op x0 x48; have h3307 : fq.op x0 x48 = x49 := rfl
        have h3310 := fiv fq h3307
        have h3319 := fcl fq h20 h3310 h3180
        have h3333 := fcl fq h54 h3310 h3192
        have h3336 := fcl fq h75 h3310 h3204
        have h3338 := fdf fq h39 h1991 h3146 h3307
        have h3340 := fiv fq h3338
        let x50 := fq.op x1 x48; have h3485 : fq.op x1 x48 = x50 := rfl
        have h3488 := fiv fq h3485
        have h3497 := fdf fq h22 h3485 h3307 h3319
        have h3499 := fiv fq h3497
        have h3506 := fdb fq h20 h3307 h3485 h3499
        have h3558 := fdf fq h101 h3012 h3160 h3485
        have h3560 := fiv fq h3558
        let x51 := fq.op x2 x34; have h3672 : fq.op x2 x34 = x51 := rfl
        have h3675 := fiv fq h3672
        have h3684 := fdf fq h38 h3672 h1613 h3019
        have h3686 := fiv fq h3684
        have h3694 := fdf fq h100 h1321 h1523 h3672
        have h3704 := fdb fq h98 h1526 h3672 h3694
        have h3717 := fcp fq h12 h3672 h1548
        have h3719 := fcp fq h13 h3672 h1550
        have h3721 := fdf fq h199 h1948 h1534 h3672
        have h3732 := fdf fq h225 h1899 h3721 h3704
        let x52 := fq.op x0 x51; have h3859 : fq.op x0 x51 = x52 := rfl
        have h3862 := fiv fq h3859
        have h3890 := fdf fq h39 h2985 h3686 h3859
        have h3892 := fiv fq h3890
        have h3910 := fdf fq h124 h1802 h3732 h3859
        let x53 := fq.op x1 x52; have h4057 : fq.op x1 x52 = x53 := rfl
        have h4060 := fiv fq h4057
        have h4068 := fdf fq h22 h3704 h3859 h4057
        have h4078 := fdb fq h20 h3862 h4057 h4068
        have h4130 := fdf fq h101 h2095 h3910 h4057
        have h4132 := fiv fq h4130
        let x54 := fq.op x3 x20; have h4264 : fq.op x3 x20 = x54 := rfl
        have h4267 := fiv fq h4264
        have h4275 := fdb fq h10 h545 h4264 h4264
        have h4277 := fdb fq h12 h548 h4264 h4264
        have h4281 := fdf fq h56 h1393 h524 h4264
        have h4283 := fiv fq h4281
        have h4355 := fcp fq h688 h4264 h578
        have h4392 := fcr fq h1892
        have h4393 := fcl fq h1826 h4283 h4392
        have h4395 := fdf fq h1193 h4281 h2809 h2728
        have h4397 := fiv fq h4395
        have h4402 := fdf fq h269 h3010 h4397 h4275
        let x55 := fq.op x0 x54; have h4437 : fq.op x0 x54 = x55 := rfl
        have h4440 := fiv fq h4437
        have h4448 := fcp fq h20 h4437 h4275
        have h4451 := fcp fq h36 h4437 h4277
        have h4454 := fdf fq h54 h527 h4264 h4437
        have h4467 := fdf fq h57 h1442 h4281 h4437
        have h4469 := fiv fq h4467
        have h4476 := fdf fq h78 h2985 h4402 h4437
        have h4478 := fiv fq h4476
        have h4561 := fcl fq h649 h4440 h4355
        have h4583 := fcl fq h882 h4440 h4393
        let x56 := fq.op x1 x55; have h4619 : fq.op x1 x55 = x56 := rfl
        have h4622 := fiv fq h4619
        have h4630 := fdf fq h22 h4275 h4437 h4619
        have h4640 := fdb fq h20 h4440 h4619 h4630
        have h4646 := fdf fq h10 h1643 h4467 h4619
        have h4648 := fiv fq h4646
        have h4666 := fdf fq h11 h2841 h4476 h4619
        have h4668 := fiv fq h4666
        have h4686 := fcp fq h150 h4619 h4451
        have h4688 := fcp fq h187 h4640 h4686
        have h4690 := fdf fq h232 h479 h4454 h4619
        let x57 := fq.op x2 x55; have h4810 : fq.op x2 x55 = x57 := rfl
        have h4813 := fiv fq h4810
        have h4821 := fdf fq h38 h4277 h4437 h4810
        have h4831 := fdb fq h36 h4440 h4810 h4821
        have h4837 := fdf fq h12 h3135 h4467 h4810
        have h4839 := fiv fq h4837
        have h4857 := fdf fq h13 h3890 h4476 h4810
        have h4859 := fiv fq h4857
        have h4877 := fcp fq h199 h4810 h4448
        have h4879 := fcl fq h187 h4831 h4877
        have h4881 := fdf fq h302 h1022 h4454 h4810
        have h4912 := fcl fq h581 h4813 h4561
        have h4934 := fcl fq h806 h4813 h4583
        let x58 := fq.op x1 x57; have h5002 : fq.op x1 x57 = x58 := rfl
        have h5005 := fiv fq h5002
        have h5013 := fcp fq h22 h5002 h4831
        have h5027 := fdf fq h10 h3485 h4837 h5002
        have h5029 := fiv fq h5027
        have h5037 := fdf fq h11 h4057 h4857 h5002
        have h5039 := fiv fq h5037
        have h5057 := fcl fq h150 h5005 h4879
        have h5069 := fcl fq h232 h5005 h4912
        have h5081 := fcl fq h266 h5005 h4934
        have h5086 := fdf fq h338 h963 h4881 h5002
        let x59 := fq.op x0 x58; have h5203 : fq.op x0 x58 = x59 := rfl
        have h5206 := fiv fq h5203
        have h5224 := fcl fq h20 h5206 h5013
        have h5227 := fcl fq h36 h5206 h5057
        have h5239 := fcl fq h54 h5206 h5069
        have h5251 := fcl fq h75 h5206 h5081
        have h5306 := fdf fq h382 h882 h5086 h5203
        let x60 := fq.op x2 x56; have h5413 : fq.op x2 x56 = x60 := rfl
        have h5416 := fiv fq h5413
        have h5424 := fcp fq h38 h5413 h4640
        have h5427 := fdf fq h100 h4810 h4619 h5413
        have h5438 := fdf fq h12 h3019 h4646 h5413
        have h5440 := fiv fq h5438
        have h5448 := fdf fq h13 h2484 h4666 h5413
        have h5450 := fiv fq h5448
        have h5468 := fcl fq h199 h5416 h4688
        have h5504 := fdf fq h581 h438 h4690 h5413
        have h5505 := fsr fq h623 h5504
        let x61 := fq.op x0 x60; have h5633 : fq.op x0 x60 = x61 := rfl
        have h5636 := fiv fq h5633
        have h5645 := fcl fq h20 h5636 h5468
        have h5657 := fcl fq h36 h5636 h5424
        have h5681 := fdf fq h78 h649 h5505 h5633
        have h5683 := fiv fq h5681
        let x62 := fq.op x1 x60; have h5861 : fq.op x1 x60 = x62 := rfl
        have h5864 := fiv fq h5861
        have h5873 := fdf fq h22 h5861 h5633 h5645
        have h5875 := fiv fq h5873
        have h5882 := fdb fq h20 h5633 h5861 h5875
        have h5906 := fdf fq h10 h3012 h5438 h5861
        have h5908 := fiv fq h5906
        have h5926 := fdf fq h11 h2095 h5448 h5861
        have h5928 := fiv fq h5926
        have h5961 := fdf fq h101 h5002 h5427 h5861
        have h5963 := fiv fq h5961
        let x63 := fq.op x3 x25; have h6098 : fq.op x3 x25 = x63 := rfl
        have h6101 := fiv fq h6098
        have h6109 := fdb fq h10 h894 h6098 h6098
        have h6111 := fdb fq h12 h906 h6098 h6098
        have h6115 := fdf fq h56 h1736 h882 h6098
        have h6181 := fdf fq h14 h4264 h921 h6098
        have h6183 := fiv fq h6181
        have h6199 := fdf fq h688 h6098 h5306 h5239
        have h6201 := fiv fq h6199
        have h6208 := fcl fq h688 h6101 h956
        have h6210 := fcr fq h4393
        have h6211 := fcl fq h4264 h6101 h6210
        have h6288 := fdf fq h77 h6181 h4437 h4478
        have h6290 := fiv fq h6288
        let x64 := fq.op x0 x63; have h6344 : fq.op x0 x63 = x64 := rfl
        have h6347 := fiv fq h6344
        have h6355 := fcp fq h20 h6344 h6109
        have h6358 := fcp fq h36 h6344 h6111
        have h6361 := fdf fq h54 h885 h6098 h6344
        have h6383 := fdf fq h57 h1802 h6115 h6344
        have h6385 := fiv fq h6383
        have h6392 := fdf fq h78 h2982 h6290 h6344
        have h6394 := fiv fq h6392
        have h6446 := fcl fq h382 h6347 h6208
        have h6468 := fcl fq h524 h6347 h6211
        have h6481 := fdf fq h652 h5206 h6201 h6344
        let x65 := fq.op x1 x64; have h6600 : fq.op x1 x64 = x65 := rfl
        have h6603 := fiv fq h6600
        have h6611 := fdf fq h22 h6109 h6344 h6600
        have h6621 := fdb fq h20 h6347 h6600 h6611
        have h6627 := fdf fq h10 h2095 h6383 h6600
        have h6629 := fiv fq h6627
        have h6647 := fdf fq h11 h3012 h6392 h6600
        have h6649 := fiv fq h6647
        have h6667 := fcp fq h150 h6600 h6358
        have h6669 := fcp fq h187 h6621 h6667
        have h6711 := fcl fq h338 h6603 h6446
        have h6733 := fcl fq h476 h6603 h6468
        let x66 := fq.op x2 x64; have h6865 : fq.op x2 x64 = x66 := rfl
        have h6868 := fiv fq h6865
        have h6876 := fdf fq h38 h6111 h6344 h6865
        have h6886 := fdb fq h36 h6347 h6865 h6876
        have h6892 := fdf fq h12 h2482 h6383 h6865
        have h6894 := fiv fq h6892
        have h6912 := fdf fq h13 h3021 h6392 h6865
        have h6914 := fiv fq h6912
        have h6932 := fcp fq h199 h6865 h6355
        have h6934 := fcl fq h187 h6886 h6932
        have h6936 := fdf fq h302 h809 h6361 h6865
        have h6937 := fsr fq h337 h6936
        have h7041 := fdf fq h584 h5961 h6481 h6865
        let x67 := fq.op x1 x66; have h7131 : fq.op x1 x66 = x67 := rfl
        have h7134 := fiv fq h7131
        have h7142 := fcp fq h22 h7131 h6886
        have h7156 := fdf fq h10 h2838 h6892 h7131
        have h7158 := fiv fq h7156
        have h7166 := fdf fq h11 h1645 h6912 h7131
        have h7168 := fiv fq h7166
        have h7186 := fcl fq h150 h7134 h6934
        have h7213 := fdf fq h235 h5864 h7041 h7131
        have h7222 := fdf fq h269 h338 h6937 h7131
        let x68 := fq.op x0 x67; have h7406 : fq.op x0 x67 = x68 := rfl
        have h7409 := fiv fq h7406
        have h7427 := fcl fq h20 h7409 h7142
        have h7430 := fcl fq h36 h7409 h7186
        have h7454 := fdf fq h57 h5633 h7213 h7406
        have h7456 := fiv fq h7454
        have h7463 := fdf fq h78 h382 h7222 h7406
        have h7465 := fiv fq h7463
        let x69 := fq.op x2 x65; have h7690 : fq.op x2 x65 = x69 := rfl
        have h7693 := fiv fq h7690
        have h7701 := fcp fq h38 h7690 h6621
        have h7704 := fdf fq h100 h6865 h6600 h7690
        have h7715 := fdf fq h12 h4130 h6627 h7690
        have h7717 := fiv fq h7715
        have h7725 := fdf fq h13 h3558 h6647 h7690
        have h7727 := fiv fq h7725
        have h7745 := fcl fq h199 h7693 h6669
        have h7757 := fcl fq h302 h7693 h6711
        have h7769 := fcl fq h435 h7693 h6733
        let x70 := fq.op x0 x69; have h7984 : fq.op x0 x69 = x70 := rfl
        have h7987 := fiv fq h7984
        have h7996 := fcl fq h20 h7987 h7745
        have h8008 := fcl fq h36 h7987 h7701
        have h8020 := fcl fq h54 h7987 h7757
        have h8032 := fcl fq h75 h7987 h7769
        let x71 := fq.op x1 x69; have h8286 : fq.op x1 x69 = x71 := rfl
        have h8289 := fiv fq h8286
        have h8298 := fdf fq h22 h8286 h7984 h7996
        have h8300 := fiv fq h8298
        have h8307 := fdb fq h20 h7984 h8286 h8300
        have h8331 := fdf fq h10 h4060 h7715 h8286
        have h8333 := fiv fq h8331
        have h8351 := fdf fq h11 h3488 h7725 h8286
        have h8353 := fiv fq h8351
        have h8379 := fdf fq h101 h7131 h7704 h8286
        have h8381 := fiv fq h8379
        let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71]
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
        refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
        · intro i; fin_cases i
          · exact m0
          · exact m1
          · exact m2
          · exact m3
          · exact m4
        · intro i; fin_cases i
          · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h36 m6 (rc fq h54 m7 (rc fq h75 m8 (rc fq h23 m1 (rc fq h39 m2 (rc fq h57 m3 (rc fq h78 m4 (rc fq h121 m10 (rc fq h124 m9 (rc fq h187 m12 (rc fq h190 m11 (rc fq h253 m13 (rc fq h287 m14 (rc fq h323 m15 (rc fq h382 m17 (rc fq h385 m16 (rc fq h456 m18 (rc fq h524 m20 (rc fq h527 m19 (rc fq h649 m22 (rc fq h652 m21 (rc fq h744 m23 (rc fq h882 m25 (rc fq h885 m24 (rc fq h981 m26 (rc fq h1068 m27 (rc fq h1166 m29 (rc fq h1169 m28 (rc fq h1298 m31 (rc fq h1301 m30 (rc fq h1442 m33 (rc fq h1445 m32 (rc fq h1613 m35 (rc fq h1616 m34 (rc fq h1802 m37 (rc fq h1805 m36 (rc fq h1991 m39 (rc fq h1994 m38 (rc fq h2208 m41 (rc fq h2211 m40 (rc fq h2452 m43 (rc fq h2455 m42 (rc fq h2703 m45 (rc fq h2706 m44 (rc fq h2982 m47 (rc fq h2985 m46 (rc fq h3307 m49 (rc fq h3310 m48 (rc fq h3506 m50 (rc fq h3859 m52 (rc fq h3862 m51 (rc fq h4078 m53 (rc fq h4437 m55 (rc fq h4440 m54 (rc fq h4640 m56 (rc fq h4831 m57 (rc fq h5203 m59 (rc fq h5206 m58 (rc fq h5633 m61 (rc fq h5636 m60 (rc fq h5882 m62 (rc fq h6344 m64 (rc fq h6347 m63 (rc fq h6621 m65 (rc fq h6886 m66 (rc fq h7406 m68 (rc fq h7409 m67 (rc fq h7984 m70 (rc fq h7987 m69 (rc fq h8307 m71 (rn fq xs _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h98 m9 (rc fq h10 m3 (rc fq h11 m4 (rc fq h25 m0 (rc fq h150 m11 (rc fq h232 m13 (rc fq h266 m14 (rc fq h101 m2 (rc fq h223 m12 (rc fq h153 m6 (rc fq h225 m10 (rc fq h235 m7 (rc fq h269 m8 (rc fq h338 m16 (rc fq h341 m15 (rc fq h403 m17 (rc fq h476 m19 (rc fq h479 m18 (rc fq h545 m20 (rc fq h723 m23 (rc fq h661 m22 (rc fq h726 m21 (rc fq h960 m26 (rc fq h894 m25 (rc fq h963 m24 (rc fq h1106 m28 (rc fq h1109 m27 (rc fq h1187 m29 (rc fq h1369 m32 (rc fq h1523 m34 (rc fq h1372 m30 (rc fq h1643 m35 (rc fq h1526 m31 (rc fq h1645 m33 (rc fq h1896 m38 (rc fq h2095 m40 (rc fq h1899 m36 (rc fq h2239 m41 (rc fq h2098 m37 (rc fq h2241 m39 (rc fq h2577 m44 (rc fq h2838 m46 (rc fq h2580 m42 (rc fq h3010 m47 (rc fq h2841 m43 (rc fq h3012 m45 (rc fq h3485 m50 (rc fq h3319 m49 (rc fq h3488 m48 (rc fq h3704 m51 (rc fq h4057 m53 (rc fq h4060 m52 (rc fq h4275 m54 (rc fq h4619 m56 (rc fq h4622 m55 (rc fq h5002 m58 (rc fq h5005 m57 (rc fq h5224 m59 (rc fq h5861 m62 (rc fq h5645 m61 (rc fq h5864 m60 (rc fq h6109 m63 (rc fq h6600 m65 (rc fq h6603 m64 (rc fq h7131 m67 (rc fq h7134 m66 (rc fq h7427 m68 (rc fq h8286 m71 (rc fq h7996 m70 (rc fq h8289 m69 (rn fq xs _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x2 xs; exact rc fq h38 m6 (rc fq h100 m9 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h199 m12 (rc fq h41 m0 (rc fq h302 m15 (rc fq h435 m18 (rc fq h103 m1 (rc fq h176 m11 (rc fq h178 m10 (rc fq h200 m5 (rc fq h581 m21 (rc fq h806 m24 (rc fq h305 m7 (rc fq h785 m23 (rc fq h406 m17 (rc fq h438 m8 (rc fq h1022 m26 (rc fq h548 m20 (rc fq h584 m13 (rc fq h673 m22 (rc fq h787 m16 (rc fq h809 m14 (rc fq h906 m25 (rc fq h1024 m19 (rc fq h1235 m30 (rc fq h1712 m36 (rc fq h2330 m42 (rc fq h1238 m27 (rc fq h1321 m31 (rc fq h1948 m38 (rc fq h3135 m48 (rc fq h3672 m51 (rc fq h3019 m47 (rc fq h1715 m28 (rc fq h2482 m43 (rc fq h1950 m32 (rc fq h3338 m49 (rc fq h4130 m53 (rc fq h2231 m41 (rc fq h2333 m29 (rc fq h2484 m37 (rc fq h2600 m44 (rc fq h3558 m50 (rc fq h3890 m52 (rc fq h3021 m35 (rc fq h3138 m33 (rc fq h3340 m39 (rc fq h3560 m45 (rc fq h3675 m34 (rc fq h3892 m46 (rc fq h4132 m40 (rc fq h4277 m54 (rc fq h4810 m57 (rc fq h5413 m60 (rc fq h4813 m55 (rc fq h5961 m62 (rc fq h5227 m59 (rc fq h5416 m56 (rc fq h5657 m61 (rc fq h5963 m58 (rc fq h6111 m63 (rc fq h6865 m66 (rc fq h7690 m69 (rc fq h6868 m64 (rc fq h8379 m71 (rc fq h7430 m68 (rc fq h7693 m65 (rc fq h8008 m70 (rc fq h8381 m67 (rn fq xs _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x3 xs; exact rc fq h56 m7 (rc fq h15 m1 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h244 m13 (rc fq h314 m15 (rc fq h59 m0 (rc fq h1047 m27 (rc fq h113 m9 (rc fq h757 m23 (rc fq h363 m16 (rc fq h606 m21 (rc fq h245 m5 (rc fq h1122 m28 (rc fq h315 m6 (rc fq h365 m11 (rc fq h688 m22 (rc fq h1251 m30 (rc fq h1393 m32 (rc fq h4264 m54 (rc fq h608 m12 (rc fq h690 m17 (rc fq h759 m10 (rc fq h1736 m36 (rc fq h6098 m63 (rc fq h1920 m38 (rc fq h1050 m8 (rc fq h1124 m14 (rc fq h1201 m29 (rc fq h1253 m18 (rc fq h1333 m31 (rc fq h1395 m19 (rc fq h4467 m55 (rc fq h1548 m34 (rc fq h4646 m56 (rc fq h1738 m24 (rc fq h6383 m64 (rc fq h1922 m26 (rc fq h2034 m39 (rc fq h6627 m65 (rc fq h2234 m41 (rc fq h2355 m42 (rc fq h6892 m66 (rc fq h2602 m44 (rc fq h5906 m62 (rc fq h7156 m67 (rc fq h5438 m60 (rc fq h4837 m57 (rc fq h3333 m49 (rc fq h5027 m58 (rc fq h3717 m51 (rc fq h8331 m71 (rc fq h7715 m69 (rc fq h4267 m20 (rc fq h4469 m33 (rc fq h4648 m35 (rc fq h4839 m48 (rc fq h5029 m50 (rc fq h5239 m59 (rc fq h5440 m47 (rc fq h7454 m68 (rc fq h5908 m45 (rc fq h6101 m25 (rc fq h6385 m37 (rc fq h6629 m40 (rc fq h6894 m43 (rc fq h7158 m46 (rc fq h7456 m61 (rc fq h7717 m53 (rc fq h8020 m70 (rc fq h8333 m52 (rn fq xs _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          · show Rows fq xs x4 xs; exact rc fq h77 m8 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h278 m14 (rc fq h447 m18 (rc fq h1059 m27 (rc fq h80 m0 (rc fq h116 m9 (rc fq h994 m26 (rc fq h502 m19 (rc fq h832 m24 (rc fq h1132 m28 (rc fq h279 m5 (rc fq h1261 m30 (rc fq h1403 m32 (rc fq h7463 m68 (rc fq h448 m6 (rc fq h504 m11 (rc fq h921 m25 (rc fq h1746 m36 (rc fq h5681 m61 (rc fq h1930 m38 (rc fq h834 m12 (rc fq h923 m20 (rc fq h996 m10 (rc fq h1060 m7 (rc fq h1134 m13 (rc fq h1213 m29 (rc fq h1263 m15 (rc fq h1345 m31 (rc fq h1405 m16 (rc fq h7166 m67 (rc fq h1550 m34 (rc fq h6912 m66 (rc fq h1748 m21 (rc fq h5448 m60 (rc fq h1932 m23 (rc fq h2046 m39 (rc fq h5926 m62 (rc fq h2237 m41 (rc fq h2357 m42 (rc fq h4666 m56 (rc fq h2604 m44 (rc fq h6647 m65 (rc fq h4476 m55 (rc fq h6392 m64 (rc fq h8351 m71 (rc fq h3336 m49 (rc fq h7725 m69 (rc fq h3719 m51 (rc fq h4857 m57 (rc fq h5037 m58 (rc fq h6181 m63 (rc fq h4478 m46 (rc fq h4668 m43 (rc fq h4859 m52 (rc fq h5039 m53 (rc fq h5251 m59 (rc fq h5450 m37 (rc fq h5683 m22 (rc fq h5928 m40 (rc fq h6183 m54 (rc fq h6394 m47 (rc fq h6649 m45 (rc fq h6914 m35 (rc fq h7168 m33 (rc fq h7465 m17 (rc fq h7727 m50 (rc fq h8032 m70 (rc fq h8353 m48 (rn fq xs _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem case_5_G04 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h6 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h7 : fq.op (d 0) (d 3) = d 3) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = d 3) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h7
  have h16 := fcr fq h11
  have h17 := fcr fq h12
  have h18 := fcr fq h13
  have h19 := fcr fq h14
  let x5 := fq.op x0 x1; have h20 : fq.op x0 x1 = x5 := rfl
  have h22 := fsw fq h5 h20
  have h23 := fiv fq h20
  have h25 := fiv fq h22
  have h31 := fsp fq h20 h7 h10
  have h32 := h31.symm
  have h33 := fsp fq h22 h11 h8
  have h34 := h33.symm
  rcases fq.fischer x2 x5 with h35 | h35
  ·
    let x6 := fq.op x0 x2; have h37 : fq.op x0 x2 = x6 := rfl
    have h39 := fsw fq h6 h37
    have h40 := fiv fq h37
    have h42 := fiv fq h39
    have h49 := fcr fq h35
    have h50 := fcl fq h20 h40 h49
    have h52 := fcp fq h37 h7 h12
    have h53 := fcr fq h52
    have h55 := fsp fq h39 h13 h8
    have h56 := h55.symm
    let x7 := fq.op x0 x4; have h57 : fq.op x0 x4 = x7 := rfl
    have h59 := fsw fq h8 h57
    have h60 := fiv fq h57
    have h62 := fiv fq h59
    have h70 := h34.symm
    have h71 := fsl fq h20 h60 h70
    have h76 := fcp fq h7 h57 h14
    let x8 := fq.op x1 x2; have h78 : fq.op x1 x2 = x8 := rfl
    have h80 := fsw fq h9 h78
    have h81 := fiv fq h78
    have h83 := fiv fq h80
    have h90 := fdf fq h22 h78 h37 h50
    have h92 := fiv fq h90
    have h99 := fdb fq h20 h37 h78 h92
    have h101 := fcp fq h78 h11 h13
    have h102 := fcr fq h101
    have h104 := fcp fq h57 h99 h102
    have h106 := fsp fq h80 h12 h10
    have h107 := h106.symm
    let x9 := fq.op x1 x3; have h108 : fq.op x1 x3 = x9 := rfl
    have h110 := fsw fq h10 h108
    have h111 := fiv fq h108
    have h113 := fiv fq h110
    have h119 := fcp fq h22 h108 h7
    have h127 := fcp fq h108 h11 h14
    have h128 := fcr fq h127
    have h130 := fcp fq h108 h50 h53
    have h131 := fcr fq h130
    have h133 := fsp fq h110 h76 h71
    have h134 := h133.symm
    let x10 := fq.op x0 x9; have h135 : fq.op x0 x9 = x10 := rfl
    have h138 := fiv fq h135
    have h146 := fdf fq h20 h7 h108 h135
    have h147 := fsr fq h32 h146
    have h148 := fiv fq h147
    have h156 := fcl fq h20 h138 h119
    have h159 := fcl fq h37 h138 h131
    let x11 := fq.op x1 x7; have h166 : fq.op x1 x7 = x11 := rfl
    have h169 := fiv fq h166
    have h177 := fdf fq h22 h11 h57 h166
    have h178 := fsr fq h34 h177
    have h179 := fiv fq h178
    have h187 := fdb fq h20 h60 h166 h177
    have h190 := fcr fq h104
    have h191 := fcl fq h78 h169 h190
    let x12 := fq.op x2 x7; have h201 : fq.op x2 x7 = x12 := rfl
    have h204 := fiv fq h201
    have h212 := fdf fq h39 h13 h57 h201
    have h213 := fsr fq h56 h212
    have h214 := fiv fq h213
    have h222 := fdb fq h37 h60 h201 h212
    have h224 := fdb fq h11 h50 h213 h213
    have h238 := fcp fq h12 h201 h76
    let x13 := fq.op x2 x9; have h244 : fq.op x2 x9 = x13 := rfl
    have h247 := fiv fq h244
    have h256 := fdf fq h39 h244 h135 h159
    have h258 := fiv fq h256
    have h265 := fdb fq h37 h135 h244 h258
    have h267 := fdb fq h50 h156 h258 h258
    have h271 := fdf fq h78 h111 h244 h267
    have h272 := fsr fq h107 h271
    have h273 := fiv fq h272
    have h281 := fcp fq h13 h244 h128
    let x14 := fq.op x3 x11; have h288 : fq.op x3 x11 = x14 := rfl
    have h291 := fiv fq h288
    have h299 := fdb fq h7 h187 h288 h288
    have h301 := fdb fq h12 h191 h288 h288
    have h305 := fdf fq h110 h76 h166 h288
    have h306 := fsr fq h134 h305
    have h316 := fdf fq h60 h135 h306 h299
    have h318 := fiv fq h316
    have h325 := fdb fq h108 h169 h288 h305
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h37 m6 (rc fq h7 m3 (rc fq h57 m7 (rc fq h23 m1 (rc fq h40 m2 (rc fq h60 m4 (rc fq h99 m8 (rc fq h135 m10 (rc fq h138 m9 (rc fq h187 m11 (rc fq h222 m12 (rc fq h265 m13 (rc fq h299 m14 (rn fq xs _)))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h78 m8 (rc fq h108 m9 (rc fq h11 m4 (rc fq h25 m0 (rc fq h50 m6 (rc fq h166 m11 (rc fq h81 m2 (rc fq h111 m3 (rc fq h156 m10 (rc fq h169 m7 (rc fq h224 m12 (rc fq h267 m13 (rc fq h325 m14 (rn fq xs _)))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h39 m6 (rc fq h80 m8 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h35 m5 (rc fq h42 m0 (rc fq h201 m12 (rc fq h83 m1 (rc fq h244 m13 (rc fq h159 m10 (rc fq h191 m11 (rc fq h204 m7 (rc fq h247 m9 (rc fq h301 m14 (rn fq xs _)))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h15 m0 (rc fq h110 m9 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h147 m10 (rc fq h53 m6 (rc fq h76 m7 (rc fq h272 m13 (rc fq h113 m1 (rc fq h148 m5 (rc fq h288 m14 (rc fq h238 m12 (rc fq h273 m8 (rc fq h291 m11 (rn fq xs _)))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h59 m7 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h178 m11 (rc fq h213 m12 (rc fq h62 m0 (rc fq h102 m8 (rc fq h128 m9 (rc fq h316 m14 (rc fq h179 m5 (rc fq h214 m6 (rc fq h281 m13 (rc fq h318 m10 (rn fq xs _)))))))))))))))
  ·
    let x6 := fq.op x0 x2; have h36 : fq.op x0 x2 = x6 := rfl
    have h38 := fsw fq h6 h36
    have h39 := fiv fq h36
    have h41 := fiv fq h38
    have h48 := h35.symm
    have h49 := fsl fq h20 h39 h48
    have h50 := fcp fq h36 h7 h12
    have h51 := fcr fq h50
    have h53 := fsp fq h38 h13 h8
    have h54 := h53.symm
    let x7 := fq.op x0 x4; have h55 : fq.op x0 x4 = x7 := rfl
    have h57 := fsw fq h8 h55
    have h58 := fiv fq h55
    have h60 := fiv fq h57
    have h66 := fcp fq h20 h55 h11
    have h68 := h34.symm
    have h69 := fsl fq h20 h58 h68
    have h70 := fcp fq h36 h55 h13
    have h74 := fcp fq h7 h55 h14
    let x8 := fq.op x1 x2; have h76 : fq.op x1 x2 = x8 := rfl
    have h78 := fsw fq h9 h76
    have h79 := fiv fq h76
    have h81 := fiv fq h78
    have h88 := h35.symm
    have h89 := fsl fq h22 h79 h88
    have h90 := fcp fq h76 h11 h13
    have h91 := fcr fq h90
    have h94 := fsp fq h78 h12 h10
    have h95 := h94.symm
    have h96 := fsp fq h57 h91 h89
    let x9 := fq.op x0 x8; have h97 : fq.op x0 x8 = x9 := rfl
    have h100 := fiv fq h97
    let x10 := fq.op x1 x3; have h124 : fq.op x1 x3 = x10 := rfl
    have h126 := fsw fq h10 h124
    have h127 := fiv fq h124
    have h129 := fiv fq h126
    have h135 := fcp fq h22 h124 h7
    have h139 := fcp fq h76 h124 h12
    have h143 := fcp fq h124 h11 h14
    have h144 := fcr fq h143
    have h148 := fsp fq h126 h74 h69
    have h149 := h148.symm
    let x11 := fq.op x0 x10; have h151 : fq.op x0 x10 = x11 := rfl
    have h154 := fiv fq h151
    have h162 := fdf fq h20 h7 h124 h151
    have h163 := fsr fq h32 h162
    have h164 := fiv fq h163
    have h172 := fcl fq h20 h154 h135
    have h179 := fcp fq h97 h151 h139
    let x12 := fq.op x1 x6; have h182 : fq.op x1 x6 = x12 := rfl
    have h184 := fsw fq h49 h182
    have h185 := fiv fq h182
    have h193 := fdf fq h22 h76 h36 h182
    have h206 := fcp fq h124 h182 h51
    have h213 := fdb fq h38 h81 h97 h184
    have h215 := fiv fq h213
    let x13 := fq.op x0 x12; have h223 : fq.op x0 x12 = x13 := rfl
    have h226 := fiv fq h223
    have h234 := fdf fq h20 h39 h182 h223
    have h235 := fsr fq h35 h234
    have h236 := fiv fq h235
    have h258 := fdf fq h23 h97 h193 h223
    have h260 := fiv fq h258
    have h267 := fcp fq h151 h223 h206
    let x14 := fq.op x1 x7; have h270 : fq.op x1 x7 = x14 := rfl
    have h273 := fiv fq h270
    have h281 := fdf fq h22 h11 h55 h270
    have h282 := fsr fq h34 h281
    have h283 := fiv fq h282
    have h291 := fdb fq h20 h58 h270 h281
    have h298 := fcp fq h124 h270 h74
    have h300 := fcp fq h151 h291 h298
    have h304 := fcp fq h182 h270 h70
    have h306 := fcp fq h223 h291 h304
    let x15 := fq.op x2 x7; have h308 : fq.op x2 x7 = x15 := rfl
    have h311 := fiv fq h308
    have h319 := fdf fq h38 h13 h55 h308
    have h320 := fsr fq h54 h319
    have h321 := fiv fq h320
    have h329 := fdb fq h36 h58 h308 h319
    have h336 := fcp fq h12 h308 h74
    have h338 := fcp fq h235 h308 h66
    have h340 := fcl fq h223 h329 h338
    let x16 := fq.op x1 x15; have h345 : fq.op x1 x15 = x16 := rfl
    have h348 := fiv fq h345
    have h356 := fcp fq h22 h345 h329
    have h359 := fdf fq h76 h270 h308 h345
    have h373 := fdf fq h11 h182 h320 h345
    have h375 := fiv fq h373
    have h383 := fcl fq h182 h348 h340
    let x17 := fq.op x0 x16; have h390 : fq.op x0 x16 = x17 := rfl
    have h393 := fiv fq h390
    have h411 := fcl fq h20 h393 h356
    have h414 := fcl fq h36 h393 h383
    have h428 := fdf fq h97 h291 h359 h390
    let x18 := fq.op x2 x10; have h444 : fq.op x2 x10 = x18 := rfl
    have h447 := fiv fq h444
    have h457 := fdf fq h78 h12 h124 h444
    have h458 := fsr fq h95 h457
    have h459 := fiv fq h458
    have h467 := fdb fq h76 h127 h444 h457
    have h471 := fcp fq h13 h444 h144
    have h473 := fcp fq h235 h444 h135
    have h475 := fcl fq h258 h467 h473
    let x19 := fq.op x0 x18; have h485 : fq.op x0 x18 = x19 := rfl
    have h488 := fiv fq h485
    have h510 := fdf fq h7 h97 h458 h485
    have h512 := fiv fq h510
    have h523 := fcl fq h97 h488 h475
    let x20 := fq.op x1 x19; have h533 : fq.op x1 x19 = x20 := rfl
    have h536 := fiv fq h533
    have h544 := fdf fq h22 h467 h485 h533
    have h554 := fdb fq h20 h488 h533 h544
    have h558 := fcl fq h76 h536 h523
    let x21 := fq.op x2 x11; have h590 : fq.op x2 x11 = x21 := rfl
    have h593 := fiv fq h590
    have h601 := fdf fq h38 h444 h151 h590
    have h612 := fcp fq h78 h590 h172
    have h615 := fdf fq h12 h235 h163 h590
    have h617 := fiv fq h615
    have h626 := fcr fq h267
    have h627 := fcl fq h235 h593 h626
    have h651 := fdf fq h126 h510 h258 h615
    let x22 := fq.op x0 x21; have h662 : fq.op x0 x21 = x22 := rfl
    have h665 := fiv fq h662
    have h674 := fcl fq h20 h665 h627
    have h687 := fdf fq h7 h226 h615 h662
    have h689 := fiv fq h687
    have h699 := fdf fq h39 h485 h601 h662
    have h701 := fiv fq h699
    let x23 := fq.op x1 x21; have h738 : fq.op x1 x21 = x23 := rfl
    have h741 := fiv fq h738
    have h750 := fdf fq h22 h738 h662 h674
    have h752 := fiv fq h750
    have h759 := fdb fq h20 h662 h738 h752
    have h781 := fcl fq h76 h741 h612
    have h809 := fdf fq h127 h533 h651 h738
    have h811 := fiv fq h809
    let x24 := fq.op x2 x14; have h823 : fq.op x2 x14 = x24 := rfl
    have h826 := fiv fq h823
    have h834 := fcp fq h38 h823 h291
    have h837 := fdf fq h78 h308 h270 h823
    have h849 := fdf fq h13 h235 h282 h823
    have h851 := fiv fq h849
    have h859 := fcl fq h235 h826 h306
    have h864 := fdf fq h213 h823 h428 h414
    have h866 := fiv fq h864
    have h879 := fcp fq h590 h823 h300
    have h892 := fdf fq h57 h373 h223 h849
    let x25 := fq.op x0 x24; have h901 : fq.op x0 x24 = x25 := rfl
    have h904 := fiv fq h901
    have h913 := fcl fq h20 h904 h859
    have h925 := fcl fq h36 h904 h834
    have h939 := fdf fq h58 h390 h892 h901
    have h941 := fiv fq h939
    have h962 := fdf fq h223 h393 h866 h901
    have h977 := fcp fq h662 h901 h879
    let x26 := fq.op x1 x24; have h981 : fq.op x1 x24 = x26 := rfl
    have h984 := fiv fq h981
    have h993 := fdf fq h22 h981 h901 h913
    have h995 := fiv fq h993
    have h1002 := fdb fq h20 h901 h981 h995
    have h1004 := fdf fq h76 h273 h823 h981
    have h1005 := fsr fq h96 h1004
    have h1015 := fdf fq h58 h97 h1005 h1002
    have h1017 := fiv fq h1015
    have h1043 := fdf fq h79 h345 h837 h981
    have h1045 := fiv fq h1043
    let x27 := fq.op x3 x14; have h1070 : fq.op x3 x14 = x27 := rfl
    have h1073 := fiv fq h1070
    have h1081 := fdb fq h7 h291 h1070 h1070
    have h1083 := fdf fq h126 h74 h270 h1070
    have h1084 := fsr fq h149 h1083
    have h1094 := fdf fq h58 h151 h1084 h1081
    have h1096 := fiv fq h1094
    have h1103 := fdb fq h124 h273 h1070 h1083
    have h1105 := fcp fq h20 h1081 h1103
    have h1116 := fcp fq h687 h1070 h304
    have h1118 := fcl fq h662 h1081 h1116
    have h1126 := fcp fq h1015 h1094 h179
    have h1128 := fcl fq h981 h1103 h1126
    let x28 := fq.op x2 x27; have h1132 : fq.op x2 x27 = x28 := rfl
    have h1135 := fiv fq h1132
    have h1143 := fcp fq h38 h1132 h1081
    have h1146 := fcp fq h78 h1132 h1103
    have h1149 := fdf fq h12 h823 h1070 h1132
    have h1151 := fiv fq h1149
    have h1159 := fdf fq h13 h590 h1094 h1132
    have h1161 := fiv fq h1159
    have h1169 := fcp fq h235 h1132 h1105
    have h1186 := fcl fq h590 h1135 h1118
    have h1188 := fcl fq h823 h1135 h1128
    have h1191 := fcl fq h1043 h1135 h1126
    let x29 := fq.op x0 x28; have h1202 : fq.op x0 x28 = x29 := rfl
    have h1205 := fiv fq h1202
    have h1225 := fcl fq h36 h1205 h1143
    have h1227 := fdf fq h7 h901 h1149 h1202
    have h1229 := fiv fq h1227
    have h1252 := fcl fq h151 h1205 h1186
    have h1255 := fcl fq h223 h1205 h1169
    have h1257 := fcp fq h291 h1202 h1188
    let x30 := fq.op x1 x28; have h1281 : fq.op x1 x28 = x30 := rfl
    have h1284 := fiv fq h1281
    have h1304 := fcl fq h76 h1284 h1146
    have h1317 := fdf fq h11 h738 h1159 h1281
    have h1319 := fiv fq h1317
    have h1331 := fcl fq h270 h1284 h1188
    let x31 := fq.op x0 x30; have h1361 : fq.op x0 x30 = x31 := rfl
    have h1364 := fiv fq h1361
    have h1397 := fcl fq h55 h1364 h1331
    let x32 := fq.op x1 x29; have h1450 : fq.op x1 x29 = x32 := rfl
    have h1453 := fiv fq h1450
    have h1461 := fdf fq h22 h1281 h1202 h1450
    have h1485 := fcl fq h124 h1453 h1252
    have h1498 := fcl fq h182 h1453 h1255
    have h1510 := fcl fq h270 h1453 h1257
    let x33 := fq.op x0 x32; have h1548 : fq.op x0 x32 = x33 := rfl
    have h1551 := fiv fq h1548
    have h1571 := fcl fq h36 h1551 h1498
    have h1573 := fcp fq h7 h1548 h1485
    have h1576 := fcl fq h55 h1551 h1510
    have h1578 := fdf fq h23 h1361 h1461 h1548
    have h1580 := fiv fq h1578
    let x34 := fq.op x2 x31; have h1655 : fq.op x2 x31 = x34 := rfl
    have h1658 := fiv fq h1655
    have h1666 := fdf fq h38 h1304 h1361 h1655
    have h1676 := fdb fq h36 h1364 h1655 h1666
    have h1680 := fdf fq h78 h1655 h1578 h1571
    have h1682 := fiv fq h1680
    have h1698 := fdb fq h76 h1578 h1655 h1682
    have h1725 := fcp fq h13 h1655 h1397
    let x35 := fq.op x2 x32; have h1771 : fq.op x2 x32 = x35 := rfl
    have h1774 := fiv fq h1771
    have h1783 := fdf fq h38 h1771 h1548 h1571
    have h1785 := fiv fq h1783
    have h1792 := fdb fq h36 h1548 h1771 h1785
    have h1794 := fdf fq h78 h1225 h1450 h1771
    have h1814 := fdb fq h76 h1453 h1771 h1794
    have h1838 := fcp fq h12 h1771 h1485
    let x36 := fq.op x3 x16; have h1896 : fq.op x3 x16 = x36 := rfl
    have h1899 := fiv fq h1896
    have h1908 := fdf fq h126 h336 h345 h1896
    have h1918 := fdb fq h124 h348 h1896 h1908
    have h1923 := fdf fq h14 h687 h373 h1896
    have h1925 := fiv fq h1923
    have h1933 := fcp fq h163 h1896 h356
    have h1935 := fcp fq h51 h1896 h383
    have h1941 := fdf fq h74 h1896 h892 h1149
    have h1943 := fiv fq h1941
    have h1959 := fdf fq h458 h1070 h359 h1896
    have h1978 := fdf fq h615 h1896 h962 h1227
    have h1980 := fiv fq h1978
    have h1996 := fcp fq h1896 h1151 h1191
    have h1997 := fcr fq h1996
    have h2020 := fcr fq h977
    have h2021 := fcl fq h939 h1925 h2020
    let x37 := fq.op x0 x36; have h2023 : fq.op x0 x36 = x37 := rfl
    have h2026 := fiv fq h2023
    have h2038 := fcl fq h36 h2026 h1935
    have h2040 := fdf fq h7 h390 h1896 h2023
    have h2042 := fiv fq h2040
    have h2061 := fdf fq h58 h1202 h1943 h2023
    have h2063 := fiv fq h2061
    have h2082 := fcl fq h151 h2026 h1933
    have h2097 := fcl fq h390 h2026 h2021
    have h2113 := fdf fq h662 h1205 h1980 h2023
    let x38 := fq.op x1 x37; have h2153 : fq.op x1 x37 = x38 := rfl
    have h2156 := fiv fq h2153
    have h2164 := fdf fq h22 h1918 h2023 h2153
    have h2174 := fdb fq h20 h2026 h2153 h2164
    have h2202 := fcl fq h124 h2156 h2082
    have h2204 := fdf fq h11 h1450 h2061 h2153
    have h2206 := fiv fq h2204
    have h2236 := fcl fq h345 h2156 h2097
    have h2254 := fdf fq h674 h1281 h2113 h2153
    have h2263 := fdf fq h665 h1361 h2254 h2174
    let x39 := fq.op x2 x36; have h2292 : fq.op x2 x36 = x39 := rfl
    have h2295 := fiv fq h2292
    have h2304 := fdf fq h38 h2292 h2023 h2038
    have h2306 := fiv fq h2304
    have h2313 := fdb fq h36 h2023 h2292 h2306
    have h2315 := fcp fq h78 h2292 h1918
    have h2321 := fdf fq h12 h1043 h1896 h2292
    have h2323 := fiv fq h2321
    have h2331 := fdf fq h13 h701 h1923 h2292
    have h2333 := fiv fq h2331
    have h2389 := fcl fq h823 h2295 h1997
    have h2395 := fdf fq h447 h1132 h1959 h2292
    let x40 := fq.op x1 x39; have h2433 : fq.op x1 x39 = x40 := rfl
    have h2436 := fiv fq h2433
    have h2444 := fcp fq h22 h2433 h2313
    have h2457 := fcl fq h76 h2436 h2315
    have h2470 := fdf fq h11 h533 h2331 h2433
    have h2472 := fiv fq h2470
    have h2501 := fcl fq h270 h2436 h2389
    have h2506 := fdf fq h127 h1281 h2395 h2433
    have h2508 := fiv fq h2506
    let x41 := fq.op x0 x40; have h2582 : fq.op x0 x40 = x41 := rfl
    have h2585 := fiv fq h2582
    have h2603 := fcl fq h20 h2585 h2444
    have h2608 := fdf fq h7 h1361 h2506 h2582
    have h2610 := fiv fq h2608
    have h2628 := fcl fq h55 h2585 h2501
    let x42 := fq.op x2 x38; have h2740 : fq.op x2 x38 = x42 := rfl
    have h2743 := fiv fq h2740
    have h2751 := fcp fq h38 h2740 h2174
    have h2754 := fdf fq h78 h2038 h2153 h2740
    have h2764 := fdb fq h76 h2156 h2740 h2754
    have h2769 := fcp fq h12 h2740 h2202
    have h2773 := fdf fq h13 h1771 h2204 h2740
    have h2775 := fiv fq h2773
    have h2783 := fdf fq h235 h2292 h2164 h2740
    have h2794 := fdf fq h260 h2433 h2783 h2764
    have h2823 := fcl fq h308 h2743 h2236
    have h2880 := fdf fq h593 h1655 h2263 h2740
    let x43 := fq.op x0 x42; have h2908 : fq.op x0 x42 = x43 := rfl
    have h2911 := fiv fq h2908
    have h2932 := fcl fq h36 h2911 h2751
    have h2934 := fcp fq h7 h2908 h2769
    have h2946 := fcl fq h55 h2911 h2823
    have h2959 := fdf fq h100 h2582 h2794 h2908
    have h2971 := fdf fq h154 h1676 h2880 h2908
    let x44 := fq.op x1 x43; have h3084 : fq.op x1 x43 = x44 := rfl
    have h3087 := fiv fq h3084
    have h3095 := fdf fq h22 h2764 h2908 h3084
    have h3105 := fdb fq h20 h2911 h3084 h3095
    have h3118 := fcp fq h11 h3084 h2946
    have h3152 := fdf fq h79 h2603 h2959 h3084
    have h3154 := fiv fq h3152
    have h3170 := fdf fq h127 h1698 h2971 h3084
    have h3172 := fiv fq h3170
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h36 m6 (rc fq h7 m3 (rc fq h55 m7 (rc fq h23 m1 (rc fq h39 m2 (rc fq h58 m4 (rc fq h97 m9 (rc fq h100 m8 (rc fq h151 m11 (rc fq h154 m10 (rc fq h223 m13 (rc fq h226 m12 (rc fq h291 m14 (rc fq h329 m15 (rc fq h390 m17 (rc fq h393 m16 (rc fq h485 m19 (rc fq h488 m18 (rc fq h554 m20 (rc fq h662 m22 (rc fq h665 m21 (rc fq h759 m23 (rc fq h901 m25 (rc fq h904 m24 (rc fq h1002 m26 (rc fq h1081 m27 (rc fq h1202 m29 (rc fq h1205 m28 (rc fq h1361 m31 (rc fq h1364 m30 (rc fq h1548 m33 (rc fq h1551 m32 (rc fq h1676 m34 (rc fq h1792 m35 (rc fq h2023 m37 (rc fq h2026 m36 (rc fq h2174 m38 (rc fq h2313 m39 (rc fq h2582 m41 (rc fq h2585 m40 (rc fq h2908 m43 (rc fq h2911 m42 (rc fq h3105 m44 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h76 m8 (rc fq h124 m10 (rc fq h11 m4 (rc fq h25 m0 (rc fq h182 m12 (rc fq h270 m14 (rc fq h79 m2 (rc fq h258 m13 (rc fq h127 m3 (rc fq h172 m11 (rc fq h185 m6 (rc fq h260 m9 (rc fq h273 m7 (rc fq h345 m16 (rc fq h348 m15 (rc fq h411 m17 (rc fq h467 m18 (rc fq h533 m20 (rc fq h536 m19 (rc fq h738 m23 (rc fq h674 m22 (rc fq h741 m21 (rc fq h981 m26 (rc fq h913 m25 (rc fq h984 m24 (rc fq h1103 m27 (rc fq h1281 m30 (rc fq h1450 m32 (rc fq h1284 m28 (rc fq h1578 m33 (rc fq h1453 m29 (rc fq h1580 m31 (rc fq h1698 m34 (rc fq h1814 m35 (rc fq h1918 m36 (rc fq h2153 m38 (rc fq h2156 m37 (rc fq h2433 m40 (rc fq h2436 m39 (rc fq h2603 m41 (rc fq h2764 m42 (rc fq h3084 m44 (rc fq h3087 m43 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h38 m6 (rc fq h78 m8 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h235 m13 (rc fq h41 m0 (rc fq h308 m15 (rc fq h81 m1 (rc fq h213 m12 (rc fq h444 m18 (rc fq h590 m21 (rc fq h215 m9 (rc fq h236 m5 (rc fq h823 m24 (rc fq h311 m7 (rc fq h1043 m26 (rc fq h414 m17 (rc fq h447 m10 (rc fq h699 m22 (rc fq h558 m20 (rc fq h593 m11 (rc fq h701 m19 (rc fq h781 m23 (rc fq h826 m14 (rc fq h925 m25 (rc fq h1045 m16 (rc fq h1132 m28 (rc fq h1135 m27 (rc fq h1225 m29 (rc fq h1304 m30 (rc fq h1655 m34 (rc fq h1771 m35 (rc fq h1571 m33 (rc fq h1658 m31 (rc fq h1774 m32 (rc fq h2292 m39 (rc fq h2038 m37 (rc fq h2740 m42 (rc fq h2295 m36 (rc fq h2457 m40 (rc fq h3152 m44 (rc fq h2743 m38 (rc fq h2932 m43 (rc fq h3154 m41 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h15 m0 (rc fq h126 m10 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h163 m11 (rc fq h51 m6 (rc fq h74 m7 (rc fq h458 m18 (rc fq h510 m19 (rc fq h129 m1 (rc fq h164 m5 (rc fq h687 m22 (rc fq h615 m21 (rc fq h1070 m27 (rc fq h336 m15 (rc fq h1896 m36 (rc fq h2040 m37 (rc fq h459 m8 (rc fq h512 m9 (rc fq h809 m23 (rc fq h617 m13 (rc fq h689 m12 (rc fq h811 m20 (rc fq h1149 m28 (rc fq h1227 m29 (rc fq h2321 m39 (rc fq h1073 m14 (rc fq h1151 m24 (rc fq h1229 m25 (rc fq h2506 m40 (rc fq h2608 m41 (rc fq h1485 m32 (rc fq h1573 m33 (rc fq h3170 m44 (rc fq h1838 m35 (rc fq h1899 m16 (rc fq h2042 m17 (rc fq h2202 m38 (rc fq h2323 m26 (rc fq h2508 m30 (rc fq h2610 m31 (rc fq h2769 m42 (rc fq h2934 m43 (rc fq h3172 m34 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h57 m7 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h282 m14 (rc fq h320 m15 (rc fq h60 m0 (rc fq h91 m8 (rc fq h1015 m26 (rc fq h144 m10 (rc fq h1094 m27 (rc fq h373 m16 (rc fq h849 m24 (rc fq h283 m5 (rc fq h321 m6 (rc fq h375 m12 (rc fq h939 m25 (rc fq h471 m18 (rc fq h2331 m39 (rc fq h2470 m40 (rc fq h1159 m28 (rc fq h1923 m36 (rc fq h1317 m30 (rc fq h851 m13 (rc fq h941 m17 (rc fq h1017 m9 (rc fq h1096 m11 (rc fq h1161 m21 (rc fq h2061 m37 (rc fq h1319 m23 (rc fq h1397 m31 (rc fq h2204 m38 (rc fq h1576 m33 (rc fq h1725 m34 (rc fq h2773 m42 (rc fq h1925 m22 (rc fq h2063 m29 (rc fq h2206 m32 (rc fq h2333 m19 (rc fq h2472 m20 (rc fq h2628 m41 (rc fq h2775 m35 (rc fq h2946 m43 (rc fq h3118 m44 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))

private theorem case_5_G05 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = d 1) (h6 : fq.op (d 0) (d 2) = fq.op (d 2) (d 0)) (h7 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = d 3) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h5
  have h16 := fcr fq h11
  have h17 := fcr fq h12
  have h18 := fcr fq h13
  have h19 := fcr fq h14
  let x5 := fq.op x0 x2; have h20 : fq.op x0 x2 = x5 := rfl
  have h22 := fsw fq h6 h20
  have h23 := fiv fq h20
  have h25 := fiv fq h22
  have h31 := fsp fq h5 h20 h9
  have h32 := fsp fq h22 h12 h7
  have h33 := h32.symm
  have h34 := fsp fq h22 h13 h8
  have h35 := h34.symm
  let x6 := fq.op x0 x3; have h36 : fq.op x0 x3 = x6 := rfl
  have h38 := fsw fq h7 h36
  have h39 := fiv fq h36
  have h41 := fiv fq h38
  have h47 := fsp fq h5 h36 h10
  have h48 := fcp fq h20 h36 h12
  have h50 := h33.symm
  have h51 := fsl fq h20 h39 h50
  have h52 := fsp fq h38 h14 h8
  have h53 := h52.symm
  let x7 := fq.op x0 x4; have h54 : fq.op x0 x4 = x7 := rfl
  have h56 := fsw fq h8 h54
  have h57 := fiv fq h54
  have h59 := fiv fq h56
  have h65 := fcp fq h5 h54 h11
  have h67 := fcp fq h20 h54 h13
  have h69 := h35.symm
  have h70 := fsl fq h20 h57 h69
  have h73 := h53.symm
  have h74 := fsl fq h36 h57 h73
  let x8 := fq.op x1 x2; have h75 : fq.op x1 x2 = x8 := rfl
  have h77 := fsw fq h9 h75
  have h78 := fiv fq h75
  have h80 := fiv fq h77
  have h87 := fcp fq h75 h11 h13
  have h88 := fcr fq h87
  have h90 := fsp fq h75 h65 h70
  have h91 := h90.symm
  have h92 := fcp fq h22 h77 h5
  have h94 := fsp fq h77 h12 h10
  have h95 := h94.symm
  rcases fq.fischer x6 x8 with h96 | h96
  ·
    let x9 := fq.op x0 x8; have h98 : fq.op x0 x8 = x9 := rfl
    have h101 := fiv fq h98
    have h109 := fdf fq h5 h20 h75 h98
    have h111 := fiv fq h109
    have h119 := fcl fq h20 h101 h92
    have h122 := fcl fq h36 h101 h96
    have h124 := fcp fq h54 h98 h88
    let x10 := fq.op x1 x3; have h127 : fq.op x1 x3 = x10 := rfl
    have h129 := fsw fq h10 h127
    have h130 := fiv fq h127
    have h132 := fiv fq h129
    have h143 := fcp fq h127 h11 h14
    have h144 := fcr fq h143
    have h148 := fsp fq h127 h65 h74
    have h149 := h148.symm
    have h150 := fcp fq h127 h111 h122
    have h151 := fcr fq h150
    have h153 := fcp fq h38 h129 h5
    let x11 := fq.op x0 x10; have h155 : fq.op x0 x10 = x11 := rfl
    have h158 := fiv fq h155
    have h166 := fdf fq h5 h36 h127 h155
    have h168 := fiv fq h166
    have h177 := fcl fq h20 h158 h151
    have h179 := fcl fq h36 h158 h153
    have h181 := fcp fq h54 h155 h144
    let x12 := fq.op x2 x6; have h187 : fq.op x2 x6 = x12 := rfl
    have h190 := fiv fq h187
    have h198 := fdf fq h22 h12 h36 h187
    have h199 := fsr fq h33 h198
    have h200 := fiv fq h199
    have h208 := fdb fq h20 h39 h187 h198
    have h212 := fdf fq h77 h187 h166 h177
    have h214 := fiv fq h212
    have h230 := fdb fq h75 h166 h187 h214
    let x13 := fq.op x2 x7; have h234 : fq.op x2 x7 = x13 := rfl
    have h237 := fiv fq h234
    have h245 := fdf fq h22 h13 h54 h234
    have h246 := fsr fq h35 h245
    have h247 := fiv fq h246
    have h255 := fdb fq h20 h57 h234 h245
    have h257 := fcp fq h77 h234 h65
    have h267 := fcp fq h234 h177 h181
    have h268 := fcr fq h267
    have h270 := fcl fq h155 h255 h268
    let x14 := fq.op x1 x13; have h272 : fq.op x1 x13 = x14 := rfl
    have h275 := fiv fq h272
    have h283 := fdb fq h5 h255 h272 h272
    have h285 := fdf fq h75 h65 h234 h272
    have h286 := fsr fq h91 h285
    have h296 := fdf fq h57 h98 h286 h283
    have h298 := fiv fq h296
    have h305 := fcl fq h75 h275 h257
    have h311 := fcl fq h127 h275 h270
    let x15 := fq.op x2 x10; have h317 : fq.op x2 x10 = x15 := rfl
    have h320 := fiv fq h317
    have h329 := fdf fq h22 h317 h155 h177
    have h331 := fiv fq h329
    have h338 := fdb fq h20 h155 h317 h331
    have h340 := fdf fq h77 h12 h127 h317
    have h341 := fsr fq h95 h340
    have h342 := fiv fq h341
    have h360 := fdb fq h75 h130 h317 h340
    have h362 := fcp fq h13 h317 h144
    let x16 := fq.op x3 x7; have h370 : fq.op x3 x7 = x16 := rfl
    have h373 := fiv fq h370
    have h381 := fdf fq h38 h14 h54 h370
    have h382 := fsr fq h53 h381
    have h383 := fiv fq h382
    have h391 := fdb fq h36 h57 h370 h381
    have h393 := fcp fq h129 h370 h65
    have h401 := fcp fq h199 h370 h67
    have h412 := fcp fq h370 h122 h124
    have h413 := fcr fq h412
    have h415 := fcl fq h98 h391 h413
    have h417 := fcp fq h246 h382 h48
    let x17 := fq.op x1 x16; have h419 : fq.op x1 x16 = x17 := rfl
    have h422 := fiv fq h419
    have h430 := fdb fq h5 h391 h419 h419
    have h434 := fcl fq h75 h422 h415
    have h438 := fdf fq h127 h65 h370 h419
    have h439 := fsr fq h149 h438
    have h449 := fdf fq h57 h155 h439 h430
    have h451 := fiv fq h449
    have h458 := fcl fq h127 h422 h393
    let x18 := fq.op x2 x16; have h476 : fq.op x2 x16 = x18 := rfl
    have h479 := fiv fq h476
    have h487 := fcp fq h22 h476 h391
    have h491 := fdf fq h77 h476 h419 h434
    have h493 := fiv fq h491
    have h500 := fdb fq h75 h419 h476 h493
    have h504 := fdf fq h12 h234 h370 h476
    have h506 := fiv fq h504
    have h524 := fdf fq h13 h187 h382 h476
    have h526 := fiv fq h524
    have h534 := fcl fq h187 h479 h401
    have h538 := fcl fq h234 h479 h417
    let x19 := fq.op x0 x18; have h542 : fq.op x0 x18 = x19 := rfl
    have h545 := fiv fq h542
    have h553 := fcp fq h5 h542 h500
    have h565 := fcl fq h20 h545 h487
    have h577 := fcl fq h36 h545 h534
    have h589 := fcl fq h54 h545 h538
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h5 m1 (rc fq h20 m5 (rc fq h36 m6 (rc fq h54 m7 (rc fq h23 m2 (rc fq h39 m3 (rc fq h57 m4 (rc fq h98 m9 (rc fq h101 m8 (rc fq h155 m11 (rc fq h158 m10 (rc fq h208 m12 (rc fq h255 m13 (rc fq h283 m14 (rc fq h338 m15 (rc fq h391 m16 (rc fq h430 m17 (rc fq h542 m19 (rc fq h545 m18 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h15 m0 (rc fq h1 m1 (rc fq h75 m8 (rc fq h127 m10 (rc fq h11 m4 (rc fq h109 m9 (rc fq h166 m11 (rc fq h65 m7 (rc fq h78 m2 (rc fq h111 m5 (rc fq h130 m3 (rc fq h168 m6 (rc fq h230 m12 (rc fq h272 m14 (rc fq h275 m13 (rc fq h360 m15 (rc fq h419 m17 (rc fq h422 m16 (rc fq h500 m18 (rc fq h553 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h22 m5 (rc fq h77 m8 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h25 m0 (rc fq h187 m12 (rc fq h234 m13 (rc fq h80 m1 (rc fq h119 m9 (rc fq h317 m15 (rc fq h177 m11 (rc fq h190 m6 (rc fq h237 m7 (rc fq h305 m14 (rc fq h320 m10 (rc fq h476 m18 (rc fq h434 m17 (rc fq h479 m16 (rc fq h565 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h38 m6 (rc fq h129 m10 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h199 m12 (rc fq h41 m0 (rc fq h370 m16 (rc fq h341 m15 (rc fq h122 m9 (rc fq h132 m1 (rc fq h179 m11 (rc fq h200 m5 (rc fq h504 m18 (rc fq h311 m14 (rc fq h342 m8 (rc fq h373 m7 (rc fq h458 m17 (rc fq h506 m13 (rc fq h577 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h56 m7 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h246 m13 (rc fq h382 m16 (rc fq h59 m0 (rc fq h88 m8 (rc fq h296 m14 (rc fq h144 m10 (rc fq h449 m17 (rc fq h524 m18 (rc fq h247 m5 (rc fq h298 m9 (rc fq h362 m15 (rc fq h383 m6 (rc fq h451 m11 (rc fq h526 m12 (rc fq h589 m19 (rn fq xs _))))))))))))))))))))
  ·
    let x9 := fq.op x0 x8; have h97 : fq.op x0 x8 = x9 := rfl
    have h100 := fiv fq h97
    have h108 := fdf fq h5 h20 h75 h97
    have h110 := fiv fq h108
    have h118 := fcl fq h20 h100 h92
    have h121 := fsl fq h36 h100 h96
    have h122 := fcp fq h54 h97 h88
    let x10 := fq.op x1 x3; have h125 : fq.op x1 x3 = x10 := rfl
    have h127 := fsw fq h10 h125
    have h128 := fiv fq h125
    have h130 := fiv fq h127
    have h137 := fcp fq h75 h125 h12
    have h141 := fcp fq h125 h11 h14
    have h142 := fcr fq h141
    have h146 := fsp fq h125 h65 h74
    have h147 := h146.symm
    have h148 := fsp fq h125 h110 h121
    have h149 := h148.symm
    have h150 := fcp fq h38 h127 h5
    let x11 := fq.op x0 x10; have h152 : fq.op x0 x10 = x11 := rfl
    have h155 := fiv fq h152
    have h163 := fdf fq h5 h36 h125 h152
    have h164 := fsw fq h47 h163
    have h165 := fiv fq h163
    have h174 := fsl fq h20 h155 h149
    have h175 := fcl fq h36 h155 h150
    have h177 := fcp fq h54 h152 h142
    have h180 := fcp fq h97 h152 h137
    let x12 := fq.op x2 x6; have h183 : fq.op x2 x6 = x12 := rfl
    have h185 := fsw fq h51 h183
    have h186 := fiv fq h183
    have h188 := fiv fq h185
    have h194 := fdf fq h22 h12 h36 h183
    have h195 := fsr fq h33 h194
    have h196 := fiv fq h195
    have h204 := fdb fq h20 h39 h183 h194
    have h212 := fsp fq h127 h195 h31
    let x13 := fq.op x1 x12; have h214 : fq.op x1 x12 = x13 := rfl
    have h217 := fiv fq h214
    have h225 := fdb fq h5 h204 h214 h214
    have h227 := fdf fq h75 h163 h183 h214
    have h237 := fdf fq h97 h155 h227 h225
    let x14 := fq.op x2 x7; have h253 : fq.op x2 x7 = x14 := rfl
    have h256 := fiv fq h253
    have h264 := fdf fq h22 h13 h54 h253
    have h265 := fsr fq h35 h264
    have h266 := fiv fq h265
    have h274 := fdb fq h20 h57 h253 h264
    have h276 := fcp fq h77 h253 h65
    let x15 := fq.op x1 x14; have h290 : fq.op x1 x14 = x15 := rfl
    have h293 := fiv fq h290
    have h301 := fdb fq h5 h274 h290 h290
    have h303 := fdf fq h75 h65 h253 h290
    have h304 := fsr fq h91 h303
    have h314 := fdf fq h57 h97 h304 h301
    have h316 := fiv fq h314
    have h323 := fcl fq h75 h293 h276
    let x16 := fq.op x2 x10; have h334 : fq.op x2 x10 = x16 := rfl
    have h337 := fiv fq h334
    have h347 := fdf fq h77 h12 h125 h334
    have h348 := fsr fq h95 h347
    have h349 := fiv fq h348
    have h357 := fdb fq h75 h128 h334 h347
    have h360 := fcp fq h13 h334 h142
    have h366 := h212.symm
    have h367 := fsl fq h183 h337 h366
    have h368 := fsp fq h163 h357 h367
    let x17 := fq.op x0 x16; have h373 : fq.op x0 x16 = x17 := rfl
    have h376 := fiv fq h373
    have h384 := fcp fq h5 h373 h357
    have h397 := fdf fq h36 h97 h348 h373
    have h412 := fsl fq h152 h376 h368
    let x18 := fq.op x2 x11; have h419 : fq.op x2 x11 = x18 := rfl
    have h421 := fsw fq h174 h419
    have h422 := fiv fq h419
    have h430 := fdf fq h22 h334 h152 h419
    have h441 := fdf fq h77 h183 h163 h419
    have h452 := fcp fq h12 h419 h175
    have h457 := fcp fq h253 h419 h177
    have h461 := fcp fq h118 h419 h180
    have h468 := fdb fq h164 h188 h214 h421
    have h477 := fdf fq h397 h150 h237 h468
    have h478 := fsr fq h412 h477
    let x19 := fq.op x0 x18; have h484 : fq.op x0 x18 = x19 := rfl
    have h487 := fiv fq h484
    have h512 := fdf fq h23 h373 h430 h484
    have h514 := fiv fq h512
    have h521 := fdf fq h39 h225 h468 h484
    have h523 := fiv fq h521
    let x20 := fq.op x1 x18; have h555 : fq.op x1 x18 = x20 := rfl
    have h558 := fiv fq h555
    have h567 := fdf fq h75 h165 h419 h555
    have h568 := fsr fq h96 h567
    have h592 := fcl fq h108 h558 h461
    have h605 := fdf fq h78 h214 h441 h555
    have h607 := fiv fq h605
    have h614 := fdf fq h128 h384 h478 h555
    have h616 := fiv fq h614
    have h623 := fcp fq h290 h555 h457
    let x21 := fq.op x0 x20; have h629 : fq.op x0 x20 = x21 := rfl
    have h632 := fiv fq h629
    have h640 := fdf fq h5 h484 h555 h629
    have h642 := fiv fq h640
    have h660 := fcl fq h20 h632 h592
    have h675 := fdf fq h39 h97 h568 h629
    have h677 := fiv fq h675
    have h707 := fcp fq h301 h629 h623
    let x22 := fq.op x3 x7; have h711 : fq.op x3 x7 = x22 := rfl
    have h714 := fiv fq h711
    have h722 := fdf fq h38 h14 h54 h711
    have h723 := fsr fq h53 h722
    have h724 := fiv fq h723
    have h732 := fdb fq h36 h57 h711 h722
    have h734 := fcp fq h127 h711 h65
    have h742 := fcp fq h195 h711 h67
    have h747 := fcp fq h711 h675 h122
    have h748 := fcr fq h747
    have h750 := fcl fq h629 h732 h748
    have h760 := fcp fq h265 h723 h48
    let x23 := fq.op x1 x22; have h764 : fq.op x1 x22 = x23 := rfl
    have h767 := fiv fq h764
    have h775 := fdb fq h5 h732 h764 h764
    have h781 := fdf fq h125 h65 h711 h764
    have h782 := fsr fq h147 h781
    have h792 := fdf fq h57 h152 h782 h775
    have h794 := fiv fq h792
    have h801 := fcl fq h125 h767 h734
    have h815 := fcl fq h555 h767 h750
    let x24 := fq.op x2 x22; have h819 : fq.op x2 x22 = x24 := rfl
    have h822 := fiv fq h819
    have h830 := fcp fq h22 h819 h732
    have h835 := fdf fq h12 h253 h711 h819
    have h837 := fiv fq h835
    have h845 := fdf fq h13 h183 h723 h819
    have h847 := fiv fq h845
    have h855 := fcl fq h183 h822 h742
    have h857 := fcl fq h253 h822 h760
    have h867 := fcl fq h605 h822 h750
    let x25 := fq.op x0 x24; have h876 : fq.op x0 x24 = x25 := rfl
    have h879 := fiv fq h876
    have h898 := fcl fq h20 h879 h830
    have h910 := fcl fq h36 h879 h855
    have h922 := fcl fq h54 h879 h857
    let x26 := fq.op x1 x24; have h941 : fq.op x1 x24 = x26 := rfl
    have h944 := fiv fq h941
    have h975 := fdf fq h11 h214 h845 h941
    have h977 := fiv fq h975
    have h985 := fcp fq h108 h941 h830
    have h991 := fcp fq h65 h941 h857
    have h993 := fcl fq h214 h944 h867
    let x27 := fq.op x0 x26; have h1009 : fq.op x0 x26 = x27 := rfl
    have h1012 := fiv fq h1009
    have h1020 := fdf fq h5 h876 h941 h1009
    have h1022 := fiv fq h1020
    have h1044 := fcl fq h54 h1012 h991
    have h1056 := fcl fq h97 h1012 h985
    have h1070 := fcp fq h204 h1009 h993
    let x28 := fq.op x2 x23; have h1085 : fq.op x2 x23 = x28 := rfl
    have h1088 := fiv fq h1085
    have h1096 := fcp fq h22 h1085 h775
    have h1099 := fdf fq h77 h819 h764 h1085
    have h1110 := fcp fq h12 h1085 h801
    have h1112 := fdf fq h13 h419 h792 h1085
    have h1114 := fiv fq h1112
    have h1138 := fcl fq h419 h1088 h815
    let x29 := fq.op x0 x28; have h1165 : fq.op x0 x28 = x29 := rfl
    have h1168 := fiv fq h1165
    have h1187 := fcl fq h20 h1168 h1096
    let x30 := fq.op x1 x28; have h1251 : fq.op x1 x28 = x30 := rfl
    have h1254 := fiv fq h1251
    have h1277 := fdf fq h11 h555 h1112 h1251
    have h1279 := fiv fq h1277
    have h1291 := fcl fq h163 h1254 h1138
    have h1294 := fdf fq h78 h941 h1099 h1251
    have h1296 := fiv fq h1294
    let x31 := fq.op x0 x30; have h1340 : fq.op x0 x30 = x31 := rfl
    have h1343 := fiv fq h1340
    have h1351 := fdf fq h5 h1165 h1251 h1340
    have h1353 := fiv fq h1351
    have h1373 := fcl fq h36 h1343 h1291
    let x32 := fq.op x2 x27; have h1437 : fq.op x2 x27 = x32 := rfl
    have h1440 := fiv fq h1437
    have h1448 := fdf fq h22 h1294 h1009 h1437
    have h1459 := fdf fq h77 h898 h1020 h1437
    have h1469 := fdb fq h75 h1022 h1437 h1459
    have h1483 := fcp fq h13 h1437 h1044
    have h1487 := fcl fq h183 h1440 h1070
    let x33 := fq.op x0 x32; have h1543 : fq.op x0 x32 = x33 := rfl
    have h1546 := fiv fq h1543
    have h1554 := fcp fq h5 h1543 h1469
    have h1568 := fcl fq h36 h1546 h1487
    have h1573 := fdf fq h23 h1340 h1448 h1543
    have h1575 := fiv fq h1573
    let x34 := fq.op x3 x15; have h1658 : fq.op x3 x15 = x34 := rfl
    have h1661 := fiv fq h1658
    have h1669 := fdb fq h12 h323 h1658 h1658
    have h1671 := fcp fq h38 h1658 h301
    have h1677 := fdf fq h127 h835 h290 h1658
    have h1699 := fdf fq h14 h675 h314 h1658
    have h1701 := fiv fq h1699
    have h1712 := fcr fq h707
    have h1713 := fcl fq h675 h1661 h1712
    have h1749 := fdf fq h56 h1277 h629 h1699
    let x35 := fq.op x0 x34; have h1773 : fq.op x0 x34 = x35 := rfl
    have h1776 := fiv fq h1773
    have h1798 := fcl fq h36 h1776 h1671
    have h1811 := fdf fq h57 h1340 h1749 h1773
    have h1813 := fiv fq h1811
    let x36 := fq.op x1 x34; have h1891 : fq.op x1 x34 = x36 := rfl
    have h1894 := fiv fq h1891
    have h1917 := fdf fq h11 h642 h1699 h1891
    have h1919 := fiv fq h1917
    have h1928 := fcl fq h108 h1894 h1713
    have h1933 := fdf fq h65 h1254 h1749 h1891
    have h1943 := fdf fq h128 h941 h1677 h1891
    have h1945 := fiv fq h1943
    let x37 := fq.op x0 x36; have h2012 : fq.op x0 x36 = x37 := rfl
    have h2015 := fiv fq h2012
    have h2023 := fdf fq h5 h1773 h1891 h2012
    have h2025 := fiv fq h2023
    have h2034 := fcl fq h20 h2015 h1928
    have h2058 := fdf fq h57 h1165 h1933 h2012
    have h2060 := fiv fq h2058
    let x38 := fq.op x2 x35; have h2141 : fq.op x2 x35 = x38 := rfl
    have h2144 := fiv fq h2141
    have h2152 := fdf fq h22 h1669 h1773 h2141
    have h2162 := fdb fq h20 h1776 h2141 h2152
    have h2166 := fdf fq h77 h2141 h2023 h2034
    have h2168 := fiv fq h2166
    have h2184 := fdb fq h75 h2023 h2141 h2168
    have h2186 := fcp fq h12 h2141 h1798
    have h2194 := fdf fq h13 h1573 h1811 h2141
    have h2196 := fiv fq h2194
    let x39 := fq.op x2 x36; have h2286 : fq.op x2 x36 = x39 := rfl
    have h2289 := fiv fq h2286
    have h2298 := fdf fq h22 h2286 h2012 h2034
    have h2300 := fiv fq h2298
    have h2307 := fdb fq h20 h2012 h2286 h2300
    have h2309 := fdf fq h77 h1669 h1891 h2286
    have h2329 := fdb fq h75 h1894 h2286 h2309
    have h2331 := fdf fq h12 h1294 h1943 h2286
    have h2333 := fiv fq h2331
    have h2371 := fdf fq h13 h514 h1917 h2286
    have h2373 := fiv fq h2371
    let x40 := fq.op x3 x27; have h2433 : fq.op x3 x27 = x40 := rfl
    have h2436 := fiv fq h2433
    have h2444 := fdf fq h38 h1943 h1009 h2433
    have h2455 := fdf fq h127 h910 h1020 h2433
    have h2465 := fdb fq h125 h1022 h2433 h2455
    have h2479 := fcp fq h14 h2433 h1044
    have h2501 := fcl fq h195 h2436 h1070
    have h2526 := fcp fq h348 h2433 h1056
    let x41 := fq.op x0 x40; have h2582 : fq.op x0 x40 = x41 := rfl
    have h2585 := fiv fq h2582
    have h2593 := fcp fq h5 h2582 h2465
    have h2596 := fcl fq h20 h2585 h2501
    have h2612 := fdf fq h39 h2012 h2444 h2582
    have h2614 := fiv fq h2612
    let x42 := fq.op x2 x40; have h2740 : fq.op x2 x40 = x42 := rfl
    have h2743 := fiv fq h2740
    have h2752 := fdf fq h22 h2740 h2582 h2596
    have h2754 := fiv fq h2752
    have h2761 := fdb fq h20 h2582 h2740 h2754
    have h2763 := fcp fq h77 h2740 h2465
    have h2768 := fdf fq h12 h1437 h2433 h2740
    have h2770 := fiv fq h2768
    have h2788 := fcp fq h13 h2740 h2479
    have h2823 := fcl fq h334 h2743 h2526
    let x43 := fq.op x1 x42; have h2907 : fq.op x1 x42 = x43 := rfl
    have h2910 := fiv fq h2907
    have h2918 := fdb fq h5 h2761 h2907 h2907
    have h2940 := fcl fq h75 h2910 h2763
    have h2964 := fcl fq h125 h2910 h2823
    have h2968 := fcp fq h11 h2907 h2788
    let x44 := fq.op x3 x29; have h3083 : fq.op x3 x29 = x44 := rfl
    have h3086 := fiv fq h3083
    have h3094 := fdb fq h12 h1187 h3083 h3083
    have h3096 := fdf fq h38 h1110 h1165 h3083
    have h3106 := fdb fq h36 h1168 h3083 h3096
    have h3126 := fdf fq h127 h3083 h1351 h1373
    have h3128 := fiv fq h3126
    have h3144 := fdb fq h125 h1351 h3083 h3128
    have h3220 := fdf fq h14 h3083 h2058 h2612
    have h3222 := fiv fq h3220
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h5 m1 (rc fq h20 m5 (rc fq h36 m6 (rc fq h54 m7 (rc fq h23 m2 (rc fq h39 m3 (rc fq h57 m4 (rc fq h97 m9 (rc fq h100 m8 (rc fq h152 m11 (rc fq h155 m10 (rc fq h204 m12 (rc fq h225 m13 (rc fq h274 m14 (rc fq h301 m15 (rc fq h373 m17 (rc fq h376 m16 (rc fq h484 m19 (rc fq h487 m18 (rc fq h629 m21 (rc fq h632 m20 (rc fq h732 m22 (rc fq h775 m23 (rc fq h876 m25 (rc fq h879 m24 (rc fq h1009 m27 (rc fq h1012 m26 (rc fq h1165 m29 (rc fq h1168 m28 (rc fq h1340 m31 (rc fq h1343 m30 (rc fq h1543 m33 (rc fq h1546 m32 (rc fq h1773 m35 (rc fq h1776 m34 (rc fq h2012 m37 (rc fq h2015 m36 (rc fq h2162 m38 (rc fq h2307 m39 (rc fq h2582 m41 (rc fq h2585 m40 (rc fq h2761 m42 (rc fq h2918 m43 (rc fq h3106 m44 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h15 m0 (rc fq h1 m1 (rc fq h75 m8 (rc fq h125 m10 (rc fq h11 m4 (rc fq h108 m9 (rc fq h163 m11 (rc fq h65 m7 (rc fq h78 m2 (rc fq h110 m5 (rc fq h128 m3 (rc fq h165 m6 (rc fq h214 m13 (rc fq h217 m12 (rc fq h290 m15 (rc fq h293 m14 (rc fq h357 m16 (rc fq h384 m17 (rc fq h555 m20 (rc fq h640 m21 (rc fq h558 m18 (rc fq h642 m19 (rc fq h764 m23 (rc fq h767 m22 (rc fq h941 m26 (rc fq h1020 m27 (rc fq h944 m24 (rc fq h1022 m25 (rc fq h1251 m30 (rc fq h1351 m31 (rc fq h1254 m28 (rc fq h1353 m29 (rc fq h1469 m32 (rc fq h1554 m33 (rc fq h1891 m36 (rc fq h2023 m37 (rc fq h1894 m34 (rc fq h2025 m35 (rc fq h2184 m38 (rc fq h2329 m39 (rc fq h2465 m40 (rc fq h2593 m41 (rc fq h2907 m43 (rc fq h2910 m42 (rc fq h3144 m44 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h22 m5 (rc fq h77 m8 (rc fq h2 m2 (rc fq h12 m3 (rc fq h13 m4 (rc fq h25 m0 (rc fq h183 m12 (rc fq h253 m14 (rc fq h80 m1 (rc fq h118 m9 (rc fq h334 m16 (rc fq h419 m18 (rc fq h186 m6 (rc fq h605 m20 (rc fq h256 m7 (rc fq h323 m15 (rc fq h337 m10 (rc fq h512 m19 (rc fq h422 m11 (rc fq h514 m17 (rc fq h607 m13 (rc fq h660 m21 (rc fq h819 m24 (rc fq h1085 m28 (rc fq h822 m22 (rc fq h898 m25 (rc fq h1294 m30 (rc fq h1437 m32 (rc fq h1088 m23 (rc fq h1187 m29 (rc fq h1296 m26 (rc fq h1573 m33 (rc fq h1440 m27 (rc fq h1575 m31 (rc fq h1669 m34 (rc fq h2141 m38 (rc fq h2286 m39 (rc fq h2034 m37 (rc fq h2144 m35 (rc fq h2289 m36 (rc fq h2740 m42 (rc fq h2596 m41 (rc fq h2743 m40 (rc fq h2940 m43 (rc fq h3094 m44 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h38 m6 (rc fq h127 m10 (rc fq h17 m2 (rc fq h3 m3 (rc fq h14 m4 (rc fq h195 m12 (rc fq h41 m0 (rc fq h711 m22 (rc fq h348 m16 (rc fq h675 m21 (rc fq h130 m1 (rc fq h175 m11 (rc fq h196 m5 (rc fq h521 m19 (rc fq h835 m24 (rc fq h1658 m34 (rc fq h349 m8 (rc fq h614 m20 (rc fq h452 m18 (rc fq h523 m13 (rc fq h616 m17 (rc fq h677 m9 (rc fq h714 m7 (rc fq h801 m23 (rc fq h837 m14 (rc fq h910 m25 (rc fq h1943 m36 (rc fq h2433 m40 (rc fq h1110 m28 (rc fq h3083 m44 (rc fq h2331 m39 (rc fq h1373 m31 (rc fq h2768 m42 (rc fq h1568 m33 (rc fq h1661 m15 (rc fq h1798 m35 (rc fq h1945 m26 (rc fq h2612 m41 (rc fq h2186 m38 (rc fq h2333 m30 (rc fq h2436 m27 (rc fq h2614 m37 (rc fq h2770 m32 (rc fq h2964 m43 (rc fq h3086 m29 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h56 m7 (rc fq h16 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h265 m14 (rc fq h723 m22 (rc fq h59 m0 (rc fq h88 m8 (rc fq h314 m15 (rc fq h142 m10 (rc fq h792 m23 (rc fq h845 m24 (rc fq h975 m26 (rc fq h266 m5 (rc fq h316 m9 (rc fq h360 m16 (rc fq h2371 m39 (rc fq h1112 m28 (rc fq h1917 m36 (rc fq h1277 m30 (rc fq h1699 m34 (rc fq h724 m6 (rc fq h794 m11 (rc fq h847 m12 (rc fq h922 m25 (rc fq h977 m13 (rc fq h1044 m27 (rc fq h1114 m18 (rc fq h2058 m37 (rc fq h1279 m20 (rc fq h1811 m35 (rc fq h1483 m32 (rc fq h2194 m38 (rc fq h1701 m21 (rc fq h1813 m31 (rc fq h1919 m19 (rc fq h2060 m29 (rc fq h2196 m33 (rc fq h2373 m17 (rc fq h2479 m40 (rc fq h3222 m44 (rc fq h2788 m42 (rc fq h2968 m43 (rc fq h3220 m41 (rn fq xs _)))))))))))))))))))))))))))))))))))))))))))))

private theorem case_5_G06 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = fq.op (d 1) (d 0)) (h6 : fq.op (d 0) (d 2) = d 2) (h7 : fq.op (d 0) (d 3) = d 3) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = fq.op (d 3) (d 1)) (h11 : fq.op (d 1) (d 4) = d 4) (h12 : fq.op (d 2) (d 3) = fq.op (d 3) (d 2)) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h6
  have h16 := fcr fq h7
  have h17 := fcr fq h11
  have h18 := fcr fq h13
  have h19 := fcr fq h14
  let x5 := fq.op x0 x1; have h20 : fq.op x0 x1 = x5 := rfl
  have h22 := fsw fq h5 h20
  have h23 := fiv fq h20
  have h25 := fiv fq h22
  have h31 := fsp fq h20 h6 h9
  have h32 := h31.symm
  have h33 := fsp fq h20 h7 h10
  have h34 := h33.symm
  have h35 := fsp fq h22 h11 h8
  have h36 := h35.symm
  let x6 := fq.op x0 x4; have h37 : fq.op x0 x4 = x6 := rfl
  have h39 := fsw fq h8 h37
  have h40 := fiv fq h37
  have h42 := fiv fq h39
  have h50 := h36.symm
  have h51 := fsl fq h20 h40 h50
  have h52 := fcp fq h6 h37 h13
  have h54 := fcp fq h7 h37 h14
  let x7 := fq.op x1 x2; have h56 : fq.op x1 x2 = x7 := rfl
  have h58 := fsw fq h9 h56
  have h59 := fiv fq h56
  have h61 := fiv fq h58
  have h67 := fcp fq h22 h56 h6
  have h71 := fcp fq h56 h11 h13
  have h72 := fcr fq h71
  have h74 := fsp fq h58 h52 h51
  have h75 := h74.symm
  rcases fq.fischer x3 x7 with h76 | h76
  ·
    let x8 := fq.op x0 x7; have h78 : fq.op x0 x7 = x8 := rfl
    have h81 := fiv fq h78
    have h89 := fdf fq h20 h6 h56 h78
    have h90 := fsr fq h32 h89
    have h91 := fiv fq h90
    have h99 := fcl fq h20 h81 h67
    have h101 := fcp fq h7 h78 h76
    let x9 := fq.op x1 x3; have h106 : fq.op x1 x3 = x9 := rfl
    have h108 := fsw fq h10 h106
    have h109 := fiv fq h106
    have h111 := fiv fq h108
    have h117 := fcp fq h22 h106 h7
    have h122 := fcr fq h76
    have h123 := fcl fq h56 h109 h122
    have h125 := fcp fq h106 h11 h14
    have h126 := fcr fq h125
    have h131 := fsp fq h108 h54 h51
    have h132 := h131.symm
    let x10 := fq.op x0 x9; have h133 : fq.op x0 x9 = x10 := rfl
    have h136 := fiv fq h133
    have h144 := fdf fq h20 h7 h106 h133
    have h145 := fsr fq h34 h144
    have h146 := fiv fq h145
    have h154 := fcl fq h20 h136 h117
    have h156 := fcp fq h6 h133 h123
    let x11 := fq.op x1 x6; have h164 : fq.op x1 x6 = x11 := rfl
    have h167 := fiv fq h164
    have h175 := fdf fq h22 h11 h37 h164
    have h176 := fsr fq h36 h175
    have h177 := fiv fq h176
    have h185 := fdb fq h20 h40 h164 h175
    let x12 := fq.op x2 x3; have h199 : fq.op x2 x3 = x12 := rfl
    have h201 := fsw fq h12 h199
    have h202 := fiv fq h199
    have h204 := fiv fq h201
    have h210 := fdb fq h6 h7 h199 h199
    have h214 := fdf fq h58 h199 h106 h123
    have h216 := fiv fq h214
    have h232 := fdb fq h56 h106 h199 h216
    have h236 := fcp fq h199 h13 h14
    have h237 := fcr fq h236
    have h239 := fcp fq h37 h210 h237
    have h241 := fcp fq h164 h232 h239
    let x13 := fq.op x2 x11; have h243 : fq.op x2 x11 = x13 := rfl
    have h246 := fiv fq h243
    have h254 := fdb fq h6 h185 h243 h243
    have h256 := fdf fq h58 h52 h164 h243
    have h257 := fsr fq h75 h256
    have h267 := fdf fq h40 h78 h257 h254
    have h269 := fiv fq h267
    have h276 := fdb fq h56 h167 h243 h256
    have h281 := fcr fq h241
    have h282 := fcl fq h199 h246 h281
    let x14 := fq.op x3 x11; have h288 : fq.op x3 x11 = x14 := rfl
    have h291 := fiv fq h288
    have h299 := fdb fq h7 h185 h288 h288
    have h301 := fdf fq h108 h54 h164 h288
    have h302 := fsr fq h132 h301
    have h312 := fdf fq h40 h133 h302 h299
    have h314 := fiv fq h312
    have h321 := fdb fq h106 h167 h288 h301
    have h325 := fdb fq h13 h156 h312 h312
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h6 m2 (rc fq h7 m3 (rc fq h37 m6 (rc fq h23 m1 (rc fq h40 m4 (rc fq h78 m8 (rc fq h81 m7 (rc fq h133 m10 (rc fq h136 m9 (rc fq h185 m11 (rc fq h210 m12 (rc fq h254 m13 (rc fq h299 m14 (rn fq xs _)))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h56 m7 (rc fq h106 m9 (rc fq h11 m4 (rc fq h25 m0 (rc fq h164 m11 (rc fq h59 m2 (rc fq h99 m8 (rc fq h109 m3 (rc fq h154 m10 (rc fq h167 m6 (rc fq h232 m12 (rc fq h276 m13 (rc fq h321 m14 (rn fq xs _)))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h15 m0 (rc fq h58 m7 (rc fq h2 m2 (rc fq h199 m12 (rc fq h13 m4 (rc fq h90 m8 (rc fq h52 m6 (rc fq h61 m1 (rc fq h91 m5 (rc fq h123 m9 (rc fq h156 m10 (rc fq h243 m13 (rc fq h202 m3 (rc fq h246 m11 (rc fq h325 m14 (rn fq xs _)))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h16 m0 (rc fq h108 m9 (rc fq h201 m12 (rc fq h3 m3 (rc fq h14 m4 (rc fq h145 m10 (rc fq h54 m6 (rc fq h76 m7 (rc fq h101 m8 (rc fq h111 m1 (rc fq h146 m5 (rc fq h288 m14 (rc fq h204 m2 (rc fq h282 m13 (rc fq h291 m11 (rn fq xs _)))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h39 m6 (rc fq h17 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h176 m11 (rc fq h42 m0 (rc fq h72 m7 (rc fq h267 m13 (rc fq h126 m9 (rc fq h312 m14 (rc fq h177 m5 (rc fq h237 m12 (rc fq h269 m8 (rc fq h314 m10 (rn fq xs _)))))))))))))))
  ·
    let x8 := fq.op x0 x7; have h77 : fq.op x0 x7 = x8 := rfl
    have h80 := fiv fq h77
    have h88 := fdf fq h20 h6 h56 h77
    have h89 := fsr fq h32 h88
    have h90 := fiv fq h89
    have h98 := fcl fq h20 h80 h67
    let x9 := fq.op x1 x3; have h104 : fq.op x1 x3 = x9 := rfl
    have h106 := fsw fq h10 h104
    have h107 := fiv fq h104
    have h109 := fiv fq h106
    have h115 := fcp fq h22 h104 h7
    have h120 := h76.symm
    have h121 := fsl fq h56 h107 h120
    have h122 := fcp fq h104 h11 h14
    have h123 := fcr fq h122
    have h127 := fsp fq h106 h54 h51
    have h128 := h127.symm
    let x10 := fq.op x0 x9; have h129 : fq.op x0 x9 = x10 := rfl
    have h132 := fiv fq h129
    have h140 := fdf fq h20 h7 h104 h129
    have h141 := fsr fq h34 h140
    have h142 := fiv fq h141
    have h150 := fcl fq h20 h132 h115
    let x11 := fq.op x1 x6; have h158 : fq.op x1 x6 = x11 := rfl
    have h161 := fiv fq h158
    have h169 := fdf fq h22 h11 h37 h158
    have h170 := fsr fq h36 h169
    have h171 := fiv fq h170
    have h179 := fdb fq h20 h40 h158 h169
    have h181 := fcp fq h56 h158 h52
    have h187 := fcp fq h104 h158 h54
    let x12 := fq.op x2 x3; have h193 : fq.op x2 x3 = x12 := rfl
    have h195 := fsw fq h12 h193
    have h196 := fiv fq h193
    have h198 := fiv fq h195
    have h204 := fdb fq h6 h7 h193 h193
    have h208 := h76.symm
    have h209 := fsl fq h58 h196 h208
    have h210 := fsp fq h20 h204 h209
    have h211 := fcp fq h193 h13 h14
    have h212 := fcr fq h211
    have h218 := fsp fq h170 h212 h210
    let x13 := fq.op x1 x12; have h219 : fq.op x1 x12 = x13 := rfl
    have h222 := fiv fq h219
    have h230 := fcp fq h22 h219 h204
    have h245 := fcp fq h11 h219 h212
    let x14 := fq.op x0 x13; have h252 : fq.op x0 x13 = x14 := rfl
    have h255 := fiv fq h252
    have h273 := fcl fq h20 h255 h230
    let x15 := fq.op x2 x9; have h294 : fq.op x2 x9 = x15 := rfl
    have h296 := fsw fq h121 h294
    have h297 := fiv fq h294
    have h306 := fdf fq h58 h193 h104 h294
    have h319 := fcp fq h13 h294 h123
    have h321 := fcp fq h89 h294 h115
    have h325 := fdb fq h106 h198 h219 h296
    have h327 := fiv fq h325
    have h334 := fcp fq h141 h325 h230
    let x16 := fq.op x0 x15; have h339 : fq.op x0 x15 = x16 := rfl
    have h342 := fiv fq h339
    have h352 := fdf fq h6 h129 h294 h339
    have h354 := fiv fq h352
    have h362 := fdf fq h7 h252 h325 h339
    have h364 := fiv fq h362
    have h385 := fcl fq h77 h342 h321
    have h387 := fcl fq h129 h342 h334
    let x17 := fq.op x1 x15; have h392 : fq.op x1 x15 = x17 := rfl
    have h395 := fiv fq h392
    have h405 := fdf fq h56 h107 h294 h392
    have h406 := fsr fq h76 h405
    have h407 := fiv fq h406
    have h426 := fcp fq h11 h392 h319
    have h430 := fdf fq h59 h219 h306 h392
    have h432 := fiv fq h430
    let x18 := fq.op x0 x17; have h446 : fq.op x0 x17 = x18 := rfl
    have h449 := fiv fq h446
    have h457 := fdf fq h20 h339 h392 h446
    have h468 := fdf fq h6 h252 h430 h446
    have h470 := fiv fq h468
    have h478 := fdf fq h7 h77 h406 h446
    have h480 := fiv fq h478
    let x19 := fq.op x1 x16; have h509 : fq.op x1 x16 = x19 := rfl
    have h512 := fiv fq h509
    have h520 := fdf fq h22 h392 h339 h509
    have h541 := fcl fq h56 h512 h385
    have h553 := fcl fq h104 h512 h387
    let x20 := fq.op x0 x19; have h582 : fq.op x0 x19 = x20 := rfl
    have h585 := fiv fq h582
    have h604 := fcp fq h6 h582 h541
    have h606 := fcp fq h7 h582 h553
    have h610 := fdf fq h23 h446 h520 h582
    have h612 := fiv fq h610
    let x21 := fq.op x2 x11; have h663 : fq.op x2 x11 = x21 := rfl
    have h666 := fiv fq h663
    have h674 := fdb fq h6 h179 h663 h663
    have h676 := fdf fq h58 h52 h158 h663
    have h677 := fsr fq h75 h676
    have h687 := fdf fq h40 h77 h677 h674
    have h689 := fiv fq h687
    have h696 := fdb fq h56 h161 h663 h676
    have h707 := fcp fq h294 h663 h187
    have h711 := fcp fq h392 h696 h707
    let x22 := fq.op x3 x11; have h719 : fq.op x3 x11 = x22 := rfl
    have h722 := fiv fq h719
    have h730 := fdb fq h7 h179 h719 h719
    have h732 := fdf fq h106 h54 h158 h719
    have h733 := fsr fq h128 h732
    have h743 := fdf fq h40 h129 h733 h730
    have h745 := fiv fq h743
    have h752 := fdb fq h104 h161 h719 h732
    have h763 := fcp fq h406 h719 h181
    have h767 := fcl fq h392 h752 h763
    let x23 := fq.op x2 x22; have h776 : fq.op x2 x22 = x23 := rfl
    have h779 := fiv fq h776
    have h787 := fdb fq h6 h730 h776 h776
    have h789 := fcp fq h58 h776 h752
    have h806 := fdf fq h13 h352 h743 h776
    have h808 := fiv fq h806
    have h826 := fcl fq h294 h779 h767
    let x24 := fq.op x1 x23; have h841 : fq.op x1 x23 = x24 := rfl
    have h844 := fiv fq h841
    have h852 := fcp fq h22 h841 h787
    have h865 := fcl fq h56 h844 h789
    have h868 := fcl fq h104 h844 h826
    have h870 := fdf fq h11 h509 h806 h841
    have h872 := fiv fq h870
    let x25 := fq.op x0 x24; have h915 : fq.op x0 x24 = x25 := rfl
    have h918 := fiv fq h915
    have h936 := fcl fq h20 h918 h852
    have h938 := fcp fq h6 h915 h865
    have h940 := fcp fq h7 h915 h868
    let x26 := fq.op x3 x21; have h998 : fq.op x3 x21 = x26 := rfl
    have h1001 := fiv fq h998
    have h1009 := fdb fq h7 h674 h998 h998
    have h1011 := fcp fq h106 h998 h696
    have h1017 := fdf fq h195 h719 h663 h998
    have h1028 := fdf fq h14 h478 h687 h998
    have h1030 := fiv fq h1028
    have h1048 := fcl fq h406 h1001 h711
    have h1082 := fdf fq h170 h806 h457 h1028
    let x27 := fq.op x1 x26; have h1091 : fq.op x1 x26 = x27 := rfl
    have h1094 := fiv fq h1091
    have h1102 := fcp fq h22 h1091 h1009
    have h1106 := fcl fq h56 h1094 h1048
    have h1118 := fcl fq h104 h1094 h1011
    have h1120 := fdf fq h11 h610 h1028 h1091
    have h1122 := fiv fq h1120
    have h1145 := fdf fq h161 h841 h1082 h1091
    let x28 := fq.op x0 x27; have h1192 : fq.op x0 x27 = x28 := rfl
    have h1195 := fiv fq h1192
    have h1213 := fcl fq h20 h1195 h1102
    have h1215 := fcp fq h6 h1192 h1106
    have h1217 := fcp fq h7 h1192 h1118
    have h1230 := fdf fq h40 h915 h1145 h1192
    have h1232 := fiv fq h1230
    let x29 := fq.op x2 x26; have h1302 : fq.op x2 x26 = x29 := rfl
    have h1305 := fiv fq h1302
    have h1313 := fdb fq h6 h1009 h1302 h1302
    have h1317 := fdf fq h58 h1302 h1091 h1106
    have h1319 := fiv fq h1317
    have h1335 := fdb fq h56 h1091 h1302 h1319
    have h1339 := fdf fq h193 h666 h998 h1302
    have h1340 := fsr fq h218 h1339
    have h1351 := fdf fq h161 h219 h1340 h1335
    have h1360 := fdf fq h40 h252 h1351 h1313
    have h1362 := fiv fq h1360
    have h1394 := fdf fq h196 h776 h1017 h1302
    have h1396 := fiv fq h1394
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h20 m5 (rc fq h6 m2 (rc fq h7 m3 (rc fq h37 m6 (rc fq h23 m1 (rc fq h40 m4 (rc fq h77 m8 (rc fq h80 m7 (rc fq h129 m10 (rc fq h132 m9 (rc fq h179 m11 (rc fq h204 m12 (rc fq h252 m14 (rc fq h255 m13 (rc fq h339 m16 (rc fq h342 m15 (rc fq h446 m18 (rc fq h449 m17 (rc fq h582 m20 (rc fq h585 m19 (rc fq h674 m21 (rc fq h730 m22 (rc fq h787 m23 (rc fq h915 m25 (rc fq h918 m24 (rc fq h1009 m26 (rc fq h1192 m28 (rc fq h1195 m27 (rc fq h1313 m29 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h22 m5 (rc fq h1 m1 (rc fq h56 m7 (rc fq h104 m9 (rc fq h11 m4 (rc fq h25 m0 (rc fq h158 m11 (rc fq h59 m2 (rc fq h98 m8 (rc fq h107 m3 (rc fq h150 m10 (rc fq h161 m6 (rc fq h219 m13 (rc fq h222 m12 (rc fq h273 m14 (rc fq h392 m17 (rc fq h509 m19 (rc fq h395 m15 (rc fq h610 m20 (rc fq h512 m16 (rc fq h612 m18 (rc fq h696 m21 (rc fq h752 m22 (rc fq h841 m24 (rc fq h844 m23 (rc fq h936 m25 (rc fq h1091 m27 (rc fq h1094 m26 (rc fq h1213 m28 (rc fq h1335 m29 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h15 m0 (rc fq h58 m7 (rc fq h2 m2 (rc fq h193 m12 (rc fq h13 m4 (rc fq h89 m8 (rc fq h52 m6 (rc fq h61 m1 (rc fq h90 m5 (rc fq h294 m15 (rc fq h352 m16 (rc fq h663 m21 (rc fq h196 m3 (rc fq h430 m17 (rc fq h468 m18 (rc fq h297 m9 (rc fq h354 m10 (rc fq h432 m13 (rc fq h470 m14 (rc fq h541 m19 (rc fq h604 m20 (rc fq h666 m11 (rc fq h776 m23 (rc fq h779 m22 (rc fq h865 m24 (rc fq h938 m25 (rc fq h1302 m29 (rc fq h1106 m27 (rc fq h1215 m28 (rc fq h1305 m26 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h16 m0 (rc fq h106 m9 (rc fq h195 m12 (rc fq h3 m3 (rc fq h14 m4 (rc fq h141 m10 (rc fq h54 m6 (rc fq h406 m17 (rc fq h478 m18 (rc fq h109 m1 (rc fq h142 m5 (rc fq h719 m22 (rc fq h198 m2 (rc fq h325 m15 (rc fq h362 m16 (rc fq h327 m13 (rc fq h364 m14 (rc fq h407 m7 (rc fq h480 m8 (rc fq h553 m19 (rc fq h606 m20 (rc fq h998 m26 (rc fq h722 m11 (rc fq h1394 m29 (rc fq h868 m24 (rc fq h940 m25 (rc fq h1001 m21 (rc fq h1118 m27 (rc fq h1217 m28 (rc fq h1396 m23 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h39 m6 (rc fq h17 m1 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h170 m11 (rc fq h42 m0 (rc fq h72 m7 (rc fq h687 m21 (rc fq h123 m9 (rc fq h743 m22 (rc fq h171 m5 (rc fq h212 m12 (rc fq h245 m13 (rc fq h1360 m29 (rc fq h319 m15 (rc fq h806 m23 (rc fq h426 m17 (rc fq h1028 m26 (rc fq h870 m24 (rc fq h1120 m27 (rc fq h689 m8 (rc fq h745 m10 (rc fq h808 m16 (rc fq h872 m19 (rc fq h1230 m28 (rc fq h1030 m18 (rc fq h1122 m20 (rc fq h1232 m25 (rc fq h1362 m14 (rn fq xs _))))))))))))))))))))))))))))))

private theorem case_5_G07 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d)
    (h5 : fq.op (d 0) (d 1) = d 1) (h6 : fq.op (d 0) (d 2) = d 2) (h7 : fq.op (d 0) (d 3) = fq.op (d 3) (d 0)) (h8 : fq.op (d 0) (d 4) = fq.op (d 4) (d 0)) (h9 : fq.op (d 1) (d 2) = fq.op (d 2) (d 1)) (h10 : fq.op (d 1) (d 3) = d 3) (h11 : fq.op (d 1) (d 4) = fq.op (d 4) (d 1)) (h12 : fq.op (d 2) (d 3) = fq.op (d 3) (d 2)) (h13 : fq.op (d 2) (d 4) = d 4) (h14 : fq.op (d 3) (d 4) = d 4) : Nonempty (Q ↪ Fin 72) := by
  let x0 := d 0; have h0 := fq.idem x0
  let x1 := d 1; have h1 := fq.idem x1
  let x2 := d 2; have h2 := fq.idem x2
  let x3 := d 3; have h3 := fq.idem x3
  let x4 := d 4; have h4 := fq.idem x4
  have h15 := fcr fq h5
  have h16 := fcr fq h6
  have h17 := fcr fq h10
  have h18 := fcr fq h13
  have h19 := fcr fq h14
  let x5 := fq.op x0 x3; have h20 : fq.op x0 x3 = x5 := rfl
  have h22 := fsw fq h7 h20
  have h23 := fiv fq h20
  have h25 := fiv fq h22
  have h31 := fcp fq h5 h20 h10
  have h34 := fsp fq h22 h14 h8
  have h35 := h34.symm
  let x6 := fq.op x0 x4; have h36 : fq.op x0 x4 = x6 := rfl
  have h38 := fsw fq h8 h36
  have h39 := fiv fq h36
  have h41 := fiv fq h38
  have h48 := fcp fq h6 h36 h13
  have h52 := h35.symm
  have h53 := fsl fq h20 h39 h52
  let x7 := fq.op x1 x2; have h54 : fq.op x1 x2 = x7 := rfl
  have h56 := fsw fq h9 h54
  have h57 := fiv fq h54
  have h59 := fiv fq h56
  have h65 := fdb fq h5 h6 h54 h54
  have h67 := fsp fq h54 h10 h12
  have h68 := h67.symm
  have h69 := fsp fq h20 h65 h68
  have h70 := fsp fq h56 h13 h11
  have h71 := h70.symm
  let x8 := fq.op x1 x4; have h73 : fq.op x1 x4 = x8 := rfl
  have h75 := fsw fq h11 h73
  have h76 := fiv fq h73
  have h78 := fiv fq h75
  have h87 := h71.symm
  have h88 := fsl fq h54 h76 h87
  have h89 := fcp fq h10 h73 h14
  have h93 := fcp fq h38 h75 h5
  let x9 := fq.op x0 x8; have h95 : fq.op x0 x8 = x9 := rfl
  have h98 := fiv fq h95
  have h106 := fdf fq h5 h36 h73 h95
  have h108 := fiv fq h106
  have h120 := fcl fq h36 h98 h93
  let x10 := fq.op x2 x3; have h124 : fq.op x2 x3 = x10 := rfl
  have h126 := fsw fq h12 h124
  have h127 := fiv fq h124
  have h129 := fiv fq h126
  have h136 := fcp fq h56 h124 h10
  have h140 := fcp fq h124 h13 h14
  have h141 := fcr fq h140
  have h143 := fsp fq h124 h48 h53
  have h144 := h143.symm
  have h145 := fcp fq h22 h126 h6
  have h147 := fsp fq h126 h89 h88
  have h148 := h147.symm
  rcases fq.fischer x9 x10 with h149 | h149
  ·
    let x11 := fq.op x0 x10; have h151 : fq.op x0 x10 = x11 := rfl
    have h154 := fiv fq h151
    have h163 := fdf fq h6 h20 h124 h151
    have h165 := fiv fq h163
    have h173 := fcl fq h20 h154 h145
    have h181 := fcl fq h95 h154 h149
    let x12 := fq.op x1 x10; have h183 : fq.op x1 x10 = x12 := rfl
    have h186 := fiv fq h183
    have h195 := fdf fq h54 h10 h124 h183
    have h196 := fsr fq h68 h195
    have h197 := fiv fq h196
    have h205 := fcl fq h54 h186 h136
    have h210 := fcp fq h31 h183 h145
    have h213 := fcl fq h106 h186 h149
    let x13 := fq.op x0 x12; have h217 : fq.op x0 x12 = x13 := rfl
    have h220 := fiv fq h217
    have h228 := fdf fq h5 h151 h183 h217
    have h230 := fiv fq h228
    have h238 := fcp fq h6 h217 h205
    have h250 := fcl fq h20 h220 h210
    have h253 := fcl fq h36 h220 h213
    let x14 := fq.op x2 x8; have h260 : fq.op x2 x8 = x14 := rfl
    have h263 := fiv fq h260
    have h272 := fdf fq h56 h13 h73 h260
    have h273 := fsr fq h71 h272
    have h274 := fiv fq h273
    have h282 := fdb fq h54 h76 h260 h272
    have h292 := fcr fq h181
    have h293 := fcl fq h163 h263 h292
    have h295 := fcp fq h48 h260 h93
    let x15 := fq.op x0 x14; have h299 : fq.op x0 x14 = x15 := rfl
    have h302 := fiv fq h299
    have h310 := fcp fq h5 h299 h282
    have h312 := fdf fq h6 h95 h260 h299
    have h314 := fiv fq h312
    have h323 := fcl fq h20 h302 h293
    have h335 := fcl fq h36 h302 h295
    let x16 := fq.op x3 x6; have h345 : fq.op x3 x6 = x16 := rfl
    have h348 := fiv fq h345
    have h356 := fdf fq h22 h14 h36 h345
    have h357 := fsr fq h35 h356
    have h358 := fiv fq h357
    have h366 := fdb fq h20 h39 h345 h356
    have h369 := fcp fq h126 h345 h48
    have h396 := fcp fq h345 h89 h93
    have h397 := fcr fq h396
    have h401 := fcp fq h345 h197 h213
    have h402 := fcr fq h401
    let x17 := fq.op x1 x16; have h404 : fq.op x1 x16 = x17 := rfl
    have h407 := fiv fq h404
    have h415 := fdb fq h5 h366 h404 h404
    have h418 := fcl fq h54 h407 h402
    have h420 := fdf fq h10 h106 h345 h404
    have h422 := fiv fq h420
    have h440 := fcl fq h73 h407 h397
    let x18 := fq.op x2 x16; have h468 : fq.op x2 x16 = x18 := rfl
    have h471 := fiv fq h468
    have h479 := fdb fq h6 h366 h468 h468
    have h482 := fdf fq h56 h468 h404 h418
    have h484 := fiv fq h482
    have h491 := fdb fq h54 h404 h468 h484
    have h493 := fdf fq h124 h48 h345 h468
    have h494 := fsr fq h144 h493
    have h504 := fdf fq h39 h151 h494 h479
    have h506 := fiv fq h504
    have h533 := fcl fq h124 h471 h369
    let x19 := fq.op x3 x14; have h541 : fq.op x3 x14 = x19 := rfl
    have h544 := fiv fq h541
    have h552 := fdb fq h10 h282 h541 h541
    have h555 := fdf fq h22 h541 h299 h323
    have h557 := fiv fq h555
    have h564 := fdb fq h20 h299 h541 h557
    have h566 := fdf fq h126 h89 h260 h541
    have h567 := fsr fq h148 h566
    have h588 := fdf fq h76 h183 h567 h552
    have h590 := fiv fq h588
    have h606 := fdb fq h124 h263 h541 h566
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h5 m1 (rc fq h6 m2 (rc fq h20 m5 (rc fq h36 m6 (rc fq h23 m3 (rc fq h39 m4 (rc fq h65 m7 (rc fq h95 m9 (rc fq h98 m8 (rc fq h151 m11 (rc fq h154 m10 (rc fq h217 m13 (rc fq h220 m12 (rc fq h299 m15 (rc fq h302 m14 (rc fq h366 m16 (rc fq h415 m17 (rc fq h479 m18 (rc fq h564 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h15 m0 (rc fq h1 m1 (rc fq h54 m7 (rc fq h10 m3 (rc fq h73 m8 (rc fq h31 m5 (rc fq h106 m9 (rc fq h57 m2 (rc fq h76 m4 (rc fq h108 m6 (rc fq h183 m12 (rc fq h228 m13 (rc fq h186 m10 (rc fq h230 m11 (rc fq h282 m14 (rc fq h310 m15 (rc fq h404 m17 (rc fq h407 m16 (rc fq h491 m18 (rc fq h552 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h16 m0 (rc fq h56 m7 (rc fq h2 m2 (rc fq h124 m10 (rc fq h13 m4 (rc fq h163 m11 (rc fq h48 m6 (rc fq h59 m1 (rc fq h260 m14 (rc fq h312 m15 (rc fq h127 m3 (rc fq h165 m5 (rc fq h205 m12 (rc fq h238 m13 (rc fq h263 m8 (rc fq h314 m9 (rc fq h468 m18 (rc fq h418 m17 (rc fq h471 m16 (rc fq h606 m19 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h22 m5 (rc fq h17 m1 (rc fq h126 m10 (rc fq h3 m3 (rc fq h14 m4 (rc fq h25 m0 (rc fq h345 m16 (rc fq h196 m12 (rc fq h89 m8 (rc fq h420 m17 (rc fq h129 m2 (rc fq h173 m11 (rc fq h197 m7 (rc fq h250 m13 (rc fq h541 m19 (rc fq h323 m15 (rc fq h348 m6 (rc fq h422 m9 (rc fq h533 m18 (rc fq h544 m14 (rn fq xs _))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h38 m6 (rc fq h75 m8 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h357 m16 (rc fq h41 m0 (rc fq h273 m14 (rc fq h78 m1 (rc fq h120 m9 (rc fq h141 m10 (rc fq h504 m18 (rc fq h588 m19 (rc fq h253 m13 (rc fq h274 m7 (rc fq h335 m15 (rc fq h358 m5 (rc fq h440 m17 (rc fq h506 m11 (rc fq h590 m12 (rn fq xs _))))))))))))))))))))
  ·
    let x11 := fq.op x0 x10; have h150 : fq.op x0 x10 = x11 := rfl
    have h153 := fiv fq h150
    have h162 := fdf fq h6 h20 h124 h150
    have h164 := fiv fq h162
    have h172 := fcl fq h20 h153 h145
    let x12 := fq.op x1 x10; have h181 : fq.op x1 x10 = x12 := rfl
    have h184 := fiv fq h181
    have h193 := fdf fq h54 h10 h124 h181
    have h194 := fsr fq h68 h193
    have h195 := fiv fq h194
    have h203 := fcl fq h54 h184 h136
    have h208 := fcp fq h31 h181 h145
    have h211 := fsl fq h106 h184 h149
    let x13 := fq.op x0 x12; have h214 : fq.op x0 x12 = x13 := rfl
    have h217 := fiv fq h214
    have h225 := fdf fq h5 h150 h181 h214
    have h227 := fiv fq h225
    have h235 := fcp fq h6 h214 h203
    have h247 := fcl fq h20 h217 h208
    let x14 := fq.op x2 x8; have h256 : fq.op x2 x8 = x14 := rfl
    have h259 := fiv fq h256
    have h268 := fdf fq h56 h13 h73 h256
    have h269 := fsr fq h71 h268
    have h270 := fiv fq h269
    have h278 := fdb fq h54 h76 h256 h268
    have h280 := fcp fq h124 h256 h89
    have h290 := fcp fq h48 h256 h93
    let x15 := fq.op x0 x14; have h294 : fq.op x0 x14 = x15 := rfl
    have h297 := fiv fq h294
    have h305 := fcp fq h5 h294 h278
    have h307 := fdf fq h6 h95 h256 h294
    have h309 := fiv fq h307
    have h319 := fdf fq h36 h65 h269 h294
    have h321 := fiv fq h319
    have h329 := fcl fq h36 h297 h290
    have h333 := fcp fq h150 h294 h280
    let x16 := fq.op x3 x6; have h339 : fq.op x3 x6 = x16 := rfl
    have h341 := fsw fq h53 h339
    have h342 := fiv fq h339
    have h350 := fdf fq h22 h14 h36 h339
    have h351 := fsr fq h35 h350
    have h352 := fiv fq h351
    have h360 := fdb fq h20 h39 h339 h350
    have h363 := fcp fq h126 h339 h48
    have h372 := fcp fq h339 h89 h93
    have h373 := fcr fq h372
    have h377 := fsp fq h339 h195 h211
    have h378 := h377.symm
    have h379 := fsp fq h351 h269 h69
    have h380 := h379.symm
    let x17 := fq.op x1 x16; have h382 : fq.op x1 x16 = x17 := rfl
    have h385 := fiv fq h382
    have h393 := fdb fq h5 h360 h382 h382
    have h397 := fdf fq h10 h106 h339 h382
    have h399 := fiv fq h397
    have h417 := fcl fq h73 h385 h373
    let x18 := fq.op x2 x16; have h429 : fq.op x2 x16 = x18 := rfl
    have h432 := fiv fq h429
    have h440 := fdb fq h6 h360 h429 h429
    have h444 := fdf fq h124 h48 h339 h429
    have h445 := fsr fq h144 h444
    have h455 := fdf fq h39 h150 h445 h440
    have h457 := fiv fq h455
    have h464 := fcl fq h124 h432 h363
    let x19 := fq.op x1 x18; have h477 : fq.op x1 x18 = x19 := rfl
    have h480 := fiv fq h477
    have h488 := fdb fq h5 h440 h477 h477
    have h501 := fcp fq h10 h477 h464
    let x20 := fq.op x2 x17; have h534 : fq.op x2 x17 = x20 := rfl
    have h537 := fiv fq h534
    have h545 := fdb fq h6 h393 h534 h534
    have h547 := fdf fq h56 h429 h382 h534
    have h558 := fdf fq h124 h307 h397 h534
    have h580 := fcp fq h13 h534 h417
    let x21 := fq.op x1 x20; have h600 : fq.op x1 x20 = x21 := rfl
    have h603 := fiv fq h600
    have h611 := fdb fq h5 h545 h600 h600
    have h613 := fdf fq h54 h385 h534 h600
    have h614 := fsw fq h378 h613
    have h632 := fdf fq h57 h477 h547 h600
    have h634 := fiv fq h632
    have h641 := fdf fq h181 h305 h558 h600
    have h651 := fdf fq h214 h297 h641 h611
    let x22 := fq.op x3 x14; have h675 : fq.op x3 x14 = x22 := rfl
    have h678 := fiv fq h675
    have h686 := fdb fq h10 h278 h675 h675
    have h690 := fdf fq h126 h89 h256 h675
    have h691 := fsr fq h148 h690
    have h701 := fdf fq h76 h181 h691 h686
    have h703 := fiv fq h701
    have h710 := fdb fq h124 h259 h675 h690
    have h728 := h380.symm
    have h729 := fsl fq h339 h678 h728
    have h730 := fsp fq h106 h686 h729
    have h731 := fsp fq h307 h710 h730
    let x23 := fq.op x0 x22; have h732 : fq.op x0 x22 = x23 := rfl
    have h735 := fiv fq h732
    have h743 := fcp fq h5 h732 h686
    have h745 := fcp fq h6 h732 h710
    have h758 := fdf fq h36 h214 h701 h732
    have h784 := fsl fq h294 h735 h731
    let x24 := fq.op x3 x15; have h797 : fq.op x3 x15 = x24 := rfl
    have h800 := fiv fq h797
    have h808 := fdb fq h10 h305 h797 h797
    have h810 := fdf fq h22 h675 h294 h797
    have h821 := fdf fq h126 h397 h307 h797
    have h843 := fcp fq h14 h797 h329
    have h850 := fcp fq h172 h797 h333
    have h862 := fdb fq h341 h321 h797 h614
    have h864 := fiv fq h862
    have h880 := fdf fq h758 h290 h651 h864
    have h881 := fsr fq h784 h880
    let x25 := fq.op x0 x24; have h887 : fq.op x0 x24 = x25 := rfl
    have h890 := fiv fq h887
    have h898 := fcp fq h5 h887 h808
    have h915 := fdf fq h23 h732 h810 h887
    have h917 := fiv fq h915
    have h924 := fdf fq h39 h611 h864 h887
    have h926 := fiv fq h924
    let x26 := fq.op x2 x24; have h984 : fq.op x2 x24 = x26 := rfl
    have h987 := fiv fq h984
    have h996 := fcp fq h56 h984 h808
    have h999 := fdf fq h124 h309 h797 h984
    have h1000 := fsr fq h149 h999
    have h1010 := fcp fq h13 h984 h843
    have h1022 := fcl fq h162 h987 h850
    have h1024 := fdf fq h48 h634 h864 h984
    have h1047 := fdf fq h127 h534 h821 h984
    have h1049 := fiv fq h1047
    have h1068 := fdf fq h259 h745 h881 h984
    let x27 := fq.op x0 x26; have h1084 : fq.op x0 x26 = x27 := rfl
    have h1087 := fiv fq h1084
    have h1096 := fdf fq h6 h887 h984 h1084
    have h1098 := fiv fq h1096
    have h1116 := fcl fq h20 h1087 h1022
    have h1121 := fdf fq h39 h488 h1024 h1084
    have h1123 := fiv fq h1121
    let x28 := fq.op x1 x26; have h1192 : fq.op x1 x26 = x28 := rfl
    have h1195 := fiv fq h1192
    have h1214 := fcl fq h54 h1195 h996
    have h1216 := fdf fq h10 h600 h1047 h1192
    have h1218 := fiv fq h1216
    have h1229 := fcp fq h31 h1192 h1022
    have h1242 := fdf fq h76 h743 h1068 h1192
    have h1244 := fiv fq h1242
    have h1251 := fdf fq h108 h181 h1000 h1192
    let x29 := fq.op x0 x28; have h1302 : fq.op x0 x28 = x29 := rfl
    have h1305 := fiv fq h1302
    have h1313 := fdf fq h5 h1084 h1192 h1302
    have h1315 := fiv fq h1313
    have h1323 := fcp fq h6 h1302 h1214
    have h1335 := fcl fq h20 h1305 h1229
    have h1348 := fdf fq h39 h214 h1251 h1302
    have h1350 := fiv fq h1348
    let xs : List Q := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29]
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
    refine cover_card fq d hgen xs (by simp [xs]) ?_ ?_
    · intro i; fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    · intro i; fin_cases i
      · show Rows fq xs x0 xs; exact rc fq h0 m0 (rc fq h5 m1 (rc fq h6 m2 (rc fq h20 m5 (rc fq h36 m6 (rc fq h23 m3 (rc fq h39 m4 (rc fq h65 m7 (rc fq h95 m9 (rc fq h98 m8 (rc fq h150 m11 (rc fq h153 m10 (rc fq h214 m13 (rc fq h217 m12 (rc fq h294 m15 (rc fq h297 m14 (rc fq h360 m16 (rc fq h393 m17 (rc fq h440 m18 (rc fq h488 m19 (rc fq h545 m20 (rc fq h611 m21 (rc fq h732 m23 (rc fq h735 m22 (rc fq h887 m25 (rc fq h890 m24 (rc fq h1084 m27 (rc fq h1087 m26 (rc fq h1302 m29 (rc fq h1305 m28 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x1 xs; exact rc fq h15 m0 (rc fq h1 m1 (rc fq h54 m7 (rc fq h10 m3 (rc fq h73 m8 (rc fq h31 m5 (rc fq h106 m9 (rc fq h57 m2 (rc fq h76 m4 (rc fq h108 m6 (rc fq h181 m12 (rc fq h225 m13 (rc fq h184 m10 (rc fq h227 m11 (rc fq h278 m14 (rc fq h305 m15 (rc fq h382 m17 (rc fq h385 m16 (rc fq h477 m19 (rc fq h480 m18 (rc fq h600 m21 (rc fq h603 m20 (rc fq h686 m22 (rc fq h743 m23 (rc fq h808 m24 (rc fq h898 m25 (rc fq h1192 m28 (rc fq h1313 m29 (rc fq h1195 m26 (rc fq h1315 m27 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x2 xs; exact rc fq h16 m0 (rc fq h56 m7 (rc fq h2 m2 (rc fq h124 m10 (rc fq h13 m4 (rc fq h162 m11 (rc fq h48 m6 (rc fq h59 m1 (rc fq h256 m14 (rc fq h307 m15 (rc fq h127 m3 (rc fq h164 m5 (rc fq h203 m12 (rc fq h235 m13 (rc fq h259 m8 (rc fq h309 m9 (rc fq h429 m18 (rc fq h534 m20 (rc fq h432 m16 (rc fq h632 m21 (rc fq h537 m17 (rc fq h634 m19 (rc fq h710 m22 (rc fq h745 m23 (rc fq h984 m26 (rc fq h1096 m27 (rc fq h987 m24 (rc fq h1098 m25 (rc fq h1214 m28 (rc fq h1323 m29 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x3 xs; exact rc fq h22 m5 (rc fq h17 m1 (rc fq h126 m10 (rc fq h3 m3 (rc fq h14 m4 (rc fq h25 m0 (rc fq h339 m16 (rc fq h194 m12 (rc fq h89 m8 (rc fq h397 m17 (rc fq h129 m2 (rc fq h172 m11 (rc fq h195 m7 (rc fq h247 m13 (rc fq h675 m22 (rc fq h797 m24 (rc fq h342 m6 (rc fq h399 m9 (rc fq h464 m18 (rc fq h501 m19 (rc fq h1047 m26 (rc fq h1216 m28 (rc fq h678 m14 (rc fq h915 m25 (rc fq h800 m15 (rc fq h917 m23 (rc fq h1049 m20 (rc fq h1116 m27 (rc fq h1218 m21 (rc fq h1335 m29 (rn fq xs _))))))))))))))))))))))))))))))
      · show Rows fq xs x4 xs; exact rc fq h38 m6 (rc fq h75 m8 (rc fq h18 m2 (rc fq h19 m3 (rc fq h4 m4 (rc fq h351 m16 (rc fq h41 m0 (rc fq h269 m14 (rc fq h78 m1 (rc fq h120 m9 (rc fq h141 m10 (rc fq h455 m18 (rc fq h701 m22 (rc fq h1348 m29 (rc fq h270 m7 (rc fq h329 m15 (rc fq h352 m5 (rc fq h417 m17 (rc fq h457 m11 (rc fq h1121 m27 (rc fq h580 m20 (rc fq h924 m25 (rc fq h703 m12 (rc fq h1242 m28 (rc fq h843 m24 (rc fq h926 m21 (rc fq h1010 m26 (rc fq h1123 m19 (rc fq h1244 m23 (rc fq h1350 m13 (rn fq xs _))))))))))))))))))))))))))))))


private def pairBit (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  if a == 0 then b - 1
  else if a == 1 then 4 + (b - 2)
  else if a == 2 then 7 + (b - 3)
  else 9

private def maskEdge (m : Nat) (i j : Nat) : Bool :=
  if i == j then false else ((m >>> pairBit i j) &&& 1) == 1

private def maskPopCount (m : Nat) : Nat :=
  (List.range 10).foldl (fun acc k => acc + ((m >>> k) &&& 1)) 0

private def maskReach (m : Nat) : Nat :=
  let step (vis : Nat) : Nat :=
    (List.range 5).foldl (fun acc u =>
      if ((vis >>> u) &&& 1) == 1 then
        (List.range 5).foldl (fun acc2 v =>
          if maskEdge m u v then acc2 ||| (1 <<< v) else acc2) acc
      else acc) vis
  step (step (step (step 1)))

private def canonEdge (gid : Nat) (i j : Nat) : Bool :=
  match gid with
  | 0 => maskEdge 15 i j
  | 1 => maskEdge 29 i j
  | 2 => maskEdge 58 i j
  | 3 => maskEdge 31 i j
  | 4 => maskEdge 59 i j
  | 5 => maskEdge 62 i j
  | 6 => maskEdge 185 i j
  | 7 => maskEdge 220 i j
  | _ => false

private def isoTable : Array (Nat × Nat × Nat × Nat × Nat × Nat) :=
Array.mk [
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 1, 2, 3, 4), (1, 0, 2, 1, 3, 4), (3, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 1, 3, 2, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 3, 1, 2, 4), (3, 0, 1, 3, 2, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 0, 4, 2, 3), (2, 0, 1, 2, 3, 4), (4, 0, 1, 2, 3, 4), (2, 0, 1, 3, 2, 4), (4, 0, 1, 3, 2, 4), (5, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 1, 4, 2, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 4, 1, 2, 3), (3, 0, 1, 4, 2, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 1, 0, 3, 2, 4), (2, 0, 1, 2, 4, 3), (4, 0, 1, 2, 4, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 1, 4, 2, 3), (4, 0, 1, 4, 2, 3), (5, 0, 1, 2, 4, 3), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 1, 0, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 1, 3, 4, 2), (4, 0, 1, 3, 4, 2),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 1, 4, 3, 2), (4, 0, 1, 4, 3, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (5, 0, 1, 3, 4, 2), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 1, 0, 2, 3, 4), (1, 1, 2, 0, 3, 4), (3, 1, 0, 2, 3, 4), (1, 1, 3, 0, 2, 4), (3, 1, 0, 3, 2, 4), (5, 1, 0, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (1, 1, 4, 0, 2, 3), (3, 1, 0, 4, 2, 3), (5, 1, 0, 2, 4, 3), (0, 0, 1, 2, 3, 4), (5, 1, 0, 3, 4, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 2, 3, 1, 4), (0, 0, 1, 2, 3, 4), (1, 0, 3, 2, 1, 4), (0, 0, 1, 2, 3, 4), (3, 0, 2, 3, 1, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 0, 2, 1, 3, 4), (1, 2, 0, 4, 1, 3), (4, 0, 2, 1, 3, 4), (2, 0, 2, 3, 1, 4), (5, 0, 2, 1, 3, 4), (4, 0, 2, 3, 1, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 0, 3, 1, 2, 4), (2, 0, 3, 2, 1, 4), (5, 0, 3, 1, 2, 4), (1, 3, 0, 4, 1, 2), (4, 0, 3, 1, 2, 4), (4, 0, 3, 2, 1, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (6, 0, 1, 2, 3, 4), (6, 0, 2, 1, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 3, 1, 2, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 1, 2, 0, 3, 4), (0, 0, 1, 2, 3, 4), (2, 1, 3, 0, 2, 4), (0, 0, 1, 2, 3, 4), (6, 1, 0, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 2, 4, 0, 1, 3), (6, 2, 0, 1, 4, 3), (2, 3, 4, 0, 1, 2), (6, 3, 0, 1, 4, 2), (6, 4, 0, 2, 3, 1), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 2, 3, 0, 4), (1, 2, 1, 4, 0, 3), (4, 1, 2, 0, 3, 4), (2, 1, 3, 2, 0, 4), (5, 1, 3, 0, 2, 4), (6, 1, 2, 0, 3, 4), (0, 0, 1, 2, 3, 4),
  (2, 2, 4, 1, 0, 3), (6, 2, 1, 0, 4, 3), (5, 2, 4, 0, 1, 3), (0, 0, 1, 2, 3, 4), (7, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 3, 2, 0, 4), (2, 1, 2, 3, 0, 4), (5, 1, 2, 0, 3, 4), (1, 3, 1, 4, 0, 2), (4, 1, 3, 0, 2, 4), (6, 1, 3, 0, 2, 4), (0, 0, 1, 2, 3, 4),
  (2, 3, 4, 1, 0, 2), (6, 3, 1, 0, 4, 2), (7, 0, 1, 3, 2, 4), (0, 0, 1, 2, 3, 4), (5, 3, 4, 0, 1, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (3, 1, 2, 3, 0, 4), (4, 1, 2, 3, 0, 4), (0, 0, 1, 2, 3, 4), (4, 1, 3, 2, 0, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (6, 4, 1, 2, 3, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 2, 4, 1, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 4, 2, 1, 3), (0, 0, 1, 2, 3, 4), (3, 0, 2, 4, 1, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 2, 1, 4, 3), (1, 2, 0, 3, 1, 4), (4, 0, 2, 1, 4, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 2, 4, 1, 3), (5, 0, 2, 1, 4, 3), (4, 0, 2, 4, 1, 3), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 1, 2, 0, 4, 3), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 2, 3, 0, 1, 4), (6, 2, 0, 1, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 4, 0, 2, 3), (0, 0, 1, 2, 3, 4), (6, 1, 0, 2, 4, 3), (2, 3, 4, 0, 2, 1), (6, 4, 0, 1, 3, 2), (6, 3, 0, 2, 4, 1), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 2, 4, 0, 3), (1, 2, 1, 3, 0, 4), (4, 1, 2, 0, 4, 3), (2, 2, 3, 1, 0, 4), (6, 2, 1, 0, 3, 4), (5, 2, 3, 0, 1, 4), (0, 0, 1, 2, 3, 4),
  (2, 1, 4, 2, 0, 3), (5, 1, 4, 0, 2, 3), (6, 1, 2, 0, 4, 3), (0, 0, 1, 2, 3, 4), (7, 0, 1, 2, 4, 3), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 4, 1, 2, 3), (2, 0, 4, 2, 1, 3), (5, 0, 4, 1, 2, 3),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 4, 0, 3, 1, 2), (4, 0, 4, 1, 2, 3), (4, 0, 4, 2, 1, 3), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 1, 2, 4, 3), (6, 0, 2, 1, 4, 3), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 4, 1, 2, 3), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 4, 2, 0, 3), (2, 1, 2, 4, 0, 3), (5, 1, 2, 0, 4, 3), (2, 3, 4, 1, 2, 0), (6, 4, 1, 0, 3, 2), (7, 0, 1, 4, 2, 3), (0, 0, 1, 2, 3, 4),
  (1, 4, 1, 3, 0, 2), (4, 1, 4, 0, 2, 3), (6, 1, 4, 0, 2, 3), (0, 0, 1, 2, 3, 4), (5, 4, 3, 0, 1, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (3, 1, 2, 4, 0, 3), (4, 1, 2, 4, 0, 3), (0, 0, 1, 2, 3, 4), (6, 3, 1, 2, 4, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (4, 1, 4, 2, 0, 3), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 2, 0, 1, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 2, 3, 4, 1), (0, 0, 1, 2, 3, 4), (4, 0, 2, 3, 4, 1),
  (0, 0, 1, 2, 3, 4), (2, 0, 2, 4, 3, 1), (0, 0, 1, 2, 3, 4), (4, 0, 2, 4, 3, 1), (0, 0, 1, 2, 3, 4), (5, 0, 2, 3, 4, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 2, 1, 0, 3, 4), (0, 2, 0, 1, 3, 4), (3, 2, 0, 1, 3, 4), (1, 2, 3, 0, 1, 4), (5, 2, 0, 1, 3, 4), (3, 2, 0, 3, 1, 4), (0, 0, 1, 2, 3, 4),
  (1, 2, 4, 0, 1, 3), (5, 2, 0, 1, 4, 3), (3, 2, 0, 4, 1, 3), (0, 0, 1, 2, 3, 4), (5, 2, 0, 3, 4, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 2, 3, 4, 0), (1, 2, 3, 1, 0, 4), (5, 2, 1, 0, 3, 4), (1, 3, 2, 4, 0, 1), (6, 2, 3, 0, 1, 4), (4, 2, 3, 0, 1, 4), (0, 0, 1, 2, 3, 4),
  (2, 3, 4, 2, 0, 1), (7, 0, 2, 3, 1, 4), (6, 3, 2, 0, 4, 1), (0, 0, 1, 2, 3, 4), (5, 3, 4, 0, 2, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (4, 1, 2, 3, 4, 0), (3, 2, 1, 3, 0, 4), (0, 0, 1, 2, 3, 4), (4, 2, 3, 1, 0, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (6, 4, 2, 1, 3, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 2, 4, 3, 0), (1, 2, 4, 1, 0, 3), (5, 2, 1, 0, 4, 3), (2, 3, 4, 2, 1, 0), (7, 0, 2, 4, 1, 3), (6, 4, 2, 0, 3, 1), (0, 0, 1, 2, 3, 4),
  (1, 4, 2, 3, 0, 1), (6, 2, 4, 0, 1, 3), (4, 2, 4, 0, 1, 3), (0, 0, 1, 2, 3, 4), (5, 4, 3, 0, 2, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (4, 1, 2, 4, 3, 0), (3, 2, 1, 4, 0, 3), (0, 0, 1, 2, 3, 4), (6, 3, 2, 1, 4, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (4, 2, 4, 1, 0, 3), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (5, 1, 2, 3, 4, 0), (5, 2, 1, 3, 4, 0), (0, 0, 1, 2, 3, 4), (5, 3, 4, 1, 2, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (5, 4, 3, 1, 2, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 3, 4, 1, 2),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 0, 4, 3, 1, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (3, 0, 3, 4, 1, 2),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 1, 3, 0, 4, 2), (2, 2, 3, 0, 4, 1), (6, 3, 0, 1, 2, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 4, 0, 3, 2), (2, 2, 4, 0, 3, 1), (6, 4, 0, 1, 2, 3), (0, 0, 1, 2, 3, 4), (6, 1, 0, 3, 4, 2), (6, 2, 0, 3, 4, 1), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 3, 1, 4, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 3, 0, 2, 1, 4), (4, 0, 3, 1, 4, 2),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 3, 4, 1, 2), (5, 0, 3, 1, 4, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (4, 0, 3, 4, 1, 2), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 3, 4, 0, 2), (2, 2, 3, 1, 4, 0), (6, 3, 1, 0, 2, 4), (1, 3, 1, 2, 0, 4), (4, 1, 3, 0, 4, 2), (5, 3, 2, 0, 1, 4), (0, 0, 1, 2, 3, 4),
  (2, 1, 4, 3, 0, 2), (5, 1, 4, 0, 3, 2), (7, 0, 1, 3, 4, 2), (0, 0, 1, 2, 3, 4), (6, 1, 3, 0, 4, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 4, 1, 3, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 4, 3, 1, 2), (5, 0, 4, 1, 3, 2),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (1, 4, 0, 2, 1, 3), (4, 0, 4, 1, 3, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (4, 0, 4, 3, 1, 2), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 1, 4, 3, 0, 2), (2, 2, 4, 1, 3, 0), (6, 4, 1, 0, 2, 3), (2, 1, 3, 4, 0, 2), (5, 1, 3, 0, 4, 2), (7, 0, 1, 4, 3, 2), (0, 0, 1, 2, 3, 4),
  (1, 4, 1, 2, 0, 3), (4, 1, 4, 0, 3, 2), (5, 4, 2, 0, 1, 3), (0, 0, 1, 2, 3, 4), (6, 1, 4, 0, 3, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 1, 3, 4, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 3, 1, 4, 2), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 4, 1, 3, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (3, 1, 3, 4, 0, 2), (6, 2, 1, 3, 4, 0), (0, 0, 1, 2, 3, 4), (4, 1, 3, 4, 0, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (4, 1, 4, 3, 0, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 3, 2, 4, 1), (0, 0, 1, 2, 3, 4), (1, 3, 0, 1, 2, 4), (0, 0, 1, 2, 3, 4), (4, 0, 3, 2, 4, 1),
  (0, 0, 1, 2, 3, 4), (2, 0, 3, 4, 2, 1), (0, 0, 1, 2, 3, 4), (5, 0, 3, 2, 4, 1), (0, 0, 1, 2, 3, 4), (4, 0, 3, 4, 2, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 3, 2, 4, 0), (1, 2, 3, 4, 0, 1), (6, 3, 2, 0, 1, 4), (1, 3, 2, 1, 0, 4), (5, 3, 1, 0, 2, 4), (4, 2, 3, 0, 4, 1), (0, 0, 1, 2, 3, 4),
  (2, 2, 4, 3, 0, 1), (7, 0, 2, 3, 4, 1), (5, 2, 4, 0, 3, 1), (0, 0, 1, 2, 3, 4), (6, 2, 3, 0, 4, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 3, 1, 0, 2, 4), (1, 3, 2, 0, 1, 4), (5, 3, 0, 1, 2, 4), (0, 3, 0, 1, 2, 4), (3, 3, 0, 1, 2, 4), (3, 3, 0, 2, 1, 4), (0, 0, 1, 2, 3, 4),
  (1, 3, 4, 0, 1, 2), (5, 3, 0, 1, 4, 2), (5, 3, 0, 2, 4, 1), (0, 0, 1, 2, 3, 4), (3, 3, 0, 4, 1, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (4, 1, 3, 2, 4, 0), (4, 2, 3, 1, 4, 0), (0, 0, 1, 2, 3, 4), (3, 3, 1, 2, 0, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (6, 4, 3, 1, 2, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 3, 4, 2, 0), (2, 2, 4, 3, 1, 0), (7, 0, 3, 4, 1, 2), (1, 3, 4, 1, 0, 2), (5, 3, 1, 0, 4, 2), (6, 4, 3, 0, 2, 1), (0, 0, 1, 2, 3, 4),
  (1, 4, 3, 2, 0, 1), (6, 3, 4, 0, 1, 2), (5, 4, 2, 0, 3, 1), (0, 0, 1, 2, 3, 4), (4, 3, 4, 0, 1, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (5, 1, 3, 2, 4, 0), (5, 2, 4, 1, 3, 0), (0, 0, 1, 2, 3, 4), (5, 3, 1, 2, 4, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (5, 4, 2, 1, 3, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (4, 1, 3, 4, 2, 0), (6, 2, 3, 1, 4, 0), (0, 0, 1, 2, 3, 4), (3, 3, 1, 4, 0, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (4, 3, 4, 1, 0, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (2, 0, 4, 2, 3, 1), (0, 0, 1, 2, 3, 4), (2, 0, 4, 3, 2, 1), (0, 0, 1, 2, 3, 4), (5, 0, 4, 2, 3, 1),
  (0, 0, 1, 2, 3, 4), (1, 4, 0, 1, 2, 3), (0, 0, 1, 2, 3, 4), (4, 0, 4, 2, 3, 1), (0, 0, 1, 2, 3, 4), (4, 0, 4, 3, 2, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 4, 2, 3, 0), (1, 2, 4, 3, 0, 1), (6, 4, 2, 0, 1, 3), (2, 2, 3, 4, 0, 1), (7, 0, 2, 4, 3, 1), (5, 2, 3, 0, 4, 1), (0, 0, 1, 2, 3, 4),
  (1, 4, 2, 1, 0, 3), (5, 4, 1, 0, 2, 3), (4, 2, 4, 0, 3, 1), (0, 0, 1, 2, 3, 4), (6, 2, 4, 0, 3, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (2, 1, 4, 3, 2, 0), (2, 2, 3, 4, 1, 0), (7, 0, 3, 4, 2, 1), (1, 3, 4, 2, 0, 1), (6, 4, 3, 0, 1, 2), (5, 3, 2, 0, 4, 1), (0, 0, 1, 2, 3, 4),
  (1, 4, 3, 1, 0, 2), (5, 4, 1, 0, 3, 2), (6, 3, 4, 0, 2, 1), (0, 0, 1, 2, 3, 4), (4, 3, 4, 0, 2, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (5, 1, 4, 2, 3, 0), (5, 2, 3, 1, 4, 0), (0, 0, 1, 2, 3, 4), (5, 3, 2, 1, 4, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (5, 4, 1, 2, 3, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (1, 4, 1, 0, 2, 3), (1, 4, 2, 0, 1, 3), (5, 4, 0, 1, 2, 3), (1, 4, 3, 0, 1, 2), (5, 4, 0, 1, 3, 2), (5, 4, 0, 2, 3, 1), (0, 0, 1, 2, 3, 4),
  (0, 4, 0, 1, 2, 3), (3, 4, 0, 1, 2, 3), (3, 4, 0, 2, 1, 3), (0, 0, 1, 2, 3, 4), (3, 4, 0, 3, 1, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (4, 1, 4, 2, 3, 0), (4, 2, 4, 1, 3, 0), (0, 0, 1, 2, 3, 4), (6, 3, 4, 1, 2, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (3, 4, 1, 2, 0, 3), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (4, 1, 4, 3, 2, 0), (6, 2, 4, 1, 3, 0), (0, 0, 1, 2, 3, 4), (4, 3, 4, 1, 2, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (3, 4, 1, 3, 0, 2), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (6, 0, 2, 3, 4, 1), (0, 0, 1, 2, 3, 4), (6, 0, 3, 2, 4, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (6, 0, 4, 2, 3, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (6, 1, 2, 3, 4, 0), (3, 2, 3, 4, 0, 1), (0, 0, 1, 2, 3, 4), (4, 2, 3, 4, 0, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (4, 2, 4, 3, 0, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (6, 1, 3, 2, 4, 0), (4, 2, 3, 4, 1, 0), (0, 0, 1, 2, 3, 4), (3, 3, 2, 4, 0, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (4, 3, 4, 2, 0, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (6, 1, 4, 2, 3, 0), (4, 2, 4, 3, 1, 0), (0, 0, 1, 2, 3, 4), (4, 3, 4, 2, 1, 0), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (3, 4, 2, 3, 0, 1), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4),
  (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4), (0, 0, 1, 2, 3, 4)
]

private def permGet (t : Nat × Nat × Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
  match i with
  | 0 => t.2.1
  | 1 => t.2.2.1
  | 2 => t.2.2.2.1
  | 3 => t.2.2.2.2.1
  | _ => t.2.2.2.2.2

private def entryOk (m : Nat) : Bool :=
  if maskPopCount m > 5 || maskReach m != 31 then true
  else
    let t := isoTable[m]!
    let gid := t.1
    gid < 8 &&
    (List.range 5).all (fun i => permGet t i < 5) &&
    (List.range 5).all (fun i => (List.range 5).all (fun j =>
      (i == j || permGet t i != permGet t j) &&
      (canonEdge gid i j == maskEdge m (permGet t i) (permGet t j))))

private theorem all_entries_ok : ∀ m : Fin 1024, entryOk m.val = true := by
  decide +kernel

private def reachClosedCheck (m : Nat) : Bool :=
  (((maskReach m >>> 0) &&& 1) == 1) &&
  (List.range 5).all (fun u => (List.range 5).all (fun v =>
    if (((maskReach m >>> u) &&& 1) == 1) && maskEdge m u v then
      (((maskReach m >>> v) &&& 1) == 1)
    else true))

private theorem all_reach_closed : ∀ m : Fin 1024, reachClosedCheck m.val = true := by
  decide +kernel

private theorem reach_eq_31_of_all (m : Fin 1024)
    (hall : ∀ u : Fin 5, ((maskReach m.val >>> u.val) &&& 1) == 1) :
    maskReach m.val = 31 := by
  have hcheck : ∀ n : Fin 1024,
      ((List.range 5).all (fun u => ((maskReach n.val >>> u) &&& 1) == 1) = true) →
      maskReach n.val = 31 := by decide +kernel
  apply hcheck m
  rw [List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  exact hall ⟨u, hu⟩

lemma bound_5_le5 {Q : Type} (fq : FischerQuandle Q) (d : Fin 5 → Q)
    (hgen : QGenerates Q fq d) (hconn : GenConnected fq d) (hedges : AtMostEdges fq d 5) :
    Nonempty (Q ↪ Fin 72) := by
  classical
  let ebool : Fin 5 → Fin 5 → Bool := fun i j => decide (fq.op (d i) (d j) ≠ d j)
  have hebool_symm : ∀ i j, ebool i j = ebool j i := by
    intro i j
    simp only [ebool, decide_eq_decide]
    constructor
    · intro h hji; exact h (fq.comm_symm hji)
    · intro h hij; exact h (fq.comm_symm hij)
  have hebool_irrefl : ∀ i, ebool i i = false := by
    intro i; simp [ebool, fq.idem]
  let bit (k : Fin 10) : Nat :=
    match k with
    | ⟨0, _⟩ => if ebool 0 1 then 1 else 0
    | ⟨1, _⟩ => if ebool 0 2 then 2 else 0
    | ⟨2, _⟩ => if ebool 0 3 then 4 else 0
    | ⟨3, _⟩ => if ebool 0 4 then 8 else 0
    | ⟨4, _⟩ => if ebool 1 2 then 16 else 0
    | ⟨5, _⟩ => if ebool 1 3 then 32 else 0
    | ⟨6, _⟩ => if ebool 1 4 then 64 else 0
    | ⟨7, _⟩ => if ebool 2 3 then 128 else 0
    | ⟨8, _⟩ => if ebool 2 4 then 256 else 0
    | ⟨9, _⟩ => if ebool 3 4 then 512 else 0
  let mVal : Nat := ∑ k : Fin 10, bit k
  have hm_lt : mVal < 1024 := by
    have hle : ∀ k : Fin 10, bit k ≤ 2 ^ k.val := by
      intro k; fin_cases k <;> dsimp [bit] <;> split_ifs <;> omega
    have hsum : mVal ≤ ∑ k : Fin 10, 2 ^ k.val := Finset.sum_le_sum (fun k _ => hle k)
    have h1023 : (∑ k : Fin 10, 2 ^ k.val) = 1023 := by decide
    omega
  let m : Fin 1024 := ⟨mVal, hm_lt⟩
  have hmask_eq : ∀ i j : Fin 5, maskEdge m.val i.val j.val = ebool i j := by
    have hbit_extract : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
        let mv := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
                  (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
                  (if b9 then 512 else 0)
        maskEdge mv 0 1 = b0 ∧ maskEdge mv 0 2 = b1 ∧ maskEdge mv 0 3 = b2 ∧ maskEdge mv 0 4 = b3 ∧
        maskEdge mv 1 2 = b4 ∧ maskEdge mv 1 3 = b5 ∧ maskEdge mv 1 4 = b6 ∧
        maskEdge mv 2 3 = b7 ∧ maskEdge mv 2 4 = b8 ∧ maskEdge mv 3 4 = b9 := by decide +kernel
    have hmv : m.val = (if ebool 0 1 then 1 else 0) + (if ebool 0 2 then 2 else 0) +
        (if ebool 0 3 then 4 else 0) + (if ebool 0 4 then 8 else 0) +
        (if ebool 1 2 then 16 else 0) + (if ebool 1 3 then 32 else 0) +
        (if ebool 1 4 then 64 else 0) + (if ebool 2 3 then 128 else 0) +
        (if ebool 2 4 then 256 else 0) + (if ebool 3 4 then 512 else 0) := by
      change (∑ k : Fin 10, bit k) = _
      simp [Fin.sum_univ_succ, bit]; omega
    have hmsym : ∀ (n : Nat) (i j : Fin 5), maskEdge n i.val j.val = maskEdge n j.val i.val := by
      intro n i j; fin_cases i <;> fin_cases j <;> simp [maskEdge, pairBit]
    have h10 := hbit_extract (ebool 0 1) (ebool 0 2) (ebool 0 3) (ebool 0 4)
      (ebool 1 2) (ebool 1 3) (ebool 1 4) (ebool 2 3) (ebool 2 4) (ebool 3 4)
    rw [← hmv] at h10
    intro i j
    fin_cases i <;> fin_cases j
    · simp [maskEdge, hebool_irrefl]
    · exact h10.1
    · exact h10.2.1
    · exact h10.2.2.1
    · exact h10.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.1
    · simp [maskEdge, hebool_irrefl]
    · exact h10.2.2.2.2.1
    · exact h10.2.2.2.2.2.1
    · exact h10.2.2.2.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.2.1
    · simp [maskEdge, hebool_irrefl]
    · exact h10.2.2.2.2.2.2.2.1
    · exact h10.2.2.2.2.2.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.2.2.2.2.1
    · simp [maskEdge, hebool_irrefl]
    · exact h10.2.2.2.2.2.2.2.2.2
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.2.2.2.2.2.1
    · rw [hmsym, hebool_symm]; exact h10.2.2.2.2.2.2.2.2.2
    · simp [maskEdge, hebool_irrefl]
  have hpop : maskPopCount m.val ≤ 5 := by
    obtain ⟨E, hEcard, hEsub⟩ := hedges
    let S : Finset (Fin 5 × Fin 5) :=
      Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ maskEdge m.val p.1.val p.2.val = true)
    have hSsub : S ⊆ E := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hmask_eq p.1 p.2] at hp
      have hne : fq.op (d p.1) (d p.2) ≠ d p.2 := of_decide_eq_true hp.2
      exact hEsub p.1 p.2 hp.1 hne
    have hScard_eq : S.card = maskPopCount m.val := by
      have hpc : ∀ n : Fin 1024,
          (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ maskEdge n.val p.1.val p.2.val = true)).card =
          maskPopCount n.val := by decide +kernel
      exact hpc m
    have hle : S.card ≤ E.card := Finset.card_le_card hSsub
    omega
  have hreach : maskReach m.val = 31 := by
    have hrc := all_reach_closed m
    simp only [reachClosedCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrc
    apply reach_eq_31_of_all m
    intro u
    by_contra hu
    have h0 : ((maskReach m.val >>> (0 : Fin 5).val) &&& 1) == 1 := hrc.1
    obtain ⟨i, j, hi, hj, hne⟩ := hconn (fun v => ((maskReach m.val >>> v.val) &&& 1) == 1) ⟨0, h0⟩ ⟨u, hu⟩
    have he : maskEdge m.val i.val j.val = true := by
      rw [hmask_eq i j]; simp [ebool, hne]
    have hstep := hrc.2 i.val i.isLt j.val j.isLt
    simp only [hi, he, Bool.and_self, ite_true] at hstep
    exact hj hstep
  have hok := all_entries_ok m
  have hcond : (maskPopCount m.val > 5 || maskReach m.val != 31) = false := by
    simp [hreach]; omega
  simp only [entryOk, hcond, Bool.false_eq_true, ite_false, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  let t := isoTable[m.val]!
  have hgid_lt : t.1 < 8 := hok.1.1
  have hperm_lt : ∀ i : Fin 5, permGet t i.val < 5 := fun i => hok.1.2 i.val i.isLt
  let pf : Fin 5 → Fin 5 := fun i => ⟨permGet t i.val, hperm_lt i⟩
  have hpf_inj : Function.Injective pf := by
    intro i j hij
    have hv : permGet t i.val = permGet t j.val := congrArg Fin.val hij
    have h2 := (hok.2 i.val i.isLt j.val j.isLt).1
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    rcases h2 with h2 | h2
    · exact Fin.ext h2
    · exact absurd hv h2
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hpf_inj)
  have he_edge : ∀ i j : Fin 5, canonEdge t.1 i.val j.val = ebool (e i) (e j) := by
    intro i j
    have h2 := (hok.2 i.val i.isLt j.val j.isLt).2
    simp only [beq_iff_eq] at h2
    have hei : (e i).val = permGet t i.val := by simp [e, pf]
    have hej : (e j).val = permGet t j.val := by simp [e, pf]
    rw [h2, ← hei, ← hej, hmask_eq]
  have hrel_comm : ∀ i j : Fin 5, canonEdge t.1 i.val j.val = false →
      fq.op ((d ∘ e) i) ((d ∘ e) j) = (d ∘ e) j := by
    intro i j hc
    have hb : ebool (e i) (e j) = false := (he_edge i j).symm.trans hc
    simp only [ebool, decide_eq_false_iff_not, not_not] at hb
    exact hb
  have hrel_symm : ∀ i j : Fin 5, canonEdge t.1 i.val j.val = true →
      fq.op ((d ∘ e) i) ((d ∘ e) j) = fq.op ((d ∘ e) j) ((d ∘ e) i) := by
    intro i j hs
    have hb : ebool (e i) (e j) = true := (he_edge i j).symm.trans hs
    simp only [ebool, decide_eq_true_eq] at hb
    exact (fq.fischer (d (e i)) (d (e j))).resolve_left hb
  have hg : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 ∨ t.1 = 7 := by omega
  rcases hg with h | h | h | h | h | h | h | h
  · exact case_5_G00 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_symm 0 1 (by rw [h]; decide)) (hrel_symm 0 2 (by rw [h]; decide)) (hrel_symm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_comm 1 2 (by rw [h]; decide)) (hrel_comm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_comm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G01 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_symm 0 1 (by rw [h]; decide)) (hrel_comm 0 2 (by rw [h]; decide)) (hrel_symm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_comm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_comm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G02 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_comm 0 1 (by rw [h]; decide)) (hrel_symm 0 2 (by rw [h]; decide)) (hrel_comm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_symm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_comm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G03 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_symm 0 1 (by rw [h]; decide)) (hrel_symm 0 2 (by rw [h]; decide)) (hrel_symm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_comm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_comm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G04 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_symm 0 1 (by rw [h]; decide)) (hrel_symm 0 2 (by rw [h]; decide)) (hrel_comm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_symm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_comm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G05 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_comm 0 1 (by rw [h]; decide)) (hrel_symm 0 2 (by rw [h]; decide)) (hrel_symm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_symm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_comm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G06 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_symm 0 1 (by rw [h]; decide)) (hrel_comm 0 2 (by rw [h]; decide)) (hrel_comm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_symm 1 3 (by rw [h]; decide)) (hrel_comm 1 4 (by rw [h]; decide)) (hrel_symm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))
  · exact case_5_G07 fq (d ∘ e) (qgen_reindex fq d e hgen) (hrel_comm 0 1 (by rw [h]; decide)) (hrel_comm 0 2 (by rw [h]; decide)) (hrel_symm 0 3 (by rw [h]; decide)) (hrel_symm 0 4 (by rw [h]; decide)) (hrel_symm 1 2 (by rw [h]; decide)) (hrel_comm 1 3 (by rw [h]; decide)) (hrel_symm 1 4 (by rw [h]; decide)) (hrel_symm 2 3 (by rw [h]; decide)) (hrel_comm 2 4 (by rw [h]; decide)) (hrel_comm 3 4 (by rw [h]; decide))

end OMA.P_mo_487456_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_487456_R1_H3_R1_H3_R1_H2_R1.H2 :=
  fun _ op d idem invol ldist fischer hgen hconn hedges =>
    OMA.P_mo_487456_R1_H3_R1_H3_R1_H2_R1_H2.bound_5_le5 ⟨op, idem, invol, ldist, fischer⟩ d hgen hconn hedges
