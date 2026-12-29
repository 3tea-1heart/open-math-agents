import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386054
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383816
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- Three exclusive neighbors on each side. With at most three high
   vertices, sum the cuts at single columns. With four, split the
   residual graph into independent sets of sizes three and four. -/
open Finset
namespace ThreeApart

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {A C B H S T U V X Y R K P Q D W I J Z E N : Finset (Fin 23)} {k : ℕ} {u v x y z i j : Fin 23}

/- The high vertices are exactly the vertices of degree nine.
   We work with the neighborhoods as finite sets, allowing equal ones. -/
abbrev hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) := (F.neighborFinset x ∩ T).card

abbrev mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) := ∑ x ∈ S, hits F x T

abbrev indep (F : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y

abbrev traceOn (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) := F.neighborFinset x ∩ T

abbrev loss (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) := ∑ x ∈ U, (8 - F.degree x)

abbrev nine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H I : Finset (Fin 23)) := ∃ x ∈ H, F.neighborFinset x = I

abbrev holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) := X.card * Y.card - mass F X Y

structure World (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (H : Finset (Fin 23))
    (k : ℕ) : Prop where
  tf : F.CliqueFree 3
  lo : 88 ≤ F.edgeFinset.card
  sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z
  cut : ∀ S : Finset (Fin 23), mass F S Sᶜ + 20 ≤ F.edgeFinset.card
  alpha : ∀ I, indep F I → I.card ≤ 9
  hi : ∀ x, x ∈ H ↔ F.degree x = 9
  ih : indep F H
  top : ∀ x ∈ Hᶜ, F.degree x ≤ 8
  pay : 9 * H.card + 20 ≤ F.edgeFinset.card
  cap : H.card ≤ 4
  far : ∀ a ∈ H, ∀ b ∈ H, (F.neighborFinset a \ F.neighborFinset b).card ≤ k
  links : ∀ a ∈ H, ∀ b ∈ H,
    8 * (F.neighborFinset a \ F.neighborFinset b).card + F.edgeFinset.card ≤
      92 + H.card + 2 * mass F (F.neighborFinset a \ F.neighborFinset b)
        (F.neighborFinset b \ F.neighborFinset a)
  pos : 1 ≤ k
  sep : k = 3

lemma sym_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) : mass F S T = mass F T S := sum_flip F S T

lemma hits_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (B : Finset (Fin 23)) : hits F x B ≤ B.card :=
  card_le_card inter_subset_right

lemma mass_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B : Finset (Fin 23)) : mass F A B ≤ A.card * B.card := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => hits_le F x B

lemma intersect_add (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (sub : S ⊆ C) :
    hits F x S + hits F x (C \ S) = hits F x C := by
  let T := C \ S
  have dis : Disjoint S T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have all : S ∪ T = C := union_sdiff_of_subset sub
  have dsp : Disjoint (F.neighborFinset x ∩ S) (F.neighborFinset x ∩ T) :=
    dis.mono inter_subset_right inter_subset_right
  unfold hits
  rw [← card_union_of_disjoint dsp,
    ← inter_union_distrib_left,all]

lemma cap_sum {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (hi : ∀ x ∈ I, f x ≤ u) : (∑ x ∈ I, f x) ≤ I.card*u := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum hi

lemma floor_sum {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (lo : ∀ x ∈ I, u ≤ f x) : I.card*u ≤ ∑ x ∈ I, f x := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum lo

lemma eq_at_bound {S : Finset (Fin 23)} {f : Fin 23 → ℕ} {u : ℕ}
    (hi : ∀ x ∈ S, f x ≤ u) (lo : S.card*u ≤ ∑ x ∈ S, f x) {z} (hz : z ∈ S) :
    f z = u := by
  by_contra fail
  have lt : (∑ x ∈ S, f x) < ∑ _x ∈ S, u :=
    sum_lt_sum hi ⟨z,hz,lt_of_le_of_ne (hi z hz) fail⟩
  rw [sum_const,smul_eq_mul] at lt
  omega

lemma hit_mono (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] {x : Fin 23}
    (sub : S ⊆ T) : hits F x S ≤ hits F x T :=
  card_le_card (inter_subset_inter (Subset.refl _) sub)

lemma zero_iff (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) :
    hits F x T = 0 ↔ ∀ y ∈ T, ¬ F.Adj x y := by
  constructor
  · intro no y hy e
    have pos : 0 < hits F x T :=
      card_pos.mpr ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e,hy⟩⟩
    omega
  intro hi
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  exact hi y (mem_inter.mp hy).2 ((F.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)

lemma hit_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    {x : Fin 23} (pos : 0 < hits F x S) :
    ∃ z ∈ S, z ∈ F.neighborFinset x := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

lemma hits_insert (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    {T : Finset (Fin 23)} {z} (nz : z ∉ T) (x : Fin 23) :
    hits F x (insert z T) = hits F x T + (if F.Adj x z then 1 else 0) := by
  by_cases e : F.Adj x z
  · have eq : F.neighborFinset x ∩ insert z T = insert z (F.neighborFinset x ∩ T) := by
      ext y
      simp only [mem_insert, mem_inter,mem_neighborFinset]
      by_cases a : y = z
      · simp [a,e]
      simp [a]
    unfold hits
    rw [eq,card_insert_of_notMem (fun a => nz (mem_inter.mp a).2), if_pos e]
  have eq : F.neighborFinset x ∩ insert z T = F.neighborFinset x ∩ T := by
    ext y
    by_cases a : y = z
    · simp [a,mem_neighborFinset,e]
    simp [a]
  unfold hits
  rw [eq,if_neg e,add_zero]

lemma indep_add {F : SimpleGraph (Fin 23)} {T : Finset (Fin 23)} (free : indep F T)
    {z} (empty : ∀ x ∈ T, ¬ F.Adj z x) : indep F (insert z T) := by
  intro x hx y hy xy
  rcases mem_insert.mp hx with rfl|a
  · rcases mem_insert.mp hy with rfl|b
    · exact xy.ne rfl
    · exact empty y b xy
  rcases mem_insert.mp hy with rfl|b
  · exact empty x a xy.symm
  exact free x a y b xy

lemma indep_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    {T : Finset (Fin 23)} (hi : indep F T) {x} (hx : x ∈ T) : hits F x T = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact hi x hx y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma indep_cross (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : S ⊆ C) (hi : indep F S) : mass F S (C \ S) = mass F S C := by
  refine sum_congr rfl fun x hx => ?_
  simpa only [indep_hits F hi hx, zero_add] using intersect_add F x sub

lemma hit_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (d : Disjoint U V) :
    hits F x (U ∪ V) = hits F x U + hits F x V := by
  unfold hits
  rw [inter_union_distrib_left,card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right)]

lemma msplit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (sub : S ⊆ H) :
    mass F (H \ S) T + mass F S T = mass F H T := sum_sdiff sub

lemma msplit' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (sub : S ⊆ H) :
    mass F T (H \ S) + mass F T S = mass F T H := by
  rw [show mass F T (H \ S) = mass F (H \ S) T from sum_flip F _ _,
    show mass F T S = mass F S T from sum_flip F _ _,
    show mass F T H = mass F H T from sum_flip F _ _]
  exact msplit F T sub

lemma sum_sub_le {I J : Finset (Fin 23)} {f : Fin 23 → ℕ} (sub : I ⊆ J) :
    (∑ i ∈ I, f i) ≤ ∑ i ∈ J, f i :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _

lemma term_le_sum {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {i} (hi : i ∈ I) :
    f i ≤ ∑ x ∈ I, f x := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi

lemma pair_sum_le {I : Finset (Fin 23)} {f : Fin 23 → ℕ} {i j}
    (hi : i ∈ I) (hj : j ∈ I) (ne : j ≠ i) : f i + f j ≤ ∑ k ∈ I, f k := by
  rw [← add_sum_erase _ _ hi]
  exact Nat.add_le_add_left (term_le_sum (mem_erase.mpr ⟨ne,hj⟩)) _

lemma ind_account (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : U ⊆ C) (ind : indep F U) :
    mass F (C \ U) (C \ U) + 2 * mass F U C = mass F C C := by
  have dis : Disjoint U (C \ U) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have eq := inside_join F U (C \ U) dis
  rw [union_sdiff_of_subset sub,inside_zero F U ind,zero_add] at eq
  change mass F C C = mass F (C \ U) (C \ U) + 2 * mass F U (C \ U) at eq
  rw [indep_cross F sub ind] at eq
  exact eq.symm

lemma sum_top {I : Finset (Fin 23)} {P : Fin 23 → Prop} [DecidablePred P] :
    (∑ i ∈ I, if P i then 1 else 0) = (I.filter P).card := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

lemma mass_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (d : Disjoint X Y) (T : Finset (Fin 23)) :
    mass F (X ∪ Y) T = mass F X T + mass F Y T := sum_union d

lemma mass_join' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (d : Disjoint X Y) :
    mass F T (X ∪ Y) = mass F T X + mass F T Y := by
  rw [sym_mass F T,mass_join F d,sym_mass F X,sym_mass F Y]

lemma mass_insert (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] {w} (nw : w ∉ U)
    (V : Finset (Fin 23)) : mass F (insert w U) V = hits F w V + mass F U V := by
  exact sum_insert nw

lemma mass_zero (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (ui : indep F U) : mass F U U = 0 := inside_zero F U ui

lemma join_free {F : SimpleGraph (Fin 23)} (xi : indep F X) (yi : indep F Y)
    (d : ∀ i ∈ X, ∀ j ∈ Y, ¬ F.Adj i j) : indep F (X ∪ Y) := by
  intro i hi j hj
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · exact xi i a j b
  · exact d i a j b
  · exact fun e => d j b i a e.symm
  exact yi i a j b

lemma mem_trace : y ∈ traceOn F x T ↔ F.Adj x y ∧ y ∈ T := by
  rw [traceOn,mem_inter,mem_neighborFinset]

lemma column_side {T : Finset (Fin 23)} (sub : T ⊆ Aᶜ) : Disjoint A T :=
  disjoint_left.mpr fun _ h h' => mem_compl.mp (sub h') h

lemma splits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (S : Finset (Fin 23)) :
    hits F x S + hits F x Sᶜ = F.degree x := by
  have p := card_inter_add_card_sdiff (F.neighborFinset x) S
  rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at p
  exact p

lemma traces_disjoint (tf : F.CliqueFree 3) (e : F.Adj x y) (S : Finset (Fin 23)) :
    Disjoint (traceOn F x S) (traceOn F y S) :=
  (disj_edge F tf e).mono inter_subset_left inter_subset_left

lemma common_free (tf : F.CliqueFree 3) (ex : F.Adj z x) (ey : F.Adj z y) :
    ¬ F.Adj x y := independent_neighbors F tf z x ((F.mem_neighborFinset _ _).mpr ex)
      y ((F.mem_neighborFinset _ _).mpr ey)

lemma trace_ind (tf : F.CliqueFree 3) (x : Fin 23) (S : Finset (Fin 23)) :
    indep F (traceOn F x S) :=
  fun _ hy _ hz => common_free tf (mem_trace.mp hy).1 (mem_trace.mp hz).1

lemma full_hits {S : Finset (Fin 23)} :
    hits F x S = S.card ↔ ∀ z ∈ S, F.Adj x z := by
  constructor
  · intro h z hz
    have eq : traceOn F x S = S := eq_of_subset_of_card_le inter_subset_right h.ge
    exact (mem_trace.mp (show z ∈ traceOn F x S from eq.symm ▸ hz)).1
  intro h
  have eq : traceOn F x S = S := inter_eq_right.mpr (fun z hz =>
    (F.mem_neighborFinset _ _).mpr (h z hz))
  exact congrArg Finset.card eq

lemma trace_subset (e : F.Adj x y) (tf : F.CliqueFree 3) (S : Finset (Fin 23)) :
    traceOn F x S ⊆ S \ traceOn F y S :=
  fun _ h => mem_sdiff.mpr ⟨(mem_trace.mp h).2,
    disjoint_left.mp (traces_disjoint tf e S) h⟩

lemma trace_comp (tf : F.CliqueFree 3) (e : F.Adj x y)
    (s : hits F x S + hits F y S = S.card) :
    traceOn F x S = S \ traceOn F y S := by
  apply eq_of_subset_of_card_le (trace_subset e tf S)
  rw [card_sdiff_of_subset inter_subset_right]
  change S.card - hits F y S ≤ hits F x S
  omega

lemma trace_eq (tf : F.CliqueFree 3) (ex : F.Adj z x) (ey : F.Adj z y)
    (sx : hits F z S + hits F x S = S.card) (sy : hits F z S + hits F y S = S.card) :
    traceOn F x S = traceOn F y S :=
  (trace_comp tf ex.symm (by omega : hits F x S + hits F z S = S.card)).trans
    (trace_comp tf ey.symm (by omega : hits F y S + hits F z S = S.card)).symm

lemma trace_sum {h : Fin 23 → ℕ} {u : ℕ} (e : ∀ i ∈ S, h i = u) :
    (∑ i ∈ S, h i) = S.card * u := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl e

lemma exact_mass {n : ℕ} (e : ∀ i ∈ S, hits F i T = n) :
    mass F S T = S.card * n := trace_sum e

lemma no_mass (none : ∀ i ∈ S, ∀ j ∈ T, ¬ F.Adj i j) :
    mass F S T = 0 := sum_eq_zero fun x hx => (zero_iff F x T).mpr (none x hx)

lemma no_loss (h : loss F S = 0) (t : ∀ x, F.degree x ≤ 8) (hx : x ∈ S) :
    F.degree x = 8 := by
  have p : 8 - F.degree x ≤ loss F S := term_le_sum (f := fun z => 8 - F.degree z) hx
  have := t x
  omega

omit [DecidableRel F.Adj] in
lemma free_part (h : indep F S) (sub : T ⊆ S) : indep F T :=
  fun x hx y hy => h x (sub hx) y (sub hy)

lemma disjoint_complement (A S : Finset (Fin 23)) :
    Disjoint S (A \ S) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a

lemma account (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : U ⊆ S) :
    mass F (S \ U) (S \ U) + 2 * mass F U S = mass F S S + mass F U U := by
  have eq := inside_join F U (S \ U) (disjoint_complement S U)
  rw [union_sdiff_of_subset sub] at eq
  have p := msplit' F U sub
  change mass F S S = mass F U U + mass F (S \ U) (S \ U) + 2*mass F U (S \ U) at eq
  omega

lemma card_split (sub : U ⊆ S) : (S \ U).card + U.card = S.card := by
  rw [card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (card_le_card sub)

lemma edge_split (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (d : Disjoint U V) :
    mass F (U ∪ V) (U ∪ V) = mass F U U + mass F V V + 2 * mass F U V :=
  inside_join F U V d

lemma missing (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :
    holes F X Y + mass F X Y = X.card * Y.card := Nat.sub_add_cancel (mass_le F X Y)

lemma flip_holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :
    holes F X Y = holes F Y X := by rw [holes,holes,sym_mass F X Y,mul_comm]

lemma split_holes (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : P ⊆ X) (Y : Finset (Fin 23)) :
    holes F (X \ P) Y + holes F P Y = holes F X Y := by
  have a := missing F (X \ P) Y
  have b := missing F P Y
  have c := missing F X Y
  have s := msplit F Y sub
  have e := congrArg (fun n => n * Y.card) (card_split sub)
  rw [add_mul] at e
  omega

lemma split_holes' (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X : Finset (Fin 23)) (sub : Q ⊆ Y) :
    holes F X (Y \ Q) + holes F X Q = holes F X Y := by
  rw [flip_holes F X,flip_holes F X Q,flip_holes F X Y]
  exact split_holes F sub X

lemma rectangles (p : P ⊆ X) (q : Q ⊆ Y)
    (none : ∀ i ∈ P, ∀ j ∈ Q, ¬ F.Adj i j) :
    holes F (X \ P) (Y \ Q) + P.card * Q.card ≤ holes F X Y := by
  have x := split_holes F p Y
  have a := split_holes' F (X \ P) q
  have b := split_holes' F P q
  have c := missing F P Q
  rw [no_mass none] at c
  omega

lemma sub_holes (p : P ⊆ X) (q : Q ⊆ Y) :
    holes F P Q ≤ holes F X Y := by
  have := split_holes F p Y
  have := split_holes' F P q
  omega

lemma all_link (a : holes F X Y = 0) (hx : x ∈ X) (hy : y ∈ Y) : F.Adj x y := by
  have m := missing F X Y
  have z : hits F x Y = Y.card := eq_at_bound (fun i (_ : i ∈ X) => hits_le F i Y)
    (show X.card * Y.card ≤ mass F X Y by omega) hx
  exact full_hits.mp z y hy

lemma gap_triangle (tf : F.CliqueFree 3)
    (x : 0 < X.card) (y : 0 < Y.card) (z : 0 < Z.card)
    (ab : holes F X Y = 0) (ac : holes F X Z = 0) (bc : holes F Y Z = 0) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp x
  obtain ⟨j,hj⟩ := card_pos.mp y
  obtain ⟨t,ht⟩ := card_pos.mp z
  exact common_free tf (all_link ab hi hj) (all_link ac hi ht) (all_link bc hj ht)

lemma near_triangle (tf : F.CliqueFree 3)
    (x : X.card = 2) (y : Y.card = 2) (z : Z.card = 2)
    (ab : holes F X Y ≤ 1) (ac : holes F X Z ≤ 1) (bc : holes F Y Z ≤ 1) : False := by
  have m := missing F X Y
  rw [x,y] at m
  obtain ⟨i,hi,c⟩ : ∃ i ∈ X, hits F i Y = 2 := by
    by_contra! no
    have d : mass F X Y ≤ X.card * 1 := by
      apply cap_sum
      intro i hi
      have := hits_le F i Y
      have := no i hi
      omega
    omega
  have a : holes F {i} Z ≤ 1 := (sub_holes (singleton_subset_iff.mpr hi) (Subset.refl Z)).trans ac
  have b := missing F {i} Z
  rw [card_singleton,z] at b
  have w : mass F {i} Z = hits F i Z := sum_singleton _ _
  obtain ⟨j,hj,e⟩ := hit_edge F (by omega : 0 < hits F i Z)
  have f : ∀ l ∈ Y, ∀ t ∈ ({j} : Finset (Fin 23)), ¬ F.Adj l t := by
    intro l hl t ht
    rw [mem_singleton.mp ht]
    exact common_free tf (full_hits.mp (c.trans y.symm) l hl) ((F.mem_neighborFinset _ _).mp e)
  have d := rectangles (Subset.refl Y) (singleton_subset_iff.mpr hj) f
  rw [card_singleton,y] at d
  omega

lemma World.high (w : World F H k) (p : nine F H I) :
    I.card = 9 ∧ I ⊆ Hᶜ ∧ indep F I := by
  obtain ⟨i,hi,rfl⟩ := p
  exact ⟨(card_neighborFinset_eq_degree F i).trans ((w.hi i).mp hi),
    all_outside F H w.ih i hi,independent_neighbors F w.tf i⟩

lemma World.dist (w : World F H k) (p : nine F H I) (q : nine F H J) :
    (I \ J).card = (J \ I).card ∧ (I \ J).card ≤ k ∧
    8 * (I \ J).card + F.edgeFinset.card + 2 * holes F (I \ J) (J \ I) ≤
      92 + H.card + 2 * ((I \ J).card * (I \ J).card) := by
  have a := card_inter_add_card_sdiff I J
  have b := card_inter_add_card_sdiff J I
  rw [(w.high p).1] at a
  rw [(w.high q).1,inter_comm] at b
  have d : (I \ J).card = (J \ I).card := by omega
  have m := missing F (I \ J) (J \ I)
  rw [← d] at m
  obtain ⟨i,hi,rfl⟩ := p
  obtain ⟨j,hj,rfl⟩ := q
  exact ⟨d,w.far i hi j hj,by have := w.links i hi j hj; omega⟩

lemma World.zero (w : World F H k) (p : nine F H I) (q : nine F H J)
    (a : (I \ J).card = 1) : holes F (I \ J) (J \ I) = 0 := by
  have d := (w.dist p q).1
  have m := missing F (I \ J) (J \ I)
  rw [← d,a] at m
  by_contra! no
  have empty : mass F (I \ J) (J \ I) = 0 := by omega
  have pi := (w.high p).2.2
  have qi := (w.high q).2.2
  have free : indep F (I ∪ (J \ I)) := by
    refine join_free pi (free_part qi sdiff_subset) ?_
    intro x hx y hy e
    by_cases h : x ∈ J
    · exact qi x h y (mem_sdiff.mp hy).1 e
    have le : hits F x (J \ I) ≤ mass F (I \ J) (J \ I) :=
      term_le_sum (f := fun z => hits F z (J \ I)) (mem_sdiff.mpr ⟨hx,h⟩)
    exact (zero_iff F x _).mp (by omega) y hy e
  have l := w.alpha _ free
  rw [card_union_of_disjoint (disjoint_complement J I),(w.high p).1,← d,a] at l
  omega

lemma World.bound (w : World F H k) (p : nine F H I) (q : nine F H J) :
    holes F (I \ J) (J \ I) + 1 ≤ (I \ J).card ∨ (I \ J).card = 0 := by
  have a := w.dist p q
  have := w.cap
  have := w.lo
  have := w.pay
  have := w.sep
  have d : (I \ J).card ≤ 3 := by omega
  have s := a.2.2
  rcases show (I \ J).card = 0 ∨ (I \ J).card = 1 ∨ (I \ J).card = 2 ∨ (I \ J).card = 3
    from by omega with r|r|r|r
  · exact Or.inr r
  · exact Or.inl (by rw [w.zero p q r,r])
  · rw [r] at s
    omega
  rw [r] at s
  omega

lemma World.budget (w : World F H k) (p : nine F H I) (q : nine F H J)
    (c : H.card ≤ 4) (s : (I \ J).card ≤ 2) :
    holes F (I \ J) (J \ I) = 0 := by
  have m := missing F (I \ J) (J \ I)
  have a := (w.dist p q).2.2
  have := w.lo
  rcases show (I \ J).card = 0 ∨ (I \ J).card = 1 ∨ (I \ J).card = 2 from by omega with r|r|r
  · rw [r,zero_mul] at m
    omega
  · exact w.zero p q r
  rw [r] at a
  omega

/- The seven cells of three neighborhoods. The single-membership
   cells cannot force a triangle among themselves. -/
abbrev cell (I J A : Finset (Fin 23)) := I \ (J ∪ A)

abbrev twin (I J A : Finset (Fin 23)) := (I ∩ J) \ A

lemma side_cells (I J A : Finset (Fin 23)) :
    (I \ J) \ twin I A J = cell I J A ∧
    twin I A J ⊆ I \ J ∧
    (cell I J A).card + (twin I A J).card = (I \ J).card := by
  have e : (I \ J) \ twin I A J = cell I J A := by
    ext x
    simp only [cell,twin,mem_sdiff,mem_inter,mem_union]
    tauto
  have s : twin I A J ⊆ I \ J := fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  exact ⟨e,s,by rw [← e]; exact card_split s⟩

lemma swap_cell (I J A : Finset (Fin 23)) : cell I J A = cell I A J := by
  rw [cell,cell,union_comm]

lemma swap_twin (I J A : Finset (Fin 23)) : twin I J A = twin J I A := by
  rw [twin,twin,inter_comm]

lemma cell_cost (h : indep F A) (I J : Finset (Fin 23)) :
    holes F (cell I J A) (cell J I A) + (twin I A J).card * (twin J A I).card ≤
    holes F (I \ J) (J \ I) := by
  have u := side_cells I J A
  have v := side_cells J I A
  rw [← u.1,← v.1]
  refine rectangles u.2.1 v.2.1 ?_
  exact fun i hi j hj => h i (mem_inter.mp (mem_sdiff.mp hi).1).2 j
    (mem_inter.mp (mem_sdiff.mp hj).1).2

lemma World.cell_bound (w : World F H k) (p : nine F H I) (q : nine F H J) (r : nine F H A) :
    holes F (cell I J A) (cell J I A) + (twin I A J).card * (twin J A I).card ≤
    (I \ J).card - 1 := by
  apply (cell_cost (w.high r).2.2 I J).trans
  rcases w.bound p q with a|a
  · omega
  have m := missing F (I \ J) (J \ I)
  rw [a,zero_mul] at m
  omega

lemma positive_cells {x y z a b c k l m p q r : ℕ}
    (ka : k ≤ 3) (le : l ≤ k) (me : m ≤ k)
    (u : x + c = k) (v : y + b = k)
    (u' : x + a = l) (v' : z + b = l)
    (u'' : y + a = m) (v'' : z + c = m)
    (n : 1 ≤ a)
    (xy : p + c*b ≤ k-1) (xz : q + a*b ≤ l-1) (yz : r + a*c ≤ m-1) :
    (0 < x ∧ 0 < y ∧ 0 < z ∧ p = 0 ∧ q = 0 ∧ r = 0) ∨
    (x = 2 ∧ y = 2 ∧ z = 2 ∧ p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1) := by
  have bc : 0 < b ∧ 0 < c := by omega
  have low := Nat.mul_le_mul (show 1 ≤ c by omega) (le_refl b)
  have low' := Nat.mul_le_mul (le_refl c) (show 1 ≤ b by omega)
  rw [one_mul] at low
  rw [mul_one] at low'
  have C : c = 1 ∨ c = 2 := by omega
  have B : b = 1 ∨ b = 2 := by omega
  rcases C with rfl|rfl <;> rcases B with rfl|rfl <;> omega

lemma World.core (w : World F H k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) (r : nine F H A) : I ∩ J ⊆ A := by
  by_contra no
  have n : 1 ≤ (twin I J A).card := card_pos.mpr (by
    by_contra em
    apply no
    intro i hi
    by_contra ni
    exact em ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩)
  have f := (side_cells I J A).2.2
  have g := (side_cells J I A).2.2
  have h := (side_cells I A J).2.2
  have t := (side_cells A I J).2.2
  have u := (side_cells J A I).2.2
  have v := (side_cells A J I).2.2
  rw [d] at f
  rw [← (w.dist p q).1,d] at g
  rw [swap_cell] at h
  rw [swap_twin,← (w.dist p r).1] at t
  rw [swap_cell,swap_twin] at u
  rw [swap_cell,swap_twin,← (w.dist q r).1] at v
  have pq := w.cell_bound p q r
  have pr := w.cell_bound p r q
  have qr := w.cell_bound q r p
  rw [d] at pq
  rw [swap_cell I A J,swap_twin A J I] at pr
  rw [swap_cell J A I,swap_cell A J I,swap_twin J I A,swap_twin A I J] at qr
  have s := w.sep
  rcases positive_cells (show k ≤ 3 by omega) (w.dist p r).2.1 (w.dist q r).2.1
      f g h t u v n pq pr qr with a|a
  · exact gap_triangle w.tf a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  exact near_triangle w.tf a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

/- The common columns C, the other active vertices P and the
   residual graph Z. The side opposite C ∪ P is H ∪ Z. -/
structure Board (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z : Finset (Fin 23)) (k : ℕ) : Prop extends World F H k where
  live : H.Nonempty
  cc : C.card + k = 9
  cp : Disjoint C P
  common : ∀ i ∈ H, C ⊆ F.neighborFinset i
  active : ∀ i, i ∈ C ∪ P ↔ ∃ z ∈ H, F.Adj z i
  rest : Z = (C ∪ P)ᶜ \ H

lemma World.board (w : World F H k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) : ∃ P Z, Board F H (I ∩ J) P Z k := by
  let C := I ∩ J
  let S := H.biUnion (fun x => F.neighborFinset x)
  have m : ∀ i, i ∈ S ↔ ∃ z ∈ H, F.Adj z i := by
    intro i
    simp [S,mem_neighborFinset]
  have c : ∀ i ∈ H, C ⊆ F.neighborFinset i :=
    fun i hi => w.core p q d ⟨i,hi,rfl⟩
  have n : H.Nonempty := by obtain ⟨i,hi,_⟩ := p; exact ⟨i,hi⟩
  have sub : C ⊆ S := by
    obtain ⟨i,hi⟩ := n
    exact fun z hz => (m z).mpr ⟨i,hi,(F.mem_neighborFinset i z).mp (c i hi hz)⟩
  have b := card_inter_add_card_sdiff I J
  rw [d,(w.high p).1] at b
  refine ⟨S \ C,_,w,n,b,disjoint_complement S C,c,?_,rfl⟩
  rw [union_sdiff_of_subset sub]
  exact m

lemma Board.right (h : Board F H C P Z k) : C ∪ P ⊆ Hᶜ := by
  intro i hi
  obtain ⟨z,hz,a⟩ := (h.active i).mp hi
  exact mem_compl.mpr (fun b => h.ih z hz i b a)

lemma Board.dh (h : Board F H C P Z k) : Disjoint H (C ∪ P) := column_side h.right

lemma Board.nc (h : Board F H C P Z k) : H ⊆ (C ∪ P)ᶜ :=
  fun _ a => mem_compl.mpr (disjoint_left.mp h.dh a)

lemma Board.side (h : Board F H C P Z k) : H ∪ Z = (C ∪ P)ᶜ := by
  rw [h.rest,union_sdiff_of_subset h.nc]

lemma Board.dz (h : Board F H C P Z k) : Disjoint H Z := by
  rw [h.rest]
  exact disjoint_complement _ _

lemma Board.low (h : Board F H C P Z k) : Z ⊆ Hᶜ :=
  fun _ a => mem_compl.mpr (disjoint_right.mp h.dz a)

lemma Board.inactive (h : Board F H C P Z k) (hz : z ∈ Z) : z ∉ C ∪ P := by
  rw [h.rest] at hz
  exact mem_compl.mp (mem_sdiff.mp hz).1

lemma Board.sz (h : Board F H C P Z k) :
    H.card + Z.card + C.card + P.card = 23 := by
  have w := congrArg Finset.card h.side
  rw [card_union_of_disjoint h.dz,card_compl,Fintype.card_fin,card_union_of_disjoint h.cp] at w
  have u := card_le_univ (C ∪ P)
  rw [Fintype.card_fin,card_union_of_disjoint h.cp] at u
  omega

lemma Board.noh (h : Board F H C P Z k) (hz : z ∈ Z) (hi : i ∈ H) : ¬ F.Adj z i :=
  fun e => h.inactive hz ((h.active z).mpr ⟨i,hi,e.symm⟩)

lemma Board.noC (h : Board F H C P Z k) (hx : x ∈ C) (hy : y ∈ C ∪ P) :
    ¬ F.Adj x y := by
  obtain ⟨i,hi,e⟩ := (h.active y).mp hy
  exact common_free h.tf ((F.mem_neighborFinset _ _).mp (h.common i hi hx)) e

lemma Board.ci (h : Board F H C P Z k) : indep F C :=
  fun _ hx _ hy => h.noC hx (mem_union_left _ hy)

lemma Board.pi (h : Board F H C P Z k) (s : I ⊆ P) (f : indep F I) :
    I.card ≤ k := by
  have free := join_free h.ci f (fun _ hx _ hy => h.noC hx (mem_union_right _ (s hy)))
  have ub := h.alpha _ free
  rw [card_union_of_disjoint (h.cp.mono_right s)] at ub
  have := h.cc
  omega

lemma total_degree (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S T : Finset (Fin 23)) :
    mass F S T + mass F S Tᶜ = ∑ x ∈ S, F.degree x := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => splits F x T

lemma whole_graph (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (S : Finset (Fin 23)) :
    mass F S S + mass F Sᶜ Sᶜ + 2 * mass F S Sᶜ = 2 * F.edgeFinset.card := by
  have p := total_degree F S S
  have q := total_degree F Sᶜ S
  rw [sym_mass F Sᶜ S] at q
  have m := sum_add_sum_compl S (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at m
  omega

lemma World.min_cost (w : World F H k) (s : Sᶜ = T) :
    40 ≤ mass F S S + mass F T T := by
  have q := whole_graph F S
  have u := w.cut S
  rw [s] at q u
  omega

lemma Board.price (h : Board F H C P Z k) :
    40 ≤ mass F P P + mass F Z Z ∧
    mass F P P + 18 * H.card + 2 * (∑ z ∈ Z, F.degree z) =
      2 * F.edgeFinset.card + mass F Z Z := by
  have a : mass F (C ∪ P) (C ∪ P) = mass F P P := by
    have e : mass F C P = 0 := no_mass (fun _ hx _ hy => h.noC hx (mem_union_right _ hy))
    rw [edge_split F h.cp,mass_zero F h.ci,e]
    omega
  have zero : mass F Z H = 0 := no_mass (fun _ a _ b => h.noh a b)
  have b : mass F (H ∪ Z) (H ∪ Z) = mass F Z Z := by
    rw [edge_split F h.dz,mass_zero F h.ih,sym_mass F H Z,zero]
    omega
  have c := h.min_cost h.side.symm
  have q := whole_graph F (C ∪ P)
  have u := total_degree F (H ∪ Z) (C ∪ P)
  have d : (∑ i ∈ H, F.degree i) = H.card * 9 := trace_sum fun i hi => (h.hi i).mp hi
  rw [← h.side,sym_mass F (H ∪ Z) (C ∪ P),b,sum_union h.dz,d] at u
  rw [← h.side,a,b] at q
  rw [a,b] at c
  omega

lemma Board.split_v (h : Board F H C P Z k) (x : Fin 23) :
    hits F x C + hits F x P + hits F x H + hits F x Z = F.degree x := by
  have b := splits F x (C ∪ P)
  rw [← h.side,hit_join F x h.cp,hit_join F x h.dz] at b
  omega

lemma Board.dep (h : Board F H C P Z k) (hx : x ∈ Z) : hits F x H = 0 :=
  (zero_iff F x H).mpr fun _ a => h.noh hx a

lemma Board.small_v (h : Board F H C P Z k) (hx : x ∈ Z) : F.degree x ≤ 8 :=
  h.top x (h.low hx)

lemma Board.hits_c (h : Board F H C P Z k) (hx : x ∈ C) :
    hits F x H = H.card := by
  apply full_hits.mpr
  intro i hi
  exact ((F.mem_neighborFinset _ _).mp (h.common i hi hx)).symm

lemma Board.column (h : Board F H C P Z k) (hx : x ∈ C) :
    F.neighborFinset x = H ∪ traceOn F x Z := by
  ext i
  rw [mem_neighborFinset,mem_union,mem_trace]
  constructor
  · intro e
    by_cases a : i ∈ H
    · exact Or.inl a
    have m : i ∈ (C ∪ P)ᶜ := mem_compl.mpr (fun b => h.noC hx b e)
    rw [← h.side] at m
    exact Or.inr ⟨e,(mem_union.mp m).resolve_left a⟩
  rintro (a|a)
  · exact full_hits.mp (h.hits_c hx) i a
  exact a.1

lemma Board.coldeg (h : Board F H C P Z k) (hx : x ∈ C) :
    F.degree x = H.card + hits F x Z := by
  rw [← card_neighborFinset_eq_degree,h.column hx,
    card_union_of_disjoint (h.dz.mono_right inter_subset_right)]

lemma Board.maximal (h : Board F H C P Z k) (hx : x ∈ C) (hi : i ∈ Z)
    (miss : ¬ F.Adj x i) : ∃ j ∈ traceOn F x Z, F.Adj i j := by
  have ne : x ≠ i := by rintro rfl; exact h.inactive hi (mem_union_left _ hx)
  obtain ⟨j,a,b⟩ := h.sat x i ne miss
  have d := (F.mem_neighborFinset _ _).mpr a
  rw [h.column hx] at d
  exact ⟨j,(mem_union.mp d).resolve_left (fun s => h.noh hi s b),b⟩

lemma Board.pure (h : Board F H C P Z k) (hx : x ∈ C)
    (s : I ⊆ Z) (f : indep F I) (q : traceOn F x Z ⊆ I) :
    traceOn F x Z = I := by
  apply Subset.antisymm q
  intro i hi
  refine mem_trace.mpr ⟨?_,s hi⟩
  by_contra miss
  obtain ⟨j,hj,e⟩ := h.maximal hx (s hi) miss
  exact f i hi j (q hj) e

lemma change_sides (e : Aᶜ = B) (s : U ⊆ A) (t : I ⊆ B) :
    ((A \ U) ∪ I)ᶜ = (B \ I) ∪ U := by
  subst B
  ext i
  have a : i ∈ U → i ∈ A := fun u => s u
  have b : i ∈ I → i ∉ A := fun u => mem_compl.mp (t u)
  simp only [mem_compl,mem_union,mem_sdiff]
  tauto

lemma World.exchange (w : World F H k) (s : U ⊆ A) (t : I ⊆ B) (e : Aᶜ = B)
    (f : indep F U) (g : indep F I) :
    40 + 4 * (mass F U A + mass F I B) + 4 * mass F U I ≤
      mass F A A + mass F B B + 2 * (∑ z ∈ U, F.degree z) + 2 * (∑ z ∈ I, F.degree z) := by
  have d : Disjoint A B := column_side (show B ⊆ Aᶜ from e.ge)
  have a := w.min_cost (change_sides e s t)
  rw [edge_split F (d.mono sdiff_subset t),edge_split F (d.symm.mono sdiff_subset s),
    mass_zero F f,mass_zero F g] at a
  have b := ind_account F s f
  have c := ind_account F t g
  have h := msplit F I s
  have j := msplit F U t
  rw [sym_mass F I U,sym_mass F B U] at j
  rw [sym_mass F A I] at h
  have u := total_degree F U A
  have i := total_degree F I A
  rw [e] at u i
  omega

lemma no_edges (m : mass F S S = 0) : indep F S := by
  intro i hi
  have n : hits F i S ≤ mass F S S := term_le_sum (f := fun z => hits F z S) hi
  exact (zero_iff F i S).mp (by omega)

lemma edge_exists (m : 0 < mass F S S) : ∃ i ∈ S, ∃ j ∈ S, F.Adj i j := by
  by_contra! no
  have := mass_zero F (show indep F S from no)
  omega

lemma hit_one {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {i j}
    (a : F.Adj i j) : hits F i {j} = 1 :=
  (full_hits.mpr (by simpa using a) : hits F i {j} = _).trans (card_singleton _)

lemma remove_one (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (hi : i ∈ S) :
    mass F (S \ {i}) (S \ {i}) + 2 * hits F i S = mass F S S := by
  have a := ind_account F (singleton_subset_iff.mpr hi) (by simp [indep])
  rw [show mass F {i} S = hits F i S from sum_singleton _ _] at a
  exact a

lemma two_ends (hi : i ∈ S) (hj : j ∈ S) (e : F.Adj i j) :
    2 * (hits F i S + hits F j S) ≤ mass F S S + 2 := by
  have a := remove_one F hi
  have r : j ∈ S \ {i} := mem_sdiff.mpr ⟨hj,fun h => e.ne (mem_singleton.mp h).symm⟩
  have b := remove_one F r
  have c := intersect_add F j (singleton_subset_iff.mpr hi)
  rw [hit_one e.symm] at c
  omega

lemma hit_pos (a : F.Adj i j) (hj : j ∈ S) : 1 ≤ hits F i S :=
  card_pos.mpr ⟨j,mem_trace.mpr ⟨a,hj⟩⟩

lemma one_edge (m : mass F S S ≤ 2) (hi : i ∈ S) (hj : j ∈ S) (e : F.Adj i j) :
    hits F i S = 1 ∧ hits F j S = 1 := by
  have := two_ends hi hj e
  have := hit_pos e hj
  have := hit_pos e.symm hi
  omega

/- Among the three sets of vertices belonging to only one
   neighborhood, a missing edge forces a class of size three. -/
def Scarce (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y : Finset (Fin 23)) :=
  holes F X Y ≤ 1 ∧ (holes F X Y = 0 ∨ 3 ≤ X.card ∨ 3 ≤ Y.card)

lemma Scarce.rev (h : Scarce F X Y) : Scarce F Y X := by
  unfold Scarce at *
  rw [flip_holes]
  omega

lemma Scarce.edge (h : Scarce F X Y) (a : 0 < X.card) (b : 0 < Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, F.Adj x y := by
  by_contra! no
  have t := missing F X Y
  rw [no_mass no] at t
  rcases h with ⟨le,z|x|y⟩
  · have := Nat.mul_pos a b
    omega
  · have := Nat.mul_le_mul x (show 1 ≤ Y.card from b)
    omega
  have := Nat.mul_le_mul (show 1 ≤ X.card from a) y
  omega

lemma Scarce.avoid (tf : F.CliqueFree 3)
    (a : Scarce F X Y) (b : Scarce F X Z) (c : Scarce F Y Z)
    (y : 0 < Y.card) (z : 0 < Z.card) : X.card ≤ 2 := by
  obtain ⟨i,hi,j,hj,e⟩ := c.edge y z
  have neigh (T) (h : Scarce F X T) (v) (hv : v ∈ T) :
      X.card ≤ (F.neighborFinset v ∩ X).card + 1 := by
    have d := sub_holes (F := F) (singleton_subset_iff.mpr hv) (Subset.refl X)
    have m := missing F {v} X
    rw [card_singleton,one_mul] at m
    have w : mass F {v} X = (F.neighborFinset v ∩ X).card := sum_singleton _ _
    have := h.rev.1
    omega
  have := neigh Y a i hi
  have := neigh Z b j hj
  have := meet_bound F tf X e
  omega

lemma Scarce.absurd (tf : F.CliqueFree 3)
    (a : Scarce F X Y) (b : Scarce F X Z) (c : Scarce F Y Z)
    (x : 0 < X.card) (y : 0 < Y.card) (z : 0 < Z.card) : False := by
  have := Scarce.avoid tf a b c y z
  have := Scarce.avoid tf a.rev c b x z
  have := Scarce.avoid tf b.rev c.rev a x y
  exact gap_triangle tf x y z (by have := a.2;omega) (by have := b.2;omega) (by have := c.2;omega)

lemma World.almost (w : World F H k) (p : nine F H I) (q : nine F H J) :
    holes F (I \ J) (J \ I) ≤ 1 := by
  have a := w.dist p q
  have := w.cap
  have := w.sep
  have := w.lo
  by_cases h : (I \ J).card ≤ 2
  · rw [w.budget p q w.cap h]
    decide
  have d := a.2.2
  rw [show (I \ J).card = 3 by omega] at d
  omega

lemma World.scarce (w : World F H k) (p : nine F H I) (q : nine F H J)
    (r : nine F H A) : Scarce F (cell I J A) (cell J I A) := by
  have a := w.almost p q
  have b := cell_cost (w.high r).2.2 I J
  refine ⟨by omega,?_⟩
  by_cases h : (I \ J).card ≤ 2
  · rw [w.budget p q w.cap h] at b
    exact Or.inl (by omega)
  have f := (side_cells I J A).2.2
  have g := (side_cells J I A).2.2
  have := (w.dist p q).1
  by_cases m : holes F (cell I J A) (cell J I A) = 0
  · exact Or.inl m
  have prod : (twin I A J).card * (twin J A I).card = 0 := by omega
  rcases Nat.mul_eq_zero.mp prod with l|l <;> omega

lemma World.two_only (w : World F H k) (p : nine F H I) (q : nine F H J)
    (d : (I \ J).card = k) (r : nine F H A) :
    A = I ∨ A = J := by
  have sub := w.core p q d r
  have na : twin I J A = ∅ := sdiff_eq_empty_iff_subset.mpr sub
  have hi := (side_cells I A J).2.2
  have hj := (side_cells J A I).2.2
  rw [swap_cell,na,card_empty,add_zero] at hi
  rw [swap_cell,swap_twin,na,card_empty,add_zero] at hj
  have f := (side_cells I J A).2.2
  have g := (side_cells J I A).2.2
  have t := (side_cells A I J).2.2
  rw [d] at f
  rw [← (w.dist p q).1,d] at g
  rw [swap_twin,← (w.dist p r).1] at t
  by_contra! no
  have ux : 0 < (cell I J A).card := by
    rw [hi]
    by_contra! n
    have s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero n))
    exact no.1 (eq_of_subset_of_card_le s (by rw [(w.high r).1,(w.high p).1])).symm
  have uy : 0 < (cell J I A).card := by
    rw [hj]
    by_contra! n
    have s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero n))
    exact no.2 (eq_of_subset_of_card_le s (by rw [(w.high r).1,(w.high q).1])).symm
  have xy := w.scarce p q r
  have xz := w.scarce p r q
  have yz := w.scarce q r p
  rw [swap_cell I A J] at xz
  rw [swap_cell J A I,swap_cell A J I] at yz
  have uz : 0 < (cell A I J).card := by
    have b := (cell_cost (w.high r).2.2 I J).trans (w.almost p q)
    have := w.sep
    by_contra! m
    have one : (twin I A J).card = 1 ∨ (twin I A J).card = 2 := by omega
    rcases one with a|a <;> rw [a] at b <;> omega
  exact Scarce.absurd w.tf xy xz yz ux uy uz

/- The two exclusive sides each have three vertices. There is
   at most one missing pair across these sides. -/
structure Matched (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z X Y : Finset (Fin 23)) (k : ℕ) : Prop
    extends Board F H C P Z k where
  cx : X.card = k
  cy : Y.card = k
  d : Disjoint X Y
  pxy : P = X ∪ Y
  fx : indep F X
  fy : indep F Y
  nx : nine F H (C ∪ X)
  ny : nine F H (C ∪ Y)
  two : ∀ i ∈ H, F.neighborFinset i = C ∪ X ∨ F.neighborFinset i = C ∪ Y
  left : holes F X Y ≤ 1

lemma Board.create (h : Board F H (I ∩ J) P Z k)
    (p : nine F H I) (q : nine F H J) (e : (I \ J).card = k) :
    Matched F H (I ∩ J) P Z (I \ J) (J \ I) k := by
  have first : I ∩ J ∪ (I \ J) = I := by
    ext x; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have last : I ∩ J ∪ (J \ I) = J := by
    ext x; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have all : ∀ i ∈ H, F.neighborFinset i = I ∨ F.neighborFinset i = J :=
    fun i hi => h.two_only p q e ⟨i,hi,rfl⟩
  have b := h.dist p q
  refine ⟨h,e,b.1.symm.trans e,?_,?_,free_part (h.high p).2.2 sdiff_subset,
    free_part (h.high q).2.2 sdiff_subset,
    by rw [first]; exact p,by rw [last]; exact q,by rw [first,last]; exact all,
    h.almost p q⟩
  · exact disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
  have eq : I ∩ J ∪ P = I ∪ J := by
    ext i
    rw [h.active,mem_union]
    constructor
    · rintro ⟨z,hz,zi⟩
      have n := (F.mem_neighborFinset _ _).mpr zi
      rcases all z hz with s|s
      · exact Or.inl (s ▸ n)
      exact Or.inr (s ▸ n)
    rcases p with ⟨x,hx,rfl⟩
    rcases q with ⟨y,hy,rfl⟩
    rintro (u|v)
    · exact ⟨x,hx,(F.mem_neighborFinset _ _).mp u⟩
    exact ⟨y,hy,(F.mem_neighborFinset _ _).mp v⟩
  ext i
  have f : i ∈ I ∩ J ∪ P ↔ i ∈ I ∪ J := by rw [eq]
  have v : i ∈ P → i ∉ I ∩ J := fun t => disjoint_right.mp h.cp t
  simp only [mem_inter,mem_union,mem_sdiff] at f v ⊢
  tauto

lemma Matched.rev (h : Matched F H C P Z X Y k) : Matched F H C P Z Y X k :=
  ⟨h.toBoard,h.cy,h.cx,h.d.symm,h.pxy.trans (union_comm _ _),h.fy,h.fx,h.ny,h.nx,
    fun i hi => (h.two i hi).symm,by rw [flip_holes];exact h.left⟩

abbrev sideGroup (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C X : Finset (Fin 23)) := H.filter fun z => F.neighborFinset z = C ∪ X

lemma Matched.activeX (h : Matched F H C P Z X Y k) : X ⊆ P := by
  rw [h.pxy]
  exact subset_union_left

lemma Matched.sideX (h : Matched F H C P Z X Y k) (hx : x ∈ X) :
    x ∈ C ∪ X ∧ x ∉ C ∪ Y := by
  refine ⟨mem_union_right _ hx,fun e => ?_⟩
  exact (mem_union.mp e).elim (disjoint_right.mp h.cp (h.activeX hx))
    (disjoint_left.mp h.d hx)

lemma Matched.group_pos (h : Matched F H C P Z X Y k) :
    1 ≤ (sideGroup F H C X).card := by
  obtain ⟨i,hi,c⟩ := h.nx
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,c⟩⟩

lemma Matched.groups (h : Matched F H C P Z X Y k) :
    Disjoint (sideGroup F H C X) (sideGroup F H C Y) ∧
    sideGroup F H C X ∪ sideGroup F H C Y = H := by
  constructor
  · intro U u v z hz
    obtain ⟨x,hx⟩ := card_pos.mp (h.pos.trans h.cx.ge)
    have a := (h.sideX hx).1
    rw [← (mem_filter.mp (u hz)).2,(mem_filter.mp (v hz)).2] at a
    exact ((h.sideX hx).2 a).elim
  ext i
  simp only [sideGroup,mem_union,mem_filter]
  exact ⟨fun s => s.elim And.left And.left,fun a => (h.two i a).imp (And.intro a) (And.intro a)⟩

lemma Matched.pop (h : Matched F H C P Z X Y k) :
    (sideGroup F H C X).card + (sideGroup F H C Y).card = H.card := by
  rw [← card_union_of_disjoint h.groups.1,h.groups.2]

lemma Matched.onX (h : Matched F H C P Z X Y k) (hx : x ∈ X) :
    traceOn F x H = sideGroup F H C X := by
  ext i
  rw [mem_trace,sideGroup,mem_filter]
  constructor
  · rintro ⟨e,hi⟩
    refine ⟨hi,(h.two i hi).resolve_right fun q => (h.sideX hx).2 ?_⟩
    rw [← q]
    exact (F.mem_neighborFinset _ _).mpr e.symm
  rintro ⟨hi,c⟩
  exact ⟨((F.mem_neighborFinset i x).mp (by rw [c];exact (h.sideX hx).1)).symm,hi⟩

abbrev slack (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (P Z : Finset (Fin 23)) :=
  mass F P P + mass F Z Z - 40

lemma Matched.sizes (h : Matched F H C P Z X Y k) :
    C.card = 6 ∧ P.card = 6 ∧ X.card = 3 ∧ Y.card = 3 ∧ Z.card + H.card = 11 ∧
    2 ≤ H.card := by
  have a : P.card = X.card + Y.card := by rw [h.pxy,card_union_of_disjoint h.d]
  have := h.group_pos
  have := h.rev.group_pos
  have := h.pop
  have := h.cc
  have := h.cx
  have := h.cy
  have := h.sep
  have := h.sz
  omega

lemma Matched.lost (h : Matched F H C P Z X Y k) (s : S ⊆ Z) :
    (∑ i ∈ S, F.degree i) + loss F S = S.card * 8 := by
  rw [loss,← sum_add_distrib]
  exact trace_sum fun i hi => Nat.add_sub_of_le (h.small_v (s hi))

lemma Matched.balance (h : Matched F H C P Z X Y k) :
    mass F X Y + holes F X Y = 9 ∧
    mass F P P = 2 * mass F X Y ∧
    mass F Z Z = 22 + 2 * holes F X Y + slack F P Z ∧
    2*F.edgeFinset.card + slack F P Z + 2*loss F Z + 4*holes F X Y = 172 + 2*H.card ∧
    slack F P Z + 2*loss F Z + 4*holes F X Y + 4 ≤ 2*H.card := by
  obtain ⟨_,_,a,b,c,_⟩ := h.sizes
  have m := missing F X Y
  rw [a,b] at m
  have pp : mass F P P = 2*mass F X Y := by
    rw [h.pxy,edge_split F h.d,mass_zero F h.fx,mass_zero F h.fy,zero_add,zero_add]
  have := h.price
  have := h.lost (Subset.refl _)
  have := h.lo
  unfold slack
  omega

lemma Board.price_at (h : Board F H C P Z k)
    (s : U ⊆ P) (t : I ⊆ Z) (f : indep F U) (g : indep F I) :
    4 * (mass F U P + mass F I Z) + 4 * mass F U I ≤
      slack F P Z + 2 * (∑ z ∈ U, F.degree z) + 2 * (∑ z ∈ I, F.degree z) := by
  have a := h.exchange (s.trans (subset_union_right (s₁ := C)))
    (t.trans (subset_union_right (s₁ := H))) h.side.symm f g
  have e : mass F C P = 0 := no_mass (fun _ hx _ hy => h.noC hx (mem_union_right _ hy))
  have b : mass F H Z = 0 := no_mass (fun _ hx _ hy he => h.noh hy hx he.symm)
  have c : mass F U C = 0 := no_mass (fun _ hx _ hy he => h.noC hy (mem_union_right _ (s hx)) he.symm)
  have d : mass F I H = 0 := no_mass (fun _ hx _ hy => h.noh (t hx) hy)
  rw [edge_split F h.cp,edge_split F h.dz,mass_zero F h.ci,mass_zero F h.ih,
    e,b,mass_join' F U h.cp,mass_join' F I h.dz,c,d] at a
  unfold slack
  omega

lemma Board.single (h : Board F H C P Z k) (hi : i ∈ Z) :
    4 * hits F i Z ≤ slack F P Z + 2 * F.degree i := by
  have a := h.price_at (empty_subset _) (singleton_subset_iff.mpr hi)
    (by simp [indep]) (by simp [indep])
  simp only [mass,sum_empty,sum_singleton] at a
  omega

lemma Matched.row (h : Matched F H C P Z X Y k) (hi : i ∈ Z) :
    hits F i C + hits F i P + hits F i Z = F.degree i ∧
    hits F i P ≤ 3 ∧ F.degree i ≤ 8 ∧ 8 - F.degree i ≤ loss F Z := by
  have m := h.split_v i
  rw [h.dep hi] at m
  have a : hits F i P ≤ k := h.pi inter_subset_right (trace_ind h.tf i P)
  have := h.sep
  exact ⟨by omega,by omega,h.small_v hi,term_le_sum (f := fun z => 8 - F.degree z) hi⟩

/- With at most three high vertices the exclusive sets are complete
   to one another. Keep the two group sizes, even when unequal. -/
structure Light (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z X Y : Finset (Fin 23)) (k : ℕ) : Prop
    extends Matched F H C P Z X Y k where
  few : H.card ≤ 3

abbrev smallRows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z : Finset (Fin 23)) := Z.filter fun i => hits F i C ≤ 3

abbrev weak (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z X : Finset (Fin 23)) := Z.filter fun i => hits F i C ≤ 2 ∧ 0 < hits F i X

abbrev strong (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z X : Finset (Fin 23)) := Z.filter fun i => 4 ≤ hits F i C ∧ 0 < hits F i X

lemma Light.swap (h : Light F H C P Z X Y k) : Light F H C P Z Y X k := ⟨h.rev,h.few⟩

lemma Light.budgetZ (h : Light F H C P Z X Y k) :
    holes F X Y = 0 ∧ mass F Z Z + 2 * loss F Z ≤ 24 ∧
    slack F P Z + 2 * loss F Z ≤ 2 := by
  have := h.few
  have := h.balance
  omega

lemma Light.low_row (h : Light F H C P Z X Y k) (hi : i ∈ Z) :
    4 ≤ hits F i C + hits F i P ∧ hits F i Z ≤ 4 ∧ 7 ≤ F.degree i := by
  have := h.row hi
  have := h.single hi
  have := h.budgetZ
  omega

lemma Matched.pureX (h : Matched F H C P Z X Y k)
    (all : holes F X Y = 0) (pos : 0 < hits F i X) :
    hits F i Y = 0 ∧ hits F i P = hits F i X := by
  obtain ⟨x,hx,e⟩ := hit_edge F pos
  have n : hits F i Y = 0 := (zero_iff F _ _).mpr
    fun _ hy a => common_free h.tf ((F.mem_neighborFinset _ _).mp e) a (all_link all hx hy)
  exact ⟨n,by rw [h.pxy,hit_join F i h.d,n,add_zero]⟩

lemma Matched.xlow (h : Matched F H C P Z X Y k) (hx : x ∈ X) :
    F.degree x ≤ 8 ∧ hits F x C = 0 ∧ hits F x P = hits F x Y ∧
    hits F x H = (sideGroup F H C X).card := by
  have lo := h.top _ (h.right (mem_union_right _ (h.activeX hx)))
  have none : hits F x C = 0 := (zero_iff F x _).mpr
    (fun _ hc e => h.noC hc (mem_union_right _ (h.activeX hx)) e.symm)
  exact ⟨lo,none,by rw [h.pxy,hit_join F x h.d,indep_hits F h.fx hx,zero_add],
    congrArg card (h.onX hx)⟩

lemma Light.upper (h : Light F H C P Z X Y k) :
    mass F X Z + 3 * (sideGroup F H C X).card ≤ 15 := by
  have point (x) (hx : x ∈ X) :
      hits F x Z + (sideGroup F H C X).card ≤ 5 := by
    have := h.xlow hx
    have := h.split_v x
    have t : hits F x Y = Y.card := full_hits.mpr (fun _ hy => all_link h.budgetZ.1 hx hy)
    have := h.sizes
    omega
  have a := cap_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.sizes.2.2.1] at a
  exact a

lemma Matched.other_side (h : Matched F H C P Z X Y k) : (C ∪ Y)ᶜ = X ∪ (H ∪ Z) := by
  rw [h.side,h.pxy]
  ext i
  have a : i ∈ X → i ∉ C := fun hx => disjoint_right.mp h.cp (h.activeX hx)
  have b : i ∈ X → i ∉ Y := fun hx => disjoint_left.mp h.d hx
  simp only [mem_union,mem_compl]
  tauto

lemma Matched.costX (h : Matched F H C P Z X Y k) :
    mass F (X ∪ (H ∪ Z)) (X ∪ (H ∪ Z)) = mass F Z Z +
      2 * (3 * (sideGroup F H C X).card + mass F X Z) := by
  have dis : Disjoint X (H ∪ Z) := by
    rw [h.side]
    exact disjoint_compl_right.mono_left (h.activeX.trans subset_union_right)
  have j : mass F H Z = 0 := no_mass (fun _ u _ v e => h.noh v u e.symm)
  have t : mass F X H = X.card * (sideGroup F H C X).card :=
    exact_mass fun _ b => congrArg card (h.onX b)
  rw [edge_split F dis,edge_split F h.dz,mass_zero F h.fx,mass_zero F h.ih,
    j,mass_join' F X h.dz,t,h.sizes.2.2.1]
  omega

lemma Matched.cutX (h : Matched F H C P Z X Y k) (s : I ⊆ Z) (f : indep F I)
    (none : ∀ i ∈ I, hits F i Y = 0) :
    40 + 2 * (∑ i ∈ I, F.degree i) ≤ mass F Z Z +
      2 * (3 * (sideGroup F H C X).card + mass F X Z) + 4 * mass F I C := by
  have u : I ⊆ X ∪ (H ∪ Z) := s.trans (subset_union_right.trans subset_union_right)
  have a := h.exchange (empty_subset _) u h.other_side (by simp [indep]) f
  have c := total_degree F I (C ∪ Y)
  have fi := (h.high h.ny).2.2
  have nc : mass F I Y = 0 := sum_eq_zero none
  rw [h.other_side,mass_join' F I (h.cp.mono_right h.rev.activeX),nc] at c
  rw [mass_zero F fi,h.costX] at a
  have e (U : Finset (Fin 23)) : mass F ∅ U = 0 := by simp [mass]
  rw [e,e,sum_empty] at a
  omega

lemma weak_small (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C Z X : Finset (Fin 23)) :
    weak F C Z X ⊆ smallRows F C Z := by
  intro i hi
  obtain ⟨z,a,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨z,by omega⟩

lemma Light.charge (h : Light F H C P Z X Y k) (hx : x ∈ X) :
    2 * hits F x (smallRows F C Z) + 2 * hits F x (weak F C Z X) + 8 ≤
      mass F X Z + 3 * (sideGroup F H C X).card := by
  let I := traceOn F x (smallRows F C Z)
  let W := weak F C Z X
  have iz : I ⊆ Z := fun _ hi => (mem_filter.mp (mem_trace.mp hi).2).1
  have no (i) (hi : i ∈ I) : hits F i Y = 0 :=
    (h.pureX h.budgetZ.1 (hit_pos (mem_trace.mp hi).1.symm hx)).1
  have p := h.cutX iz (trace_ind h.tf x _) no
  have a : loss F I ≤ loss F Z := sum_sub_le iz
  have t := h.lost iz
  have m : (∑ i ∈ I, (hits F i C + if i ∈ W then 1 else 0)) ≤ I.card * 3 := by
    refine cap_sum ?_
    intro i hi
    have := (mem_filter.mp (mem_trace.mp hi).2).2
    split
    next hw => have := (mem_filter.mp (show i ∈ weak F C Z X from hw)).2.1; omega
    omega
  have eq : I.filter (fun i => i ∈ W) = traceOn F x W := by
    ext i
    rw [mem_filter,mem_trace (T := W)]
    constructor
    · exact fun a => ⟨(mem_trace.mp a.1).1,a.2⟩
    exact fun a => ⟨mem_trace.mpr ⟨a.1,weak_small F C Z X a.2⟩,a.2⟩
  rw [sum_add_distrib,sum_top,eq] at m
  change mass F I C + hits F x (weak F C Z X) ≤ I.card * 3 at m
  change 2 * I.card + _ + _ ≤ _
  have := h.budgetZ
  omega

lemma Light.weak_in (h : Light F H C P Z X Y k) :
    (weak F C Z X).card * 2 ≤ mass F X (weak F C Z X) := by
  rw [sym_mass]
  apply floor_sum
  intro i hi
  obtain ⟨q,a,b⟩ := mem_filter.mp hi
  have := h.low_row q
  have := h.pureX h.budgetZ.1 b
  omega

lemma Light.weak_one (h : Light F H C P Z X Y k) :
    (weak F C Z X).card ≤ 1 := by
  have a : mass F X (weak F C Z X) ≤ X.card * 1 := by
    apply cap_sum
    intro x hx
    have := h.charge hx
    have := h.upper
    have := hit_mono F (x := x) (weak_small F C Z X)
    omega
  have := h.sizes
  have := h.weak_in
  omega

lemma Matched.cover_sum (h : Matched F H C P Z X Y k) :
    mass F X Z ≤ mass F X (smallRows F C Z) + 3 * (strong F C Z X).card := by
  let L := smallRows F C Z
  let M := strong F C Z X
  have s : L ⊆ Z := filter_subset _ _
  have v : M ⊆ Z \ L := by
    intro i hi
    obtain ⟨z,a,_⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨z,fun r => by have := (mem_filter.mp (show i ∈ smallRows F C Z from r)).2;omega⟩
  have eq : mass F M X = mass F (Z \ L) X := by
    refine sum_subset v ?_
    intro i hi nm
    obtain ⟨z,nl⟩ := mem_sdiff.mp hi
    by_contra! p
    have b : 4 ≤ hits F i C := by
      by_contra! no
      exact nl (mem_filter.mpr ⟨z,by omega⟩)
    exact nm (mem_filter.mpr ⟨z,b,Nat.pos_of_ne_zero p⟩)
  have a := msplit' F X s
  rw [sym_mass F X (Z \ L),← eq] at a
  have b := mass_le F M X
  rw [h.sizes.2.2.1] at b
  change mass F X Z ≤ mass F X L + 3*M.card
  omega

lemma Light.key (h : Light F H C P Z X Y k) :
    2 + (weak F C Z X).card ≤ (strong F C Z X).card + (sideGroup F H C X).card := by
  have t := sum_le_sum (fun x hx => h.charge (x := x) hx)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,
    sum_const,smul_eq_mul,h.sizes.2.2.1] at t
  change 2 * mass F X (smallRows F C Z) + 2 * mass F X (weak F C Z X) + 3*8 ≤ _ at t
  have := h.upper
  have := h.weak_one
  have := h.weak_in
  have := h.cover_sum
  omega

lemma Matched.missed (h : Matched F H C P Z X Y k) (hi : i ∈ Z)
    (none : hits F i Y = 0) (hx : x ∈ X) (miss : ¬ F.Adj i x) :
    ∃ j ∈ traceOn F i Z, F.Adj x j := by
  have ne : i ≠ x := fun e => h.inactive hi (mem_union_right _ (h.activeX (e.symm ▸ hx)))
  obtain ⟨j,a,b⟩ := h.sat i x ne miss
  have out : j ∈ (C ∪ P)ᶜ := by
    refine mem_compl.mpr ?_
    intro r
    rw [h.pxy] at r
    rcases mem_union.mp r with c|p
    · exact h.noC c (mem_union_right _ (h.activeX hx)) b.symm
    rcases mem_union.mp p with l|r
    · exact h.fx x hx j l b
    exact (zero_iff F i Y).mp none j r a
  rw [← h.side] at out
  exact ⟨j,mem_trace.mpr ⟨a,(mem_union.mp out).resolve_left (fun s => h.noh hi s a)⟩,b⟩

lemma Matched.nonisolated (h : Matched F H C P Z X Y k) (hi : i ∈ Z)
    (none : hits F i Y = 0) : 0 < hits F i Z := by
  by_contra! no
  have ac : hits F i C = C.card := by
    refine full_hits.mpr ?_
    intro c hc
    by_contra miss
    obtain ⟨j,q,e⟩ := h.maximal hc hi (fun a => miss a.symm)
    have := hit_pos e (mem_trace.mp q).2
    omega
  have ax : hits F i X = X.card := by
    refine full_hits.mpr ?_
    intro x hx
    by_contra miss
    obtain ⟨j,q,_⟩ := h.missed hi none hx miss
    exact (zero_iff F i Z).mp (by omega) j (mem_trace.mp q).2 (mem_trace.mp q).1
  have := h.row hi
  have := hit_mono F (x := i) h.activeX
  have := h.sizes
  omega

lemma Light.neighbors (h : Light F H C P Z X Y k) (hi : i ∈ strong F C Z X) :
    traceOn F i Z ⊆ weak F C Z X ∪ weak F C Z Y := by
  intro j hj
  obtain ⟨e,z⟩ := mem_trace.mp hj
  have m : hits F i C + hits F j C ≤ C.card := meet_bound F h.tf C e
  have := (mem_filter.mp hi).2.1
  have := h.sizes
  have le : hits F j C ≤ 2 := by omega
  have l := (h.low_row z).1
  rw [h.pxy,hit_join F j h.d] at l
  by_cases a : 0 < hits F j X
  · exact mem_union_left _ (mem_filter.mpr ⟨z,le,a⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨z,le,by omega⟩)

lemma Light.active_strong (h : Light F H C P Z X Y k)
    (hi : i ∈ strong F C Z X) : 0 < (weak F C Z Y).card := by
  by_contra! r
  have sub : traceOn F i Z ⊆ weak F C Z X := by
    intro j hj
    exact (mem_union.mp (h.neighbors hi hj)).resolve_right
      (fun a => by have := card_pos.mpr (show (weak F C Z Y).Nonempty from ⟨j,a⟩); omega)
  have bound : hits F i Z ≤ 1 := (card_le_card sub).trans h.weak_one
  obtain ⟨z,_,xi⟩ := mem_filter.mp hi
  obtain ⟨none,pi⟩ := h.pureX h.budgetZ.1 xi
  obtain ⟨j,hj,b⟩ := hit_edge F (h.nonisolated z none)
  have e := (F.mem_neighborFinset _ _).mp b
  have xj := (mem_filter.mp (sub (mem_trace.mpr ⟨e,hj⟩))).2.2
  have pj := (h.pureX h.budgetZ.1 xj).2
  have m : hits F i C + hits F j C ≤ C.card := meet_bound F h.tf C e
  have n : hits F i X + hits F j X ≤ X.card := meet_bound F h.tf X e
  have := h.sizes
  have := h.row z
  have := h.low_row z
  have := h.low_row hj
  omega

lemma triangle_three (tf : F.CliqueFree 3) (a : S.card ≤ 3) : mass F S S ≤ 4 := by
  by_cases small : ∀ i ∈ S, hits F i S ≤ 1
  · have : mass F S S ≤ S.card * 1 := cap_sum small
    omega
  push Not at small
  obtain ⟨i,hi,b⟩ := small
  have sub : traceOn F i S ⊆ S \ {i} := by
    intro j hj
    obtain ⟨e,q⟩ := mem_trace.mp hj
    exact mem_sdiff.mpr ⟨q,fun t => e.ne (mem_singleton.mp t).symm⟩
  have c := card_split (singleton_subset_iff.mpr hi)
  rw [card_singleton] at c
  have d : hits F i S ≤ (S \ {i}).card := card_le_card sub
  have eq : traceOn F i S = S \ {i} := eq_of_subset_of_card_le sub (by
    change _ ≤ hits F i S
    omega)
  have f := trace_ind tf i S
  rw [eq] at f
  have := remove_one F hi
  rw [mass_zero F f] at this
  omega

lemma Light.population (h : Light F H C P Z X Y k) :
    (weak F C Z X).card = 1 ∧ (weak F C Z Y).card = 1 ∧
    6 ≤ H.card + (strong F C Z X).card + (strong F C Z Y).card := by
  have step (U V) (q : Light F H C P Z U V k) :
      0 < (strong F C Z U).card → 0 < (weak F C Z V).card := by
    intro a
    obtain ⟨_,hi⟩ := card_pos.mp a
    exact q.active_strong hi
  have := step _ _ h
  have := step _ _ h.swap
  have := h.key
  have := h.swap.key
  have := h.weak_one
  have := h.swap.weak_one
  have := h.pop
  have := h.group_pos
  have := h.rev.group_pos
  have := h.few
  omega

lemma Light.deplete (h : Light F H C P Z X Y k) :
    ∃ W M : Finset (Fin 23), W ⊆ Z ∧ W.card = 2 ∧ M ⊆ Z \ W ∧
      6 ≤ H.card + M.card ∧ mass F M (Z \ W) = 0 := by
  let W := weak F C Z X ∪ weak F C Z Y
  let M := strong F C Z X ∪ strong F C Z Y
  have d : Disjoint (weak F C Z X) (weak F C Z Y) := by
    refine disjoint_left.mpr ?_
    intro i p q
    have := (h.pureX h.budgetZ.1 (mem_filter.mp p).2.2).1
    have := (mem_filter.mp q).2.2
    omega
  have e : Disjoint (strong F C Z X) (strong F C Z Y) := by
    refine disjoint_left.mpr ?_
    intro i p q
    have := (h.pureX h.budgetZ.1 (mem_filter.mp p).2.2).1
    have := (mem_filter.mp q).2.2
    omega
  have low (i) (p : i ∈ W) : hits F i C ≤ 2 := by
    rcases mem_union.mp p with a|a <;> exact (mem_filter.mp a).2.1
  have sub : M ⊆ Z \ W := by
    intro i p
    have v : i ∈ Z ∧ 4 ≤ hits F i C := by
      rcases mem_union.mp p with a|a <;> exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.1⟩
    exact mem_sdiff.mpr ⟨v.1,fun a => by have := low i a; omega⟩
  obtain ⟨a,b,c⟩ := h.population
  refine ⟨W,M,union_subset (filter_subset _ _) (filter_subset _ _),?_,sub,?_,?_⟩
  · unfold W
    rw [card_union_of_disjoint d,a,b]
  · unfold M
    rw [card_union_of_disjoint e]
    omega
  apply no_mass
  intro i p j q t
  have u := mem_trace.mpr ⟨t,(mem_sdiff.mp q).1⟩
  apply (mem_sdiff.mp q).2
  rcases mem_union.mp p with m|m
  · exact h.neighbors m u
  unfold W
  rw [union_comm]
  exact h.swap.neighbors m u

lemma Light.absurd (h : Light F H C P Z X Y k) : False := by
  obtain ⟨W,M,w,a,m,b,no⟩ := h.deplete
  have t : mass F W Z ≤ W.card * 4 := cap_sum fun _ p => (h.low_row (w p)).2.1
  have f := account F w
  have g := account F m
  have u := card_split w
  have v := card_split m
  have := h.sizes
  have := h.balance
  have := triangle_three h.tf (show ((Z \ W) \ M).card ≤ 3 by omega)
  omega

/- The four-high-vertex case. Find a bipartition of the seven
   residual points and extend it to include the common columns. -/
structure Sides (F : SimpleGraph (Fin 23)) (Z A B : Finset (Fin 23)) : Prop where
  d : Disjoint A B
  join : A ∪ B = Z
  left : indep F A
  right : indep F B

lemma Sides.rev {F : SimpleGraph (Fin 23)} (s : Sides F Z A B) : Sides F Z B A :=
  ⟨s.d.symm,(union_comm _ _).trans s.join,s.right,s.left⟩

lemma Sides.sub {F : SimpleGraph (Fin 23)} (s : Sides F Z A B) : A ⊆ Z := by rw [← s.join]; exact subset_union_left

lemma Sides.inside (s : Sides F Z A B) : mass F Z Z = 2 * mass F A B := by
  rw [← s.join,edge_split F s.d,mass_zero F s.left,mass_zero F s.right,zero_add,zero_add]

lemma Sides.count (s : Sides F Z A B) (hi : i ∈ A) :
    hits F i Z = hits F i B := by
  rw [← s.join,hit_join F i s.d,indep_hits F s.left hi,zero_add]

lemma Sides.trace (s : Sides F Z A B) (hi : i ∈ A) : traceOn F i Z ⊆ B := by
  intro j hj
  obtain ⟨e,z⟩ := mem_trace.mp hj
  rw [← s.join] at z
  exact (mem_union.mp z).resolve_left (fun q => s.left _ hi _ q e)

lemma side_of_seven (tf : F.CliqueFree 3) (z : Z.card = 7) (large : 22 ≤ mass F Z Z) :
    ∃ W R, Sides F Z W R ∧ W.card = 3 ∧ R.card = 4 := by
  have some : ∃ i ∈ Z, 4 ≤ hits F i Z := by
    by_contra! no
    have m : mass F Z Z ≤ Z.card * 3 := cap_sum fun i hi => by have := no i hi; omega
    omega
  obtain ⟨i,_,top⟩ := some
  obtain ⟨R,r,cr⟩ := exists_subset_card_eq (show 4 ≤ (traceOn F i Z).card from top)
  have f := free_part (trace_ind tf i Z) r
  have sub : R ⊆ Z := r.trans inter_subset_right
  let W := Z \ R
  have d : Disjoint W R := (disjoint_complement Z R).symm
  have j : W ∪ R = Z := (union_comm _ _).trans (union_sdiff_of_subset sub)
  have cw : W.card = 3 := by unfold W; rw [card_sdiff_of_subset sub,z,cr]
  refine ⟨W,R,⟨d,j,?_,f⟩,cw,cr⟩
  intro x hx y hy e
  have cross : hits F x R + hits F y R ≤ R.card := meet_bound F tf R e
  have sub2 : {x,y} ⊆ W := insert_subset hx (singleton_subset_iff.mpr hy)
  have pair : ({x,y} : Finset (Fin 23)).card = 2 := by simp [e.ne]
  have m := msplit F R sub2
  rw [mass_insert F (show x ∉ ({y} : Finset (Fin 23)) by simp [e.ne]),
      show mass F {y} R = hits F y R from sum_singleton _ _] at m
  have t := mass_le F (W \ {x,y}) R
  rw [card_sdiff_of_subset sub2,pair,cw,cr] at t
  have u := edge_split F d
  rw [j,mass_zero F f] at u
  have := triangle_three tf (show W.card ≤ 3 by omega)
  omega

lemma regroup {A B I J S T : Finset (Fin 23)}
    (d : Disjoint A B) (p : A ∪ B = S) (e : Disjoint I J) (q : I ∪ J = T)
    (u : Disjoint S T) :
    Disjoint (A ∪ I) (B ∪ J) ∧ (A ∪ I) ∪ (B ∪ J) = S ∪ T := by
  subst S T
  simp only [disjoint_union_left,disjoint_union_right] at u ⊢
  exact ⟨⟨⟨d,u.1.2.symm⟩,u.2.1,e⟩,by ac_rfl⟩

lemma World.half (w : World F H k) (s : Sides F S A B) (t : Sides F T I J)
    (u : Sᶜ = T) : 20 ≤ mass F A I + mass F B J := by
  have d : Disjoint S T := by rw [← u]; exact disjoint_compl_right
  obtain ⟨v,q⟩ := regroup s.d s.join t.d t.join d
  have c : (A ∪ I)ᶜ = B ∪ J := by
    ext x
    have m : x ∈ (A ∪ I) ∪ (B ∪ J) := by rw [q,← u]; simp
    rw [mem_compl]
    exact ⟨(mem_union.mp m).resolve_left,fun h => disjoint_right.mp v h⟩
  have l := w.min_cost c
  rw [edge_split F (d.mono s.sub t.sub),edge_split F (d.mono s.rev.sub t.rev.sub),
    mass_zero F s.left,mass_zero F s.right,mass_zero F t.left,mass_zero F t.right] at l
  omega

lemma World.both (w : World F H k) (s : Sides F S A B) (t : Sides F T I J)
    (u : Sᶜ = T) : 40 ≤ mass F S T := by
  have := w.half s t u
  have := w.half s t.rev u
  rw [← s.join,← t.join,mass_join F s.d,mass_join' F A t.d,mass_join' F B t.d]
  omega

lemma Board.comps (h : Board F H C P Z k) : (P ∪ H)ᶜ = C ∪ Z := by
  ext i
  have a : i ∈ H ∪ Z ↔ i ∈ (C ∪ P)ᶜ := by rw [h.side]
  have b : i ∈ C → i ∉ P := fun x => disjoint_left.mp h.cp x
  have d : i ∈ H → i ∉ Z := fun x => disjoint_left.mp h.dz x
  simp only [mem_union,mem_compl] at a ⊢
  tauto

lemma Matched.first_part (h : Matched F H C P Z X Y k) :
    indep F (X ∪ sideGroup F H C Y) := by
  refine join_free h.fx (free_part h.ih (filter_subset _ _)) ?_
  intro x hx i hi e
  have a := (F.mem_neighborFinset _ _).mpr e.symm
  rw [(mem_filter.mp hi).2] at a
  exact (h.sideX hx).2 a

lemma Matched.main_sides (h : Matched F H C P Z X Y k) :
    Sides F (P ∪ H) (X ∪ sideGroup F H C Y) (Y ∪ sideGroup F H C X) := by
  have d : Disjoint P H := h.dh.symm.mono_left subset_union_right
  obtain ⟨a,b⟩ := regroup h.d h.pxy.symm h.rev.groups.1 h.rev.groups.2 d
  exact ⟨a,b,h.first_part,h.rev.first_part⟩

lemma Matched.both_cost (h : Matched F H C P Z X Y k) (four : H.card = 4)
    (s : Sides F (C ∪ Z) A B) :
    40 ≤ 24 + mass F Z P := by
  have a := h.both h.main_sides s h.comps
  have d : Disjoint P H := h.dh.symm.mono_left subset_union_right
  have e : Disjoint C Z := disjoint_right.mpr (fun _ z c => h.inactive z (mem_union_left _ c))
  have g : mass F P C = 0 := no_mass (fun _ p _ c b => h.noC c (mem_union_right _ p) b.symm)
  have f : mass F H Z = 0 := no_mass (fun _ p _ z b => h.noh z p b.symm)
  have j : mass F C H = C.card * H.card := exact_mass (fun _ c => h.hits_c c)
  rw [mass_join F d,mass_join' F P e,mass_join' F H e,g,f,sym_mass F H C,
    j,h.sizes.1,four,sym_mass F P Z] at a
  omega

abbrev plate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z A : Finset (Fin 23)) := C.filter fun c => traceOn F c Z = A

lemma plate_disjoint (ne : A.card ≠ B.card) :
    Disjoint (plate F C Z A) (plate F C Z B) := by
  refine disjoint_left.mpr ?_
  intro c a b
  exact ne (congrArg card ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))

lemma plate_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C Z A : Finset (Fin 23)) : mass F (plate F C Z A) Z = (plate F C Z A).card * A.card :=
  exact_mass fun _ a => congrArg card (mem_filter.mp a).2

lemma Board.onto (h : Board F H C P Z k) (s : Sides F Z A B) (hi : i ∈ A)
    (all : hits F i B = B.card) : traceOn F i C = plate F C Z A := by
  ext c
  rw [mem_trace,plate,mem_filter]
  constructor
  · rintro ⟨e,hc⟩
    refine ⟨hc,h.pure hc s.sub s.left ?_⟩
    intro j hj
    obtain ⟨t,z⟩ := mem_trace.mp hj
    rw [← s.join] at z
    exact (mem_union.mp z).resolve_right (fun b =>
      common_free h.tf e (full_hits.mp all j b) t)
  rintro ⟨hc,a⟩
  have n : i ∈ traceOn F c Z := by rw [a]; exact hi
  exact ⟨(mem_trace.mp n).1.symm,hc⟩

lemma Board.plate_side (h : Board F H C P Z k) (s : Sides F Z A B) :
    indep F (plate F C Z A ∪ B) := by
  refine join_free (free_part h.ci (filter_subset _ _)) s.right ?_
  intro c hc i hi e
  have a := mem_trace.mpr ⟨e,s.rev.sub hi⟩
  rw [(mem_filter.mp hc).2] at a
  exact disjoint_left.mp s.d a hi

lemma Board.complete_plates (h : Board F H C P Z k) (s : Sides F Z A B)
    (t : mass F A B = A.card * B.card) : plate F C Z A ∪ plate F C Z B = C := by
  refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
  intro c hc
  by_cases a : traceOn F c Z ⊆ B
  · exact mem_union_right _ (mem_filter.mpr ⟨hc,h.pure hc s.rev.sub s.right a⟩)
  obtain ⟨i,hi,b⟩ := not_subset.mp a
  obtain ⟨e,z⟩ := mem_trace.mp hi
  rw [← s.join] at z
  have l := (mem_union.mp z).resolve_right b
  have f : hits F i B = B.card :=
    eq_at_bound (fun x _ => hits_le F x B) t.ge l
  exact mem_union_left _ (by rw [← h.onto s l f]; exact mem_trace.mpr ⟨e.symm,hc⟩)

lemma Matched.plate_bound (h : Matched F H C P Z X Y k) (four : H.card = 4)
    (s : Sides F Z W R) (a : W.card = 3) (b : R.card = 4)
    (all : plate F C Z W ∪ plate F C Z R = C) :
    40 + 2 * mass F W R + (plate F C Z R).card ≤ 62 := by
  have d : Disjoint (plate F C Z W) (plate F C Z R) := plate_disjoint (by omega)
  have e : Disjoint C Z := disjoint_right.mpr (fun _ z c => h.inactive z (mem_union_left _ c))
  obtain ⟨u,v⟩ := regroup d all s.rev.d s.rev.join e
  have cheap := h.both_cost four ⟨u,v,h.plate_side s,h.plate_side s.rev⟩
  have n : (plate F C Z W).card + (plate F C Z R).card = 6 := by
    rw [← card_union_of_disjoint d,all,h.sizes.1]
  have z : Z.card = 7 := by have := h.sizes; omega
  have lost := h.lost (Subset.refl Z)
  rw [z] at lost
  have w : mass F Z H = 0 := no_mass (fun _ x _ y => h.noh x y)
  have t := total_degree F Z (C ∪ P)
  rw [← h.side,mass_join' F Z h.dz,w,s.inside,mass_join' F Z h.cp,sym_mass F Z C,
    ← all,mass_join F d,plate_mass,plate_mass,a,b] at t
  omega

/- One missing edge between the parts of the residual graph.
   On the larger side, at least one full row has total degree eight. -/
structure Almost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C P Z X Y W R : Finset (Fin 23)) (k : ℕ) : Prop
    extends Matched F H C P Z X Y k where
  sides : Sides F Z W R
  cw : W.card = 3
  cr : R.card = 4
  b : mass F W R = 11

lemma Almost.swap (h : Almost F H C P Z X Y W R k) : Almost F H C P Z Y X W R k :=
  ⟨h.rev,h.sides,h.cw,h.cr,h.b⟩

lemma Almost.numbers (h : Almost F H C P Z X Y W R k) :
    holes F X Y = 0 ∧ slack F P Z = 0 ∧ loss F Z ≤ 2 := by
  have := h.cap
  have := h.sides.inside
  have := h.b
  have := h.balance
  omega

lemma Almost.left_two (h : Almost F H C P Z X Y W R k) :
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ hits F i R = R.card ∧ hits F j R = R.card := by
  have choose (U : Finset (Fin 23)) (many : U.card * 3 < mass F U R) :
      ∃ i ∈ U, hits F i R = R.card := by
    by_contra! no
    apply (not_le_of_gt many)
    apply cap_sum
    intro i hi
    have := no i hi
    have := hits_le F i R
    have := h.cr
    omega
  obtain ⟨i,hi,p⟩ := choose W (by rw [h.cw,h.b]; decide)
  have s := singleton_subset_iff.mpr hi
  have m := msplit F R s
  rw [show mass F {i} R = hits F i R from sum_singleton _ _,p,h.cr,h.b] at m
  have a : (W \ {i}).card = 2 := by rw [card_sdiff_of_subset s,card_singleton,h.cw]
  obtain ⟨j,hj,q⟩ := choose (W \ {i}) (by rw [a]; omega)
  exact ⟨i,hi,j,(mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e.symm),p,q⟩

lemma Almost.right_one (h : Almost F H C P Z X Y W R k) :
    ∃ z ∈ R, hits F z W = W.card ∧ F.degree z = 8 := by
  by_contra! no
  have point (z) (hz : z ∈ R) : hits F z W + F.degree z ≤ 10 := by
    have := h.small_v (h.sides.rev.sub hz)
    have := hits_le F z W
    have := h.cw
    have := no z hz
    omega
  have t := cap_sum point
  rw [sum_add_distrib,h.cr] at t
  change mass F R W + _ ≤ _ at t
  rw [sym_mass,h.b] at t
  have l := h.lost h.sides.rev.sub
  rw [h.cr] at l
  have a : loss F R ≤ loss F Z := sum_sub_le h.sides.rev.sub
  have := h.numbers
  omega

lemma Almost.left_load (h : Almost F H C P Z X Y W R k) (hi : i ∈ W)
    (all : hits F i R = R.card) :
    F.degree i = 8 ∧ hits F i Z = 4 ∧ hits F i P + (plate F C Z W).card = 4 := by
  have p := h.sides.sub hi
  have t : hits F i Z = 4 := (h.sides.count hi).trans (all.trans h.cr)
  have a : hits F i C = (plate F C Z W).card := congrArg card (h.onto h.sides hi all)
  have := h.numbers
  have := h.single p
  have := h.row p
  omega

lemma Almost.right_load (h : Almost F H C P Z X Y W R k) (hz : z ∈ R)
    (all : hits F z W = W.card) (deg : F.degree z = 8) :
    hits F z P + (plate F C Z R).card = 5 ∧ 2 ≤ (plate F C Z R).card := by
  have t := h.sides.rev.count hz
  have a : hits F z C = (plate F C Z R).card := congrArg card (h.onto h.sides.rev hz all)
  have := h.cw
  have := h.row (h.sides.rev.sub hz)
  omega

lemma Almost.distinct (h : Almost F H C P Z X Y W R k)
    (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j)
    (u : hits F i R = R.card) (v : hits F j R = R.card) (hx : x ∈ X)
    (a : F.Adj i x) (b : F.Adj j x) : False := by
  have p := singleton_subset_iff.mpr (h.activeX hx)
  have q : {i,j} ⊆ W := insert_subset hi (singleton_subset_iff.mpr hj)
  have t := h.price_at p (q.trans h.sides.sub) (by simp [indep]) (free_part h.sides.left q)
  have n : hits F x {i,j} = 2 := by
    have e : hits F x {i,j} = ({i,j} : Finset (Fin 23)).card := by
      apply full_hits.mpr
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact a.symm
      exact b.symm
    rw [e]
    simp [ne]
  have y : hits F x Y = Y.card := full_hits.mpr (fun _ hy => all_link h.numbers.1 hx hy)
  simp only [mass,sum_singleton,sum_pair ne] at t
  have := h.xlow hx
  have := h.left_load hi u
  have := h.left_load hj v
  have := h.sizes
  have := h.numbers
  omega

lemma Almost.different (h : Almost F H C P Z X Y W R k)
    (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j)
    (u : hits F i R = R.card) (v : hits F j R = R.card)
    (p : 0 < hits F i X) (q : 0 < hits F j X) : False := by
  obtain ⟨x,hx,t⟩ := hit_edge F p
  have a := (F.mem_neighborFinset _ _).mp t
  have b : F.Adj j x := by
    by_contra miss
    obtain ⟨y,hy,e⟩ := h.missed (h.sides.sub hj) (h.pureX h.numbers.1 q).1 hx miss
    exact common_free h.tf a (full_hits.mp u y (h.sides.trace hj hy)) e
  exact h.distinct hi hj ne u v hx a b

lemma Almost.opposed (h : Almost F H C P Z X Y W R k) (p : 0 < hits F z Y)
    (e : F.Adj i z) (long : 3 < hits F i P + hits F z P) : 0 < hits F i X := by
  have m : hits F i Y + hits F z Y ≤ Y.card := meet_bound F h.tf Y e
  have := (h.rev.pureX h.swap.numbers.1 p).2
  have := h.sizes
  have n : hits F i P = hits F i X + hits F i Y := by rw [h.pxy,hit_join F i h.d]
  omega

lemma Almost.covered (h : Almost F H C P Z X Y W R k) :
    plate F C Z W ∪ plate F C Z R = C ∧ 2 ≤ (plate F C Z R).card := by
  obtain ⟨z,hz,w,d⟩ := h.right_one
  have l := h.right_load hz w d
  refine ⟨?_,l.2⟩
  have dis : Disjoint (plate F C Z W) (plate F C Z R) :=
    plate_disjoint (by rw [h.cw,h.cr]; decide)
  apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis,h.sizes.1]
  by_contra! short
  obtain ⟨i,hi,j,hj,ne,u,v⟩ := h.left_two
  have := h.left_load hi u
  have := h.left_load hj v
  have := (h.row (h.sides.sub hi)).2.1
  have a : 3 < hits F i P + hits F z P := by omega
  have b : 3 < hits F j P + hits F z P := by omega
  have f := full_hits.mp u z hz
  have g := full_hits.mp v z hz
  by_cases p : 0 < hits F z Y
  · exact h.different hi hj ne u v (h.opposed p f a) (h.opposed p g b)
  have q : 0 < hits F z X := by
    have y : hits F z P = hits F z X + hits F z Y := by rw [h.pxy,hit_join F z h.d]
    omega
  exact h.swap.different hi hj ne u v (h.swap.opposed q f a) (h.swap.opposed q g b)

lemma Matched.four (h : Matched F H C P Z X Y k) (p : H.card = 4) : False := by
  have z : Z.card = 7 := by have := h.sizes; omega
  have large : 22 ≤ mass F Z Z := by have := h.balance; omega
  obtain ⟨W,R,s,a,b⟩ := side_of_seven h.tf z large
  have lo := s.inside
  have up := mass_le F W R
  rw [a,b] at up
  by_cases full : mass F W R = W.card * R.card
  · have := h.plate_bound p s a b (h.complete_plates s full)
    rw [a,b] at full
    omega
  rw [a,b] at full
  have l : Almost F H C P Z X Y W R k := ⟨h,s,a,b,by omega⟩
  obtain ⟨c,m⟩ := l.covered
  have := h.plate_bound p s a b c
  omega

lemma Matched.absurd (h : Matched F H C P Z X Y k) : False := by
  by_cases few : H.card ≤ 3
  · exact Light.absurd ⟨h,few⟩
  exact h.four (by have := h.cap; omega)

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro F inst H C X Y Z u v b p K g h k N d m ind t D L η side
    tf lo sat deg cut alpha hi ih pay cap hu hv _ far _ links _ sx _ _ _ size
  have top : ∀ i ∈ Hᶜ, F.degree i ≤ 8 := by
    intro i a
    have ne : F.degree i ≠ 9 := mt (hi i).mpr (mem_compl.mp a)
    have le : F.degree i ≤ 9 := (deg i).2
    omega
  have w : World F H 3 := ⟨tf,lo,sat,cut,alpha,hi,ih,top,pay,cap,far,links,by decide,rfl⟩
  have a : nine F H (F.neighborFinset u) := ⟨u,hu,rfl⟩
  have c : nine F H (F.neighborFinset v) := ⟨v,hv,rfl⟩
  have dist : (F.neighborFinset u \ F.neighborFinset v).card = 3 :=
    (congrArg card sx).symm.trans size
  obtain ⟨P,T,board⟩ := w.board a c dist
  exact False.elim (board.create a c dist).absurd

end ThreeApart

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := ThreeApart.solve
