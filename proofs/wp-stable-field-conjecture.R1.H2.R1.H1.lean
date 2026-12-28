import OMAReductions.R_wp_stable_field_conjecture_R1_H2_R1

section WpStableFieldR1H2R1H1

open FirstOrder FirstOrder.Language FirstOrder.Ring
open OMA.S_wp_stable_field_conjecture

private abbrev FreeVar (n m d : ℕ) : Type :=
  (Fin n × Fin d) ⊕ ((Fin m × Fin d) ⊕ (Fin d ⊕ (Fin d × Fin d × Fin d)))

private def boundIdx {l d : ℕ} (i : Fin l) (r : Fin d) : Fin (d * l) :=
  ⟨d * i.val + r.val, by
    have h1 : d * (i.val + 1) ≤ d * l := Nat.mul_le_mul_left d i.isLt
    have h2 : d * i.val + r.val < d * (i.val + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    exact lt_of_lt_of_le h2 h1⟩

private def termSum {γ : Type*} : List (Language.ring.Term γ) → Language.ring.Term γ
  | [] => 0
  | t :: ts => t + termSum ts

private lemma realize_termSum {γ R : Type*} [Ring R] [CompatibleRing R]
    (v : γ → R) (ts : List (Language.ring.Term γ)) :
    (termSum ts).realize v = (ts.map (Term.realize v)).sum := by
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih => simp [termSum, ih]

private def trTerm {n m d l : ℕ} :
    Language.ring.Term ((Fin n ⊕ Fin m) ⊕ Fin l) → Fin d →
      Language.ring.Term (FreeVar n m d ⊕ Fin (d * l))
  | Term.var (Sum.inl (Sum.inl i)), r => Term.var (Sum.inl (Sum.inl (i, r)))
  | Term.var (Sum.inl (Sum.inr j)), r => Term.var (Sum.inl (Sum.inr (Sum.inl (j, r))))
  | Term.var (Sum.inr k), r => Term.var (Sum.inr (boundIdx k r))
  | Term.func ringFunc.zero _, _ => 0
  | Term.func ringFunc.one _, r => Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl r))))
  | Term.func ringFunc.neg ts, r => -(trTerm (ts 0) r)
  | Term.func ringFunc.add ts, r => trTerm (ts 0) r + trTerm (ts 1) r
  | Term.func ringFunc.mul ts, r =>
      termSum ((List.finRange d).map fun i =>
        termSum ((List.finRange d).map fun j =>
          Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) *
            trTerm (ts 0) i * trTerm (ts 1) j))

private def conjList {L : Language} {α : Type*} {k : ℕ} :
    List (L.BoundedFormula α k) → L.BoundedFormula α k
  | [] => ⊤
  | φ :: φs => φ ⊓ conjList φs

private lemma realize_conjList {L : Language} {α M : Type*} [L.Structure M] {k : ℕ}
    (v : α → M) (xs : Fin k → M) (φs : List (L.BoundedFormula α k)) :
    (conjList φs).Realize v xs ↔ ∀ φ ∈ φs, φ.Realize v xs := by
  induction φs with
  | nil => simp [conjList]
  | cons φ φs ih => simp [conjList, ih]

private def allN {L : Language} {α : Type*} :
    ∀ (k : ℕ) {l : ℕ}, L.BoundedFormula α (l + k) → L.BoundedFormula α l
  | 0, _, φ => φ
  | k + 1, _, φ => allN k φ.all

private lemma fin_append_snoc {M : Type*} {l k : ℕ} (xs : Fin l → M) (ys : Fin k → M) (z : M) :
    Fin.snoc (Fin.append xs ys) z = Fin.append xs (Fin.snoc ys z) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have hEq : (Fin.last (l + k) : Fin (l + (k + 1))) = Fin.natAdd l (Fin.last k) := by
      ext; simp [Fin.last, Fin.natAdd]
    change z = Fin.append xs (Fin.snoc ys z) (Fin.last (l + k))
    rw [hEq, Fin.append_right, Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases ?_ ?_ j
    · intro a
      rw [Fin.append_left]
      have hEq : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by
        ext; rfl
      rw [hEq, Fin.append_left]
    · intro b
      rw [Fin.append_right]
      have hEq : (Fin.natAdd l b).castSucc = Fin.natAdd l b.castSucc := by
        ext; rfl
      rw [hEq, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_allN {L : Language} {α M : Type*} [L.Structure M] :
    ∀ (k : ℕ) {l : ℕ} (φ : L.BoundedFormula α (l + k)) (v : α → M) (xs : Fin l → M),
      (allN k φ).Realize v xs ↔ ∀ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | 0, l, φ, v, xs => by
      simp only [allN]
      constructor
      · intro h ys
        have heq : Fin.append xs ys = xs := by
          funext i
          have hEq : i = Fin.castAdd 0 i := Fin.ext rfl
          conv_lhs => rw [hEq, Fin.append_left xs ys i]
        rwa [heq]
      · intro h
        have h0 := h Fin.elim0
        have heq : Fin.append xs Fin.elim0 = xs := by
          funext i
          have hEq : i = Fin.castAdd 0 i := Fin.ext rfl
          conv_lhs => rw [hEq, Fin.append_left xs Fin.elim0 i]
        rwa [heq] at h0
  | k + 1, l, φ, v, xs => by
      simp only [allN]
      rw [realize_allN k φ.all v xs]
      simp only [BoundedFormula.realize_all]
      constructor
      · intro h ys
        have h' := h (Fin.init ys) (ys (Fin.last k))
        rwa [fin_append_snoc, Fin.snoc_init_self] at h'
      · intro h ys z
        rw [fin_append_snoc]
        exact h (Fin.snoc ys z)

private def trFormula {n m d : ℕ} :
    ∀ {l : ℕ}, Language.ring.BoundedFormula (Fin n ⊕ Fin m) l →
      Language.ring.BoundedFormula (FreeVar n m d) (d * l)
  | _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, BoundedFormula.equal t₁ t₂ =>
      conjList ((List.finRange d).map fun r => (trTerm t₁ r).bdEqual (trTerm t₂ r))
  | _, BoundedFormula.rel R _ => Empty.elim R
  | _, BoundedFormula.imp φ₁ φ₂ => (trFormula φ₁).imp (trFormula φ₂)
  | l, BoundedFormula.all φ => allN d (l := d * l) (trFormula φ)

private noncomputable def packBound {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (B : Module.Basis (Fin d) K L) :
    ∀ {l : ℕ}, (Fin l → L) → (Fin (d * l) → K)
  | 0, _ => Fin.elim0
  | l + 1, xs => Fin.append (packBound B (Fin.init xs)) (fun r => B.repr (xs (Fin.last l)) r)

private lemma packBound_snoc {K L : Type} [Field K] [Field L] [Algebra K L] {d l : ℕ}
    (B : Module.Basis (Fin d) K L) (xs : Fin l → L) (a : L) :
    packBound B (Fin.snoc xs a) = Fin.append (packBound B xs) (fun r => B.repr a r) := by
  simp [packBound]

private lemma packBound_boundIdx {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (B : Module.Basis (Fin d) K L) :
    ∀ {l : ℕ} (xs : Fin l → L) (i : Fin l) (r : Fin d),
      packBound B xs (boundIdx i r) = B.repr (xs i) r
  | 0, _, i, _ => i.elim0
  | l + 1, xs, i, r => by
      simp only [packBound]
      by_cases hlast : i.val = l
      · have hi : i = Fin.last l := Fin.ext hlast
        subst hi
        have hEq : boundIdx (Fin.last l) r = Fin.natAdd (d * l) r := by
          ext; simp [boundIdx]
        rw [hEq]
        exact Fin.append_right _ _ r
      · have hlt : i.val < l := by omega
        let j : Fin l := ⟨i.val, hlt⟩
        have hEq : boundIdx i r = Fin.castAdd d (boundIdx j r) := by
          ext; simp [boundIdx, j]
        rw [hEq, Fin.append_left, packBound_boundIdx B (Fin.init xs) j r]
        have hinit : Fin.init xs j = xs i := by
          simp [Fin.init, j]
        rw [hinit]

private noncomputable def packFree {K L : Type} [Field K] [Field L] [Algebra K L] {n m d : ℕ}
    (B : Module.Basis (Fin d) K L) (a : Fin n → L) (b : Fin m → L) : FreeVar n m d → K :=
  Sum.elim (fun p => B.repr (a p.1) p.2)
    (Sum.elim (fun p => B.repr (b p.1) p.2)
      (Sum.elim (fun r => B.repr 1 r)
        (fun t => B.repr (B t.1 * B t.2.1) t.2.2)))

private lemma list_sum_finRange {K : Type*} [AddCommMonoid K] {d : ℕ} (f : Fin d → K) :
    ((List.finRange d).map f).sum = ∑ i : Fin d, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange d)]
  have h : (List.finRange d).toFinset = Finset.univ := by
    ext i; simp
  rw [h]

private lemma basis_repr_mul {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (B : Module.Basis (Fin d) K L) (x y : L) (r : Fin d) :
    B.repr (x * y) r =
      ∑ i : Fin d, ∑ j : Fin d, B.repr (B i * B j) r * B.repr x i * B.repr y j := by
  have hx : x = ∑ i : Fin d, B.repr x i • B i := (B.sum_repr x).symm
  have hy : y = ∑ j : Fin d, B.repr y j • B j := (B.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

private lemma realize_trTerm {K L : Type} [Field K] [Field L] [Algebra K L] {n m d l : ℕ}
    (B : Module.Basis (Fin d) K L) (a : Fin n → L) (b : Fin m → L) (xs : Fin l → L) :
    letI := compatibleRingOfRing K
    letI := compatibleRingOfRing L
    ∀ (t : Language.ring.Term ((Fin n ⊕ Fin m) ⊕ Fin l)) (r : Fin d),
      (trTerm (d := d) t r).realize (Sum.elim (packFree B a b) (packBound B xs)) =
        B.repr (t.realize (Sum.elim (Sum.elim a b) xs)) r := by
  letI := compatibleRingOfRing K
  letI := compatibleRingOfRing L
  intro t
  induction t with
  | var x =>
    intro r
    rcases x with (i | j) | k
    · simp [trTerm, packFree]
    · simp [trTerm, packFree]
    · simp [trTerm, packBound_boundIdx]
  | func f ts ih =>
    intro r
    cases f with
    | zero =>
      simp only [trTerm, Term.realize, realize_zero]
      change (0 : K) = B.repr (Structure.funMap (zeroFunc : Language.ring.Constants) _) r
      rw [CompatibleRing.funMap_zero, map_zero, Finsupp.zero_apply]
    | one =>
      simp only [trTerm, Term.realize]
      change packFree B a b (Sum.inr (Sum.inr (Sum.inl r))) =
        B.repr (Structure.funMap (oneFunc : Language.ring.Constants) _) r
      rw [CompatibleRing.funMap_one]
      simp [packFree]
    | neg =>
      simp only [trTerm, realize_neg, ih 0 r]
      change -B.repr ((ts 0).realize (Sum.elim (Sum.elim a b) xs)) r =
        B.repr (Structure.funMap negFunc (fun i => (ts i).realize (Sum.elim (Sum.elim a b) xs))) r
      rw [CompatibleRing.funMap_neg, map_neg, Finsupp.neg_apply]
    | add =>
      simp only [trTerm, realize_add, ih 0 r, ih 1 r]
      change B.repr ((ts 0).realize (Sum.elim (Sum.elim a b) xs)) r +
          B.repr ((ts 1).realize (Sum.elim (Sum.elim a b) xs)) r =
        B.repr (Structure.funMap addFunc (fun i => (ts i).realize (Sum.elim (Sum.elim a b) xs))) r
      rw [CompatibleRing.funMap_add, map_add, Finsupp.add_apply]
    | mul =>
      change (termSum ((List.finRange d).map fun i =>
        termSum ((List.finRange d).map fun j =>
          Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) *
            trTerm (ts 0) i * trTerm (ts 1) j))).realize _ =
        B.repr (Structure.funMap mulFunc (fun i => (ts i).realize (Sum.elim (Sum.elim a b) xs))) r
      rw [CompatibleRing.funMap_mul, realize_termSum, List.map_map]
      have hinner : ∀ i : Fin d,
          ((termSum ((List.finRange d).map fun j =>
            Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) *
              trTerm (ts 0) i * trTerm (ts 1) j)).realize
            (Sum.elim (packFree B a b) (packBound B xs))) =
          ∑ j : Fin d, B.repr (B i * B j) r *
            B.repr ((ts 0).realize (Sum.elim (Sum.elim a b) xs)) i *
            B.repr ((ts 1).realize (Sum.elim (Sum.elim a b) xs)) j := by
        intro i
        rw [realize_termSum, List.map_map]
        dsimp only [Function.comp_def]
        have hmap : ((List.finRange d).map (fun j =>
            Term.realize (Sum.elim (packFree B a b) (packBound B xs))
              (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) *
                trTerm (ts 0) i * trTerm (ts 1) j))) =
            (List.finRange d).map (fun j =>
              B.repr (B i * B j) r *
                B.repr ((ts 0).realize (Sum.elim (Sum.elim a b) xs)) i *
                B.repr ((ts 1).realize (Sum.elim (Sum.elim a b) xs)) j) := by
          apply List.map_congr_left
          intro j _
          rw [realize_mul, realize_mul, Term.realize_var, ih 0 i, ih 1 j]
          rfl
        rw [hmap, list_sum_finRange]
      dsimp only [Function.comp_def]
      have houter : ((List.finRange d).map (fun i =>
          Term.realize (Sum.elim (packFree B a b) (packBound B xs))
            (termSum ((List.finRange d).map fun j =>
              Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) *
                trTerm (ts 0) i * trTerm (ts 1) j)))).sum =
          ∑ i : Fin d, ∑ j : Fin d, B.repr (B i * B j) r *
            B.repr ((ts 0).realize (Sum.elim (Sum.elim a b) xs)) i *
            B.repr ((ts 1).realize (Sum.elim (Sum.elim a b) xs)) j := by
        have hmap : ((List.finRange d).map (fun i =>
            Term.realize (Sum.elim (packFree B a b) (packBound B xs))
              (termSum ((List.finRange d).map fun j =>
                Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) *
                  trTerm (ts 0) i * trTerm (ts 1) j)))) =
            (List.finRange d).map (fun i =>
              ∑ j : Fin d, B.repr (B i * B j) r *
                B.repr ((ts 0).realize (Sum.elim (Sum.elim a b) xs)) i *
                B.repr ((ts 1).realize (Sum.elim (Sum.elim a b) xs)) j) :=
          List.map_congr_left fun i _ => hinner i
        rw [hmap, list_sum_finRange]
      rw [houter, basis_repr_mul]

private lemma realize_trFormula {K L : Type} [Field K] [Field L] [Algebra K L] {n m d : ℕ}
    (B : Module.Basis (Fin d) K L) (a : Fin n → L) (b : Fin m → L) :
    letI := compatibleRingOfRing K
    letI := compatibleRingOfRing L
    ∀ {l : ℕ} (φ : Language.ring.BoundedFormula (Fin n ⊕ Fin m) l) (xs : Fin l → L),
      (trFormula (d := d) φ).Realize (packFree B a b) (packBound B xs) ↔
        φ.Realize (Sum.elim a b) xs := by
  letI := compatibleRingOfRing K
  letI := compatibleRingOfRing L
  intro l φ
  induction φ with
  | falsum =>
    intro xs
    simp [trFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro xs
    simp only [trFormula, realize_conjList, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual]
    simp_rw [realize_trTerm B a b xs]
    constructor
    · intro h
      apply B.repr.injective
      ext r
      exact h r
    · intro h r
      rw [h]
  | rel R _ =>
    exact Empty.elim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp [trFormula, ih₁ xs, ih₂ xs]
  | all φ ih =>
    intro xs
    simp only [trFormula, realize_allN, BoundedFormula.realize_all]
    constructor
    · intro h x
      have hx := h (fun r => B.repr x r)
      rw [← packBound_snoc] at hx
      exact (ih (Fin.snoc xs x)).mp hx
    · intro h ys
      let x : L := B.repr.symm (Finsupp.equivFunOnFinite.symm ys)
      have hys : (fun r => B.repr x r) = ys := by
        funext r
        simp [x]
      rw [← hys, ← packBound_snoc]
      exact (ih (Fin.snoc xs x)).mpr (h x)

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R1_H2_R1.H1 := by
  intro p K _ _ _ _ hK L _ _ _ _
  letI := compatibleRingOfRing K
  letI := compatibleRingOfRing L
  let d := Module.finrank K L
  let B : Module.Basis (Fin d) K L := Module.finBasis K L
  intro n m φ
  let m' : ℕ := m * d + (d + d * (d * d))
  let eL : (Fin n × Fin d) ≃ Fin (n * d) := finProdFinEquiv
  let eP : (Fin d ⊕ (Fin d × Fin d × Fin d)) ≃ Fin (d + d * (d * d)) :=
    Equiv.sumCongr (Equiv.refl (Fin d))
      ((Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv) |>.trans
      finSumFinEquiv
  let eR : ((Fin m × Fin d) ⊕ (Fin d ⊕ (Fin d × Fin d × Fin d))) ≃ Fin m' :=
    (Equiv.sumCongr finProdFinEquiv eP).trans finSumFinEquiv
  let eAll : FreeVar n m d ≃ (Fin (n * d) ⊕ Fin m') := Equiv.sumCongr eL eR
  let ψ : Language.ring.Formula (Fin (n * d) ⊕ Fin m') :=
    Formula.relabel (fun x => eAll x) (trFormula (d := d) φ)
  obtain ⟨N, hN⟩ := hK (n * d) m' ψ
  refine ⟨N, ?_⟩
  rintro ⟨a, b, hab⟩
  apply hN
  let a' : Fin N → Fin (n * d) → K := fun i u => B.repr (a i (eL.symm u).1) (eL.symm u).2
  let b' : Fin N → Fin m' → K := fun j w =>
    match eR.symm w with
    | Sum.inl q => B.repr (b j q.1) q.2
    | Sum.inr (Sum.inl r) => B.repr 1 r
    | Sum.inr (Sum.inr t) => B.repr (B t.1 * B t.2.1) t.2.2
  refine ⟨a', b', fun i j => ?_⟩
  have hcomp : Sum.elim (a' i) (b' j) ∘ eAll = packFree B (a i) (b j) := by
    funext x
    rcases x with q | (q | (r | t))
    · simp [eAll, a', packFree]
    · simp [eAll, b', packFree]
    · simp [eAll, b', packFree]
    · simp [eAll, b', packFree]
  have hreal : ψ.Realize (Sum.elim (a' i) (b' j)) ↔ φ.Realize (Sum.elim (a i) (b j)) := by
    change (Formula.relabel (fun x => eAll x) (trFormula (d := d) φ)).Realize (Sum.elim (a' i) (b' j)) ↔ _
    rw [Formula.realize_relabel, hcomp]
    have h0 := realize_trFormula B (a i) (b j) φ Fin.elim0
    have hpb : (packBound B (Fin.elim0 : Fin 0 → L) : Fin 0 → K) = (default : Fin 0 → K) :=
      funext fun x => x.elim0
    have hf0 : (Fin.elim0 : Fin 0 → L) = (default : Fin 0 → L) :=
      funext fun x => x.elim0
    change BoundedFormula.Realize (trFormula (d := d) φ) (packFree B (a i) (b j)) (default : Fin 0 → K) ↔
      BoundedFormula.Realize φ (Sum.elim (a i) (b j)) (default : Fin 0 → L)
    rw [← hpb, ← hf0]
    exact h0
  rw [hreal]
  exact hab i j

end WpStableFieldR1H2R1H1
