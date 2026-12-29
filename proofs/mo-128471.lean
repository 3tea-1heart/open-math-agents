import OMAStatements.S_mo_128471
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_128471

instance rmodZero (R : CommRingStruct) (M : RModule R) : Zero M.Carrier := ⟨M.zero⟩
instance rmodAdd (R : CommRingStruct) (M : RModule R) : Add M.Carrier := ⟨M.add⟩
instance rmodNeg (R : CommRingStruct) (M : RModule R) : Neg M.Carrier := ⟨M.neg⟩

instance rmodAddCommGroup (R : CommRingStruct) (M : RModule R) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem radd_eq {R : CommRingStruct} (M : RModule R) (a b : M.Carrier) : M.add a b = a + b := rfl
theorem rneg_eq {R : CommRingStruct} (M : RModule R) (a : M.Carrier) : M.neg a = -a := rfl
theorem rzero_eq {R : CommRingStruct} (M : RModule R) : M.zero = (0 : M.Carrier) := rfl

theorem pull_add' {R : CommRingStruct} (F : FormDegree R) {S T : Type} (f : S → T)
    (a b : (F.space T).Carrier) : F.pull f (a + b) = F.pull f a + F.pull f b := F.pull_add f a b
theorem pull_neg' {R : CommRingStruct} (F : FormDegree R) {S T : Type} (f : S → T)
    (a : (F.space T).Carrier) : F.pull f (-a) = -F.pull f a := F.pull_neg f a
theorem fMul_add_right' {R : CommRingStruct} (F : FormDegree R) {S : Type} (φ : S → R.Carrier)
    (a b : (F.space S).Carrier) : F.fMul φ (a + b) = F.fMul φ a + F.fMul φ b :=
  F.fMul_add_right φ a b

theorem modFinSum_eq {R : CommRingStruct} (M : RModule R) :
    ∀ (n : Nat) (g : Fin n → M.Carrier), modFinSum R M n g = ∑ i, g i
  | 0, g => by simp [modFinSum, rzero_eq]
  | n + 1, g => by
    rw [modFinSum, modFinSum_eq M n, Fin.sum_univ_succ, radd_eq]
    rfl

theorem pull_sum' {R : CommRingStruct} (F : FormDegree R) {S T : Type} (f : S → T) :
    ∀ (n : Nat) (g : Fin n → (F.space T).Carrier),
      F.pull f (modFinSum R (F.space T) n g) = modFinSum R (F.space S) n (fun i => F.pull f (g i))
  | 0, g => by simp [modFinSum, F.pull_zero]
  | n + 1, g => by
    rw [modFinSum, modFinSum, F.pull_add, pull_sum' F f n]

theorem fMul_sum' {R : CommRingStruct} (F : FormDegree R) {S : Type} (ω : (F.space S).Carrier) :
    ∀ (n : Nat) (φ : Fin n → S → R.Carrier),
      modFinSum R (F.space S) n (fun i => F.fMul (φ i) ω) =
        F.fMul (fun s => ringFinSum R n (fun i => φ i s)) ω
  | 0, φ => by simp only [modFinSum, ringFinSum]; exact (F.fMul_zero ω).symm
  | n + 1, φ => by
    rw [modFinSum, fMul_sum' F ω n (fun i => φ i.succ)]
    exact (F.fMul_add_left _ _ ω).symm

theorem triv_of_zero_eq_one {R : CommRingStruct} (h : R.zero = R.one) (F : FormDegree R)
    (S : Type) (ω : (F.space S).Carrier) : ω = 0 := by
  have h1 := F.fMul_one ω
  rw [← h, F.fMul_zero] at h1
  exact h1.symm

theorem sec_or_triv {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X) :
    (∃ s : X → U, ∀ x, cov.π (s x) = x) ∨ R.zero = R.one := by
  rcases h : cov.rank with _ | n
  · by_cases hX : Nonempty X
    · right
      obtain ⟨x⟩ := hX
      have := cov.pou_sum x
      revert this
      generalize cov.pou = p
      generalize cov.rank = r at h p
      subst h
      intro this
      exact this
    · left
      exact ⟨fun x => (hX ⟨x⟩).elim, fun x => (hX ⟨x⟩).elim⟩
  · left
    exact ⟨cov.sec (h ▸ (0 : Fin (n + 1))), cov.sec_spec _⟩

theorem inj_part {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (F : FormDegree R) (ω₁ ω₂ : (F.space X).Carrier) (h : F.pull cov.π ω₁ = F.pull cov.π ω₂) :
    ω₁ = ω₂ := by
  rcases sec_or_triv cov with ⟨s, hs⟩ | ht
  · have key : ∀ ω : (F.space X).Carrier, F.pull s (F.pull cov.π ω) = ω := by
      intro ω
      rw [F.pull_comp]
      have : (fun x => cov.π (s x)) = id := funext hs
      rw [this, F.pull_id]
    rw [← key ω₁, h, key]
  · rw [triv_of_zero_eq_one ht F X ω₁, triv_of_zero_eq_one ht F X ω₂]

theorem desc_part {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (F : FormDegree R) (α : (F.space U).Carrier) :
    F.pull (fibProj2 cov.π) α = F.pull (fibProj1 cov.π) α ↔
      ∃ ξ : (F.space X).Carrier, F.pull cov.π ξ = α := by
  constructor
  · intro h
    rcases sec_or_triv cov with ⟨s, hs⟩ | ht
    · refine ⟨F.pull s α, ?_⟩
      let g : U → FibProd2 cov.π := fun u => ⟨(s (cov.π u), u), hs (cov.π u)⟩
      have h2 := congrArg (F.pull g) h
      rw [F.pull_comp, F.pull_comp] at h2
      have e1 : (fun u => fibProj2 cov.π (g u)) = id := rfl
      have e2 : (fun u => fibProj1 cov.π (g u)) = fun u => s (cov.π u) := rfl
      rw [e1, e2, F.pull_id] at h2
      rw [F.pull_comp]
      exact h2.symm
    · exact ⟨0, (triv_of_zero_eq_one ht F U _).trans (triv_of_zero_eq_one ht F U α).symm⟩
  · rintro ⟨ξ, rfl⟩
    rw [F.pull_comp, F.pull_comp]
    congr 1
    funext p
    exact p.2.symm

theorem cocycle_part {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (F : FormDegree R) (κ : (F.space (FibProd2 cov.π)).Carrier) :
    (F.space (FibProd3 cov.π)).add
        (F.pull (fibProj12 cov.π) κ) (F.pull (fibProj23 cov.π) κ) =
        F.pull (fibProj13 cov.π) κ ↔
      ∃ lam : (F.space U).Carrier,
        (F.space (FibProd2 cov.π)).add
          (F.pull (fibProj2 cov.π) lam)
          ((F.space (FibProd2 cov.π)).neg (F.pull (fibProj1 cov.π) lam)) = κ := by
  simp only [radd_eq, rneg_eq]
  constructor
  · intro hc
    let g : Fin cov.rank → U → FibProd2 cov.π :=
      fun i u => ⟨(cov.sec i (cov.π u), u), cov.sec_spec i (cov.π u)⟩
    let φ : Fin cov.rank → FibProd2 cov.π → R.Carrier := fun i p => cov.pou i (cov.π p.1.1)
    refine ⟨modFinSum R (F.space U) cov.rank
      (fun i => F.fMul (fun u => cov.pou i (cov.π u)) (F.pull (g i) κ)), ?_⟩
    rw [pull_sum', pull_sum']
    simp only [F.pull_fMul, F.pull_comp]
    have hφ : ∀ i, (fun p : FibProd2 cov.π => cov.pou i (cov.π (fibProj2 cov.π p))) = φ i := by
      intro i; funext p
      simp only [φ, fibProj2]
      rw [p.2]
    have hφ1 : ∀ i, (fun p : FibProd2 cov.π => cov.pou i (cov.π (fibProj1 cov.π p))) = φ i := by
      intro i; rfl
    simp only [hφ, hφ1]
    have hcoc : ∀ i, F.pull (fun p => g i (fibProj2 cov.π p)) κ =
        F.pull (fun p => g i (fibProj1 cov.π p)) κ + κ := by
      intro i
      let h : FibProd2 cov.π → FibProd3 cov.π := fun p =>
        ⟨(cov.sec i (cov.π p.1.1), p.1.1, p.1.2), ⟨cov.sec_spec i _, p.2⟩⟩
      have e := congrArg (F.pull h) hc
      rw [pull_add', F.pull_comp, F.pull_comp, F.pull_comp] at e
      have e12 : (fun p => fibProj12 cov.π (h p)) = fun p => g i (fibProj1 cov.π p) := rfl
      have e23 : (fun p => fibProj23 cov.π (h p)) = id := rfl
      have e13 : (fun p => fibProj13 cov.π (h p)) = fun p => g i (fibProj2 cov.π p) := by
        funext p
        apply Subtype.ext
        simp only [fibProj13, fibProj2, h, g]
        rw [p.2]
      rw [e12, e23, e13, F.pull_id] at e
      exact e.symm
    simp only [hcoc]
    rw [modFinSum_eq, modFinSum_eq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have : ∀ i, F.fMul (φ i) (F.pull (fun p => g i (fibProj1 cov.π p)) κ + κ) -
        F.fMul (φ i) (F.pull (fun p => g i (fibProj1 cov.π p)) κ) = F.fMul (φ i) κ := by
      intro i
      rw [fMul_add_right']
      abel
    simp only [this]
    rw [← modFinSum_eq, fMul_sum']
    have hs : (fun s : FibProd2 cov.π => ringFinSum R cov.rank (fun i => φ i s)) =
        fun _ => R.one := by
      funext s; exact cov.pou_sum _
    rw [hs, F.fMul_one]
  · rintro ⟨lam, rfl⟩
    rw [pull_add', pull_add', pull_add', pull_neg', pull_neg', pull_neg']
    simp only [F.pull_comp]
    have a1 : (fun t => fibProj2 cov.π (fibProj12 cov.π t)) =
        (fun t => fibProj1 cov.π (fibProj23 cov.π t)) := rfl
    have a2 : (fun t => fibProj1 cov.π (fibProj12 cov.π t)) =
        (fun t => fibProj1 cov.π (fibProj13 cov.π t)) := rfl
    have a3 : (fun t => fibProj2 cov.π (fibProj23 cov.π t)) =
        (fun t => fibProj2 cov.π (fibProj13 cov.π t)) := rfl
    rw [a1, a2, a3]
    abel

theorem part1 : ∀ (R : CommRingStruct) (U X : Type) (cov : SubmersionCover R U X)
    (Ω : FormDegree R),
      (∀ ω₁ ω₂ : (Ω.space X).Carrier, Ω.pull cov.π ω₁ = Ω.pull cov.π ω₂ → ω₁ = ω₂) ∧
      (∀ α : (Ω.space U).Carrier,
        Ω.pull (fibProj2 cov.π) α = Ω.pull (fibProj1 cov.π) α ↔
        ∃ ξ : (Ω.space X).Carrier, Ω.pull cov.π ξ = α) ∧
      (∀ κ : (Ω.space (FibProd2 cov.π)).Carrier,
        (Ω.space (FibProd3 cov.π)).add
          (Ω.pull (fibProj12 cov.π) κ) (Ω.pull (fibProj23 cov.π) κ) =
          Ω.pull (fibProj13 cov.π) κ ↔
        ∃ lam : (Ω.space U).Carrier,
          (Ω.space (FibProd2 cov.π)).add
            (Ω.pull (fibProj2 cov.π) lam)
            ((Ω.space (FibProd2 cov.π)).neg (Ω.pull (fibProj1 cov.π) lam)) = κ) :=
  fun _ _ _ cov Ω => ⟨inj_part cov Ω, desc_part cov Ω, cocycle_part cov Ω⟩

theorem d2_sub' {R : CommRingStruct} (D : DeRhamSegment R) {S : Type}
    (a b : (D.form2.space S).Carrier) : D.d2 (a + -b) = D.d2 a + -D.d2 b := by
  exact (D.d2_add a (-b)).trans (congrArg _ (D.d2_neg b))

theorem part2 {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (D : DeRhamSegment R) (κ : (D.form2.space (FibProd2 cov.π)).Carrier)
    (hd : D.d2 κ = (D.form3.space (FibProd2 cov.π)).zero)
    (hc : (D.form2.space (FibProd3 cov.π)).add
        (D.form2.pull (fibProj12 cov.π) κ) (D.form2.pull (fibProj23 cov.π) κ) =
        D.form2.pull (fibProj13 cov.π) κ) :
    ∃ (lam : (D.form2.space U).Carrier) (ξ : (D.form3.space X).Carrier),
        (D.form2.space (FibProd2 cov.π)).add
          (D.form2.pull (fibProj2 cov.π) lam)
          ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam)) = κ ∧
        D.d2 lam = D.form3.pull cov.π ξ ∧
        D.d3 ξ = (D.form4.space X).zero := by
  obtain ⟨lam, hl⟩ := (cocycle_part cov D.form2 κ).mp hc
  have h3 : D.form3.pull (fibProj2 cov.π) (D.d2 lam) = D.form3.pull (fibProj1 cov.π) (D.d2 lam) := by
    rw [← D.d2_pull, ← D.d2_pull]
    have := congrArg D.d2 hl
    rw [radd_eq, rneg_eq, d2_sub', hd, rzero_eq] at this
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact this)
  obtain ⟨ξ, hξ⟩ := (desc_part cov D.form3 _).mp h3
  refine ⟨lam, ξ, hl, hξ.symm, ?_⟩
  apply inj_part cov D.form4
  rw [← D.d3_pull, hξ, D.d3_d2, D.form4.pull_zero]

theorem part3 {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (D : DeRhamSegment R) (κ : (D.form2.space (FibProd2 cov.π)).Carrier)
    (lam1 lam2 : (D.form2.space U).Carrier) (ξ1 ξ2 : (D.form3.space X).Carrier)
    (h1 : (D.form2.space (FibProd2 cov.π)).add
        (D.form2.pull (fibProj2 cov.π) lam1)
        ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam1)) = κ)
    (h2 : (D.form2.space (FibProd2 cov.π)).add
        (D.form2.pull (fibProj2 cov.π) lam2)
        ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam2)) = κ)
    (e1 : D.d2 lam1 = D.form3.pull cov.π ξ1) (e2 : D.d2 lam2 = D.form3.pull cov.π ξ2) :
    ∃ β : (D.form2.space X).Carrier,
        (D.form3.space X).add ξ2 ((D.form3.space X).neg ξ1) = D.d2 β := by
  have hδ : D.form2.pull (fibProj2 cov.π) (lam2 + -lam1) =
      D.form2.pull (fibProj1 cov.π) (lam2 + -lam1) := by
    rw [pull_add', pull_add', pull_neg', pull_neg']
    simp only [radd_eq, rneg_eq] at h1 h2 ⊢
    have : D.form2.pull (fibProj2 cov.π) lam2 - D.form2.pull (fibProj1 cov.π) lam2 =
        D.form2.pull (fibProj2 cov.π) lam1 - D.form2.pull (fibProj1 cov.π) lam1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, h1, h2]
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  obtain ⟨β, hβ⟩ := (desc_part cov D.form2 _).mp hδ
  refine ⟨β, ?_⟩
  apply inj_part cov D.form3
  rw [← D.d2_pull, hβ, d2_sub', e1, e2, radd_eq, rneg_eq, pull_add', pull_neg']

theorem part4 :
    ∃ (κ : (witnessDeRham.form2.space (FibProd2 boolCover.π)).Carrier)
       (lam : (witnessDeRham.form2.space Bool).Carrier)
       (ξ : (witnessDeRham.form3.space Unit).Carrier),
      κ ≠ (witnessDeRham.form2.space (FibProd2 boolCover.π)).zero ∧
      lam ≠ (witnessDeRham.form2.space Bool).zero ∧
      ξ ≠ (witnessDeRham.form3.space Unit).zero ∧
      witnessDeRham.d2 κ = (witnessDeRham.form3.space (FibProd2 boolCover.π)).zero ∧
      (witnessDeRham.form2.space (FibProd3 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj12 boolCover.π) κ)
        (witnessDeRham.form2.pull (fibProj23 boolCover.π) κ) =
        witnessDeRham.form2.pull (fibProj13 boolCover.π) κ ∧
      (witnessDeRham.form2.space (FibProd2 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj2 boolCover.π) lam)
        ((witnessDeRham.form2.space (FibProd2 boolCover.π)).neg
          (witnessDeRham.form2.pull (fibProj1 boolCover.π) lam)) = κ ∧
      witnessDeRham.d2 lam = witnessDeRham.form3.pull boolCover.π ξ ∧
      witnessDeRham.d3 ξ = (witnessDeRham.form4.space Unit).zero := by
  let lam : Bool → Int × Int := fun b => (if b then 1 else 0, 1)
  refine ⟨(witnessDeRham.form2.space (FibProd2 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj2 boolCover.π) lam)
        ((witnessDeRham.form2.space (FibProd2 boolCover.π)).neg
          (witnessDeRham.form2.pull (fibProj1 boolCover.π) lam)), lam, fun _ => (1 : Int),
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro h
    have := congrFun h ⟨(false, true), rfl⟩
    simp [witnessDeRham, witnessForm2, intPairFormMod, lam, fibProj1, fibProj2] at this
  · intro h
    have := congrFun h true
    simp [witnessDeRham, witnessForm2, intPairFormMod, lam] at this
  · intro h
    have := congrFun h ()
    simp [witnessDeRham, witnessForm3, intScalarFormMod] at this
  · funext p
    simp [witnessDeRham, witnessForm2, witnessForm3, intPairFormMod, intScalarFormMod, lam]
  · funext t
    obtain ⟨⟨a, b, c⟩, _⟩ := t
    cases a <;> cases b <;> cases c <;> rfl

theorem part5 : ∃ ξ : (witnessForm3.space Unit).Carrier,
      ξ ≠ (witnessForm3.space Unit).zero ∧
      witnessForm3.pull (Empty.elim : Empty → Unit) ξ = (witnessForm3.space Empty).zero := by
  refine ⟨fun _ => (1 : Int), ?_, ?_⟩
  · intro h
    have := congrFun h ()
    simp [witnessForm3, intScalarFormMod] at this
  · funext e
    exact e.elim

end OMA.S_mo_128471

theorem OMA.solution : type_of% @OMA.S_mo_128471.main :=
  ⟨OMA.S_mo_128471.part1, fun _ _ _ cov D κ hd hc => OMA.S_mo_128471.part2 cov D κ hd hc,
    fun _ _ _ cov D κ l1 l2 x1 x2 h1 h2 e1 e2 => OMA.S_mo_128471.part3 cov D κ l1 l2 x1 x2 h1 h2 e1 e2,
    OMA.S_mo_128471.part4, OMA.S_mo_128471.part5⟩
