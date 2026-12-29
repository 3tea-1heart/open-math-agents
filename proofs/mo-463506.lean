import OMAStatements.S_mo_463506
import Mathlib
-- Credit: @pankajarm

namespace OMA.R463506
open OMA.S_mo_463506

theorem notPow (S : MemStruct) (hne : Nonempty S.U) (hD : DeExtensionality S) :
    ¬ UsualPowerset S := by
  intro hP
  obtain ⟨A⟩ := hne
  obtain ⟨P, hP⟩ := hP A
  exact hD A ⟨P, fun A' h => hP A' (fun z hz => (h z).1 hz)⟩

theorem notFER (S : MemStruct) (hne : Nonempty S.U) (hpair : Pairing S)
    (hD : DeExtensionality S) : ¬ FullExtReplacement S := by
  intro hF
  obtain ⟨a⟩ := hne
  obtain ⟨p, hp⟩ := hpair a a
  obtain ⟨B, hB⟩ := hF p (fun _ y => Coext S y a)
    (fun x y1 y2 h1 h2 z => (h1 z).trans (h2 z).symm)
  exact hD a ⟨B, fun A' h => hB a ((hp a).2 (Or.inl rfl)) A' h⟩

theorem collUnion (S : MemStruct) (hC : Collection S) (hU : UnionAx S) :
    Boundedness S ∧ ExtReplacement S := by
  constructor
  · intro A R hR
    obtain ⟨B', hB'⟩ := hC A (fun x b => ∀ y, R x y → S.mem y b) hR
    obtain ⟨u, hu⟩ := hU B'
    refine ⟨u, fun x hx y hy => ?_⟩
    obtain ⟨b, hb, hb2⟩ := hB' x hx
    exact (hu y).2 ⟨b, hb, hb2 y hy⟩
  · intro A R _ htot
    exact hC A R htot

inductive HF : Type
  | mk : List HF → ℕ → HF

def HF.ch : HF → List HF
  | HF.mk l _ => l

def HF.tag : HF → ℕ
  | HF.mk _ n => n

abbrev hfS : MemStruct := ⟨HF, fun x y => x ∈ y.ch⟩

theorem hf_deext : DeExtensionality hfS := by
  rintro A ⟨B, hB⟩
  let n := (B.ch.map HF.tag).sum + 1
  have hc : Coext hfS (HF.mk A.ch n) A := by
    intro z; cases A; exact Iff.rfl
  have hm : HF.mk A.ch n ∈ B.ch := hB _ hc
  have : (HF.mk A.ch n).tag ∈ B.ch.map HF.tag := List.mem_map_of_mem hm
  have h2 := List.le_sum_of_mem this
  simp [HF.tag, n] at h2

theorem hf_pair : Pairing hfS := by
  intro a b
  refine ⟨HF.mk [a, b] 0, fun z => ?_⟩
  show z ∈ ([a, b] : List HF) ↔ (z : HF) = a ∨ (z : HF) = b
  simp

theorem hf_union : UnionAx hfS := by
  intro A
  refine ⟨HF.mk (A.ch.flatMap HF.ch) 0, fun z => ?_⟩
  show (z : HF) ∈ (A : HF).ch.flatMap HF.ch ↔ ∃ x : HF, x ∈ (A : HF).ch ∧ (z : HF) ∈ x.ch
  simp [List.mem_flatMap]

theorem part3a : ∃ S : MemStruct,
      (∃ x y : S.U, S.mem x y) ∧
      DeExtensionality S ∧
      ¬ Extensionality S ∧
      ¬ UsualPowerset S ∧
      ¬ FullExtReplacement S ∧
      HasEmpty S ∧
      Pairing S ∧
      UnionAx S := by
  refine ⟨hfS, ⟨HF.mk [] 0, HF.mk [HF.mk [] 0] 0, ?_⟩, hf_deext, ?_,
    notPow hfS ⟨HF.mk [] 0⟩ hf_deext, notFER hfS ⟨HF.mk [] 0⟩ hf_pair hf_deext,
    ⟨HF.mk [] 0, fun z h => ?_⟩, hf_pair, hf_union⟩
  · show HF.mk [] 0 ∈ [HF.mk [] 0]
    simp
  · intro h
    have := h (HF.mk [] 0) (HF.mk [] 1) (fun z => Iff.rfl)
    simp at this
  · exact (List.not_mem_nil h).elim

def boolS : MemStruct := ⟨Bool, fun x y => y = true ∧ x = false⟩

theorem part3b : ∃ S : MemStruct,
      (∃ x y : S.U, S.mem x y) ∧
      Extensionality S ∧
      ¬ DeExtensionality S := by
  refine ⟨boolS, ⟨false, true, rfl, rfl⟩, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y
    · rfl
    · have := (h false).2 ⟨rfl, rfl⟩
      exact absurd this.1 (by decide)
    · have := (h false).1 ⟨rfl, rfl⟩
      exact absurd this.1 (by decide)
    · rfl
  · intro h
    refine h false ⟨true, fun A' hA' => ⟨rfl, ?_⟩⟩
    cases A'
    · rfl
    · have := (hA' false).1 ⟨rfl, rfl⟩
      exact absurd this.1 (by decide)

section P1
variable (M : ZFBaseModel)

def tagS : MemStruct := ⟨M.U × M.U, fun x y => M.mem (M.pair x.1 x.2) y.1⟩

theorem pinj {x y : M.U × M.U} (h : M.pair x.1 x.2 = M.pair y.1 y.2) : x = y := by
  obtain ⟨h1, h2⟩ := M.pair_inj h
  exact Prod.ext h1 h2

theorem noUniv (V : M.U) (hV : ∀ y, M.mem y V) : False := by
  obtain ⟨R, hR⟩ := M.separation V (fun x => ¬ M.mem x x)
  have := hR R
  by_cases h : M.mem R R
  · exact (this.1 h).2 h
  · exact h (this.2 ⟨hV R, h⟩)

theorem t_deext : DeExtensionality (tagS M) := by
  rintro A ⟨B, hB⟩
  obtain ⟨V, hV⟩ := M.replacement B.1 (fun z y => z = M.pair A.1 y)
    (fun x y1 y2 h1 h2 => (M.pair_inj (h1.symm.trans h2)).2)
  refine noUniv M V (fun y => (hV y).2 ⟨_, hB (A.1, y) (fun z => Iff.rfl), rfl⟩)

theorem t_empty : HasEmpty (tagS M) := by
  obtain ⟨e, he⟩ := M.hasEmpty
  exact ⟨(e, e), fun z => he _⟩

theorem t_pair : Pairing (tagS M) := by
  intro a b
  obtain ⟨p, hp⟩ := M.pairing (M.pair a.1 a.2) (M.pair b.1 b.2)
  refine ⟨(p, p), fun z => ?_⟩
  show M.mem (M.pair z.1 z.2) p ↔ _
  rw [hp]
  constructor
  · rintro (h | h)
    · exact Or.inl (pinj M h)
    · exact Or.inr (pinj M h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem t_union : UnionAx (tagS M) := by
  intro A
  obtain ⟨D, hD⟩ := M.replacement A.1 (fun z x => ∃ y, z = M.pair x y)
    (fun z y1 y2 ⟨a, ha⟩ ⟨b, hb⟩ => (M.pair_inj (ha.symm.trans hb)).1)
  obtain ⟨u, hu⟩ := M.unionAx D
  refine ⟨(u, u), fun z => ?_⟩
  show M.mem (M.pair z.1 z.2) u ↔ ∃ x : M.U × M.U, M.mem (M.pair x.1 x.2) A.1 ∧
    M.mem (M.pair z.1 z.2) x.1
  rw [hu]
  constructor
  · rintro ⟨x, hx, hzx⟩
    obtain ⟨w, hw, y, rfl⟩ := (hD x).1 hx
    exact ⟨(x, y), hw, hzx⟩
  · rintro ⟨x, hx, hzx⟩
    exact ⟨x.1, (hD x.1).2 ⟨_, hx, x.2, rfl⟩, hzx⟩

theorem t_sep : Separation (tagS M) := by
  intro A P
  obtain ⟨c, hc⟩ := M.separation A.1 (fun w => ∃ x : M.U × M.U, w = M.pair x.1 x.2 ∧ P x)
  refine ⟨(c, c), fun z => ?_⟩
  show M.mem (M.pair z.1 z.2) c ↔ M.mem (M.pair z.1 z.2) A.1 ∧ P z
  rw [hc]
  constructor
  · rintro ⟨h1, x, hx, hP⟩
    rw [← pinj M hx] at hP
    exact ⟨h1, hP⟩
  · rintro ⟨h1, hP⟩
    exact ⟨h1, z, rfl, hP⟩

theorem t_repl : Replacement (tagS M) := by
  intro A R hR
  obtain ⟨b, hb⟩ := M.replacement A.1
    (fun z w => ∃ x y : M.U × M.U, z = M.pair x.1 x.2 ∧ w = M.pair y.1 y.2 ∧ R x y)
    (by
      rintro z w1 w2 ⟨x, y, rfl, rfl, h⟩ ⟨x', y', hx, rfl, h'⟩
      rw [← pinj M hx] at h'
      rw [hR x y y' h h'])
  refine ⟨(b, b), fun y => ?_⟩
  show M.mem (M.pair y.1 y.2) b ↔ ∃ x : M.U × M.U, M.mem (M.pair x.1 x.2) A.1 ∧ R x y
  rw [hb]
  constructor
  · rintro ⟨z, hz, x, y', rfl, hy, h⟩
    rw [← pinj M hy] at h
    exact ⟨x, hz, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, hx, x, y, rfl, rfl, h⟩

theorem t_coll : Collection (tagS M) := by
  classical
  intro A R htot
  obtain ⟨B, hB⟩ := M.collection A.1
    (fun z w => ∀ x : M.U × M.U, z = M.pair x.1 x.2 → ∃ y : M.U × M.U, w = M.pair y.1 y.2 ∧ R x y)
    (by
      intro z hz
      by_cases h : ∃ x : M.U × M.U, z = M.pair x.1 x.2
      · obtain ⟨x, rfl⟩ := h
        obtain ⟨y, hy⟩ := htot x hz
        refine ⟨M.pair y.1 y.2, fun x' hx' => ?_⟩
        rw [← pinj M hx']
        exact ⟨y, rfl, hy⟩
      · exact ⟨z, fun x hx => (h ⟨x, hx⟩).elim⟩)
  refine ⟨(B, B), fun x hx => ?_⟩
  obtain ⟨w, hw, h⟩ := hB _ hx
  obtain ⟨y, rfl, hy⟩ := h x rfl
  exact ⟨y, hw, hy⟩

theorem t_powstar : PowersetStar (tagS M) := by
  intro A
  obtain ⟨e, he⟩ := M.hasEmpty
  obtain ⟨Pc, hPc⟩ := M.powerset A.1
  obtain ⟨P, hP⟩ := M.replacement Pc (fun z w => w = M.pair z e)
    (fun x y1 y2 h1 h2 => h1.trans h2.symm)
  refine ⟨(P, P), fun y hy => ?_⟩
  obtain ⟨d, hd⟩ := M.separation y.1 (fun w => ∃ a b, w = M.pair a b)
  refine ⟨(d, e), ?_, ?_⟩
  · show M.mem (M.pair d e) P
    refine (hP _).2 ⟨d, hPc d ?_, rfl⟩
    intro w hw
    obtain ⟨hw1, a, b, rfl⟩ := (hd w).1 hw
    exact hy (a, b) hw1
  · intro z
    show M.mem (M.pair z.1 z.2) d ↔ M.mem (M.pair z.1 z.2) y.1
    rw [hd]
    exact ⟨fun h => h.1, fun h => ⟨h, _, _, rfl⟩⟩

theorem part1 (M : ZFBaseModel) : ∃ S : MemStruct,
        DeExtensionality S ∧
        ¬ Extensionality S ∧
        PowersetStar S ∧
        ¬ UsualPowerset S ∧
        HasEmpty S ∧
        Pairing S ∧
        UnionAx S ∧
        Separation S ∧
        Replacement S ∧
        Collection S ∧
        Boundedness S ∧
        ExtReplacement S := by
  obtain ⟨e, he⟩ := M.hasEmpty
  have hne : Nonempty (tagS M).U := ⟨(e, e)⟩
  refine ⟨tagS M, t_deext M, ?_, t_powstar M, notPow _ hne (t_deext M), t_empty M,
    t_pair M, t_union M, t_sep M, t_repl M, t_coll M,
    (collUnion _ (t_coll M) (t_union M)).1, (collUnion _ (t_coll M) (t_union M)).2⟩
  intro hE
  obtain ⟨p, hp⟩ := M.pairing e e
  have h1 := hE (e, e) (e, p) (fun z => Iff.rfl)
  have h2 : p = e := (congrArg Prod.snd h1).symm
  exact he e (h2 ▸ (hp e).2 (Or.inl rfl))

end P1

end OMA.R463506

theorem OMA.solution : type_of% @OMA.S_mo_463506.main :=
  ⟨OMA.R463506.part1, OMA.R463506.notPow, OMA.R463506.notFER, OMA.R463506.collUnion,
    OMA.R463506.part3a, OMA.R463506.part3b⟩
