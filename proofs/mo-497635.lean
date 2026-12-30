import OMAStatements.S_mo_497635
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_497635

theorem pf_v5_of_inj {S T : StratSpace} (f : StratMor S T)
    (hX : IsOpenEmbedding S.top T.top f.mapX)
    (hP : ∀ a b, f.mapP a = f.mapP b → a = b) : IsOpenEmbV5 f := by
  refine ⟨hX, fun a => ⟨?_, ?_, ?_⟩⟩
  · intro x1 x2 h
    exact Subtype.ext (hX.1 _ _ (congrArg Subtype.val h))
  · rintro W ⟨U, hU, hWU⟩
    exact ⟨fun x => U (f.mapX x), hX.2.1 U hU, fun x => hWU _⟩
  · rintro W ⟨U, hU, hWU⟩
    refine ⟨fun y => ∃ x, U x ∧ f.mapX x = y, hX.2.2 U hU, fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨x, hW, he⟩
      exact ⟨x.1, (hWU x).1 hW, congrArg Subtype.val he⟩
    · rintro ⟨x, hUx, he⟩
      have hs : S.str x = a := by
        apply hP
        rw [← f.comm, he]
        exact y.2
      exact ⟨⟨x, hs⟩, (hWU _).2 hUx, Subtype.ext he⟩

theorem pf_sub_disc {X : Type} (τ : TopSpace X) (hτ : ∀ U, τ.IsOpen U) (S : X → Prop)
    (W : {x // S x} → Prop) : (subspaceTop τ S).IsOpen W :=
  ⟨fun y => ∃ h : S y, W ⟨y, h⟩, hτ _, fun x => ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩⟩

theorem pf_incl_emb (T : StratSpace) (U : T.X → Prop) (hU : T.top.IsOpen U) :
    IsOpenEmbedding (openRestrict T U).top T.top (openRestrictIncl T U).mapX := by
  refine ⟨fun x1 x2 h => Subtype.ext h, fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩, ?_⟩
  rintro W ⟨V, hV, hWV⟩
  refine cast ?_ (T.top.isOpen_inter hV hU)
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y, h2⟩, (hWV ⟨y, h2⟩).2 h1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hWV x).1 hx, x.2⟩

end OMA.S_mo_497635

theorem OMA.solution : type_of% @OMA.S_mo_497635.main := by
  open OMA.S_mo_497635 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro S T f h
    exact pf_v5_of_inj f h.1 h.2.1
  · intro S T f h
    exact h.1
  · refine ⟨⟨fun _ _ _ => rfl, fun _ _ => trivial, fun _ _ => trivial⟩,
      fun a => ⟨fun _ _ _ => Subtype.ext rfl, fun _ _ => pf_sub_disc _ (fun _ => trivial) _ _,
        fun _ _ => pf_sub_disc _ (fun _ => trivial) _ _⟩⟩
  · rintro ⟨_, _, _, hO⟩
    have := hO (fun _ => True) (fun _ _ h _ => h) false true ⟨(), trivial, rfl⟩ (Or.inl rfl)
    obtain ⟨_, _, h⟩ := this
    exact Bool.false_ne_true h
  · refine ⟨fun _ _ h => h, fun _ h => h, ?_⟩
    intro U hU a b ⟨x, hx, he⟩ hab
    subst he
    exact ⟨b, hU _ _ hx hab, rfl⟩
  · rintro ⟨_, h⟩
    obtain ⟨_, _, hO⟩ := h false
    obtain ⟨U, hU, hVU⟩ := hO (fun _ => True)
      ⟨fun _ => True, (alexandroffTop poset01).isOpen_univ, fun _ => Iff.rfl⟩
    have h0 : U false := (hVU ⟨false, rfl⟩).1 ⟨⟨false, rfl⟩, trivial, rfl⟩
    have h1 := (hVU ⟨true, rfl⟩).2 (hU false true h0 (Or.inl rfl))
    obtain ⟨x, _, hx⟩ := h1
    have := congrArg Subtype.val hx
    have h2 : x.1 = false := x.2
    simp only [morFHNotV5] at this
    rw [h2] at this
    exact Bool.false_ne_true this
  · intro T U hU
    refine ⟨pf_v5_of_inj _ (pf_incl_emb T U hU) (fun a b h => Subtype.ext h), ?_⟩
    rintro ⟨q, y, hy, he⟩
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  · intro T
    constructor
    · intro h U hU a b ha hab
      obtain ⟨_, _, _, hO⟩ := h U hU
      obtain ⟨x, hx, he⟩ := ha
      obtain ⟨p, _, hp⟩ := hO (fun _ => True) (fun _ _ h _ => h) a b ⟨⟨a, x, hx, he⟩, trivial, rfl⟩ hab
      obtain ⟨y, hy, hye⟩ := p.2
      exact ⟨y, hy, hye.trans hp⟩
    · intro hO U hU
      refine ⟨pf_incl_emb T U hU, fun a b h => Subtype.ext h, fun W hW a b h hab => hW _ _ h hab, ?_⟩
      intro W hW a b ⟨p, hWp, hpa⟩ hab
      obtain ⟨x, hx, hxe⟩ := p.2
      have hb := hO U hU a b ⟨x, hx, hxe.trans hpa⟩ hab
      refine ⟨⟨b, hb⟩, hW p ⟨b, hb⟩ hWp ?_, rfl⟩
      have hpa' : p.1 = a := hpa
      show T.poset.le p.1 b
      rw [hpa']; exact hab
  · rintro ⟨S, f, ⟨hX, hPi, _, hPo⟩, hsurj, himg⟩
    obtain ⟨x0, hx0⟩ := (himg false).2 rfl
    have key : ∀ p, f.mapP p = false := by
      intro p
      obtain ⟨x, rfl⟩ := hsurj p
      rw [← f.comm]
      exact (himg _).1 ⟨x, rfl⟩
    have := hPo (fun _ => True) (fun _ _ h _ => h) false true ⟨S.str x0, trivial, key _⟩ (Or.inl rfl)
    obtain ⟨p, _, hp⟩ := this
    rw [key] at hp
    exact Bool.false_ne_true hp
