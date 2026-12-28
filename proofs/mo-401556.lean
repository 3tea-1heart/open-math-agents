import OMAStatements.S_mo_401556

section

open OMA.S_mo_401556

private lemma tors {Y Z W : AbGroup} {g : Y.carrier →+ Z.carrier} {h : Z.carrier →+ W.carrier}
    (h2 : ExactAt g h) (hW : IsTorsion W) (hY : ∀ y, ∃ d : PosNat, g (d.1 • y) = 0) :
    IsTorsion Z := fun z => by
  obtain ⟨n, hn⟩ := hW (h z)
  obtain ⟨y, hy⟩ := (h2 (n.1 • z)).1 (by rw [map_nsmul, hn])
  obtain ⟨d, hd⟩ := hY y
  refine ⟨⟨_, Nat.mul_pos n.2 d.2⟩, ?_⟩
  rw [mul_nsmul, ← hy, ← map_nsmul, hd]

private lemma torsIff {X Y Z W : AbGroup} {f : X.carrier →+ Y.carrier} {g : Y.carrier →+ Z.carrier}
    {h : Z.carrier →+ W.carrier} (h1 : ExactAt f g) (h2 : ExactAt g h) (hW : IsTorsion W) :
    IsTorsion Z ↔ ∀ y, ∃ d : PosNat, ∃ x, f x = d.1 • y :=
  ⟨fun hZ y => (hZ (g y)).imp fun _ hd => (h1 _).1 (by rw [map_nsmul, hd]),
   fun hc => tors h2 hW fun y => (hc y).imp fun _ hx => (h1 _).2 hx⟩

private lemma dA (m k : ℕ) (x : ((counterexA m).obj k).carrier) :
    ((counterexA m).d k x).1 = if k = m then x.1 else 0 := by
  dsimp only [counterexA]
  split <;> rfl

private lemma fA (m k : ℕ) (x : ((counterexA m).obj k).carrier) :
    ((counterexMap m).f k x).1 = if k = m then x.1 else 0 := by
  dsimp only [counterexMap]
  split <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_401556.main :=
by
  refine (fun H => ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩, fun m => ⟨?_, ?_, ?_, ?_, ?_⟩⟩) ?_
  · intro A B r hsurj
    refine ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)),
      fun a => ⟨fun ha => ⟨⟨⟨a.1, congrArg Subtype.val ha⟩, Subtype.ext a.2⟩, rfl⟩, ?_⟩,
      fun b => ⟨fun hb => ?_, ?_⟩, Quotient.ind fun k => ⟨fun hk => ?_, ?_⟩,
      fun n => ⟨Quotient.ind fun a => ⟨fun ha => ?_, ?_⟩, Quotient.ind fun b => ⟨fun hb => ?_, ?_⟩,
        Quotient.ind fun k => ⟨fun hk => ?_, ?_⟩⟩⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext x.1.2
    · obtain ⟨k, hk⟩ := Quotient.exact hb
      exact ⟨⟨(hsurj 0 b.1).choose - k.1, (map_sub (A.d 0) _ _).trans
          (sub_eq_zero.2 ((congrArg Subtype.val hk).trans (sub_zero _)).symm)⟩,
        Subtype.ext ((map_sub (r.f 0) _ _).trans (by rw [(hsurj 0 _).choose_spec, k.2, sub_zero]))⟩
    · rintro ⟨x, rfl⟩
      exact Quotient.sound ⟨⟨(hsurj 0 (r.f 0 x.1)).choose - x.1, by
        rw [map_sub, (hsurj 0 _).choose_spec, sub_self]⟩,
        Subtype.ext ((map_sub (A.d 0) _ _).trans (by rw [x.2]; rfl))⟩
    · obtain ⟨a, ha⟩ := Quotient.exact hk
      replace ha : A.d 0 a = k.1.1 := ha.trans (sub_zero _)
      exact ⟨⟨r.f 0 a, by rw [r.comm, ha, k.1.2]⟩, Quotient.sound
        ⟨⟨(hsurj 0 (r.f 0 a)).choose - a, by rw [map_sub, (hsurj 0 _).choose_spec, sub_self]⟩,
          Subtype.ext ((map_sub (A.d 0) _ _).trans (congrArg (_ - ·) ha))⟩⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
      exact Quotient.sound ⟨_, (sub_zero _).symm⟩
    · obtain ⟨w, hw⟩ := Quotient.exact ha
      obtain ⟨u, rfl⟩ := hsurj n w
      replace hw : B.d n (r.f n u) = r.f (n + 1) a.1 := hw.trans (sub_zero _)
      exact ⟨Quotient.mk _ ⟨⟨a.1 - A.d n u, by rw [map_sub, ← r.comm, hw, sub_self]⟩,
          Subtype.ext ((map_sub (A.d _) _ _).trans (by rw [a.2, A.d_comp_d, sub_self]; rfl))⟩,
        Quotient.sound ⟨-u, (map_neg _ _).trans (sub_sub_cancel_left _ _).symm⟩⟩
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact Quotient.inductionOn z fun k => congrArg (Quotient.mk _) (Subtype.ext k.1.2)
    · obtain ⟨k, hk⟩ := Quotient.exact hb
      exact ⟨Quotient.mk _ ⟨(hsurj (n + 1) b.1).choose - k.1, (map_sub (A.d _) _ _).trans
          (sub_eq_zero.2 ((congrArg Subtype.val hk).trans (sub_zero _)).symm)⟩,
        congrArg (Quotient.mk _) (Subtype.ext ((map_sub (r.f _) _ _).trans
          (by rw [(hsurj _ _).choose_spec, k.2, sub_zero])))⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Quotient.ind with | _ a =>
      exact Quotient.sound ⟨⟨(hsurj (n + 1) (r.f (n + 1) a.1)).choose - a.1, by
        rw [map_sub, (hsurj (n + 1) _).choose_spec, sub_self]⟩,
        Subtype.ext ((map_sub (A.d _) _ _).trans (by rw [a.2]; rfl))⟩
    · obtain ⟨a, ha⟩ := Quotient.exact hk
      replace ha : A.d (n + 1) a = k.1.1 := ha.trans (sub_zero _)
      exact ⟨Quotient.mk _ ⟨r.f (n + 1) a, by rw [r.comm, ha, k.1.2]⟩, Quotient.sound
        ⟨⟨(hsurj (n + 1) (r.f (n + 1) a)).choose - a, by
          rw [map_sub, (hsurj (n + 1) _).choose_spec, sub_self]⟩,
          Subtype.ext ((map_sub (A.d _) _ _).trans (congrArg (_ - ·) ha))⟩⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using Quotient.ind with | _ b =>
      exact Quotient.sound ⟨_, (sub_zero _).symm⟩
  · intro A B r hsurj
    refine ⟨⟨fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)),
      fun a => ⟨⟨⟨a.1, congrArg Prod.snd a.2⟩, Subtype.ext (congrArg Prod.fst a.2)⟩, rfl⟩⟩,
      fun n => ⟨fun x y => Quotient.inductionOn₂ x y fun k l h => ?_, Quotient.ind fun p => ?_⟩⟩
    · obtain ⟨u, hu⟩ := hsurj n p.1.2
      refine ⟨Quotient.mk _ ⟨⟨p.1.1 - A.d n u, by
          rw [map_sub, ← r.comm, hu]; exact congrArg Prod.snd p.2⟩,
        Subtype.ext ((map_sub (A.d _) _ _).trans (by
          rw [A.d_comp_d, sub_zero]; exact congrArg Prod.fst p.2))⟩, Quotient.sound ?_⟩
      have e := (map_neg (A.d n) u).trans (sub_sub_cancel_left p.1.1 _).symm
      cases n with
      | zero => exact ⟨-u, Prod.ext e (by
          show r.f 0 (-u) = 0 - p.1.2
          rw [map_neg, hu, zero_sub])⟩
      | succ m => exact ⟨(-u, 0), Prod.ext e (by
          show r.f (m + 1) (-u) - B.d m 0 = 0 - p.1.2
          rw [map_neg, hu, map_zero, sub_zero, zero_sub])⟩
    · obtain ⟨w, hw⟩ := Quotient.exact h
      obtain ⟨z, hz, hd⟩ : ∃ z, r.f n z = 0 ∧ A.d n z = k.1.1 - l.1.1 := by
        cases n with
        | zero => exact ⟨w, (congrArg Prod.snd hw).trans (sub_self _), congrArg Prod.fst hw⟩
        | succ m =>
          obtain ⟨u, hu⟩ := hsurj m w.2
          refine ⟨w.1 - A.d m u, ?_, ?_⟩
          · rw [map_sub, ← r.comm, hu]
            exact (congrArg Prod.snd hw).trans (sub_self _)
          · rw [map_sub, A.d_comp_d, sub_zero]
            exact congrArg Prod.fst hw
      exact Quotient.sound ⟨⟨z, hz⟩, Subtype.ext hd⟩
  · intro A B r hsurj m hA hB k hk
    cases k
    · omega
    · exact tors ((H A B r hsurj).2.2.2.2 _).2.2 (hA _ (by omega)) fun y =>
        (hB _ (by omega) y).imp fun _ h => by rw [h, map_zero]
  · exact fun A B r hsurj hA => torsIff (H A B r hsurj).2.2.1 (H A B r hsurj).2.2.2.1 hA
  · exact fun A B r hsurj m hA =>
      torsIff ((H A B r hsurj).2.2.2.2 m).2.1 ((H A B r hsurj).2.2.2.2 m).2.2 hA
  · intro C M D₁ D₂ f g hex hC hD₁ hD₂
    exact tors hex (tors (Z := ProdAb D₁ D₂) (g := AddMonoidHom.mk' (fun a => (a, 0)) fun _ _ => Prod.ext rfl (add_zero _).symm)
      (h := AddMonoidHom.mk' Prod.snd fun _ _ => rfl)
      (fun p => ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨a, h⟩ => h ▸ rfl⟩) hD₂
      fun a => (hD₁ a).imp fun _ h => by rw [h, map_zero])
      fun c => (hC c).imp fun _ h => by rw [h, map_zero]
  · intro k y
    obtain h | h := y.2
    · exact ⟨⟨y.1, .inl (.inl h)⟩, Subtype.ext ((fA _ _ _).trans (if_pos h))⟩
    · exact ⟨0, (map_zero _).trans (Subtype.ext h.symm)⟩
  · intro x
    refine Subtype.ext (Subtype.ext ?_)
    obtain (h | h) | h := x.1.2
    · exact ((dA _ _ _).trans (if_pos h)).symm.trans (congrArg Subtype.val x.2)
    · omega
    · exact h
  · refine fun k => Quotient.ind fun a => ?_
    by_cases h : k = m
    · exact Quotient.sound ⟨⟨a.1.1, .inl (.inl h)⟩,
        Subtype.ext (((dA _ _ _).trans (if_pos h)).trans (sub_zero _).symm)⟩
    · refine congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext ?_))
      obtain (h1 | h1) | h1 := a.1.2
      · exact ((dA _ _ _).trans (if_pos h1)).symm.trans (congrArg Subtype.val a.2)
      · omega
      · exact h1
  · exact fun k _ => Quotient.ind fun b => congrArg (Quotient.mk _)
      (Subtype.ext (Subtype.ext (b.1.2.resolve_left (by omega))))
  · intro h
    have hm : m + 1 ≠ m := by omega
    have hf : (counterexMap m).f (m + 1) ⟨1, .inl (.inr rfl)⟩ = 0 :=
      Subtype.ext ((fA _ _ _).trans (if_neg hm))
    have hd : (kerComplex (counterexMap m)).d (m + 1) ⟨_, hf⟩ = 0 :=
      Subtype.ext (Subtype.ext ((dA _ _ _).trans (if_neg hm)))
    obtain ⟨n, hn⟩ := h (Quotient.mk _ ⟨⟨_, hf⟩, hd⟩)
    let φ : (cohomSucc (kerComplex (counterexMap m)) m).carrier →+ ℤ :=
      AddMonoidHom.mk' (Quotient.lift (fun x => x.1.1.1) fun x y ⟨w, hw⟩ => sub_eq_zero.1 <|
        (congrArg (fun t => t.1.1) hw).symm.trans <| (dA _ _ _).trans <| (fA _ _ _).symm.trans <|
        congrArg Subtype.val w.2) fun a b => Quotient.inductionOn₂ a b fun _ _ => rfl
    have : n.1 • (1 : ℤ) = 0 := (map_nsmul φ n.1 _).symm.trans ((congrArg φ hn).trans (map_zero φ))
    exact Nat.ne_of_gt n.2 (by simpa using this)

end
