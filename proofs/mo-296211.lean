import OMAStatements.S_mo_296211
import Mathlib

-- Credit: @pankajarm

namespace OMA.P296211
open OMA.S_mo_296211

theorem lax_to_bind {Γ A} (h : LaxProv Γ A) : ∀ Δ, Γ ⊆ Δ → BindProv Δ A :=
  h.rec (fun m _ s => .ax (s m)) (fun _ a _ s => .botE (a _ s)) (fun _ _ a b _ s => .andI (a _ s) (b _ s))
    (fun _ a _ s => .andEL (a _ s)) (fun _ a _ s => .andER (a _ s)) (fun _ a _ s => .orIL (a _ s))
    (fun _ a _ s => .orIR (a _ s))
    (fun _ _ _ a b c _ s => .orE (a _ s) (b _ (List.cons_subset_cons _ s)) (c _ (List.cons_subset_cons _ s)))
    (fun _ a _ s => .impI (a _ (List.cons_subset_cons _ s))) (fun _ _ a b _ s => .impE (a _ s) (b _ s))
    (fun _ a _ s => .ret (a _ s)) (fun _ a _ s => .bind (a _ s) (.ax (.head _)))
    (fun _ a _ s => .bind (.andEL (a _ s)) (.bind (.andER (a _ (List.subset_cons_of_subset _ s)))
      (.ret (.andI (.ax (.tail _ (.head _))) (.ax (.head _))))))
    (fun _ _ a b _ s => .bind (b _ s) (.ret (a _ (by simp))))

theorem bind_to_lax {Γ A} (h : BindProv Γ A) : LaxProv Γ A :=
  h.rec .ax (fun _ => .botE) (fun _ _ => .andI) (fun _ => .andEL) (fun _ => .andER) (fun _ => .orIL)
    (fun _ => .orIR) (fun _ _ _ => .orE) (fun _ => .impI) (fun _ _ => .impE) (fun _ => .laxR)
    (fun _ _ a b => .laxM (.laxMono (.impE (.andER (.ax (.head _))) (.andEL (.ax (.head _))))
      (.laxS (.andI a (.laxR (.impI b))))))

theorem ctx_mem (M : StrongMonad) (ρ : Nat → Type 0) {A} :
    ∀ {Γ}, A ∈ Γ → evalCtx M ρ Γ → Nonempty (evalForm M ρ A)
  | _, .head _, c => ⟨c.1⟩
  | _, .tail _ h, c => ctx_mem M ρ h c.2

theorem monad_sound (M : StrongMonad) (ρ : Nat → Type 0) {Γ A} (h : BindProv Γ A) :
    evalCtx M ρ Γ → Nonempty (evalForm M ρ A) :=
  h.rec (ctx_mem M ρ) (fun _ a c => (a c).some.elim) (fun _ _ a b c => ⟨((a c).some, (b c).some)⟩)
    (fun _ a c => ⟨(a c).some.1⟩) (fun _ a c => ⟨(a c).some.2⟩) (fun _ a c => ⟨.inl (a c).some⟩)
    (fun _ a c => ⟨.inr (a c).some⟩)
    (fun _ _ _ a b d c => (a c).some.elim (fun x => b (x, c)) fun y => d (y, c))
    (fun _ a c => ⟨fun x => (a (x, c)).some⟩) (fun _ _ a b c => ⟨(a c).some (b c).some⟩)
    (fun _ a c => ⟨M.ret (a c).some⟩) (fun _ _ a b c => ⟨M.bind (a c).some fun x => (b (x, c)).some⟩)

theorem bim_persist (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) (A w u) (h : Fr.ri w u) :
    bimodalEval Fr V A w → bimodalEval Fr V A u := by
  induction A with
  | and _ _ a b => exact And.imp a b
  | or _ _ a b => exact Or.imp a b
  | _ => exact fun k v l => k v (Fr.ri_trans _ _ _ h l)

theorem bim_fall (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) (A) :
    ∀ w, Fr.fallible w → bimodalEval Fr V A w := by
  induction A with intro w h
  | and _ _ a b => exact ⟨a w h, b w h⟩
  | or _ _ a => exact .inl (a w h)
  | bot => exact fun _ l => Fr.fallible_hered _ _ l h
  | var => exact fun _ l => .inr (Fr.fallible_hered _ _ l h)
  | imp _ _ _ b => exact fun v l _ => b v (Fr.fallible_hered _ _ l h)
  | lax _ a => exact fun v l => ⟨v, Fr.rm_refl v, a v (Fr.fallible_hered _ _ l h)⟩

theorem bim_sound (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) {Γ A} (h : BindProv Γ A) :
    ∀ w, (∀ B ∈ Γ, bimodalEval Fr V B w) → bimodalEval Fr V A w :=
  h.rec (fun m _ c => c _ m) (fun _ a w c => bim_fall Fr V _ w (a w c w (Fr.ri_refl w)))
    (fun _ _ a b w c => ⟨a w c, b w c⟩) (fun _ a w c => (a w c).1) (fun _ a w c => (a w c).2)
    (fun _ a w c => .inl (a w c)) (fun _ a w c => .inr (a w c))
    (fun _ _ _ a b d w c => (a w c).elim (fun x => b w (List.forall_mem_cons.2 ⟨x, c⟩))
      fun y => d w (List.forall_mem_cons.2 ⟨y, c⟩))
    (fun _ a w c v l x => a v (List.forall_mem_cons.2 ⟨x, fun B m => bim_persist Fr V B w v l (c B m)⟩))
    (fun _ _ a b w c => a w c w (Fr.ri_refl w) (b w c))
    (fun _ a w c v l => ⟨v, Fr.rm_refl v, bim_persist Fr V _ w v l (a w c)⟩)
    (fun _ _ a b w c v l =>
      let ⟨u, m, x⟩ := a w c v l
      let ⟨z, n, y⟩ := b u (List.forall_mem_cons.2 ⟨x, fun B k => bim_persist Fr V B w u
        (Fr.ri_trans _ _ _ l (Fr.rm_sub_ri _ _ m)) (c B k)⟩) u (Fr.ri_refl u)
      ⟨z, Fr.rm_trans _ _ _ m n, y⟩)

theorem ext (H : LaxHeyting) (ρ : Nat → H.Carrier) {Γ c A} (k : ∀ B ∈ Γ, H.le c (heytingEval H ρ B)) :
    ∀ B ∈ A :: Γ, H.le (H.meet (heytingEval H ρ A) c) (heytingEval H ρ B) :=
  List.forall_mem_cons.2 ⟨H.meet_le_left _ _, fun B m => H.le_trans _ _ _ (H.meet_le_right _ _) (k B m)⟩

theorem heyting_sound (H : LaxHeyting) (ρ : Nat → H.Carrier) {Γ A} (h : BindProv Γ A) :
    ∀ c, (∀ B ∈ Γ, H.le c (heytingEval H ρ B)) → H.le c (heytingEval H ρ A) :=
  h.rec (fun m _ k => k _ m) (fun _ a c k => H.le_trans _ _ _ (a c k) (H.bot_le _))
    (fun _ _ a b c k => H.le_meet _ _ _ (a c k) (b c k))
    (fun _ a c k => H.le_trans _ _ _ (a c k) (H.meet_le_left _ _))
    (fun _ a c k => H.le_trans _ _ _ (a c k) (H.meet_le_right _ _))
    (fun _ a c k => H.le_trans _ _ _ (a c k) (H.le_join_left _ _))
    (fun _ a c k => H.le_trans _ _ _ (a c k) (H.le_join_right _ _))
    (fun _ _ _ a b d c k => H.le_trans _ _ _ (H.le_meet _ _ _ (a c k) (H.le_refl c))
      ((H.imp_adj _ _ _).2 (H.join_le _ _ _ ((H.imp_adj _ _ _).1 (b _ (ext H ρ k)))
        ((H.imp_adj _ _ _).1 (d _ (ext H ρ k))))))
    (fun _ a _ k => (H.imp_adj _ _ _).1 (H.le_trans _ _ _
      (H.le_meet _ _ _ (H.meet_le_right _ _) (H.meet_le_left _ _)) (a _ (ext H ρ k))))
    (fun _ _ a b c k => H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl c) (b c k))
      ((H.imp_adj _ _ _).2 (a c k)))
    (fun _ a c k => H.le_trans _ _ _ (a c k) (H.nuc_infl _))
    (fun _ _ a b c k => H.le_trans _ _ _ (H.le_meet _ _ _ (a c k) (H.nuc_infl c))
      (H.le_trans _ _ _ (H.nuc_meet _ _)
        (H.le_trans _ _ _ (H.nuc_mono _ _ (b _ (ext H ρ k))) (H.nuc_idem _))))

theorem collapse (H : LaxHeyting) (hB : IsBoolean H) (hb : H.le (H.nuc H.bot) H.bot) (a : H.Carrier) :
    H.nuc a = a :=
  have d : BindProv [.lax (.var 0), .or (.var 0) (.imp (.var 0) .bot), .imp (.lax .bot) .bot] (.var 0) :=
    .orE (.ax (.tail _ (.head _))) (.ax (.head _)) (.botE (.impE (.ax (.tail _ (.tail _ (.tail _ (.head _)))))
      (.bind (.ax (.tail _ (.head _))) (.ret (.impE (.ax (.tail _ (.head _))) (.ax (.head _)))))))
  H.le_antisymm _ _ (heyting_sound H (fun _ => a) d _ fun B m => by
    fin_cases m
    exacts [H.le_refl _, H.le_trans _ _ _ (H.le_top _) (hB a),
      (H.imp_adj _ _ _).1 (H.le_trans _ _ _ (H.meet_le_right _ _) hb)]) (H.nuc_infl a)

end OMA.P296211

open OMA.S_mo_296211 OMA.P296211 in
theorem OMA.solution : type_of% @OMA.S_mo_296211.main := by
  exact ⟨fun _ _ => ⟨(lax_to_bind · _ fun _ => id), bind_to_lax⟩,
    fun M ρ _ _ h => ⟨fun c => (monad_sound M ρ (lax_to_bind h _ fun _ => id) c).some⟩,
    fun Fr V _ _ h => bim_sound Fr V (lax_to_bind h _ fun _ => id),
    ⟨fun H ρ _ h => heyting_sound H ρ (lax_to_bind h _ fun _ => id) _ nofun, collapse⟩,
    ⟨fun h => heyting_sound threeChainHeyting (fun _ => Three.mid) (lax_to_bind h _ fun _ => id)
        Three.one nofun,
      fun h => Bool.false_ne_true (bim_sound twoWorldFrame (fun _ _ => False)
        (lax_to_bind h _ fun _ => id) false nofun false (.inl rfl)
        (fun _ _ => ⟨true, .inr rfl, fun _ l => l.resolve_left nofun⟩) false (.inl rfl))⟩,
    trivial, ⟨Three.mid, nofun⟩,
    fun h => heyting_sound threeChainHeyting (fun _ => Three.mid) (lax_to_bind h _ fun _ => id)
      Three.one (List.forall_mem_singleton.2 trivial)⟩
