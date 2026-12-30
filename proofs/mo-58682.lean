import OMAStatements.S_mo_58682
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_58682

variable {H K : CompleteHeytingAlg} {Sig : Signature}

theorem cha_le_bot {a : H.carrier} (h : H.le a H.bot) : a = H.bot :=
  H.le_antisymm h (H.bot_le a)

theorem ne_bot {a b : H.carrier} (h : H.le a b) (ha : a ≠ H.bot) : b ≠ H.bot :=
  fun e => ha (cha_le_bot (e ▸ h))

@[simp] theorem cha_inf_bot_left (x : H.carrier) : H.inf H.bot x = H.bot :=
  cha_le_bot (H.inf_le_left _ _)

@[simp] theorem cha_inf_top_left (x : H.carrier) : H.inf H.top x = x :=
  H.le_antisymm (H.inf_le_right _ _) (H.le_inf (H.le_top _) (H.le_refl _))

@[simp] theorem cha_sup_bot_left (x : H.carrier) : H.sup H.bot x = x :=
  H.le_antisymm (H.sup_le (H.bot_le _) (H.le_refl _)) (H.le_sup_right _ _)

@[simp] theorem cha_sup_top_left (x : H.carrier) : H.sup H.top x = H.top :=
  H.le_antisymm (H.le_top _) (H.le_sup_left _ _)

theorem cha_le_himp (x y : H.carrier) : H.le y (H.himp x y) :=
  (H.himp_spec _ _ _).1 (H.inf_le_left _ _)

@[simp] theorem cha_himp_bot_left (x : H.carrier) : H.himp H.bot x = H.top :=
  H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).1 (H.le_trans (H.inf_le_right _ _) (H.bot_le _)))

@[simp] theorem cha_himp_top_left (x : H.carrier) : H.himp H.top x = x :=
  H.le_antisymm (H.le_trans (H.le_inf (H.le_refl _) (H.le_top _))
    ((H.himp_spec _ _ _).2 (H.le_refl _))) (cha_le_himp _ _)

theorem map_sInf_of_adj {g : H.carrier → K.carrier} {h : K.carrier → H.carrier}
    (a : ∀ z x, H.le (h z) x ↔ K.le z (g x)) (S) :
    g (H.sInf S) = K.sInf fun y => ∃ x, S x ∧ g x = y :=
  K.le_antisymm (K.le_sInf fun _ ⟨_, hx, e⟩ =>
      e ▸ (a _ _).1 (H.le_trans ((a _ _).2 (K.le_refl _)) (H.sInf_le hx)))
    ((a _ _).1 (H.le_sInf fun x hx => (a _ _).2 (K.sInf_le ⟨x, hx, rfl⟩)))

theorem map_sSup_of_adj {g : H.carrier → K.carrier} {k : K.carrier → H.carrier}
    (a : ∀ y z, K.le (g y) z ↔ H.le y (k z)) (S) :
    g (H.sSup S) = K.sSup fun y => ∃ x, S x ∧ g x = y :=
  K.le_antisymm ((a _ _).2 (H.sSup_le fun x hx => (a _ _).1 (K.le_sSup ⟨x, hx, rfl⟩)))
    (K.sSup_le fun _ ⟨_, hx, e⟩ =>
      e ▸ (a _ _).2 (H.le_trans (H.le_sSup hx) ((a _ _).1 (K.le_refl _))))

theorem chahom_mono (g : CHAHom H K) {a b : H.carrier} (h : H.le a b) :
    K.le (g.toFun a) (g.toFun b) := by
  rw [← show H.inf a b = a from H.le_antisymm (H.inf_le_left _ _) (H.le_inf (H.le_refl _) h),
    g.map_inf]
  exact K.inf_le_right _ _

abbrev pushModel (g : CHAHom H K) (M : HModel H Sig) : HModel K Sig :=
  ⟨M.carrier, M.funcInterp, fun r a => g.toFun (M.relInterp r a)⟩

theorem evalTerm_push (g : CHAHom H K) (M : HModel H Sig) {n} (ρ : Fin n → M.carrier)
    (t : Term Sig n) : evalTerm (pushModel g M) ρ t = evalTerm M ρ t := by
  induction t with
  | var => rfl
  | func f _ ih => exact congrArg (M.funcInterp f) (funext ih)

theorem evalFormula_push (g : CHAHom H K) (M : HModel H Sig) {n} (φ : Formula Sig n)
    (ρ : Fin n → M.carrier) : evalFormula (pushModel g M) ρ φ = g.toFun (evalFormula M ρ φ) := by
  induction φ <;> simp only [evalFormula, evalTerm_push, g.map_bot, g.map_top, g.map_inf,
    g.map_sup, g.map_himp, g.map_sInf, g.map_sSup, exists_exists_eq_and, *]

theorem satisfies_push (g : CHAHom H K) (M : HModel H Sig) (φ : Sentence Sig) :
    satisfies (pushModel g M) φ ↔ g.toFun (evalFormula M Fin.elim0 φ) = K.top :=
  iff_of_eq (congrArg (· = K.top) (evalFormula_push g M φ _))

def pushFunctor (g : CHAHom H K) (Sig : Signature) : ModelFunctor H K Sig :=
  ⟨pushModel g, fun h => ⟨h.toFun, h.map_func, fun r a => chahom_mono g (h.map_rel r a)⟩,
    fun _ => rfl, fun _ _ => rfl⟩

def mkLSM (F : ModelFunctor K H Sig) (lf : Sentence Sig → Sentence Sig)
    (hs : ∀ M φ, satisfies M (lf φ) ↔ satisfies (F.obj M) φ) : LogSysMorphism H K Sig :=
  ⟨F, lf, fun h M hM => (hs M _).2 (h _ ((hs M _).1 hM)), hs⟩

open Classical in
noncomputable def iotaFun (H : CompleteHeytingAlg) (p : Prop) : H.carrier :=
  if p then H.top else H.bot

theorem le_iota (x : H.carrier) (p : Prop) : (x ≠ H.bot → p) ↔ H.le x (iotaFun H p) := by
  unfold iotaFun
  split_ifs with h
  · exact iff_of_true (fun _ => h) (H.le_top _)
  · exact ⟨fun k => (of_not_not (mt k h) : x = H.bot) ▸ H.le_refl _,
      fun k c => (c (cha_le_bot k)).elim⟩

theorem iota_le (p : Prop) (x : H.carrier) : H.le (iotaFun H p) x ↔ (p → x = H.top) := by
  unfold iotaFun
  split_ifs with h
  · exact ⟨fun k _ => H.le_antisymm (H.le_top _) k, fun k => k h ▸ H.le_refl _⟩
  · exact iff_of_true (H.bot_le _) (absurd · h)

open Classical in
noncomputable def iotaHom (H : CompleteHeytingAlg) : CHAHom twoCHA H where
  toFun := iotaFun H
  map_bot := if_neg id
  map_top := if_pos trivial
  map_inf := fun p q : Prop => by
    rcases Classical.propComplete p with rfl | rfl <;> simp [iotaFun, twoCHA]
  map_sup := fun p q : Prop => by
    rcases Classical.propComplete p with rfl | rfl <;> simp [iotaFun, twoCHA]
  map_himp := fun p q : Prop => by
    rcases Classical.propComplete p with rfl | rfl <;> simp [iotaFun, twoCHA]
  map_sInf := map_sInf_of_adj (H := twoCHA) le_iota
  map_sSup := map_sSup_of_adj (H := twoCHA) iota_le

noncomputable def lsmL (H : CompleteHeytingAlg) (hn : H.Nontrivial) (Sig : Signature) :
    LogSysMorphism H twoCHA Sig :=
  mkLSM (pushFunctor (iotaHom H) Sig) id fun M φ => by
    refine Iff.trans ?_ (satisfies_push _ M φ).symm
    exact ⟨fun h => (congrArg _ h).trans (iotaHom H).map_top, fun h =>
      eq_true ((le_iota H.top _).2 (by rw [← h]; exact H.le_refl _) hn.symm)⟩

theorem meet_prime2 (hp : H.BotCompletelyMeetPrime) {x y : H.carrier} (h : H.inf x y = H.bot) :
    x = H.bot ∨ y = H.bot := by
  refine (hp (fun z => z = x ∨ z = y) (cha_le_bot ?_)).imp Eq.symm Eq.symm
  rw [← h]
  exact H.le_inf (H.sInf_le (.inl rfl)) (H.sInf_le (.inr rfl))

theorem himp_bot_of_ne (hp : H.BotCompletelyMeetPrime) {x : H.carrier} (hx : x ≠ H.bot) :
    H.himp x H.bot = H.bot :=
  (meet_prime2 hp (cha_le_bot ((H.himp_spec _ x _).2 (H.le_refl _)))).resolve_right hx

noncomputable def fHom (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) : CHAHom H twoCHA where
  toFun x := x ≠ H.bot
  map_bot := eq_false (not_not_intro rfl)
  map_top := eq_true hn.symm
  map_inf _ _ := propext ⟨fun h => ⟨ne_bot (H.inf_le_left _ _) h, ne_bot (H.inf_le_right _ _) h⟩,
    fun h e => (meet_prime2 hp e).elim h.1 h.2⟩
  map_sup _ _ := propext ⟨fun h => not_and_or.1 fun e => h (by rw [e.1, e.2, cha_sup_bot_left]),
    fun h => h.elim (ne_bot (H.le_sup_left _ _)) (ne_bot (H.le_sup_right _ _))⟩
  map_himp x _ := propext ⟨fun h hx e => h (e ▸ himp_bot_of_ne hp hx), fun h => by
    by_cases hx : x = H.bot
    · simpa [hx] using hn.symm
    · exact ne_bot (cha_le_himp _ _) (h hx)⟩
  map_sInf S := propext ⟨fun h _ ⟨_, hx, e⟩ => e.mp (ne_bot (H.sInf_le hx) h),
    fun h e => h _ ⟨H.bot, hp S e, rfl⟩ rfl⟩
  map_sSup _ := propext ⟨fun h => of_not_not fun c => h (cha_le_bot (H.sSup_le fun x hx =>
      of_not_not fun e => c ⟨_, ⟨x, hx, rfl⟩, fun k => e (k ▸ H.le_refl _)⟩)),
    fun ⟨_, ⟨_, hx, e⟩, k⟩ => ne_bot (H.le_sSup hx) (e.mpr k)⟩

theorem dneg_top_iff (hn : H.Nontrivial) (hp : H.BotCompletelyMeetPrime) (x : H.carrier) :
    H.himp (H.himp x H.bot) H.bot = H.top ↔ x ≠ H.bot := by
  by_cases hx : x = H.bot <;> simp [hx, himp_bot_of_ne hp, show H.bot ≠ H.top from hn]

noncomputable def lsmR (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) (Sig : Signature) : LogSysMorphism twoCHA H Sig :=
  mkLSM (pushFunctor (fHom H hn hp) Sig) Formula.dneg fun M φ =>
    (dneg_top_iff hn hp _).trans ((satisfies_push (fHom H hn hp) M φ).trans ⟨of_eq_true, eq_true⟩).symm

noncomputable def gHom : CHAHom threeCHA threeCHA where
  toFun := threeCHA.himp Three.mid
  map_bot := rfl
  map_top := rfl
  map_inf x y := by cases x <;> cases y <;> rfl
  map_sup x y := by cases x <;> cases y <;> rfl
  map_himp x y := by cases x <;> cases y <;> rfl
  map_sInf := map_sInf_of_adj fun _ _ => threeCHA.himp_spec _ _ _
  map_sSup := map_sSup_of_adj (k := fun z : Three => if z = .top then z else Three.bot)
    fun y z => by cases y <;> cases z <;> exact Iff.rfl

end OMA.S_mo_58682

open OMA.S_mo_58682 in
theorem OMA.solution : type_of% @OMA.S_mo_58682.main := by
  refine ⟨fun H Sig hn => ⟨lsmL H hn Sig, rfl⟩,
    fun H Sig hn hp => ⟨lsmL H hn Sig, lsmR H hn hp Sig, rfl, rfl,
      ⟨⟨fun _ => ⟨id, fun _ _ => rfl, fun _ _ => (le_iota _ _).1 id⟩, fun _ => rfl,
        fun _ => ⟨id, fun _ _ => rfl, fun _ _ => (le_iota _ _).2 (H.le_refl _)⟩, fun _ => rfl,
        fun _ => rfl, fun _ => rfl,
        fun _ _ h => (dneg_top_iff hn hp _).2 fun e => hn (e.symm.trans h),
        fun _ _ h => eq_true (Classical.not_not.1 (of_eq_true h))⟩⟩⟩,
    ⟨nofun, fun h => (nomatch h Three.mid), fun S h => ?_, fun Sig r hr =>
      ⟨fun _ _ => eq_true (Classical.em _),
        fun h => nomatch h ⟨Unit, fun _ _ => (), fun _ _ => Three.mid⟩ rfl⟩⟩,
    fun f hf => ?_, fun Sig r hr ⟨R, hR⟩ => ?_⟩
  · by_cases hm : S Three.mid <;> simpa [threeCHA, hm] using h
  · have key : ∀ x : fourCHA.carrier, x ≠ fourCHA.bot → f.toFun x := fun x hx =>
      of_not_not fun c => hx (cha_le_bot (fourCHA.le_trans ((hf x False).1 c)
        (fourCHA.sSup_le fun _ h => (h.2.mpr trivial).elim)))
    exact cast ((f.map_inf (true, false) (false, true)).symm.trans f.map_bot)
      ⟨key _ nofun, key _ nofun⟩
  · let M : HModel threeCHA Sig := ⟨Unit, fun _ _ => (), fun _ _ => Three.mid⟩
    let φ : Sentence Sig := (Formula.rel r fun i => Fin.elim0 (hr ▸ i)).neg
    have h1 := R.sat_compat M φ
    have h2 := R.sat_compat (pushModel gHom M) φ
    rw [hR] at h1 h2
    have e : evalFormula M Fin.elim0 (R.logF φ) = threeCHA.top := h1.2 (eq_true nofun)
    refine of_eq_true (h2.1 ((satisfies_push _ _ _).2 ?_)) rfl
    rw [e]
    rfl
