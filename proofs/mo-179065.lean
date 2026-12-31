import OMAStatements.S_mo_179065
import Mathlib

-- Problem: mo-179065
-- Upstream: https://mathoverflow.net/questions/179065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open OMA.S_mo_179065
namespace OMA.Aux_mo_179065
variable {S : MemStruct} {C T : S.U → Prop}

lemma down {x : S.U} (h : Hereditary S C x) : C x := h x (.inl rfl)

lemma liftH (ht : IsTransitive S T) (hc : ∀ x, T x → C x) x (hx : T x) :
    Hereditary S C x := by
  rintro y (rfl | h) <;> apply hc
  · exact hx
  induction h with
  | base h => exact ht _ _ hx h
  | step h _ ih => exact ht _ _ (ih hx) h

lemma transH : IsTransitive S (Hereditary S C) := by
  intro x y hy h z hz
  apply hy
  right
  rcases hz with rfl | hz
  · exact .base h
  induction hz with
  | base ha => exact .step ha (.base h)
  | step ha _ ih => exact .step ha (ih h)

lemma extendD (ht : IsTransitive S C) (x) (hx : C x) : Def1 S C x :=
  ⟨fun _ => ht _ _ hx, 1, fun _ => x, .mem 0 1, fun _ => hx, fun _ _ => .rfl⟩

lemma transD (ht : IsTransitive S C) : IsTransitive S (Def1 S C) :=
  fun x _ hy h => extendD ht x (hy.1 x h)

lemma stages (S : MemStruct) : ∀ n, IsTransitive S (LStage S n)
  | 0 => fun _ _ => False.elim
  | n+1 => transD (stages S n)

lemma grow (S : MemStruct) (m n : Nat) (h : m ≤ n) (x) (hx : LStage S m x) :
    LStage S n x :=
  h.rec hx fun _ => extendD (stages S _) x

lemma transL : IsTransitive S (LOmega S) :=
  fun x y ⟨n,h⟩ e => ⟨n, stages S n x y h e⟩

lemma minimal (ht : ∀ M : S.U → Prop, (∀ y, M y → T y) → ∀ x, Def1 S M x → T x) :
    ∀ x, LOmega S x → T x := fun x ⟨n,h⟩ =>
  (n.rec (fun _ => False.elim) fun _ => ht _ : ∀ x, LStage S n x → T x) x h

lemma fixed (s : MemAut S) : ∀ x, LOmega S x → s.toFun x = x :=
  minimal fun _ ih x hx => S.ext _ _ fun z => ⟨fun h => by
    have e := (s.map_mem (s.invFun z) x).mp (by rwa [s.right_inv])
    exact (s.right_inv z).symm.trans (ih _ (hx.1 _ e)) ▸ e,
    fun h => by simpa only [ih z (hx.1 z h)] using (s.map_mem z x).mpr h⟩

abbrev Sat (S : MemStruct) := @Satisfies S (fun _ => True)

lemma envC {α n} (x : α) (a : Fin n → α) : envCons x a = Fin.cons x a :=
  funext (Fin.cases rfl fun _ => rfl)

lemma invariant (s : MemAut S) {n} (f : FOFormula n) (a : Fin n → S.U) :
    Sat S (s.toFun ∘ a) f ↔ Sat S a f := by
  induction f with
  | eq => exact (Function.LeftInverse.injective s.left_inv).eq_iff
  | mem => exact s.map_mem _ _
  | bot => rfl
  | imp _ _ ih ik => exact imp_congr (ih a) (ik a)
  | all f ih =>
    refine (Function.RightInverse.surjective s.right_inv).forall.trans
      (forall_congr' fun x => imp_congr_right fun _ => ?_)
    simp only [envC, ← Fin.comp_cons]
    exact ih _

lemma disj {n} {D : Type} {A : Set S.U} (ha : A.Finite) (M : S.U → Prop)
    (env : D → Fin n → S.U) (v : D → S.U)
    (h : ∀ a ∈ A, ∃ f : FOFormula n, ∀ z, Satisfies S M (env z) f ↔ v z = a) :
    ∃ f : FOFormula n, ∀ z, Satisfies S M (env z) f ↔ v z ∈ A := by
  induction A, ha using Set.Finite.induction_on with
  | empty => exact ⟨.bot, fun _ => .rfl⟩
  | @insert a A _ _ ih =>
    obtain ⟨f,hf⟩ := h a (.inl rfl)
    obtain ⟨g,hg⟩ := ih fun b hb => h b (.inr hb)
    exact ⟨.imp (.imp f .bot) g, fun z => by simp [Satisfies, hf, hg, or_iff_not_imp_left]⟩

abbrev members (x : S.U) : Set S.U := {z | S.mem z x}

lemma finiteD {x : S.U} (ha : (members x).Finite)
    (hc : ∀ z, S.mem z x → C z) : Def1 S C x := by
  obtain ⟨n,p,-,hp⟩ := ha.fin_param
  obtain ⟨f,hf⟩ := disj ha C (fun z => envCons z p) id fun a h => by
    obtain ⟨i,rfl⟩ := hp.ge h
    exact ⟨.eq 0 i.succ, fun _ => .rfl⟩
  exact ⟨hc, n, p, f, fun i => hc _ (hp.le ⟨i,rfl⟩), fun z _ => (hf z).symm⟩

lemma finiteF {x : S.U} (ha : (members x).Finite) : FinDef S x :=
  ⟨ha.toFinset.toList, finiteD ha fun z hz => by simpa using hz⟩

lemma stageFin (S : MemStruct) : ∀ n, Set.Finite {x | LStage S n x}
  | 0 => Set.finite_empty
  | n+1 => ((stageFin S n).powerset.preimage (f := members)
      fun _ _ _ _ h => S.ext _ _ (Set.ext_iff.mp h)).subset fun _ h => h.1

lemma lFin {x : S.U} : LOmega S x → (members x).Finite := fun ⟨n,h⟩ =>
  (stageFin S n).subset fun z => stages S n z x h

def Named (x : S.U) := ∀ {n : Nat} (i : Fin n), ∃ f : FOFormula n,
  ∀ a : Fin n → S.U, Sat S a f ↔ a i = x

lemma finiteOD {x : S.U} (ha : (members x).Finite)
    (hc : ∀ z, S.mem z x → Named z) : Named x := fun {n} i => by
  obtain ⟨f,hf⟩ := disj ha (fun _ => True) (fun a => a)
    (fun a : Fin (n+1) → S.U => a 0) (fun z hz => hc z hz 0)
  refine ⟨.all (.imp (.imp (.imp (.mem 0 i.succ) f) (.imp (.imp f (.mem 0 i.succ)) .bot)) .bot),
    fun a => ?_⟩
  simp [Satisfies, hf, envC, ← iff_def]
  exact ⟨S.ext _ _, fun h _ => by rw [h]⟩

lemma ranked (f : Nat → S.U) (H : ∀ x b, S.mem x (f b) → ∃ a < b, f a = x) (b) :
    Acc S.mem (f b) ∧ LStage S (b+1) (f b) ∧ Named (f b) :=
  b.strongRecOn fun b ih => by
    have K x (h : S.mem x (f b)) : Acc S.mem x ∧ LStage S b x ∧ Named x := by
      obtain ⟨a,ha,rfl⟩ := H x b h
      exact ⟨(ih a ha).1, grow S _ b ha _ (ih a ha).2.1, (ih a ha).2.2⟩
    have hb : (members (f b)).Finite := ((Set.finite_lt_nat b).image f).subset fun x => H x b
    exact ⟨.intro _ fun x h => (K x h).1, finiteD hb fun x h => (K x h).2.1,
      finiteOD hb fun x h => (K x h).2.2⟩

lemma smaller {a b : Nat} (h : ackMem a b) : a < b :=
  Nat.lt_two_pow_self.trans_le (Nat.le_of_not_lt fun e => by simp [ackMem,Nat.div_eq_of_lt e] at h)

abbrev W := omegaModel
abbrev w : W.U := Sum.inr false
abbrev t : W.U := Sum.inr true
abbrev u (n : Nat) : W.U := Sum.inl n

lemma uAll (b : Nat) : Acc W.mem (u b) ∧ LStage W (b+1) (u b) ∧ Named (u b) :=
  ranked u (fun x _ h => by
    rcases x with a | _ | _
    exacts [⟨a,smaller h,rfl⟩, h.elim, h.elim]) b

lemma belowT (x : W.U) : W.mem x t ↔ x = w := by
  rcases x with a | _ | _
  exacts [⟨False.elim, nofun⟩, ⟨fun _ => rfl, fun _ => trivial⟩, ⟨False.elim, nofun⟩]

lemma wInf : (members w).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => u (vnOrd n))
    (fun _ _ e => (strictMono_nat_of_lt_succ (f := vnOrd) fun _ =>
      Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).injective (Sum.inl.inj e))
    fun n => ⟨n,rfl⟩

lemma noW : ¬ LOmega W w := fun h => wInf (lFin h)
lemma noT : ¬ LOmega W t := fun h => noW (transL w t h trivial)

def topF {n} (i : Fin n) : FOFormula n := .all (.imp (.mem i.succ 0) .bot)

lemma topSat {n} (i : Fin n) (a : Fin n → W.U) : Sat W a (topF i) ↔ a i = t := by
  show (∀ y, True → W.mem (a i) y → False) ↔ _
  generalize a i = x
  refine ⟨fun h => ?_, ?_⟩
  · rcases x with b | _ | _
    exacts [(h (u (2^b)) trivial (show ackMem b (2^b) by simp [ackMem])).elim,
      (h t trivial trivial).elim, rfl]
  · rintro rfl (_ | _ | _) _ <;> exact id

lemma namedW : Named w := fun {n} i => by
  refine ⟨.imp (.all (.imp (topF 0) (.imp (.mem i.succ 0) .bot))) .bot, fun a => ?_⟩
  simp [Satisfies, topSat, envC, belowT]

lemma allOD (x : W.U) : GlobalOD W x := by
  have h : Named x := by
    rcases x with a | _ | _
    exacts [(uAll a).2.2, namedW, fun i => ⟨topF i,topSat i⟩]
  obtain ⟨f,hf⟩ := h (0 : Fin 1)
  exact ⟨f,(hf _).mpr rfl,fun _ => (hf _).mp⟩

lemma allAcc (x : W.U) : Acc W.mem x := by
  have hw : Acc W.mem w := .intro _ fun y hy => by
    rcases y with a | _ | _
    exacts [(uAll a).1, hy.elim, hy.elim]
  rcases x with a | _ | _
  exacts [(uAll a).1, hw, .intro _ fun y hy => (belowT y).mp hy ▸ hw]

lemma classify (x : W.U) : LOmega W x ↔ ∃ n, x = u n := by
  refine ⟨fun h => ?_, fun ⟨n,e⟩ => e ▸ ⟨_,(uAll n).2.1⟩⟩
  rcases x with a | _ | _
  exacts [⟨a,rfl⟩, (noW h).elim, (noT h).elim]

lemma recover (x : W.U) : Hereditary W (FinDef W) x ↔ LOmega W x := by
  refine ⟨fun h => ?_, liftH transL (fun _ h => finiteF (lFin h)) x⟩
  have bad : ¬FinDef W w := fun ⟨l,hl⟩ => wInf (l.finite_toSet.subset hl.1)
  rcases x with a | _ | _
  exacts [⟨_,(uAll a).2.1⟩, (bad (down h)).elim, (bad (h w (.inr (.base trivial)))).elim]

end OMA.Aux_mo_179065
open OMA.Aux_mo_179065

theorem OMA.solution : type_of% @OMA.S_mo_179065.main := by
  refine ⟨fun S C => ⟨fun _ => down, transH, fun _ ht => ⟨liftH ht, fun h x hx => down (h x hx)⟩,
      fun x => ⟨down, liftH transH (fun _ => id) x⟩, fun _ h _ hx y hy => h y (hx y hy),
      fun T ht => ⟨fun e => ⟨fun x hx => down ((e x).mpr hx),
          fun _ hr hc x hx => (e x).mp (liftH hr hc x hx)⟩,
        fun ⟨hc,hm⟩ x => ⟨hm _ transH (fun _ => down) x, liftH ht hc x⟩⟩⟩,
    fun S => ⟨fun _ h => ⟨extendD h, transD h⟩, stages S, grow S, transL,
      fun x => ⟨down, liftH transL (fun _ => id) x⟩, fun _ => minimal,
      fun s => ⟨fixed s, fun x ⟨f,hf,hu⟩ => hu _ ((invariant s f _).mpr hf)⟩⟩, ?_,
    allAcc, classify, fun x _ => allOD x, fun x _ => allOD x, noW, noT,
    finiteF ((Set.finite_singleton w).subset fun z => (belowT z).mp), recover⟩
  have h := ranked (S := hfModel) id fun x _ h => ⟨x,smaller h,rfl⟩
  have n1 : ¬LStage hfModel 1 (1 : Nat) := fun h => h.1 (0 : Nat) rfl
  exact ⟨fun x => (h x).1, ⟨id, (h 0).2.1⟩, ⟨n1, (h 1).2.1⟩,
    ⟨fun e => n1 (e.1 (1 : Nat) rfl), (h 2).2.1⟩, fun x => ⟨_, (h x).2.1⟩⟩
end
