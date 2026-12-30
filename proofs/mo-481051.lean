import OMAStatements.S_mo_481051
import Mathlib.Data.List.Induction

open OMA.S_mo_481051 Encodable Denumerable
open Nat.Partrec (Code)

/-
记 J(X) 为 extension r X。构造分为两部分。
  1. Coding.completion 对任意统一的逐层枚举 r 构造 X，使 J(X) 与空集的 ω 跳跃算术等价。
  2. Fusion.accelerate 选取 r，使 J(X) 的一次跳跃与 J(X'') 一致地 Turing 等价。
迭代第二条给出严格性。把这些迭代的归约统一接起来，就得到所需的 ω 跳跃上界。
-/
namespace ArithmeticConstruction

abbrev RealSet := Set ℕ
abbrev Trace := List (ℕ × Bool)
def Fits (Y : RealSet) (l : Trace) : Prop :=
  ∀ q ∈ l, (q.1 ∈ Y ↔ q.2 = true)

theorem program {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : Code, ∀ n, Code.eval c n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))
  exact ⟨c, fun n => congrFun hc n⟩

def idx (c : Code) (x : ℕ) := Nat.pair (encode c + 1) x

theorem pr_idx : Primrec₂ idx :=
  Primrec₂.natPair.comp (Primrec.succ.comp (Primrec.encode.comp Primrec.fst)) Primrec.snd

theorem idx_iff {c : Code} {x : ℕ} {Y : RealSet} :
    idx c x ∈ jump Y ↔ ∃ i l, encode l ∈ Code.eval c (Nat.pair x i) ∧ Fits Y l := by
  constructor
  · rintro ⟨⟨t,i,l⟩,h,hf⟩
    simp [Emits, idx] at h
    exact ⟨i,l,Code.evaln_complete.mpr ⟨t,h⟩,hf⟩
  · rintro ⟨i,l,h,hf⟩
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp h
    refine ⟨(t,i,l), ?_, hf⟩
    simp [Emits, idx]
    exact ht

theorem emitList {F : ℕ → ℕ → Trace} (h : Primrec₂ F) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ Y x, f x ∈ jump Y ↔ ∃ i, Fits Y (F x i) := by
  obtain ⟨c,hc⟩ := program (Primrec.encode.comp (Primrec₂.unpaired.mpr h))
  refine ⟨idx c, pr_idx.comp (.const _) .id, fun Y x => ?_⟩
  simp [idx_iff, hc, Nat.unpaired, Part.mem_some_iff, Encodable.encode_injective.eq_iff]

theorem emitTest {α : Type} [Primcodable α] [Inhabited α]
    {R : ℕ → α → Prop} (hr : PrimrecRel R)
    {F : ℕ → α → Trace} (hf : Primrec₂ F) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ Y x,
      f x ∈ jump Y ↔ ∃ a, R x a ∧ Fits Y (F x a) := by
  classical
  let read := fun n => (decode (α := α) n).getD default
  have hread : Primrec read := Primrec.option_getD_default.comp Primrec.decode
  let bad : Trace := [(0,true),(0,false)]
  have hbad : ∀ Y, ¬ Fits Y bad := by simp [Fits,bad]
  have hh : Primrec₂ fun x i => if R x (read i) then F x (read i) else bad :=
    Primrec.ite (hr.comp .fst (hread.comp .snd)) (hf.comp .fst (hread.comp .snd)) (.const _)
  obtain ⟨f,hf',hh'⟩ := emitList hh
  refine ⟨f,hf',fun Y x => ?_⟩
  rw [hh']
  constructor
  · rintro ⟨i,h⟩
    split at h
    · exact ⟨_,by assumption,h⟩
    · exact (hbad _ h).elim
  · rintro ⟨a,ha,h⟩
    exact ⟨encode a, by simpa [read,ha] using h⟩

theorem signed :
    ∃ q : Bool → ℕ → ℕ, Primrec₂ q ∧ ∀ Y b n,
      q b n ∈ jump Y ↔ (n ∈ Y ↔ b = true) := by
  have h : Primrec₂ fun (x : ℕ) (_ : ℕ) => ([(x.unpair.2, x.unpair.1 == 1)] : Trace) :=
    Primrec.list_cons.comp
      ((Primrec.snd.comp (Primrec.unpair.comp .fst)).pair
        (Primrec.beq.comp (Primrec.fst.comp (Primrec.unpair.comp .fst)) (.const 1))) (.const [])
  obtain ⟨f,hf,H⟩ := emitList h
  refine ⟨fun b n => f (Nat.pair (bif b then 1 else 0) n),
    hf.comp (Primrec₂.natPair.comp (.cond .fst (.const 1) (.const 0)) .snd), ?_⟩
  intro Y b n
  cases b <;> simp [H, Fits]

def Red (X Y : RealSet) := ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, n ∈ X ↔ f n ∈ Y

variable {X Y Z : RealSet}

theorem Red.trans (h : Red X Y) (k : Red Y Z) : Red X Z := by
  obtain ⟨f,hf,F⟩ := h
  obtain ⟨g,hg,G⟩ := k
  exact ⟨_, hg.comp hf, fun n => (F n).trans (G _)⟩

theorem Red.turing (h : Red X Y) : TuringLe X Y := by
  obtain ⟨f,hf,H⟩ := h
  obtain ⟨q,hq,Q⟩ := signed
  exact ⟨_,_,hq.comp (.const true) hf,hq.comp (.const false) hf,
    fun n => by simp [Q, H],fun n => by simp [Q, H]⟩

theorem up (Y : RealSet) : Red Y (jump Y) := by
  obtain ⟨q,hq,Q⟩ := signed
  exact ⟨_,hq.comp (.const true) .id,fun n => by simp [Q]⟩

theorem arith_iff : ArithLe X Y ↔ ∃ d : ℕ, Red X (jump^[d] Y) := by
  constructor
  · rintro ⟨d,f,g,hf,_,F,_⟩
    exact ⟨d+1, f,hf, by rw [Function.iterate_succ_apply']; exact F⟩
  · rintro ⟨d,h⟩
    exact ⟨d,h.turing⟩

theorem pr_emits : PrimrecRel Emits := by
  have hl : Primrec fun x : ℕ × Cert => x.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .fst)
  have hr : Primrec fun x : ℕ × Cert => x.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .fst)
  have he := Primrec.eq.comp hl (.const 0)
  exact (he.and (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
      (Primrec.list_cons.comp (hr.pair (.const true)) (.const [])))).or
    (he.not.and (Primrec.eq.comp
      (Code.primrec_evaln.comp
        (((Primrec.fst.comp .snd).pair ((Primrec.ofNat Code).comp (Primrec.nat_sub.comp hl (.const 1)))).pair
          (Primrec₂.natPair.comp hr (Primrec.fst.comp (Primrec.snd.comp .snd)))))
      (Primrec.option_some.comp (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp .snd))))))

def Runs (c : Code) (f : ℕ → ℕ) := ∀ n, Code.eval c n = Part.some (f n)

theorem pr_applyAt' {α : Type} [Primcodable α] (E : ℕ → Code → ℕ → Option ℕ)
    (hE : Primrec fun p : (ℕ × Code) × ℕ => E p.1.1 p.1.2 p.2) :
    Primrec fun x : (ℕ × (ℕ × α)) × (ℕ × Bool) =>
      E x.1.2.1 (ofNat Code x.1.1.unpair.1) x.2.1 := by
  have t : Primrec fun x : (ℕ × (ℕ × α)) × (ℕ × Bool) => x.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have c : Primrec fun x : (ℕ × (ℕ × α)) × (ℕ × Bool) => ofNat Code x.1.1.unpair.1 :=
    (Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp .fst)))
  have n : Primrec fun x : (ℕ × (ℕ × α)) × (ℕ × Bool) => x.2.1 :=
    Primrec.fst.comp .snd
  exact (hE.comp ((t.pair c).pair n)).of_eq fun x => rfl

theorem all_run (c : Code) (f : ℕ → ℕ) (hc : Runs c f) (l : Trace) :
    ∃ t, ∀ q ∈ l, Code.evaln t c q.1 = some (f q.1) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons q l ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs⟩ := (Code.evaln_complete (c := c) (n := q.1) (x := f q.1)).mp (by simp [hc _])
    refine ⟨max s t, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact Code.evaln_mono (le_max_left _ _) hs
    · exact Code.evaln_mono (le_max_right _ _) (ht a h)

theorem pr_step_aux (E : ℕ → Code → ℕ → Option ℕ)
    (hE : Primrec fun p : (ℕ × Code) × ℕ => E p.1.1 p.1.2 p.2) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ Y p, g p ∈ jump Y ↔
      ∃ w : ℕ × Cert,
        (Emits p.unpair.2 w.2 ∧ ∀ q ∈ w.2.2.2, (E w.1 (ofNat Code p.unpair.1) q.1).isSome = true) ∧
          Fits Y (w.2.2.2.map fun q => ((E w.1 (ofNat Code p.unpair.1) q.1).getD 0,q.2)) := by
  have pr_applyAt := pr_applyAt' (α := Cert) E hE

  let R := fun (p : ℕ) (w : ℕ × Cert) =>
    Emits p.unpair.2 w.2 ∧ ∀ q ∈ w.2.2.2, (E w.1 (ofNat Code p.unpair.1) q.1).isSome = true
  let F := fun (p : ℕ) (w : ℕ × Cert) =>
    w.2.2.2.map fun q => ((E w.1 (ofNat Code p.unpair.1) q.1).getD 0, q.2)
  have hl : Primrec fun x : ℕ × (ℕ × Cert) => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have ha : PrimrecRel fun (q : ℕ × Bool) (x : ℕ × (ℕ × Cert)) =>
      (E x.2.1 (ofNat Code x.1.unpair.1) q.1).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (pr_applyAt.comp (Primrec.snd.pair .fst))) (.const true)
  have hr : PrimrecRel R :=
    (pr_emits.comp (Primrec.snd.comp (Primrec.unpair.comp .fst)) (Primrec.snd.comp .snd)).and
      (ha.forall_mem_list.comp hl .id)
  have hf : Primrec₂ F :=
    Primrec.list_map hl ((Primrec.option_getD.comp pr_applyAt (.const 0)).pair (Primrec.snd.comp .snd))
  exact emitTest hr hf

theorem uniform_step :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ (c : Code) (f : ℕ → ℕ), Runs c f →
      ∀ (X Y : RealSet), (∀ n, n ∈ X ↔ f n ∈ Y) →
      ∀ n, n ∈ jump X ↔ g (Nat.pair (encode c) n) ∈ jump Y := by
  obtain ⟨g,hg,h⟩ := pr_step_aux Code.evaln Code.primrec_evaln
  refine ⟨g,hg,?_⟩
  intro c f hc X Y he n
  rw [h]
  simp only [Nat.unpair_pair,ofNat_encode]
  constructor
  · rintro ⟨w,hw,hy⟩
    obtain ⟨t,ht⟩ := all_run c f hc w.2.2
    refine ⟨(t,w), ⟨hw, fun q hq => by simp [ht q hq]⟩, ?_⟩
    intro a ha'
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
    simpa [ht q hq] using (he q.1).symm.trans (hy q hq)
  · rintro ⟨⟨t,w⟩,⟨hw,ht⟩,hy⟩
    refine ⟨w,hw,fun q hq => ?_⟩
    obtain ⟨y,hy'⟩ := Option.isSome_iff_exists.mp (ht q hq)
    have hm := Code.evaln_sound (c := c) (n := q.1) (k := t) (x := y) hy'
    rw [hc] at hm
    have hq' := hy _ (List.mem_map_of_mem hq)
    simp only [Part.mem_some_iff] at hm
    simpa [he,hy',hm] using hq'

theorem uniform_iter :
    ∃ l : Code → Code, Primrec l ∧ ∃ g : ℕ → ℕ, Primrec g ∧
      ∀ c f, Runs c f → ∀ (X Y : RealSet), (∀ n, n ∈ X ↔ f n ∈ Y) →
      ∀ k n, n ∈ jump^[k+1] X ↔ g (Nat.pair (encode (l^[k] c)) n) ∈ jump^[k+1] Y := by
  obtain ⟨g,hg,H⟩ := uniform_step
  obtain ⟨d,hd⟩ := program hg
  let l := fun c : Code => Code.curry d (encode c)
  have hr (c : Code) : Runs (l c) (fun n => g (Nat.pair (encode c) n)) :=
    fun n => by simp [l,Code.eval_curry,hd]
  refine ⟨l,Code.primrec₂_curry.comp (.const _) .encode,g,hg,?_⟩
  intro c f hc X Y he k
  induction k with
  | zero => exact H c f hc X Y he
  | succ k ih =>
    rw [Function.iterate_succ_apply' l, Function.iterate_succ_apply' jump (k+1),
      Function.iterate_succ_apply' jump (k+1)]
    exact H _ _ (hr _) _ _ ih

theorem Red.lift (h : Red X Y) : Red (jump X) (jump Y) := by
  obtain ⟨f,hf,H⟩ := h
  obtain ⟨c,hc⟩ := program hf
  obtain ⟨g,hg,G⟩ := uniform_step
  exact ⟨_,hg.comp (Primrec₂.natPair.comp (.const _) .id),G c f hc X Y H⟩

theorem Red.iter (h : Red X Y) (k : ℕ) : Red (jump^[k] X) (jump^[k] Y) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' jump k Y]
    exact ih.lift

theorem arith_trans (h : ArithLe X Y) (k : ArithLe Y Z) : ArithLe X Z := by
  obtain ⟨d,hd⟩ := arith_iff.mp h
  obtain ⟨e,he⟩ := arith_iff.mp k
  exact arith_iff.mpr ⟨d+e,by rw [Function.iterate_add_apply]; exact hd.trans (he.iter d)⟩

theorem level (d i : ℕ) (X : RealSet) :
    Nat.pair d i ∈ omegaJump X ↔ i ∈ jump^[d] X := by
  simp [omegaJump]

theorem mono_omega (h : ArithLe X Y) : Red (omegaJump X) (omegaJump Y) := by
  obtain ⟨d,f,hf,H⟩ := arith_iff.mp h
  obtain ⟨c,hc⟩ := program hf
  obtain ⟨l,hl,g,hg,G⟩ := uniform_iter
  let φ := fun (n i : ℕ) =>
    if n = 0 then f i else g (Nat.pair (encode (l^[n.pred] c)) i)
  have hφ : Primrec₂ φ := by
    have hit : Primrec fun p : ℕ × ℕ => l^[p.1.pred] c :=
      Primrec.nat_iterate (Primrec.pred.comp .fst) (.const c) (hl.comp .snd)
    exact Primrec.ite (Primrec.eq.comp .fst (.const 0)) (hf.comp .snd)
      (hg.comp (Primrec₂.natPair.comp (Primrec.encode.comp hit) .snd))
  have hh : Primrec (fun p : ℕ => Nat.pair (p.unpair.1 + d) (φ p.unpair.1 p.unpair.2)) :=
    Primrec₂.natPair.comp (Primrec.nat_add.comp (Primrec.fst.comp .unpair) (.const _))
      (Primrec₂.unpaired.mpr hφ)
  refine ⟨_, hh, fun p => ?_⟩
  rw [level, Function.iterate_add_apply]
  change p.unpair.2 ∈ jump^[p.unpair.1] X ↔ _
  cases p.unpair.1 with
  | zero => exact H _
  | succ k => exact G c f hc X (jump^[d] Y) H k _

theorem diagonal (X : RealSet) : ¬ Red (jump X) X := by
  rintro ⟨f,hf,H⟩
  have hd : Primrec fun p : ℕ =>
      encode ([(f (idx (ofNat Code p.unpair.1) p.unpair.1), false)] : Trace) := by
    have hp := Primrec.fst.comp Primrec.unpair
    exact Primrec.encode.comp (Primrec.list_cons.comp
      ((hf.comp (pr_idx.comp ((Primrec.ofNat Code).comp hp) hp)).pair (.const false)) (.const []))
  obtain ⟨c,hc⟩ := program hd
  have h := H (idx c (encode c))
  rw [idx_iff] at h
  simp only [hc, Nat.unpair_pair, ofNat_encode, Part.mem_some_iff,
    Encodable.encode_injective.eq_iff] at h
  simp [Fits] at h

def covers (f g : ℕ → ℕ) (l : Trace) (cs : List Cert) : Prop :=
  ∀ q ∈ l, ∃ w ∈ cs, Emits (bif q.2 then f q.1 else g q.1) w

theorem pr_covers {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecRel (covers f g) := by
  have h : PrimrecRel fun (w : Cert) (q : ℕ × Bool) =>
      Emits (bif q.2 then f q.1 else g q.1) w :=
    pr_emits.comp (Primrec.cond (Primrec.snd.comp .snd)
      (hf.comp (Primrec.fst.comp .snd)) (hg.comp (Primrec.fst.comp .snd))) .fst
  exact (PrimrecRel.swap h.exists_mem_list).forall_mem_list

theorem covers_iff {f g : ℕ → ℕ} (hf : ∀ n, n ∈ X ↔ f n ∈ jump Y)
    (hg : ∀ n, n ∉ X ↔ g n ∈ jump Y) (l : Trace) :
    Fits X l ↔ ∃ cs, covers f g l cs ∧ ∀ w ∈ cs, Fits Y w.2.2 := by
  have hq (q : ℕ × Bool) :
      (q.1 ∈ X ↔ q.2 = true) ↔ (bif q.2 then f q.1 else g q.1) ∈ jump Y := by
    rcases q with ⟨q,b⟩
    cases b
    · simpa only [cond_false, Bool.false_eq_true, iff_false] using hg q
    · simpa only [cond_true, iff_true] using hf q
  constructor
  · induction l with
    | nil => exact fun _ => ⟨[],by simp [covers]⟩
    | cons q l ih =>
      intro hx
      obtain ⟨cs,hcs,hc⟩ := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      obtain ⟨w, hw, hy⟩ := (hq q).mp (hx q List.mem_cons_self)
      refine ⟨w::cs, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨_,List.mem_cons_self,hw⟩
        · obtain ⟨v,hv,hv'⟩ := hcs a ha'
          exact ⟨v,List.mem_cons_of_mem _ hv,hv'⟩
      · simpa only [List.forall_mem_cons] using And.intro (show Fits Y w.2.2 from hy) hc
  · rintro ⟨cs,hcs,hc⟩ q h
    obtain ⟨w, hw, he⟩ := hcs q h
    exact (hq q).mpr ⟨w, he, hc w hw⟩

theorem uniform_turing {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    ∃ u : ℕ → ℕ, Primrec u ∧ ∀ X Y : RealSet, (∀ n, n ∈ X ↔ f n ∈ jump Y) →
      (∀ n, n ∉ X ↔ g n ∈ jump Y) → ∀ n, n ∈ jump X ↔ u n ∈ jump Y := by
  let R := fun (e : ℕ) (a : Cert × List Cert) => Emits e a.1 ∧ covers f g a.1.2.2 a.2
  have hr : PrimrecRel R :=
    (pr_emits.comp .fst (Primrec.fst.comp .snd)).and
      ((pr_covers hf hg).comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .snd)))
        (Primrec.snd.comp .snd))
  have ht : Primrec₂ fun (_ : ℕ) (a : Cert × List Cert) => a.2.flatMap fun w => w.2.2 :=
    Primrec.list_flatMap (Primrec.snd.comp .snd) (Primrec.snd.comp (Primrec.snd.comp .snd))
  obtain ⟨u,hu,he⟩ := emitTest hr ht
  refine ⟨u,hu,fun X Y H G n => ?_⟩
  rw [he]
  constructor
  · rintro ⟨w,hw,hy⟩
    obtain ⟨cs,hcs,hc⟩ := (covers_iff H G _).mp hy
    refine ⟨(w,cs), ⟨hw,hcs⟩,fun q hq => ?_⟩
    obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hq
    exact hc v hv q hv'
  · rintro ⟨⟨w,cs⟩,⟨hw,hcs⟩,hc⟩
    refine ⟨w,hw,(covers_iff H G _).mpr ⟨cs,hcs,fun v hv q hq => ?_⟩⟩
    exact hc q (List.mem_flatMap.mpr ⟨v,hv,hq⟩)

theorem jump_turing (h : TuringLe X Y) : Red (jump X) (jump Y) := by
  obtain ⟨_,_,hf,hg,H,G⟩ := h
  obtain ⟨_,hu,U⟩ := uniform_turing hf hg
  exact ⟨_,hu,U X Y H G⟩

theorem turing_trans (h : TuringLe X Y) (k : TuringLe Y Z) : TuringLe X Z := by
  obtain ⟨f,g,hf,hg,H,G⟩ := h
  obtain ⟨u,hu,U⟩ := jump_turing k
  exact ⟨_,_,hu.comp hf,hu.comp hg,fun n => (H n).trans (U _),fun n => (G n).trans (U _)⟩

def rows (B : ℕ → RealSet) : RealSet :=
  {p | p.unpair.2 ∈ B p.unpair.1}

theorem row (B : ℕ → RealSet) (i x : ℕ) : Nat.pair i x ∈ rows B ↔ x ∈ B i := by
  simp [rows]

theorem pr_program_pair {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ g : ℕ → Code, Primrec g ∧ ∀ i, Runs (g i) (f i) := by
  obtain ⟨c,hc⟩ := program (Primrec₂.unpaired.mpr hf)
  refine ⟨_,Code.primrec₂_curry.comp (.const c) .id,fun i n => ?_⟩
  simp [Code.eval_curry,hc,Nat.unpaired]

theorem uniform_tower {f : ℕ → ℕ} (hf : Primrec f)
    {φ ψ : ℕ → ℕ → ℕ} (hφ : Primrec₂ φ) (hψ : Primrec₂ ψ) :
    ∃ m : ℕ → ℕ → ℕ, Primrec₂ m ∧ ∀ B D : ℕ → RealSet,
      (∀ x, x ∈ B 0 ↔ f x ∈ D 0) →
      (∀ i x, x ∈ jump (D i) ↔ φ i x ∈ D (i+1)) →
      (∀ i x, x ∈ B (i+1) ↔ ψ i x ∈ jump (B i)) →
      ∀ i n, n ∈ B i ↔ m i n ∈ D i := by
  obtain ⟨c,hc⟩ := program hf
  obtain ⟨g,hg,G⟩ := uniform_step
  let next := fun (a : ℕ × Code) (n : ℕ) => φ a.1 (g (Nat.pair (encode a.2) (ψ a.1 n)))
  have hn : Primrec₂ next :=
    hφ.comp (Primrec.fst.comp .fst) (hg.comp (Primrec₂.natPair.comp
      (Primrec.encode.comp (Primrec.snd.comp .fst)) (hψ.comp (Primrec.fst.comp .fst) .snd)))
  have hp : Primrec₂ (fun (m n : ℕ) => next (ofNat (ℕ × Code) m) n) :=
    hn.comp ((Primrec.ofNat _).comp .fst) .snd
  obtain ⟨v,hv,V⟩ := pr_program_pair hp
  have hpr : Primrec₂ fun i z => v (encode ((i,z) : ℕ × Code)) :=
    hv.comp (Primrec.encode.comp (Primrec.fst.pair .snd))
  let C : ℕ → Code := Nat.rec c fun i z => v (encode (i,z))
  have Cpr : Primrec C := Primrec.nat_rec₁ c hpr
  have Cs (i : ℕ) : Runs (C (i+1)) (next (i,C i)) := by
    simpa only [ofNat_encode] using V (encode (i,C i))
  let m := fun (i n : ℕ) => if i = 0 then f n else next (i.pred,C i.pred) n
  have hm : Primrec₂ m :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0)) (hf.comp .snd)
      (hn.comp ((Primrec.pred.comp .fst).pair (Cpr.comp (Primrec.pred.comp .fst))) .snd)
  have runs (i : ℕ) : Runs (C i) (m i) := by
    cases i with
    | zero => exact hc
    | succ i => exact Cs i
  refine ⟨m,hm,?_⟩
  intro B D F Hφ Hψ i
  induction i with
  | zero => exact F
  | succ i ih =>
    intro n
    exact (Hψ i n).trans ((G _ _ (runs i) _ _ ih _).trans (Hφ i _))

theorem tower_map {B D : ℕ → RealSet} (hb : Red (B 0) (D 0))
    (hs : ∃ φ : ℕ → ℕ → ℕ, Primrec₂ φ ∧
      ∀ i x, x ∈ jump (D i) ↔ φ i x ∈ D (i+1))
    (ht : ∃ ψ : ℕ → ℕ → ℕ, Primrec₂ ψ ∧
      ∀ i x, x ∈ B (i+1) ↔ ψ i x ∈ jump (B i)) :
    Red (rows B) (rows D) := by
  obtain ⟨f,hf,F⟩ := hb
  obtain ⟨φ,hφ,Hφ⟩ := hs
  obtain ⟨ψ,hψ,Hψ⟩ := ht
  obtain ⟨m,hm,H⟩ := uniform_tower hf hφ hψ
  have correct := H B D F Hφ Hψ
  refine ⟨_, Primrec₂.natPair.comp (Primrec.fst.comp .unpair) (Primrec₂.unpaired.mpr hm),
    fun p => ?_⟩
  rw [row]
  exact correct _ _

theorem tower_omega {B : ℕ → RealSet} (hb : Red X (B 0))
    (hs : ∃ φ : ℕ → ℕ → ℕ, Primrec₂ φ ∧ ∀ i x, x ∈ jump (B i) ↔ φ i x ∈ B (i+1)) :
    Red (omegaJump X) (rows B) := by
  refine tower_map (B := fun i => jump^[i] X) hb hs ⟨_, Primrec₂.right, ?_⟩
  intro i x
  simp only [Function.iterate_succ_apply']

theorem turing_refl (X : RealSet) : TuringLe X X :=
  Red.turing ⟨id,Primrec.id,fun _ => Iff.rfl⟩

def SumSet (A B : RealSet) : RealSet :=
  {p | if p.unpair.1 = 0 then p.unpair.2 ∈ A else p.unpair.2 ∈ B}

theorem turing_join (h : TuringLe X Z) (k : TuringLe Y Z) :
    TuringLe (SumSet X Y) Z := by
  obtain ⟨f,g,hf,hg,H,G⟩ := h
  obtain ⟨s,t,hs,ht,S,T⟩ := k
  have hl := Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 0)
  have hr := Primrec.snd.comp Primrec.unpair
  refine ⟨_,_,Primrec.ite hl (hf.comp hr) (hs.comp hr),
    Primrec.ite hl (hg.comp hr) (ht.comp hr),?_,?_⟩
  · intro n
    by_cases hn : n.unpair.1 = 0 <;> simp [SumSet,hn,H,S]
  · intro n
    by_cases hn : n.unpair.1 = 0 <;> simp [SumSet,hn,← G,← T]

theorem rows_jump (B : ℕ → RealSet) :
    Red (rows (fun n => jump (B n))) (jump (rows B)) := by
  obtain ⟨c,hc,C⟩ := pr_program_pair Primrec₂.natPair
  obtain ⟨g,hg,G⟩ := uniform_step
  refine ⟨_, hg.comp (Primrec₂.natPair.comp
    (Primrec.encode.comp (hc.comp (Primrec.fst.comp .unpair))) (Primrec.snd.comp .unpair)), ?_⟩
  intro p
  exact G _ _ (C p.unpair.1) _ _ (fun x => (row B _ x).symm) p.unpair.2

def Layers (r : ℕ → ℕ → ℕ) (Y : RealSet) : ℕ → RealSet
  | 0 => Y
  | i+1 => {x | r i x ∈ jump (Layers r Y i)}

def extension (r : ℕ → ℕ → ℕ) (Y : RealSet) := rows (Layers r Y)

theorem base_extension (r : ℕ → ℕ → ℕ) (Y : RealSet) : Red Y (extension r Y) :=
  ⟨_, Primrec₂.natPair.comp (.const 0) .id,fun x => (row (Layers r Y) 0 x).symm⟩

theorem all_layers {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) (X : RealSet) :
    Red (rows fun n => extension r (jump^[n] X)) (omegaJump X) := by
  obtain ⟨m,hm,H⟩ := uniform_tower (Primrec.id (α := ℕ)) (Primrec₂.right (α := ℕ)) hr
  have h (Y : RealSet) (i x : ℕ) : x ∈ Layers r Y i ↔ m i x ∈ jump^[i] Y := by
    refine H (Layers r Y) (fun i => jump^[i] Y) (fun _ => Iff.rfl) ?_
      (fun j n => ?_) i x
    · intro j n
      simp only [Function.iterate_succ_apply']
    · rw [Layers]
      rfl
  have hn := Primrec.fst.comp Primrec.unpair
  have hp := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hi := Primrec.fst.comp hp
  have hx := Primrec.snd.comp hp
  refine ⟨_,Primrec₂.natPair.comp (Primrec.nat_add.comp hi hn) (hm.comp hi hx),?_⟩
  intro p
  rw [level,Function.iterate_add_apply]
  exact h _ _ _

-- 下列相对可计算性引理共用一个约定。指标 i 只能通过 oracle A i 访问，
-- 所有指标共用同一个程序。需要传递数值参数时，用 label 把它写入 oracle。
section OpenRelations

variable {I α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

def Semi (A : I → RealSet) (P : I → α → Prop) : Prop :=
  ∃ f : α → ℕ, Primrec f ∧ ∀ i x, P i x ↔ f x ∈ jump (A i)

variable {A : I → RealSet} {P Q : I → α → Prop}

theorem Semi.test [Inhabited β] {R : α → β → Prop} (hr : PrimrecRel R)
    {F : α → β → Trace} (hf : Primrec₂ F) :
    Semi A fun i x => ∃ a, R x a ∧ Fits (A i) (F x a) := by
  let rd (p : ℕ × (α × β)) := decode (α := α) p.1 = some p.2.1 ∧ R p.2.1 p.2.2
  have hrd : PrimrecRel fun n (a : α × β) => rd (n,a) :=
    (Primrec.eq.comp (Primrec.decode.comp .fst)
      (Primrec.option_some.comp (Primrec.fst.comp .snd))).and (PrimrecPred.comp hr .snd)
  have ht : Primrec₂ fun (_ : ℕ) (a : α × β) => F a.1 a.2 := Primrec.comp hf .snd
  by_cases ha : Nonempty α
  · let _ := Classical.inhabited_of_nonempty ha
    obtain ⟨f,hf',H⟩ := emitTest hrd ht
    refine ⟨_,hf'.comp .encode,fun i x => ?_⟩
    simp [H,rd]
  · exact ⟨_,Primrec.const 0, fun i x => (ha ⟨x⟩).elim⟩

theorem Semi.congr (h : Semi A P) (e : ∀ i x, P i x ↔ Q i x) : Semi A Q := by
  obtain ⟨f,hf,H⟩ := h
  exact ⟨f,hf,fun i x => (e i x).symm.trans (H i x)⟩

theorem Semi.comp {f : β → α} (h : Semi A P) (hf : Primrec f) :
    Semi A fun i x => P i (f x) := by
  obtain ⟨g,hg,H⟩ := h
  exact ⟨_,hg.comp hf,fun i x => H i _⟩

theorem Semi.pr {p : α → Prop} (hp : PrimrecPred p) : Semi A fun _ x => p x := by
  have h : PrimrecRel fun a (_ : ℕ) => p a := hp.comp .fst
  exact (Semi.test h (Primrec₂.const [])).congr (by simp [Fits])

theorem Semi.ask {f : α → ℕ} (hf : Primrec f) : Semi A fun i x => f x ∈ A i := by
  obtain ⟨q,hq,Q⟩ := signed
  exact ⟨_,hq.comp (.const true) hf,fun i x => by simp [Q]⟩

theorem Semi.deny {f : α → ℕ} (hf : Primrec f) : Semi A fun i x => f x ∉ A i := by
  obtain ⟨q,hq,Q⟩ := signed
  exact ⟨_,hq.comp (.const false) hf,fun i x => by simp [Q]⟩

theorem Semi.and (h : Semi A P) (k : Semi A Q) : Semi A fun i x => P i x ∧ Q i x := by
  obtain ⟨f,hf,F⟩ := h
  obtain ⟨g,hg,G⟩ := k
  have hr : PrimrecRel fun a (p : Cert × Cert) => Emits (f a) p.1 ∧ Emits (g a) p.2 :=
    (pr_emits.comp (hf.comp .fst) (Primrec.fst.comp .snd)).and
      (pr_emits.comp (hg.comp .fst) (Primrec.snd.comp .snd))
  have ht : Primrec₂ fun (_ : α) (p : Cert × Cert) => p.1.2.2 ++ p.2.2.2 :=
    Primrec.list_append.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  refine (Semi.test hr ht).congr ?_
  intro i x
  rw [F,G]
  constructor
  · rintro ⟨⟨w,v⟩,⟨hw,hv⟩,he⟩
    exact ⟨⟨w,hw,fun q hq => he q (List.mem_append_left _ hq)⟩,
      ⟨v,hv,fun q hq => he q (List.mem_append_right _ hq)⟩⟩
  · rintro ⟨⟨w,hw,hw'⟩,⟨v,hv,hv'⟩⟩
    exact ⟨(w,v),⟨hw,hv⟩,fun q hq => (List.mem_append.mp hq).elim (hw' q) (hv' q)⟩

theorem Semi.or (h : Semi A P) (k : Semi A Q) : Semi A fun i x => P i x ∨ Q i x := by
  obtain ⟨f,hf,F⟩ := h
  obtain ⟨g,hg,G⟩ := k
  have hr : PrimrecRel fun a w => Emits (f a) w ∨ Emits (g a) w :=
    (pr_emits.comp (hf.comp .fst) .snd).or (pr_emits.comp (hg.comp .fst) .snd)
  have ht : Primrec₂ fun (_ : α) (w : Cert) => w.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  refine (Semi.test hr ht).congr ?_
  intro i x
  rw [F,G]
  constructor
  · rintro ⟨w,hw|hw,he⟩
    · exact Or.inl ⟨w,hw,he⟩
    · exact Or.inr ⟨w,hw,he⟩
  · rintro (⟨w,hw,he⟩|⟨w,hw,he⟩)
    · exact ⟨w,Or.inl hw,he⟩
    · exact ⟨w,Or.inr hw,he⟩

theorem Semi.ex [Inhabited β] {R : I → α × β → Prop} (h : Semi A R) :
    Semi A fun i a => ∃ b, R i (a,b) := by
  obtain ⟨f,hf,F⟩ := h
  have hr : PrimrecRel fun a (p : β × Cert) => Emits (f (a,p.1)) p.2 :=
    pr_emits.comp (hf.comp (Primrec.fst.pair (Primrec.fst.comp .snd))) (Primrec.snd.comp .snd)
  have ht : Primrec₂ fun (_ : α) (p : β × Cert) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  refine (Semi.test hr ht).congr ?_
  intro i x
  simp only [F,jump,Set.mem_ofPred_eq,Prod.exists,Fits]

theorem Semi.allList {R : I → α × β → Prop} (h : Semi A R)
    {l : α → List β} (hl : Primrec l) :
    Semi A fun i x => ∀ b ∈ l x, R i (x,b) := by
  obtain ⟨f,hf,F⟩ := h
  have hr : PrimrecRel fun w : Cert => fun p : β × (α × List Cert) => Emits (f (p.2.1,p.1)) w :=
    pr_emits.comp (hf.comp
      ((Primrec.fst.comp (Primrec.snd.comp .snd)).pair (Primrec.fst.comp .snd))) .fst
  have hs : PrimrecRel fun b (p : α × List Cert) => ∃ w ∈ p.2, Emits (f (p.1,b)) w :=
    hr.exists_mem_list.comp (Primrec.snd.comp .snd) .id
  have hh : PrimrecRel fun a cs => ∀ b ∈ l a, ∃ w ∈ cs, Emits (f (a,b)) w :=
    hs.forall_mem_list.comp (hl.comp .fst) .id
  have ht : Primrec₂ fun (_ : α) (cs : List Cert) => cs.flatMap fun w => w.2.2 :=
    Primrec.list_flatMap .snd (Primrec.snd.comp (Primrec.snd.comp .snd))
  refine (Semi.test hh ht).congr ?_
  intro i x
  simp only [F]
  constructor
  · rintro ⟨cs,H,H'⟩ b hb
    obtain ⟨w,hw,he⟩ := H b hb
    exact ⟨w,he,fun q hq => H' _ (List.mem_flatMap.mpr ⟨w,hw,hq⟩)⟩
  · induction l x with
    | nil => exact fun _ => ⟨[],by simp [Fits]⟩
    | cons b bs ih =>
      intro h
      obtain ⟨w,hw,hw'⟩ := h b List.mem_cons_self
      obtain ⟨cs,hc,hc'⟩ := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))
      refine ⟨w::cs,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha'
        · exact ⟨_,List.mem_cons_self,hw⟩
        obtain ⟨v,hv,hv'⟩ := hc _ ha'
        exact ⟨v,List.mem_cons_of_mem _ hv,hv'⟩
      · intro q hq
        rw [List.flatMap_cons] at hq
        exact (List.mem_append.mp hq).elim (hw' q) (hc' q)

end OpenRelations

section OracleFunctions

variable {I α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
variable {A : I → RealSet}

def Total (A : I → RealSet) (f : I → α → β) : Prop :=
  Semi A (fun i (p : α × β) => f i p.1 = p.2)

theorem Semi.exists' [Inhabited β] {R : I → α → β → Prop}
    (h : Semi A fun i (p : α × β) => R i p.1 p.2) :
    Semi A fun i a => ∃ b, R i a b := h.ex

theorem Semi.all {R : I → α → β → Prop} {l : α → List β}
    (hl : Primrec l) (h : Semi A fun i (p : α × β) => R i p.1 p.2) :
    Semi A fun i a => ∀ b ∈ l a, R i a b := h.allList hl

theorem Total.pr {f : α → β} (hf : Primrec f) : Total A fun _ => f :=
  Semi.pr (Primrec.eq.comp (hf.comp .fst) .snd)

variable {f : I → α → β} {g : I → α → γ}

theorem Total.pre {s : γ → α} (h : Total A f) (hs : Primrec s) :
    Total A fun i a => f i (s a) :=
  Semi.comp h ((hs.comp .fst).pair .snd)

theorem Total.use [Inhabited β] (h : Total A f)
    {R : I → α → β → Prop} (hr : Semi A fun i (p : α × β) => R i p.1 p.2) :
    Semi A fun i a => R i a (f i a) := by
  refine (Semi.ex (Semi.and h hr)).congr ?_
  intro i x
  simp

theorem Total.comp [Inhabited β] {v : I → β → γ} (hv : Total A v) (hf : Total A f) :
    Total A fun i a => v i (f i a) := by
  exact (hf.pre (Primrec.fst (β := γ))).use
    (R := fun i p b => v i b = p.2) (Semi.comp hv (Primrec.snd.pair (Primrec.snd.comp .fst)))

theorem Total.map [Inhabited β] {v : β → γ} (hv : Primrec v) (hf : Total A f) :
    Total A fun i a => v (f i a) :=
  (Total.pr hv).comp hf

theorem Total.pair (hf : Total A f) (hg : Total A g) : Total A fun i a => (f i a,g i a) := by
  have h : Semi A fun i (p : α × (β × γ)) => f i p.1 = p.2.1 :=
    Semi.comp hf (Primrec.fst.pair (Primrec.fst.comp .snd))
  have k : Semi A fun i (p : α × (β × γ)) => g i p.1 = p.2.2 :=
    Semi.comp hg (Primrec.fst.pair (Primrec.snd.comp .snd))
  exact (h.and k).congr (by rintro i ⟨a,b,c⟩; simp)

theorem Total.map₂ [Inhabited β] [Inhabited γ]
    {v : β → γ → δ} (hv : Primrec₂ v) (hf : Total A f) (hg : Total A g) :
    Total A fun i a => v (f i a) (g i a) :=
  Total.map (Primrec₂.uncurry.mpr hv) (hf.pair hg)

theorem Total.eq [Inhabited β] {u : I → α → β} (hf : Total A f) (hu : Total A u) :
    Semi A fun i a => f i a = u i a :=
  hu.use (R := fun i a b => f i a = b) hf

theorem Total.congr {u : I → α → β} (hf : Total A f) (he : ∀ i a, f i a = u i a) :
    Total A u := by
  have : f = u := funext fun i => funext (he i)
  exact this ▸ hf

theorem Total.branch {p : I → α → Prop} [∀ i, DecidablePred (p i)]
    (hp : Semi A p) (hn : Semi A fun i a => ¬ p i a)
    {u : I → α → β} (hf : Total A f) (hu : Total A u) :
    Total A fun i a => if p i a then f i a else u i a := by
  refine (((hp.comp .fst).and hf).or ((hn.comp .fst).and hu)).congr ?_
  intro i a
  by_cases ha : p i a.1 <;> simp [ha]

theorem Total.ask {u : I → α → ℕ} (hu : Total A u) :
    Semi A fun i a => u i a ∈ A i :=
  hu.use (R := fun i _ b => b ∈ A i) (Semi.ask .snd)

end OracleFunctions

section Recursion
variable {I α β : Type} [Primcodable α] [Primcodable β] {A : I → RealSet}

theorem Semi.search {R : I → α → ℕ → Prop}
    (hr : Semi A fun i (p : α × ℕ) => R i p.1 p.2)
    (hn : Semi A fun i (p : α × ℕ) => ¬ R i p.1 p.2)
    {f : I → α → ℕ} (h : ∀ i x, R i x (f i x)) (l : ∀ i x y, R i x y → f i x ≤ y) :
    Total A f := by
  have hall : Semi A fun i (p : α × ℕ) => ∀ y ∈ List.range p.2, ¬ R i p.1 y :=
    Semi.all (Primrec.list_range.comp .snd)
      (hn.comp ((Primrec.fst.comp .fst).pair .snd))
  refine (hr.and hall).congr ?_
  rintro i ⟨a,b⟩
  simp only [List.mem_range]
  constructor
  · rintro ⟨hb,hb'⟩
    exact Nat.le_antisymm (l i a b hb) (Nat.le_of_not_gt fun h' => hb' _ h' (h i a))
  · rintro rfl
    exact ⟨h i a,fun y hy he => (Nat.not_le_of_lt hy) (l i a y he)⟩

theorem Total.iterRel [Inhabited β] {f : I → α → ℕ → β} {t : I → α → ℕ → β → β → Prop}
    (hb : Total A fun i a => f i a 0)
    (hs : Semi A fun i (p : (α × ℕ × β) × β) => t i p.1.1 p.1.2.1 p.1.2.2 p.2)
    (he : ∀ i a n z, t i a n (f i a n) z ↔ f i a (n+1) = z) :
    Total A (fun i (p : α × ℕ) => f i p.1 p.2) := by
  let atN := fun (l : List β) (n : ℕ) => l.getD n default
  have hat : Primrec₂ atN := Primrec.list_getD _
  let X := (α × ℕ) × β
  let R := fun i (p : (α × ℕ) × β) (l : List β) =>
    f i p.1.1 0 = atN l 0 ∧ (∀ n ∈ List.range p.1.2,
      t i p.1.1 n (atN l n) (atN l (n+1))) ∧ atN l p.1.2 = p.2
  have h0 : Semi A fun i (p : X × List β) => f i p.1.1.1 0 = atN p.2 0 :=
    Semi.comp hb ((Primrec.fst.comp (Primrec.fst.comp .fst)).pair (hat.comp .snd (.const 0)))
  have h1 : Semi A fun i (p : X × List β) => ∀ n ∈ List.range p.1.1.2,
      t i p.1.1.1 n (atN p.2 n) (atN p.2 (n+1)) := by
    refine Semi.all (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp .fst))) ?_
    have hl : Primrec fun p : (X × List β) × ℕ => p.1.2 := Primrec.snd.comp .fst
    have ha : Primrec fun p : (X × List β) × ℕ => p.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
    exact Semi.comp hs ((ha.pair (Primrec.snd.pair (hat.comp hl .snd))).pair
      (hat.comp hl (Primrec.succ.comp .snd)))
  have h2 : PrimrecPred fun p : X × List β => atN p.2 p.1.1.2 = p.1.2 :=
    Primrec.eq.comp (hat.comp .snd (Primrec.snd.comp (Primrec.fst.comp .fst)))
      (Primrec.snd.comp .fst)
  refine (Semi.exists' (R := R) (h0.and (h1.and (Semi.pr h2)))).congr ?_
  rintro i ⟨⟨a,n⟩,b⟩
  change (∃ l, f i a 0 = atN l 0 ∧ (∀ k ∈ List.range n, t i a k (atN l k) (atN l (k+1))) ∧
    atN l n = b) ↔ f i a n = b
  constructor
  · rintro ⟨l,hl,ht,hb'⟩
    have hh (k : ℕ) (hk : k ≤ n) : f i a k = atN l k := by
      induction k with
      | zero => exact hl
      | succ k ih =>
        rw [← he,ih (Nat.le_of_succ_le hk)]
        exact ht k (List.mem_range.mpr hk)
    exact (hh n le_rfl).trans hb'
  · rintro rfl
    let l := (List.range (n+1)).map (f i a)
    have hh (k : ℕ) (hk : k ≤ n) : atN l k = f i a k := by
      have hx : k < (List.range (n+1)).length := by simpa using Nat.lt_succ_of_le hk
      simp [atN,l,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]
    refine ⟨l,(hh 0 (Nat.zero_le _)).symm,?_,hh n le_rfl⟩
    intro k hk
    have hkn := List.mem_range.mp hk
    rw [hh _ (Nat.le_of_lt hkn),hh _ hkn,he]

theorem Total.iter [Inhabited β] {f : I → α → ℕ → β} {t : I → α → ℕ → β → β}
    (hb : Total A fun i a => f i a 0)
    (hs : Total A fun i (p : α × ℕ × β) => t i p.1 p.2.1 p.2.2)
    (he : ∀ i a n, f i a (n+1) = t i a n (f i a n)) :
    Total A (fun i (p : α × ℕ) => f i p.1 p.2) := by
  exact Total.iterRel (t := fun i a n y z => t i a n y = z) hb hs
    (fun i a n z => by rw [he])

end Recursion

section OraclePredicates

variable {I α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {A B C : I → RealSet} {P Q : I → α → Prop}

def Test (A : I → RealSet) (P : I → α → Prop) : Prop :=
  Semi A P ∧ Semi A fun i a => ¬ P i a

def TRed (B A : I → RealSet) : Prop := Test A fun i n => n ∈ B i

noncomputable def flag (p : Prop) : Bool := by classical exact decide p

@[simp] theorem flag_iff (p : Prop) : flag p = true ↔ p := by simp [flag]

theorem Test.congr (h : Test A P) (e : ∀ i a, P i a ↔ Q i a) : Test A Q :=
  ⟨h.1.congr e,h.2.congr fun i a => not_congr (e i a)⟩

theorem Test.pr {p : α → Prop} (hp : PrimrecPred p) : Test A fun _ => p :=
  ⟨Semi.pr hp,Semi.pr hp.not⟩

theorem Test.pre (h : Test A P) {f : β → α} (hf : Primrec f) :
    Test A fun i x => P i (f x) := ⟨h.1.comp hf,h.2.comp hf⟩

theorem Test.and (h : Test A P) (k : Test A Q) : Test A fun i a => P i a ∧ Q i a :=
  ⟨h.1.and k.1,(h.2.or k.2).congr fun _ _ => not_and_or.symm⟩

theorem Test.or (h : Test A P) (k : Test A Q) : Test A fun i a => P i a ∨ Q i a :=
  ⟨h.1.or k.1,(h.2.and k.2).congr fun _ _ => not_or.symm⟩

theorem Test.not (h : Test A P) : Test A fun i a => ¬ P i a :=
  ⟨h.2,h.1.congr (by simp)⟩

theorem Test.bool (h : Test A P) : Total A fun i a => flag (P i a) := by
  classical
  exact (Total.branch h.1 h.2 (Total.pr (Primrec.const true))
    (Total.pr (Primrec.const false))).congr fun i a => by simp [flag]

theorem Total.test [Inhabited β] {f : I → α → β} (h : Total A f)
    {R : I → α → β → Prop} (k : Test A fun i (p : α × β) => R i p.1 p.2) :
    Test A fun i a => R i a (f i a) :=
  ⟨h.use k.1,h.use (R := fun i a b => ¬ R i a b) k.2⟩

theorem Total.pred [Inhabited β] {f : I → α → β} (h : Total A f)
    {p : β → Prop} (hp : PrimrecPred p) : Test A fun i a => p (f i a) :=
  h.test (R := fun _ _ b => p b) (Test.pr (hp.comp .snd))

theorem Total.rel [Inhabited β] [Inhabited γ] {f : I → α → β} {g : I → α → γ}
    {r : β → γ → Prop} (hr : PrimrecRel r) (h : Total A f) (k : Total A g) :
    Test A fun i a => r (f i a) (g i a) :=
  (h.pair k).pred (p := fun p => r p.1 p.2) hr

theorem TRed.refl (A : I → RealSet) : TRed A A :=
  ⟨Semi.ask .id,Semi.deny .id⟩

theorem TRed.jumpMap (h : TRed A B) :
    ∃ u : ℕ → ℕ, Primrec u ∧ ∀ i n, n ∈ jump (A i) ↔ u n ∈ jump (B i) := by
  obtain ⟨⟨f,hf,F⟩,⟨g,hg,G⟩⟩ := h
  obtain ⟨u,hu,H⟩ := uniform_turing hf hg
  exact ⟨_,hu,fun i => H _ _ (F i) (G i)⟩

theorem Semi.change (h : Semi A P) (k : TRed A B) : Semi B P := by
  obtain ⟨f,hf,F⟩ := h
  obtain ⟨u,hu,U⟩ := k.jumpMap
  exact ⟨_,hu.comp hf,fun i a => (F i a).trans (U i _)⟩

theorem Total.change {f : I → α → β} (h : Total A f) (k : TRed A B) : Total B f :=
  Semi.change h k

theorem Test.change (h : Test A P) (k : TRed A B) : Test B P :=
  ⟨h.1.change k,h.2.change k⟩

theorem TRed.trans (h : TRed A B) (k : TRed B C) : TRed A C :=
  Test.change h k

theorem TRed.atIndex (h : TRed A B) (i : I) : TuringLe (A i) (B i) := by
  obtain ⟨⟨f,hf,F⟩,⟨g,hg,G⟩⟩ := h
  exact ⟨f,g,hf,hg,F i,G i⟩

theorem TRed.ofRed {f : ℕ → ℕ} (hf : Primrec f) (he : ∀ i n, n ∈ A i ↔ f n ∈ B i) :
    TRed A B :=
  Test.congr (P := fun i n => f n ∈ B i) ⟨Semi.ask hf,Semi.deny hf⟩ (fun i n => (he i n).symm)

theorem TRed.up (A : I → RealSet) : TRed A (fun i => jump (A i)) := by
  obtain ⟨q,hq,Q⟩ := signed
  exact TRed.ofRed (hq.comp (.const true) .id) (fun i n => by simp [Q])

theorem Semi.byJump (h : Semi A P) : Test (fun i => jump (A i)) P := by
  obtain ⟨f,hf,F⟩ := h
  exact Test.congr (P := fun i n => f n ∈ jump (A i)) ⟨Semi.ask hf,Semi.deny hf⟩
    (fun i n => (F i n).symm)

end OraclePredicates

theorem rows_flat {B : ℕ → RealSet} (h : TRed (fun n => B (n+1)) B) :
    Red (rows B) (jump (B 0)) := by
  obtain ⟨f,hf,H⟩ := h.jumpMap
  obtain ⟨q,hq,Q⟩ := signed
  have hit : Primrec fun p : ℕ => f^[p.unpair.1] (q true p.unpair.2) :=
    Primrec.nat_iterate (Primrec.fst.comp .unpair)
      (hq.comp (.const true) (Primrec.snd.comp .unpair)) (hf.comp .snd)
  have aux (n i : ℕ) : i ∈ jump (B n) ↔ f^[n] i ∈ jump (B 0) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => exact (H n i).trans (ih (f i))
  refine ⟨_,hit, fun p => ?_⟩
  rw [← aux, Q]
  simp [rows]

theorem rows_bound {B : ℕ → RealSet} (h : TRed (fun n => B (n+1)) (fun n => jump (B n))) :
    Red (rows B) (omegaJump (jump (B 0))) := by
  obtain ⟨f,hf,H⟩ := h.jumpMap
  obtain ⟨q,hq,Q⟩ := signed
  have h0 : Red (rows B) (rows fun i => jump (B i)) := by
    refine ⟨_,Primrec₂.natPair.comp (Primrec.fst.comp .unpair)
      (hq.comp (.const true) (Primrec.snd.comp .unpair)), fun p => ?_⟩
    rw [row,Q]
    simp [rows]
  apply h0.trans
  refine tower_map (D := fun n => jump^[n] (jump (B 0))) ⟨id,.id,fun _ => Iff.rfl⟩
    ⟨_,Primrec₂.right,?_⟩ ⟨fun _ => f,hf.comp .snd,H⟩
  intro i n
  simp only [Function.iterate_succ_apply']

theorem rows_above {B : ℕ → RealSet} (h : TRed (fun n => jump (B n)) (fun n => B (n+1))) :
    ArithLe (omegaJump (B 0)) (rows B) := by
  obtain ⟨f,hf,H⟩ := h.jumpMap
  have hh := tower_omega (B := fun n => jump (B n)) (up _)
    ⟨fun _ => f,hf.comp .snd,H⟩
  exact arith_iff.mpr ⟨1,hh.trans (rows_jump B)⟩

-- 每棵树上的有限扩张依次决定一次跳跃查询，并留出位置写入下一层信息。
-- 同一条路径既给出逐层枚举的真值，也能用来读回构造各棵树所需的数据。
namespace Coding

open List

abbrev Word := List Bool
abbrev Stream := ℕ → Bool
abbrev MapW := Word → Word

def PartialFit (σ : Word) (l : Trace) : Prop :=
  ∀ q ∈ l, σ[q.1]? = some q.2

def witness (n : ℕ) : Word × Cert :=
  (decode n).getD default

def Hit (S : MapW) (e : ℕ) (u : Word) (k : ℕ) : Prop :=
  Emits e (witness k).2 ∧ PartialFit (S (u ++ (witness k).1)) (witness k).2.2.2

def Win (S : MapW) (e : ℕ) (u : Word) : Prop :=
  ∃ k, Hit S e u k

open Classical in
noncomputable def pick (S : MapW) (e : ℕ) (u : Word) :=
  if h : Win S e u then Nat.find (show ∃ k, Hit S e u k from h) + 1 else 0

def extW (u : Word) (k : ℕ) :=
  if k = 0 then u else u ++ (witness k.pred).1

noncomputable def extend (S : MapW) (e : ℕ) (u : Word) :=
  extW u (pick S e u)

theorem pick_zero {S : MapW} {e : ℕ} {u : Word} (h : ¬ Win S e u) :
    pick S e u = 0 := by simp [pick,h]

theorem pick_pos {S : MapW} {e : ℕ} {u : Word} (h : Win S e u) :
    ∃ k, pick S e u = k+1 ∧ Hit S e u k ∧ ∀ j < k, ¬ Hit S e u j := by
  classical
  let hh : ∃ k, Hit S e u k := h
  exact ⟨Nat.find hh,by simp [pick,h],Nat.find_spec hh,fun _ hj => Nat.find_min hh hj⟩

theorem extend_prefix (S : MapW) (e : ℕ) (u : Word) : u <+: extend S e u := by
  unfold extend extW
  split
  · exact List.prefix_rfl
  · exact ⟨_,rfl⟩

def Along (S : MapW) (Z Y : RealSet) : Prop :=
  ∀ u : Word, (∀ i b, u[i]? = some b → (i ∈ Z ↔ b = true)) →
    ∀ j b, (S u)[j]? = some b → (j ∈ Y ↔ b = true)

def initial (Z : RealSet) (u : Word) : Prop :=
  ∀ i b, u[i]? = some b → (i ∈ Z ↔ b = true)

theorem initial_sub {Z : RealSet} {u v : Word} (hv : initial Z v) (hu : u <+: v) :
    initial Z u := by
  obtain ⟨t,rfl⟩ := hu
  intro i b hi
  have hlt : i < u.length := by
    by_contra! h
    simp [List.getElem?_eq_none h] at hi
  exact hv i b (by rw [List.getElem?_append_left hlt]; exact hi)

noncomputable def chunk (Z : RealSet) (n : ℕ) : Word := (List.range n).map fun i => flag (i ∈ Z)

@[simp] theorem chunk_len (Z : RealSet) (n : ℕ) : (chunk Z n).length = n := by simp [chunk]

theorem chunk_at (Z : RealSet) {i n : ℕ} (hi : i < n) :
    (chunk Z n)[i]? = some (flag (i ∈ Z)) := by
  have h : i < (List.range n).length := by simpa using hi
  simp [chunk,List.getElem?_eq_getElem h]

theorem chunk_ok (Z : RealSet) (n : ℕ) : initial Z (chunk Z n) := by
  intro i b hi
  by_cases h : i < n
  · rw [chunk_at _ h] at hi
    rw [← Option.some.inj hi,flag_iff]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)] at hi
    contradiction

theorem initial_eq {Z : RealSet} {u : Word} (h : initial Z u) : u = chunk Z u.length := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  have he := h i u[i] (List.getElem?_eq_getElem hi)
  have hq := chunk_at Z hi
  rw [List.getElem?_eq_getElem hi'] at hq
  rw [Option.some.inj hq]
  exact Bool.eq_iff_iff.mpr (he.symm.trans (flag_iff _).symm)

theorem chunk_prefix (Z : RealSet) {m n : ℕ} (h : m ≤ n) : chunk Z m <+: chunk Z n := by
  have e := initial_sub (chunk_ok Z n) (List.take_prefix m (chunk Z n))
  have eq := initial_eq e
  rw [List.length_take,chunk_len,min_eq_left h] at eq
  rw [← eq]
  exact List.take_prefix _ _

theorem initial_prefix {Z : RealSet} {u : Word} (h : initial Z u) {n : ℕ} (hn : u.length ≤ n) :
    u <+: chunk Z n := by
  rw [initial_eq h]
  exact chunk_prefix _ hn

theorem enough {Y : RealSet} (l : Trace) (h : Fits Y l) :
    ∃ m, ∀ u : Word, initial Y u → m ≤ u.length → PartialFit u l := by
  induction l with
  | nil => exact ⟨0,by simp [PartialFit]⟩
  | cons q l ih =>
    obtain ⟨m,hm⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨max (q.1+1) m,?_⟩
    intro u hu hl a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hi := Nat.le_trans (le_max_left _ _) hl
      rw [initial_eq hu,chunk_at _ (show a.1 < u.length from hi)]
      exact congrArg some (Bool.eq_iff_iff.mpr ((flag_iff _).trans (h a List.mem_cons_self)))
    · exact hm u hu (Nat.le_trans (le_max_right _ _) hl) a ha'

theorem decides {S : MapW} {Z Y : RealSet} {e : ℕ} {u : Word}
    (hS : Along S Z Y) (hlen : ∀ w, (S w).length = w.length)
    (hu : initial Z (extend S e u)) : e ∈ jump Y ↔ Win S e u := by
  constructor
  · rintro ⟨w,hw,hfit⟩
    obtain ⟨m,hm⟩ := enough w.2.2 hfit
    let n := max u.length m
    have h0 := initial_sub hu (extend_prefix S e u)
    obtain ⟨t,ht⟩ := initial_prefix h0 (show u.length ≤ n from le_max_left _ _)
    have ht' : u ++ t = chunk Z n := ht
    refine ⟨encode (t,w),?_⟩
    simp only [Hit,witness,encodek,Option.getD_some,ht']
    exact ⟨hw,hm _ (hS _ (chunk_ok _ _)) (by rw [hlen,chunk_len]; exact le_max_right _ _)⟩
  · intro h
    obtain ⟨k,hk,⟨he,hf⟩,_⟩ := pick_pos h
    simp [extend,hk,extW] at hu
    exact ⟨_,he,fun q hq => hS _ hu _ _ (hf q hq)⟩

abbrev State := Word × Word

noncomputable def advance (S : MapW) (r : ℕ → ℕ) (D : RealSet)
    (i : ℕ) (a : State) (b : Bool) : State :=
  (extend S (r i) a.1 ++ [flag (i ∈ D),b],a.2 ++ [flag (Win S (r i) a.1)])

noncomputable def scan (S : MapW) (r : ℕ → ℕ) (D : RealSet) (w : Word) (k : ℕ) : State :=
  Nat.rec ([false],[]) (fun i a => advance S r D i a (w.getD i false)) k

noncomputable def build (S : MapW) (r : ℕ → ℕ) (D : RealSet) (w : Word) : State :=
  scan S r D w w.length

variable (S : MapW) (r : ℕ → ℕ) (D : RealSet)

theorem scan_prefix {u v : Word} (h : u <+: v) {k : ℕ} (hk : k ≤ u.length) :
    scan S r D v k = scan S r D u k := by
  obtain ⟨w,rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih =>
    change advance S r D k (scan S r D (u ++ w) k) ((u ++ w).getD k false) =
      advance S r D k (scan S r D u k) (u.getD k false)
    rw [ih (Nat.le_of_succ_le hk),List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show k < u.length from hk),List.getD_eq_getElem?_getD]

theorem build_snoc (u : Word) (b : Bool) :
    build S r D (u ++ [b]) = advance S r D u.length (build S r D u) b := by
  unfold build
  rw [List.length_append,List.length_singleton]
  change advance S r D u.length (scan S r D (u ++ [b]) u.length)
    ((u ++ [b]).getD u.length false) = _
  rw [scan_prefix S r D (u := u) ⟨[b],rfl⟩ le_rfl]
  simp [List.getD_eq_getElem?_getD]

theorem build_lengths (u : Word) :
    u.length + 1 ≤ (build S r D u).1.length ∧ (build S r D u).2.length = u.length := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨le_rfl,rfl⟩
  | append_singleton u b ih =>
    rw [build_snoc]
    have ht := (extend_prefix S (r u.length) (build S r D u).1).length_le
    simp only [advance,List.length_append,List.length_cons,List.length_nil]
    omega

theorem build_prefix {u v : Word} (h : u <+: v) :
    (build S r D u).1 <+: (build S r D v).1 ∧ (build S r D u).2 <+: (build S r D v).2 := by
  obtain ⟨t,rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc,build_snoc]
    exact ⟨ih.1.trans ((extend_prefix _ _ _).trans ⟨_,rfl⟩), ih.2.trans ⟨_,rfl⟩⟩

theorem initial_append {Z : RealSet} {u : Word} (h : initial Z u) {b : Bool}
    (hb : u.length ∈ Z ↔ b = true) : initial Z (u ++ [b]) := by
  intro j c hc
  by_cases hj : j < u.length
  · rw [List.getElem?_append_left hj] at hc
    exact h j c hc
  · have hm : u.length ≤ j := Nat.le_of_not_lt hj
    rw [List.getElem?_append_right hm] at hc
    have h' : j = u.length := by
      by_contra hh
      rw [List.getElem?_eq_none (by simp only [List.length_singleton];omega)] at hc
      contradiction
    subst j
    simp at hc
    exact hc ▸ hb

theorem chunk_succ (Z : RealSet) (i : ℕ) :
    chunk Z (i+1) = chunk Z i ++ [flag (i ∈ Z)] := by
  simp [chunk,List.range_succ]

theorem read_step {Z Y V : RealSet}
    (hS : Along S Z Y) (hlen : ∀ w, (S w).length = w.length)
    (hZ : ∀ u, initial V u → initial Z (build S r D u).1) (k : ℕ) :
    r k ∈ jump Y ↔ Win S (r k) (build S r D (chunk V k)).1 := by
  apply decides hS hlen
  have hu := hZ _ (chunk_ok V (k+1))
  rw [chunk_succ,build_snoc,chunk_len] at hu
  exact initial_sub hu ⟨_,rfl⟩

theorem carry {Z Y V : RealSet}
    (hS : Along S Z Y) (hlen : ∀ w, (S w).length = w.length)
    (hZ : ∀ u, initial V u → initial Z (build S r D u).1) :
    Along (fun u => (build S r D u).2) V {i | r i ∈ jump Y} := by
  intro u hu
  change initial {i | r i ∈ jump Y} (build S r D u).2
  induction u using List.reverseRecOn with
  | nil => simp [initial,build,scan]
  | append_singleton u b ih =>
    have ht := initial_sub hu (show u <+: u ++ [b] from ⟨_,rfl⟩)
    rw [build_snoc]
    apply initial_append (ih ht)
    rw [(build_lengths S r D u).2]
    change r u.length ∈ jump Y ↔ flag (Win S (r u.length) (build S r D u).1) = true
    rw [flag_iff, read_step S r D hS hlen hZ,← initial_eq ht]

structure Expands (g : ℕ → MapW) : Prop where
  mono : ∀ n u v, u <+: v → g n u <+: g n v
  grows : ∀ n u, u.length + 1 ≤ (g n u).length

variable {g : ℕ → MapW}

def chain (g : ℕ → MapW) (n : ℕ) : ℕ → Word
  | 0 => []
  | k+1 => g n (chain g (n+1) k)

theorem Expands.size (h : Expands g) (n k : ℕ) : k ≤ (chain g n k).length := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact (Nat.succ_le_succ (ih (n+1))).trans (h.grows _ _)

theorem Expands.step (h : Expands g) (n k : ℕ) :
    chain g n k <+: chain g n (k+1) := by
  induction k generalizing n with
  | zero => exact List.nil_prefix
  | succ k ih => exact h.mono n _ _ (ih _)

theorem Expands.sub (h : Expands g) (n : ℕ) {k m : ℕ} (hk : k ≤ m) :
    chain g n k <+: chain g n m := by
  induction hk with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (h.step _ _)

def path (g : ℕ → MapW) (n : ℕ) : RealSet :=
  {k | (chain g n (k+1))[k]? = some true}

theorem Expands.valid (h : Expands g) (n k : ℕ) : initial (path g n) (chain g n k) := by
  intro j b hj
  let m := max k (j+1)
  have hh : j < (chain g n (j+1)).length := h.size n (j+1)
  have hx : j < (chain g n k).length := by
    by_contra! h'
    rw [List.getElem?_eq_none h'] at hj
    contradiction
  change (chain g n (j+1))[j]? = some true ↔ b = true
  rw [List.getElem?_eq_getElem hx] at hj
  rw [List.getElem?_eq_getElem hh,← Option.some.inj hj]
  have h1 := (h.sub n (show k ≤ m from le_max_left _ _)).getElem hx
  have h2 := (h.sub n (show j+1 ≤ m from le_max_right _ _)).getElem hh
  rw [h1,h2,Option.some.injEq]

theorem Expands.moves (h : Expands g) (n : ℕ) (u : Word) (hu : initial (path g (n+1)) u) :
    initial (path g n) (g n u) := by
  let v := chain g (n+1) u.length
  have hv : initial (path g (n+1)) v := h.valid _ _
  have hs : u <+: v := by
    rw [initial_eq hv]
    exact initial_prefix hu (h.size (n+1) u.length)
  exact initial_sub (h.valid n (u.length+1)) (h.mono _ _ _ hs)

abbrev Frame := RealSet × (Word → State)

def wordOf (p : ℕ) : Word := (decode p).getD []
def indexSet (n : ℕ) (F : Frame) : RealSet :=
  SumSet {k | k = n} (SumSet F.1 {p | encode (F.2 (wordOf p.unpair.1)) = p.unpair.2})

noncomputable def frames (r : ℕ → ℕ → ℕ) : ℕ → Frame
  | 0 => (∅,fun u => ([],u))
  | n+1 =>
    let F := frames r n
    let J := jump (indexSet n F)
    (J,build (fun u => (F.2 u).2) (r n) J)

noncomputable def dataAt (r : ℕ → ℕ → ℕ) (n : ℕ) := indexSet n (frames r n)
noncomputable def tree (r : ℕ → ℕ → ℕ) (n : ℕ) (u : Word) := ((frames r n).2 u).2
noncomputable def gate (r : ℕ → ℕ → ℕ) (n : ℕ) (u : Word) := ((frames r (n+1)).2 u).1

section Paths
variable (a : ℕ → ℕ → ℕ)

theorem gate_eq (n : ℕ) (u : Word) : gate a n u =
    (build (tree a n) (a n) (jump (dataAt a n)) u).1 := rfl

theorem tree_eq (n : ℕ) (u : Word) : tree a (n+1) u =
    (build (tree a n) (a n) (jump (dataAt a n)) u).2 := rfl

theorem gate_expands : Expands (gate a) :=
  ⟨fun _ _ _ h => (build_prefix _ _ _ h).1, fun _ u => (build_lengths _ _ _ u).1⟩

noncomputable def branch := path (gate a)
noncomputable def root := branch a 0

theorem tree_length (n : ℕ) (u : Word) : (tree a n u).length = u.length := by
  cases n with
  | zero => rfl
  | succ n => exact (build_lengths _ _ _ u).2

theorem branch_ok (n : ℕ) (u : Word) (hu : initial (branch a (n+1)) u) :
    initial (branch a n) (build (tree a n) (a n) (jump (dataAt a n)) u).1 :=
  (gate_expands a).moves n u hu

theorem truth (n : ℕ) : Along (tree a n) (branch a n) (Layers a (root a) n) := by
  induction n with
  | zero => exact fun _ hu => hu
  | succ n ih =>
    exact carry _ _ _ ih (tree_length a n) (branch_ok a n)

theorem positive (n k : ℕ) :
    k ∈ Layers a (root a) (n+1) ↔
      Win (tree a n) (a n k) (gate a n (chunk (branch a (n+1)) k)) :=
  read_step _ _ _ (truth a n) (tree_length a n) (branch_ok a n) k

noncomputable def pos (n k : ℕ) :=
  (extend (tree a n) (a n k) (gate a n (chunk (branch a (n+1)) k))).length

theorem written (n k : ℕ) :
    (pos a n k ∈ branch a n ↔ k ∈ jump (dataAt a n)) ∧
    (pos a n k + 1 ∈ branch a n ↔ k ∈ branch a (n+1)) := by
  have hu := branch_ok a n _ (chunk_ok _ (k+1))
  rw [chunk_succ,build_snoc,chunk_len] at hu
  let v := extend (tree a n) (a n k) (gate a n (chunk (branch a (n+1)) k))
  change initial (branch a n)
    (v ++ [flag (k ∈ jump (dataAt a n)),flag (k ∈ branch a (n+1))]) at hu
  constructor
  · refine (hu v.length (flag (k ∈ jump (dataAt a n))) ?_).trans (flag_iff _)
    simp
  · refine (hu (v.length+1) (flag (k ∈ branch a (n+1))) ?_).trans (flag_iff _)
    simp

theorem read_truth (n k : ℕ) :
    let u := chain (gate a) n (k+1)
    k ∈ Layers a (root a) n ↔ (tree a n u)[k]? = some true := by
  intro u
  have hl : k < (tree a n u).length := by
    rw [tree_length]; exact (gate_expands a).size _ _
  have hq := List.getElem?_eq_getElem hl
  rw [hq,Option.some.injEq]
  exact truth a n u ((gate_expands a).valid _ _) k _ hq
end Paths

theorem pr_witness : Primrec witness := Primrec.option_getD_default.comp .decode
theorem pr_wordOf : Primrec wordOf := Primrec.option_getD_default.comp .decode

theorem pr_fit : PrimrecRel PartialFit := by
  have h : PrimrecRel fun (q : ℕ × Bool) (u : Word) => u[q.1]? = some q.2 :=
    Primrec.eq.comp (Primrec.list_getElem?.comp .snd (Primrec.fst.comp .fst))
      (Primrec.option_some.comp (Primrec.snd.comp .fst))
  exact h.forall_mem_list.swap

theorem pr_extW : Primrec₂ extW :=
  Primrec.ite (Primrec.eq.comp .snd (.const 0)) .fst
    (Primrec.list_append.comp .fst (Primrec.fst.comp (pr_witness.comp (Primrec.pred.comp .snd))))

end Coding

section UniformOperations
variable {I α β : Type} [Primcodable α] [Primcodable β] {A B C : I → RealSet}

theorem Test.eval [Inhabited β] {P : I → β → Prop} (h : Test A P)
    {f : I → α → β} (hf : Total A f) : Test A fun i a => P i (f i a) :=
  hf.test (R := fun i _ x => P i x) (h.pre .snd)

theorem TRed.eval (h : TRed B A) {f : I → α → ℕ} (hf : Total A f) :
    Test A fun i a => f i a ∈ B i := Test.eval h hf

theorem TRed.left (A B : I → RealSet) : TRed A (fun i => SumSet (A i) (B i)) :=
  TRed.ofRed (Primrec₂.natPair.comp (.const 0) .id) (by simp [SumSet])

theorem TRed.right (A B : I → RealSet) : TRed B (fun i => SumSet (A i) (B i)) :=
  TRed.ofRed (Primrec₂.natPair.comp (.const 1) .id) (by simp [SumSet])

theorem TRed.join (h : TRed B A) (k : TRed C A) :
    TRed (fun i => SumSet (B i) (C i)) A := by
  have hn : Test A fun _ (p : ℕ) => p.unpair.1 = 0 :=
    Test.pr (Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 0))
  have hr := Primrec.snd.comp Primrec.unpair
  refine Test.congr ((hn.and (Test.pre h hr)).or (hn.not.and (Test.pre k hr))) ?_
  intro i p
  by_cases he : p.unpair.1 = 0 <;> simp [SumSet,he]

theorem TRed.boost (h : TRed B A) : TRed (fun i => jump (B i)) (fun i => jump (A i)) := by
  obtain ⟨f,hf,H⟩ := h.jumpMap
  exact TRed.ofRed hf H

theorem TRed.derive (h : TRed B A) {K : Type} (f : K → I) :
    TRed (fun k => B (f k)) (fun k => A (f k)) := by
  obtain ⟨⟨u,hu,U⟩,⟨v,hv,V⟩⟩ := h
  exact ⟨⟨u,hu,fun k => U (f k)⟩,⟨v,hv,fun k => V (f k)⟩⟩

theorem Total.bind [Inhabited α] [Inhabited β] {γ : Type} [Primcodable γ] [Inhabited γ]
    {f : I → α → β} {g : I → α → β → γ} (hf : Total A f)
    (hg : Total A fun i (p : α × β) => g i p.1 p.2) :
    Total A fun i a => g i a (f i a) :=
  hg.comp ((Total.pr Primrec.id).pair hf)

theorem Total.listRange {f : I → α → ℕ → β} [Inhabited α] [Inhabited β]
    (h : Total A fun i (p : α × ℕ) => f i p.1 p.2) :
    Total A fun i (p : α × ℕ) => (List.range p.2).map (f i p.1) := by
  apply Total.iter (f := fun i a n => (List.range n).map (f i a)) (t := fun i a n l => l ++ [f i a n])
  · exact Total.pr (Primrec.const [])
  · exact Total.map₂ (v := fun l a => l ++ [a]) Primrec.list_concat (Total.pr (Primrec.snd.comp .snd))
      (h.pre (Primrec.fst.pair (Primrec.fst.comp .snd)))
  · intro i a n
    simp [List.range_succ]

end UniformOperations

namespace Coding

section
variable {I α : Type} [Primcodable α] {A : I → RealSet}
variable {N : I → ℕ} {F : I → Frame}

theorem read_number (h : TRed (fun i => indexSet (N i) (F i)) A) :
    Total A fun i (_ : α) => N i := by
  have ht := (TRed.left _ _ |>.trans h)
  have hp := Test.pre ht (Primrec.snd (α := α))
  exact hp.1.congr fun i x => eq_comm

theorem read_payload (h : TRed (fun i => indexSet (N i) (F i)) A) :
    TRed (fun i => (F i).1) A :=
  (TRed.left _ _).trans ((TRed.right _ _).trans h)

theorem read_state (h : TRed (fun i => indexSet (N i) (F i)) A) :
    Total A fun i => (F i).2 := by
  have ht := (TRed.right _ _).trans ((TRed.right _ _).trans h)
  have hp := Test.pre ht (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst (α := Word)))
    (Primrec.encode.comp (Primrec.snd (β := State))))
  refine hp.1.congr ?_
  intro i p
  simp only [Set.mem_ofPred_eq,Nat.unpair_pair,wordOf,encodek,Option.getD_some,encode_injective.eq_iff]

theorem index_computable (hn : Total A fun i (_ : ℕ) => N i)
    (hp : TRed (fun i => (F i).1) A) (hs : Total A fun i => (F i).2) :
    TRed (fun i => indexSet (N i) (F i)) A := by
  have h : TRed (fun i => {k | k = N i}) A :=
    Total.rel (r := Eq) Primrec.eq (Total.pr Primrec.id) hn
  refine h.join (hp.join ?_)
  exact Total.rel (r := Eq) Primrec.eq
    (Total.map Primrec.encode (hs.pre (pr_wordOf.comp (Primrec.fst.comp .unpair))))
    (Total.pr (Primrec.snd.comp .unpair))

variable {S : I → MapW} {e : I → α → ℕ} {u : I → α → Word}

theorem hit_computable (hs : Total A S) (he : Total A e) (hu : Total A u)
    {k : I → α → ℕ} (hk : Total A k) :
    Test A fun i a => Hit (S i) (e i a) (u i a) (k i a) := by
  have hw := Total.map pr_witness hk
  have hc := Total.map Primrec.snd hw
  have hv := Total.map₂ Primrec.list_append hu (Total.map Primrec.fst hw)
  exact (Total.rel pr_emits he hc).and
    (Total.rel pr_fit (hs.comp hv) (Total.map Primrec.snd (Total.map Primrec.snd hc)))

theorem win_open (hs : Total A S) (he : Total A e) (hu : Total A u) :
    Semi A fun i a => Win (S i) (e i a) (u i a) :=
  Semi.ex (hit_computable hs (he.pre .fst) (hu.pre .fst) (Total.pr Primrec.snd)).1

theorem pick_computable (hs : Total A S) (he : Total A e) (hu : Total A u)
    (hw : Test A fun i a => Win (S i) (e i a) (u i a)) :
    Total A fun i a => pick (S i) (e i a) (u i a) := by
  let R := fun i (a : α) j => (¬ Win (S i) (e i a) (u i a)) ∨
    Hit (S i) (e i a) (u i a) j
  have hr : Test A fun i (p : α × ℕ) => R i p.1 p.2 :=
    (hw.not.pre .fst).or (hit_computable hs (he.pre .fst) (hu.pre .fst) (Total.pr Primrec.snd))
  have hy : Total A fun i a => (pick (S i) (e i a) (u i a)).pred := by
    refine Semi.search (R := R) hr.1 hr.2 ?_ ?_
    · intro i a
      by_cases h : Win (S i) (e i a) (u i a)
      · obtain ⟨k,hk,hh,_⟩ := pick_pos h
        exact Or.inr (by rw [hk]; exact hh)
      · exact Or.inl h
    · intro i a j hj
      by_cases h : Win (S i) (e i a) (u i a)
      · obtain ⟨k,hk,_,hl⟩ := pick_pos h
        rw [hk]
        exact Nat.le_of_not_gt fun hj' => hl _ hj' (hj.resolve_left (not_not.mpr h))
      · simp [pick_zero h]
  classical
  refine (Total.branch hw.1 hw.2 (Total.map Primrec.succ hy) (Total.pr (Primrec.const 0))).congr ?_
  intro i a
  split
  · rename_i h
    obtain ⟨k,hk,_⟩ := pick_pos h
    simp [hk]
  · rename_i h
    exact (pick_zero h).symm

theorem advance_total {r : I → ℕ → ℕ} {D : I → RealSet}
    (hs : Total A S) (hr : Total A r) (hD : TRed D A)
    (hw : Test A (fun i (p : ℕ × Word) => Win (S i) (r i p.1) p.2))
    {k : I → α → ℕ} {st : I → α → State} {b : I → α → Bool}
    (hk : Total A k) (ht : Total A st) (hb : Total A b) :
    Total A fun i a => advance (S i) (r i) (D i) (k i a) (st i a) (b i a) := by
  have hu := Total.map Primrec.fst ht
  have hp := hw.eval (hk.pair hu)
  have he := Total.map₂ pr_extW hu (pick_computable hs (hr.comp hk) hu hp)
  have hx := Total.map₂ Primrec.list_cons (hD.eval hk).bool
    (Total.map₂ Primrec.list_cons hb (Total.pr (Primrec.const [])))
  exact (Total.map₂ Primrec.list_append he hx).pair
    (Total.map₂ (v := fun l a => l ++ [a]) Primrec.list_concat (Total.map Primrec.snd ht) hp.bool)

theorem build_total {r : I → ℕ → ℕ} {D : I → RealSet}
    (hs : Total A S) (hr : Total A r) (hj : TRed (fun i => jump (A i)) D) :
    Total D fun i => build (S i) (r i) (D i) := by
  have hw := (win_open hs (hr.pre (Primrec.fst (β := Word))) (Total.pr Primrec.snd)).byJump.change hj
  have ha := (TRed.up A).trans hj
  have hh : Total D fun i (p : Word × ℕ) => scan (S i) (r i) (D i) p.1 p.2 := by
    refine Total.iter (f := fun i => scan (S i) (r i) (D i)) (t := fun i w n z =>
      advance (S i) (r i) (D i) n z (w.getD n false)) (Total.pr (Primrec.const ([false],[]))) ?_
        (fun _ _ _ => rfl)
    exact advance_total (hs.change ha) (hr.change ha) (TRed.refl _) hw
      (Total.pr (Primrec.fst.comp .snd)) (Total.pr (Primrec.snd.comp .snd))
      (Total.pr ((Primrec.list_getD false).comp .fst (Primrec.fst.comp .snd)))
  exact hh.pre (Primrec.id.pair Primrec.list_length)

end

variable {a : ℕ → ℕ → ℕ}

theorem data_num {α : Type} [Primcodable α] (a : ℕ → ℕ → ℕ) :
    Total (dataAt a) fun i (_ : α) => i :=
  read_number (N := id) (F := frames a) (TRed.refl _)

theorem data_state (a : ℕ → ℕ → ℕ) : Total (dataAt a) fun i => (frames a i).2 :=
  read_state (N := id) (F := frames a) (TRed.refl _)

theorem data_tree (a : ℕ → ℕ → ℕ) : Total (dataAt a) (tree a) :=
  Total.map Primrec.snd (data_state a)

theorem data_r (ha : Primrec₂ a) : Total (dataAt a) a :=
  Total.map₂ ha (data_num a) (Total.pr Primrec.id)

theorem data_raise (a : ℕ → ℕ → ℕ) :
    TRed (fun i => jump (dataAt a i)) (fun i => dataAt a (i+1)) :=
  read_payload (N := Nat.succ) (F := fun i => frames a (i+1)) (TRed.refl _)

theorem data_limit (ha : Primrec₂ a) :
    TRed (fun i => dataAt a (i+1)) (fun i => jump (dataAt a i)) := by
  refine index_computable (N := Nat.succ) (F := fun i => frames a (i+1)) ?_
    (TRed.refl _) (build_total (data_tree a) (data_r ha) (TRed.refl _))
  exact Total.map Primrec.succ ((data_num a).change (TRed.up _))

theorem data_zero (a : ℕ → ℕ → ℕ) : TuringLe (dataAt a 0) ∅ := by
  have hn : Total (fun _ : Unit => (∅ : RealSet)) fun _ (_ : ℕ) => 0 :=
    Total.pr (Primrec.const _)
  have hs : Total (fun _ : Unit => (∅ : RealSet)) (fun _ (u : Word) => (([],u) : State)) :=
    Total.pr ((Primrec.const []).pair .id)
  exact (index_computable (N := fun _ => 0) (F := fun _ => frames a 0)
    hn (TRed.refl _) hs).atIndex ()

theorem data_upper (ha : Primrec₂ a) : Red (rows (dataAt a)) (omegaJump ∅) :=
  (rows_bound (data_limit ha)).trans
    (mono_omega (arith_iff.mpr ⟨1,jump_turing (data_zero a)⟩))

theorem data_lower (a : ℕ → ℕ → ℕ) : ArithLe (omegaJump ∅) (rows (dataAt a)) := by
  have h : TuringLe ∅ (dataAt a 0) := by
    have hl : TRed (fun _ : Unit => (∅ : RealSet)) (fun _ => dataAt a 0) :=
      read_payload (N := fun _ => 0) (F := fun _ => frames a 0) (TRed.refl _)
    exact hl.atIndex ()
  exact arith_trans ⟨0,(mono_omega ⟨0,h⟩).turing⟩ (rows_above (data_raise a))

theorem pullState (a : ℕ → ℕ → ℕ) :
    Total (fun _ : Unit => rows (dataAt a)) fun _ (p : ℕ × Word) => (frames a p.1).2 p.2 := by
  have hp : Primrec fun x : (ℕ × Word) × State =>
      Nat.pair x.1.1 (Nat.pair 1 (Nat.pair 1 (Nat.pair (encode x.1.2) (encode x.2)))) :=
    Primrec₂.natPair.comp (Primrec.fst.comp .fst) (Primrec₂.natPair.comp (.const 1)
      (Primrec₂.natPair.comp (.const 1) (Primrec₂.natPair.comp
        (Primrec.encode.comp (Primrec.snd.comp .fst)) (Primrec.encode.comp .snd))))
  refine (Semi.ask hp).congr ?_
  rintro i ⟨⟨n,u⟩,s⟩
  simp [row,dataAt,indexSet,SumSet,wordOf,encode_injective.eq_iff]

def down (g : ℕ → MapW) (m k : ℕ) : Word :=
  Nat.rec [] (fun j u => g (m-(j+1)) u) k

theorem down_eq (g : ℕ → MapW) (n k : ℕ) :
    down g (n+k) k = chain g n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change g (n+(k+1)-(k+1)) (down g (n+(k+1)) k) = _
    rw [Nat.add_sub_cancel,show n+(k+1) = (n+1)+k by omega,ih]
    rfl

theorem pullChain (a : ℕ → ℕ → ℕ) :
    Total (fun _ : Unit => rows (dataAt a)) fun _ (p : ℕ × ℕ) => chain (gate a) p.1 p.2 := by
  have h : Total (fun _ : Unit => rows (dataAt a)) fun _ (p : ℕ × ℕ) => down (gate a) p.1 p.2 := by
    refine Total.iter (f := fun _ => down (gate a)) (t := fun _ m k u => gate a (m-(k+1)) u)
      (Total.pr (Primrec.const [])) ?_ (fun _ _ _ => rfl)
    exact Total.map Primrec.fst ((pullState a).pre
      ((Primrec.succ.comp (Primrec.nat_sub.comp .fst
        (Primrec.succ.comp (Primrec.fst.comp .snd)))).pair (Primrec.snd.comp .snd)))
  exact (h.pre ((Primrec.nat_add.comp .fst .snd).pair .snd)).congr fun _ p => down_eq _ _ _

theorem upper (ha : Primrec₂ a) : TuringLe (extension a (root a)) (omegaJump ∅) := by
  have hh := (pullChain a).pre ((Primrec.fst.comp .unpair).pair
    (Primrec.succ.comp (Primrec.snd.comp .unpair)))
  have hh' := Total.map Primrec.snd ((pullState a).comp
    ((Total.pr (Primrec.fst.comp .unpair)).pair hh))
  have he := Total.map₂ Primrec.list_getElem? hh' (Total.pr (Primrec.snd.comp .unpair))
  have ht := Total.rel Primrec.eq he (Total.pr (Primrec.const (some true)))
  have hv : TRed (fun _ : Unit => extension a (root a)) (fun _ => rows (dataAt a)) :=
    ht.congr fun _ p => (read_truth a p.unpair.1 p.unpair.2).symm
  exact turing_trans (hv.atIndex ()) (data_upper ha).turing

noncomputable def key (a : ℕ → ℕ → ℕ) (n : ℕ) :=
  SumSet (extension a (root a)) (SumSet (branch a n) (dataAt a n))

theorem key_data (a : ℕ → ℕ → ℕ) : TRed (dataAt a) (key a) :=
  (TRed.right _ _).trans (TRed.right _ _)

theorem key_branch (a : ℕ → ℕ → ℕ) : TRed (branch a) (key a) :=
  (TRed.left _ _).trans (TRed.right _ _)

theorem key_extension (a : ℕ → ℕ → ℕ) : TRed (fun _ => extension a (root a)) (key a) :=
  TRed.left _ _

theorem key_next (a : ℕ → ℕ → ℕ) :
    Test (key a) fun i k => k ∈ Layers a (root a) (i+1) := by
  have hn : Total (key a) fun i (_ : ℕ) => i := (data_num a).change (key_data a)
  have ht := Total.map₂ Primrec₂.natPair (Total.map Primrec.succ hn) (Total.pr Primrec.id)
  exact ((key_extension a).eval ht).congr fun _ _ => row _ _ _

def CorrectPick (S : MapW) (e : ℕ) (u : Word) (p : Prop) (k : ℕ) :=
  (¬ p ∧ k = 0) ∨ (p ∧ k ≠ 0 ∧ Hit S e u k.pred ∧ ∀ j ∈ List.range k.pred, ¬ Hit S e u j)

theorem correct_pick {S : MapW} {e : ℕ} {u : Word} {p : Prop} (hp : p ↔ Win S e u) (k : ℕ) :
    CorrectPick S e u p k ↔ pick S e u = k := by
  simp only [CorrectPick,hp,List.mem_range]
  by_cases h : Win S e u
  · obtain ⟨j,hj,hw,hl⟩ := pick_pos h
    rw [hj]
    simp only [h,not_true,false_and,false_or,true_and]
    cases k with
    | zero => simp
    | succ k =>
      simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,true_and,Nat.pred_succ,Nat.succ.injEq]
      constructor
      · rintro ⟨hk,hm⟩
        exact Nat.le_antisymm (Nat.le_of_not_gt fun h' => hl k h' hk)
          (Nat.le_of_not_gt fun h' => hm j h' hw)
      · rintro rfl
        exact ⟨hw,hl⟩
  · simp [pick_zero h,h,eq_comm]

theorem semi_pick (ha : Primrec₂ a) :
    Semi (key a) fun i (p : (ℕ × Word) × ℕ) =>
      CorrectPick (tree a i) (a i p.1.1) p.1.2 (p.1.1 ∈ Layers a (root a) (i+1)) p.2 := by
  let T := (ℕ × Word) × ℕ
  have hk : Primrec fun p : T => p.1.1 := Primrec.fst.comp .fst
  have hu : Primrec fun p : T => p.1.2 := Primrec.snd.comp .fst
  have hn : Primrec fun p : T => p.2.pred := Primrec.pred.comp .snd
  have hs := (data_tree a).change (key_data a)
  have hr := ((data_r ha).change (key_data a)).pre hk
  have hp := (key_next a).pre hk
  have hz := Primrec.eq.comp (Primrec.snd (α := ℕ × Word)) (.const (0 : ℕ))
  have ht := hit_computable hs hr (Total.pr hu) (Total.pr hn)
  have hall : Semi (key a) fun i (p : T) => ∀ j ∈ List.range p.2.pred,
      ¬ Hit (tree a i) (a i p.1.1) p.1.2 j :=
    Semi.all (Primrec.list_range.comp hn)
      (hit_computable hs (hr.pre .fst) (Total.pr (hu.comp .fst)) (Total.pr Primrec.snd)).2
  exact (hp.2.and (Semi.pr hz)).or (hp.1.and ((Semi.pr hz.not).and (ht.1.and hall)))

noncomputable def before (a : ℕ → ℕ → ℕ) (i k : ℕ) :=
  gate a i (chunk (branch a (i+1)) k)

noncomputable def paste (Z : RealSet) (v : Word) :=
  v ++ [flag (v.length ∈ Z), flag (v.length+1 ∈ Z)]

theorem before_step (a : ℕ → ℕ → ℕ) (i k : ℕ) :
    before a i (k+1) = paste (branch a i) (extend (tree a i) (a i k) (before a i k)) := by
  have hw := written a i k
  unfold before
  rw [chunk_succ,gate_eq,build_snoc,chunk_len]
  unfold paste
  rw [show (extend (tree a i) (a i k) (gate a i (chunk (branch a (i+1)) k))).length =
    pos a i k from rfl,propext hw.1,propext hw.2]
  rfl

theorem paste_total (a : ℕ → ℕ → ℕ) : Total (key a) fun i => paste (branch a i) := by
  have hb := key_branch a
  have hl := Total.pr (A := key a) (Primrec.list_length (α := Bool))
  unfold paste
  exact Total.map₂ Primrec.list_append (Total.pr Primrec.id)
    (Total.map₂ Primrec.list_cons (hb.eval hl).bool
      (Total.map₂ Primrec.list_cons (hb.eval (Total.map Primrec.succ hl)).bool
        (Total.pr (Primrec.const []))))

theorem before_total (ha : Primrec₂ a) : Total (key a) (before a) := by
  let R := fun i (_ : Unit) k u v => ∃ j,
    CorrectPick (tree a i) (a i k) u (k ∈ Layers a (root a) (i+1)) j ∧
      paste (branch a i) (extW u j) = v
  have h : Semi (key a) fun i (p : (Unit × ℕ × Word) × Word) =>
      R i p.1.1 p.1.2.1 p.1.2.2 p.2 := by
    refine Semi.exists' (R := fun i (p : (Unit × ℕ × Word) × Word) j =>
      CorrectPick (tree a i) (a i p.1.2.1) p.1.2.2 (p.1.2.1 ∈ Layers a (root a) (i+1)) j ∧
        paste (branch a i) (extW p.1.2.2 j) = p.2) ?_
    have h0 : Primrec fun p : ((Unit × ℕ × Word) × Word) × ℕ => p.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp .fst)
    exact ((semi_pick ha).comp (h0.pair .snd)).and (Semi.comp (paste_total a)
      ((pr_extW.comp (Primrec.snd.comp h0) .snd).pair (Primrec.snd.comp .fst)))
  have he (i : ℕ) (x : Unit) (k : ℕ) (v : Word) :
      R i x k (before a i k) v ↔ before a i (k+1) = v := by
    simp only [R, before,correct_pick (positive a i k),exists_eq_left']
    exact (congrArg (· = v) (before_step a i k).symm).to_iff
  have ht := Total.iterRel (f := fun i (_ : Unit) => before a i) (t := R)
    (Total.pr (Primrec.const [false])) h he
  exact ht.pre ((Primrec.const ()).pair .id)

theorem pos_total (ha : Primrec₂ a) : Total (key a) (pos a) := by
  have hs := (data_tree a).change (key_data a)
  have hr := (data_r ha).change (key_data a)
  have hw : Test (key a) fun i k => Win (tree a i) (a i k) (before a i k) :=
    (key_next a).congr (positive a)
  have hu := before_total ha
  exact Total.map Primrec.list_length (Total.map₂ pr_extW hu (pick_computable hs hr hu hw))

theorem key_step (ha : Primrec₂ a) :
    TRed (fun i => key a (i+1)) (key a) := by
  have hp := pos_total ha
  have hb := key_branch a
  have hD : TRed (fun i => jump (dataAt a i)) (key a) :=
    (hb.eval hp).congr fun i k => (written a i k).1
  have hV : TRed (fun i => branch a (i+1)) (key a) :=
    (hb.eval (Total.map Primrec.succ hp)).congr fun i k => (written a i k).2
  exact (key_extension a).join (hV.join ((data_limit ha).trans hD))

theorem key_zero (a : ℕ → ℕ → ℕ) : TuringLe (key a 0) (extension a (root a)) := by
  have h : TuringLe ∅ (extension a (root a)) := by
    have hn : Test (fun _ : Unit => extension a (root a)) fun _ (_ : ℕ) => False :=
      Test.pr ((Primrec.eq.comp (.const (0 : ℕ)) (.const 1)).of_eq (by simp))
    exact TRed.atIndex (B := fun _ : Unit => extension a (root a)) (A := fun _ => ∅) hn ()
  exact turing_join (turing_refl _) (turing_join (base_extension a _).turing
    (turing_trans (data_zero a) h))

theorem lower (ha : Primrec₂ a) : ArithLe (omegaJump ∅) (extension a (root a)) := by
  have h : Red (rows (dataAt a)) (rows (key a)) := by
    have hr := Primrec.snd.comp Primrec.unpair
    refine ⟨_,Primrec₂.natPair.comp (Primrec.fst.comp .unpair)
      (Primrec₂.natPair.comp (.const 1) (Primrec₂.natPair.comp (.const 1) hr)),?_⟩
    intro p
    rw [row]
    simp [key,SumSet,rows]
  exact arith_trans (data_lower a)
    (arith_iff.mpr ⟨1, (h.trans (rows_flat (key_step ha))).trans (jump_turing (key_zero a))⟩)

theorem completion (ha : Primrec₂ a) :
    ArithEquiv (omegaJump ∅) (extension a (root a)) :=
  ⟨lower ha,0,upper ha⟩

end Coding

-- 单层构造。把枚举集合分列，优先保护较早查询的最小证书。
-- 外部指令只出现有限次。最后一次指令固定的初段在后续解码时单独处理。
namespace Thick

def subrow (x : ℕ) := x.unpair.1

def Agree (U V : RealSet) (w : ℕ) := ∀ x ≤ w, (x ∈ U ↔ x ∈ V)

theorem Agree.smaller {U V : RealSet} {w v : ℕ} (h : Agree U V w) (hv : v ≤ w) :
    Agree U V v := fun x hx => h x (hx.trans hv)

def trial (w : ℕ) : Cert := (decode w.unpair.1).getD default

def Live (P U : RealSet) (q w : ℕ) :=
  Emits q (trial w) ∧ (∀ b ∈ (trial w).2.2, b.1.unpair.2 ≤ w) ∧
    Fits (SumSet P U) (trial w).2.2

def Least (P U : RealSet) (q w : ℕ) :=
  Live P U q w ∧ ∀ v < w, ¬ Live P U q v

theorem same_live {P U V : RealSet} {q w : ℕ} (h : Agree U V w) :
    Live P U q w ↔ Live P V q w := by
  unfold Live
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hb
  unfold Fits
  refine forall_congr' fun b => forall_congr' fun he => ?_
  have hc := h _ (hb b he)
  by_cases hh : b.1.unpair.1 = 0 <;> simp [SumSet,hh,hc]

theorem same_least {P U V : RealSet} {q w : ℕ} (h : Agree U V w) :
    Least P U q w ↔ Least P V q w := by
  unfold Least
  refine and_congr (same_live h) (forall_congr' fun v => forall_congr' fun hv => ?_)
  exact not_congr (same_live (h.smaller (Nat.le_of_lt hv)))

theorem unique_least {P U : RealSet} {q w v : ℕ} (h : Least P U q w) (k : Least P U q v) :
    w = v := by
  rcases lt_trichotomy w v with hn | hn | hn
  · exact (k.2 _ hn h.1).elim
  · exact hn
  · exact (h.2 _ hn k.1).elim

theorem live_iff {P U : RealSet} {q : ℕ} :
    q ∈ jump (SumSet P U) ↔ ∃ w, Live P U q w := by
  constructor
  · rintro ⟨c,hc,hf⟩
    have hm (l : Trace) : ∃ n, ∀ b ∈ l, b.1.unpair.2 ≤ n := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons b l ih =>
        obtain ⟨n,hn⟩ := ih
        exact ⟨max b.1.unpair.2 n, fun a ha => (List.mem_cons.mp ha).elim
          (fun h => h.symm ▸ le_max_left _ _) (fun h => (hn a h).trans (le_max_right _ _))⟩
    obtain ⟨n,hn⟩ := hm c.2.2
    refine ⟨Nat.pair (encode c) n,?_⟩
    simp only [Live,trial,Nat.unpair_pair,encodek,Option.getD_some]
    exact ⟨hc,fun b hb => (hn b hb).trans (Nat.right_le_pair _ _),hf⟩
  · rintro ⟨w,he,_,hf⟩
    exact ⟨_,he,hf⟩

theorem least_iff {P U : RealSet} {q : ℕ} :
    q ∈ jump (SumSet P U) ↔ ∃ w, Least P U q w := by
  classical
  rw [live_iff]
  constructor
  · intro h
    exact ⟨Nat.find h,Nat.find_spec h,fun _ h' => Nat.find_min h h'⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,hw.1⟩

def Protect (P U : RealSet) (c m x : ℕ) :=
  ∃ q < m, ∃ w < c, Least P U q w ∧ x ≤ w

def Lower (U V : RealSet) (i w : ℕ) :=
  ∀ x ≤ w, subrow x < i → (x ∈ U ↔ x ∈ V)

def Match (U V : RealSet) (m : ℕ) := ∀ x < m, (x ∈ U ↔ x ∈ V)

structure Run (P B U : RealSet) (M : ℕ → ℕ) (A : ℕ → RealSet) (c : ℕ → ℕ) (T : ℕ) : Prop where
  grows : ∀ s t, s ≤ t → A s ⊆ A t
  final : ∀ x, x ∈ U ↔ ∃ s, x ∈ A s
  cut : ∀ s x, x ∈ A (s+1) → x ∉ A s → c (s+1) ≤ x
  sharp : ∀ s ≥ T, ∀ w, w < c s → (∀ x ≤ w, x ∈ A (s+1) → x ∈ A s) → w < c (s+1)
  tends : ∀ w, ∃ s, ∀ t ≥ s, w < c t
  stable : ∀ s ≥ T, ∀ x, x ∈ A (s+1) → x ∉ A s →
    ¬ Protect P (A s) (c s) (M (subrow x)) x
  enters : ∀ x ∈ B, T ≤ x → ∃ s, ∀ t ≥ s, ¬ Protect P (A t) (c t) (M (subrow x)) x → x ∈ A (t+1)
  locked : ∀ s ≥ T, ∀ x < T, x ∈ U → x ∈ A s
  sound : ∀ x ≥ T, x ∈ U → x ∈ B
  schedule : Monotone M

variable {P B U : RealSet} {M : ℕ → ℕ} {A : ℕ → RealSet} {c : ℕ → ℕ} {T : ℕ}

theorem bounded_time {p : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ i < n, ∃ s, ∀ t ≥ s, p i t) :
    ∃ s, ∀ t ≥ s, ∀ i < n, p i t := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨u,hu⟩ := h n (Nat.lt_succ_self _)
    refine ⟨max s u,fun t ht i hi => ?_⟩
    obtain hi' | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact hs t ((le_max_left _ _).trans ht) i hi'
    · exact hu t ((le_max_right _ _).trans ht)

theorem Run.sub (h : Run P B U M A c T) (t : ℕ) : A t ⊆ U :=
  fun x hx => (h.final x).mpr ⟨_,hx⟩

theorem Run.settles (h : Run P B U M A c T) (w : ℕ) :
    ∃ s, ∀ t ≥ s, Agree (A t) U w := by
  have hx (x : ℕ) : ∃ s, ∀ t ≥ s, x ∈ A t ↔ x ∈ U := by
    by_cases hu : x ∈ U
    · obtain ⟨s,hs⟩ := (h.final x).mp hu
      exact ⟨s,fun t ht => ⟨fun _ => hu,fun _ => h.grows s t ht hs⟩⟩
    · exact ⟨0,fun t _ => ⟨fun h' => h.sub t h',fun h' => (hu h').elim⟩⟩
  obtain ⟨s,hs⟩ := bounded_time (p := fun x t => x ∈ A t ↔ x ∈ U) (w+1) (fun x _ => hx x)
  exact ⟨s,fun t ht x hl => hs t ht x (Nat.lt_succ_of_le hl)⟩

theorem Run.true_times (h : Run P B U M A c T) (s : ℕ) :
    ∃ t ≥ s, ∀ x < c t, (x ∈ A t ↔ x ∈ U) := by
  classical
  let p := fun n => ∃ t ≥ s, c t = n
  have he : ∃ n, p n := ⟨c s,s,le_rfl,rfl⟩
  obtain ⟨t,ht,hm⟩ := Nat.find_spec he
  refine ⟨t,ht,fun x hx => ⟨fun hx' => h.sub t hx',fun hu => ?_⟩⟩
  have ha (k : ℕ) (hk : t ≤ k) (h' : x ∈ A k) : x ∈ A t := by
    induction hk with
    | refl => exact h'
    | @step n hn ih =>
      apply ih
      by_contra hnot
      have hle := h.cut n x h' hnot
      have hl : Nat.find he ≤ c (n+1) := Nat.find_min' he ⟨n+1,ht.trans (Nat.le.step hn),rfl⟩
      omega
  obtain ⟨k,hk⟩ := (h.final _).mp hu
  exact ha (max t k) (le_max_left _ _) (h.grows k _ (le_max_right _ _) hk)

theorem Run.keep (h : Run P B U M A c T) {i s q w : ℕ}
    (ht : T ≤ s) (hq : q < M i) (hw : w < c s)
    (hl : Least P (A s) q w) (hd : Lower (A s) U i w) :
    ∀ t ≥ s, w < c t ∧ Agree (A s) (A t) w := by
  intro t hst
  induction hst with
  | refl => exact ⟨hw,fun _ _ => Iff.rfl⟩
  | @step t hst ih =>
    have hold : Least P (A t) q w := (same_least ih.2).mp hl
    have hr (x : ℕ) (hx : x ≤ w) : x ∈ A (t+1) → x ∈ A t := by
      intro hn
      by_cases hxi : subrow x < i
      · exact (ih.2 x hx).mp ((hd x hx hxi).mpr (h.sub _ hn))
      by_contra hbad
      exact h.stable t (ht.trans hst) _ hn hbad
        ⟨q,hq.trans_le (h.schedule (Nat.le_of_not_lt hxi)),w,ih.1,hold,hx⟩
    constructor
    · exact h.sharp t (ht.trans hst) w ih.1 hr
    · exact fun x hx => (ih.2 x hx).trans ⟨fun he => h.grows t _ (Nat.le_succ t) he,hr x hx⟩

def Secure (P U V : RealSet) (i b q : ℕ) :=
  ∃ w < b, Least P V q w ∧ Lower V U i w

def Ready (P U V : RealSet) (i b m : ℕ) :=
  ∀ q < m, q ∈ jump (SumSet P U) → Secure P U V i b q

theorem Run.secure (h : Run P B U M A c T) {i s q : ℕ}
    (ht : T ≤ s) (hq : q < M i) (he : Secure P U (A s) i (c s) q) :
    ∃ w < c s, Least P (A s) q w ∧ Least P U q w ∧ Agree (A s) U w := by
  obtain ⟨w,hw,hl,hd⟩ := he
  obtain ⟨t,hh⟩ := h.settles w
  have h1 := (h.keep ht hq hw hl hd (max s t) (le_max_left _ _)).2
  have h2 := hh (max s t) (le_max_right _ _)
  have hag : Agree (A s) U w := fun x hx => (h1 x hx).trans (h2 x hx)
  exact ⟨w,hw,hl,(same_least hag).mp hl,hag⟩

theorem Run.eventually (h : Run P B U M A c T) {q w : ℕ} (hl : Least P U q w) :
    ∃ s, ∀ t ≥ s, w < c t ∧ Least P (A t) q w ∧ Agree (A t) U w := by
  obtain ⟨s,hs⟩ := h.settles w
  obtain ⟨t,ht⟩ := h.tends w
  refine ⟨max s t,fun u hu => ?_⟩
  have ha := hs u ((le_max_left _ _).trans hu)
  exact ⟨ht u ((le_max_right _ _).trans hu),(same_least ha).mpr hl,ha⟩

theorem Run.test_jump (h : Run P B U M A c T) {i q : ℕ} (hq : q < M i) :
    q ∈ jump (SumSet P U) ↔ ∃ s ≥ T, Secure P U (A s) i (c s) q := by
  constructor
  · intro he
    obtain ⟨w,hw⟩ := least_iff.mp he
    obtain ⟨s,hs⟩ := h.eventually hw
    obtain ⟨hl,he',ha⟩ := hs (max s T) (le_max_left _ _)
    exact ⟨_,le_max_right _ _,w,hl,he',fun x hx _ => ha x hx⟩
  · rintro ⟨s,ht,h'⟩
    obtain ⟨w,_,_,hl,_⟩ := h.secure ht hq h'
    exact least_iff.mpr ⟨_,hl⟩

theorem Run.ready (h : Run P B U M A c T) (i : ℕ) :
    ∃ s ≥ T, Ready P U (A s) i (c s) (M i) := by
  have aux (q : ℕ) (_ : q < M i) :
      ∃ s, ∀ t ≥ s, q ∈ jump (SumSet P U) → Secure P U (A t) i (c t) q := by
    by_cases he : q ∈ jump (SumSet P U)
    · obtain ⟨w,hw⟩ := least_iff.mp he
      obtain ⟨s,hs⟩ := h.eventually hw
      refine ⟨s,fun t ht _ => ?_⟩
      obtain ⟨hl,hl',ha⟩ := hs t ht
      exact ⟨w,hl,hl',fun x hx _ => ha x hx⟩
    · exact ⟨0,fun _ _ h' => (he h').elim⟩
  obtain ⟨s,hs⟩ := bounded_time _ aux
  exact ⟨max s T,le_max_right _ _,hs _ (le_max_left _ _)⟩

def Block (P U : RealSet) (m x : ℕ) :=
  ∃ q < m, ∃ w, Least P U q w ∧ x ≤ w

theorem Run.thick (h : Run P B U M A c T) (x : ℕ) (hx : x ∈ B) (htx : T ≤ x)
    (hn : ¬ Block P U (M (subrow x)) x) : x ∈ U := by
  obtain ⟨s,hs⟩ := h.enters _ hx htx
  obtain ⟨t,ht,hr⟩ := h.true_times s
  refine h.sub (t+1) (hs t ht ?_)
  rintro ⟨q,hq,w,hw,hl,hxw⟩
  have ha : Agree (A t) U w := fun z hz => hr z (Nat.lt_of_le_of_lt hz hw)
  exact hn ⟨q,hq,w,(same_least ha).mp hl,hxw⟩

theorem Run.row (h : Run P B U M A c T) {s i : ℕ} (ht : T ≤ s)
    (hr : Ready P U (A s) i (c s) (M i)) (x : ℕ) (hi : subrow x = i) :
    x ∈ U ↔ x ∈ A s ∨ (T ≤ x ∧ ¬ Block P U (M i) x ∧ x ∈ B) := by
  constructor
  · intro hx
    by_cases ha : x ∈ A s
    · exact .inl ha
    right
    have hlt := Nat.le_of_not_gt fun he => ha (h.locked _ ht x he hx)
    refine ⟨hlt,?_,h.sound x hlt hx⟩
    rintro ⟨q,hq,w,hw,hxw⟩
    obtain ⟨v,_,_,hv,he⟩ := h.secure ht hq (hr q hq (least_iff.mpr ⟨_,hw⟩))
    rw [unique_least hw hv] at hxw
    exact ha ((he x hxw).mpr hx)
  · rintro (ha|⟨hxT,hb,hx⟩)
    · exact h.sub _ ha
    · exact h.thick x hx hxT (by rw [hi];exact hb)

theorem Run.block_at (h : Run P B U M A c T) {s i : ℕ} (ht : T ≤ s)
    (hr : Ready P U (A s) i (c s) (M i)) (x : ℕ) :
    Block P U (M i) x ↔
      ∃ q < M i, q ∈ jump (SumSet P U) ∧ ∃ w < c s, Least P (A s) q w ∧ x ≤ w := by
  constructor
  · rintro ⟨q,hq,w,hw,hx⟩
    have hj := least_iff.mpr ⟨w,hw⟩
    obtain ⟨v,hv,ha,hb,_⟩ := h.secure ht hq (hr _ hq hj)
    exact ⟨q,hq,hj,v,hv,ha,(unique_least hw hb) ▸ hx⟩
  · rintro ⟨q,hq,hj,w,_,hw,hx⟩
    obtain ⟨v,_,ha,hb,_⟩ := h.secure ht hq (hr _ hq hj)
    exact ⟨q,hq,v,hb,(unique_least hw ha) ▸ hx⟩

theorem Run.tail (h : Run P B U M A c T) {s i : ℕ} (ht : T ≤ s)
    (hr : Ready P U (A s) i (c s) (M i)) {x : ℕ} (hi : subrow x = i)
    (hx : max T (c s) ≤ x) : x ∈ U ↔ x ∈ B := by
  constructor
  · exact h.sound x ((le_max_left _ _).trans hx)
  · intro he
    apply h.thick x he ((le_max_left _ _).trans hx)
    rw [hi,h.block_at ht hr]
    rintro ⟨_,_,_,w,hw,_,hx'⟩
    omega

end Thick

section FiniteOperations

variable {I α β : Type} [Primcodable α] [Primcodable β] {A : I → RealSet}

theorem Test.imp {P Q : I → α → Prop} (hp : Test A P) (hq : Test A Q) :
    Test A fun i a => P i a → Q i a :=
  (hp.not.or hq).congr fun _ _ => imp_iff_not_or.symm

theorem Test.all {R : I → α → β → Prop} {l : α → List β}
    (hl : Primrec l) (hr : Test A fun i (p : α × β) => R i p.1 p.2) [Inhabited β] :
    Test A fun i x => ∀ b ∈ l x, R i x b := by
  have hm : PrimrecPred fun p : α × β => p.2 ∈ l p.1 := by
    have hh : PrimrecRel fun (b : β) (p : α × β) => b = p.2 :=
      Primrec.eq.comp .fst (Primrec.snd.comp .snd)
    exact (hh.exists_mem_list.comp (hl.comp .fst) .id).of_eq (by simp)
  refine ⟨Semi.all hl hr.1,?_⟩
  exact (Semi.ex ((Semi.pr hm).and hr.2)).congr (by simp)

theorem Test.allN {R : I → α → ℕ → Prop} {n : α → ℕ}
    (hn : Primrec n) (hr : Test A fun i (p : α × ℕ) => R i p.1 p.2) :
    Test A fun i x => ∀ b < n x, R i x b :=
  (Test.all (R := R) (Primrec.list_range.comp hn) hr).congr (by simp)

theorem Test.someN {R : I → α → ℕ → Prop} {n : α → ℕ}
    (hn : Primrec n) (hr : Test A fun i (p : α × ℕ) => R i p.1 p.2) :
    Test A fun i x => ∃ b < n x, R i x b :=
  (Test.allN (R := fun i a b => ¬ R i a b) hn hr.not).not.congr (by simp)

theorem Test.allBound {R : I → α → ℕ → Prop} {n : I → α → ℕ}
    (hn : Total A n) (hr : Test A fun i (p : α × ℕ) => R i p.1 p.2) :
    Test A fun i x => ∀ b < n i x, R i x b :=
  hn.test (R := fun i x m => ∀ b < m, R i x b)
    (Test.allN (R := fun i p b => R i p.1 b) .snd
      (hr.pre ((Primrec.fst.comp .fst).pair .snd)))

theorem Test.someBound {R : I → α → ℕ → Prop} {n : I → α → ℕ}
    (hn : Total A n) (hr : Test A fun i (p : α × ℕ) => R i p.1 p.2) :
    Test A fun i x => ∃ b < n i x, R i x b :=
  (Test.allBound (R := fun i a b => ¬ R i a b) hn hr.not).not.congr (by simp)

theorem pr_member : PrimrecRel (fun (x : α) (l : List α) => x ∈ l) := by
  have hh : PrimrecRel fun (x y : α) => x = y := Primrec.eq
  exact hh.exists_mem_list.swap.of_eq (by simp)

noncomputable def selectList (n : ℕ) (p : ℕ → Prop) : List ℕ := by
  classical exact (List.range n).filter fun j => decide (p j)

@[simp] theorem in_selectList {n : ℕ} {p : ℕ → Prop} {x : ℕ} :
    x ∈ selectList n p ↔ x < n ∧ p x := by simp [selectList]

theorem Test.select [Inhabited α] {R : I → α → ℕ → Prop} {n : I → α → ℕ}
    (hn : Total A n) (hr : Test A fun i (p : α × ℕ) => R i p.1 p.2) :
    Total A fun i x => selectList (n i x) (R i x) := by
  classical
  let f := fun i a k => selectList k (R i a)
  have ht : Total A fun i (p : α × ℕ) => f i p.1 p.2 := by
    refine Total.iter (f := f) (t := fun i a k l => if R i a k then l ++ [k] else l)
      (Total.pr (Primrec.const [])) ?_ ?_
    · have hp := hr.pre (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd (β := ℕ × List ℕ))))
      exact Total.branch hp.1 hp.2 (Total.pr
        (Primrec.list_concat.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)))
          (Total.pr (Primrec.snd.comp .snd))
    · intro i a k
      by_cases he : R i a k <;> simp [f,selectList,List.range_succ,he]
  exact ht.comp ((Total.pr Primrec.id).pair hn)

end FiniteOperations

namespace Thick

abbrev Info := List ℕ × ℕ × ℕ
abbrev Advice := ℕ → Option (List ℕ)

def stored (z : Info) : RealSet := {x | x ∈ z.1}

noncomputable def addSet (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (s : ℕ) (z : Info) :=
  selectList (s+1) fun x => x ∉ z.1 ∧ z.2.2 ≤ x ∧ b s x ∧
    ¬ Protect P (stored z) z.2.1 (M (subrow x)) x

def firstCut (s : ℕ) (l : List ℕ) := l.foldl min (s+1)

theorem firstCut_le (s : ℕ) (l : List ℕ) : firstCut s l ≤ s+1 := by
  have hh (xs : List ℕ) (k : ℕ) : xs.foldl min k ≤ k := by
    induction xs generalizing k with
    | nil => exact le_rfl
    | cons x xs ih => exact (ih _).trans (min_le_left _ _)
  exact hh l _

theorem firstCut_mem (s : ℕ) (l : List ℕ) {x : ℕ} (hx : x ∈ l) : firstCut s l ≤ x := by
  have hh (xs : List ℕ) (k : ℕ) : xs.foldl min k ≤ k ∧ ∀ y ∈ xs, xs.foldl min k ≤ y := by
    induction xs generalizing k with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨hl,hr⟩ := ih (min k y)
      refine ⟨hl.trans (min_le_left _ _),fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl|h
      · exact hl.trans (min_le_right _ _)
      · exact hr _ h
  exact (hh l _).2 _ hx

theorem firstCut_gt {s w : ℕ} {l : List ℕ} (hw : w ≤ s) (hl : ∀ x ∈ l, w < x) :
    w < firstCut s l := by
  have hh (xs : List ℕ) (h : ∀ x ∈ xs, w < x) (k : ℕ) (hk : w < k) : w < xs.foldl min k := by
    induction xs generalizing k with
    | nil => exact hk
    | cons x xs ih =>
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
        (lt_min hk (h _ List.mem_cons_self))
  exact hh l hl _ (Nat.lt_succ_of_le hw)

noncomputable def evolve (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop)
    (d : Advice) (s : ℕ) (z : Info) : Info :=
  match d s with
  | some l => (l ++ z.1,0,s+1)
  | none =>
    let l := addSet P M b s z
    (l ++ z.1,firstCut s l,z.2.2)

noncomputable def steps (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (d : Advice) : ℕ → Info :=
  Nat.rec ([],0,0) (evolve P M b d)

noncomputable def output (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (d : Advice) : RealSet :=
  {x | ∃ s, x ∈ stored (steps P M b d s)}

structure Ends (d : Advice) (T : ℕ) : Prop where
  after : ∀ s ≥ T, d s = none
  last : T = 0 ∨ ∃ k l, T = k+1 ∧ d k = some l
  small : ∀ s l, d s = some l → ∀ x ∈ l, x ≤ s

structure Approximates (b : ℕ → ℕ → Prop) (B : RealSet) : Prop where
  sound : ∀ s x, b s x → x ∈ B
  complete : ∀ x ∈ B, ∃ s, ∀ t ≥ s, b t x

variable {P B U : RealSet} {M : ℕ → ℕ} {b : ℕ → ℕ → Prop} {d : Advice} {T : ℕ}

theorem steps_next (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (d : Advice) (s : ℕ) :
    steps P M b d (s+1) = evolve P M b d s (steps P M b d s) := rfl

theorem steps_regular (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) {s : ℕ} (h : d s = none) :
    let z := steps P M b d s
    steps P M b d (s+1) = (addSet P M b s z ++ z.1,firstCut s (addSet P M b s z),z.2.2) := by
  simp [steps_next,evolve,h]

theorem steps_reset (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop)
    {s : ℕ} {l : List ℕ} (h : d s = some l) :
    steps P M b d (s+1) = (l ++ (steps P M b d s).1,0,s+1) := by
  simp [steps_next,evolve,h]

theorem steps_incr (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (d : Advice)
    (s t : ℕ) (h : s ≤ t) : stored (steps P M b d s) ⊆ stored (steps P M b d t) := by
  induction h with
  | refl => exact fun _ h => h
  | @step n _ ih =>
    intro x hx
    have ht := ih hx
    rw [steps_next]
    unfold evolve
    split <;> exact List.mem_append_right _ ht

theorem steps_have (h : Ends d T) (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop)
    {s : ℕ} (hs : T ≤ s) : (steps P M b d s).2.2 = T := by
  induction hs with
  | refl =>
    rcases h.last with rfl|⟨k,l,rfl,hk⟩
    · rfl
    · rw [steps_reset _ _ _ hk]
  | @step s hs ih => rw [steps_regular _ _ _ (h.after s hs)]; exact ih

theorem steps_cut (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (d : Advice) (s : ℕ) :
    (steps P M b d s).2.1 ≤ s := by
  cases s with
  | zero => exact le_rfl
  | succ s =>
    cases h : d s with
    | none => rw [steps_regular _ _ _ h]; exact firstCut_le _ _
    | some l => rw [steps_reset _ _ _ h]; exact Nat.zero_le _

theorem no_new (P : RealSet) (M : ℕ → ℕ) (b : ℕ → ℕ → Prop) (d : Advice) (k : ℕ) :
    ∃ s, ∀ t ≥ s, ∀ x < k, x ∈ addSet P M b t (steps P M b d t) → d t ≠ none := by
  let R := fun x t => x ∈ addSet P M b t (steps P M b d t) → d t ≠ none
  refine bounded_time (p := R) k ?_
  intro x _
  by_cases he : ∃ s, x ∈ stored (steps P M b d s)
  · obtain ⟨s,hs⟩ := he
    exact ⟨s,fun t ht hx => ((in_selectList.mp hx).2.1 (steps_incr _ _ _ _ _ _ ht hs)).elim⟩
  · refine ⟨0,fun t _ hx ht => he ⟨t+1,?_⟩⟩
    rw [steps_regular _ _ _ ht]
    exact List.mem_append_left _ hx

theorem realize (P : RealSet) (hm : Monotone M) (hb : Approximates b B) (hd : Ends d T) :
    Run P B (output P M b d) M (fun s => stored (steps P M b d s))
      (fun s => (steps P M b d s).2.1) T := by
  let z := steps P M b d
  have hnew (s x : ℕ) (hs : T ≤ s) :
      x ∈ stored (z (s+1)) ↔
        (x ≤ s ∧ x ∉ (z s).1 ∧ T ≤ x ∧ b s x ∧
          ¬ Protect P (stored (z s)) (z s).2.1 (M (subrow x)) x) ∨ x ∈ stored (z s) := by
    unfold z
    rw [steps_regular _ _ _ (hd.after s hs)]
    simp only [stored,Set.mem_ofPred_eq,List.mem_append,addSet,in_selectList,Nat.lt_succ_iff,
      steps_have hd P M b hs]
  refine ⟨steps_incr _ _ _ _, fun x => Iff.rfl,?_,?_,?_,?_,?_,?_,?_,hm⟩
  · intro s x hx hn
    cases he : d s with
    | some l => rw [steps_reset _ _ _ he]; exact Nat.zero_le _
    | none =>
      rw [steps_regular _ _ _ he] at hx ⊢
      exact firstCut_mem _ _ ((List.mem_append.mp hx).resolve_right hn)
  · intro s hs w hw hh
    have hc := steps_cut P M b d s
    rw [steps_regular _ _ _ (hd.after s hs)]
    refine firstCut_gt (le_trans hw.le hc) ?_
    intro x hx
    apply Nat.lt_of_not_ge
    intro hle
    apply (in_selectList.mp hx).2.1
    apply hh _ hle
    rw [steps_regular _ _ _ (hd.after s hs)]
    exact List.mem_append_left _ hx
  · intro w
    obtain ⟨s,hs⟩ := no_new P M b d (w+1)
    refine ⟨max (max s T) w + 1,?_⟩
    rintro (_|t) ht
    · omega
    rw [steps_regular _ _ _ (hd.after t (by omega))]
    exact firstCut_gt (by omega) fun x hx =>
      Nat.lt_of_not_ge fun hl => hs t (by omega) x (Nat.lt_succ_of_le hl) hx (hd.after t (by omega))
  · intro s hs x hx hn
    exact (((hnew s x hs).mp hx).resolve_right hn).2.2.2.2
  · intro x hx hxt
    obtain ⟨s,hs⟩ := hb.complete x hx
    refine ⟨max (max s T) x,fun t ht hn => (hnew t x (by omega)).mpr ?_⟩
    by_cases he : x ∈ stored (z t)
    · exact Or.inr he
    · exact Or.inl ⟨by omega,he,by omega,hs t (by omega),hn⟩
  · intro s hs x hxt hu
    obtain ⟨k,hk⟩ := hu
    have hh (m : ℕ) (hm' : s ≤ m) (he : x ∈ stored (z m)) : x ∈ stored (z s) := by
      induction hm' with
      | refl => exact he
      | @step m hsm ih =>
        apply ih
        exact ((hnew m x (hs.trans hsm)).mp he).resolve_left fun h => Nat.not_le.mpr hxt h.2.2.1
    exact hh (max s k) (le_max_left _ _) (steps_incr _ _ _ _ _ _ (le_max_right _ _) hk)
  · rintro x hxt ⟨s,hs⟩
    induction s with
    | zero => simp [steps,stored] at hs
    | succ s ih =>
      cases he : d s with
      | none =>
        rw [steps_regular _ _ _ he] at hs
        exact (List.mem_append.mp hs).elim
          (fun hh => hb.sound s x (in_selectList.mp hh).2.2.2.1) ih
      | some l =>
        rw [steps_reset _ _ _ he] at hs
        apply ih
        apply (List.mem_append.mp hs).resolve_left
        intro hh
        rw [hd.after s (hxt.trans (hd.small s l he x hh))] at he
        contradiction

theorem pr_trial : Primrec trial :=
  Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))

theorem pr_subrow : Primrec subrow := Primrec.fst.comp Primrec.unpair

theorem pr_firstCut : Primrec₂ firstCut :=
  Primrec.list_foldl (h := fun _ p => min p.1 p.2) .snd (Primrec.succ.comp .fst)
    (Primrec.nat_min.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

section
variable {I α β : Type} [Primcodable α] [Primcodable β] {K : I → RealSet}
variable {X Y : I → RealSet}

theorem t_fits (h : TRed Y K) : Test K fun i l => Fits (Y i) l := by
  have hq : Test K fun i (q : ℕ × Bool) => (q.1 ∈ Y i ↔ q.2 = true) := by
    have hp := Test.pre h (Primrec.fst (β := Bool))
    have ht : Test K fun _ (q : ℕ × Bool) => q.2 = true :=
      Test.pr (Primrec.eq.comp .snd (.const true))
    exact ((hp.imp ht).and (ht.imp hp)).congr fun _ _ => iff_iff_implies_and_implies.symm
  exact Test.all (R := fun i (_ : Trace) q => (q.1 ∈ Y i ↔ q.2 = true)) Primrec.id
    (hq.pre .snd)

theorem t_stage_fit (h : TRed X K) :
    Test K fun i (p : Info × Trace) => Fits (SumSet (X i) (stored p.1)) p.2 := by
  let α := (Info × Trace) × (ℕ × Bool)
  have hl : Primrec fun p : α => p.2.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp .snd))
  have hr : Primrec fun p : α => p.2.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .snd))
  have hp : Test K fun _ (p : α) => p.2.1.unpair.1 = 0 :=
    Test.pr (Primrec.eq.comp hl (.const 0))
  have hs : Test K fun _ (p : α) => p.2.1.unpair.2 ∈ p.1.1.1 :=
    Test.pr (pr_member.comp hr (Primrec.fst.comp (Primrec.fst.comp .fst)))
  have hm : Test K fun i (p : α) => p.2.1 ∈ SumSet (X i) (stored p.1.1) := by
    refine ((hp.and (Test.pre h hr)).or (hp.not.and hs)).congr ?_
    intro i p
    by_cases he : p.2.1.unpair.1 = 0 <;> simp [SumSet,he,stored]
  have ht : Test K fun _ (p : α) => p.2.2 = true :=
    Test.pr (Primrec.eq.comp (Primrec.snd.comp .snd) (.const true))
  exact Test.all (R := fun i (p : Info × Trace) q => q.1 ∈ SumSet (X i) (stored p.1) ↔ q.2 = true)
    .snd (((hm.imp ht).and (ht.imp hm)).congr fun _ _ => iff_iff_implies_and_implies.symm)

theorem t_live (h : TRed X K) :
    Test K fun i (p : Info × ℕ × ℕ) => Live (X i) (stored p.1) p.2.1 p.2.2 := by
  have hw : Primrec fun p : Info × ℕ × ℕ => p.2.2 := Primrec.snd.comp .snd
  have hl := Primrec.snd.comp (Primrec.snd.comp (pr_trial.comp hw))
  have hb : PrimrecRel fun (b : ℕ × Bool) w => b.1.unpair.2 ≤ w :=
    Primrec.nat_le.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .fst))) .snd
  exact (Test.pr (pr_emits.comp (Primrec.fst.comp .snd) (pr_trial.comp hw))).and
    ((Test.pr (hb.forall_mem_list.comp hl hw)).and ((t_stage_fit h).pre (Primrec.fst.pair hl)))

theorem t_first {R : I → Info → ℕ → ℕ → Prop}
    (he : Test K fun i (p : Info × ℕ × ℕ) => R i p.1 p.2.1 p.2.2) :
    Test K fun i (p : Info × ℕ × ℕ) =>
      R i p.1 p.2.1 p.2.2 ∧ ∀ j < p.2.2, ¬ R i p.1 p.2.1 j := by
  refine he.and ?_
  exact Test.allN (R := fun i (p : Info × ℕ × ℕ) j => ¬ R i p.1 p.2.1 j)
    (Primrec.snd.comp .snd) (he.not.pre ((Primrec.fst.comp .fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair .snd)))

theorem t_least (h : TRed X K) :
    Test K fun i (p : Info × ℕ × ℕ) => Least (X i) (stored p.1) p.2.1 p.2.2 :=
  t_first (R := fun i z => Live (X i) (stored z)) (t_live h)

theorem t_protect (h : TRed X K) :
    Test K fun i (p : Info × ℕ × ℕ × ℕ) =>
      Protect (X i) (stored p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  let T := Info × ℕ × ℕ × ℕ
  refine Test.someN (R := fun i (p : T) q =>
    ∃ w < p.2.1, Least (X i) (stored p.1) q w ∧ p.2.2.2 ≤ w)
    (Primrec.fst.comp (Primrec.snd.comp .snd)) ?_
  refine Test.someN (R := fun i (p : T × ℕ) w =>
    Least (X i) (stored p.1.1) p.2 w ∧ p.1.2.2.2 ≤ w)
    (Primrec.fst.comp (Primrec.snd.comp .fst)) ?_
  have hl : Primrec fun p : (T × ℕ) × ℕ => p.1.1 := Primrec.fst.comp .fst
  exact ((t_least h).pre ((Primrec.fst.comp hl).pair ((Primrec.snd.comp .fst).pair .snd))).and
    (Test.pr (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hl))) .snd))

variable {m : I → ℕ → ℕ} {b' : I → ℕ → ℕ → Prop} {d' : I → Advice}

theorem t_add (h : TRed X K) (hm : Total K m)
    (hb : Test K fun i (p : ℕ × ℕ) => b' i p.1 p.2) :
    Total K fun i (p : ℕ × Info) => addSet (X i) (m i) (b' i) p.1 p.2 := by
  let T := (ℕ × Info) × ℕ
  have hz : Primrec fun p : T => p.1.2 := Primrec.snd.comp .fst
  have hx : Primrec fun p : T => p.2 := Primrec.snd
  have he := Test.pr (A := K) (pr_member.comp hx (Primrec.fst.comp hz))
  have ht := Test.pr (A := K) (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp hz)) hx)
  have hc := Total.pr (A := K) (Primrec.fst.comp (Primrec.snd.comp hz))
  have hr := (t_protect h).eval ((Total.pr hz).pair
    (hc.pair ((hm.pre (pr_subrow.comp hx)).pair (Total.pr hx))))
  exact Test.select (R := fun i (p : ℕ × Info) x => x ∉ p.2.1 ∧ p.2.2.2 ≤ x ∧ b' i p.1 x ∧
    ¬ Protect (X i) (stored p.2) p.2.2.1 (m i (subrow x)) x)
    (Total.pr (Primrec.succ.comp .fst))
    (he.not.and (ht.and ((hb.pre ((Primrec.fst.comp .fst).pair hx)).and hr.not)))

theorem t_evolve (h : TRed X K) (hm : Total K m)
    (hb : Test K fun i (p : ℕ × ℕ) => b' i p.1 p.2) (hd : Total K d') :
    Total K fun i (p : ℕ × Info) => evolve (X i) (m i) (b' i) (d' i) p.1 p.2 := by
  have hl := t_add h hm hb
  have ht := hd.pre (Primrec.fst (β := Info))
  have hy := ht.pred (Primrec.eq.comp .id (.const none))
  have hu := Total.pr (A := K) (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Info)))
  have hr := (Total.map₂ Primrec.list_append hl hu).pair
    ((Total.map₂ pr_firstCut (Total.pr Primrec.fst) hl).pair
      (Total.pr (Primrec.snd.comp (Primrec.snd.comp .snd))))
  have hs := (Total.map₂ Primrec.list_append (Total.map Primrec.option_getD_default ht) hu).pair
    (Total.pr ((Primrec.const 0).pair (Primrec.succ.comp .fst)))
  refine (Total.branch hy.1 hy.2 hr hs).congr ?_
  intro i p
  cases he : d' i p.1 <;> simp [evolve,he]

theorem t_steps (h : TRed X K) (hm : Total K m)
    (hb : Test K fun i (p : ℕ × ℕ) => b' i p.1 p.2) (hd : Total K d') :
    Total K fun i => steps (X i) (m i) (b' i) (d' i) := by
  have hh := t_evolve h hm hb hd
  have he := Total.iter (A := K) (f := fun i (_ : Unit) => steps (X i) (m i) (b' i) (d' i))
    (t := fun i (_ : Unit) => evolve (X i) (m i) (b' i) (d' i))
    (Total.pr (Primrec.const ([],0,0))) (hh.pre .snd) (fun _ _ _ => rfl)
  exact he.pre ((Primrec.const ()).pair .id)

theorem t_output (h : TRed X K) (hm : Total K m)
    (hb : Test K fun i (p : ℕ × ℕ) => b' i p.1 p.2) (hd : Total K d') :
    Semi K fun i x => x ∈ output (X i) (m i) (b' i) (d' i) :=
  Semi.ex (Total.rel pr_member (Total.pr Primrec.fst)
    (Total.map Primrec.fst ((t_steps h hm hb hd).pre .snd))).1

end

end Thick

def label {α : Type} [Primcodable α] (P : RealSet) (a : α) : RealSet :=
  SumSet P {x | x = encode a}

section Tagged
variable {I J α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {A B : I → RealSet} {x : I → α}

def Known (A : I → RealSet) (x : I → α) := Total A (fun i (_ : Unit) => x i)

theorem Known.dup (h : Known A x) : Total A (fun i (_ : β) => x i) :=
  Total.pre h (Primrec.const ())

theorem Known.change (h : Known A x) (k : TRed A B) : Known B x := Total.change h k

theorem Known.pair {y : I → β} (h : Known A x) (k : Known A y) :
    Known A fun i => (x i,y i) := Total.pair h k

theorem Known.map [Inhabited α] {f : α → β} (hf : Primrec f) (h : Known A x) :
    Known A fun i => f (x i) := Total.map hf h

theorem Known.val (A : I → RealSet) (x : I → α) : Known (fun i => label (A i) (x i)) x := by
  have h : TRed (fun i => {n | n = encode (x i)}) (fun i => label (A i) (x i)) := TRed.right _ _
  exact (Test.pre h (Primrec.encode.comp (Primrec.snd (α := Unit) (β := α)))).1.congr
    (fun i p => by simp [encode_injective.eq_iff,eq_comm])

theorem TRed.unlabel (A : I → RealSet) (x : I → α) : TRed A (fun i => label (A i) (x i)) :=
  TRed.left _ _

theorem TRed.labelled [Inhabited α] (h : TRed A B) (hx : Known B x) :
    TRed (fun i => label (A i) (x i)) B :=
  h.join (Total.rel (r := Eq) Primrec.eq (Total.pr Primrec.id) (Total.map Primrec.encode hx.dup))

def tagOK (a : α) (l : Trace) : Prop :=
  ∀ q ∈ l, q.1.unpair.1 = 0 ∨ (q.1.unpair.2 = encode a ↔ q.2 = true)

def discharge (l : Trace) : Trace :=
  l.flatMap fun q => if q.1.unpair.1 = 0 then [(q.1.unpair.2,q.2)] else []

theorem tagOK_pr : PrimrecRel (tagOK (α := α)) := by
  have hl : Primrec fun p : (ℕ × Bool) × α => p.1.1.unpair :=
    Primrec.unpair.comp (Primrec.fst.comp .fst)
  have he := Primrec.eq.comp (Primrec.snd.comp hl) (Primrec.encode.comp .snd)
  have ht : PrimrecPred fun p : (ℕ × Bool) × α => p.1.2 = true :=
    Primrec.eq.comp (Primrec.snd.comp .fst) (.const true)
  have hm : PrimrecRel fun (q : ℕ × Bool) (a : α) =>
      q.1.unpair.1 = 0 ∨ (q.1.unpair.2 = encode a ↔ q.2 = true) := by
    refine (Primrec.eq.comp (Primrec.fst.comp hl) (.const 0)).or ?_
    exact ((he.not.or ht).and (ht.not.or he)).of_eq fun _ => by
      exact (and_congr imp_iff_not_or.symm imp_iff_not_or.symm).trans iff_iff_implies_and_implies.symm
  exact hm.forall_mem_list.swap

theorem pr_discharge : Primrec discharge := by
  have h : Primrec fun p : Trace × (ℕ × Bool) => p.2.1.unpair :=
    Primrec.unpair.comp (Primrec.fst.comp .snd)
  exact Primrec.list_flatMap .id (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp h) (.const 0))
    (Primrec.list_cons.comp ((Primrec.snd.comp h).pair (Primrec.snd.comp .snd)) (.const [])) (.const []))

theorem discharge_iff (P : RealSet) (a : α) (l : Trace) :
    Fits (label P a) l ↔ tagOK a l ∧ Fits P (discharge l) := by
  constructor
  · intro h
    constructor
    · intro q hq
      by_cases he : q.1.unpair.1 = 0
      · exact Or.inl he
      · exact Or.inr (by simpa [label,SumSet,he] using h q hq)
    · intro q hq
      obtain ⟨v,hv,hq'⟩ := List.mem_flatMap.mp hq
      split at hq'
      · rename_i he
        obtain rfl := List.mem_singleton.mp hq'
        simpa [label,SumSet,he] using h v hv
      · contradiction
  · rintro ⟨hh,hp⟩ q hq
    by_cases he : q.1.unpair.1 = 0
    · have hx := hp (q.1.unpair.2,q.2) (List.mem_flatMap.mpr ⟨q,hq,by simp [he]⟩)
      simpa [label,SumSet,he] using hx
    · simpa [label,SumSet,he] using (hh q hq).resolve_left he

theorem tag_program :
    ∃ g : α × ℕ → ℕ, Primrec g ∧ ∀ P a n, n ∈ jump (label P a) ↔ g (a,n) ∈ jump P := by
  have hr : PrimrecRel fun (p : α × ℕ) w => Emits p.2 w ∧ tagOK p.1 w.2.2 :=
    (pr_emits.comp (Primrec.snd.comp .fst) .snd).and
      (tagOK_pr.comp (Primrec.fst.comp .fst) (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have hd : Primrec₂ fun (_ : α × ℕ) (w : Cert) => discharge w.2.2 :=
    pr_discharge.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  obtain ⟨g,hg,H⟩ := Semi.test (A := id) hr hd
  refine ⟨_,hg,fun P a n => ?_⟩
  refine Iff.trans ?_ (H P (a,n))
  change (∃ w, Emits n w ∧ Fits (label P a) w.2.2) ↔ _
  simp only [discharge_iff,and_assoc,id]

theorem TRed.tag_jump (A : I → RealSet) (x : I → α) [Inhabited α] :
    TRed (fun i => jump (label (A i) (x i))) (fun i => label (jump (A i)) (x i)) := by
  obtain ⟨g,hg,H⟩ := tag_program (α := α)
  have ht := TRed.unlabel (fun i => jump (A i)) x
  have hx := Known.val (fun i => jump (A i)) x
  exact (ht.eval (Total.map hg (hx.dup.pair (Total.pr Primrec.id)))).congr
    fun i n => (H _ _ n).symm

theorem Semi.pull {p : I → α × β → Prop}
    (h : Semi (fun i : I × α => label (A i.1) i.2) fun i b => p i.1 (i.2,b)) :
    Semi A p := by
  obtain ⟨u,hu,Hu⟩ := h
  obtain ⟨g,hg,H⟩ := tag_program (α := α)
  refine ⟨_,hg.comp (Primrec.fst.pair (hu.comp .snd)),?_⟩
  rintro i ⟨a,b⟩
  exact (Hu (i,a) b).trans (H _ _ _)

theorem Total.pull {f : I → α → β}
    (h : Known (fun i : I × α => label (A i.1) i.2) fun i => f i.1 i.2) :
    Total A f :=
  Semi.pull (p := fun i p => f i p.1 = p.2)
    (Semi.comp h ((Primrec.const ()).pair .id))

theorem Semi.derive {P : I → α → Prop} (h : Semi A P) (v : J → I) :
    Semi (fun j => A (v j)) (fun j => P (v j)) := by
  obtain ⟨f,hf,H⟩ := h
  exact ⟨_,hf,fun j => H (v j)⟩

theorem Test.derive {P : I → α → Prop} (h : Test A P) (v : J → I) :
    Test (fun j => A (v j)) (fun j => P (v j)) :=
  ⟨h.1.derive v,h.2.derive v⟩

theorem Total.derive {f : I → α → β} (h : Total A f) (v : J → I) :
    Total (fun j => A (v j)) (fun j => f (v j)) := Semi.derive h v

theorem Known.derive (h : Known A x) (v : J → I) :
    Known (fun j => A (v j)) (fun j => x (v j)) := Total.derive h v

theorem rec_known [Inhabited α] {f : I → ℕ → α}
    (hb : Known A fun i => f i 0)
    (hs : Known (fun p : I × ℕ => label (A p.1) (p.2,f p.1 p.2)) (fun p => f p.1 (p.2+1))) :
    Total A f := by
  obtain ⟨u,hu,U⟩ := hs
  obtain ⟨g,hg,H⟩ := tag_program (α := ℕ × α)
  let R := fun i (_ : Unit) n a b => g ((n,a),u ((),b)) ∈ jump (A i)
  have hr : Semi A fun i (p : (Unit × ℕ × α) × α) => R i p.1.1 p.1.2.1 p.1.2.2 p.2 :=
    ⟨_,hg.comp ((Primrec.snd.comp .fst).pair (hu.comp ((Primrec.const ()).pair .snd))),
      fun _ _ => Iff.rfl⟩
  have he := Total.iterRel (f := fun i (_ : Unit) => f i) (t := R) hb hr
    (fun i _ n z => ((U (i,n) ((),z)).trans (H _ _ _)).symm)
  exact he.pre ((Primrec.const ()).pair .id)

end Tagged

namespace Thick

def Short (w : ℕ) := ∀ a ∈ (trial w).2.2, a.1 ≤ w

theorem pr_short : PrimrecPred Short := by
  have hh : PrimrecRel fun (a : ℕ × Bool) (w : ℕ) => a.1 ≤ w :=
    Primrec.nat_le.comp (Primrec.fst.comp .fst) .snd
  exact hh.forall_mem_list.comp (Primrec.snd.comp (Primrec.snd.comp pr_trial)) .id

def Found (P : RealSet) (q s : ℕ) : Prop :=
  ∃ w < s, Emits q (trial w) ∧ Short w ∧ Fits P (trial w).2.2

theorem found_mono {P : RealSet} {q s t : ℕ} (h : Found P q s) (hst : s ≤ t) :
    Found P q t := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw.trans_le hst,he⟩

theorem found_iff {P : RealSet} {q : ℕ} : q ∈ jump P ↔ ∃ s, Found P q s := by
  constructor
  · rintro ⟨w,hw,hy⟩
    let m := (w.2.2.map Prod.fst).sum
    refine ⟨Nat.pair (encode w) m + 1,_,Nat.lt_succ_self _,?_⟩
    simp only [Short,trial,Nat.unpair_pair,encodek,Option.getD_some]
    refine ⟨hw,?_,hy⟩
    intro a ha
    have hl (l : Trace) (h : a ∈ l) : a.1 ≤ (l.map Prod.fst).sum := by
      induction l with
      | nil => contradiction
      | cons b l ih =>
        rcases List.mem_cons.mp h with rfl | h'
        · simp
        · simp only [List.map_cons,List.sum_cons]
          exact (ih h').trans (Nat.le_add_left _ _)
    exact (hl _ ha).trans (Nat.right_le_pair _ _)
  · rintro ⟨s,w,_,he,_,hf⟩
    exact ⟨_,he,hf⟩

def Reject (P : RealSet) (q k t : ℕ) :=
  ¬ (Emits q (trial k) ∧ ∀ a ∈ (trial k).2.2,
    (a.2 = true ∧ Found P a.1 k.unpair.2) ∨ (a.2 = false ∧ ¬ Found P a.1 t))

theorem reject_iff {P : RealSet} {q : ℕ} :
    q ∈ jump (jump P) ↔ ∃ k, ¬ ∃ t, Reject P q k t := by
  constructor
  · rintro ⟨w,hw,hf⟩
    have hh (l : Trace) (h : Fits (jump P) l) :
        ∃ s, ∀ a ∈ l, a.2 = true → Found P a.1 s := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons a l ih =>
        obtain ⟨s,hs⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
        have ha : ∃ t, a.2 = true → Found P a.1 t := by
          by_cases he : a.2 = true
          · obtain ⟨t,ht⟩ := found_iff.mp ((h a List.mem_cons_self).mpr he)
            exact ⟨_,fun _ => ht⟩
          · exact ⟨0,fun h' => (he h').elim⟩
        obtain ⟨t,ht⟩ := ha
        refine ⟨max s t,fun b hb he => ?_⟩
        rcases List.mem_cons.mp hb with rfl|h'
        · exact found_mono (ht he) (le_max_right _ _)
        · exact found_mono (hs _ h' he) (le_max_left _ _)
    obtain ⟨s,hs⟩ := hh _ hf
    refine ⟨Nat.pair (encode w) s,?_⟩
    rintro ⟨t,ht⟩
    apply ht
    simp only [trial,Nat.unpair_pair,encodek,Option.getD_some]
    refine ⟨hw,fun a ha => ?_⟩
    cases he : a.2 with
    | true => exact .inl ⟨rfl,hs _ ha he⟩
    | false =>
      exact .inr ⟨rfl,fun h => Bool.false_ne_true (he.symm.trans
        ((hf _ ha).mp (found_iff.mpr ⟨_,h⟩)))⟩
  · rintro ⟨k,hk⟩
    have h (t : ℕ) : Emits q (trial k) ∧ ∀ a ∈ (trial k).2.2,
        (a.2 = true ∧ Found P a.1 k.unpair.2) ∨ (a.2 = false ∧ ¬ Found P a.1 t) :=
      Classical.byContradiction fun he => hk ⟨t,he⟩
    refine ⟨_,(h 0).1,fun a ha => ?_⟩
    constructor
    · intro hm
      obtain ⟨t,ht⟩ := found_iff.mp hm
      exact ((h t).2 a ha).elim And.left fun he => (he.2 ht).elim
    · intro he
      exact found_iff.mpr ⟨_,(((h 0).2 a ha).resolve_right fun ht =>
        Bool.false_ne_true (ht.1.symm.trans he)).2⟩

def Enumeration (P : RealSet) (f : ℕ → ℕ) (s x : ℕ) :=
  ∀ k < x+1, ∃ t < s, Reject P (f (subrow x)) k t

def Target (P : RealSet) (f : ℕ → ℕ) : RealSet :=
  {x | ∀ k < x+1, ∃ t, Reject P (f (subrow x)) k t}

theorem hit_target (P : RealSet) (f : ℕ → ℕ) : Approximates (Enumeration P f) (Target P f) := by
  constructor
  · intro s x hx k hk
    obtain ⟨t,_,ht⟩ := hx k hk
    exact ⟨t,ht⟩
  · intro x hx
    have h (k : ℕ) (hk : k < x+1) : ∃ s, ∀ u ≥ s, ∃ t < u, Reject P (f (subrow x)) k t := by
      obtain ⟨t,ht⟩ := hx k hk
      exact ⟨t+1,fun u hu => ⟨t,hu,ht⟩⟩
    exact bounded_time (x+1) h

section
variable {I : Type} {K X : I → RealSet}

theorem t_found (h : TRed X K) :
    Test K fun i (p : ℕ × ℕ) => Found (X i) p.1 p.2 := by
  have hw : Primrec fun p : (ℕ × ℕ) × ℕ => trial p.2 := pr_trial.comp .snd
  exact Test.someN (R := fun i (p : ℕ × ℕ) w =>
    Emits p.1 (trial w) ∧ Short w ∧ Fits (X i) (trial w).2.2) .snd
    ((Test.pr (pr_emits.comp (Primrec.fst.comp .fst) hw)).and
      ((Test.pr (pr_short.comp .snd)).and
        ((t_fits h).pre (Primrec.snd.comp (Primrec.snd.comp hw)))))

theorem t_reject (h : TRed X K) :
    Test K fun i (p : ℕ × ℕ × ℕ) => Reject (X i) p.1 p.2.1 p.2.2 := by
  let T := ℕ × ℕ × ℕ
  have hk : Primrec fun p : T => p.2.1 := Primrec.fst.comp .snd
  have hw := pr_trial.comp hk
  have hq : Primrec fun p : T × (ℕ × Bool) => p.2.1 := Primrec.fst.comp .snd
  have hb : Primrec fun p : T × (ℕ × Bool) => p.2.2 := Primrec.snd.comp .snd
  have hp := (t_found h).pre
    (hq.pair (Primrec.snd.comp (Primrec.unpair.comp (hk.comp .fst))))
  have hn := (t_found h).pre (hq.pair (Primrec.snd.comp (Primrec.snd.comp .fst)))
  have ht := ((Test.pr (Primrec.eq.comp hb (.const true))).and hp).or
    ((Test.pr (Primrec.eq.comp hb (.const false))).and hn.not)
  have ha := Test.all (R := fun i (p : T) (a : ℕ × Bool) =>
    (a.2 = true ∧ Found (X i) a.1 p.2.1.unpair.2) ∨ (a.2 = false ∧ ¬ Found (X i) a.1 p.2.2))
    (Primrec.snd.comp (Primrec.snd.comp hw)) ht
  exact ((Test.pr (pr_emits.comp .fst hw)).and ha).not

theorem t_enum {f : I → ℕ → ℕ} (hf : Total K f) (h : TRed X K) :
    Test K fun i (p : ℕ × ℕ) => Enumeration (X i) (f i) p.1 p.2 := by
  refine Test.allN (R := fun i (p : ℕ × ℕ) k => ∃ t < p.1,
    Reject (X i) (f i (subrow p.2)) k t) (Primrec.succ.comp .snd) ?_
  refine Test.someN (R := fun i (p : (ℕ × ℕ) × ℕ) t =>
    Reject (X i) (f i (subrow p.1.2)) p.2 t) (Primrec.fst.comp .fst) ?_
  exact (t_reject h).eval ((hf.pre (pr_subrow.comp
    (Primrec.snd.comp (Primrec.fst.comp .fst)))).pair (Total.pr ((Primrec.snd.comp .fst).pair .snd)))

theorem reject_exists (X : I → RealSet) :
    Test (fun i => jump (X i)) fun i (p : ℕ × ℕ) => ∃ t, Reject (X i) p.1 p.2 t := by
  have h := t_reject (TRed.refl X)
  exact (Semi.ex (h.1.comp ((Primrec.fst.comp .fst).pair
    ((Primrec.snd.comp .fst).pair .snd)))).byJump

end

def Missing (U : RealSet) (i n : ℕ) := ∃ x, subrow x = i ∧ n ≤ x ∧ x ∉ U

theorem Run.decode {f : ℕ → ℕ} (h : Run P (Target P f) U Nat.succ A c T)
    (i n : ℕ) (ht : T ≤ n)
    (hu : ∀ q < i+1, q ∈ jump (SumSet P U) → ∃ w < n, Live P U q w) :
    f i ∈ jump (jump P) ↔ Missing U i n := by
  rw [reject_iff]
  constructor
  · rintro ⟨k,hk⟩
    let x := Nat.pair i (max n k)
    have hl : max n k ≤ x := Nat.right_le_pair _ _
    have he : subrow x = i := by simp [x,subrow]
    refine ⟨x,he,by omega,fun hx => ?_⟩
    have h' := h.sound x (by omega) hx k (by omega)
    rw [he] at h'
    exact hk h'
  · rintro ⟨x,hi,hx,hnot⟩
    by_contra! hn
    apply hnot
    apply h.thick x _ (ht.trans hx)
    · rw [hi]
      rintro ⟨q,hq,w,hw,hxw⟩
      obtain ⟨v,hv,hv'⟩ := hu q hq (least_iff.mpr ⟨_,hw⟩)
      exact hw.2 v (by omega) hv'
    · intro k _
      rw [hi]
      exact hn k

theorem exists_cover (P U : RealSet) (i T : ℕ) :
    ∃ n, T ≤ n ∧ ∀ q < i+1, q ∈ jump (SumSet P U) → ∃ w < n, Live P U q w := by
  have he (q : ℕ) (_ : q < i+1) : ∃ s, ∀ n ≥ s,
      q ∈ jump (SumSet P U) → ∃ w < n, Live P U q w := by
    by_cases h : q ∈ jump (SumSet P U)
    · obtain ⟨w,hw⟩ := live_iff.mp h
      exact ⟨w+1,fun _ hn _ => ⟨w,hn,hw⟩⟩
    · exact ⟨0,fun _ _ h' => (h h').elim⟩
  obtain ⟨s,hs⟩ := bounded_time _ he
  exact ⟨max s T,le_max_right _ _,hs _ (le_max_left _ _)⟩

section
variable {I α : Type} [Primcodable α] {K X Y : I → RealSet}
  {Z : I → ℕ → RealSet} {C : I → ℕ → ℕ} {t : I → ℕ} {f : ℕ → ℕ}

theorem t_true_live (h : TRed (fun i => SumSet (X i) (Y i)) K) :
    Test K fun i (p : ℕ × ℕ) => Live (X i) (Y i) p.1 p.2 := by
  have hl : Primrec fun p : ℕ × ℕ => (trial p.2).2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (pr_trial.comp .snd))
  have hb : PrimrecRel fun (b : ℕ × Bool) w => b.1.unpair.2 ≤ w :=
    Primrec.nat_le.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .fst))) .snd
  exact (Test.pr (pr_emits.comp .fst (pr_trial.comp .snd))).and
    ((Test.pr (hb.forall_mem_list.comp hl .snd)).and ((t_fits h).pre hl))

theorem t_missing (X Y : I → RealSet) :
    Test (fun i => jump (SumSet (X i) (Y i))) fun i (p : ℕ × ℕ) => Missing (Y i) p.1 p.2 := by
  let D := fun i => SumSet (X i) (Y i)
  have hn : Test D fun i (p : (ℕ × ℕ) × ℕ) => p.2 ∉ Y i :=
    Test.pre (Test.not (TRed.right X Y)) .snd
  exact (Semi.ex (((Semi.pr (Primrec.eq.comp (pr_subrow.comp .snd) (Primrec.fst.comp .fst))).and
    ((Semi.pr (Primrec.nat_le.comp (Primrec.snd.comp .fst) .snd)).and hn.1)))).byJump

theorem t_cover (h : TRed (fun i => jump (SumSet (X i) (Y i))) K) (ht : Known K t) :
    Test K fun i (p : ℕ × ℕ) => t i ≤ p.2 ∧ ∀ q < p.1+1, q ∈ jump (SumSet (X i) (Y i)) →
      ∃ w < p.2, Live (X i) (Y i) q w := by
  have hl := t_true_live ((TRed.up _).trans h)
  have he : Test K fun i (p : (ℕ × ℕ) × ℕ) => ∃ w < p.1.2, Live (X i) (Y i) p.2 w :=
    Test.someN (R := fun i p w => Live (X i) (Y i) p.2 w) (Primrec.snd.comp .fst)
      (hl.pre ((Primrec.snd.comp .fst).pair .snd))
  exact (Total.rel Primrec.nat_le ht.dup (Total.pr (Primrec.snd (α := ℕ)))).and
    (Test.allN (R := fun i (p : ℕ × ℕ) q => q ∈ jump (SumSet (X i) (Y i)) →
      ∃ w < p.2, Live (X i) (Y i) q w) (Primrec.succ.comp .fst)
      ((Test.pre h .snd).imp he))

theorem read_code {g : I → ℕ → ℕ} (h : TRed (fun i => jump (SumSet (X i) (Y i))) K) (ht : Known K t)
    (hr : ∀ i, Run (X i) (Target (X i) (g i)) (Y i) Nat.succ (Z i) (C i) (t i)) :
    TRed (fun i => {x | g i x ∈ jump (jump (X i))}) K := by
  have hc := t_cover h ht
  have hm := (t_missing X Y).change h
  constructor
  · refine (Semi.ex (hc.1.and hm.1)).congr ?_
    intro i x
    constructor
    · rintro ⟨n,⟨hn,he⟩,hm'⟩
      exact ((hr i).decode x n hn he).mpr hm'
    · intro hx
      obtain ⟨n,hn,he⟩ := exists_cover (X i) (Y i) x (t i)
      exact ⟨n,⟨hn,he⟩,((hr i).decode x n hn he).mp hx⟩
  · refine (Semi.ex (hc.1.and hm.2)).congr ?_
    intro i x
    constructor
    · rintro ⟨n,⟨hn,he⟩,hm'⟩
      exact (not_congr ((hr i).decode x n hn he)).mpr hm'
    · intro hx
      obtain ⟨n,hn,he⟩ := exists_cover (X i) (Y i) x (t i)
      exact ⟨n,⟨hn,he⟩,(not_congr ((hr i).decode x n hn he)).mp hx⟩
end

def codeSet (P : RealSet) (f : ℕ → ℕ) : RealSet := {x | f x ∈ jump (jump P)}

def Cover (P U : RealSet) (i n : ℕ) :=
  ∀ q < i+1, q ∈ jump (SumSet P U) → ∃ w < n, Live P U q w

def Good (P U : RealSet) (f : ℕ → ℕ) (T i n : ℕ) :=
  T ≤ n ∧ Cover P U i n ∧ (i ∈ codeSet P f → ∃ k < n, ¬ ∃ s, Reject P (f i) k s)

theorem good_exists (P U : RealSet) (f : ℕ → ℕ) (T i : ℕ) : ∃ n, Good P U f T i n := by
  obtain ⟨m,hm,hc⟩ := exists_cover P U i T
  by_cases he : i ∈ codeSet P f
  · obtain ⟨k,hk⟩ := reject_iff.mp he
    refine ⟨max m (k+1),hm.trans (le_max_left _ _),fun q hq hj => ?_,
      fun _ => ⟨k,by omega,hk⟩⟩
    obtain ⟨w,hw,h⟩ := hc q hq hj
    exact ⟨w,by omega,h⟩
  · exact ⟨m,hm,hc,fun h => (he h).elim⟩

open Classical in
noncomputable def bound (P U : RealSet) (f : ℕ → ℕ) (T i : ℕ) :=
  Nat.find (good_exists P U f T i)

theorem bound_good (P U : RealSet) (f : ℕ → ℕ) (T i : ℕ) :
    Good P U f T i (bound P U f T i) := by
  classical
  exact Nat.find_spec (good_exists _ _ _ _ _)

theorem Run.wide {f : ℕ → ℕ} (h : Run P (Target P f) U Nat.succ A c T)
    {i n : ℕ} (hg : Good P U f T i n) {x : ℕ} (hi : subrow x = i) (hx : n ≤ x) :
    x ∈ U ↔ i ∉ codeSet P f := by
  constructor
  · intro hu he
    obtain ⟨k,hk,hk'⟩ := hg.2.2 he
    apply hk'
    rw [← hi]
    exact h.sound x (hg.1.trans hx) hu k (by omega)
  · intro he
    by_contra hn
    exact he ((h.decode i n hg.1 hg.2.1).mpr ⟨x,hi,hx,hn⟩)

abbrev Table := List (List Bool × Bool)
def readRow (v : List Bool × Bool) (x : ℕ) := (v.1[x]?).getD v.2
def interpret (l : Table) (x : ℕ) := readRow (l.getD (subrow x) ([],false)) x

theorem pr_interpret : Primrec₂ interpret := by
  have hl : Primrec fun p : Table × ℕ => p.1.getD (subrow p.2) ([],false) :=
    (Primrec.list_getD _).comp .fst (pr_subrow.comp .snd)
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp hl) .snd) (Primrec.snd.comp hl)

noncomputable def description (P U : RealSet) (f : ℕ → ℕ) (T i : ℕ) :=
  (Coding.chunk U (bound P U f T i), flag (i ∉ codeSet P f))

noncomputable def table (P U : RealSet) (f : ℕ → ℕ) (T i : ℕ) : Table :=
  (List.range i).map (description P U f T)

theorem Run.interpret {f : ℕ → ℕ} (h : Run P (Target P f) U Nat.succ A c T)
    {x i : ℕ} (hi : subrow x < i) :
    interpret (table P U f T i) x = true ↔ x ∈ U := by
  have hx : subrow x < (List.range i).length := by simpa using hi
  simp only [Thick.interpret,table,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem hx,List.getElem_range,Option.map_some,Option.getD_some,readRow,description]
  by_cases he : x < bound P U f T (subrow x)
  · rw [Coding.chunk_at _ he,Option.getD_some,flag_iff]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt he),Option.getD_none,flag_iff]
    exact (h.wide (bound_good _ _ _ _ _) rfl (Nat.le_of_not_lt he)).symm

def Checks (P : RealSet) (i : ℕ) (l : Table) (z : Info) (q : ℕ) :=
  ∃ w < z.2.1, Least P (stored z) q w ∧
    ∀ x < w+1, subrow x < i → (x ∈ z.1 ↔ interpret l x = true)

section
variable {I : Type} {K X Y : I → RealSet} {j t : I → ℕ} {L : I → Table} {z : I → ℕ → Info}
  {f : ℕ → ℕ}

theorem t_check (h : TRed X K) (hj : Known K j) (hl : Known K L) (hz : Total K z) :
    Test K fun i (p : ℕ × ℕ) => Checks (X i) (j i) (L i) (z i p.2) p.1 := by
  let T := (ℕ × ℕ) × ℕ
  have ha := hz.pre (Primrec.snd (α := ℕ))
  have hb := Total.map Primrec.fst (Total.map Primrec.snd ha)
  refine Test.someBound (R := fun i (p : ℕ × ℕ) w =>
    Least (X i) (stored (z i p.2)) p.1 w ∧ ∀ x < w+1,
      subrow x < j i → (x ∈ (z i p.2).1 ↔ interpret (L i) x = true)) hb ?_
  have h1 := (t_least h).eval ((ha.pre (Primrec.fst (β := ℕ))).pair
    (Total.pr ((Primrec.fst.comp .fst).pair .snd)))
  refine h1.and ?_
  refine Test.allN (R := fun i (p : T) x => subrow x < j i →
    (x ∈ (z i p.1.2).1 ↔ interpret (L i) x = true)) (Primrec.succ.comp .snd) ?_
  have ht := Total.pr (A := K) (Primrec.snd (α := T) (β := ℕ))
  have hm := Total.rel Primrec.nat_lt (Total.map pr_subrow ht) hj.dup
  have he := Total.rel pr_member ht (Total.map Primrec.fst (ha.pre (Primrec.fst.comp .fst)))
  have hp := Total.rel Primrec.eq (Total.map₂ pr_interpret hl.dup ht) (Total.pr (Primrec.const true))
  exact hm.imp (((he.imp hp).and (hp.imp he)).congr fun _ _ => iff_iff_implies_and_implies.symm)

theorem t_small_jump (h : TRed (fun i => jump (X i)) K) (ht : Known K t)
    (hj : Known K j) (hz : Total X z)
    (hr : ∀ i, Run (X i) (Target (X i) f) (Y i) Nat.succ
      (fun s => stored (z i s)) (fun s => (z i s).2.1) (t i))
    (hl : Known K (fun i => table (X i) (Y i) f (t i) (j i))) :
    Test K fun i q => q < j i+1 ∧ q ∈ jump (SumSet (X i) (Y i)) := by
  let L := fun i => table (X i) (Y i) f (t i) (j i)
  let a := fun i => (j i,L i,t i)
  let D := fun i => label (X i) (a i)
  have hk := Known.val X a
  have h0 := TRed.unlabel X a
  have hn : Known D j := Known.map (x := a) (f := Prod.fst) Primrec.fst hk
  have h1 : Known D L := Known.map (Primrec.fst.comp .snd) hk
  have h2 : Known D t := Known.map (x := a) (f := fun p => p.2.2) (Primrec.snd.comp .snd) hk
  have hc := t_check h0 hn h1 (hz.change h0)
  have he := Total.rel Primrec.nat_le h2.dup (Total.pr (Primrec.snd (α := ℕ)))
  have hp := (Semi.ex (he.1.and hc.1)).byJump
  have hd := (TRed.tag_jump X a).trans (h.labelled (hj.pair (hl.pair ht)))
  have hq := Total.rel Primrec.nat_lt (Total.pr Primrec.id) (Total.map Primrec.succ hj.dup)
  refine (hq.and (hp.change hd)).congr ?_
  intro i q
  refine and_congr_right fun hqi => ?_
  change q < j i + 1 at hqi
  rw [(hr i).test_jump hqi]
  apply exists_congr
  intro s
  refine and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  simp only [Lower,Nat.lt_succ_iff,stored,Set.mem_ofPred_eq]
  exact forall_congr' fun x => forall_congr' fun _ => forall_congr' fun hxi =>
    iff_congr Iff.rfl ((hr i).interpret hxi)
end

section
variable {I : Type} {K X Y : I → RealSet} {j t : I → ℕ} {z : I → ℕ → Info}
  {f : ℕ → ℕ}

theorem t_bound (hf : Primrec f) (h : TRed (fun i => jump (X i)) K)
    (hy : TRed Y K) (hw : TRed (fun i => codeSet (X i) f) K) (ht : Known K t)
    (hj : Known K j)
    (hm : Test K fun i q => q < j i+1 ∧ q ∈ jump (SumSet (X i) (Y i))) :
    Known K (fun i => bound (X i) (Y i) f (t i) (j i)) := by
  classical
  have hl := t_true_live (((TRed.up X).trans h).join hy)
  have he : Test K fun i (p : ℕ × ℕ) => ∃ w < p.1, Live (X i) (Y i) p.2 w :=
    Test.someN (R := fun i (p : ℕ × ℕ) w => Live (X i) (Y i) p.2 w) .fst
      (hl.pre ((Primrec.snd.comp .fst).pair .snd))
  have hc : Test K fun i n => Cover (X i) (Y i) (j i) n := by
    refine (Test.allBound (R := fun i n q => (q < j i + 1 ∧ q ∈ jump (SumSet (X i) (Y i))) →
      ∃ w < n, Live (X i) (Y i) q w) (Total.map Primrec.succ hj.dup) ((hm.pre .snd).imp he)).congr ?_
    exact fun i n => forall_congr' fun q => forall_congr' fun hq => by simp [hq]
  have hk : Test K fun i n => ∃ k < n, ¬ ∃ s, Reject (X i) (f (j i)) k s :=
    Test.someN (R := fun i (_ : ℕ) k => ¬ ∃ s, Reject (X i) (f (j i)) k s) Primrec.id
      (((reject_exists X).change h).not.eval
        ((Total.map hf hj.dup).pair (Total.pr Primrec.snd)))
  have hg : Test K fun i n => Good (X i) (Y i) f (t i) (j i) n :=
    (Total.rel Primrec.nat_le ht.dup (Total.pr Primrec.id)).and
      (hc.and ((hw.eval hj.dup).imp hk))
  exact Semi.search (R := fun i (_ : Unit) n => Good (X i) (Y i) f (t i) (j i) n)
    (hg.1.comp .snd) (hg.2.comp .snd) (fun i _ => bound_good _ _ _ _ _)
      (fun i _ _ h' => Nat.find_min' (good_exists _ _ _ _ _) h')

theorem t_chunk {α : Type} [Primcodable α] [Inhabited α]
    {n : I → α → ℕ} (hy : TRed Y K) (hn : Total K n) :
    Total K fun i a => Coding.chunk (Y i) (n i a) := by
  have h := Total.listRange (f := fun i (_ : α) j => flag (j ∈ Y i))
    (Test.bool (Test.pre hy Primrec.snd))
  exact h.comp ((Total.pr Primrec.id).pair hn)

theorem t_table (hf : Primrec f) (h : TRed (fun i => jump (X i)) K)
    (hy : TRed Y K) (hw : TRed (fun i => codeSet (X i) f) K) (ht : Known K t)
    (hz : Total X z) (hr : ∀ i, Run (X i) (Target (X i) f) (Y i) Nat.succ
      (fun s => stored (z i s)) (fun s => (z i s).2.1) (t i)) :
    Total K fun i => table (X i) (Y i) f (t i) := by
  let j := fun p : I × ℕ => p.2
  let a := fun p : I × ℕ => (p.2,table (X p.1) (Y p.1) f (t p.1) p.2)
  let H := fun p : I × ℕ => K p.1
  let D := fun p : I × ℕ => label (H p) (a p)
  refine rec_known (Total.pr (Primrec.const [])) ?_
  have hb := TRed.unlabel H a
  have hc := Known.val H a
  have hj : Known D j := Known.map (x := a) (f := Prod.fst) Primrec.fst hc
  have hl := Known.map Primrec.snd hc
  have h1 := (h.derive Prod.fst).trans hb
  have h2 := (hy.derive Prod.fst).trans hb
  have h3 := (hw.derive Prod.fst).trans hb
  have h4 := (ht.derive Prod.fst).change hb
  have hm := t_small_jump h1 h4 hj (hz.derive Prod.fst) (fun p => hr p.1) hl
  have hn := t_bound hf h1 h2 h3 h4 hj hm
  have hd := (t_chunk h2 (show Total D _ from hn)).pair (h3.eval hj.dup).not.bool
  have hh := Total.map₂ (v := fun l a => l ++ [a]) Primrec.list_concat
    (show Total D _ from hl) hd
  refine hh.congr ?_
  intro p _
  simp [a,table,description,Coding.chunk,j,List.range_succ]

theorem upper_jump (hf : Primrec f) (h : TRed (fun i => jump (X i)) K)
    (hy : TRed Y K) (hw : TRed (fun i => codeSet (X i) f) K) (ht : Known K t)
    (hz : Total X z) (hr : ∀ i, Run (X i) (Target (X i) f) (Y i) Nat.succ
      (fun s => stored (z i s)) (fun s => (z i s).2.1) (t i)) :
    TRed (fun i => jump (SumSet (X i) (Y i))) K := by
  let H := fun p : I × ℕ => K p.1
  let j := fun p : I × ℕ => p.2
  have hb := TRed.unlabel H j
  have hj := Known.val H j
  have h1 := (h.derive Prod.fst).trans hb
  have h4 := (ht.derive Prod.fst).change hb
  have hl := ((t_table hf h hy hw ht hz hr).derive Prod.fst).change hb
  have hm := t_small_jump h1 h4 hj (hz.derive Prod.fst) (fun p => hr p.1) (hl.comp hj)
  have hx := hm.eval (show Total _ _ from hj)
  have he : Total K fun i q => flag (q ∈ jump (SumSet (X i) (Y i))) := by
    apply Total.pull
    exact hx.bool.congr fun p _ => by simp [j]
  exact (he.pred (Primrec.eq.comp .id (.const true))).congr fun _ _ => flag_iff _

end

theorem same_found {V : RealSet} {s t q : ℕ} (h : Agree P V s) (ht : t ≤ s) :
    Found P q t ↔ Found V q t := by
  refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun _ =>
    and_congr_right fun h0 => forall_congr' fun a => forall_congr' fun ha => ?_
  rw [h _ ((h0 _ ha).trans (hw.le.trans ht))]

theorem same_enum {V : RealSet} {s t x : ℕ} (h : Agree P V s) (ht : t ≤ s)
    (hx : x ≤ t) (f : ℕ → ℕ) : Enumeration P f t x ↔ Enumeration V f t x := by
  refine forall_congr' fun k => forall_congr' fun hk => exists_congr fun j => and_congr_right fun hj =>
    not_congr (and_congr_right fun _ => forall_congr' fun a => forall_congr' fun _ => ?_)
  have he : k.unpair.2 ≤ k := Nat.unpair_right_le _
  rw [same_found h (show k.unpair.2 ≤ s by omega),same_found h (hj.le.trans ht)]

theorem same_live_left {V : RealSet} {s w q : ℕ} (h : Agree P V s) (hw : w ≤ s) :
    Live P U q w ↔ Live V U q w := by
  refine and_congr_right fun _ => and_congr_right fun he =>
    forall_congr' fun a => forall_congr' fun ha => ?_
  simp [SumSet,h _ ((he a ha).trans hw)]

theorem same_protect {V : RealSet} {s t m x : ℕ} (h : Agree P V s) (ht : t ≤ s) :
    Protect P U t m x ↔ Protect V U t m x := by
  refine exists_congr fun q => and_congr_right fun _ => exists_congr fun w =>
    and_congr_right fun hw => and_congr ?_ Iff.rfl
  exact and_congr (same_live_left h (hw.le.trans ht)) (forall_congr' fun j =>
    forall_congr' fun hj => not_congr (same_live_left h (hj.le.trans (hw.le.trans ht))))

theorem same_steps {V : RealSet} {s : ℕ} (h : Agree P V s) (f : ℕ → ℕ)
    {d e : Advice} (he : ∀ k < s, d k = e k) {t : ℕ} (ht : t ≤ s) :
    steps P Nat.succ (Enumeration P f) d t = steps V Nat.succ (Enumeration V f) e t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    let z := steps P Nat.succ (Enumeration P f) d t
    have hh : addSet P Nat.succ (Enumeration P f) t z = addSet V Nat.succ (Enumeration V f) t z := by
      unfold addSet selectList
      apply List.filter_congr
      intro x hx
      have hx' := Nat.le_of_lt_succ (List.mem_range.mp hx)
      have hc : z.2.1 ≤ s := (steps_cut _ _ _ _ _).trans (Nat.le_of_succ_le ht)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,same_enum h (Nat.le_of_succ_le ht) hx' f,same_protect h hc]
    rw [steps_next,steps_next,← ih (Nat.le_of_succ_le ht)]
    unfold evolve
    rw [he t ht]
    cases e t with
    | none => dsimp [z] at hh; simp only [hh]
    | some _ => rfl

end Thick

section SelfReference

variable {I α β : Type} [Primcodable α] [Primcodable β] {A : I → RealSet}

theorem diagonalizer :
    ∃ u : ℕ → ℕ → ℕ, Primrec₂ u ∧ ∀ v : ℕ → ℕ, Primrec v →
      ∃ c, ∀ (Y : RealSet) x, u c x ∈ jump Y ↔ v (Nat.pair c x) ∈ jump Y := by
  let R := fun (p : ℕ) (a : (ℕ × ℕ) × Cert) =>
    Code.evaln a.1.1 (ofNat Code p.unpair.1) p = some a.1.2 ∧ Emits a.1.2 a.2
  have hn : Primrec fun p : ℕ × (ℕ × ℕ) × Cert => p.2.1 :=
    Primrec.fst.comp .snd
  have hr : PrimrecRel R :=
    (Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.fst.comp hn).pair ((Primrec.ofNat Code).comp
        (Primrec.fst.comp (Primrec.unpair.comp .fst)))).pair .fst))
        (Primrec.option_some.comp (Primrec.snd.comp hn))).and
      (pr_emits.comp (Primrec.snd.comp hn) (Primrec.snd.comp .snd))
  have hf : Primrec₂ fun (_ : ℕ) (a : (ℕ × ℕ) × Cert) => a.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  obtain ⟨g,hg,G⟩ := emitTest hr hf
  refine ⟨fun c x => g (Nat.pair c x),hg.comp Primrec₂.natPair,?_⟩
  intro v hv
  obtain ⟨d,hd⟩ := program hv
  refine ⟨encode d,fun Y x => ?_⟩
  rw [G]
  simp only [R,Nat.unpair_pair,ofNat_encode]
  constructor
  · rintro ⟨⟨⟨t,y⟩,w⟩,⟨he,hw⟩,hy⟩
    have hh := Code.evaln_sound (k := t) (c := d) (n := Nat.pair (encode d) x) (x := y) he
    rw [hd,Part.mem_some_iff] at hh
    rw [← hh]
    exact ⟨w,hw,hy⟩
  · rintro ⟨w,hw,hy⟩
    obtain ⟨t,ht⟩ := (Code.evaln_complete (c := d) (n := Nat.pair (encode d) x)
      (x := v (Nat.pair (encode d) x))).mp (by rw [hd]; exact Part.mem_some _)
    exact ⟨((t,_),w),⟨ht,hw⟩,hy⟩

theorem uniform_rec [Inhabited α] [Inhabited β]
    {f : I → ℕ → α → β} {d : β}
    (step : ∀ (J : Type) (π : J → I) (n : J → ℕ) (K : J → RealSet),
      TRed (fun j => A (π j)) K → Known K n →
      Total K (fun j (p : ℕ × α) => if p.1 < n j then f (π j) p.1 p.2 else d) →
      Total K (fun j => f (π j) (n j))) :
    Total A (fun i (p : ℕ × α) => f i p.1 p.2) := by
  obtain ⟨u,hu,H⟩ := diagonalizer
  let Valid := fun (p : (I × ℕ) × ℕ) =>
    ∀ n < p.1.2, ∀ a b, f p.1.1 n a = b ↔ u p.2 (encode ((n,a),b)) ∈ jump (A p.1.1)
  let J := {p : (I × ℕ) × ℕ // Valid p}
  let π := fun j : J => j.val.1.1
  let N := fun j : J => j.val.1.2
  let C := fun j : J => j.val.2
  let K := fun j : J => label (A (π j)) (N j,C j)
  have ha := TRed.unlabel (fun j => A (π j)) (fun j => (N j,C j))
  have hx := Known.val (fun j => A (π j)) (fun j => (N j,C j))
  have hn := Known.map Primrec.fst hx
  have hc := Known.map Primrec.snd hx
  have hl : Test K fun j (p : (ℕ × α) × β) => p.1.1 < N j :=
    Total.rel Primrec.nat_lt (Total.pr (Primrec.fst.comp .fst)) hn.dup
  have hr : Semi K fun j (p : (ℕ × α) × β) =>
      u (C j) (encode p) ∈ jump (A (π j)) := by
    have hh := Total.map₂ hu (hc.dup (β := (ℕ × α) × β)) (Total.pr Primrec.encode)
    have he : Semi K fun j (p : ((ℕ × α) × β) × ℕ) => p.2 ∈ jump (A (π j)) :=
      (Semi.change (A := fun j => A (π j)) ⟨_, Primrec.snd,fun _ _ => Iff.rfl⟩ ha)
    exact hh.use (R := fun j _ v => v ∈ jump (A (π j))) he
  have hg : Total K (fun j (p : ℕ × α) => if p.1 < N j then f (π j) p.1 p.2 else d) := by
    refine ((hl.1.and hr).or (hl.2.and (Semi.pr (Primrec.eq.comp (.const d) .snd)))).congr ?_
    rintro j ⟨⟨n,a⟩,b⟩
    change ((n < N j ∧ u (C j) (encode ((n,a),b)) ∈ jump (A (π j))) ∨
      (¬ n < N j ∧ d = b)) ↔ (if n < N j then f (π j) n a else d) = b
    by_cases ho : n < N j
    · simp only [ho,true_and,not_true,false_and,or_false,if_true]
      exact (j.property _ ho _ _).symm
    · simp [ho]
  obtain ⟨v,hv,V⟩ := step J π N K ha hn hg
  obtain ⟨g,hg,G⟩ := tag_program (α := ℕ × ℕ)
  let read := fun p : ℕ => (decode (α := (ℕ × α) × β) p.unpair.2).getD default
  have hread : Primrec read := Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp .unpair))
  have hh := hg.comp (((Primrec.fst.comp (Primrec.fst.comp hread)).pair
    (Primrec.fst.comp .unpair)).pair (hv.comp
      ((Primrec.snd.comp (Primrec.fst.comp hread)).pair (Primrec.snd.comp hread))))
  obtain ⟨c,hc'⟩ := H _ hh
  have hind (i : I) (n : ℕ) : ∀ a b, f i n a = b ↔ u c (encode ((n,a),b)) ∈ jump (A i) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b
      let j : J := ⟨((i,n),c),ih⟩
      refine (V j (a,b)).trans ((G (A i) (n,c) _).trans ?_)
      simpa only [read,Nat.unpair_pair,encodek,Option.getD_some] using
        (hc' (A i) (encode ((n,a),b))).symm
  exact ⟨_,hu.comp (.const c) .encode,fun i p => hind i p.1.1 p.1.2 p.2⟩

end SelfReference

-- 第 i 行的 oracle 由 W、前 i 行和数字 i 组成。阶段 s 处理编号 quota s。
-- 候选表要保留已有肯定答案和已锁定的否定答案，且给出该编号的有限证书。
-- 检查时在候选表上重放较早的阶段，因此无需读取尚未构造的行。
namespace Fusion

open Thick

abbrev Plan := List ℕ
abbrev Step := Option Plan
abbrev History := ℕ → Plan → Step

def content (l : Plan) : RealSet := {x | x ∈ l}
def quota (s : ℕ) := s.unpair.1
def width (s : ℕ) := Nat.pair s s + 1
def restrictRows (Z : RealSet) (i : ℕ) : RealSet := {x | x.unpair.1 < i ∧ x ∈ Z}
def part (W Z : RealSet) (i : ℕ) := label (SumSet W (restrictRows Z i)) i
def pack (W Z : RealSet) := SumSet W Z
noncomputable def snapshot (Z : RealSet) (s : ℕ) := selectList (width s) (· ∈ Z)

def choices : ℕ → List Plan
  | 0 => [[]]
  | s+1 => (choices s).flatMap fun l => [l,s::l]

theorem choices_complete (s : ℕ) (Z : RealSet) :
    ∃ l ∈ choices s, ∀ x < s, x ∈ content l ↔ x ∈ Z := by
  induction s with
  | zero => exact ⟨[],by simp [choices]⟩
  | succ s ih =>
    obtain ⟨l,hl,he⟩ := ih
    have alt : ∃ l ∈ choices s, (∀ x < s, x ∈ content l ↔ x ∈ Z) ∧ ∀ x ∈ l, x < s := by
      refine ⟨l,hl,he,?_⟩
      clear he
      induction s generalizing l with
      | zero => simp [choices] at hl; simp [hl]
      | succ s ih =>
        obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hl
        simp at h
        rcases h with rfl|rfl
        · intro x hx; exact Nat.lt_succ_of_lt (ih _ ht _ hx)
        · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (ih _ ht _ hx)
    obtain ⟨v,hv,hx,hm⟩ := alt
    by_cases hs : s ∈ Z
    · refine ⟨s::v,List.mem_flatMap.mpr ⟨v,hv,by simp⟩,?_⟩
      intro x h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|h'
      · simp [content,hs]
      · simpa [content,ne_of_lt h'] using hx x h'
    · refine ⟨v,List.mem_flatMap.mpr ⟨v,hv,by simp⟩,?_⟩
      intro x h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|h'
      · exact iff_of_false (fun hh => Nat.lt_irrefl _ (hm _ hh)) hs
      · exact hx _ h'

def Rect (Z R : RealSet) (e s : ℕ) :=
  ∀ i < e, ∀ x ≤ s, (Nat.pair i x ∈ Z ↔ Nat.pair i x ∈ R)

theorem grid {s i x : ℕ} (hi : i ≤ s) (hx : x ≤ s) : Nat.pair i x < width s := by
  have h1 : Nat.pair i x ≤ Nat.pair s x := by
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · rfl
    · exact (Nat.pair_lt_pair_left x h).le
  have h2 : Nat.pair s x ≤ Nat.pair s s := by
    rcases Nat.eq_or_lt_of_le hx with rfl|h
    · rfl
    · exact (Nat.pair_lt_pair_right s h).le
  exact Nat.lt_succ_of_le (h1.trans h2)

theorem picture {Z : RealSet} {s i x : ℕ} (hi : i ≤ s) (hx : x ≤ s) :
    Nat.pair i x ∈ content (snapshot Z s) ↔ Nat.pair i x ∈ Z :=
  in_selectList.trans (and_iff_right (grid hi hx))

theorem Rect.mono {Z R : RealSet} {i j s t : ℕ} (h : Rect Z R i s) (hj : j ≤ i) (ht : t ≤ s) :
    Rect Z R j t := fun _ hk _ hx => h _ (hk.trans_le hj) _ (hx.trans ht)

theorem Rect.part_agree {Z R : RealSet} {i s : ℕ} (h : Rect Z R i s) (W : RealSet) :
    Agree (part W Z i) (part W R i) s := by
  intro x hx
  let y := x.unpair.2.unpair.2
  have hy : y ≤ s := (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans hx)
  have he : y ∈ restrictRows Z i ↔ y ∈ restrictRows R i := by
    apply and_congr_right
    intro hl
    simpa only [Nat.pair_unpair] using h _ hl _ ((Nat.unpair_right_le y).trans hy)
  simp only [part,label,SumSet,Set.mem_ofPred_eq]
  split
  · split
    · rfl
    · exact he
  · rfl

noncomputable def assign (s i : ℕ) (o : Step) : Option Plan :=
  if quota s ≤ i ∧ i ≤ s then
    o.map fun l => selectList (s+1) fun x => Nat.pair i x ∈ l
  else none

noncomputable def notes (H : History) (z : Plan) (i : ℕ) : Advice :=
  fun s => assign s i (H s z)

noncomputable def state (f : ℕ → ℕ) (W : RealSet) (H : History) (z : Plan) (i s : ℕ) : Info :=
  let P := part W (content z) i
  steps P Nat.succ (Enumeration P f) (notes H z i) s

def Compatible (z : Plan) (i s : ℕ) (b : Info) :=
  ∀ x < s+1, (x ∈ b.1 → Nat.pair i x ∈ z) ∧
    (x < b.2.2 → Nat.pair i x ∈ z → x ∈ b.1)

def MatchEvent (W : RealSet) (s : ℕ) (z : Plan) :=
  ∃ w < s, Live W (content z) (quota s) w

noncomputable def Can (f : ℕ → ℕ) (W : RealSet) (H : History) (s : ℕ) (u z : Plan) :=
  Rect (content u) (content z) (quota s) s ∧ MatchEvent W s z ∧
    ∀ i < s+1, quota s ≤ i → Compatible z i s (state f W H z i s)

def Free (H : History) (s : ℕ) (u : Plan) :=
  ∀ t < s, quota t = quota s → H t u = none

open Classical in
noncomputable def chooseFirst (L : List Plan) (p : Plan → Prop) : Step :=
  (L.filter fun z => decide (p z)).head?

theorem chooseFirst_some {L : List Plan} {p : Plan → Prop} {z : Plan}
    (h : chooseFirst L p = some z) : p z := by
  classical
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? h)).2

theorem chooseFirst_exists {L : List Plan} {p : Plan → Prop} {z : Plan}
    (h : z ∈ L) (hp : p z) : ∃ y, chooseFirst L p = some y := by
  classical
  have hm : z ∈ L.filter (fun x => decide (p x)) := List.mem_filter.mpr ⟨h,decide_eq_true hp⟩
  unfold chooseFirst
  cases he : L.filter (fun x => decide (p x)) with
  | nil => rw [he] at hm; contradiction
  | cons x xs => exact ⟨x,rfl⟩

open Classical in
noncomputable def act (f : ℕ → ℕ) (W : RealSet) (H : History) (s : ℕ) (u : Plan) : Step :=
  if Free H s u then chooseFirst (choices (width s)) (Can f W H s u) else none

noncomputable def moves (f : ℕ → ℕ) (W : RealSet) (s : ℕ) : Plan → Step :=
  act f W (fun t => if _ : t < s then moves f W t else fun _ => none) s
termination_by s

theorem state_same {H H' : History} {W : RealSet} {f : ℕ → ℕ} {s : ℕ}
    (he : ∀ t < s, H t = H' t) (z : Plan) (i : ℕ) :
    state f W H z i s = state f W H' z i s := by
  apply same_steps (s := s) _ _ _ le_rfl
  · intro _ _; rfl
  · intro t ht; simp [notes,he t ht]

theorem act_same {H H' : History} {W : RealSet} {f : ℕ → ℕ} {s : ℕ}
    (he : ∀ t < s, H t = H' t) (u : Plan) :
    act f W H s u = act f W H' s u := by
  have h0 : Free H s u ↔ Free H' s u :=
    forall_congr' fun t => forall_congr' fun ht => by rw [he t ht]
  have h1 : Can f W H s u = Can f W H' s u := by
    funext z
    simp only [Can,state_same he]
  unfold act
  by_cases ha : Free H s u
  · rw [if_pos ha,if_pos (h0.mp ha),h1]
  · rw [if_neg ha,if_neg (mt h0.mpr ha)]

theorem moves_eq (f : ℕ → ℕ) (W : RealSet) (s : ℕ) (u : Plan) :
    moves f W s u = act f W (moves f W) s u := by
  rw [moves]
  exact act_same (fun t ht => by simp only [dif_pos ht]) u

theorem moves_dep (f : ℕ → ℕ) (W : RealSet) (s : ℕ) (u v : Plan)
    (h : Rect (content u) (content v) (quota s) s) :
    moves f W s u = moves f W s v := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hh : Free (moves f W) s u ↔ Free (moves f W) s v := by
      refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun he => ?_
      rw [ih t ht (h.mono he.le ht.le)]
    have hc : Can f W (moves f W) s u = Can f W (moves f W) s v := by
      funext z
      apply propext
      apply and_congr_left
      intro _
      exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun x => forall_congr' fun hx =>
        iff_congr (h i hi x hx) Iff.rfl
    rw [moves_eq,moves_eq f W s v]
    unfold act
    by_cases ha : Free (moves f W) s u
    · rw [if_pos ha,if_pos (hh.mp ha),hc]
    · rw [if_neg ha,if_neg (mt hh.mpr ha)]

variable {f : ℕ → ℕ} {W Z : RealSet} {s i : ℕ} {z : Plan}

noncomputable def fire (f : ℕ → ℕ) (W Z : RealSet) (s : ℕ) :=
  moves f W s (snapshot Z s)

noncomputable def dirs (f : ℕ → ℕ) (W Z : RealSet) (i : ℕ) : Advice :=
  fun s => assign s i (fire f W Z s)

noncomputable def stage (f : ℕ → ℕ) (W Z : RealSet) (i : ℕ) :=
  steps (part W Z i) Nat.succ (Enumeration (part W Z i) f) (dirs f W Z i)

def slice (Z : RealSet) (i : ℕ) : RealSet := {x | Nat.pair i x ∈ Z}

def Valid (f : ℕ → ℕ) (W Z : RealSet) :=
  ∀ i, slice Z i = output (part W Z i) Nat.succ (Enumeration (part W Z i) f) (dirs f W Z i)

theorem quota_le (s : ℕ) : quota s ≤ s := Nat.unpair_left_le _

theorem earlier {t : ℕ} (ht : t ≤ s) :
    moves f W t (snapshot Z s) = fire f W Z t := by
  apply moves_dep
  intro j hj x hx
  have hjt := hj.le.trans (quota_le t)
  exact (picture (hjt.trans ht) (hx.trans ht)).trans (picture hjt hx).symm

theorem fire_can (h : fire f W Z s = some z) :
    Free (moves f W) s (snapshot Z s) ∧ Can f W (moves f W) s (snapshot Z s) z := by
  rw [fire,moves_eq,act] at h
  split at h
  · exact ⟨by assumption,chooseFirst_some h⟩
  · contradiction

theorem fire_unique {t : ℕ} (ht : t < s) (he : quota t = quota s)
    (h : fire f W Z s = some z) : fire f W Z t = none :=
  (earlier ht.le).symm.trans ((fire_can h).1 t ht he)

theorem quiet (f : ℕ → ℕ) (W Z : RealSet) (i : ℕ) :
    ∃ T, ∀ s ≥ T, dirs f W Z i s = none := by
  have h (q : ℕ) (_ : q < i+1) : ∃ T, ∀ s ≥ T, quota s = q → fire f W Z s = none := by
    by_cases hh : ∃ t, quota t = q ∧ fire f W Z t ≠ none
    · obtain ⟨t,he,ht⟩ := hh
      refine ⟨t+1,fun s hs hq => ?_⟩
      cases h' : fire f W Z s with
      | none => rfl
      | some l => exact (ht (fire_unique hs (he.trans hq.symm) h')).elim
    · exact ⟨0,fun s _ hq => Classical.byContradiction fun hn => hh ⟨s,hq,hn⟩⟩
  obtain ⟨T,hT⟩ := bounded_time (p := fun q t => quota t = q → fire f W Z t = none) (i+1) h
  refine ⟨T,fun s hs => ?_⟩
  unfold dirs assign
  split
  next he => simp [hT s hs _ (Nat.lt_succ_of_le he.1) rfl]
  · rfl

open Classical in
noncomputable def deadline (f : ℕ → ℕ) (W Z : RealSet) (i : ℕ) := Nat.find (quiet f W Z i)

theorem ends (f : ℕ → ℕ) (W Z : RealSet) (i : ℕ) :
    Ends (dirs f W Z i) (deadline f W Z i) := by
  classical
  have hh := Nat.find_spec (quiet f W Z i)
  refine ⟨hh,?_,?_⟩
  · cases he : deadline f W Z i with
    | zero => exact Or.inl rfl
    | succ n =>
      right
      cases hn : dirs f W Z i n with
      | some l => exact ⟨n,l,rfl,hn⟩
      | none =>
        have hl : deadline f W Z i ≤ n := by
          apply Nat.find_min' (quiet f W Z i)
          intro s hs
          rcases Nat.eq_or_lt_of_le hs with rfl|h
          · exact hn
          · exact hh s (show deadline f W Z i ≤ s by omega)
        omega
  · intro s l hl x hx
    simp only [dirs,assign] at hl
    split at hl
    · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hl
      exact Nat.le_of_lt_succ (in_selectList.mp hx).1
    · contradiction

theorem dirs_local {R : RealSet} (h : ∀ j < i, slice Z j = slice R j) :
    dirs f W Z i = dirs f W R i := by
  funext s
  unfold dirs assign fire
  split
  next ht =>
    have he : moves f W s (snapshot Z s) = moves f W s (snapshot R s) := by
      apply moves_dep
      intro j hj x hx
      have hj' := hj.le.trans (quota_le s)
      exact (picture hj' hx).trans ((Set.ext_iff.mp (h _ (hj.trans_le ht.1)) x).trans
        (picture hj' hx).symm)
    rw [he]
  · rfl

theorem part_local {R : RealSet} (h : ∀ j < i, slice Z j = slice R j) :
    part W Z i = part W R i := by
  ext x
  exact Rect.part_agree (Z := Z) (R := R) (i := i) (s := x)
    (fun j hj y _ => Set.ext_iff.mp (h _ hj) y) W _ le_rfl


noncomputable def line (f : ℕ → ℕ) (W : RealSet) (i : ℕ) : RealSet :=
  let R := rows (fun j => if _ : j < i then line f W j else ∅)
  output (part W R i) Nat.succ (Enumeration (part W R i) f) (dirs f W R i)
termination_by i

noncomputable def build (f : ℕ → ℕ) (W : RealSet) := rows (line f W)

theorem valid (f : ℕ → ℕ) (W : RealSet) : Valid f W (build f W) := by
  intro i
  let R := rows (fun j => if _ : j < i then line f W j else ∅)
  have he : ∀ j < i, slice (build f W) j = slice R j := by
    intro j hj
    ext x
    simp [slice,build,R,row,hj]
  rw [part_local he,dirs_local he]
  have hb : slice (build f W) i = line f W i := Set.ext (row (line f W) i)
  rw [hb,line]

theorem agrees_state (h : Rect Z (content z) i s) :
    stage f W Z i s = state f W (moves f W) z i s := by
  apply same_steps (h.part_agree W) f _ le_rfl
  intro t ht
  unfold dirs notes assign
  split
  next he =>
    have h' : fire f W Z t = moves f W t z := by
      apply moves_dep
      intro j hj x hx
      exact (picture (hj.le.trans (quota_le t)) hx).trans
        (h _ (hj.trans_le he.1) _ (hx.trans ht.le))
    rw [h']
  · rfl

def Sound (f : ℕ → ℕ) (W Z : RealSet) (i : ℕ) :=
  ∀ s, i ≤ s → quota s ≤ i → ∀ z, fire f W Z s = some z →
    Compatible z i s (stage f W Z i s)

theorem freeze (hc : Sound f W Z i) (hv : Valid f W Z) (s x : ℕ)
    (hx : x < (stage f W Z i s).2.2) :
    x ∈ slice Z i ↔ x ∈ (stage f W Z i s).1 := by
  rw [hv i]
  refine ⟨?_,fun h => ⟨s,h⟩⟩
  rintro ⟨t,ht⟩
  rcases le_total t s with h|h
  · exact steps_incr _ _ _ _ _ _ h ht
  have hm : x < (stage f W Z i t).2.2 ∧
      (x ∈ (stage f W Z i t).1 → x ∈ (stage f W Z i s).1) := by
    clear ht
    induction h with
    | refl => exact ⟨hx,id⟩
    | @step k hk ih =>
      have reg (hd : dirs f W Z i k = none) :
          x < (stage f W Z i (k+1)).2.2 ∧
          (x ∈ (stage f W Z i (k+1)).1 → x ∈ (stage f W Z i s).1) := by
        unfold stage
        rw [steps_regular _ _ _ hd]
        refine ⟨ih.1,fun h' => ih.2 ?_⟩
        rcases List.mem_append.mp h' with h'|h'
        · exact (Nat.not_le_of_gt ih.1 (in_selectList.mp h').2.2.1).elim
        · exact h'
      by_cases hb : quota k ≤ i ∧ i ≤ k
      · cases he : fire f W Z k with
        | none => exact reg (by simp [dirs,assign,he])
        | some l =>
          have hk' : x ≤ k := by
            have hb' : (stage f W Z i k).2.2 ≤ k := by
              clear reg ih hk he hb
              induction k with
              | zero => exact le_rfl
              | succ k ih =>
                unfold stage
                cases e : dirs f W Z i k with
                | none => rw [steps_regular _ _ _ e]; exact Nat.le_succ_of_le ih
                | some l => rw [steps_reset _ _ _ e]
            exact (Nat.lt_of_lt_of_le ih.1 hb').le
          have hd : dirs f W Z i k =
              some (selectList (k+1) fun y => Nat.pair i y ∈ l) := by simp [dirs,assign,hb,he]
          unfold stage
          rw [steps_reset _ _ _ hd]
          refine ⟨Nat.lt_succ_of_le hk',fun h' => ih.2 ?_⟩
          rcases List.mem_append.mp h' with h'|h'
          · exact (hc k hb.2 hb.1 l he x (Nat.lt_succ_of_le hk')).2 ih.1 (in_selectList.mp h').2
          · exact h'
      · exact reg (by simp [dirs,assign,hb])
  exact hm.2 ht

-- 归纳假设一次覆盖前面各行的所有阶段。先得到本行每次指令的相容性，
-- 再用 freeze 推出写入的初段与本行最终的内容一致。
theorem fire_sound (hv : Valid f W Z) (i : ℕ) :
    Sound f W Z i ∧ ∀ s, i ≤ s → ∀ z, fire f W Z s = some z →
      ∀ x ≤ s, Nat.pair i x ∈ Z ↔ Nat.pair i x ∈ z := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hc : Sound f W Z i := by
      intro s hi hq z hz
      have hr : Rect Z (content z) i s :=
        fun j hj => (ih _ hj).2 s (hj.le.trans hi) z hz
      rw [agrees_state hr]
      exact (fire_can hz).2.2.2 i (Nat.lt_succ_of_le hi) hq
    refine ⟨hc,?_⟩
    intro s hi z hz x hx
    by_cases hq : quota s ≤ i
    · have hd : dirs f W Z i s =
          some (selectList (s+1) fun y => Nat.pair i y ∈ z) := by
        simp [dirs,assign,hq,hi,hz]
      have he := steps_reset (part W Z i) Nat.succ (Enumeration (part W Z i) f) hd
      change x ∈ slice Z i ↔ _
      rw [freeze hc hv (s+1) x (by unfold stage; rw [he]; exact Nat.lt_succ_of_le hx)]
      unfold stage
      rw [he]
      simp only [List.mem_append,in_selectList,Nat.lt_succ_of_le hx,true_and]
      exact or_iff_left_of_imp (hc s hi hq z hz x (Nat.lt_succ_of_le hx)).1
    · exact (picture hi hx).symm.trans ((fire_can hz).2.1 i (Nat.lt_of_not_ge hq) x hx)


theorem rect_agree {R : RealSet} {w : ℕ} (h : Rect Z R (s+1) s) (hw : w ≤ s) :
    Agree Z R w := by
  intro x hx
  have h1 := (Nat.unpair_left_le x).trans (hx.trans hw)
  have h2 := (Nat.unpair_right_le x).trans (hx.trans hw)
  simpa only [Nat.pair_unpair] using h _ (Nat.lt_succ_of_le h1) _ h2

theorem hit_iff (hv : Valid f W Z) (e : ℕ) :
    e ∈ jump (pack W Z) ↔ ∃ s, quota s = e ∧ fire f W Z s ≠ none := by
  rw [pack,live_iff]
  constructor
  · rintro ⟨w,hw⟩
    by_contra! hn
    let s := Nat.pair e (w+1)
    have he : quota s = e := by simp [s,quota]
    have hs : w < s := Nat.right_le_pair _ _
    have hf : Free (moves f W) s (snapshot Z s) := by
      intro t ht hq
      rw [earlier ht.le]
      exact hn _ (hq.trans he)
    obtain ⟨l,hl,hr⟩ := choices_complete (width s) Z
    have hm : Rect Z (content l) (s+1) s := by
      intro i hi x hx
      exact (hr _ (grid (Nat.le_of_lt_succ hi) hx)).symm
    have hc : Can f W (moves f W) s (snapshot Z s) l := by
      refine ⟨?_,⟨w,hs,?_⟩,?_⟩
      · intro i hi x hx
        have hi' := hi.le.trans (quota_le s)
        exact (picture hi' hx).trans (hm i (Nat.lt_succ_of_le hi') x hx)
      · rw [he]
        exact (same_live (rect_agree hm hs.le)).mp hw
      · intro i hi _ x hx
        rw [← agrees_state (f := f) (W := W) (hm.mono hi.le le_rfl)]
        have hb := hm i hi x (Nat.le_of_lt_succ hx)
        change x ∈ slice Z i ↔ Nat.pair i x ∈ l at hb
        refine ⟨fun hp => hb.mp ?_,fun h' hp => (freeze (fire_sound hv i).1 hv s x h').mp
          (hb.mpr hp)⟩
        rw [hv i]
        exact ⟨s,hp⟩
    obtain ⟨v,hv'⟩ := chooseFirst_exists hl hc
    have h0 := hn s he
    rw [fire,moves_eq,act,if_pos hf,hv'] at h0
    contradiction
  · rintro ⟨s,rfl,hs⟩
    obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨w,hw,hh⟩ := (fire_can hl).2.2.1
    have hm : Rect Z (content l) (s+1) s :=
      fun i hi => (fire_sound hv i).2 s (Nat.le_of_lt_succ hi) l hl
    exact ⟨w,(same_live (rect_agree hm hw.le)).mpr hh⟩


theorem pr_quota : Primrec quota := Primrec.fst.comp .unpair
theorem pr_width : Primrec width := Primrec.succ.comp (Primrec₂.natPair.comp .id .id)

theorem pr_choices : Primrec choices := by
  let b := fun (k : ℕ) (ls : List Plan) => ls.flatMap fun l => [l,k::l]
  have hb : Primrec₂ b := Primrec.list_flatMap .snd
    (Primrec.list_cons.comp .snd (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.fst.comp .fst) .snd) (.const [])))
  apply (Primrec.nat_rec₁ [[]] hb).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (b n) ih

theorem pr_assign : Primrec fun p : (ℕ × ℕ) × Step => assign p.1.1 p.1.2 p.2 := by
  classical
  have hp : PrimrecPred fun p : (ℕ × ℕ) × Step => quota p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ p.1.1 :=
    (Primrec.nat_le.comp (pr_quota.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst)).and
      (Primrec.nat_le.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .fst))
  have h : Primrec fun p : (ℕ × ℕ) × Plan =>
      selectList (p.1.1+1) fun x => Nat.pair p.1.2 x ∈ p.2 := by
    let P := fun (p : (ℕ × ℕ) × Plan) (x : ℕ) => Nat.pair p.1.2 x ∈ p.2
    have hm : PrimrecRel P := pr_member.comp
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp .fst)) .snd) (Primrec.snd.comp .fst)
    have hr := Primrec.listFilterMap (g := fun p x => if P p x then some x else none) (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := Plan))))) (Primrec.ite hm
      (Primrec.option_some.comp .snd) (.const none))
    refine hr.of_eq ?_
    intro p
    simp only [selectList]
    generalize List.range _ = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : P p a <;> simp [P] at ha ih ⊢ <;> simp [ha,ih]
  exact Primrec.ite hp (Primrec.option_map .snd
    (h.comp ((Primrec.fst.comp .fst).pair .snd))) (.const none)

section
variable {I α : Type} [Primcodable α] [Inhabited α] {K A B : I → RealSet}
  {F : I → ℕ → ℕ} {H : I → History} {N : I → ℕ} {L : I → Plan}

theorem t_choose {p : I → α → Plan → Prop} {l : I → α → List Plan}
    (hl : Total K l) (hp : Test K fun i (v : α × Plan) => p i v.1 v.2) :
    Total K fun i a => chooseFirst (l i a) (p i a) := by
  classical
  let g := fun i a n => ((l i a).take n).filter fun z => decide (p i a z)
  let idx := fun i a (n : ℕ) => (l i a)[n]?.getD ([] : Plan)
  let ok := fun i a n => n < (l i a).length ∧ p i a (idx i a n)
  have hr : Total K fun i (q : α × ℕ) => g i q.1 q.2 := by
    refine Total.iter (f := g)
      (t := fun i a n v => if ok i a n then v ++ [idx i a n] else v)
      (Total.pr (.const [])) ?_ ?_
    · let D := α × ℕ × List Plan
      have h0 := hl.pre (Primrec.fst (β := ℕ × List Plan))
      have hn : Total K fun _ (v : D) => v.2.1 := Total.pr (Primrec.fst.comp .snd)
      have hx : Total K fun i (v : D) => idx i v.1 v.2.1 :=
        Total.map (Primrec.option_getD.comp .id (.const [])) (Total.map₂ Primrec.list_getElem? h0 hn)
      have ht := (Total.rel Primrec.nat_lt hn (Total.map Primrec.list_length h0)).and
        (hp.eval ((Total.pr .fst).pair hx))
      exact Total.branch ht.1 ht.2
        (Total.map₂ (v := fun v x => v ++ [x]) Primrec.list_concat
          (Total.pr (Primrec.snd.comp .snd)) hx) (Total.pr (Primrec.snd.comp .snd))
    · intro i a n
      by_cases he : n < (l i a).length
      · simp only [g,ok,idx,List.take_succ_eq_append_getElem he,List.getElem?_eq_getElem he,
          Option.getD_some,he,true_and,List.filter_append]
        by_cases hh : p i a (l i a)[n] <;> simp [hh]
      · have hle := Nat.le_of_not_lt he
        simp [g,ok,he,List.take_of_length_le hle,List.take_of_length_le (Nat.le_succ_of_le hle)]
  refine (Total.map Primrec.list_head? (hr.comp
    ((Total.pr .id).pair (Total.map Primrec.list_length hl)))).congr ?_
  intro i a
  simp [g,chooseFirst]

theorem t_content (hl : Known K L) : TRed (fun i => content (L i)) K :=
  Total.rel (r := fun (x : ℕ) (l : Plan) => x ∈ l) pr_member (Total.pr Primrec.id) hl.dup

theorem t_restrict (hb : TRed B K) (hn : Known K N) :
    TRed (fun i => restrictRows (B i) (N i)) K :=
  (Total.rel Primrec.nat_lt (Total.pr pr_quota) hn.dup).and hb

theorem t_part (ha : TRed A K) (hb : TRed B K) (hn : Known K N) :
    TRed (fun i => part (A i) (B i) (N i)) K :=
  (ha.join (t_restrict hb hn)).labelled hn

theorem t_notes (hh : Total K fun i (p : ℕ × Plan) => H i p.1 p.2)
    (hl : Known K L) (hn : Known K N) :
    Total K fun i => notes (H i) (L i) (N i) :=
  Total.map pr_assign (((Total.pr Primrec.id).pair hn.dup).pair
    (hh.comp ((Total.pr .id).pair hl.dup)))


theorem t_state (hf : Total K F) (ha : TRed A K)
    (hh : Total K fun i (p : ℕ × Plan) => H i p.1 p.2)
    (hl : Known K L) (hn : Known K N) :
    Total K fun i j => state (F i) (A i) (H i) (L i) j (N i) := by
  apply Total.pull
  let a := fun p : I × ℕ => p.2
  let D := fun p : I × ℕ => K p.1
  have hk := TRed.unlabel D a
  have hj := Known.val D a
  have hv := (hl.derive Prod.fst).change hk
  have hp := t_part ((ha.derive Prod.fst).trans hk) (t_content hv) hj
  have hd := t_notes ((hh.derive Prod.fst).change hk) hv hj
  have he := t_enum ((hf.derive Prod.fst).change hk) hp
  exact (t_steps hp (Total.pr Primrec.succ) he hd).comp ((hn.derive Prod.fst).change hk)

theorem t_compat {b : I → ℕ → Info} (hb : Total K b)
    (hl : Known K L) (hn : Known K N) :
    Test K fun i j => Compatible (L i) j (N i) (b i j) := by
  let v := fun i (p : ℕ × ℕ) => b i p.1
  have hv : Total K v := hb.pre .fst
  have hx := Total.pr (A := K) (Primrec.snd (α := ℕ) (β := ℕ))
  have hp := Total.rel pr_member hx (Total.map Primrec.fst hv)
  have hq := (t_content hl).eval (Total.pr Primrec₂.natPair)
  have hu := Total.rel Primrec.nat_lt hx (Total.map (Primrec.snd.comp .snd) hv)
  exact Test.allBound (R := fun i j x => (x ∈ (b i j).1 → Nat.pair j x ∈ L i) ∧
    (x < (b i j).2.2 → Nat.pair j x ∈ L i → x ∈ (b i j).1))
    (Total.map Primrec.succ hn.dup) ((hp.imp hq).and (hu.imp (hq.imp hp)))

theorem t_rect {U : I → Plan} (hu : Known K U) (hl : Known K L) (hn : Known K N) :
    Test K fun i (_ : Unit) => Rect (content (U i)) (content (L i)) (quota (N i)) (N i) := by
  have h : Primrec fun p : (Unit × ℕ) × ℕ => Nat.pair p.1.2 p.2 :=
    Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd
  have h1 := (t_content hu).eval (Total.pr h)
  have h2 := (t_content hl).eval (Total.pr h)
  have h3 := ((h1.imp h2).and (h2.imp h1)).congr
    (fun _ _ => iff_iff_implies_and_implies.symm)
  have h4 := Test.allBound (R := fun i (p : Unit × ℕ) x =>
    Nat.pair p.2 x ∈ content (U i) ↔ Nat.pair p.2 x ∈ content (L i))
      (Total.map Primrec.succ hn.dup) h3
  exact (Test.allBound (R := fun i (_ : Unit) j => ∀ x < N i + 1,
    Nat.pair j x ∈ content (U i) ↔ Nat.pair j x ∈ content (L i))
      (Total.map pr_quota hn.dup) h4).congr fun i _ => by simp only [Rect,Nat.lt_succ_iff]

theorem t_ceiling {R : I → ℕ → Prop} (hn : Known K N) (hr : Test K R) :
    Test K fun i (_ : Unit) => ∀ j < N i, R i j :=
  Test.allBound (R := fun i (_ : Unit) => R i) hn.dup (hr.pre .snd)

theorem t_live_event {Q : I → ℕ} (ha : TRed A K) (hb : TRed B K)
    (hq : Known K Q) (hn : Known K N) :
    Test K fun i (_ : Unit) => ∃ w < N i, Live (A i) (B i) (Q i) w := by
  have hv := t_true_live (ha.join hb)
  exact Test.someBound (R := fun i (_ : Unit) w => Live (A i) (B i) (Q i) w)
    hn.dup (hv.eval (hq.dup.pair (Total.pr .snd)))

theorem t_all_compat {Q : I → ℕ} {b : I → ℕ → Info} (hb : Total K b)
    (hl : Known K L) (hq : Known K Q) (hn : Known K N) :
    Test K fun i (_ : Unit) => ∀ j < N i + 1,
      Q i ≤ j → Compatible (L i) j (N i) (b i j) := by
  have hge := Total.rel Primrec.nat_le hq.dup (Total.pr (Primrec.id (α := ℕ)))
  exact t_ceiling (Known.map Primrec.succ hn) (hge.imp (t_compat hb hl hn))

theorem t_can {U : I → Plan} (hf : Total K F) (ha : TRed A K)
    (hh : Total K fun i (p : ℕ × Plan) => H i p.1 p.2)
    (hu : Known K U) (hl : Known K L) (hn : Known K N) :
    Test K fun i (_ : Unit) => Can (F i) (A i) (H i) (N i) (U i) (L i) := by
  have hq := Known.map pr_quota hn
  have hm := t_live_event ha (t_content hl) hq hn
  have hc := t_all_compat (t_state hf ha hh hl hn) hl hq hn
  exact (t_rect hu hl hn).and (hm.and hc)

omit [Inhabited α] in
theorem untag_test {p : I → α → Prop}
    (h : Test (fun v : I × α => label (K v.1) v.2) fun v (_ : Unit) => p v.1 v.2) :
    Test K p := by
  have ht : Total K fun i a => flag (p i a) := Total.pull h.bool
  exact (ht.pred (Primrec.eq.comp .id (.const true))).congr fun _ _ => flag_iff _

theorem t_act (hf : Total K F) (ha : TRed A K)
    (hh : Total K fun i (p : ℕ × Plan) => H i p.1 p.2)
    (hn : Known K N) :
    Total K fun i => act (F i) (A i) (H i) (N i) := by
  classical
  have hc : Test K fun i (p : Plan × Plan) => Can (F i) (A i) (H i) (N i) p.1 p.2 := by
    apply untag_test
    let D := fun p : I × Plan × Plan => K p.1
    let a := fun p : I × Plan × Plan => p.2
    have hk := TRed.unlabel D a
    have hv := Known.val D a
    exact t_can ((hf.derive Prod.fst).change hk) ((ha.derive Prod.fst).trans hk)
      ((hh.derive Prod.fst).change hk) (Known.map Primrec.fst hv) (Known.map Primrec.snd hv)
      ((hn.derive Prod.fst).change hk)
  have he := Total.rel Primrec.eq (Total.pr (pr_quota.comp (Primrec.snd (α := Plan))))
    (Total.map pr_quota hn.dup)
  have ho := (hh.pre (Primrec.snd.pair .fst)).pred (Primrec.eq.comp .id (.const none))
  have ht : Test K fun i u => Free (H i) (N i) u :=
    Test.allBound (R := fun i u t => quota t = quota (N i) → H i t u = none) hn.dup (he.imp ho)
  exact Total.branch ht.1 ht.2 (t_choose (p := fun i u => Can (F i) (A i) (H i) (N i) u)
    (Total.map (v := fun n => choices (width n)) (pr_choices.comp pr_width) hn.dup) hc) (Total.pr (.const none))

theorem t_moves (hf : Total K F) (ha : TRed A K) :
    Total K fun i (p : ℕ × Plan) => moves (F i) (A i) p.1 p.2 := by
  refine uniform_rec (f := fun i => moves (F i) (A i)) (d := none) ?_
  intro J π n D hk hn hh
  let H' := fun j t z => if t < n j then moves (F (π j)) (A (π j)) t z else none
  have ht := t_act (H := H') ((hf.derive π).change hk) ((ha.derive π).trans hk) hh hn
  refine ht.congr ?_
  intro j u
  rw [moves_eq]
  exact act_same (fun t ht => by funext z; simp [H',ht]) u


theorem part_num (h : TRed (fun i => part (A i) (B i) (N i)) K) : Known K N :=
  (Known.val (fun i => SumSet (A i) (restrictRows (B i) (N i))) N).change h

theorem part_left (h : TRed (fun i => part (A i) (B i) (N i)) K) : TRed A K :=
  (TRed.left A (fun i => restrictRows (B i) (N i))).trans ((TRed.unlabel _ N).trans h)

theorem part_right (h : TRed (fun i => part (A i) (B i) (N i)) K) :
    TRed (fun i => restrictRows (B i) (N i)) K :=
  (TRed.right A (fun i => restrictRows (B i) (N i))).trans ((TRed.unlabel _ N).trans h)

theorem t_fire (hf : Total K F) (ha : TRed A K) (hb : TRed B K) :
    Total K fun i => fire (F i) (A i) (B i) := by
  have hs : Total K fun i => snapshot (B i) :=
    Test.select (R := fun i (_ : ℕ) x => x ∈ B i) (Total.pr pr_width) (Test.pre hb .snd)
  exact (t_moves hf ha).comp ((Total.pr .id).pair hs)

theorem shrink (Z : RealSet) {j n : ℕ} (hj : j < n) :
    slice Z j = slice (restrictRows Z n) j := by
  ext x
  simp [slice,restrictRows,hj]

theorem t_dirs (hf : Total K F) (h : TRed (fun i => part (A i) (B i) (N i)) K) :
    Total K fun i => dirs (F i) (A i) (B i) (N i) := by
  have he := t_fire hf (part_left h) (part_right h)
  refine (Total.map pr_assign (((Total.pr .id).pair (part_num h).dup).pair he)).congr ?_
  intro i s
  exact congrFun (dirs_local (f := F i) (W := A i) (i := N i)
    (fun _ h' => shrink (B i) h')).symm s

theorem t_stage (hf : Total K F) (h : TRed (fun i => part (A i) (B i) (N i)) K) :
    Total K fun i => stage (F i) (A i) (B i) (N i) :=
  t_steps h (Total.pr Primrec.succ) (t_enum hf h) (t_dirs hf h)

theorem semi_slice (hf : Total K F) (h : TRed (fun i => part (A i) (B i) (N i)) K)
    (hv : ∀ i, Valid (F i) (A i) (B i)) :
    Semi K fun i x => x ∈ slice (B i) (N i) :=
  (t_output h (Total.pr Primrec.succ) (t_enum hf h) (t_dirs hf h)).congr
    (fun i _ => by rw [hv i])

theorem t_deadline {D : I → Advice} {T : I → ℕ}
    (hd : Total K D) (he : ∀ i, Ends (D i) (T i)) :
    Known (fun i => jump (K i)) T := by
  have hn := (hd.pred (Primrec.eq.comp .id (.const none))).not
  have hp := (Semi.ex ((Semi.pr (Primrec.nat_le.comp .fst .snd)).and
    (hn.1.comp (Primrec.snd (α := ℕ))))).byJump
  refine Semi.search (R := fun i (_ : Unit) n => ¬ ∃ t, n ≤ t ∧ ¬ D i t = none)
    (hp.2.comp .snd) (hp.not.2.comp .snd) ?_ ?_
  · rintro i _ ⟨s,hs,h'⟩
    exact h' ((he i).after _ hs)
  · intro i _ n hn'
    rcases (he i).last with hh|⟨k,l,hk,hl⟩
    · rw [hh]; exact Nat.zero_le _
    · rw [hk]
      exact Nat.lt_of_not_ge (fun h => hn' ⟨k,h,by simp [hl]⟩)

theorem actual_run (hv : Valid f W Z) (n : ℕ) :
    Run (part W Z n) (Target (part W Z n) f) (slice Z n) Nat.succ
      (fun s => stored (stage f W Z n s)) (fun s => (stage f W Z n s).2.1) (deadline f W Z n) := by
  rw [hv n]
  exact realize _ (fun _ _ h => Nat.succ_le_succ h) (hit_target _ _) (ends _ _ _ _)


theorem part_prev (h : TRed (fun i => part (A i) (B i) (N i+1)) K) :
    TRed (fun i => part (A i) (B i) (N i)) K := by
  have hn : Known K N := Known.map (f := Nat.pred) (x := fun i => N i+1) Primrec.pred (part_num h)
  have he : TRed (fun i => restrictRows (B i) (N i)) K := by
    refine Test.congr (t_restrict (part_right h) hn) ?_
    intro i x
    simp only [restrictRows,Set.mem_ofPred_eq]
    exact and_congr_right fun hx => and_iff_right (Nat.lt_succ_of_lt hx)
  exact ((part_left h).join he).labelled hn

theorem part_last (h : TRed (fun i => part (A i) (B i) (N i+1)) K) :
    TRed (fun i => slice (B i) (N i)) K := by
  have hn := part_num (part_prev h)
  refine ((part_right h).eval (Total.map₂ Primrec₂.natPair hn.dup (Total.pr .id))).congr ?_
  intro i x
  simp [slice,restrictRows]

theorem part_join (A B : I → RealSet) (N : I → ℕ) :
    TRed (fun i => SumSet (part (A i) (B i) (N i)) (slice (B i) (N i)))
      (fun i => part (A i) (B i) (N i+1)) :=
  (part_prev (TRed.refl _)).join (part_last (TRed.refl _))

theorem restrict_next (Z : RealSet) (n x : ℕ) :
    (x ∈ restrictRows Z n ∨ x.unpair.1 = n ∧ x.unpair.2 ∈ slice Z n) ↔
      x ∈ restrictRows Z (n+1) := by
  by_cases he : x.unpair.1 = n
  · subst n
    simp [restrictRows,slice]
  · have hn : x.unpair.1 < n+1 ↔ x.unpair.1 < n := by omega
    simp [restrictRows,he,hn]

theorem part_next (h : TRed (fun i => part (A i) (B i) (N i)) K)
    (hs : TRed (fun i => slice (B i) (N i)) K) :
    TRed (fun i => part (A i) (B i) (N i+1)) K := by
  have hn := part_num h
  have ht := Total.rel Primrec.eq (Total.pr pr_quota) hn.dup
  have hr : TRed (fun i => restrictRows (B i) (N i+1)) K :=
    (Test.or (part_right h) (ht.and (Test.pre hs (Primrec.snd.comp .unpair)))).congr
      (fun i => restrict_next (B i) (N i))
  exact ((part_left h).join hr).labelled (Known.map Primrec.succ hn)

theorem join_part (A B : I → RealSet) (N : I → ℕ) :
    TRed (fun i => part (A i) (B i) (N i+1))
      (fun i => SumSet (part (A i) (B i) (N i)) (slice (B i) (N i))) :=
  part_next (TRed.left _ _) (TRed.right _ _)

theorem semi_join (ha : Semi K fun i x => x ∈ A i) (hb : Semi K fun i x => x ∈ B i) :
    Semi K fun i x => x ∈ SumSet (A i) (B i) := by
  have he : Test K fun _ (x : ℕ) => x.unpair.1 = 0 :=
    Test.pr (Primrec.eq.comp pr_quota (.const 0))
  have hr := Primrec.snd.comp Primrec.unpair
  refine ((he.1.and (ha.comp hr)).or (he.2.and (hb.comp hr))).congr ?_
  intro i x
  by_cases hh : x.unpair.1 = 0 <;> simp [SumSet,hh]

theorem semi_label (ha : Semi K fun i x => x ∈ A i) (hn : Known K N) :
    Semi K fun i x => x ∈ label (A i) (N i) :=
  semi_join ha (Total.rel (r := Eq) Primrec.eq (Total.pr Primrec.id)
    (Total.map Primrec.encode hn.dup)).1

theorem semi_zero (ha : Semi K fun i x => x ∈ A i) (B : I → RealSet) :
    Semi K fun i x => x ∈ part (A i) (B i) 0 := by
  have he : Semi K fun i x => x ∈ restrictRows (B i) 0 :=
    (Semi.pr (Primrec.nat_lt.comp Primrec.id (.const 0))).congr (by simp [restrictRows])
  exact semi_label (semi_join ha he) (Total.pr (.const 0))

theorem t_zero (ha : TRed A K) (B : I → RealSet) :
    TRed (fun i => part (A i) (B i) 0) K := by
  have he : TRed (fun i => restrictRows (B i) 0) K :=
    (Test.pr (Primrec.nat_lt.comp Primrec.id (.const 0))).congr (by simp [restrictRows])
  exact (ha.join he).labelled (Total.pr (.const 0))

theorem semi_next (hf : Total K F) (h : TRed (fun i => part (A i) (B i) (N i)) K)
    (hv : ∀ i, Valid (F i) (A i) (B i)) :
    Semi K fun i x => x ∈ part (A i) (B i) (N i+1) := by
  have hn := part_num h
  have ht := Total.rel Primrec.eq (Total.pr pr_quota) hn.dup
  have hs := (semi_slice hf h hv).comp (Primrec.snd.comp .unpair)
  have hr : Semi K fun i x => x ∈ restrictRows (B i) (N i+1) :=
    ((part_right h).1.or (ht.1.and hs)).congr (fun i => restrict_next (B i) (N i))
  exact semi_label (semi_join (part_left h).1 hr) (Known.map Primrec.succ hn)


omit [Inhabited α] in
theorem cases_semi {p : I → α → Prop} (hn : Known K N)
    (hz : ∀ (J : Type) (π : J → I), (∀ j, N (π j) = 0) →
      Semi (fun j => K (π j)) (fun j => p (π j)))
    (hs : ∀ (J : Type) (π : J → I) (n : J → ℕ), (∀ j, N (π j) = n j + 1) →
      Semi (fun j => K (π j)) (fun j => p (π j))) :
    Semi K p := by
  let D := {i // N i = 0}
  let E := {i // N i ≠ 0}
  obtain ⟨g,hg,G⟩ := hz D Subtype.val Subtype.property
  obtain ⟨v,hv,V⟩ := hs E Subtype.val (fun i => (N i.val).pred)
    (fun i => (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero i.property)).symm)
  have h0 : Semi K fun i a => g a ∈ jump (K i) := ⟨g,hg,fun _ _ => Iff.rfl⟩
  have h1 : Semi K fun i a => v a ∈ jump (K i) := ⟨v,hv,fun _ _ => Iff.rfl⟩
  have ht : Test K fun i (_ : α) => N i = 0 :=
    Total.rel Primrec.eq hn.dup (Total.pr (.const 0))
  refine ((ht.1.and h0).or (ht.2.and h1)).congr ?_
  intro i a
  by_cases he : N i = 0
  · simpa [he] using (G ⟨i,he⟩ a).symm
  · simpa [he] using (V ⟨i,he⟩ a).symm

theorem decode_part {u : ℕ → ℕ → ℕ} {C : I → ℕ} (hu : Primrec₂ u)
    (hv : ∀ i, Valid (u (C i)) (A i) (B i)) (hc : Known K C)
    (hj : TRed (fun i => jump (part (A i) (B i) (N i+1))) K) :
    TRed (fun i => codeSet (part (A i) (B i) (N i)) (u (C i))) K := by
  let P := fun i => part (A i) (B i) (N i)
  let D := fun i => label (P i) (C i)
  have hp : TRed P D := TRed.unlabel P C
  have hf : Total D fun i => u (C i) :=
    Total.map₂ hu (Known.val P C).dup (Total.pr .id)
  have h0 : TRed (fun i => jump (P i)) K :=
    (part_prev (A := A) (B := B) (N := N) (TRed.refl _)).boost.trans hj
  have hd := (TRed.tag_jump P C).trans (h0.labelled hc)
  have ht := (t_deadline (t_dirs hf hp) (fun i => ends _ _ _ _)).change hd
  exact read_code ((part_join A B N).boost.trans hj) ht (fun i => actual_run (hv i) _)

theorem raise_part (hf : Primrec f) (hv : ∀ i, Valid f (A i) (B i))
    (hj : TRed (fun i => jump (part (A i) (B i) (N i))) K)
    (hc : TRed (fun i => codeSet (part (A i) (B i) (N i)) f) K) :
    TRed (fun i => jump (part (A i) (B i) (N i+1))) K := by
  let P := fun i => part (A i) (B i) (N i)
  have hp := TRed.refl P
  have ht := (t_deadline (t_dirs (Total.pr hf) hp) (fun i => ends _ _ _ _)).change hj
  have hy := ((semi_slice (Total.pr hf) hp hv).byJump).change hj
  have hb := upper_jump hf hj hy hc ht (t_stage (Total.pr hf) hp)
    (fun i => actual_run (hv i) _)
  exact (join_part A B N).boost.trans hb

theorem semi_hit (hf : Primrec f) (hv : ∀ i, Valid f (A i) (B i))
    (h : TRed (fun i => part (A i) (B i) (N i)) K) :
    Semi K fun i (_ : Unit) => N i ∈ jump (pack (A i) (B i)) := by
  have he := t_fire (Total.pr hf) (part_left h) (part_right h)
  have hh := Total.rel Primrec.eq (Total.pr pr_quota) (part_num h).dup
  have ht := he.pred (Primrec.eq.comp .id (.const none))
  refine (Semi.ex ((hh.and ht.not).1.comp (Primrec.snd (α := Unit)))).congr ?_
  intro i _
  rw [hit_iff (hv i)]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have eq : fire f (A i) (restrictRows (B i) (N i)) s = fire f (A i) (B i) s := by
    apply moves_dep
    intro j hj x hx
    have hjs := hj.le.trans (quota_le s)
    have h' : j < N i := hj.trans_le hs.le
    exact (picture hjs hx).trans ((Set.ext_iff.mp (shrink (B i) h').symm x).trans
      (picture hjs hx).symm)
  rw [eq]
  rfl

end


noncomputable def block (f : ℕ → ℕ) (W : RealSet) := part W (build f W)
noncomputable def whole (f : ℕ → ℕ) (W : RealSet) := pack W (build f W)
def twice (W : RealSet) := jump (jump W)

def Tracks (f : ℕ → ℕ) (W : RealSet) (n : ℕ) :=
  codeSet (block f W n) f = block f (twice W) n

theorem t_parameter {I : Type} {C : I → ℕ} {K : I → RealSet}
    {u : ℕ → ℕ → ℕ} (hu : Primrec₂ u) (hc : Known K C) :
    Total K fun i => u (C i) := Total.map₂ hu hc.dup (Total.pr .id)

theorem program_step {I : Type} {C N : I → ℕ} {A : I → RealSet}
    {u : ℕ → ℕ → ℕ} (hu : Primrec₂ u)
    (hi : ∀ i, ∀ m < N i, Tracks (u (C i)) (A i) m) :
    Semi (fun i => label (jump (block (u (C i)) (A i) (N i))) (C i))
      (fun i x => x ∈ block (u (C i)) (twice (A i)) (N i)) := by
  let P := fun i => block (u (C i)) (A i) (N i)
  let K := fun i => label (jump (P i)) (C i)
  have hc := Known.val (fun i => jump (P i)) C
  have hj := TRed.unlabel (fun i => jump (P i)) C
  have hn : Known K N := part_num ((TRed.up P).trans hj)
  refine cases_semi hn ?_ ?_
  · intro J π he
    have hw : TRed (fun j => jump (A (π j))) (fun j => K (π j)) :=
      ((part_left (A := A) (B := fun i => build (u (C i)) (A i)) (N := N)
        (TRed.refl P)).boost.trans hj).derive π
    have hh : Semi (fun j => jump (A (π j))) fun j x => x ∈ twice (A (π j)) :=
      ⟨id,.id,fun _ _ => Iff.rfl⟩
    refine (semi_zero (hh.change hw) (fun j => build (u (C (π j))) (twice (A (π j))))).congr ?_
    intro j x
    rw [he]
    rfl
  · intro J π n he
    have h : TRed (fun j => jump (block (u (C (π j))) (A (π j)) (n j+1))) (fun j => K (π j)) :=
      Test.congr (hj.derive π) (fun j x => by simp only [P,he])
    have hr := decode_part (N := n) hu (fun j => valid (u (C (π j))) (A (π j))) (hc.derive π) h
    have hp : TRed (fun j => block (u (C (π j))) (twice (A (π j))) (n j)) (fun j => K (π j)) := by
      refine Test.congr hr ?_
      intro j x
      have hh : n j < N (π j) := by rw [he]; exact Nat.lt_succ_self _
      exact Set.ext_iff.mp (hi (π j) _ hh) _
    have hh := semi_next (N := n) (t_parameter hu (hc.derive π)) hp
      (fun j => valid _ (twice (A (π j))))
    exact hh.congr fun j x => by rw [he]; rfl

-- 对编码程序取不动点。解读第 n 行的编码提供下一套构造的前 n 行，
-- 而这恰好足以枚举它的第 n 行。正确性只用到更小行号处的归纳假设。
theorem fixed_code : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ W n, Tracks f W n := by
  obtain ⟨u,hu,H⟩ := diagonalizer
  let J := {p : ℕ × RealSet × ℕ // ∀ m < p.2.2, Tracks (u p.1) p.2.1 m}
  let C := fun j : J => j.val.1
  let A := fun j : J => j.val.2.1
  let N := fun j : J => j.val.2.2
  obtain ⟨g,hg,G⟩ := program_step (C := C) (A := A) (N := N) hu (fun j => j.property)
  obtain ⟨v,hv,V⟩ := tag_program (α := ℕ)
  have ht := hv.comp ((Primrec.fst.comp .unpair).pair (hg.comp (Primrec.snd.comp .unpair)))
  obtain ⟨c,hc⟩ := H _ ht
  refine ⟨u c,hu.comp (.const c) .id,?_⟩
  intro W n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let j : J := ⟨(c,W,n),ih⟩
    unfold Tracks
    ext x
    change u c x ∈ jump (jump (block (u c) W n)) ↔ _
    refine (hc _ x).trans ?_
    simp only [Nat.unpair_pair]
    exact ((G j x).trans (V _ _ _)).symm

section
variable {I : Type} {K A : I → RealSet} {N : I → ℕ}

theorem get_block (h : TRed (fun i => whole f (A i)) K) (hn : Known K N) :
    TRed (fun i => block f (A i) (N i)) K :=
  t_part ((TRed.left A (fun i => build f (A i))).trans h)
    ((TRed.right A (fun i => build f (A i))).trans h) hn

theorem get_whole
    (h : ∀ (J : Type) (π : J → I) (n : J → ℕ) (D : J → RealSet),
      TRed (fun j => K (π j)) D → Known D n →
      TRed (fun j => block f (A (π j)) (n j)) D) :
    TRed (fun i => whole f (A i)) K := by
  have h0 := h I id (fun _ => 0) K (TRed.refl _) (Total.pr (.const 0))
  have h1 : TRed A K := part_left h0
  have h2 : TRed (fun i => build f (A i)) K := by
    apply untag_test
    let D := fun p : I × ℕ => K p.1
    let a := fun p : I × ℕ => p.2
    let n := fun p : I × ℕ => quota (a p)
    have hx := Known.val D a
    have hb := h _ Prod.fst (fun p => n p+1) _ (TRed.unlabel D a)
      (Known.map (f := fun x => quota x+1) (Primrec.succ.comp pr_quota) hx)
    have hr := part_last (N := n) hb
    exact (hr.eval (Total.map (Primrec.snd.comp .unpair) hx)).congr
      (fun p _ => by simp [slice,n,quota,a])
  exact h1.join h2


theorem get_block_jump (h : TRed (fun i => jump (whole f (A i))) K) (hn : Known K N) :
    TRed (fun i => jump (block f (A i) (N i))) K := by
  let X := fun i => whole f (A i)
  have hb := get_block (A := A) (f := f) (TRed.unlabel X N) (Known.val X N)
  exact hb.boost.trans ((TRed.tag_jump X N).trans (h.labelled hn))

theorem read_whole (hf : Primrec f) (ht : ∀ W n, Tracks f W n)
    (h : TRed (fun i => jump (whole f (A i))) K) :
    TRed (fun i => whole f (twice (A i))) K := by
  apply get_whole
  intro J π n D hk hn
  have hj := get_block_jump ((h.derive π).trans hk) (Known.map Primrec.succ hn)
  have hu : Primrec₂ fun (_ : ℕ) x => f x := hf.comp .snd
  have hd := decode_part (N := n) (C := fun _ => 0) hu
    (fun j => valid f (A (π j))) (Total.pr (.const 0)) hj
  exact Test.congr hd fun j x => Set.ext_iff.mp (ht (A (π j)) (n j)) x

theorem step_zero (h : TRed (fun i => whole f (twice (A i))) K) :
    TRed (fun i => jump (block f (A i) 0)) K := by
  have h2 : TRed (fun i => twice (A i)) K := part_left
    (get_block h (N := fun _ => 0) (Total.pr (.const 0)))
  have h1 : TRed (fun i => jump (A i)) K :=
    (TRed.up (fun i => jump (A i))).trans h2
  exact (t_zero (TRed.refl A) (fun i => build f (A i))).boost.trans h1

theorem step_succ (hf : Primrec f) (ht : ∀ W n, Tracks f W n)
    (h : TRed (fun i => whole f (twice (A i))) K) (hn : Known K N)
    (hp : TRed (fun i => jump (block f (A i) (N i))) K) :
    TRed (fun i => jump (block f (A i) (N i+1))) K := by
  have hc : TRed (fun i => codeSet (block f (A i) (N i)) f) K :=
    Test.congr (get_block h hn) fun i x => (Set.ext_iff.mp (ht (A i) (N i)) x).symm
  exact raise_part hf (fun i => valid f (A i)) hp hc

theorem compute_blocks (hf : Primrec f) (ht : ∀ W n, Tracks f W n)
    (h : TRed (fun i => whole f (twice (A i))) K) :
    Test K fun i (p : ℕ × ℕ) => p.2 ∈ jump (block f (A i) p.1) := by
  let val := fun i n x => flag (x ∈ jump (block f (A i) n))
  have hh : Total K fun i (p : ℕ × ℕ) => val i p.1 p.2 := by
    refine uniform_rec (f := val) (d := false) ?_
    intro J π n D hk hn hp
    have hb := (h.derive π).trans hk
    apply cases_semi hn
    · intro E ρ he
      have h0 := step_zero (hb.derive ρ)
      exact Semi.congr (Test.bool h0) fun j p => by simp [val,he]
    · intro E ρ m he
      have hm : Known (fun j => D (ρ j)) m := by
        have ha := Known.map Primrec.pred (hn.derive ρ)
        exact Total.congr ha (fun j _ => by simp [he])
      have hv := (hp.derive ρ).comp (hm.dup.pair (Total.pr (Primrec.id (α := ℕ))))
      have hr : TRed (fun j => jump (block f (A (π (ρ j))) (m j))) (fun j => D (ρ j)) := by
        refine (hv.pred (Primrec.eq.comp .id (.const true))).congr ?_
        intro j x
        simp [he,val]
      have hs := step_succ hf ht (hb.derive ρ) hm hr
      exact Semi.congr (Test.bool hs) fun j p => by simp [val,he]
  exact (hh.pred (Primrec.eq.comp .id (.const true))).congr fun _ _ => flag_iff _

theorem row_test {D : I → ℕ → RealSet}
    (hb : Test K fun i (p : ℕ × ℕ) => p.2 ∈ D i p.1) :
    TRed (fun p : I × ℕ => D p.1 p.2) (fun p => label (K p.1) p.2) := by
  let a := fun p : I × ℕ => p.2
  let L := fun p : I × ℕ => K p.1
  have h := (hb.derive (Prod.fst (β := ℕ))).change (TRed.unlabel L a)
  exact h.eval ((Known.val L a).dup.pair (Total.pr .id))

theorem at_block (hf : Primrec f)
    (h : TRed (fun i => jump (block f (A i) (N i))) K) :
    Test K fun i (_ : Unit) => N i ∈ jump (whole f (A i)) := by
  let P := fun i => part (A i) (build f (A i)) (N i)
  have hh := semi_hit (N := N) hf (fun i => valid f (A i)) (TRed.refl P)
  exact hh.byJump.change h

theorem compute_whole (hf : Primrec f) (ht : ∀ W n, Tracks f W n)
    (h : TRed (fun i => whole f (twice (A i))) K) :
    TRed (fun i => jump (whole f (A i))) K := by
  apply untag_test
  have hj := row_test (D := fun i n => jump (block f (A i) n)) (compute_blocks hf ht h)
  exact at_block (A := fun p : I × ℕ => A p.1) (N := Prod.snd) hf hj

end


def Represents (r : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :=
  ∀ X n, Layers r X (n+1) = block f (jump X) n

theorem make_layers (hf : Primrec f) : ∃ r, Primrec₂ r ∧ Represents r f := by
  have he : Semi (fun X : RealSet => X) fun X x => x ∈ jump X :=
    ⟨id,.id,fun _ _ => Iff.rfl⟩
  obtain ⟨a,ha,Ha⟩ := semi_zero he (fun X => build f (jump X))
  let P := fun p : RealSet × ℕ => block f p.1 p.2
  obtain ⟨b,hb,Hb⟩ := semi_next (N := Prod.snd) (Total.pr hf) (TRed.refl P)
    (fun p => valid f p.1)
  let r := fun (n x : ℕ) => if n = 0 then a x else b x
  have hr : Primrec₂ r :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0)) (ha.comp .snd) (hb.comp .snd)
  refine ⟨r,hr,?_⟩
  intro X n
  induction n with
  | zero =>
    ext x
    exact (Ha X x).symm
  | succ n ih =>
    rw [Layers,ih]
    ext x
    exact (Hb (jump X,n) x).symm

variable {r : ℕ → ℕ → ℕ}

theorem whole_le (hr : Represents r f) :
    TRed (fun X => whole f (jump X)) (extension r) := by
  apply get_whole
  intro J π n D hk hn
  have hv := hk.eval (Total.map₂ Primrec₂.natPair (Total.map Primrec.succ hn.dup)
    (Total.pr Primrec.id))
  refine hv.congr ?_
  intro j x
  exact (row _ _ _).trans (Set.ext_iff.mp (hr (π j) (n j)) x)

theorem layers_le (hr : Represents r f) :
    TRed (extension r) (fun X => whole f (jump X)) := by
  let K := fun X => whole f (jump X)
  have h := TRed.refl K
  have hw : TRed jump K := (TRed.left jump (fun X => build f (jump X))).trans h
  have hx : TRed id K := (TRed.up id).trans hw
  have hb : Test K fun X (p : ℕ × ℕ) => p.2 ∈ block f (jump X) p.1 := by
    apply untag_test
    let a := fun p : RealSet × ℕ × ℕ => p.2
    let D := fun p : RealSet × ℕ × ℕ => K p.1
    have ha := Known.val D a
    have hh := get_block (A := fun p => jump p.1) (f := f) (TRed.unlabel D a)
      (Known.map Primrec.fst ha)
    exact hh.eval (Total.map Primrec.snd ha)
  have ht : Test K fun _ x => quota x = 0 :=
    Test.pr (Primrec.eq.comp pr_quota (.const 0))
  have hz := Test.pre hx (Primrec.snd.comp .unpair)
  have hs := hb.pre ((Primrec.pred.comp pr_quota).pair (Primrec.snd.comp .unpair))
  refine ((ht.and hz).or (ht.not.and hs)).congr ?_
  intro X x
  change ((quota x = 0 ∧ x.unpair.2 ∈ X) ∨
    (¬ quota x = 0 ∧ x.unpair.2 ∈ block f (jump X) (quota x).pred)) ↔
      x.unpair.2 ∈ Layers r X (quota x)
  cases hq : quota x with
  | zero => simp [Layers]
  | succ n => simp [hr X n]

theorem accelerate :
    ∃ r : ℕ → ℕ → ℕ, Primrec₂ r ∧
      TRed (fun X => jump (extension r X)) (fun X => extension r (twice X)) ∧
      TRed (fun X => extension r (twice X)) (fun X => jump (extension r X)) := by
  obtain ⟨f,hf,ht⟩ := fixed_code
  obtain ⟨r,hr,h⟩ := make_layers hf
  have h1 := whole_le h
  have h2 := layers_le h
  refine ⟨r,hr,?_,?_⟩
  · exact h2.boost.trans (compute_whole (A := jump) hf ht (h1.derive twice))
  · exact (h2.derive twice).trans (read_whole hf ht h1.boost)

-- 若 J(X) 能由 X 的第 d 次跳跃计算，迭代 d+1 次后，
-- X 的第 2d+2 次跳跃就能由第 2d+1 次跳跃计算，矛盾。
theorem strict_extension
    (h : TRed (fun X => extension r (twice X)) (fun X => jump (extension r X)))
    (X : RealSet) : ¬ ArithLe (extension r X) X := by
  rintro ⟨d,hd⟩
  have hh (i : ℕ) : TuringLe (extension r (jump^[2*i] X)) (jump^[d+i] X) := by
    induction i with
    | zero => simpa using hd
    | succ i ih =>
      rw [show 2*(i+1) = 2 + 2*i by omega,Function.iterate_add_apply,
        show d+(i+1) = d+i+1 by omega,Function.iterate_succ_apply' jump (d+i) X]
      exact turing_trans (h.atIndex _) (jump_turing ih).turing
  have hb := turing_trans (base_extension r _).turing (hh (d+1))
  rw [show 2*(d+1) = d+(d+1)+1 by omega,Function.iterate_succ_apply'] at hb
  exact diagonal (jump (jump^[d+(d+1)] X)) (jump_turing hb)

theorem even_rows (B : ℕ → RealSet) : Red (rows fun n => B (2*n)) (rows B) := by
  refine ⟨_,Primrec₂.natPair.comp (Primrec.nat_mul.comp (.const 2) pr_quota)
    (Primrec.snd.comp .unpair),?_⟩
  intro p
  exact (row B (2*p.unpair.1) p.unpair.2).symm

theorem above_extension (hr : Primrec₂ r)
    (h : TRed (fun X => jump (extension r X)) (fun X => extension r (twice X)))
    (X : RealSet) : ArithLe (omegaJump (extension r X)) (omegaJump X) := by
  let B := fun i : ℕ => extension r (jump^[2*i] X)
  have h1 : Red (rows B) (rows fun n => extension r (jump^[n] X)) :=
    even_rows (fun n => extension r (jump^[n] X))
  have h2 : Red (omegaJump (extension r X)) (rows (fun n => jump (B n))) := by
    obtain ⟨v,hv,H⟩ := h.jumpMap
    refine tower_omega (B := fun n => jump (B n)) (up (extension r X)) ⟨fun _ x => v x,hv.comp .snd,?_⟩
    intro i x
    unfold B
    rw [show 2*(i+1) = 2 + 2*i by omega,Function.iterate_add_apply]
    exact H _ _
  exact arith_iff.mpr ⟨1, (h2.trans (rows_jump B)).trans (h1.trans (all_layers hr X)).lift⟩

end Fusion

end ArithmeticConstruction

open ArithmeticConstruction

theorem OMA.solution : type_of% @OMA.S_mo_481051.main := by
  obtain ⟨r,hr,h1,h2⟩ := Fusion.accelerate
  let X := Coding.root r
  have hc := Coding.completion hr
  have hx : ArithLe X (omegaJump ∅) := arith_trans ⟨0,(base_extension r X).turing⟩ hc.2
  refine ⟨X,⟨hx,fun he => Fusion.strict_extension h2 X (arith_trans hc.2 he)⟩,
    ⟨0,(mono_omega hx).turing⟩,?_⟩
  exact arith_trans ⟨0,(mono_omega hc.1).turing⟩ (Fusion.above_extension hr h1 X)

