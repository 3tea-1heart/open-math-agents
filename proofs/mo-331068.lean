import OMAStatements.S_mo_331068
import Mathlib

-- Problem: mo-331068
-- Upstream: https://mathoverflow.net/questions/331068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_331068
namespace OMA.Aux_mo_331068
variable {L : Lang} {M : Struct L} {A S : M.Dom → Prop} {n : ℕ}

lemma ec {α β : Type} (f : α → β) (x : α) (a : Fin n → α) :
    (fun i => f (envCons x a i)) = envCons (f x) (fun i => f (a i)) :=
  funext (Fin.cases rfl fun _ => rfl)

lemma emb {N : Struct L} (f : N.Dom → M.Dom) (hi : Function.Injective f)
    (hc : ∀ c, f (N.constInterp c) = M.constInterp c)
    (hr : ∀ {k} (r : L.Rel k) v, M.relInterp r (fun i => f (v i)) ↔ N.relInterp r v)
    (he : ∀ {n} (p : Formula L (n+1)) (a : Fin n → N.Dom),
      (∃ x, Sat M p (envCons x (fun i => f (a i)))) → ∃ y, Sat M p (envCons (f y) (fun i => f (a i))))
    (p : Formula L n) (a) : Sat M p (fun i => f (a i)) ↔ Sat N p a := by
  have et {m} (a : Fin m → N.Dom) (t : Term L m) :
      evalTerm M (fun i => f (a i)) t = f (evalTerm N a t) := by
    cases t; exacts [rfl,(hc _).symm]
  induction p with
  | ex p ih =>
    refine ⟨fun h => ?_,fun ⟨y,h⟩ => ⟨f y,ec f y a ▸ (ih _).2 h⟩⟩
    obtain ⟨y,hy⟩ := he p a h
    exact ⟨y,(ih _).1 (ec f y a ▸ hy)⟩
  | _ => simp only [*,Sat,hi.eq_iff]

lemma tv : ElemSub M S ↔ TVTest M S := by
  refine ⟨fun ⟨hc,h⟩ => ⟨hc,fun p a ha he => ?_⟩,fun ⟨hc,h⟩ => ⟨hc,fun p a => ?_⟩⟩
  · let b : _ → Subtype S := fun i => ⟨a i,ha i⟩
    obtain ⟨x,hx⟩ := (h (.ex p) b).2 he
    exact ⟨x.1,x.2,ec Subtype.val x b ▸ (h p _).1 hx⟩
  · refine (emb (N := subStruct M S hc) Subtype.val Subtype.val_injective (fun _ => rfl)
      (fun _ _ => .rfl) (fun p a he => ?_) p a).symm
    obtain ⟨x,hx,hp⟩ := h p _ (fun i => (a i).2) he
    exact ⟨⟨x,hx⟩,hp⟩

lemma auto (s : Aut M) (p : Formula L n) (a : Fin n → M.Dom) :
    Sat M p (fun i => s.toFun (a i)) ↔ Sat M p a :=
  emb s.toFun (Function.LeftInverse.injective s.left_inv) s.map_const s.map_rel
    (fun _ _ ⟨x,hx⟩ => ⟨s.invFun x,by rwa [s.right_inv]⟩) p a

lemma fixed (s : Aut M) (hs : ∀ a, A a → s.toFun a = a)
    (b) (hb : InDcl M A b) : s.toFun b = b := by
  obtain ⟨k,p,a,ha,h,u⟩ := hb
  apply u
  simpa only [ec, funext (fun i => hs _ (ha i))] using (auto s p _).mpr h

variable {X : Type}
def Rep (M : Struct L) (v : Fin n → X → M.Dom) (f : X → M.Dom) :=
  ∃ t : Term L n, ∀ x, evalTerm M (fun i => v i x) t = f x

def D (M : Struct L) (A : M.Dom → Prop) (v : Fin n → X → M.Dom) (P : X → Prop) :=
  ∃ B : Set M.Dom, B.Finite ∧ (∀ b ∈ B, A b) ∧
    ∀ {m} (w : Fin m → X → M.Dom), (∀ i, Rep M w (v i)) →
      (∀ b ∈ B, Rep M w (fun _ => b)) →
      ∃ p : Formula L m, ∀ x, Sat M p (fun i => w i x) ↔ P x

variable {v : Fin n → X → M.Dom} {P Q : X → Prop}

lemma negD (h : D M A v P) : D M A v (fun x => ¬ P x) :=
  let ⟨B,hf,ha,h⟩ := h
  ⟨B,hf,ha,fun w hw hb => let ⟨p,hp⟩ := h w hw hb; ⟨.not p,fun x => not_congr (hp x)⟩⟩

lemma andD (h : D M A v P) (g : D M A v Q) : D M A v (fun x => P x ∧ Q x) :=
  let ⟨B,hf,ha,h⟩ := h
  let ⟨C,cf,ca,g⟩ := g
  ⟨B ∪ C,hf.union cf,fun b hb => hb.elim (ha b) (ca b),fun w hw hb =>
    let ⟨p,hp⟩ := h w hw fun b bh => hb b (.inl bh)
    let ⟨q,hq⟩ := g w hw fun b bh => hb b (.inr bh)
    ⟨.and p q,fun x => and_congr (hp x) (hq x)⟩⟩

def up {T : Type} (v : Fin n → X → T) (i : Fin (n+1)) (z : T × X) : T :=
  envCons z.1 (fun j => v j z.2) i

lemma exD {R : M.Dom × X → Prop} (h : D M A (up v) R) :
    D M A v (fun x => ∃ y, R (y,x)) :=
  let ⟨B,hf,ha,h⟩ := h
  ⟨B,hf,ha,fun w hw hb => by
    have liftR {f} : Rep M w f → Rep M (up w) (fun x => f x.2)
      | ⟨.var i,ht⟩ => ⟨.var i.succ,fun x => ht x.2⟩
      | ⟨.const c,ht⟩ => ⟨.const c,fun x => ht x.2⟩
    obtain ⟨p,hp⟩ := h (up w) (Fin.cases ⟨.var 0,fun _ => rfl⟩ fun i => liftR (hw i))
      fun b bh => liftR (hb b bh)
    exact ⟨.ex p,fun x => exists_congr fun y => hp (y,x)⟩⟩

def Good (M : Struct L) (A : M.Dom → Prop) (v : Fin n → X → M.Dom) (f : X → M.Dom) :=
  (∃ i, v i = f) ∨ (∃ b, A b ∧ (fun _ => b) = f) ∨
    ∃ c, (fun _ => M.constInterp c) = f

lemma liftG {f} (h : Good M A v f) : Good M A (up v) (fun x => f x.2) := by
  rcases h with ⟨i,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨c,rfl⟩
  · exact .inl ⟨i.succ,rfl⟩
  · exact .inr (.inl ⟨b,hb,rfl⟩)
  · exact .inr (.inr ⟨c,rfl⟩)

lemma atomic {k} (f : Fin k → X → M.Dom) (hf : ∀ i, Good M A v (f i))
    (h : ∀ {m} (w : Fin m → X → M.Dom), (∀ i, Rep M w (f i)) →
      ∃ p : Formula L m, ∀ x, Sat M p (fun i => w i x) ↔ P x) : D M A v P := by
  obtain e | ⟨⟨x⟩⟩ := isEmpty_or_nonempty X
  · exact ⟨∅,Set.finite_empty,nofun,fun _ _ _ => ⟨.ex (.eq (.var 0) (.var 0)),isEmptyElim⟩⟩
  refine ⟨{b | A b ∧ ∃ i, (fun _ => b) = f i},(Set.finite_range (f · x)).subset
    fun _ ⟨_,i,e⟩ => ⟨i,(congrFun e x).symm⟩,fun _ h => h.1,fun w hw hb => h w fun i => ?_⟩
  rcases hf i with ⟨j,hj⟩ | ⟨b,ab,eb⟩ | ⟨c,hc⟩
  · exact hj ▸ hw j
  · exact eb ▸ hb b ⟨ab,i,eb⟩
  · exact hc ▸ ⟨.const c,fun _ => rfl⟩

lemma eqD {f g} (hf : Good M A v f) (hg : Good M A v g) : D M A v (fun x => f x = g x) :=
  atomic ![f,g] (Fin.forall_fin_two.2 ⟨hf,hg⟩) fun _ hw =>
    let ⟨t,ht⟩ := hw 0
    let ⟨u,hu⟩ := hw 1
    ⟨.eq t u,fun x => by rw [Sat,ht,hu]; rfl⟩

lemma form {K : Lang} (κ : K.Const → M.Dom) (r : ∀ {k}, K.Rel k → L.Rel k)
    (hc : ∀ c, Good M A v (fun _ => κ c))
    {k} (p : Formula K k) (a : Fin k → X → M.Dom) (ha : ∀ i, Good M A v (a i)) :
    D M A v (fun x => Sat ⟨M.Dom,fun s => M.relInterp (r s),κ⟩ p (fun i => a i x)) := by
  let N : Struct K := ⟨M.Dom,fun s => M.relInterp (r s),κ⟩
  have term {Y : Type} {m l} (u : Fin m → Y → M.Dom) (b : Fin l → Y → M.Dom)
      (bc : ∀ c, Good M A u (fun _ => κ c)) (bh : ∀ i, Good M A u (b i)) (t : Term K l) :
      Good M A u (fun x => evalTerm N (fun i => b i x) t) := by
    cases t; exacts [bh _,bc _]
  induction p generalizing X n with
  | eq t u => exact eqD (term v a hc ha t) (term v a hc ha u)
  | rel s ts =>
    exact atomic _ (fun i => term v a hc ha (ts i)) fun w hw => ⟨.rel (r s) fun i => (hw i).choose,
      fun x => iff_of_eq (congrArg (M.relInterp (r s)) (funext fun i => (hw i).choose_spec x))⟩
  | not _ ih => exact negD (ih hc a ha)
  | and _ _ i j => exact andD (i hc a ha) (j hc a ha)
  | ex p ih =>
    exact (exD (ih (fun c => liftG (hc c)) (up a)
      (Fin.cases (.inl ⟨0,rfl⟩) fun i => liftG (ha i))) :)

lemma satC {k} (p : Formula L (k+1)) (y) (a : Fin k → X → M.Dom) (hy : Good M A v y)
    (ha : ∀ i, Good M A v (a i)) : D M A v (fun z => Sat M p (envCons (y z) (a · z))) :=
  form M.constInterp (fun s => s) (fun c => .inr (.inr ⟨c,rfl⟩)) p
    (fun i z => envCons (y z) (a · z) i) (Fin.cases hy ha)

abbrev U (M : Struct L) (A : M.Dom → Prop) (P : M.Dom → Prop) :=
  D M A (fun _ : Fin 1 => id) P

lemma realize {R} (h : U M A R) :
    ∃ (k : ℕ) (p : Formula L (k+1)) (a : Fin k → M.Dom), (∀ i, A (a i)) ∧
      ∀ x, Sat M p (envCons x a) ↔ R x := by
  obtain ⟨B,hf,ha,h⟩ := h
  obtain ⟨k,e,rfl⟩ := hf.fin_embedding
  obtain ⟨p,hp⟩ := h (fun i x => envCons x e i) (fun _ => ⟨.var 0,fun _ => rfl⟩)
    fun _ ⟨i,hi⟩ => ⟨.var i.succ,fun _ => hi⟩
  exact ⟨_,p,e,fun i => ha _ ⟨i,rfl⟩,hp⟩

def Cl (M : Struct L) (A : M.Dom → Prop) (d : Prop) (x : M.Dom) :=
  ∃ (k : ℕ) (p : Formula L (k+1)) (a : Fin k → M.Dom), (∀ i, A (a i)) ∧ Sat M p (envCons x a) ∧
    {y | Sat M p (envCons y a)}.Finite ∧ (d → ∀ y, Sat M p (envCons y a) → y = x)

lemma acl {x} : Cl M A False x ↔ InAcl M A x :=
  ⟨fun ⟨k,p,a,ha,hx,hf,_⟩ => ⟨k,p,a,hf.toFinset.toList,ha,hx,fun y hy => by simpa⟩,
    fun ⟨k,p,a,B,ha,hx,hb⟩ => ⟨k,p,a,ha,hx,B.finite_toSet.subset hb,False.elim⟩⟩

lemma dcl {x} : Cl M A True x ↔ InDcl M A x :=
  ⟨fun ⟨k,p,a,ha,hx,_,hu⟩ => ⟨k,p,a,ha,hx,hu trivial⟩,
    fun ⟨k,p,a,ha,hx,hu⟩ => ⟨k,p,a,ha,hx,(Set.finite_singleton x).subset hu,fun _ => hu⟩⟩

lemma cst (c) : InDcl M A (M.constInterp c) :=
  ⟨0,.eq (.var 0) (.const c),nofun,nofun,rfl,fun _ h => h⟩

lemma base (x) (h : A x) : InDcl M A x :=
  ⟨1,.eq (.var 0) (.var 1),fun _ => x,fun _ => h,rfl,fun _ h => h⟩

lemma incl (x) (h : InDcl M A x) : InAcl M A x :=
  let ⟨k,p,a,ha,hx,hu⟩ := h
  ⟨k,p,a,[x],ha,hx,fun y hy => List.mem_singleton.2 (hu y hy)⟩

lemma mono {d x} (h : ∀ a, A a → S a) (hx : Cl M A d x) : Cl M S d x :=
  let ⟨k,p,a,ha,h'⟩ := hx
  ⟨k,p,a,fun i => h _ (ha i),h'⟩

lemma cnt {α : Type} {R : α → Prop} {k : ℕ} : {y | R y}.encard ≤ ↑(k+1) ↔
    ¬ ∃ y, R y ∧ ¬ {z | R z ∧ z ≠ y}.encard ≤ k := by
  simp only [not_exists,not_and,not_not,Nat.cast_add_one]
  have h (y) (hy : R y) : {z | R z ∧ z ≠ y}.encard + 1 = {y | R y}.encard :=
    Set.encard_sdiff_singleton_add_one (s := {y | R y}) hy
  refine ⟨fun H y hy => (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h y hy ▸ H),fun H => ?_⟩
  obtain e | ⟨y,hy⟩ := {y | R y}.eq_empty_or_nonempty
  · simp [e]
  · exact h y hy ▸ add_le_add (H y hy) le_rfl

lemma smallD (k : ℕ) (R : X → M.Dom → Prop)
    (h : ∀ {Y : Type} {m} (w : Fin m → Y → M.Dom) (g : Y → X),
      (∀ i, Good M A w (fun z => v i (g z))) →
      ∀ f, Good M A w f → D M A w (fun z => R (g z) (f z))) :
    D M A v (fun z => {y | R z y}.encard ≤ k) := by
  induction k generalizing X n <;>
    have hr := h (up v) Prod.snd (fun i => .inl ⟨i.succ,rfl⟩) Prod.fst (.inl ⟨0,rfl⟩)
  case zero => simpa [Set.eq_empty_iff_forall_notMem] using negD (exD hr)
  case succ k ih =>
    simp only [cnt]
    exact negD (exD (andD hr (negD (ih (v := up v) (fun z y => R z.2 y ∧ y ≠ z.1)
      fun w g hg f hf => andD (h w (fun z => (g z).2) (fun i => hg i.succ) f hf)
        (negD (eqD hf (hg 0)))))))

lemma remove {d b x} (hb : Cl M A d b) (hx : Cl M (fun z => z = b ∨ A z) d x) :
    Cl M A d x := by
  classical
  obtain ⟨m,q,c,hc,qb,qf,qu⟩ := hb
  obtain ⟨k,p,a,ha,px,pf,pu⟩ := hx
  let F (t y : M.Dom) := Sat M p (envCons y (fun i => if a i = b then t else a i))
  have e i : (if a i = b then b else a i) = a i := ite_eq_right_iff.2 Eq.symm
  have fe : F b = fun y => Sat M p (envCons y a) := by simp only [F,e]
  have fd {Y : Type} {m} {w : Fin m → Y → M.Dom} {t y}
      (ht : Good M A w t) (hy : Good M A w y) : D M A w (fun z => F (t z) (y z)) :=
    satC p y (fun i z => if a i = b then t z else a i) hy fun i => by
      split_ifs with h
      exacts [ht,.inr (.inl ⟨_,(ha i).resolve_left h,rfl⟩)]
  let C (t : M.Dom) := Sat M q (envCons t c) ∧ {y | F t y}.encard ≤ ({y | F b y}.ncard : ℕ)
  have cb : C b := ⟨qb,by rw [fe]; exact pf.cast_ncard_eq.ge⟩
  let w := up (fun _ : Fin 1 => @id M.Dom)
  have ht : Good M A w Prod.fst := .inl ⟨0,rfl⟩
  have cd : D M A w (fun z => C z.1) :=
    andD (satC q _ (fun i _ => c i) ht fun i => .inr (.inl ⟨_,hc i,rfl⟩))
      (smallD (v := w) _ (fun z => F z.1) fun _ _ hg _ hy => fd (hg 0) hy)
  obtain ⟨_,r,g,hg,hr⟩ := realize (exD (andD cd (fd (y := Prod.snd) ht (.inl ⟨1,rfl⟩))))
  refine ⟨_,r,g,hg,(hr _).2 ⟨b,cb,by rwa [fe]⟩,?_,fun hd y hy => ?_⟩
  · have cf : {t | C t}.Finite := qf.subset fun _ h => h.1
    simp only [hr]
    exact (cf.biUnion fun t h => Set.finite_of_encard_le_coe h.2).subset
      fun y ⟨t,hc,hy⟩ => Set.mem_biUnion hc hy
  · obtain ⟨t,hc,hy⟩ := (hr _).1 hy
    rw [qu hd t hc.1,fe] at hy
    exact pu hd y hy

lemma transCl {d x} (hx : Cl M (Cl M A d) d x) : Cl M A d x := by
  obtain ⟨k,p,a,ha,h⟩ := hx
  have aux (T : Set M.Dom) (fin : T.Finite) : (∀ t ∈ T, Cl M A d t) →
      Cl M (fun z => z ∈ T ∨ A z) d x → Cl M A d x := by
    induction T, fin using Set.Finite.induction_on with
    | empty => exact fun _ => mono fun _ h => h.resolve_left id
    | @insert b s _ _ ih =>
      exact fun sub h => ih (fun t ht => sub t (.inr ht))
        (remove (mono (fun _ => .inr) (sub b (.inl rfl))) (mono (fun _ => or_assoc.1) h))
  exact aux _ (Set.finite_range a) (Set.forall_mem_range.2 ha) ⟨k,p,a,fun i => .inl ⟨i,rfl⟩,h⟩

lemma acmono (h : ∀ z, A z → S z) (x) (hx : InAcl M A x) : InAcl M S x :=
  acl.mp (mono h (acl.mpr hx))

lemma acbase (x) (h : A x) : InAcl M A x := incl _ (base _ h)

lemma acac (x) : InAcl M (InAcl M A) x ↔ InAcl M A x :=
  ⟨fun h => acl.mp (transCl (mono (fun _ hz => acl.mpr hz) (acl.mpr h))),acbase x⟩

lemma dcdc (x) : InDcl M (InDcl M A) x ↔ InDcl M A x :=
  ⟨fun h => dcl.mp (transCl (mono (fun _ hz => dcl.mpr hz) (dcl.mpr h))),base x⟩

lemma closed (h : ElemSub M S) (x) : InAcl M S x ↔ S x := by
  refine ⟨fun ⟨k,p,a,B,ha,hx,hb⟩ => of_not_not fun hn => ?_,acbase _⟩
  have hR : U M S (fun y => Sat M p (envCons y a)) :=
    satC p _ (fun i _ => a i) (.inl ⟨0,rfl⟩) fun i => .inr (.inl ⟨_,ha i,rfl⟩)
  have aux (T : Set M.Dom) (fin : T.Finite) : (∀ t ∈ T, S t) →
      U M S (fun y => Sat M p (envCons y a) ∧ y ∉ T) := by
    induction T, fin using Set.Finite.induction_on with
    | empty => simpa
    | @insert b s _ _ ih =>
      intro sub
      have := andD (ih fun t ht => sub t (.inr ht))
        (negD (eqD (.inl ⟨0,rfl⟩) (.inr (.inl ⟨b,sub b (.inl rfl),rfl⟩))))
      simpa [and_assoc,and_comm,and_left_comm] using this
  obtain ⟨_,q,c,hc,hq⟩ := realize (aux {t | Sat M p (envCons t a) ∧ S t}
    (B.finite_toSet.subset fun _ ht => hb _ ht.1) fun _ ht => ht.2)
  obtain ⟨y,sy,hy⟩ := (tv.1 h).2 q c hc ⟨x,(hq _).2 ⟨hx,fun ht => hn ht.2⟩⟩
  exact ((hq _).1 hy).2 ⟨((hq _).1 hy).1,sy⟩

lemma strong (h : IsStronglyMinimal M) (hi : IsInfinite (InAcl M (fun _ => False))) :
    HasAlgSkolem M := fun T => by
  refine tv.2 ⟨fun c => incl _ (cst c),fun p a ha ⟨x,hx⟩ => ?_⟩
  obtain ⟨B,hb⟩ | ⟨B,hb⟩ := h.2 p a
  · exact ⟨x,(acac _).1 ⟨_,p,a,B,ha,hx,hb⟩,hx⟩
  · obtain ⟨y,hy,hn⟩ := hi B
    exact ⟨y,acmono (fun _ => False.elim) _ hy,not_imp_comm.1 (hb y) hn⟩

lemma infRange {α : Type} (f : ℕ → α) (hf : Function.Injective f) {P : α → Prop}
    (h : ∀ i, P (f i)) : IsInfinite P := fun B => by
  obtain ⟨_,⟨i,rfl⟩,hb⟩ := (Set.infinite_range_of_injective hf).exists_notMem_finite B.finite_toSet
  exact ⟨_,h i,hb⟩

lemma expand (M : Struct L) (c : ℕ → M.Dom) (h : IsStronglyMinimal M)
    (hc : Function.Injective c) :
    IsStronglyMinimal (expandStruct M c) ∧ HasAlgSkolem (expandStruct M c) := by
  have hs : IsStronglyMinimal (expandStruct M c) := by
    refine ⟨h.1,fun p a => ?_⟩
    have hu : U M (fun _ => True) (fun x => Sat (expandStruct M c) p (envCons x a)) :=
      form (M := M) (expandStruct M c).constInterp (fun s => s) (fun _ => .inr (.inl ⟨_,trivial,rfl⟩)) p
        (fun i x => envCons x a i) (Fin.cases (.inl ⟨0,rfl⟩) fun _ => .inr (.inl ⟨_,trivial,rfl⟩))
    obtain ⟨m,q,b,_,hq⟩ := realize hu
    have hh := h.2 q b
    simp only [hq] at hh
    exact hh
  exact ⟨hs,strong hs (infRange c hc fun i => incl _ (cst (M := expandStruct M c) (Sum.inr i)))⟩

def emptyLang : Lang := ⟨fun _ => Empty,Empty⟩
def eqModel (α : Type) : Struct emptyLang := ⟨α,nofun,nofun⟩

def perm {α : Type} (e : Equiv.Perm α) : Aut (eqModel α) :=
  ⟨e,e.symm,e.left_inv,e.right_inv,nofun,nofun⟩

lemma moveNat (p : Formula emptyLang (n+1)) (a : Fin n → ℕ) (x y : ℕ)
    (hx : ∀ i, a i ≠ x) (hy : ∀ i, a i ≠ y)
    (h : Sat (eqModel ℕ) p (envCons x a)) : Sat (eqModel ℕ) p (envCons y a) := by
  have hh : Sat (eqModel ℕ) p (fun i => Equiv.swap x y (envCons x a i)) :=
    (auto (perm (Equiv.swap x y)) p _).2 h
  rwa [ec (Equiv.swap x y),Equiv.swap_apply_left,
    funext fun i => Equiv.swap_apply_of_ne_of_ne (hx i) (hy i)] at hh

lemma natStrong : IsStronglyMinimal (eqModel ℕ) := by
  refine ⟨infRange (α := ℕ) id Function.injective_id fun _ => trivial,fun p a => ?_⟩
  have aux (x) (hx : x ∉ List.ofFn a) (i) : a i ≠ x := fun e => hx (List.mem_ofFn.2 ⟨i,e⟩)
  by_cases he : ∃ x, x ∉ List.ofFn a ∧ Sat (eqModel ℕ) p (envCons x a)
  · obtain ⟨x,hx,h⟩ := he
    exact .inr ⟨_,fun y hy => of_not_not fun hn => hy (moveNat p a x y (aux x hx) (aux y hn) h)⟩
  · exact .inl ⟨_,fun x hx => of_not_not fun hn => he ⟨x,hn,hx⟩⟩

lemma inhabitedSub (h : ElemSub M S) (x : M.Dom) : ∃ y, S y :=
  let ⟨y,hy,_⟩ := (tv.1 h).2 (n := 0) (.eq (.var 0) (.var 0)) nofun nofun ⟨x,rfl⟩
  ⟨y,hy⟩

lemma natFail : ¬ HasAlgSkolem (eqModel ℕ) := fun h => by
  obtain ⟨x,k,p,a,B,ha,hx,hb⟩ := inhabitedSub (h (fun _ => False)) (0 : ℕ)
  obtain ⟨y,_,hy⟩ := natStrong.1 B
  exact hy (hb y (moveNat p a x y (fun i => (ha i).elim) (fun i => (ha i).elim) hx))

lemma boolAlg : HasAlgSkolem (eqModel Bool) := fun T => by
  have allB (x) : InAcl (eqModel Bool) T x :=
    ⟨0,.eq (.var 0) (.var 0),nofun,(Finset.univ : Finset Bool).toList,nofun,rfl,
      fun y _ => Finset.mem_toList.2 (Finset.mem_univ (α := Bool) y)⟩
  exact tv.2 ⟨fun _ => allB _,fun p _ _ ⟨x,hx⟩ => ⟨x,allB x,hx⟩⟩

lemma boolFail : ¬ HasSkolem (eqModel Bool) := by
  intro h
  obtain ⟨x,hx⟩ := inhabitedSub (h (fun _ => False)) true
  have he := fixed (perm (Equiv.swap true false)) (A := fun _ => False)
    (fun _ hf => hf.elim) x hx
  change Equiv.swap true false x = x at he
  change Bool at x
  cases x <;> simp at he

end OMA.Aux_mo_331068
open OMA.Aux_mo_331068

theorem OMA.solution : type_of% @OMA.S_mo_331068.main := by
  refine ⟨fun _ _ _ => tv,fun _ _ _ => ⟨base,incl,dcdc,acac⟩,fun _ _ _ => closed,
    fun _ _ _ => fixed,?_,?_,fun _ _ => strong,fun _ => expand,?_,
    ⟨emptyLang,eqModel Bool,boolAlg,boolFail⟩⟩
  · intro L M h
    have e (A : M.Dom → Prop) : InDcl M A = InAcl M A := funext fun x => propext
      ⟨incl _,fun hx => (closed (h A) x).mp (acmono base _ hx)⟩
    exact ⟨fun A => e A ▸ h A,fun A x => by rw [e]⟩
  · intro L M
    exact ⟨fun h A => ⟨h A,fun _ hn ha x hx => (closed hn x).mp (acmono ha x hx)⟩,
      fun h A => (h A).1⟩
  · exact ⟨emptyLang,eqModel ℕ,id,natStrong,natFail,
      expand (eqModel ℕ) id natStrong Function.injective_id⟩
