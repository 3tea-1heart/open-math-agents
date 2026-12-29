import OMAStatements.S_mo_450921
import Mathlib.Computability.RE
namespace PostProof
open OMA.S_mo_450921 Nat.Partrec Nat.Partrec.Code Primrec

abbrev L (x : ℕ) := x.unpair.1
abbrev R (x : ℕ) := x.unpair.2
lemma pl : Primrec L := fst.comp unpair
lemma pr : Primrec R := snd.comp unpair
lemma pp {α : Type} [Primcodable α] {f g : α → ℕ} (a : Primrec f) (b : Primrec g) :
    Primrec fun x => Nat.pair (f x) (g x) := Primrec₂.natPair.comp a b
lemma enc (c : Code) : ofNatCode (Encodable.encode c) = c := Denumerable.ofNat_encode c

lemma bit : PrimrecRel fun x i : ℕ => x.testBit i = true :=
  (Primrec.eq.comp (nat_mod.comp (nat_div.comp fst ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
    (const 2) snd)) (const 2)) (const 1)).of_eq fun _ => by simp [Nat.testBit_eq_decide_div_mod_eq]

lemma ex2 {F : ℕ → ℕ → Prop} : (∃ y, F (L y) (R y)) ↔ ∃ i j, F i j :=
  ⟨fun ⟨_,a⟩ => ⟨_,_,a⟩, fun ⟨i,j,a⟩ => ⟨Nat.pair i j, by simpa [L,R]⟩⟩

def S : ℕ → (ℕ → Prop) → Prop
  | 0, P => PrimrecPred P
  | n+1, P => ∃ Q, S n Q ∧ ∀ x, P x ↔ ∃ y, ¬ Q (Nat.pair x y)

variable {n : ℕ} {P Q : ℕ → Prop}
lemma S.congr (h : S n P) (e : ∀ x, P x ↔ Q x) : S n Q :=
  (Set.ext e : P = Q) ▸ h

lemma S.pre (h : S n P) {f : ℕ → ℕ} (a : Primrec f) : S n fun x => P (f x) := by
  induction n generalizing P f with
  | zero => exact PrimrecPred.comp h a
  | succ n ih =>
    obtain ⟨U,u,e⟩ := h
    exact ⟨_, ih u (pp (a.comp pl) pr), by simp [L,R,e]⟩

lemma base (h : PrimrecPred P) : S n P := by
  induction n generalizing P with
  | zero => exact h
  | succ n ih => exact ⟨_, ih (h.not.comp pl), by simp [L]⟩

lemma S.both (h : S n P) (g : S n Q) :
    S n (fun x => P x ∧ Q x) ∧ S n (fun x => P x ∨ Q x) := by
  induction n generalizing P Q with
  | zero => exact ⟨PrimrecPred.and h g, PrimrecPred.or h g⟩
  | succ n ih =>
    obtain ⟨U,u,e⟩ := h
    obtain ⟨V,v,d⟩ := g
    refine ⟨⟨_, (ih (u.pre (pp pl (pl.comp pr))) (v.pre (pp pl (pr.comp pr)))).2, fun x => ?_⟩,
      _, (ih u v).1, fun x => by simp only [e,d,not_and_or,exists_or]⟩
    simp only [L,R,Nat.unpair_pair,e,d,not_or]
    exact exists_and_exists_comm.trans ex2.symm

lemma S.ex (h : S (n+1) P) : S (n+1) fun x => ∃ y, P (Nat.pair x y) := by
  obtain ⟨U,u,e⟩ := h
  refine ⟨_, u.pre (pp (pp pl (pl.comp pr)) (pr.comp pr)), fun x => ?_⟩
  simp only [L,R,Nat.unpair_pair,e]
  exact ex2.symm

lemma S.bex (h : S n P) {f : ℕ → ℕ} (a : Primrec f) :
    S n fun x => ∃ i < f x, P (Nat.pair x i) := by
  cases n with
  | zero =>
    have u : PrimrecRel fun i x => P (Nat.pair x i) := PrimrecPred.comp h (pp snd fst)
    exact u.exists_lt.comp a Primrec.id
  | succ n =>
    exact ((base (nat_lt.comp pr (a.comp pl)) |>.both h).1.ex).congr (by simp [L,R])

lemma S.all (h : S n P) {f : ℕ → ℕ} (a : Primrec f) :
    S n fun x => ∀ i < f x, P (Nat.pair x i) := by
  induction n generalizing P f with
  | zero =>
    have u : PrimrecRel fun i x => P (Nat.pair x i) := PrimrecPred.comp h (pp snd fst)
    exact u.forall_lt.comp a Primrec.id
  | succ n ih =>
    obtain ⟨U,u,e⟩ := h
    have v := u.pre (pp (pp (pl.comp pl) pr)
      ((list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp (pr.comp pl)) pr))
    refine ⟨_, v.bex (a.comp pl), fun x => ?_⟩
    simp only [L,R,Nat.unpair_pair,e,not_exists,not_and]
    refine ⟨fun H => ?_, fun ⟨_,w⟩ i hi => ⟨_,w i hi⟩⟩
    choose! g w using H
    exact ⟨Encodable.encode ((List.range (f x)).map g), fun i hi => by simpa [hi] using w i hi⟩

lemma S.up (h : S n P) : S (n+1) P := by
  induction n generalizing P with
  | zero => exact base h
  | succ n ih =>
    obtain ⟨U,u,e⟩ := h
    exact ⟨U,ih u,e⟩

lemma S.neg (h : S n P) : S (n+1) fun x => ¬ P x :=
  ⟨_,h.pre pl,by simp [L]⟩

lemma total {f : ℕ → ℕ} (a : Computable f) : ∃ c : Code, ∀ x, c.eval x = Part.some (f x) :=
  (exists_code.mp (Partrec.nat_iff.mp a.partrec)).imp fun _ => congrFun

lemma S.sigma {B : Set ℕ} (h : S n (fun x => x ∈ B)) : Sigma0Fin n B := by
  classical
  induction n generalizing B with
  | zero =>
    obtain ⟨c,e⟩ := total (Primrec.ite h (const 0) (const 1)).to_comp
    exact ⟨c,fun x => by simp +contextual [e]⟩
  | succ n ih =>
    obtain ⟨U,u,e⟩ := h
    exact ⟨{x | ¬ U x}, ih (u.congr (by simp)), e⟩

lemma valid {O : Set ℕ} (h : S n (fun x => x ∈ O)) :
    S (n+1) (OracleValid O) := by
  have aux {U : ℕ → Prop} (u : S (n+1) U) {f : ℕ → ℕ} (a : Primrec f) :
      S (n+1) fun t => ∀ q, (f t).testBit q = true → U q := by
    refine (((base (bit.comp (a.comp pl) pr).not).both (u.pre pr)).2.all a).congr fun t => ?_
    simp only [L,R,Nat.unpair_pair,← imp_iff_not_or]
    exact ⟨fun H q k => H q (Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit k)) k,fun H q _ => H q⟩
  exact ((aux h.up pl).both (aux h.neg pr)).1

lemma upper {O B : Set ℕ} (h : S n (fun x => x ∈ O)) (b : REIn O B) :
    S (n+1) fun x => x ∈ B := by
  obtain ⟨c,e⟩ := b
  have p : S (n+1) fun x => (c.eval x).Dom :=
    (base (n := n+1) (Primrec.eq.comp (option_isSome.comp (primrec_evaln.comp
      ((pr.pair (const c)).pair pl))) (const true))).ex.congr
      (by simp [L,R,eval_eq_rfindOpt,Nat.rfindOpt_dom,Option.isSome_iff_exists])
  exact (((valid h).pre pr).both p).1.ex.congr fun x => by simp [R,e]

lemma machine {U : ℕ → ℕ → Prop} (a : PrimrecRel U) :
    ∃ c : Code, ∀ x, (c.eval x).Dom ↔ ∃ k, U x k := by
  classical
  obtain ⟨c,e⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfind a.decide.to_comp.partrec₂))
  exact ⟨c,fun x => by simp [e,Nat.rfind_dom]⟩

lemma reduce {O B : Set ℕ} (h : REIn O B) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, x ∈ B ↔ f x ∈ turingJump O := by
  obtain ⟨c,e⟩ := h
  refine ⟨_, pp (const (Encodable.encode c)) Primrec.id, fun x => ?_⟩
  simpa [turingJump,enc] using e x

lemma back {O B : Set ℕ} {f : ℕ → ℕ} (a : Computable f)
    (e : ∀ x, x ∈ B ↔ f x ∈ turingJump O) : REIn O B := by
  have u := a.comp pl.to_comp
  obtain ⟨c,d⟩ := exists_code.mp (Partrec.nat_iff.mp (eval_part.comp
    ((Primrec.ofNat Code).to_comp.comp (pl.to_comp.comp u))
    (Primrec₂.natPair.to_comp.comp (pr.to_comp.comp u) pr.to_comp)))
  exact ⟨c, fun x => by simp [e,d,turingJump,L,R,ofNatCode_eq]⟩

lemma jump (O : Set ℕ) : REIn O (turingJump O) :=
  back .id fun _ => .rfl

lemma negative {O B : Set ℕ} {f : ℕ → ℕ} (a : Primrec f)
    (e : ∀ x, x ∈ B ↔ ∃ y, f (Nat.pair x y) ∉ O) : REIn O B := by
  obtain ⟨c,d⟩ := machine (U := fun p y => (R (R p)).testBit (f (Nat.pair (L p) y)) = true)
    (bit.comp (pr.comp (pr.comp fst)) (a.comp (pp (pl.comp fst) snd)))
  refine ⟨c,fun x => (e x).trans ?_⟩
  simp only [d,L,R,Nat.unpair_pair]
  exact ⟨fun ⟨y,h⟩ => ⟨Nat.pair 0 (2 ^ f (Nat.pair x y)),
      by simpa [OracleValid,Nat.testBit_two_pow] using h, y, by simp⟩,
    fun ⟨_,h,y,k⟩ => ⟨y,h.2 _ k⟩⟩

lemma first {A B : Set ℕ} (a : ComputableSet Aᶜ)
    (e : ∀ x, x ∈ B ↔ ∃ y, Nat.pair x y ∈ A) : REIn ∅ B := by
  obtain ⟨c,h⟩ := a
  have one (x : ℕ) : x ∈ A ↔ 1 ∈ c.eval x :=
    ⟨fun k => (h x).2 (not_not_intro k), fun k => by_contra fun b =>
      Nat.zero_ne_one (Part.mem_unique ((h x).1 b) k)⟩
  obtain ⟨d,u⟩ := machine (U := fun p z =>
      evaln (R z) c (Nat.pair (L p) (L z)) = some 1)
    (Primrec.eq.comp (primrec_evaln.comp (((pr.comp snd).pair (const c)).pair
      (pp (pl.comp fst) (pl.comp snd)))) (const (some 1)))
  refine ⟨d,fun x => (e x).trans ?_⟩
  simp only [one,evaln_complete,u,L,R,Nat.unpair_pair]
  exact ex2.symm.trans ⟨fun h => ⟨0, by simp [OracleValid], h⟩, fun ⟨_,_,h⟩ => h⟩

lemma lower : ∀ {n B}, Sigma0Fin (n+1) B → REIn (iterJump n) B
  | 0, _, ⟨_,a,e⟩ => first a e
  | _+1, _, ⟨_,a,e⟩ => by
    obtain ⟨f,u,v⟩ := reduce (lower a)
    exact negative u fun x => by simp [e,iterJump,← v]

lemma level : ∀ n, S n fun x => x ∈ iterJump n
  | 0 => ⟨fun _ => .isFalse id, const false⟩
  | n+1 => upper (level n) (jump _)

lemma strict (O : Set ℕ) : ¬ REIn O (turingJump O)ᶜ := by
  intro ⟨c,v⟩
  have ⟨d,w⟩ : REIn O {x | Nat.pair x x ∉ turingJump O} :=
    back (pp (const (Encodable.encode c)) (pp .id .id)).to_comp fun x => by
      simpa [turingJump,enc] using v (Nat.pair x x)
  exact iff_not_self (Iff.trans (by simp [turingJump,enc]) (w (Encodable.encode d)).symm)

lemma own (O : Set ℕ) : REIn O Oᶜ :=
  negative pl (by simp [L])

lemma finite : ∀ n, transJump (OrdNot.ofNat n) = iterJump n
  | 0 => rfl
  | n+1 => congrArg turingJump (finite n)

lemma limValid (f : ℕ → OrdNot) (a : Primrec fun n => (f n).code)
    (b : ∀ n, (f n).Valid) : ∃ e, (OrdNot.lim e f).Valid := by
  obtain ⟨c,h⟩ := total a.to_comp
  exact ⟨Encodable.encode c, fun n => ⟨by simp [enc,h],b n⟩⟩

lemma natCode : Primrec fun n => (OrdNot.ofNat n).code :=
  (nat_rec₁ 0 (pp (const 1) snd).to₂).of_eq fun n => n.rec rfl fun _ => congrArg (Nat.pair 1)

lemma natValid : ∀ n, (OrdNot.ofNat n).Valid
  | 0 => trivial
  | n+1 => natValid n

end PostProof

open OMA.S_mo_450921 PostProof in
theorem OMA.solution : type_of% @OMA.S_mo_450921.main := by
  refine ⟨fun n B => ⟨lower, fun h => (upper (level n) h).sigma⟩, finite, fun a => ?_, ?_⟩
  · exact ⟨jump _, fun B => ⟨fun h => (reduce h).imp fun _ ⟨u,e⟩ => ⟨u.to_comp,e⟩,
      fun ⟨_,u,e⟩ => back u e⟩, own _, strict _⟩
  · obtain ⟨e,h⟩ := limValid _ natCode natValid
    let w := OrdNot.lim e .ofNat
    obtain ⟨d,k⟩ := limValid _ (.const w.code) fun _ => h
    exact ⟨w,OrdNot.lim d fun _ => w,h,k,⟨_,_,rfl,fun _ => rfl⟩,_,_,rfl⟩
