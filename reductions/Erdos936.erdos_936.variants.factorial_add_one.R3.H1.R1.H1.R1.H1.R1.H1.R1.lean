import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSL ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ α : Type}
public abbrev Signals (σ : Type) := Set (σ → Bool)
public def available (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)
public inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k} {D} {n : ℕ} (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D
public def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) : Prop := Makes w S k {b}
public def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) : Prop :=
  Bit w S k (fun x => decide (P x))
public def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ) : Prop :=
  ∀ i, Bit w S k (fun x => (z x).testBit i)
public structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_finite_0 : ∀ {α : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec α), Finite self.idx := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.finite
public def coords (I : Type) : Signals (I → Bool) :=
  Set.range fun i u => u i
namespace Codec
variable {β : Type} (c : Codec α)
public def len : ℕ := Nat.card c.idx
public def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i
public def src : Signals α := c.ofFn id
public def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)
public structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun u => u ∈ Set.range c.val)
public def word (I : Type) [Finite I] : Codec (I → Bool) where
  idx := I
  val := id
  inj := Function.injective_id
public def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()
public def trivial (α : Type) [Subsingleton α] : Codec α where
  idx := Empty
  val _ := Empty.elim
  inj _ _ _ := Subsingleton.elim _ _
public def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val (f b)
  inj := c.inj.comp hf
public def equiv (e : β ≃ α) : Codec β :=
  c.restrict _ e.injective
public def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective
public def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val p := Sum.elim (c.val p.1) (d.val p.2)
  inj _ _ h :=
    Prod.ext
      (c.inj (funext fun i => congrFun h (.inl i)))
      (d.inj (funext fun j => congrFun h (.inr j)))
public def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec (A i)) :
    Codec (∀ i, A i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun j => congrFun h ⟨i, j⟩)
public def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val x := Sum.elim (fun _ => x.isSome) (Option.elim x (fun _ => false) c.val)
  inj := by
    intro x y h
    have he : x.isSome = y.isSome := congrFun h (.inl ())
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))
public def sum (d : Codec β) : Codec (α ⊕ β) :=
  (c.option.prod d.option).restrict
    (Sum.elim (fun x => (some x, none)) (fun x => (none, some x))) (by
      rintro (x|x) (y|y) <;> simp)
end Codec
theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))
public def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i (Nat.clog 2 m) with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]
public def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)
public abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}
theorem testBit_hi {x : ℤ} {n i : ℕ} (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases x with
  | ofNat x =>
    rw [decide_eq_false (not_lt_of_ge (show (0:ℤ) ≤ Int.ofNat x from Int.natCast_nonneg x))]
    exact Nat.testBit_lt_two_pow (show x < 2^i from h)
  | negSucc x =>
    have : x < 2^i := by omega
    simp [Int.testBit, Nat.testBit_lt_two_pow this]
public def Codec.signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val z i := z.val.testBit i
  inj := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have eqm (i : ℕ) (hi : i < n+2) : x.testBit i = y.testBit i :=
      congrFun h ⟨i,hi⟩
    have hs : (x < 0) = (y < 0) := by
      have ht := eqm (n+1) (by omega)
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)] at ht
      simpa using ht
    have eq (i : ℕ) : x.testBit i = y.testBit i := by
      by_cases hi : i < n+2
      · exact eqm _ hi
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)]
      simp [hs]
    apply Subtype.ext
    change x = y
    cases x <;> cases y
    · exact congrArg _ (Nat.eq_of_testBit_eq eq)
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg x)) (hs.mpr (Int.negSucc_lt_zero _)))
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg y)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg _ (Nat.eq_of_testBit_eq (fun i => by simpa [Int.testBit] using eq i))
theorem Codec.finite_dom (c : Codec α) : Finite α :=
  Finite.of_injective c.val c.inj
public instance (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom
variable {S D E : Signals σ} {w k : ℕ}
theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb
theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]
namespace Makes
theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs
theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left
theorem widen (h : Makes w S k D) {w' : ℕ} (hw : w ≤ w') : Makes w' S k D :=
  h.weaken hw Set.subset_union_left le_rfl Set.subset_union_left
theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left
theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)
theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)
theorem refl : Makes w S k S := .stop Set.subset_union_left
theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)
theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))
theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)
end Makes
namespace Bit
variable {b : σ → Bool}
theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk
theorem widen (h : Bit w S k b) {w' : ℕ} (hw : w ≤ w') : Bit w' S k b :=
  Makes.widen h hw
theorem more (h : Bit w S k b) (hs : S ⊆ D) : Bit w D k b :=
  Makes.more h hs
theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))
theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h
theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h
theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb
theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩
theorem src (c : Codec α) (i : c.idx) : Bit w c.src k (fun a => c.val a i) :=
  input ⟨i, rfl⟩
end Bit
namespace Test
variable {P : σ → Prop}
theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk
theorem widen (h : Test w S k P) {w' : ℕ} (hw : w ≤ w') : Test w' S k P :=
  Bit.widen h hw
theorem more (h : Test w S k P) (hs : S ⊆ D) : Test w D k P :=
  Bit.more h hs
theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _
theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h
theorem after (h : Test w D k P) {j : ℕ} (g : Makes w S j D) : Test w S (j+k) P :=
  Bit.after h g
theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)
end Test
theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)
theorem test_bit_iff {b : σ → Bool} :
    Test w S k (fun s => b s = true) ↔ Bit w S k b :=
  ⟨fun h => h.bit.congr (by simp), Bit.test⟩
namespace Digits
variable {x : σ → ℤ}
theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk
theorem widen (h : Digits w S k x) {w' : ℕ} (hw : w ≤ w') : Digits w' S k x :=
  fun i => (h i).widen hw
theorem more (h : Digits w S k x) (hs : S ⊆ D) : Digits w D k x :=
  fun i => (h i).more hs
theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _
theorem congr (h : Digits w S k x) {y : σ → ℤ} (he : ∀ s, x s = y s) : Digits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : Digits w D k x) {j : ℕ} (g : Makes w S j D) : Digits w S (j+k) x :=
  fun i => (h i).after g
end Digits
namespace Codec.Easy
variable {c : Codec α} {x : σ → α}
theorem mono (h : c.Easy w S k x) {k' : ℕ} (hk : k ≤ k') : c.Easy w S k' x :=
  fun i => (h i).mono hk
theorem widen (h : c.Easy w S k x) {w' : ℕ} (hw : w ≤ w') : c.Easy w' S k x :=
  fun i => (h i).widen hw
theorem more (h : c.Easy w S k x) (hs : S ⊆ D) : c.Easy w D k x :=
  fun i => (h i).more hs
theorem const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _
theorem congr (h : c.Easy w S k x) {y : σ → α} (he : ∀ s, x s = y s) : c.Easy w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : c.Easy w D k x) {j : ℕ} (g : Makes w S j D) : c.Easy w S (j+k) x :=
  fun i => (h i).after g
end Codec.Easy
theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c
namespace Codec.Fast
variable {c : Codec α}
theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩
theorem widen (h : c.Fast w k) {w' : ℕ} (hw : w ≤ w') : c.Fast w' k :=
  ⟨h.len_le, h.test.widen hw⟩
end Codec.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public abbrev Port := Fin 4
public abbrev Dart (V : Type) := V × Port
variable {I V W α β : Type}
public abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)
 public structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip
theorem Map.ext {V : Type} {G H : Map V} (h : G.flip = H.flip) : G = H := by
  cases G; cases H; cases h; rfl
 public structure Env (α : Type) where
  self : α
  nbr : Port → α × Port
theorem Env.ext {α : Type} {x y : Env α} (h1 : x.self = y.self) (h2 : x.nbr = y.nbr) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl
public def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩
@[simp] theorem Env.self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl
@[simp] theorem Env.nbr_map (f : α → β) (e : Env α) (i : Port) :
    (e.map f).nbr i = (f (e.nbr i).1, (e.nbr i).2) := rfl
public def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩
public instance [Finite α] : Finite (Env α) := Finite.of_equiv _ Env.equiv.symm
theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]
namespace Map
variable (G : Map V)
@[simp] theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d
public def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩
@[simp] theorem env_self (L : V → α) (v : V) : (G.env L v).self = L v := rfl
@[simp] theorem env_nbr (L : V → α) (v : V) (i : Port) :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl
theorem env_map (L : V → α) (f : α → β) (v : V) :
    (G.env L v).map f = G.env (fun v => f (L v)) v := rfl
public def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y
public def Reach := Relation.ReflTransGen G.Adj
public def Preconn := ∀ x y, G.Reach x y
theorem adj_flip (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩
variable {G} {x y z : V}
theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h
theorem reach_flip (G : Map V) (d : Dart V) : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach
theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))
 theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl
@[simp] theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x
theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'
theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih
theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv
theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) :
    H.Reach (f x) (f y) :=
  h.induct (P := fun y => H.Reach (f x) (f y)) (.refl _) fun v i hv => hv.trans (he (v, i))
theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))
public def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]
theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]
theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]
public def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn
public def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e (G.flip (e.symm d.1, d.2))
  involutive := fun d => by simp [onDart]
theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl
theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]
theorem rename_env (G : Map V) (e : V ≃ W) (L : W → α) (v : V) :
    (G.rename e).env L (e v) = G.env (L ∘ e) v := by
  simp [env, rename_flip, onDart]
theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h x y).map e
  intro d
  simpa [rename_flip, onDart] using (G.rename e).reach_flip (e d.1, d.2)
end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type}
public abbrev Plane := ℚ × ℚ
public def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1
public def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum
public def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]
public def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v
public structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d
public def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)
public def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l
public def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0
public structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  stub (v : V) : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk (List.ofFn fun i => (r i,0))
namespace Panel
variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)
public def root (i : Fin b) : V := (h.each i).exists.choose
theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec
theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)
theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])
@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])
theorem disk : G.Disk (List.ofFn fun i => (h.root i,0)) :=
  h.disk_of _ h.terminal_root
end Panel
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public inductive Flavor
| dyadic
| residue (m : ℕ) (hm : 2 ≤ m)
public class Working (f : outParam Flavor) : Prop
public instance (priority := low) : Working .dyadic := ⟨⟩
variable {flavor : Flavor}
public noncomputable def cash [Working flavor] (e : ℤ) : ℝ :=
  match flavor with
  | .dyadic => 2 ^ e
  | .residue .. => if e = 0 then 1 else 0
@[simp]
lemma cash_zero [Working flavor] : cash 0 = 1 := by
  cases flavor <;> simp [cash]
public def modulus [Working flavor] : ℕ :=
  match flavor with
  | .dyadic => 2
  | .residue m _ => m
lemma two_le_modulus [Working flavor] : 2 ≤ modulus := by
  cases flavor with
  | dyadic => exact le_rfl
  | residue _ h => exact h
public def Expands [Working flavor] {I : Type} [Fintype I] (x : ℤ) (e v : I → ℤ) : Prop :=
  match flavor with
  | .dyadic => (x : ℝ) = ∑ i, (2 : ℝ) ^ e i * v i
  | .residue m _ => (∀ i, e i = 0) ∧ (x : ZMod m) = ∑ i, (v i : ZMod m)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public noncomputable def peak : ℕ :=
  Classical.choose (⟨10 ^ 1000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 1000)
public noncomputable def gap : ℕ :=
  Classical.choose (⟨10 ^ 900, rfl⟩ : ∃ x : ℕ, x = 10 ^ 900)
public noncomputable def horizon : ℕ :=
  Classical.choose (⟨10 ^ 5000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 5000)
theorem peak_eq : peak = 10 ^ 1000 :=
  Classical.choose_spec (⟨10 ^ 1000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 1000)
theorem gap_eq : gap = 10 ^ 900 :=
  Classical.choose_spec (⟨10 ^ 900, rfl⟩ : ∃ x : ℕ, x = 10 ^ 900)
theorem horizon_eq : horizon = 10 ^ 5000 :=
  Classical.choose_spec (⟨10 ^ 5000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 5000)
theorem ten_pow_le {a b : ℕ} (h : a ≤ b) : (10 : ℕ) ^ a ≤ 10 ^ b :=
  Nat.pow_le_pow_right (by decide) h
theorem ten_pow_lt {a b : ℕ} (h : a < b) : (10 : ℕ) ^ a < 10 ^ b :=
  Nat.pow_lt_pow_right (by decide) h
theorem ten_pow_pos (a : ℕ) : 0 < (10 : ℕ) ^ a :=
  Nat.pow_pos (by decide)
theorem mul_ten_pow_le {c a b : ℕ} (hab : a ≤ b) (hc : c ≤ 10 ^ (b - a)) :
    c * 10 ^ a ≤ 10 ^ b := by
  calc
    c * 10 ^ a ≤ 10 ^ (b - a) * 10 ^ a := Nat.mul_le_mul_right _ hc
    _ = 10 ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
theorem add_ten_pow_le {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (10 : ℕ) ^ a + 10 ^ b ≤ 10 ^ c := by
  have h2 : 2 * 10 ^ (c - 1) ≤ 10 ^ c := by
    calc
      2 * 10 ^ (c - 1) ≤ 10 * 10 ^ (c - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ c := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1 := ten_pow_le (show a ≤ c - 1 by omega)
  have h3 := ten_pow_le (show b ≤ c - 1 by omega)
  omega
theorem div_ten_pow_le {a b c : ℕ} (h : a ≤ b + c) :
    (10 : ℕ) ^ a / 10 ^ b ≤ 10 ^ c :=
  Nat.div_le_of_le_mul (by rw [← pow_add]; exact ten_pow_le h)
theorem ten_pow_le_div {a b c : ℕ} (h : b + c ≤ a) :
    (10 : ℕ) ^ c ≤ 10 ^ a / 10 ^ b :=
  (Nat.le_div_iff_mul_le (ten_pow_pos b)).mpr (by rw [← pow_add, add_comm]; exact ten_pow_le h)
theorem peak_pos : 0 < peak := peak_eq ▸ ten_pow_pos _
theorem gap_pos : 0 < gap := gap_eq ▸ ten_pow_pos _
theorem horizon_pos : 0 < horizon := horizon_eq ▸ ten_pow_pos _
theorem gap_le_peak : gap ≤ peak := by
  rw [gap_eq, peak_eq]; exact ten_pow_le (by decide)
theorem peak_le_horizon : peak ≤ horizon := by
  rw [peak_eq, horizon_eq]; exact ten_pow_le (by decide)
theorem ten_pow_le_peak {a : ℕ} (h : a ≤ 1000) : 10 ^ a ≤ peak := by
  rw [peak_eq]; exact ten_pow_le h
theorem ten_pow_le_gap {a : ℕ} (h : a ≤ 900) : 10 ^ a ≤ gap := by
  rw [gap_eq]; exact ten_pow_le h
theorem ten_pow_le_horizon {a : ℕ} (h : a ≤ 5000) : 10 ^ a ≤ horizon := by
  rw [horizon_eq]; exact ten_pow_le h
public structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1
namespace Scale
variable (s : Scale)
public noncomputable abbrev n := s.B peak
public abbrev L := s.B 1000000
public def N := 2 ^ s.L
public abbrev pid := Fin s.L → Bool
public abbrev Input := s.pid → Bool
public abbrev D := s.N ^ 2
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]
theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large
theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large
theorem two_le_T : 2 ≤ s.T := by
  have h : 2 ≤ horizon := by rw [horizon_eq]; exact (by decide : 2 ≤ 10 ^ 1) |>.trans (ten_pow_le (by decide))
  exact h.trans s.horizon_lt_T.le
theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]
theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]
theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)
theorem two_le_B {i : ℕ} (hi : 1 ≤ i) : 2 ≤ s.B i := by
  have h : 2 ^ 1 ≤ 2 ^ (i * s.T) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_pos hi s.T_pos)
  simpa [s.B_eq] using h
theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]
theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]
theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)
theorem B_mono : Monotone s.B := s.B_strictMono.monotone
theorem L_pos : 0 < s.L := s.B_pos _
theorem n_pos : 0 < s.n := s.B_pos _
theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)
theorem T_lt_B1 : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
theorem T_le_B {i : ℕ} (hi : 1 ≤ i) : s.T ≤ s.B i :=
  s.T_lt_B1.le.trans (s.B_mono hi)
theorem T_pow_lt_B1 {d : ℕ} (hd : d ≤ horizon) : s.T ^ d < s.B 1 :=
  (Nat.pow_le_pow_right s.T_pos (hd.trans s.far_large)).trans_lt s.T_small
theorem lit_le_T {c : ℕ} (hc : c ≤ horizon) : c ≤ s.T :=
  hc.trans s.horizon_lt_T.le
theorem lit_le_B {c i : ℕ} (hc : c ≤ horizon) (hi : 1 ≤ i) : c ≤ s.B i :=
  (s.lit_le_T hc).trans (s.T_le_B hi)
theorem B_mul_le {i j k : ℕ} (h : i + j ≤ k) : s.B i * s.B j ≤ s.B k :=
  s.B_add i j ▸ s.B_mono h
theorem B_add_le {i j k : ℕ} (hi : i + 1 ≤ k) (hj : j + 1 ≤ k) :
    s.B i + s.B j ≤ s.B k := by
  have h1 : s.B i ≤ s.B (k - 1) := s.B_mono (by omega)
  have h2 : s.B j ≤ s.B (k - 1) := s.B_mono (by omega)
  calc
    s.B i + s.B j ≤ 2 * s.B (k - 1) := by omega
    _ ≤ s.B 1 * s.B (k - 1) := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
    _ = s.B k := by rw [← s.B_add, show 1 + (k - 1) = k by omega]
theorem mul_B_le {c i k : ℕ} (hc : c ≤ s.B (k - i)) (hik : i ≤ k) :
    c * s.B i ≤ s.B k := by
  calc
    c * s.B i ≤ s.B (k - i) * s.B i := Nat.mul_le_mul_right _ hc
    _ = s.B k := by rw [← s.B_add, Nat.sub_add_cancel hik]
theorem B_pow_le {i d k : ℕ} (h : i * d ≤ k) : s.B i ^ d ≤ s.B k :=
  s.B_mul i d ▸ s.B_mono h
theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)
theorem B_le_N {i : ℕ} (hi : i ≤ horizon) : s.B i ≤ s.N :=
  (s.B_mono (hi.trans s.far_large)).trans s.B_far_lt_N.le
theorem two_pow_le_B {a i : ℕ} (h : a ≤ i * s.T) : 2 ^ a ≤ s.B i :=
  s.B_eq i ▸ Nat.pow_le_pow_right (by decide) h
theorem two_pow_mul_le_B {a i : ℕ} (h : a ≤ i) : 2 ^ a ≤ s.B i :=
  s.two_pow_le_B (h.trans (Nat.le_mul_of_pos_right i s.T_pos))
theorem B_le_two_pow_B {i : ℕ} : s.B i ≤ 2 ^ s.B i :=
  Nat.le_of_lt Nat.lt_two_pow_self
theorem L_le_B_mul_T {i : ℕ} (hi : 1000000 ≤ i) : s.L ≤ s.B i :=
  s.B_mono hi
theorem mul_T_le_B {c i : ℕ} (hc : c ≤ horizon) (hi : 2 ≤ i) : c * s.T ≤ s.B i :=
  calc
    c * s.T ≤ s.B 1 * s.B 1 := Nat.mul_le_mul (s.lit_le_B hc le_rfl) s.T_lt_B1.le
    _ = s.B 2 := (s.B_add 1 1).symm
    _ ≤ s.B i := s.B_mono hi
theorem N_eq_two_pow_L : s.N = 2 ^ s.L := rfl
theorem D_eq_two_pow : s.D = 2 ^ (2 * s.L) := by
  rw [D, N, ← pow_mul, Nat.mul_comm]
theorem D_le_B_pow : s.D ≤ s.N ^ 2 := le_rfl
theorem mul_N_le_two_pow {c k : ℕ} (hc : c ≤ s.B 1000000) (hk : 2 * s.L ≤ k) :
    c * s.N ≤ 2 ^ k := by
  have : c ≤ 2 ^ s.L := hc.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    c * s.N ≤ 2 ^ s.L * 2 ^ s.L := Nat.mul_le_mul_right _ this
    _ = 2 ^ (2 * s.L) := by rw [← pow_add, ← Nat.two_mul]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
theorem pow_two_B_le_pow_two_B {i j : ℕ} (h : i ≤ j) : 2 ^ s.B i ≤ 2 ^ s.B j :=
  Nat.pow_le_pow_right (by decide) (s.B_mono h)
theorem B_add_B_le_ten {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    s.B (10 ^ a) + s.B (10 ^ b) ≤ s.B (10 ^ c) :=
  s.B_add_le
    (le_trans (by have := ten_pow_pos a; omega : 10 ^ a + 1 ≤ 10 ^ a + 10 ^ a)
      (add_ten_pow_le (by omega) (by omega)))
    (le_trans (by have := ten_pow_pos b; omega : 10 ^ b + 1 ≤ 10 ^ b + 10 ^ b)
      (add_ten_pow_le (by omega) (by omega)))
theorem B_mul_B_le_ten {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    s.B (10 ^ a) * s.B (10 ^ b) ≤ s.B (10 ^ c) :=
  s.B_mul_le (add_ten_pow_le ha hb)
theorem B_mul_B_add_one_le_ten {a b c : ℕ} (ha : a + 2 ≤ c) (hb : b + 2 ≤ c) :
    s.B (10 ^ a) * s.B (10 ^ b) + 1 ≤ s.B (10 ^ c) := by
  rw [← s.B_add]
  have h1 : 1 ≤ s.B (10 ^ a + 10 ^ b) := s.B_pos _
  have h2 : s.B (10 ^ a + 10 ^ b) + 1 ≤ s.B (10 ^ a + 10 ^ b + 1) :=
    (Nat.add_le_add_left h1 _).trans (s.B_add_le le_rfl (by omega))
  refine h2.trans (s.B_mono ?_)
  have h3 : 10 ^ a + 10 ^ b ≤ 10 ^ (c - 1) := add_ten_pow_le (by omega) (by omega)
  have h4 : 1 ≤ 10 ^ (c - 1) := ten_pow_pos _
  have h5 : 10 ^ a + 10 ^ b + 1 ≤ 10 ^ (c - 1) + 10 ^ (c - 1) := Nat.add_le_add h3 h4
  have h6 : 10 ^ (c - 1) + 10 ^ (c - 1) ≤ 10 ^ c :=
    add_ten_pow_le (by omega) (by omega)
  exact h5.trans h6
theorem mul_B_le_ten {m a c : ℕ} (hm : m ≤ horizon) (ha : a + 1 ≤ c) :
    m * s.B (10 ^ a) ≤ s.B (10 ^ c) :=
  calc
    m * s.B (10 ^ a) ≤ s.B 1 * s.B (10 ^ a) := Nat.mul_le_mul_right _ (s.lit_le_B hm le_rfl)
    _ = s.B (1 + 10 ^ a) := (s.B_add 1 _).symm
    _ ≤ s.B (10 ^ c) := s.B_mono (le_trans
      (by have := ten_pow_pos a; omega : 1 + 10 ^ a ≤ 10 ^ a + 10 ^ a)
      (add_ten_pow_le ha ha))
theorem B_add_lit_le {i m k : ℕ} (hm : m ≤ horizon) (hi : i + 1 ≤ k) :
    s.B i + m ≤ s.B k := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [s.B_zero]
    have : 1 + m ≤ s.T := by have := s.horizon_lt_T; omega
    exact (this.trans s.T_lt_B1.le).trans (s.B_mono hi)
  · exact (Nat.add_le_add_left (s.lit_le_B hm le_rfl) _).trans (s.B_add_le hi (by omega))
theorem L_le_B_ten {c : ℕ} (hc : 7 ≤ c) : s.L ≤ s.B (10 ^ c) :=
  s.B_mono (le_trans (by decide : 1000000 ≤ 10 ^ 7) (ten_pow_le hc))
theorem two_pow_B_mul_le_two_pow_B {i j k : ℕ} (hi : i + 1 ≤ k) (hj : j + 1 ≤ k) :
    2 ^ s.B i * 2 ^ s.B j ≤ 2 ^ s.B k := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (s.B_add_le hi hj)
theorem mul_two_pow_B_le {m i k : ℕ} (hm : m ≤ s.B i) (hik : i + 1 ≤ k) :
    m * 2 ^ s.B i ≤ 2 ^ s.B k :=
  calc
    m * 2 ^ s.B i ≤ 2 ^ s.B i * 2 ^ s.B i :=
      Nat.mul_le_mul_right _ (hm.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (s.B i + s.B i) := (pow_add ..).symm
    _ ≤ 2 ^ s.B k := Nat.pow_le_pow_right (by decide) (s.B_add_le hik hik)
theorem B_pow_T_le {i d k : ℕ} (hd : d ≤ horizon) (h : i + 1 ≤ k) :
    s.B i * s.T ^ d ≤ s.B k :=
  calc
    s.B i * s.T ^ d ≤ s.B i * s.B 1 := Nat.mul_le_mul_left _ (s.T_pow_lt_B1 hd).le
    _ = s.B (i + 1) := (s.B_add i 1).symm
    _ ≤ s.B k := s.B_mono h
theorem peak_sub_gap_gap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b < a) (hab_ub : a * b ≤ 10 ^ 20) :
    gap / a + 10 ^ 800 ≤ gap / b := by
  have hdiff : gap / b - gap / a ≥ 10 ^ 880 := by
    have hmul : a * b * 10 ^ 880 ≤ gap := by
      rw [gap_eq]
      exact mul_ten_pow_le (by decide) hab_ub
    have h1 : (gap / a) * (a * b) ≤ gap * b := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self gap a)
    have h2 : gap * a < (gap / b + 1) * (a * b) := by
      have hdiv : gap = (gap / b) * b + gap % b := by rw [mul_comm]; exact (Nat.div_add_mod gap b).symm
      have hmod : gap % b < b := Nat.mod_lt _ (by omega)
      have hlt : gap < (gap / b + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      calc
        gap * a < ((gap / b + 1) * b) * a := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        _ = (gap / b + 1) * (a * b) := by rw [mul_assoc, mul_comm b a]
    have h3 : gap * (a - b) + gap * b = gap * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hab.le]
    have h4 : gap ≤ gap * (a - b) := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : gap / a + 10 ^ 880 < gap / b + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := a * b)
      rw [Nat.add_mul]
      calc
        gap / a * (a * b) + 10 ^ 880 * (a * b)
            ≤ gap * b + gap := Nat.add_le_add h1 ((Nat.mul_comm (10 ^ 880) (a * b)).le.trans hmul)
        _ ≤ gap * b + gap * (a - b) := Nat.add_le_add_left h4 _
        _ = gap * a := by rw [Nat.add_comm, h3]
        _ < (gap / b + 1) * (a * b) := h2
    omega
  have hle : gap / a ≤ gap / b := Nat.div_le_div_left hab.le (by omega)
  have h800 : 10 ^ 800 ≤ 10 ^ 880 := ten_pow_le (by decide)
  omega
theorem peak_sub_gap_add_le {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b < a)
    (hab_ub : a * b ≤ 10 ^ 20) (hk : k ≤ 10 ^ 800) :
    peak - gap / b + k ≤ peak - gap / a := by
  have h1 := peak_sub_gap_gap ha hb hab hab_ub
  have h2 : gap / b ≤ peak := (Nat.div_le_self _ _).trans gap_le_peak
  omega
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup ===
section
section
noncomputable section
namespace Multiset
variable {α : Type*}
public def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]
variable [Finite α]
theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective
theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key
namespace Soup
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Soup_row_fin_0 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite self.Row := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.row_fin
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Soup_coord_fin_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite self.Coord := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_fin
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Soup_coord_ne_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Nonempty self.Coord := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_ne
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Soup_key_fin_3 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite self.Key := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.key_fin
variable {s : Scale} (S : Soup s)
public def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
public def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
public def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod
public structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat
public abbrev Config (x : s.Input) := {m // S.Valid x m}
public instance (x : s.Input) : Finite (S.Config x) :=
  Multiset.finite_of_cardBound S.cap (fun _ h => h.size)
public def term (m : Multiset S.Row) : ℝ :=
  cash (S.exponent m) * S.weights m
public def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val
public def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0
open Classical in
public def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)
open Classical in
public def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})
public structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)
public def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)
theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), cash (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [if_pos hi, term, hi]
  · intro j _ hj
    rw [if_neg (by omega), Int.cast_zero, mul_zero]
end Soup
namespace Scale
variable (s : Scale)
public abbrev Pin := Fin (s.D+1)
public abbrev Cables := Fin s.L → Fin s.n → Bool
public def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j
theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]
public def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev
public abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}
end Scale
public abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ
namespace Host
variable {s : Scale} (F : Host s)
public def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)
public def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, cash (-(i.val : ℤ)) * F.pinCounts x i
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [if_neg (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]
end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public def Near (ε x y : ℝ) : Prop :=
  ∃ z : ℤ, |x - y - modulus*z| ≤ ε
public def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹
theorem err_pos (n : ℕ) : 0 < err n := by
  exact inv_pos.mpr (pow_pos (by norm_num) _)
theorem err_nonneg (n : ℕ) : 0 ≤ err n := (err_pos n).le
@[simp] theorem err_zero : err 0 = 1 := by simp [err]
theorem err_strictAnti : StrictAnti err := by
  intro m n h
  exact inv_strictAnti₀ (pow_pos (by norm_num) _) (pow_lt_pow_right₀ (by norm_num) h)
theorem err_anti : Antitone err := err_strictAnti.antitone
theorem two_pow_mul_err_add (m n : ℕ) : 2^m * err (m + n) = err n := by
  rw [err, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  · rfl
  · exact pow_ne_zero _ (by norm_num)
theorem mul_err_budget {n m k c : ℕ}
    (hc : c ≤ 2^k) (hcost : k + m ≤ n) : c * err n ≤ err m :=
  (mul_le_mul (by exact_mod_cast hc) (err_anti hcost) (err_nonneg _) (pow_nonneg (by norm_num) _)).trans
    (two_pow_mul_err_add k m).le
namespace Near
variable {ε δ x y z : ℝ}
theorem of_abs (h : |x - y| ≤ ε) : Near ε x y :=
  ⟨0, by simpa using h⟩
theorem refl (x : ℝ) : Near 0 x x :=
  of_abs (by simp)
theorem mono (h : Near ε x y) (he : ε ≤ δ) : Near δ x y :=
  ⟨h.choose, h.choose_spec.trans he⟩
theorem relax {n m : ℕ} (h : Near (err n) x y) (hm : m ≤ n) : Near (err m) x y :=
  h.mono (err_anti hm)
 theorem symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨-i, ?_⟩
  rw [Int.cast_neg, show y-x-modulus* -(i:ℝ) = -(x-y-modulus*i) by ring, abs_neg]
  exact hi
theorem trans (h : Near ε x y) (j : Near δ y z) : Near (ε + δ) x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x-z-modulus*((a:ℝ)+b) = (x-y-modulus*a)+(y-z-modulus*b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
theorem trans_budget {m n k : ℕ} (h : Near (err m) x y) (j : Near (err n) y z)
    (hm : k < m) (hn : k < n) : Near (err k) x z := by
  refine ((h.relax hm).trans (j.relax hn)).mono ?_
  simpa [two_mul, Nat.add_comm 1 k] using (two_pow_mul_err_add 1 k).le
theorem add {x' y' : ℝ} (h : Near ε x y) (j : Near δ x' y') :
    Near (ε + δ) (x + x') (y + y') := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x+x'-(y+y')-modulus*((a:ℝ)+b) = (x-y-modulus*a)+(x'-y'-modulus*b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
variable {ι : Type*} {s : Finset ι} {e f g : ι → ℝ}
theorem sum (h : ∀ i ∈ s, Near (e i) (f i) (g i)) :
    Near (∑ i ∈ s, e i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.refl 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum_budget {n m k : ℕ} (h : ∀ i ∈ s, Near (err n) (f i) (g i))
    (hcard : s.card ≤ 2^k) (hcost : k + m ≤ n) :
    Near (err m) (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (Near.sum h).mono (by simpa using mul_err_budget hcard hcost)
theorem diag (h : Near ε x y) (hd : x = 1 + y) : 1 ≤ ε := by
  obtain ⟨i, hi⟩ := h
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - modulus*i| from le_trans (by exact_mod_cast j) hi
  rw [le_abs]
  have h : (2:ℤ) ≤ modulus := by exact_mod_cast two_le_modulus
  rcases le_or_gt i 0 with hi|hi
  · left; linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ modulus by omega) hi]
  · right; linarith [mul_le_mul_of_nonneg_left (show 1 ≤ i by omega)
      (show (0:ℤ) ≤ modulus by omega)]
end Near
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
public def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0
theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl
@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]
public def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}
namespace Codec
variable {C : Type} {σ : Type}
public structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)
public def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)
end Codec
namespace Soup
variable {s : Scale}
public def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool
public structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)
public def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)
public def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))
public def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))
end Soup
public def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)
namespace Codec
variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}
namespace Emissions
variable {I : Type} [Fintype I]
theorem emits (r : c.Emissions w S k q I) (h : Fintype.card I ≤ k) :
    c.Emits w S k q :=
  ⟨I, _, h, ⟨r⟩⟩
theorem apply (r : c.Emissions w S k q I) (x : σ) (b : C) :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  rw [Finset.sum_apply]
  rfl
theorem hit (r : c.Emissions w S k q I) {x : σ} {a : C} (ha : q x a ≠ 0) :
    ∃ i, a = r.dst i x := by
  by_contra hn
  apply ha
  exact (r.apply x a).trans (Finset.sum_eq_zero (fun i _ => if_neg (not_exists.mp hn i)))
public def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec
public def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp
public def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)
public def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm
end Emissions
namespace Emits
theorem congr (h : c.Emits w S k q) {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' := by
  have : q = q' := funext fun x => funext (he x)
  exact this ▸ h
theorem mono (h : c.Emits w S k q) {k'} (hk : k ≤ k') :
    c.Emits w S k' q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact (r.mono hk).emits (hI.trans hk)
theorem widen (h : c.Emits w S k q) {w'} (hw : w ≤ w') :
    c.Emits w' S k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).widen hw
    amount_easy i := (r.amount_easy i).widen hw
  }⟩⟩
theorem more (h : c.Emits w S k q) {S'} (hs : S ⊆ S') :
    c.Emits w S' k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).more hs
    amount_easy i := (r.amount_easy i).more hs
  }⟩⟩
theorem after (h : c.Emits w S k q) {S' t} (hs : Makes w S' t S) :
    c.Emits w S' (t+k) q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk := Nat.le_add_left k t
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount := r.amount
    dst_easy i := (r.dst_easy i).after hs
    amount_easy i := (r.amount_easy i).after hs
    small := (r.mono hk).small
    spec := r.spec
  }⟩⟩
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'
theorem zero : c.Emits w S k (fun _ => 0) :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩
theorem add (h : c.Emits w S k q) {q' k'} (h' : c.Emits w S k' q') :
    c.Emits w S (k+k') (fun x => q x + q' x) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  obtain ⟨J,_,hJ,⟨r'⟩⟩ := h'
  exact ((r.mono (Nat.le_add_right ..)).add (r'.mono (Nat.le_add_left ..))).emits
    (by simpa using Nat.add_le_add hI hJ)
theorem single {d : σ → C} {z : σ → ℤ} (hd : c.Easy w S k d)
    (hz : Digits w S k z) (hm : ∀ x, (z x).natAbs ≤ 2^k) (hk : 1 ≤ k) :
    c.Emits w S k (fun x => postAt (d x) (z x)) :=
  ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩
theorem finset_sum {I : Type*} (s : Finset I) {t : I → ℕ} {f : I → σ → C → ℤ}
    (h : ∀ i ∈ s, c.Emits w S (t i) (f i)) :
    c.Emits w S (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (c := c) (w := w) (S := S) (k := 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
theorem sum {I : Type*} [Fintype I] {f : I → σ → C → ℤ}
    (h : ∀ i, c.Emits w S k (f i)) :
    c.Emits w S (Fintype.card I * k) (fun x => ∑ i, f i x) := by
  simpa using finset_sum Finset.univ (fun i _ => h i)
theorem dense [Fintype C]
    (hq : ∀ b, Digits w S k (fun x => q x b))
    (hm : ∀ x b, (q x b).natAbs ≤ 2^k) (hs : Fintype.card C ≤ k) :
    c.Emits w S k q :=
  ⟨C,_,hs,⟨{
    dst b _ := b
    amount b x := q x b
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm x b
    spec x := by
      ext a
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩
variable {D : Type} {d : Codec D}
theorem embed (h : c.Emits w S k q)
    (send : σ → C → D) (h_inj : ∀ x, Function.Injective (send x))
    (h_easy : ∀ f : σ → C, c.Easy w S k f → d.Easy w S k (fun x => send x (f x)))
    (q' : σ → D → ℤ)
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) :
    d.Emits w S k q' := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  refine ⟨I,_,hI,⟨{
    dst i x := send x (r.dst i x)
    amount := r.amount
    dst_easy i := h_easy _ (r.dst_easy i)
    amount_easy := r.amount_easy
    small := r.small
    spec x := ?_
  }⟩⟩
  ext b
  simp only [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  · obtain ⟨a,rfl⟩ := hb
    simp only [(h_inj x).eq_iff, h_send]
    exact r.apply x a
  · rw [h_zero _ _ hb]
    symm
    exact Finset.sum_eq_zero fun _ _ => if_neg fun e => hb ⟨_,e.symm⟩
theorem inl (h : c.Emits w S k q) (d : Codec D) :
    (c.sum d).Emits w S k (fun x => Sum.elim (q x) 0) := by
  apply h.embed (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
  · intro f hf
    rintro ((_|i)|j)
    · exact Bit.const true
    · exact hf i
    · exact Bit.const (d.option.val none j)
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · exact (hy ⟨_,rfl⟩).elim
    · rfl
theorem inr (h : c.Emits w S k q) (d : Codec D) :
    (d.sum c).Emits w S k (fun x => Sum.elim 0 (q x)) := by
  apply h.embed (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
  · intro f hf
    rintro (j|(_|i))
    · exact Bit.const (d.option.val none j)
    · exact Bit.const true
    · exact hf i
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · rfl
    · exact (hy ⟨_,rfl⟩).elim
theorem sumElim {q' : σ → D → ℤ} {k' : ℕ}
    (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k+k') (fun x => Sum.elim (q x) (q' x)) := by
  apply ((h.inl d).add (h'.inr c)).congr
  rintro x (a|b) <;> simp
theorem tag (h : c.Emits w S k q) {u : σ → D} (hu : d.Easy w S k u) :
    (d.prod c).Emits w S k (fun x a => if a.1 = u x then q x a.2 else 0) := by
  apply h.embed (fun x a => (u x,a)) (fun _ _ _ he => congrArg Prod.snd he)
  · intro f hf
    rintro (i|j)
    · exact hu i
    · exact hf j
  · simp
  · rintro x ⟨a,b⟩ hne
    exact if_neg fun he => hne ⟨b,Prod.ext he.symm rfl⟩
theorem equiv (h : c.Emits w S k q) (e : D ≃ C) :
    (c.equiv e).Emits w S k (fun x a => q x (e a)) := by
  apply h.embed (fun _ => e.symm) (fun _ => e.symm.injective)
  · intro f hf i
    change Bit _ _ _ (fun x => c.val (e (e.symm (f x))) i)
    simpa using hf i
  · simp
  · exact fun _ b h => (h (e.symm.surjective b)).elim
theorem support_bound (h : c.Emits w S k q) (x : σ) :
    load (q x) ≤ k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  choose f hf using (fun a : {a // q x a ≠ 0} => r.hit a.property)
  refine (Nat.card_le_card_of_injective f ?_).trans (by simpa)
  intro a b he
  exact Subtype.ext (by rw [hf a, hf b, he])
theorem bound (h : c.Emits w S k q) (x : σ) (a : C) :
    (q x a).natAbs ≤ k * 2^k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  conv => lhs; rw [r.apply x a]
  exact (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2^k) (by
    intro i _
    split
    · exact r.small i x
    · exact Nat.zero_le _
    )).trans (by simpa using Nat.mul_le_mul_right (2^k) hI))
end Emits
end Codec
section support
variable {C D : Type*}
theorem load_eq_sum [Fintype C] (q : C → ℤ) :
    load q = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [load, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp
variable [Finite C]
theorem load_le_card (q : C → ℤ) : load q ≤ Nat.card C :=
  Nat.card_le_card_of_injective _ Subtype.val_injective
theorem load_pos_iff (q : C → ℤ) : 0 < load q ↔ ∃ a, q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨a,h⟩⟩,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨⟨⟨a,h⟩⟩,inferInstance⟩⟩
theorem load_zero : load (0 : C → ℤ) = 0 := by
  let := Fintype.ofFinite C
  simp [load_eq_sum]
theorem load_mono {q q' : C → ℤ} (h : ∀ a, q' a = 0 → q a = 0) :
    load q ≤ load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : q' a = 0
  · simp [ha, h a ha]
  · rw [if_pos ha]
    split <;> decide
theorem load_neg (q : C → ℤ) : load (-q) = load q :=
  le_antisymm (load_mono (by simp)) (load_mono (by simp))
theorem load_add_le (q q' : C → ℤ) : load (q+q') ≤ load q + load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.add_apply]
  split_ifs <;> omega
theorem load_finset_sum_le (s : Finset D) (q : D → C → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load (q i) := by
  induction s using Finset.induction_on with
  | empty => simp [load_zero]
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_postAt_le (a : C) (z : ℤ) : load (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  · intro b _ hb
    simp [postAt, hb]
theorem load_multiset_sum_le (m : Multiset D) (q : D → C → ℤ) :
    load (m.map q).sum ≤ (m.map (load <| q ·)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [load_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_sum_elim [Finite D] (q : C → ℤ) (q' : D → ℤ) :
    load (Sum.elim q q') = load q + load q' := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
theorem load_prod [Fintype D] (q : D × C → ℤ) :
    load q = ∑ i, load (fun a => q (i,a)) := by
  let := Fintype.ofFinite C
  simp [load_eq_sum, Fintype.sum_prod_type]
end support
namespace Soup.FastData
variable {s : Scale} {A : Soup s} {w k : ℕ}
public def mono (d : A.FastData w k) {w' k'} (hw : w ≤ w') (hk : k ≤ k') : A.FastData w' k' :=
  { row := d.row, coord := d.coord, key := d.key
    row_fast := (d.row_fast.widen hw).mono hk
    key_fast := (d.key_fast.widen hw).mono hk
    coord_fast := (d.coord_fast.widen hw).mono hk
    key_easy := (d.key_easy.widen hw).mono hk
    threshold_easy := (d.threshold_easy.widen hw).mono hk
    weight_easy := (d.weight_easy.widen hw).mono hk
    exp_small := fun r => (d.exp_small r).trans (Nat.pow_le_pow_right (by decide) hk)
    exp_easy := (d.exp_easy.widen hw).mono hk
    charge_emits := (d.charge_emits.widen hw).mono hk
    ext_emits := (d.ext_emits.widen hw).mono hk }
theorem load_charges (d : A.FastData w k) (m : Multiset A.Row) :
    load (A.charges m) ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, load_zero]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ k]
    exact (load_add_le _ _).trans (Nat.add_le_add (d.charge_emits.support_bound r) ih)
theorem charges_bound (d : A.FastData w k) (m : Multiset A.Row) (a : A.Coord) :
    (A.charges m a).natAbs ≤ m.card * (k * 2^k) := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (k * 2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.charge_emits.bound r a) ih)
theorem exponent_bound (d : A.FastData w k) (m : Multiset A.Row) :
    (A.exponent m).natAbs ≤ m.card * 2^k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.exponent]
  | cons r m ih =>
    rw [Soup.exponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.exp_small r) ih)
end Soup.FastData
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace Scale
open Codec
variable (s : Scale)
public abbrev Header := s.pid × Bool × s.Pin
public abbrev Invoc := s.Header × s.Cables
public abbrev pidCodec : Codec s.pid := word _
public abbrev pinCodec : Codec s.Pin := fin _
public abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
public abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
public abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec
end Scale
namespace Host
variable {s : Scale}
public def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c
public structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run
end Host
public def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchLocal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_LocalRule_finite_0 : ∀ (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule), Finite self.state := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.finite
public structure LocalRule.Small (r : LocalRule) (w : ℕ) : Prop where
  card : Nat.card r.state ≤ 2^w
  fst (s : r.state) (p : Port) : (r.msg s p).1 < 2^w
  snd (s : r.state) (p : Port) : (r.msg s p).2 < 2^w
  wt (s : r.state) : |r.wt s| ≤ 1
theorem LocalRule.Small.mono {r : LocalRule} {w w' : ℕ}
    (h : r.Small w) (hw : w ≤ w') : r.Small w' :=
  let hle := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  ⟨h.card.trans hle,
   fun s p => (h.fst s p).trans_le hle, fun s p => (h.snd s p).trans_le hle, h.wt⟩
variable {V I : Type}
public def LocalRule.messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) : ℕ × ℕ :=
  (r d.1).msg (s d.1) d.2
theorem LocalRule.card_states [Finite V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) :
    Nat.card (∀ v, (r v).state) ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card (α := V),
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun v _ => (hr v).card
theorem LocalRule.abs_prod_wt [Fintype V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) (s : ∀ v, (r v).state) :
    |∏ v, (r v).wt (s v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun v _ => (hr v).wt _)
namespace Map
variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)
public structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip (d : Dart V) (hd : d ∉ Set.range leg) : m (G.flip d) = (m d).swap
  leg (i : I) : m (leg i) = x i
open Classical in
public def partition : ℤ :=
  ∑ᶠ s : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v)
    else 0
open Classical in
theorem partition_eq [Fintype V] [Fintype (∀ v, (r v).state)] :
    G.partition r leg x =
      ∑ s : ∀ v, (r v).state,
        if G.Matched leg x (LocalRule.messages r s) then ∏ v, (r v).wt (s v)
        else 0 := by
  simp only [partition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
theorem abs_partition_le [Finite V] {w : ℕ} (hr : ∀ v, (r v).Small w) :
    |G.partition r leg x| ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  rw [partition_eq]
  calc
    _ ≤ ∑ _s : ∀ v, (r v).state, (1:ℤ) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ => ?_)
      split
      · exact LocalRule.abs_prod_wt hr s
      · simp
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_eq_nat_card]
      exact_mod_cast LocalRule.card_states hr
end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch
public structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ
namespace Piece
variable {s : ℕ}
public def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg
public structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)
end Piece
public def CanExpand {flavor : Flavor} [Working flavor] (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, Expands (G.partition r leg x)
        (fun i => (t i).e) (fun i => (t i).eval x)
end Patch
public def PatchRule {flavor : Flavor} [Working flavor] : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w
public def CrossingImpliesPatch : Prop :=
  CrossingRule → PatchRule
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSocket ===
section
section
noncomputable section
namespace Multiset
variable {I J X Y : Type*}
public def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f
theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!
theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  rw [map_map]; rfl
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl
theorem sum_tab [Fintype I] [AddCommMonoid X] (f : I → X) : (tab f).sum = ∑ i, f i := by
  rw [tab_def]; rfl
theorem bind_tab [Fintype I] (f : I → X) (g : X → Multiset Y) :
    (tab f).bind g = ∑ i, g (f i) := by
  rw [tab_def, bind_map]; rfl
variable [Finite I] [Finite J]
@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..
@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]
@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]
theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]
theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl
theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})
theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]
universe u
theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩
theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]
theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]
theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]
theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public abbrev Socket (K : Type*) := K × K
variable {K K' X : Type*} {V W : Type}
public def InBal (s : Multiset (Socket K)) : Prop := s.map Prod.swap = s
public def sockets (sock : X → Port → Socket K) (m : Multiset X) : Multiset (Socket K) :=
  m.bind fun x => Multiset.tab (sock x)
public def Bal (sock : X → Port → Socket K) (m : Multiset X) : Prop :=
  InBal (sockets sock m)
public abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) : K :=
  sock (f d.1) d.2
public def Map.Match (G : Map V) (s : Dart V → Socket K) : Prop :=
  ∀ d, s (G.flip d) = (s d).swap
@[simp] theorem inBal_zero : InBal (0 : Multiset (Socket K)) := rfl
theorem InBal.add {s t : Multiset (Socket K)} (hs : InBal s) (ht : InBal t) :
    InBal (s + t) := by rw [InBal, Multiset.map_add, hs, ht]
theorem InBal.map {s : Multiset (Socket K)} (hs : InBal s)
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap) :
    InBal (s.map f) := by
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map, hs]
theorem inBal_map {s : Multiset (Socket K)}
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap)
    (hi : Function.Injective f) :
    InBal (s.map f) ↔ InBal s := by
  refine ⟨fun h => ?_, fun h => h.map f hf⟩
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map] at h
  exact Multiset.map_injective hi h
theorem InBal.filter {s : Multiset (Socket K)} (hs : InBal s)
    (p : Socket K → Prop) [DecidablePred p] (hp : ∀ k, p k.swap ↔ p k) :
    InBal (s.filter p) := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr (p := p ∘ Prod.swap) (q := p) (fun k _ => hp k))
theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]
theorem inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ g : I → I, Function.Involutive g ∧
      ∀ i, p (g i) = (p i).swap := by
  rw [InBal, Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm, ?_⟩
  rintro ⟨g,hg,h⟩
  exact Multiset.tab_eq_iff.mpr ⟨hg.toPerm, fun i => (h i).symm⟩
theorem sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod (onPorts sock f)]
  rfl
theorem bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal, sockets_tab, inBal_tab]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩, h⟩, fun ⟨G,h⟩ => ⟨_, G.involutive, h⟩⟩
theorem Map.Match.unique {s : Dart V → Socket K} {G H : Map V}
    (hG : G.Match s) (hH : H.Match s) (hi : Function.Injective s) : G = H := by
  apply Map.ext; funext d
  exact hi ((hG d).trans (hH d).symm)
theorem Map.Match.rename {s : Dart V → Socket K} {G : Map V}
    (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match (s ∘ onDart e.symm) := by
  intro d
  simpa [Map.rename_flip, onDart] using h (onDart e.symm d)
variable {A : Type}
public def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i), e.nbr i)
theorem Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun u => (e u).self) v := by
  constructor
  · intro h v
    apply Env.ext
    · rfl
    exact funext fun i => congrArg Prod.fst (h (v,i)).symm
  · intro h d
    dsimp only [onPorts]
    conv_lhs => rw [h]
    conv_rhs => rw [h d.1]
    simp [Env.sock]
theorem Map.match_env_of (G : Map V) (f : V → A) :
    G.Match (onPorts Env.sock (G.env f)) :=
  match_env.mpr fun _ => rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarKnit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Knit (b : ℕ) (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (hm : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Knit_finite_0 : ∀ {b : ℕ} {D : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit b D), Finite self.R := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.finite
namespace Knit
variable {b : ℕ} {D : Type} (L : Knit b D)
public def roots (m : Multiset L.R) : ℕ :=
  (m.map L.terminal).count (some ⟨0, L.pos⟩)
public def Exposes (x : Fin b → Bool) (m : Multiset L.R) : Prop :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i
public structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m
 public structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows
theorem Cfg.ext {x : Fin b → Bool} {a c : L.Cfg x} (h : a.rows = c.rows) : a = c := by cases a; cases c; cases h; rfl
public def cost (m : Multiset L.R) : D → ℤ :=
  (m.map L.charge).sum
variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]
@[simp] theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]
theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R}
    (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq hcount.symm)).1
  exact ⟨v⟩
theorem Valid.sound (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le
theorem Valid.exists_match (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal
theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1
theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := by
  intro v w h'
  have : ((v,0) : Dart V) = (w,0) := h.sock_inj hf (by simp [onPorts, h'])
  exact congrArg Prod.fst this
theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)
public instance : Fintype (L.Cfg x) := by
  letI := Fintype.ofFinite L.R
  have : Finite (L.Cfg x) :=
    Finite.of_injective (fun c => (⟨c.rows, c.valid.nodup⟩ : Finset L.R))
      fun _ _ h => Cfg.ext L (congrArg Finset.val h)
  exact Fintype.ofFinite _
theorem roots_eq_of_panel {f : V → L.R} {G : Map V} (hp : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((huniq a a.2).trans (huniq b b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem existsUnique_valid (hb : Bal L.sock m) (hroot : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have hV : Nonempty V := by
    exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by simpa [← Multiset.card_eq_zero] using hne))
  obtain ⟨_,hp⟩ := L.sound hV G f hm hroot
  refine ⟨(fun i => L.bit (f (hp.root i))), ⟨hb, roots_eq_of_panel hp, ?_⟩, ?_⟩
  · rw [exposes_tab]
    intro v i hv
    rw [hp.eq_root hv]
  · intro x hx
    funext i
    exact (exposes_tab.mp hx.exposes _ i (hp.terminal_root i)).symm
end Knit
public structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1
public def Kit.weight {b : ℕ} {D : Type} (L : Kit b D) (m : Multiset L.R) : ℤ :=
  (m.map L.wt).prod
public structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D
namespace CostGate
variable {D : Type}
public def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
public def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ
end CostGate
variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)
open Classical in
public def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      cash (C.exponent j cost) * ((∏ i, (bundle i).weight (c i).rows : ℤ) : ℝ)
    else 0
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Slab_finite_0 : ∀ {b : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab b), Finite self.V := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
public structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w
theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩
open Classical in
public def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0
end Slab
namespace Grammar
public structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height
public structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        (cash j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Grammar_Compression_finite_0 : ∀ {flavor : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor} [inst : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Working flavor] {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : (a : A) → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab (b a)} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression s z t S), Finite self.D := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.finite
end Grammar
public def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)
public def PatchImpliesCompression : Prop := PatchRule → HasCompression
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
section
variable {flavor : Flavor} [Working flavor]
public def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)
public def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA
public def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB
theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this
end
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

namespace OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch ∧
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA

def H3 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB

def H4 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H1_R1_H1_R1_H1_R1.H1 :=
  fun h1 h2 h3 h4 =>
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
      h1 h2.1 h4 h2.2 h3

end OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H1_R1_H1_R1_H1_R1_H1_R1
