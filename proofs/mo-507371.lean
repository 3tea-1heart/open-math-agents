import OMAStatements.S_mo_507371

/-
以下 Bk 部分改编自 https://github.com/hzyhhzy/large-cardinal-research
版本 0906c34，berkeley/lean。将可定义性证明展开为普通推导。

MIT License

Copyright (c) 2026 hzyhhzy

Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to
the following conditions:

The above copyright notice and this permission notice shall be
included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY
CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT,
TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/


/- FirstOrder -/
/-! First-order predicates with parameters and unique descriptions.
The context keeps track of the free variables. Adding one variable adds
a Cartesian factor to its space of assignments. Only membership and
equality are atomic. -/
namespace Bk

structure Ctx (V : Type) where
  I : Type
  var : (I → V) → Prop

variable {V : Type}

def Ctx.more (Γ : Ctx V) : Ctx V where
  I := Γ.I × V
  var x := x = Prod.snd ∨ ∃ y, Γ.var y ∧ x = fun i => y i.1

def Ctx.nil (V : Type) : Ctx V where
  I := Unit
  var _ := False

section Syntax
variable [Membership V V]

mutual
inductive DT : (Γ : Ctx V) → (Γ.I → V) → Prop
| par {Γ : Ctx V} (x : V) : DT Γ (fun _ => x)
| var {Γ : Ctx V} {x} : Γ.var x → DT Γ x
| unique {Γ : Ctx V} {f} {p : Γ.I → V → Prop} :
    DP Γ.more (fun i => p i.1 i.2) →
    (∀ i y, p i y ↔ y = f i) → DT Γ f

inductive DP : (Γ : Ctx V) → (Γ.I → Prop) → Prop
| mem {Γ : Ctx V} {x y} : DT Γ x → DT Γ y → DP Γ (fun i => x i ∈ y i)
| eq {Γ : Ctx V} {x y} : DT Γ x → DT Γ y → DP Γ (fun i => x i = y i)
| neg {Γ : Ctx V} {p} : DP Γ p → DP Γ (fun i => ¬ p i)
| and {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i ∧ q i)
| or {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i ∨ q i)
| imp {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i → q i)
| iff {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i ↔ q i)
| all {Γ : Ctx V} {p : Γ.I → V → Prop} :
    DP Γ.more (fun i => p i.1 i.2) → DP Γ (fun i => ∀ x, p i x)
| ex {Γ : Ctx V} {p : Γ.I → V → Prop} :
    DP Γ.more (fun i => p i.1 i.2) → DP Γ (fun i => ∃ x, p i x)
end

def D₁ (p : V → Prop) := ∀ {Γ : Ctx V} {x}, DT Γ x → DP Γ (fun i => p (x i))
def D₂ (p : V → V → Prop) := ∀ {Γ : Ctx V} {x y}, DT Γ x → DT Γ y → DP Γ (fun i => p (x i) (y i))
def D₃ (p : V → V → V → Prop) := ∀ {Γ : Ctx V} {x y z}, DT Γ x → DT Γ y → DT Γ z → DP Γ (fun i => p (x i) (y i) (z i))
def T₁ (f : V → V) := ∀ {Γ : Ctx V} {x}, DT Γ x → DT Γ (fun i => f (x i))
def T₂ (f : V → V → V) := ∀ {Γ : Ctx V} {x y}, DT Γ x → DT Γ y → DT Γ (fun i => f (x i) (y i))
def T₃ (f : V → V → V → V) := ∀ {Γ : Ctx V} {x y z}, DT Γ x → DT Γ y → DT Γ z → DT Γ (fun i => f (x i) (y i) (z i))
end Syntax

/-- The schemes range over first-order formulas with parameters.
Sets and all internal function graphs are elements of V. -/
class ZF (V : Type) extends Membership V V where
  extensionality : ∀ {x y : V}, (∀ z : V, z ∈ x ↔ z ∈ y) → x = y
  empty : V
  empty_ax : ∀ z : V, z ∉ empty
  pairing : ∀ x y : V, ∃ u : V, ∀ z : V, z ∈ u ↔ z = x ∨ z = y
  union_ax : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∀ w : V, w ∈ z → w ∈ x
  infinity : ∃ a : V, empty ∈ a ∧ ∀ x : V, x ∈ a →
    ∃ y : V, y ∈ a ∧ ∀ z : V, z ∈ y ↔ z ∈ x ∨ z = x
  regular : ∀ {x : V}, x ≠ empty → ∃ y : V, y ∈ x ∧ ∀ z : V, z ∈ y → z ∉ x
  separate : ∀ (a : V) (p : V → Prop), D₁ p → ∃ b : V, ∀ z : V, z ∈ b ↔ z ∈ a ∧ p z
  replace : ∀ (a : V) (f : V → V), T₁ f → ∃ b : V, ∀ z : V, z ∈ b ↔ ∃ x : V, x ∈ a ∧ z = f x

instance [ZF V] : EmptyCollection V := ⟨ZF.empty⟩
instance [ZF V] : HasSubset V := ⟨fun x y => ∀ z : V, z ∈ x → z ∈ y⟩

end Bk

/- Def -/
namespace Bk
variable {V : Type} [ZF V]
variable {Γ Δ : Ctx V} {x y : Γ.I → V} {p q : Γ.I → Prop}

def Weaken (Γ Δ : Ctx V) (f : Δ.I → Γ.I) :=
  ∀ x, Γ.var x → Δ.var (fun i => x (f i))

omit [ZF V] in
theorem Weaken.more {f : Δ.I → Γ.I} (h : Weaken Γ Δ f) :
    Weaken Γ.more Δ.more (fun i => (f i.1, i.2)) := by
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,h _ hx,rfl⟩

mutual
theorem DT.move {Γ : Ctx V} {x : Γ.I → V} (hx : DT Γ x) {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    DT Δ (fun i => x (f i)) :=
  match hx with
  | .par c => .par c
  | .var h => .var (hf _ h)
  | .unique h e => .unique (h.move hf.more) (fun i v => e (f i) v)

theorem DP.move {Γ : Ctx V} {p : Γ.I → Prop} (hp : DP Γ p) {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    DP Δ (fun i => p (f i)) :=
  match hp with
  | .mem a b => .mem (a.move hf) (b.move hf)
  | .eq a b => .eq (a.move hf) (b.move hf)
  | .neg a => .neg (a.move hf)
  | .and a b => .and (a.move hf) (b.move hf)
  | .or a b => .or (a.move hf) (b.move hf)
  | .imp a b => .imp (a.move hf) (b.move hf)
  | .iff a b => .iff (a.move hf) (b.move hf)
  | .ex a => .ex (a.move hf.more)
  | .all a => .all (a.move hf.more)
end

theorem DT.last : DT Γ.more (fun i => i.2) := .var (.inl rfl)
theorem DT.old (h : DT Γ x) : DT Γ.more (fun i => x i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x,hx,rfl⟩

theorem DP.old (h : DP Γ p) : DP Γ.more (fun i => p i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x,hx,rfl⟩

theorem DP.congr (hp : DP Γ p) (e : ∀ i, p i ↔ q i) : DP Γ q := by
  rw [← funext fun i => propext (e i)]; exact hp

theorem DT.sub (hx : DT Γ x) (hy : DT Γ y) : DP Γ (fun i => x i ⊆ y i) :=
  DP.all (p := fun i z => z ∈ x i → z ∈ y i)
    (.imp (.mem .last hx.old) (.mem .last hy.old))

theorem DT.ne (hx : DT Γ x) (hy : DT Γ y) : DP Γ (fun i => x i ≠ y i) :=
  .neg (.eq hx hy)

theorem DT.notMem (hx : DT Γ x) (hy : DT Γ y) : DP Γ (fun i => x i ∉ y i) :=
  .neg (.mem hx hy)

end Bk

/- DefTac -/
namespace Bk
variable {V : Type} [ZF V] {Γ : Ctx V}

theorem DT.previous {f : Γ.more.I → V}
    (h : DT Γ (fun i => f (i,∅))) (e : ∀ i, f i = f (i.1,∅)) : DT Γ.more f := by
  exact (funext e).symm ▸ (DT.old h : DT Γ.more (fun i => f (i.1,∅)))

theorem DP.previous {p : Γ.more.I → Prop}
    (h : DP Γ (fun i => p (i,∅))) (e : ∀ i, p i = p (i.1,∅)) : DP Γ.more p := by
  exact (funext e).symm ▸ (DP.old h : DP Γ.more (fun i => p (i.1,∅)))
end Bk

/- Sets -/
/-! Basic set operations in an arbitrary (possibly nonstandard) ZF model. -/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {a b x y z : V}

theorem ext (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := ZF.extensionality h
theorem foundation (h : x ≠ ∅) : ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x := ZF.regular h
@[simp] theorem not_mem_empty (x : V) : x ∉ (∅ : V) := ZF.empty_ax x
theorem exists_mem (h : x ≠ ∅) : ∃ y, y ∈ x := by
  obtain ⟨y, hy, _⟩ := foundation h
  exact ⟨y, hy⟩

def up (x y : V) : V := Classical.choose (ZF.pairing x y)
def un (x : V) : V := Classical.choose (ZF.union_ax x)
def pow (x : V) : V := Classical.choose (ZF.power x)
def op (x y : V) := up (up x x) (up x y)

theorem mem_up : z ∈ up x y ↔ z = x ∨ z = y := Classical.choose_spec (ZF.pairing x y) z
theorem mem_un : z ∈ un x ↔ ∃ y, y ∈ x ∧ z ∈ y := Classical.choose_spec (ZF.union_ax x) z
theorem mem_pow : z ∈ pow x ↔ z ⊆ x := Classical.choose_spec (ZF.power x) z

theorem elem_iff {p : V → Prop} (h : ∀ z, z ∈ x ↔ p z) :
    (∀ z, z ∈ y ↔ p z) ↔ y = x := by
  constructor
  · exact fun g => ext fun z => (g z).trans (h z).symm
  · exact fun e => e.symm ▸ h

section
variable {Γ : Ctx V} {u v : Γ.I → V}
theorem up_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => up (u i) (v i)) := by
  refine DT.unique (p := fun i w => ∀ z, z ∈ w ↔ z = u i ∨ z = v i) ?_ ?_
  · apply DP.all; apply DP.iff; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.or; apply DP.eq; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption
  · exact fun _ _ => elem_iff fun _ => mem_up
theorem un_df (hu : DT Γ u) : DT Γ (fun i => un (u i)) := by
  refine DT.unique (p := fun i w => ∀ z, z ∈ w ↔ ∃ y, y ∈ u i ∧ z ∈ y) ?_ ?_
  · apply DP.all; apply DP.iff; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last
  · exact fun _ _ => elem_iff fun _ => mem_un
theorem pow_df (hu : DT Γ u) : DT Γ (fun i => pow (u i)) := by
  refine DT.unique (p := fun i w => ∀ z, z ∈ w ↔ z ⊆ u i) ?_ ?_
  · apply DP.all; apply DP.iff; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption
  · exact fun _ _ => elem_iff fun _ => mem_pow
theorem op_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => op (u i) (v i)) :=
  up_df (up_df hu hu) (up_df hu hv)
end

def ifSet (p : Prop) (u v : V) : V :=
  @ite V p (Classical.propDecidable p) u v
omit [ZF V] in
theorem ifSet_pos {p : Prop} (hp : p) : ifSet p x y = x := if_pos hp
omit [ZF V] in
theorem ifSet_neg {p : Prop} (hp : ¬p) : ifSet p x y = y := if_neg hp
theorem ifSet_df {Γ : Ctx V} {p : Γ.I → Prop} {u v : Γ.I → V}
    (hp : DP Γ p) (hu : DT Γ u) (hv : DT Γ v) :
    DT Γ (fun i => ifSet (p i) (u i) (v i)) := by
  refine DT.unique (p := fun i w => (p i ∧ w = u i) ∨ (¬ p i ∧ w = v i)) ?_ ?_
  · apply DP.or; apply DP.and; refine DP.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply DP.neg; refine DP.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption
  · intro i w
    by_cases h : p i
    · simp [ifSet, h]
    · simp [ifSet, h]

/-- Unique description with empty-set default. -/
def desc (p : V → Prop) : V := by
  classical
  exact if h : ∃ x : V, ∀ y : V, p y ↔ y = x then Classical.choose h else ∅

theorem desc_eq {p : V → Prop} (h : p x) (u : ∀ y, p y → y = x) : desc p = x := by
  have a : ∃ v, ∀ y, p y ↔ y = v := ⟨x, fun y => ⟨u y, fun e => e.symm ▸ h⟩⟩
  unfold desc
  rw [dif_pos a]
  exact ((Classical.choose_spec a x).mp h).symm

theorem DP.skip {Γ : Ctx V} {p : Γ.more.I → Prop} (h : DP Γ.more p) :
    DP Γ.more.more (fun i => p (i.1.1, i.2)) := by
  apply h.move (f := fun i : Γ.more.more.I => (i.1.1, i.2))
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,Or.inr ⟨_,hx,rfl⟩,rfl⟩

theorem desc_df {Γ : Ctx V} {p : Γ.I → V → Prop}
    (hp : DP Γ.more (fun i => p i.1 i.2)) :
    DT Γ (fun i => desc (p i)) := by
  let E := fun i w => ∀ z, p i z ↔ z = w
  have hE : DP Γ.more (fun i => E i.1 i.2) :=
    DP.all (p := fun i : Γ.more.I => fun z => p i.1 z ↔ z = i.2)
      (hp.skip.iff (.eq .last DT.last.old))
  have hEx : DP Γ (fun i => ∃ z, E i z) := DP.ex (p := E) hE
  refine DT.unique (p := fun i w => E i w ∨ (¬(∃ z, E i z) ∧ w = ∅)) ?_ ?_
  · exact hE.or (hEx.old.neg.and (.eq .last (.par ∅)))
  · intro i w
    by_cases h : ∃ z, E i z
    · obtain ⟨z,hz⟩ := h
      have u : desc (p i) = z := desc_eq ((hz z).mpr rfl) fun y => (hz y).mp
      rw [u]
      exact ⟨fun a => a.elim (fun hw => (hz w).mp ((hw w).mpr rfl))
        (fun l => (l.1 ⟨z,hz⟩).elim), fun e => Or.inl (e.symm ▸ hz)⟩
    · unfold E at *
      rw [desc, dif_neg h]
      exact ⟨fun a => a.elim (fun e => (h ⟨w,e⟩).elim) And.right, fun e => .inr ⟨h,e⟩⟩

def sep (a : V) (p : V → Prop) := desc fun b : V => ∀ z, z ∈ b ↔ z ∈ a ∧ p z
def repl (a : V) (f : V → V) := desc fun b : V => ∀ z, z ∈ b ↔ ∃ x, x ∈ a ∧ z = f x
def app (g x : V) := desc fun y : V => op x y ∈ g
def graph (a : V) (f : V → V) := repl a (fun x => op x (f x))
def cap (a b : V) := sep a (fun z => z ∈ b)
def diff (a b : V) := sep a (fun z => z ∉ b)

theorem mem_sep {p : V → Prop} (d : D₁ p) : z ∈ sep a p ↔ z ∈ a ∧ p z := by
  obtain ⟨b,h⟩ := ZF.separate a p d
  rw [sep,desc_eq h (fun _ => (elem_iff h).mp)]
  exact h z

theorem mem_repl {f : V → V} (d : T₁ f) : z ∈ repl a f ↔ ∃ x, x ∈ a ∧ z = f x := by
  obtain ⟨b,h⟩ := ZF.replace a f d
  rw [repl,desc_eq h (fun _ => (elem_iff h).mp)]
  exact h z

theorem mem_cap : z ∈ cap a b ↔ z ∈ a ∧ z ∈ b := mem_sep (by (repeat intro); apply DP.mem; assumption; apply DT.par)
theorem mem_diff : z ∈ diff a b ↔ z ∈ a ∧ z ∉ b := mem_sep (by (repeat intro); apply DP.neg; apply DP.mem; assumption; apply DT.par)

theorem DT.skip {Γ : Ctx V} {p : Γ.more.I → V} (h : DT Γ.more p) :
    DT Γ.more.more (fun i => p (i.1.1, i.2)) := by
  apply h.move (f := fun i : Γ.more.more.I => (i.1.1, i.2))
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,Or.inr ⟨_,hx,rfl⟩,rfl⟩

section
variable {Γ : Ctx V} {u v : Γ.I → V}
theorem sep_df {p : Γ.I → V → Prop} (hu : DT Γ u)
    (hp : DP Γ.more (fun i => p i.1 i.2)) : DT Γ (fun i => sep (u i) (p i)) := by
  unfold sep
  apply desc_df
  apply DP.all
  exact DP.iff (.mem .last DT.last.old) (.and (.mem .last hu.old.old) hp.skip)

theorem repl_df {f : Γ.I → V → V} (hu : DT Γ u)
    (hf : DT Γ.more (fun i => f i.1 i.2)) : DT Γ (fun i => repl (u i) (f i)) := by
  unfold repl
  apply desc_df
  apply DP.all
  apply DP.iff
  · apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last
  · apply DP.ex
    exact .and (.mem .last hu.old.old.old) (.eq DT.last.old hf.skip.skip)

theorem app_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => app (u i) (v i)) := by
  unfold app
  apply desc_df; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption
theorem graph_df {f : Γ.I → V → V} (hu : DT Γ u)
    (hf : DT Γ.more (fun i => f i.1 i.2)) : DT Γ (fun i => graph (u i) (f i)) := by
  unfold graph
  apply repl_df hu
  exact op_df DT.last hf

theorem cap_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => cap (u i) (v i)) := by
  unfold cap
  apply sep_df; assumption; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption
theorem diff_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => diff (u i) (v i)) := by
  unfold diff
  apply sep_df; assumption; apply DP.neg; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption
end

theorem op_inj {a b c d : V} (h : op a b = op c d) : a = c ∧ b = d := by
  have pick {u v s t : V} (e : up u v = up s t) : u = s ∨ u = t :=
    mem_up.mp (e ▸ (mem_up.mpr (Or.inl rfl) : u ∈ up u v))
  have pick' {u v s t : V} (e : up u v = up s t) : v = s ∨ v = t :=
    mem_up.mp (e ▸ (mem_up.mpr (Or.inr rfl) : v ∈ up u v))
  have ha : a = c := by
    rcases pick h with e|e
    · exact (pick e).elim id id
    · exact ((pick e.symm).elim id id).symm
  subst c
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    rcases pick' h with e|e
    · exact Or.inl ((pick' e).elim id id)
    · exact pick' e
  rcases hb with rfl|e
  · rcases pick' h.symm with e|e <;> exact ((pick' e).elim id id).symm
  · exact e

theorem op_inj_iff {a b c d : V} : op a b = op c d ↔ a = c ∧ b = d :=
  ⟨op_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem mem_graph {f : V → V} (d : T₁ f) :
    z ∈ graph a f ↔ ∃ x, x ∈ a ∧ z = op x (f x) :=
  mem_repl (f := fun x => op x (f x)) (by (repeat intro); apply op_df; assumption; apply d; assumption)

theorem op_mem_graph {f : V → V} (d : T₁ f) :
    op x y ∈ graph a f ↔ x ∈ a ∧ y = f x := by
  rw [mem_graph d]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨rfl,rfl⟩ := op_inj h
    exact ⟨hz,rfl⟩
  · exact fun ⟨h,e⟩ => ⟨x,h,congrArg (op x) e⟩

theorem app_graph {f : V → V} (d : T₁ f) (hx : x ∈ a) :
    app (graph a f) x = f x := by
  unfold app
  exact desc_eq ((op_mem_graph d).mpr ⟨hx,rfl⟩)
    fun _ h => ((op_mem_graph d).mp h).2

/-- The graph has exactly the indicated domain. -/
def IsFun (g a b : V) : Prop :=
  g = graph a (app g) ∧ ∀ x, x ∈ a → app g x ∈ b

theorem IsFun_df {Γ : Ctx V} {g a b : Γ.I → V}
    (hg : DT Γ g) (ha : DT Γ a) (hb : DT Γ b) :
    DP Γ (fun i => IsFun (g i) (a i) (b i)) := by
  unfold IsFun
  apply DP.and; apply DP.eq; assumption; apply graph_df; assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

variable {g : V}
theorem IsFun.app (hf : IsFun g a b) (hx : x ∈ a) : app g x ∈ b := hf.2 x hx

theorem IsFun.mem (hf : IsFun g a b) : z ∈ g ↔ ∃ x, x ∈ a ∧ z = op x (Bk.app g x) :=
  Iff.trans (show z ∈ g ↔ z ∈ graph a (Bk.app g) by exact iff_of_eq (congrArg (fun f => z ∈ f) hf.1))
    (mem_graph (by (repeat intro); apply app_df; apply DT.par; assumption))

theorem IsFun.op_mem (hf : IsFun g a b) : op x y ∈ g ↔ x ∈ a ∧ y = Bk.app g x :=
  Iff.trans (iff_of_eq (congrArg (fun f => op x y ∈ f) hf.1)) (op_mem_graph (by (repeat intro); apply app_df; apply DT.par; assumption))

theorem IsFun.ext {g' b' : V} (h : IsFun g a b) (h' : IsFun g' a b')
    (e : ∀ x, x ∈ a → Bk.app g x = Bk.app g' x) : g = g' := by
  apply Bk.ext
  intro z
  rw [h.mem,h'.mem]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,he.trans (congrArg (op u) (e u hu))⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,he.trans (congrArg (op u) (e u hu).symm)⟩

theorem isFun_graph {f : V → V} (d : T₁ f) (h : ∀ x, x ∈ a → f x ∈ b) :
    IsFun (graph a f) a b := by
  constructor
  · apply ext
    intro z
    rw [mem_graph d,mem_graph (by (repeat intro); apply app_df; apply DT.par; assumption)]
    constructor <;> rintro ⟨x,hx,he⟩ <;>
      exact ⟨x,hx,by simpa only [app_graph d hx] using he⟩
  · intro x hx
    rw [app_graph d hx]
    exact h x hx

def bin (a b : V) := un (up a b)
theorem mem_bin : z ∈ bin a b ↔ z ∈ a ∨ z ∈ b := by
  simp only [bin,mem_un,mem_up]
  constructor
  · rintro ⟨y,(rfl|rfl),hy⟩
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (h|h)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩

theorem bin_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DT Γ (fun i => bin (u i) (v i)) := un_df (up_df hu hv)

theorem op_mem_pow (h : x ∈ a) (k : y ∈ a) : op x y ∈ pow (pow a) := by
  apply mem_pow.mpr
  intro w hw
  rcases mem_up.mp hw with rfl|rfl
  · apply mem_pow.mpr
    intro z hz
    rcases mem_up.mp hz with rfl|rfl <;> exact h
  · apply mem_pow.mpr
    intro z hz
    rcases mem_up.mp hz with rfl|rfl
    · exact h
    · exact k

def funcs (a b : V) := sep (pow (pow (pow (bin a b)))) (fun f => IsFun f a b)

theorem funcs_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DT Γ (fun i => funcs (u i) (v i)) := by
  unfold funcs
  apply sep_df; apply pow_df; apply pow_df; apply pow_df; apply bin_df; assumption; assumption; apply IsFun_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption

theorem mem_funcs : g ∈ funcs a b ↔ IsFun g a b := by
  unfold funcs
  rw [mem_sep (by (repeat intro); apply IsFun_df; assumption; apply DT.par; apply DT.par)]
  refine ⟨And.right, fun hg => ⟨mem_pow.mpr ?_, hg⟩⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hg.mem.mp hz
  exact op_mem_pow (mem_bin.mpr (Or.inl hu)) (mem_bin.mpr (Or.inr (hg.app hu)))

end
end Bk

/- Ordinal -/
/-!
# Ordinals in the ambient set model

The given model need not be externally well-founded. All uses of induction
are on sets and use the model's own Foundation or minimal-element property.
-/


namespace Bk

noncomputable section

variable {V : Type} [ZF V]

/-- A transitive set. -/
def TransSet (x : V) : Prop := ∀ y, y ∈ x → y ⊆ x

/-- A von Neumann ordinal. -/
def Ord (x : V) : Prop := TransSet x ∧ ∀ y, y ∈ x → TransSet y

/-- The successor of a set, used in particular on ordinals. -/
def succ (x : V) : V := un (up x (up x x))

/-- The model's minimal-element condition for a relation on a set. -/
def WFOn (a : V) (R : V → V → Prop) : Prop :=
  ∀ s : V, s ⊆ a → s ≠ ∅ → ∃ x, x ∈ s ∧ ∀ y, y ∈ s → ¬ R y x

variable {x y z a b h : V}

theorem mem_succ : y ∈ succ x ↔ y ∈ x ∨ y = x := by
  constructor
  · intro hy
    obtain ⟨w, hw, hyw⟩ := mem_un.mp hy
    rcases mem_up.mp hw with hw | hw
    · subst w; exact Or.inl hyw
    · subst w; exact Or.inr ((mem_up.mp hyw).elim id id)
  · rintro (hy | rfl)
    · exact mem_un.mpr ⟨_, mem_up.mpr (Or.inl rfl), hy⟩
    · exact mem_un.mpr ⟨_, mem_up.mpr (Or.inr rfl), mem_up.mpr (Or.inl rfl)⟩

theorem self_mem_succ (a : V) : a ∈ succ a :=
  mem_succ.mpr (Or.inr rfl)

theorem neEmpty_of_mem (hx : x ∈ a) : a ≠ ∅ := by
  intro ha
  rw [ha] at hx
  exact not_mem_empty x hx

theorem mem_not_self (a : V) : a ∉ a := by
  intro h
  have ha : a ∈ up a a := mem_up.mpr (Or.inl rfl)
  obtain ⟨x, hx, hm⟩ := foundation (neEmpty_of_mem ha)
  have : x = a := (mem_up.mp hx).elim id id
  subst x
  exact hm a h ha

theorem mem_asymm (hxy : x ∈ y) : y ∉ x := by
  intro hyx
  have hx : x ∈ up x y := mem_up.mpr (Or.inl rfl)
  have hy : y ∈ up x y := mem_up.mpr (Or.inr rfl)
  obtain ⟨a, ha, hm⟩ := foundation (neEmpty_of_mem hx)
  rcases mem_up.mp ha with ha | ha
  · subst a; exact hm y hyx hy
  · subst a; exact hm x hxy hx

theorem mem_wfOn (a : V) : WFOn a (fun x y => x ∈ y) := by
  intro s _ hs
  obtain ⟨x, hx, hm⟩ := foundation hs
  exact ⟨x, hx, fun y hy hyx => hm y hyx hy⟩

theorem Ord.trans (ho : Ord x) : TransSet x := ho.1

theorem Ord.mem (ho : Ord x) (hy : y ∈ x) : Ord y := by
  exact ⟨ho.2 y hy, fun z hz => ho.2 z (ho.1 y hy z hz)⟩

theorem Ord.mem_trans (ho : Ord x) (hy : y ∈ x) (hz : z ∈ y) : z ∈ x :=
  ho.1 y hy z hz

theorem Ord.mem_subset (ho : Ord x) (hy : y ∈ x) : y ⊆ x :=
  ho.1 y hy

theorem ord_empty : Ord (∅ : V) := by
  exact ⟨fun y hy => False.elim (not_mem_empty y hy),
         fun y hy => False.elim (not_mem_empty y hy)⟩

theorem Ord.succ (ho : Ord x) : Ord (Bk.succ x) := by
  constructor
  · intro y hy z hz
    apply mem_succ.mpr
    rcases mem_succ.mp hy with hy | rfl
    · exact Or.inl (ho.mem_trans hy hz)
    · exact Or.inl hz
  · intro y hy
    rcases mem_succ.mp hy with hy | rfl
    · exact ho.2 y hy
    · exact ho.1

theorem ord_un_of_ord_members (ho : ∀ y, y ∈ a → Ord y) : Ord (un a) := by
  constructor
  · intro y hy z hz
    obtain ⟨w, hw, hyw⟩ := mem_un.mp hy
    exact mem_un.mpr ⟨w, hw, (ho w hw).mem_trans hyw hz⟩
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_un.mp hy
    exact (ho w hw).2 y hyw

theorem Ord.un (ho : Ord x) : Ord (Bk.un x) :=
  ord_un_of_ord_members (fun _ hy => ho.mem hy)

theorem Ord.un_succ (ho : Ord x) : Bk.un (Bk.succ x) = x := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    rcases mem_succ.mp hy with hy | rfl
    · exact ho.mem_trans hy hzy
    · exact hzy
  · intro hz
    exact mem_un.mpr ⟨x, self_mem_succ x, hz⟩

/-- Internal induction, proved by separating the set of exceptions. -/
theorem WFOn.induction {R : V → V → Prop} (wf : WFOn a R)
    (p : V → Prop) (dp : D₁ p)
    (step : ∀ x, x ∈ a → (∀ y, y ∈ a → R y x → p y) → p x) :
    ∀ x, x ∈ a → p x := by
  classical
  intro z hz
  apply Classical.byContradiction
  intro hb
  have dn : D₁ (fun x => ¬ p x) := fun dx => DP.neg (dp dx)
  have hne : sep a (fun x => ¬ p x) ≠ ∅ :=
    neEmpty_of_mem ((mem_sep dn).mpr ⟨hz, hb⟩)
  obtain ⟨x, hx, hmin⟩ :=
    wf _ (fun _ hy => ((mem_sep dn).mp hy).1) hne
  obtain ⟨hxa, hbad⟩ := (mem_sep dn).mp hx
  apply hbad
  apply step x hxa
  intro y hy hr
  apply Classical.byContradiction
  intro hny
  exact hmin y ((mem_sep dn).mpr ⟨hy, hny⟩) hr

theorem Ord.induction (ho : Ord h) (p : V → Prop) (dp : D₁ p)
    (step : ∀ x, x ∈ h → (∀ y, y ∈ x → p y) → p x) :
    ∀ x, x ∈ h → p x :=
  (mem_wfOn h).induction p dp
    (fun x hx ih => step x hx (fun y hy => ih y (ho.mem_trans hx hy) hy))

private theorem ord_comp_step (hx : Ord x) (hy : Ord y)
    (ihx : ∀ u, u ∈ x → u ∈ y ∨ u = y ∨ y ∈ u)
    (ihy : ∀ v, v ∈ y → x ∈ v ∨ x = v ∨ v ∈ x) :
    x ∈ y ∨ x = y ∨ y ∈ x := by
  classical
  by_cases hxy : x ∈ y
  · exact Or.inl hxy
  by_cases hyx : y ∈ x
  · exact Or.inr (Or.inr hyx)
  refine Or.inr (Or.inl (ext ?_))
  intro z
  constructor
  · intro hz
    rcases ihx z hz with h | h | h
    · exact h
    · subst z; exact False.elim (hyx hz)
    · exact False.elim (hyx (hx.mem_trans hz h))
  · intro hz
    rcases ihy z hz with h | h | h
    · exact False.elim (hxy (hy.mem_trans hz h))
    · subst z; exact False.elim (hxy hz)
    · exact h

/-- An ordinal-valued measure suffices. In fact Foundation alone handles
the minimum once the set of all values has been collected. -/
theorem WFOn.of_measure (a : V) (R : V → V → Prop) (f : V → V)
    (df : T₁ f) (_ho : ∀ x, x ∈ a → Ord (f x))
    (hl : ∀ x, x ∈ a → ∀ y, y ∈ a → R x y → f x ∈ f y) : WFOn a R := by
  intro s hs hn
  obtain ⟨x, hx⟩ := exists_mem hn
  have hf : f x ∈ repl s f := (mem_repl df).mpr ⟨x, hx, rfl⟩
  obtain ⟨m, hm, hmin⟩ := foundation (neEmpty_of_mem hf)
  obtain ⟨y, hy, rfl⟩ := (mem_repl df).mp hm
  exact ⟨y, hy, fun z hz hzy => hmin (f z)
    (hl z (hs z hz) y (hs y hy) hzy) ((mem_repl df).mpr ⟨z, hz, rfl⟩)⟩

/-- Passing to a subrelation on a subclass which is a set. -/
theorem WFOn.sub {R S : V → V → Prop} (wf : WFOn a R)
    (hba : b ⊆ a) (hsub : ∀ x, x ∈ b → ∀ y, y ∈ b → S x y → R x y) :
    WFOn b S := by
  intro s hs hn
  obtain ⟨x, hx, hm⟩ := wf s (fun z hz => hba z (hs z hz)) hn
  exact ⟨x, hx, fun y hy h => hm y hy (hsub y (hs y hy) x (hs x hx) h)⟩

theorem defTransSet : D₁ (TransSet (V := V)) := by
  intro Γ x dx
  exact DP.all (p := fun i y => y ∈ x i → y ⊆ x i)
    (.imp (.mem .last dx.old) (DT.last.sub dx.old))

theorem defOrd : D₁ (Ord (V := V)) := by
  intro Γ x dx
  exact .and (defTransSet dx)
    (DP.all (p := fun i y => y ∈ x i → TransSet y)
      (.imp (.mem .last dx.old) (defTransSet .last)))

theorem defWFOn {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    (da : DT Γ A)
    (ds : DP Γ.more.more (fun i => S i.1.1 i.2 i.1.2)) :
    DP Γ (fun i => WFOn (A i) (S i)) := by
  apply DP.all
  apply DP.imp (DT.last.sub da.old)
  apply DP.imp (DT.last.ne (.par ∅))
  apply DP.ex
  apply DP.and (.mem .last DT.last.old)
  apply DP.all
  apply DP.imp (.mem .last DT.last.old.old)
  apply DP.neg
  exact ds.move (Δ := Γ.more.more.more) (f := fun i => ((i.1.1.1, i.1.2), i.2))
    (Weaken.more (Weaken.more (Γ := Γ) (Δ := Γ.more) (f := Prod.fst)
      (fun x h => .inr ⟨x,h,rfl⟩)))

theorem defWFOn_fixed {S : V → V → Prop} (ds : D₂ S) :
    D₁ (fun a => WFOn a S) := by
  intro Γ A da
  exact defWFOn (S := fun _ => S) da (ds .last DT.last.old)

private theorem ord_comp_def (y : V) :
    D₁ (fun x => ∀ v, v ∈ Bk.succ y → x ∈ v ∨ x = v ∨ v ∈ x) := by
  intro Γ x dx
  apply DP.all
  exact .imp (.mem .last (.par _))
    (.or (.mem dx.old .last) (.or (.eq dx.old .last) (.mem .last dx.old)))

theorem Ord.trichotomy (hx : Ord x) (hy : Ord y) : x ∈ y ∨ x = y ∨ y ∈ x := by
  refine hx.succ.induction (fun u => ∀ v, v ∈ Bk.succ y → u ∈ v ∨ u = v ∨ v ∈ u)
    (ord_comp_def y) ?_ x (self_mem_succ x) y (self_mem_succ y)
  intro a ha iha
  have da : D₁ (fun v => a ∈ v ∨ a = v ∨ v ∈ a) := by
    intro Γ v dv
    exact .or (.mem (.par _) dv) (.or (.eq (.par _) dv) (.mem dv (.par _)))
  apply hy.succ.induction (fun v => a ∈ v ∨ a = v ∨ v ∈ a) da
  intro b hb ihb
  exact ord_comp_step (hx.succ.mem ha) (hy.succ.mem hb)
    (fun u hu => iha u hu b hb) ihb

theorem Ord.subset_iff (hx : Ord x) (hy : Ord y) :
    x ⊆ y ↔ x ∈ y ∨ x = y := by
  constructor
  · intro hxy
    rcases hx.trichotomy hy with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (mem_not_self y (hxy y h))
  · rintro (h | rfl)
    · exact hy.mem_subset h
    · exact fun _ hz => hz

theorem Ord.of_not_mem (hx : Ord x) (hy : Ord y) (hn : y ∉ x) : x ⊆ y := by
  apply (hx.subset_iff hy).mpr
  rcases hx.trichotomy hy with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hn h)

theorem Ord.succ_mem_of_mem (hx : Ord x) (hy : Ord y) (hxy : x ∈ y) :
    Bk.succ x ∈ Bk.succ y := by
  apply mem_succ.mpr
  apply (hx.succ.subset_iff hy).mp
  intro z hz
  rcases mem_succ.mp hz with h | rfl
  · exact hy.mem_trans hxy h
  · exact hxy

theorem TransSet_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DP Γ (fun i => TransSet (u i)) := defTransSet du

theorem Ord_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DP Γ (fun i => Ord (u i)) := defOrd du

theorem WFOn_df {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    (da : DT Γ A)
    (ds : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2)) :
    DP Γ (fun i => WFOn (A i) (S i)) := by
  apply defWFOn da
  apply ds.move (Δ := Γ.more.more) (f := fun i => ((i.1.1, i.2), i.1.2))
  rintro _ (rfl | ⟨w, hw, rfl⟩)
  · exact .inr ⟨Prod.snd, .inl rfl, rfl⟩
  · rcases hw with rfl | ⟨z, hz, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, .inr ⟨z, hz, rfl⟩, rfl⟩

theorem Ord.subset_mem (ho : Ord x) (hz : Ord z) (hyx : y ∈ x)
    (hzy : z ⊆ y) : z ∈ x := by
  rcases (hz.subset_iff (ho.mem hyx)).mp hzy with h | rfl
  · exact ho.mem_trans hyx h
  · exact hyx

theorem Ord.mem_of_subset_ne (hx : Ord x) (hy : Ord y)
    (hxy : x ⊆ y) (hne : x ≠ y) : x ∈ y :=
  ((hx.subset_iff hy).mp hxy).resolve_right hne

theorem Ord.succ_inj (hx : Ord x) (hy : Ord y) (he : Bk.succ x = Bk.succ y) : x = y := by
  rw [← hx.un_succ, he, hy.un_succ]

theorem Ord.minimal {s : V} (ho : Ord h) (hs : s ⊆ h) (hn : s ≠ ∅) :
    ∃ x, x ∈ s ∧ ∀ y, y ∈ s → x ⊆ y := by
  obtain ⟨x, hx, hm⟩ := foundation hn
  exact ⟨x, hx, fun y hy => (ho.mem (hs x hx)).of_not_mem
    (ho.mem (hs y hy)) (fun h => hm y h hy)⟩

theorem succ_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => succ (u i)) :=
  un_df (up_df du (up_df du du))

theorem defSucc : T₁ (succ (V := V)) := by (repeat intro); apply succ_df; assumption

end

end Bk

/- Embeddings -/
/-!
# The Berkeley condition

An elementary map is a set in the given model. We only test ordinary
finite formulas. In a nonstandard model this test may be weaker than the
internal test. Four formulas already suffice for the obstruction.
-/
namespace Bk
noncomputable section

/-- Pure first-order formulas. Each binder adds a variable name. -/
inductive Formula : Type → Type 1
  | eq {α : Type} (i j : α) : Formula α
  | mem {α : Type} (i j : α) : Formula α
  | neg {α : Type} (a : Formula α) : Formula α
  | and {α : Type} (a b : Formula α) : Formula α
  | all {α : Type} (a : Formula (Option α)) : Formula α

variable {V : Type} [ZF V] {α : Type}
def extendEnv (v : α → V) (x : V) : Option α → V
  | none => x
  | some i => v i

def Formula.sat (M : V) : {α : Type} → Formula α → (α → V) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ v j
  | _, .neg a, v => ¬a.sat M v
  | _, .and a b, v => a.sat M v ∧ b.sat M v
  | _, .all a, v => ∀ x, x ∈ M → a.sat M (extendEnv v x)

def Formula.or (a b : Formula α) := (a.neg.and b.neg).neg
def Formula.imp (a b : Formula α) := (a.and b.neg).neg
def Formula.equiv (a b : Formula α) := (a.imp b).and (b.imp a)

theorem Formula.sat_or {M : V} {v : α → V} {a b : Formula α} :
    (a.or b).sat M v ↔ a.sat M v ∨ b.sat M v := by
  simp only [or, sat]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun ha =>
    Classical.byContradiction fun hb => h ⟨ha,hb⟩),
    fun h n => h.elim n.1 n.2⟩

theorem Formula.sat_imp {M : V} {v : α → V} {a b : Formula α} :
    (a.imp b).sat M v ↔ (a.sat M v → b.sat M v) := by
  simp [imp, sat]

theorem Formula.sat_equiv {M : V} {v : α → V} {a b : Formula α} :
    (a.equiv b).sat M v ↔ (a.sat M v ↔ b.sat M v) := by
  simp only [equiv,sat,sat_imp,iff_iff_implies_and_implies]

def Elementary (M j : V) : Prop :=
  IsFun j M M ∧ ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
    (φ.sat M v ↔ φ.sat M (fun i => app j (v i)))

def CriticalAt (j c : V) : Prop :=
  Ord c ∧ app j c ≠ c ∧ ∀ x, x ∈ c → app j x = x

/-- Cardinality is unnecessary. The assertion applies to all nonzero
ordinals with the Berkeley property. -/
def Berkeley (δ : V) : Prop :=
  Ord δ ∧ δ ≠ ∅ ∧ ∀ M, TransSet M → δ ∈ M → ∀ η, η ∈ δ →
    ∃ j c, Elementary M j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ

def ProtoBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ M, TransSet M → δ ∈ M →
    ∃ j c, Elementary M j ∧ CriticalAt j c ∧ c ∈ δ

def Top (M x : V) := ∀ y, y ∈ M → x ∉ y

structure Fragment (M j : V) : Prop where
  selfMap : IsFun j M M
  preserves : ∀ {x y}, x ∈ M → y ∈ M → (x ∈ y ↔ app j x ∈ app j y)
  injective : ∀ {x y}, x ∈ M → y ∈ M → (x = y ↔ app j x = app j y)
  top : ∀ {x}, x ∈ M → Top M x → Top M (app j x)
  unordered : ∀ {x y}, up x y ∈ M → app j (up x y) = up (app j x) (app j y)

variable {M j a b x y : V}
def env2 (x y : V) : Bool → V
  | true => x
  | false => y

theorem env2_in (hx : x ∈ M) (hy : y ∈ M) : ∀ i, env2 x y i ∈ M := by
  intro i
  cases i
  · exact hy
  · exact hx

def pairSentence : Formula (Option Bool) :=
  Formula.all ((Formula.mem none (some none)).equiv
    ((Formula.eq none (some (some true))).or (.eq none (some (some false)))))

theorem pairSentence_spec (v : Option Bool → V) :
    pairSentence.sat M v ↔ ∀ z, z ∈ M →
      (z ∈ v none ↔ z = v (some true) ∨ z = v (some false)) := by
  simp only [pairSentence,Formula.sat,Formula.sat_equiv,Formula.sat_or,extendEnv]

theorem up_parts (h : TransSet M) (hu : up x y ∈ M) : x ∈ M ∧ y ∈ M :=
  ⟨h _ hu x (mem_up.mpr (.inl rfl)), h _ hu y (mem_up.mpr (.inr rfl))⟩

theorem Elementary.fragment (e : Elementary M j) (h : TransSet M) : Fragment M j := by
  refine ⟨e.1,?_,?_,?_,?_⟩
  · intro x y hx hy
    exact e.2 (.mem true false) _ (env2_in hx hy)
  · intro x y hx hy
    exact e.2 (.eq true false) _ (env2_in hx hy)
  · intro x hx ht
    exact (e.2 (.all (.neg (.mem (some ()) none))) (fun _ => x) (fun _ => hx)).mp ht
  · intro x y hu
    obtain ⟨hx,hy⟩ := up_parts h hu
    let v := extendEnv (env2 x y) (up x y)
    have hv : ∀ i, v i ∈ M := by
      intro i
      cases i with
      | none => exact hu
      | some i => exact env2_in hx hy i
    have img := (pairSentence_spec _).mp ((e.2 pairSentence v hv).mp
      ((pairSentence_spec _).mpr fun _ _ => mem_up))
    apply ext
    intro z
    rw [mem_up]
    by_cases hz : z ∈ M
    · exact img z hz
    · constructor
      · exact fun hz' => (hz (h _ (e.1.app hu) z hz')).elim
      · rintro (rfl|rfl)
        · exact (hz (e.1.app hx)).elim
        · exact (hz (e.1.app hy)).elim

end
end Bk

/- Control -/
/-! Coding any fixed finite list of definable relations and operations
on a set by a single parameter for an embedding. -/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {j M e a b x y U : V}

theorem op_parts (h : TransSet M) (ho : op x y ∈ M) : x ∈ M ∧ y ∈ M :=
  up_parts h (up_parts h ho).2

theorem Fragment.op_map (s : Fragment M j) (h : TransSet M) (ho : op x y ∈ M) :
    app j (op x y) = op (app j x) (app j y) := by
  have hu := up_parts h ho
  exact (s.unordered ho).trans (by rw [s.unordered hu.1,s.unordered hu.2]; rfl)

theorem Fragment.op_fixed (s : Fragment M j) (h : TransSet M)
    (ho : op x y ∈ M) (he : app j (op x y) = op x y) :
    app j x = x ∧ app j y = y :=
  op_inj ((s.op_map h ho).symm.trans he)

theorem Fragment.maps (s : Fragment M j) (h : TransSet M)
    (ha : a ∈ M) (hx : x ∈ a) : app j x ∈ app j a :=
  (s.preserves (h a ha x hx) ha).mp hx

theorem Fragment.graph_eval {f g : V → V} (s : Fragment M j) (h : TransSet M)
    (hf : T₁ f) (hg : T₁ g) (ht : graph a f ∈ M)
    (he : app j (graph a f) = graph b g) (hx : x ∈ a) :
    app j (f x) = g (app j x) ∧ app j x ∈ b ∧ f x ∈ M := by
  have ho : op x (f x) ∈ graph a f := (op_mem_graph hf).mpr ⟨hx,rfl⟩
  have hoM := h _ ht _ ho
  have hi := s.maps h ht ho
  rw [he, s.op_map h hoM, op_mem_graph hg] at hi
  exact ⟨hi.2,hi.1,(op_parts h hoM).2⟩

/-- A condition on graph j obtainable by requesting one fixed parameter. -/
def Control (P : V → Prop) : Prop :=
  ∃ a : V, ∀ {M j : V}, TransSet M → Fragment M j → a ∈ M → app j a = a → P j

variable {P Q : V → Prop}
theorem Control.imply (hp : Control P) (k : ∀ j, P j → Q j) : Control Q := by
  obtain ⟨a,h⟩ := hp
  exact ⟨a,fun {_ j} hM s ha he => k j (h hM s ha he)⟩

theorem Control.and (hp : Control P) (hq : Control Q) : Control (fun j => P j ∧ Q j) := by
  obtain ⟨a,fa⟩ := hp
  obtain ⟨b,fb⟩ := hq
  refine ⟨op a b,?_⟩
  intro M j h s hz he
  have hz' := op_parts h hz
  have he' := s.op_fixed h hz he
  exact ⟨fa h s hz'.1 he'.1,fb h s hz'.2 he'.2⟩

theorem control_fixed (a : V) : Control (fun j => app j a = a) :=
  ⟨a,fun _ _ _ h => h⟩

theorem control_closed (a : V) : Control (fun j => ∀ x, x ∈ a → app j x ∈ a) := by
  refine ⟨a,?_⟩
  intro M j h s ha he x hx
  exact he ▸ s.maps h ha hx

theorem control_mem (a : V) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ a → (x ∈ y ↔ app j x ∈ app j y)) := by
  refine ⟨a,?_⟩
  intro M j h s ha _ x hx y hy
  exact s.preserves (h _ ha _ hx) (h _ ha _ hy)

theorem control_eq (a : V) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ a → (x = y ↔ app j x = app j y)) := by
  refine ⟨a,?_⟩
  intro M j h s ha _ x hx y hy
  exact s.injective (h _ ha _ hx) (h _ ha _ hy)

theorem control_op1 (a : V) (f : V → V) (hf : T₁ f) :
    Control (fun j => ∀ x, x ∈ a → app j (f x) = f (app j x)) := by
  refine ⟨graph a f,?_⟩
  intro M j h s ht he x hx
  exact (s.graph_eval h hf hf ht he hx).1

theorem control_op2 (a b : V) (f : V → V → V) (hf : T₂ f) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b →
      app j (f x y) = f (app j x) (app j y)) := by
  let F := fun x => graph b (f x)
  have d : T₁ F := by unfold F; (repeat intro); apply graph_df; apply DT.par; apply hf; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
  refine ⟨graph a F,?_⟩
  intro M j h s ht he x hx y hy
  obtain ⟨ei,_,hi⟩ := s.graph_eval h d d ht he hx
  exact (s.graph_eval (f:=f x) (g:=f (app j x)) h (by (repeat intro); apply hf; apply DT.par; assumption) (by (repeat intro); apply hf; apply DT.par; assumption) hi ei hy).1

theorem control_op3 (a b c : V) (f : V → V → V → V) (hf : T₃ f) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b → ∀ z, z ∈ c →
      app j (f x y z) = f (app j x) (app j y) (app j z)) := by
  let F := fun x y => graph c (f x y)
  let G := fun x => graph b (F x)
  have d : T₁ G := by unfold G F; (repeat intro); apply graph_df; apply DT.par; apply graph_df; apply DT.par; apply hf; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last
  have d' : T₂ F := by unfold F; (repeat intro); apply graph_df; apply DT.par; apply hf; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
  refine ⟨graph a G,?_⟩
  intro M j h s ht he x hx y hy z hz
  obtain ⟨e₁,_,h₁⟩ := s.graph_eval h d d ht he hx
  obtain ⟨e₂,_,h₂⟩ := s.graph_eval (f:=F x) (g:=F (app j x)) h
    (fun hx => d' (.par _) hx) (fun hx => d' (.par _) hx) h₁ e₁ hy
  exact (s.graph_eval (f:=f x y) (g:=f (app j x) (app j y)) h
    (by (repeat intro); apply hf; apply DT.par; apply DT.par; assumption) (by (repeat intro); apply hf; apply DT.par; apply DT.par; assumption) h₂ e₂ hz).1

def flag (P : Prop) : V := ifSet P (up ∅ ∅) ∅

theorem flag_df {Γ : Ctx V} {r : Γ.I → Prop} (d : DP Γ r) :
    DT Γ (fun i => flag (r i)) := by unfold flag; apply ifSet_df; assumption; apply DT.par; apply DT.par

theorem flag_iff {P Q : Prop} (h₀ : app j ∅ = ∅)
    (h₁ : app j (up ∅ ∅) = up ∅ ∅)
    (h : app j (flag P) = flag Q) : P ↔ Q := by
  have ne : up (∅ : V) ∅ ≠ ∅ := neEmpty_of_mem (mem_up.mpr (Or.inl rfl))
  unfold flag at h
  by_cases hp : P <;> by_cases hq : Q <;>
    simp [hp,hq,ifSet,h₀,h₁,ne,Ne.symm ne] at *

theorem control_pred1 (a : V) (r : V → Prop) (hr : D₁ r) :
    Control (fun j => ∀ x, x ∈ a → (r x ↔ r (app j x))) := by
  have c := control_op1 a (fun x => flag (V := V) (r x)) (by (repeat intro); apply flag_df; apply hr; assumption)
  exact ((c.and (control_fixed ∅)).and (control_fixed (up ∅ ∅))).imply
    fun _ h x hx => flag_iff h.1.2 h.2 (h.1.1 x hx)

theorem control_pred2 (a b : V) (r : V → V → Prop) (hr : D₂ r) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b →
      (r x y ↔ r (app j x) (app j y))) := by
  have c := control_op2 a b (fun x y => flag (V := V) (r x y)) (by (repeat intro); apply flag_df; apply hr; assumption; assumption)
  exact ((c.and (control_fixed ∅)).and (control_fixed (up ∅ ∅))).imply
    fun _ h x hx y hy => flag_iff h.1.2 h.2 (h.1.1 x hx y hy)

theorem control_pred3 (a b c : V) (r : V → V → V → Prop) (hr : D₃ r) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b → ∀ z, z ∈ c →
      (r x y z ↔ r (app j x) (app j y) (app j z))) := by
  have p := control_op3 a b c (fun x y z => flag (V := V) (r x y z)) (by (repeat intro); apply flag_df; apply hr; assumption; assumption; assumption)
  exact ((p.and (control_fixed ∅)).and (control_fixed (up ∅ ∅))).imply
    fun _ h x hx y hy z hz => flag_iff h.1.2 h.2 (h.1.1 x hx y hy z hz)

end
end Bk

/- Recursion -/
/-!
# Definable recursion on an internally well-founded relation

Every partial solution has a downward closed domain. Two partial
solutions agree at each point of their common domain, by an internal
minimal-counterexample argument. Replacement collects their uniquely
determined values, so no family of witness graphs has to be chosen.
-/


namespace Bk

noncomputable section

variable {V : Type} [ZF V]

/-- Only graph entries on predecessors can affect a step. The graphs need
not be functions off the specified predecessor set. -/
def PredLocal (a : V) (R : V → V → Prop) (F : V → V → V) : Prop :=
  ∀ x, x ∈ a → ∀ u v : V,
    (∀ y, y ∈ a → R y x → ∀ z : V, op y z ∈ u ↔ op y z ∈ v) → F x u = F x v

/-- We read graph entries by membership of ordered pairs. Any non-pair
objects in the code are ignored, including in the locality hypothesis. -/
def PartialSol (a : V) (R : V → V → Prop) (F : V → V → V) (g : V) : Prop :=
  ∀ x y, op x y ∈ g →
    x ∈ a ∧
    (∀ z, z ∈ a → R z x → ∃ w, op z w ∈ g) ∧
    y = F x g

def SolVal (a : V) (R : V → V → Prop) (F : V → V → V) (x y : V) : Prop :=
  ∃ g, PartialSol a R F g ∧ op x y ∈ g

/-- The value specified by some partial solution, when it is unique. -/
def recVal (a : V) (R : V → V → Prop) (F : V → V → V) (x : V) : V :=
  desc (fun y => SolVal a R F x y)

/-- The resulting set function, not an external recursion on the model. -/
def recGraph (a : V) (R : V → V → Prop) (F : V → V → V) : V :=
  graph a (recVal a R F)

variable {a x y z u v : V} {R : V → V → Prop} {F : V → V → V}

/-- Agreement on all common arguments has a definable failure set,
even when R and F are parameters. -/
theorem PartialSol.compatible (hu : PartialSol a R F u) (hv : PartialSol a R F v)
    (wf : WFOn a R) (loc : PredLocal a R F)
    (hxy : op x y ∈ u) (hxz : op x z ∈ v) : y = z := by
  let P : V → Prop := fun t =>
    ∀ y z, op t y ∈ u → op t z ∈ v → y = z
  have dp : D₁ P := by
    unfold P
    (repeat intro); apply DP.all; apply DP.all; apply DP.imp; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.par; apply DP.imp; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.par; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last
  suffices ∀ t, t ∈ a → P t from this x (hu x y hxy).1 y z hxy hxz
  apply wf.induction P dp
  intro t ht ih m n hm hn
  obtain ⟨_, hmu, em⟩ := hu t m hm
  obtain ⟨_, hnv, en⟩ := hv t n hn
  rw [em, en]
  apply loc t ht
  intro k hk hr w
  obtain ⟨r, hru⟩ := hmu k hk hr
  obtain ⟨s, hsv⟩ := hnv k hk hr
  constructor
  · intro hw
    rw [ih k hk hr w s hw hsv]
    exact hsv
  · intro hw
    rw [← ih k hk hr r w hru hw]
    exact hru

theorem SolVal.unique (hy : SolVal a R F x y) (hz : SolVal a R F x z)
    (wf : WFOn a R) (loc : PredLocal a R F) : y = z := by
  obtain ⟨u, hu, hy⟩ := hy
  obtain ⟨v, hv, hz⟩ := hz
  exact hu.compatible hv wf loc hy hz

theorem SolVal.recVal_eq (hy : SolVal a R F x y) (wf : WFOn a R)
    (loc : PredLocal a R F) : recVal a R F x = y :=
  desc_eq hy (fun _ hz => hz.unique hy wf loc)

/-!
The next few renamings keep free parameters in the relation and in the
recursion step. In particular the rank operation can be used under another
binder, as is needed for relations depending on an ordinal.
-/

section Renaming
variable {Γ Δ : Ctx V} {j : Δ.I → Γ.I}

omit [ZF V] in
theorem Weaken.reflCtx (Γ : Ctx V) : Weaken Γ Γ (fun i => i) :=
  fun _ h => h

omit [ZF V] in
theorem Weaken.dropLast (w : Weaken Γ Δ j) :
    Weaken Γ Δ.more (fun i => j i.1) :=
  fun x hx => .inr ⟨_, w x hx, rfl⟩

omit [ZF V] in
theorem Weaken.addVar (w : Weaken Γ Δ j) {t : Δ.I → V} (ht : Δ.var t) :
    Weaken Γ.more Δ (fun i => (j i, t i)) := by
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact ht
  · exact w x hx

theorem Weaken.rel {S : Γ.I → V → V → Prop}
    (w : Weaken Γ Δ j) (ds : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    {x y : Δ.I → V} (hx : Δ.var x) (hy : Δ.var y) :
    DP Δ (fun i => S (j i) (x i) (y i)) :=
  ds.move ((w.addVar hx).addVar hy)

theorem Weaken.opr {G : Γ.I → V → V → V}
    (w : Weaken Γ Δ j) (dg : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2))
    {x y : Δ.I → V} (hx : Δ.var x) (hy : Δ.var y) :
    DT Δ (fun i => G (j i) (x i) (y i)) :=
  dg.move ((w.addVar hx).addVar hy)
end Renaming

theorem SolVal_df {Γ : Ctx V} {A X Y : Γ.I → V} {S : Γ.I → V → V → Prop}
    {G : Γ.I → V → V → V} (da : DT Γ A)
    (dr : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    (df : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2))
    (dx : DT Γ X) (dy : DT Γ Y) :
    DP Γ (fun i => SolVal (A i) (S i) (G i) (X i) (Y i)) := by
  unfold SolVal PartialSol
  apply DP.ex
  apply DP.and
  · apply DP.all
    apply DP.all
    apply DP.imp (.mem (op_df DT.last.old .last) DT.last.old.old)
    apply DP.and (.mem DT.last.old da.old.old.old)
    apply DP.and
    · apply DP.all
      apply DP.imp (.mem .last da.old.old.old.old)
      apply DP.imp
      · exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.dropLast.rel
          (S := S) dr (.inl rfl) (.inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩)
      · apply DP.ex
        exact .mem (op_df DT.last.old .last) DT.last.old.old.old.old
    · apply DP.eq DT.last
      exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.opr
        (G := G) df (.inr ⟨_, .inl rfl, rfl⟩) (.inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩)
  · exact .mem (op_df dx.old dy.old) .last

theorem recVal_df {Γ : Ctx V} {A X : Γ.I → V} {S : Γ.I → V → V → Prop}
    {G : Γ.I → V → V → V} (da : DT Γ A)
    (dr : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    (df : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2))
    (dx : DT Γ X) :
    DT Γ (fun i => recVal (A i) (S i) (G i) (X i)) := by
  unfold recVal
  apply desc_df
  exact SolVal_df (Γ := Γ.more) (S := fun i => S i.1) (G := fun i => G i.1)
    da.old (dr.move (Weaken.reflCtx Γ).dropLast.more.more)
    (df.move (Weaken.reflCtx Γ).dropLast.more.more) dx.old .last

theorem defRecVal (a : V) (d : D₂ R) (f : T₂ F) : T₁ (recVal a R F) := by
  intro Γ X dx
  exact recVal_df (S := fun _ => R) (G := fun _ => F)
    (.par a) (d DT.last.old .last) (f DT.last.old .last) dx

theorem recGraph_df {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    {G : Γ.I → V → V → V} (da : DT Γ A)
    (dr : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    (df : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2)) :
    DT Γ (fun i => recGraph (A i) (S i) (G i)) := by
  unfold recGraph
  apply graph_df da
  exact recVal_df (Γ := Γ.more) (S := fun i => S i.1) (G := fun i => G i.1)
    da.old (dr.move (Weaken.reflCtx Γ).dropLast.more.more)
    (df.move (Weaken.reflCtx Γ).dropLast.more.more) .last

theorem app_recGraph (d : D₂ R) (f : T₂ F) (hx : x ∈ a) :
    app (recGraph a R F) x = recVal a R F x :=
  app_graph (defRecVal a d f) hx

private theorem append_pair_iff {g k t : V} :
    op x y ∈ un (up g (up (op k t) (op k t))) ↔
    op x y ∈ g ∨ (x = k ∧ y = t) := by
  constructor
  · intro hc
    obtain ⟨w, hw, h⟩ := mem_un.mp hc
    rcases mem_up.mp hw with h' | h'
    · subst w; exact Or.inl h
    · subst w; exact Or.inr (op_inj ((mem_up.mp h).elim id id))
  · rintro (h | ⟨rfl, rfl⟩)
    · exact mem_un.mpr ⟨g, mem_up.mpr (Or.inl rfl), h⟩
    · exact mem_un.mpr ⟨_, mem_up.mpr (Or.inr rfl), mem_up.mpr (Or.inl rfl)⟩

/-- Extend a partial solution by one point once all predecessor values
are present. We only use this when the given point is missing. -/
private theorem PartialSol.extend (hu : PartialSol a R F u) (loc : PredLocal a R F)
    (hx : x ∈ a) (miss : ∀ y, op x y ∉ u)
    (pred : ∀ y, y ∈ a → R y x → ∃ z, op y z ∈ u) :
    SolVal a R F x (F x u) := by
  let g := un (up u (up (op x (F x u)) (op x (F x u))))
  have agree : ∀ y, (∃ z, op y z ∈ u) →
      ∀ z, op y z ∈ u ↔ op y z ∈ g := by
    intro y h z
    rw [show g = _ from rfl, append_pair_iff]
    refine ⟨Or.inl, ?_⟩
    rintro (h' | ⟨rfl, _⟩)
    · exact h'
    · obtain ⟨t, ht⟩ := h
      exact False.elim (miss t ht)
  have add : ∀ y, (∃ z, op y z ∈ u) → ∃ z, op y z ∈ g := by
    rintro y ⟨z, hz⟩
    exact ⟨z, append_pair_iff.mpr (Or.inl hz)⟩
  refine ⟨g, ?_, append_pair_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩
  intro y z hyz
  rcases append_pair_iff.mp hyz with h | ⟨rfl, rfl⟩
  · obtain ⟨hy, hp, he⟩ := hu y z h
    exact ⟨hy, fun w hw hwy => add w (hp w hw hwy),
      he.trans (loc y hy u g (fun w hw hwy => agree w (hp w hw hwy)))⟩
  · exact ⟨hx, fun y hy hyx => add y (pred y hy hyx),
      loc _ hx u g (fun y hy hyx => agree y (pred y hy hyx))⟩

/-- A union assembled via unique values is again a partial solution. -/
private theorem PartialSol.join (wf : WFOn a R) (loc : PredLocal a R F)
    (hj : ∀ x y, op x y ∈ u ↔ SolVal a R F x y) :
    PartialSol a R F u := by
  intro x y hxy
  obtain ⟨g, hg, hgxy⟩ := (hj x y).mp hxy
  obtain ⟨hx, hp, he⟩ := hg x y hgxy
  refine ⟨hx, ?_, he.trans (loc x hx g u ?_)⟩
  · intro z hz hzx
    obtain ⟨w, hw⟩ := hp z hz hzx
    exact ⟨w, (hj z w).mpr ⟨g, hg, hw⟩⟩
  · intro z hz hzx w
    rw [hj]
    refine ⟨fun hw => ⟨g, hg, hw⟩, ?_⟩
    intro h
    obtain ⟨v, hv⟩ := hp z hz hzx
    rw [h.unique ⟨g,hg,hv⟩ wf loc]
    exact hv

/-- Every point has a witness graph. In particular this construction
does not appeal to external induction or a choice of partial solutions. -/
theorem WFOn.solVal_exists (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) (hx : x ∈ a) :
    ∃ y, SolVal a R F x y := by
  classical
  let P := fun t => ∃ y, SolVal a R F t y
  have dP : D₁ P := by
    unfold P
    (repeat intro); apply DP.ex; apply SolVal_df; apply DT.par; apply d; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply f; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
  let g := graph (sep a P) (recVal a R F)
  have hj : ∀ t y, op t y ∈ g ↔ SolVal a R F t y := by
    intro t y
    unfold g
    rw [op_mem_graph (defRecVal a d f), mem_sep dP]
    constructor
    · rintro ⟨⟨_, v, hv⟩, he⟩
      rw [he, hv.recVal_eq wf loc]
      exact hv
    · intro h
      have ht : t ∈ a := by
        obtain ⟨u, hu, htu⟩ := h
        exact (hu t y htu).1
      exact ⟨⟨ht, y, h⟩, (h.recVal_eq wf loc).symm⟩
  have hg : PartialSol a R F g := PartialSol.join wf loc hj
  refine wf.induction P dP ?_ x hx
  intro t ht ih
  by_cases hp : P t
  · exact hp
  refine ⟨F t g, hg.extend loc ht ?_ ?_⟩
  · exact fun y hy => hp ⟨y, (hj t y).mp hy⟩
  · intro y hy hr
    obtain ⟨z, hz⟩ := ih y hy hr
    exact ⟨z, (hj y z).mpr hz⟩

theorem WFOn.op_recGraph_iff (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) (x y : V) :
    op x y ∈ recGraph a R F ↔ SolVal a R F x y := by
  unfold recGraph
  rw [op_mem_graph (defRecVal a d f)]
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨v, hv⟩ := wf.solVal_exists d f loc hx
    rw [he, hv.recVal_eq wf loc]
    exact hv
  · intro h
    refine ⟨?_, (h.recVal_eq wf loc).symm⟩
    obtain ⟨u, hu, hx⟩ := h
    exact (hu x y hx).1

theorem WFOn.partial_recGraph (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) : PartialSol a R F (recGraph a R F) :=
  PartialSol.join wf loc (wf.op_recGraph_iff d f loc)

theorem WFOn.rec_eq (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) (hx : x ∈ a) :
    app (recGraph a R F) x = F x (recGraph a R F) := by
  have hxg : op x (recVal a R F x) ∈ recGraph a R F :=
    (op_mem_graph (defRecVal a d f)).mpr ⟨hx, rfl⟩
  exact (app_recGraph d f hx).trans ((wf.partial_recGraph d f loc x _ hxg).2.2)

end

end Bk

/- Omega -/
/-!
# The internal natural numbers and recursion on them

The natural numbers are the least inductive set of the ZF model. Even
the equations for a recursively defined graph at nonstandard indices are
proved using only the internal induction principle.
-/

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def InductiveSet (a : V) : Prop :=
  (∅ : V) ∈ a ∧ ∀ n, n ∈ a → succ n ∈ a

def LeastInductive (a : V) : Prop :=
  InductiveSet a ∧ ∀ b, InductiveSet b → a ⊆ b

theorem InductiveSet_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DP Γ (fun i => InductiveSet (a i)) := by
  unfold InductiveSet
  apply DP.and; apply DP.mem; apply DT.par; assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply succ_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

theorem LeastInductive_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DP Γ (fun i => LeastInductive (a i)) := by
  unfold LeastInductive
  apply DP.and; apply InductiveSet_df; assumption; apply DP.all; apply DP.imp; apply InductiveSet_df; apply DT.last; apply DT.sub; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

def omega (V : Type) [ZF V] : V := desc LeastInductive

private theorem exists_least_inductive (V : Type) [ZF V] :
    ∃ w : V, LeastInductive w := by
  obtain ⟨a, hz, hs⟩ := ZF.infinity (V := V)
  have ha : InductiveSet a := by
    refine ⟨hz, ?_⟩
    intro n hn
    obtain ⟨y, hy, hmem⟩ := hs n hn
    have e : y = succ n := ext (fun z => (hmem z).trans mem_succ.symm)
    exact e ▸ hy
  let P := fun n : V => ∀ b : V, InductiveSet b → n ∈ b
  have dp : D₁ P := by unfold P; (repeat intro); apply DP.all; apply DP.imp; apply InductiveSet_df; apply DT.last; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
  refine ⟨sep a P, ⟨?_, ?_⟩, ?_⟩
  · exact (mem_sep dp).mpr ⟨ha.1, fun b hb => hb.1⟩
  · intro n hn
    obtain ⟨h, hp⟩ := (mem_sep dp).mp hn
    exact (mem_sep dp).mpr ⟨ha.2 n h, fun b hb => hb.2 n (hp b hb)⟩
  · intro b hb n hn
    exact ((mem_sep dp).mp hn).2 b hb

theorem LeastInductive.unique {a b : V} (ha : LeastInductive a)
    (hb : LeastInductive b) : a = b :=
  ext fun z => ⟨ha.2 b hb.1 z, hb.2 a ha.1 z⟩

theorem omega_least (V : Type) [ZF V] : LeastInductive (omega V) := by
  obtain ⟨w, hw⟩ := exists_least_inductive V
  unfold omega
  rw [desc_eq hw (fun _ h => h.unique hw)]
  exact hw

theorem omega_eq_iff {a : V} : a = omega V ↔ LeastInductive a :=
  ⟨fun e => e.symm ▸ omega_least V, fun h => h.unique (omega_least V)⟩

theorem empty_mem_omega : (∅ : V) ∈ omega V := (omega_least V).1.1

theorem succ_mem_omega {n : V} (hn : n ∈ omega V) : succ n ∈ omega V :=
  (omega_least V).1.2 n hn

theorem omega_subset {a : V} (ha : InductiveSet a) : omega V ⊆ a :=
  (omega_least V).2 a ha

theorem omega_induction (p : V → Prop) (dp : D₁ p)
    (h0 : p ∅) (hs : ∀ n, n ∈ omega V → p n → p (succ n)) :
    ∀ n, n ∈ omega V → p n := by
  have ha : InductiveSet (sep (omega V) p) := by
    refine ⟨(mem_sep dp).mpr ⟨empty_mem_omega,h0⟩, ?_⟩
    intro n hn
    obtain ⟨hm, hp⟩ := (mem_sep dp).mp hn
    exact (mem_sep dp).mpr ⟨succ_mem_omega hm, hs n hm hp⟩
  exact fun n hn => ((mem_sep dp).mp (omega_subset ha n hn)).2

theorem ord_of_mem_omega {n : V} (hn : n ∈ omega V) : Ord n :=
  omega_induction (fun m => Ord m) (by (repeat intro); apply Ord_df; assumption) ord_empty (fun _ _ h => h.succ) n hn

theorem ord_omega : Ord (omega V) := by
  constructor
  · apply omega_induction (fun n => n ⊆ omega V) (by (repeat intro); apply DT.sub; assumption; apply DT.par)
    · intro z hz
      exact False.elim (not_mem_empty z hz)
    · intro n hn ih z hz
      exact (mem_succ.mp hz).elim (ih z) (fun e => e.symm ▸ hn)
  · exact fun _ hn => (ord_of_mem_omega hn).1

theorem omega_zero_or_succ {n : V} (hn : n ∈ omega V) :
    n = ∅ ∨ ∃ k, k ∈ omega V ∧ n = succ k :=
  omega_induction (fun m => m = ∅ ∨ ∃ k, k ∈ omega V ∧ m = succ k)
    (by (repeat intro); apply DP.or; apply DP.eq; assumption; apply DT.par; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); assumption; apply succ_df; apply DT.last) (.inl rfl) (fun m hm _ => .inr ⟨m,hm,rfl⟩) n hn

theorem omega_fixed {p : V → V} (dp : T₁ p) (h0 : p ∅ = ∅)
    (hs : ∀ n, n ∈ omega V → p (succ n) = succ (p n)) :
    ∀ n, n ∈ omega V → p n = n :=
  omega_induction (fun m => p m = m) (by (repeat intro); apply DP.eq; apply dp; assumption; assumption) h0
    (fun n hn ih => (hs n hn).trans (congrArg succ ih))

/-- Apply a definable family of unary operations to a definable term. -/
theorem DT.instantiate {Γ : Ctx V} {f : Γ.I → V → V} {x : Γ.I → V}
    (df : DT Γ.more (fun i => f i.1 i.2)) (dx : DT Γ x) :
    DT Γ (fun i => f i (x i)) := by
  refine DT.unique (p := fun i y => ∃ z, z = x i ∧ y = f i z) ?_ ?_
  · apply DP.ex
    exact .and (.eq .last dx.old.old) (.eq DT.last.old df.skip)
  · intro i y
    exact ⟨by rintro ⟨z, rfl, h⟩; exact h, fun h => ⟨x i,rfl,h⟩⟩

def omegaStep (x : V) (f : V → V) (n g : V) : V :=
  ifSet (n = ∅) x (f (app g (un n)))

def omegaRec (x : V) (f : V → V) : V :=
  recGraph (omega V) (fun u v => u ∈ v) (omegaStep x f)

theorem omegaStep_df {Γ : Ctx V} {X N G : Γ.I → V} {F : Γ.I → V → V}
    (dx : DT Γ X) (df : DT Γ.more (fun i => F i.1 i.2))
    (dn : DT Γ N) (dg : DT Γ G) :
    DT Γ (fun i => omegaStep (X i) (F i) (N i) (G i)) :=
  ifSet_df (.eq dn (.par ∅)) dx
    (DT.instantiate (f := F) df (app_df dg (un_df dn)))

theorem omegaRec_df {Γ : Ctx V} {X : Γ.I → V} {F : Γ.I → V → V}
    (dx : DT Γ X) (df : DT Γ.more (fun i => F i.1 i.2)) :
    DT Γ (fun i => omegaRec (X i) (F i)) := by
  unfold omegaRec
  apply recGraph_df
  · exact .par _
  · exact .mem DT.last.old .last
  · exact omegaStep_df (Γ := Γ.more.more) (F := fun i => F i.1.1)
      dx.old.old df.skip.skip DT.last.old .last

theorem omegaStep_local (x : V) (f : V → V) :
    PredLocal (omega V) (fun u v => u ∈ v) (omegaStep x f) := by
  intro n hn g k e
  unfold omegaStep
  rcases omega_zero_or_succ hn with h | ⟨m,hm,h⟩
  · subst n
    rw [ifSet_pos rfl, ifSet_pos rfl]
  · subst n
    rw [(ord_of_mem_omega hm).un_succ]
    have he : app g m = app k m := by
      unfold app
      exact congrArg desc (funext fun z => propext (e m hm (self_mem_succ m) z))
    rw [he]

variable {x n c : V} {f : V → V}

theorem defOmegaStep (x : V) (df : T₁ f) : T₂ (omegaStep x f) := by
  unfold omegaStep
  (repeat intro); apply ifSet_df; apply DP.eq; assumption; apply DT.par; apply DT.par; apply df; apply app_df; assumption; apply un_df; assumption

theorem omegaRec_eq (df : T₁ f) (hn : n ∈ omega V) :
    app (omegaRec x f) n = omegaStep x f n (omegaRec x f) :=
  (mem_wfOn (omega V)).rec_eq (by (repeat intro); apply DP.mem; assumption; assumption) (defOmegaStep x df)
    (omegaStep_local x f) hn

theorem omegaRec_zero (df : T₁ f) : app (omegaRec x f) ∅ = x := by
  rw [omegaRec_eq df empty_mem_omega, omegaStep, ifSet_pos rfl]

theorem omegaRec_succ (df : T₁ f) (hn : n ∈ omega V) :
    app (omegaRec x f) (succ n) = f (app (omegaRec x f) n) := by
  rw [omegaRec_eq df (succ_mem_omega hn), omegaStep,
    ifSet_neg (neEmpty_of_mem (self_mem_succ n)), (ord_of_mem_omega hn).un_succ]

theorem omegaRec_closed (df : T₁ f) (hx : x ∈ c)
    (hstep : ∀ y, y ∈ c → f y ∈ c) :
    ∀ n, n ∈ omega V → app (omegaRec x f) n ∈ c := by
  apply omega_induction (fun n => app (omegaRec x f) n ∈ c) (by (repeat intro); apply DP.mem; apply app_df; apply DT.par; assumption; apply DT.par)
  · rw [omegaRec_zero df]; exact hx
  · intro n hn h
    rw [omegaRec_succ df hn]
    exact hstep _ h

theorem omegaRec_fun (df : T₁ f) (hx : x ∈ c)
    (hstep : ∀ y, y ∈ c → f y ∈ c) :
    IsFun (omegaRec x f) (omega V) c := by
  have d : D₂ (fun u v : V => u ∈ v) := by (repeat intro); apply DP.mem; assumption; assumption
  have dval : T₁ (recVal (omega V) (fun u v => u ∈ v) (omegaStep x f)) :=
    defRecVal _ d (defOmegaStep x df)
  apply isFun_graph dval
  intro n hn
  rw [← app_recGraph d (defOmegaStep x df) hn]
  exact omegaRec_closed df hx hstep n hn

theorem omegaRec_unique {g : V} (df : T₁ f) (hg : IsFun g (omega V) c)
    (h0 : app g ∅ = x)
    (hs : ∀ n, n ∈ omega V → app g (succ n) = f (app g n)) :
    g = omegaRec x f := by
  have d : D₂ (fun u v : V => u ∈ v) := by (repeat intro); apply DP.mem; assumption; assumption
  have dval : T₁ (recVal (omega V) (fun u v => u ∈ v) (omegaStep x f)) :=
    defRecVal _ d (defOmegaStep x df)
  have hv : ∀ n, n ∈ omega V → app g n = app (omegaRec x f) n := by
    apply omega_induction (fun n => app g n = app (omegaRec x f) n) (by (repeat intro); apply DP.eq; apply app_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption)
    · rw [h0, omegaRec_zero df]
    · intro n hn ih
      rw [hs n hn, omegaRec_succ df hn, ih]
  apply ext
  intro u
  rw [hg.mem, omegaRec, recGraph, mem_graph dval]
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, ?_⟩
    rw [he, hv n hn]
    exact congrArg (op n) (app_recGraph d (defOmegaStep x df) hn)
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, ?_⟩
    rw [he, hv n hn]
    exact congrArg (op n) (app_recGraph d (defOmegaStep x df) hn).symm

end

end Bk

/- TransitiveHull -/
/-!
# A transitive set containing a given parameter

This construction iterates union on the singleton through the natural
numbers of the model. No global hierarchy predicate is needed.
-/

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def hull (a : V) : V :=
  un (repl (omega V) (app (omegaRec (up a a) un)))

theorem hull_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DT Γ (fun i => hull (a i)) := by
  unfold hull
  apply un_df; apply repl_df; apply DT.par; apply app_df; apply omegaRec_df; apply up_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply un_df; apply DT.last; apply DT.last

theorem mem_hull {x a : V} :
    x ∈ hull a ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec (up a a) un) n := by
  have df : T₁ (app (omegaRec (up a a) un)) := by (repeat intro); apply app_df; apply DT.par; assumption
  unfold hull
  rw [mem_un]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨n,hn,rfl⟩ := (mem_repl df).mp hy
    exact ⟨n,hn,hxy⟩
  · rintro ⟨n,hn,hx⟩
    exact ⟨_,(mem_repl df).mpr ⟨n,hn,rfl⟩,hx⟩

theorem mem_own_hull (a : V) : a ∈ hull a := by
  refine mem_hull.mpr ⟨∅,empty_mem_omega,?_⟩
  rw [omegaRec_zero (by (repeat intro); apply un_df; assumption)]
  exact mem_up.mpr (.inl rfl)

theorem trans_hull (a : V) : TransSet (hull a) := by
  intro y hy z hz
  obtain ⟨n,hn,hy⟩ := mem_hull.mp hy
  refine mem_hull.mpr ⟨succ n,succ_mem_omega hn,?_⟩
  rw [omegaRec_succ (by (repeat intro); apply un_df; assumption) hn]
  exact mem_un.mpr ⟨y,hy,hz⟩

theorem exists_transSet (a : V) : ∃ A : V, TransSet A ∧ a ∈ A :=
  ⟨hull a, trans_hull a, mem_own_hull a⟩

theorem hull_minimal {a A : V} (hA : TransSet A) (ha : a ∈ A) : hull a ⊆ A := by
  have step : ∀ n, n ∈ omega V → app (omegaRec (up a a) un) n ⊆ A := by
    apply omega_induction (fun n => app (omegaRec (up a a) un) n ⊆ A) (by (repeat intro); apply DT.sub; apply app_df; apply DT.par; assumption; apply DT.par)
    · rw [omegaRec_zero (by (repeat intro); apply un_df; assumption)]
      intro x hx
      have h : x = a := (mem_up.mp hx).elim id id
      exact h.symm ▸ ha
    · intro n hn ih
      rw [omegaRec_succ (by (repeat intro); apply un_df; assumption) hn]
      intro y hy
      obtain ⟨x,hx,hyx⟩ := mem_un.mp hy
      exact hA x (ih x hx) y hyx
  intro x hx
  obtain ⟨n,hn,hm⟩ := mem_hull.mp hx
  exact step n hn x hm

end

end Bk

/- Responses -/
/-! The single-parameter reduction for a weak fragment of elementarity. -/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-- The ordinal c must pass the additional test C. -/
def Responses (δ : V) (C : V → Prop) : Prop :=
  ∀ M, TransSet M → δ ∈ M →
    ∃ j c, Fragment M j ∧ CriticalAt j c ∧ c ∈ δ ∧ C c

def WeakProto (δ : V) : Prop := Ord δ ∧ Responses δ (fun _ => True)
def WeakBerkeley (δ : V) : Prop :=
  Ord δ ∧ δ ≠ ∅ ∧ ∀ η, η ∈ δ → Responses δ (fun c => η ∈ c)

variable {δ θ : V}

theorem Berkeley.weak (h : Berkeley δ) : WeakBerkeley δ := by
  refine ⟨h.1,h.2.1,?_⟩
  intro η hη M hm hd
  obtain ⟨j,c,s,jc,h₁,h₂⟩ := h.2.2 M hm hd η hη
  exact ⟨j,c,s.fragment hm,jc,h₂,h₁⟩

theorem ProtoBerkeley.weak (h : ProtoBerkeley δ) : WeakProto δ := by
  refine ⟨h.1,?_⟩
  intro M hm hd
  obtain ⟨j,c,s,jc,hc⟩ := h.2 M hm hd
  exact ⟨j,c,s.fragment hm,jc,hc,trivial⟩

theorem WeakBerkeley.proto (h : WeakBerkeley δ) : WeakProto δ := by
  obtain ⟨η,hη⟩ := exists_mem h.2.1
  refine ⟨h.1,?_⟩
  intro M hm hd
  obtain ⟨j,c,s,jc,hc,_⟩ := h.2.2 η hη M hm hd
  exact ⟨j,c,s,jc,hc,trivial⟩

def omitted (A p : V) := sep A (fun x => x ≠ p)
theorem mem_omitted {A p x : V} : x ∈ omitted A p ↔ x ∈ A ∧ x ≠ p :=
  mem_sep (by (repeat intro); apply DT.ne; assumption; apply DT.par)

theorem Responses.obtain_control {C P : V → Prop} (hr : Responses δ C) (hp : Control P) :
    ∃ j c, CriticalAt j c ∧ c ∈ δ ∧ C c ∧ P j := by
  obtain ⟨p,k⟩ := hp
  obtain ⟨A,hA,ha⟩ := exists_transSet (op δ (up p p))
  obtain ⟨hd,hpp⟩ := op_parts hA ha
  have hpA := (up_parts hA hpp).1
  let B := omitted A p
  have np : up p p ≠ p := by
    intro e
    have h : p ∈ up p p := mem_up.mpr (.inl rfl)
    rw [e] at h
    exact mem_not_self p h
  have nB : B ≠ p := by
    have hB : up p p ∈ B := mem_omitted.mpr ⟨hpp,np⟩
    intro e
    rw [e] at hB
    exact mem_asymm hB (mem_up.mpr (.inl rfl))
  have nba : B ∉ A := fun h => mem_not_self B (mem_omitted.mpr ⟨h,nB⟩)
  -- Adjoin B to A, leaving the elements of A unchanged.
  let N := bin A (up B B)
  have split : ∀ x, x ∈ N ↔ x ∈ A ∨ x = B := by
    intro x
    simp only [N,mem_bin,mem_up,or_self]
  have inc : A ⊆ N := fun x hx => (split x).mpr (.inl hx)
  have bi : B ∈ N := (split B).mpr (.inr rfl)
  have inner : ∀ x, x ∈ N → x ⊆ A := by
    intro x hx
    rcases (split x).mp hx with e|rfl
    · exact hA x e
    · exact fun _ hy => (mem_omitted.mp hy).1
  have tn : TransSet N := fun x hx y hy => inc y (inner x hx y hy)
  have top : Top N B := fun x hx h => nba (inner x hx _ h)
  have only : ∀ x, x ∈ N → Top N x → x = B := by
    intro x hx ht
    rcases (split x).mp hx with h|e
    · by_cases ex : x = p
      · subst x
        exact (ht _ (inc _ hpp) (mem_up.mpr (.inl rfl))).elim
      · exact (ht _ bi (mem_omitted.mpr ⟨h,ex⟩)).elim
    · exact e
  obtain ⟨j,c,s,cp,hc,kc⟩ := hr N tn (inc _ hd)
  have eb : app j B = B := only _ (s.selfMap.app bi) (s.top bi top)
  have pi := inc p hpA
  have ep : app j p = p := by
    have nin : app j p ∉ B := by
      intro h
      have e : p ∈ B := (s.preserves pi bi).mpr (eb.symm ▸ h)
      exact (mem_omitted.mp e).2 rfl
    rcases (split _).mp (s.selfMap.app pi) with z|z
    · exact Classical.byContradiction fun he => nin (mem_omitted.mpr ⟨z,he⟩)
    · exact (nB ((s.injective bi pi).mpr (eb.trans z.symm))).elim
  exact ⟨j,c,cp,hc,kc,k tn s pi ep⟩

end
end Bk

/- KetonenBase -/
/-!
# Ultrafilters and sets of comparison points in an arbitrary model of ZF

A filter, a member of a function space and the graph of an embedding are
all objects of the given model. A test at a point uses only the comparison
set for two functions. No representatives of equivalence classes are chosen.
-/


namespace Bk
noncomputable section

variable {V : Type} [ZF V]

/-- Ultrafilters on a set, expressed by the laws for intersection and
relative complement. The universal set belongs to the ultrafilter. -/
def Ultra (a D : V) : Prop :=
  D ⊆ pow a ∧ a ∈ D ∧
  (∀ A B : V, A ⊆ a → B ⊆ a → (cap A B ∈ D ↔ A ∈ D ∧ B ∈ D)) ∧
  (∀ A : V, A ⊆ a → (diff a A ∈ D ↔ A ∉ D))

/-- The points of the domain where the first value belongs to the second. -/
def less (a f g : V) : V := sep a (fun x => app f x ∈ app g x)

/-- The ultrafilter derived from a graph at the point x, when the graph
has the required preservation properties. -/
def trace (e a x : V) : V := sep (pow a) (fun A => x ∈ app e A)

/-- The points strictly increased by p, restricted to h. -/
def movedSet (p h : V) : V := sep h (fun x => x ∈ app p x)

section Definability
variable {Γ : Ctx V} {a D f g p h x : Γ.I → V}

theorem Ultra_df (ha : DT Γ a) (hD : DT Γ D) :
    DP Γ (fun i => Ultra (a i) (D i)) := by
  unfold Ultra
  apply DP.and; apply DT.sub; assumption; apply pow_df; assumption; apply DP.and; apply DP.mem; assumption; assumption; apply DP.and; apply DP.all; apply DP.all; apply DP.imp; apply DT.sub; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.iff; apply DP.mem; apply cap_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.iff; apply DP.mem; apply diff_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.neg; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

theorem less_df (ha : DT Γ a) (hf : DT Γ f) (hg : DT Γ g) :
    DT Γ (fun i => less (a i) (f i) (g i)) := by
  unfold less
  apply sep_df; assumption; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem trace_df (hp : DT Γ p) (ha : DT Γ a) (hx : DT Γ x) :
    DT Γ (fun i => trace (p i) (a i) (x i)) := by
  unfold trace
  apply sep_df; apply pow_df; assumption; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem movedSet_df (hp : DT Γ p) (hh : DT Γ h) :
    DT Γ (fun i => movedSet (p i) (h i)) := by
  unfold movedSet
  apply sep_df; assumption; apply DP.mem; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

end Definability

variable {a b x y A B D E Z p e f g h : V}

theorem mem_less : x ∈ less a f g ↔ x ∈ a ∧ app f x ∈ app g x := by
  unfold less
  apply mem_sep
  (repeat intro); apply DP.mem; apply app_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption

theorem mem_trace : A ∈ trace e a x ↔ A ⊆ a ∧ x ∈ app e A := by
  unfold trace
  have d : D₁ (fun A => x ∈ app e A) := by (repeat intro); apply DP.mem; apply DT.par; apply app_df; apply DT.par; assumption
  rw [mem_sep d, mem_pow]

theorem mem_movedSet : x ∈ movedSet p h ↔ x ∈ h ∧ x ∈ app p x := by
  unfold movedSet
  apply mem_sep
  (repeat intro); apply DP.mem; assumption; apply app_df; apply DT.par; assumption

theorem trace_sub (e a x : V) : trace e a x ⊆ pow a :=
  fun _ hz => mem_pow.mpr (mem_trace.mp hz).1

theorem movedSet_sub (p h : V) : movedSet p h ⊆ h :=
  fun _ hz => (mem_movedSet.mp hz).1

namespace Ultra

theorem subset (u : Ultra a D) : D ⊆ pow a := u.1

theorem full (u : Ultra a D) : a ∈ D := u.2.1

theorem sub_of_mem (u : Ultra a D) (hA : A ∈ D) : A ⊆ a :=
  mem_pow.mp (u.subset A hA)

theorem cap_iff (u : Ultra a D) (hA : A ⊆ a) (hB : B ⊆ a) :
    cap A B ∈ D ↔ A ∈ D ∧ B ∈ D := u.2.2.1 _ _ hA hB

theorem diff_iff (u : Ultra a D) (hA : A ⊆ a) :
    diff a A ∈ D ↔ A ∉ D := u.2.2.2 _ hA

theorem cap_mem (u : Ultra a D) (hA : A ∈ D) (hB : B ∈ D) : cap A B ∈ D :=
  (u.cap_iff (u.sub_of_mem hA) (u.sub_of_mem hB)).mpr ⟨hA, hB⟩

theorem not_empty (u : Ultra a D) : (∅ : V) ∉ D := by
  have hh : diff a a = ∅ := by
    apply ext
    intro z
    constructor
    · intro hz
      exact False.elim ((mem_diff.mp hz).2 (mem_diff.mp hz).1)
    · intro hz
      exact False.elim (not_mem_empty z hz)
  intro h0
  exact ((u.diff_iff (fun _ hx => hx)).mp (hh.symm ▸ h0)) u.full

theorem mono (u : Ultra a D) (hA : A ∈ D) (hAB : A ⊆ B) (hB : B ⊆ a) : B ∈ D := by
  have hcap : cap A B = A := by
    apply ext
    intro x
    exact ⟨fun hx => (mem_cap.mp hx).1, fun hx => mem_cap.mpr ⟨hx, hAB x hx⟩⟩
  exact ((u.cap_iff (u.sub_of_mem hA) hB).mp (hcap.symm ▸ hA)).2

theorem iff_of_agree (u : Ultra a D) (hz : Z ∈ D) (hA : A ⊆ a) (hB : B ⊆ a)
    (h : ∀ x, x ∈ Z → (x ∈ A ↔ x ∈ B)) : A ∈ D ↔ B ∈ D := by
  constructor
  · intro ha
    refine u.mono (u.cap_mem hz ha) ?_ hB
    intro x hx
    obtain ⟨hZ, hxA⟩ := mem_cap.mp hx
    exact (h x hZ).mp hxA
  · intro hb
    refine u.mono (u.cap_mem hz hb) ?_ hA
    intro x hx
    obtain ⟨hZ, hxB⟩ := mem_cap.mp hx
    exact (h x hZ).mpr hxB

theorem either_mem (u : Ultra a D) (hA : A ⊆ a) : A ∈ D ∨ diff a A ∈ D := by
  classical
  by_cases h : A ∈ D
  · exact Or.inl h
  · exact Or.inr ((u.diff_iff hA).mpr h)

theorem union_iff (u : Ultra a D) (hA : A ⊆ a) (hB : B ⊆ a) :
    un (up A B) ∈ D ↔ A ∈ D ∨ B ∈ D := by
  have hu : ∀ z, z ∈ un (up A B) → z ∈ A ∨ z ∈ B := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
    rcases mem_up.mp hw with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr hzw
  have hsub : un (up A B) ⊆ a :=
    fun z hz => (hu z hz).elim (hA z) (hB z)
  constructor
  · intro hub
    rcases u.either_mem hA with h | h
    · exact Or.inl h
    refine Or.inr (u.mono (u.cap_mem hub h) ?_ hB)
    intro z hz
    obtain ⟨hzu, hzc⟩ := mem_cap.mp hz
    exact (hu z hzu).resolve_left (mem_diff.mp hzc).2
  · rintro (h | h)
    · exact u.mono h (fun z hz => mem_un.mpr ⟨A, mem_up.mpr (.inl rfl), hz⟩) hsub
    · exact u.mono h (fun z hz => mem_un.mpr ⟨B, mem_up.mpr (.inr rfl), hz⟩) hsub

theorem ext_iff (u : Ultra a D) (v : Ultra a E) (h : ∀ A, A ⊆ a → (A ∈ D ↔ A ∈ E)) :
    D = E := by
  apply ext
  intro A
  exact ⟨fun hA => (h A (u.sub_of_mem hA)).mp hA,
         fun hA => (h A (v.sub_of_mem hA)).mpr hA⟩

end Ultra

/-- Evaluation at one point of an image only needs these preservation laws. -/
def TraceLaws (e h a : V) : Prop :=
  Ord (app e h) ∧
  (∀ A B : V, A ⊆ a → B ⊆ a → app e (cap A B) = cap (app e A) (app e B)) ∧
  (∀ A : V, A ⊆ a → app e (diff a A) = diff (app e a) (app e A)) ∧
  (∀ f : V, IsFun f a h → IsFun (app e f) (app e a) (app e h)) ∧
  (∀ f g : V, IsFun f a h → IsFun g a h →
    app e (less a f g) = less (app e a) (app e f) (app e g))

/-- The local laws used to compare D with its image under p. -/
def MoveLaws (p h D : V) : Prop :=
  app p h = h ∧
  (∀ x : V, x ∈ h → x = app p x ∨ x ∈ app p x) ∧
  (∀ A : V, A ⊆ h → ∀ x : V, x ∈ h → (x ∈ A ↔ app p x ∈ app p A)) ∧
  (∀ A : V, A ⊆ h → app p A ⊆ h) ∧
  (∀ x : V, x ∈ h → TraceLaws p h x) ∧
  (∀ A : V, A ⊆ h → ∀ x : V, x ∈ h → app p (cap A x) = cap (app p A) (app p x)) ∧
  (∀ A : V, A ⊆ h → (A ∈ D ↔ app p A ∈ app p D))

section Definability
variable {Γ : Ctx V} {a h D e : Γ.I → V}

theorem TraceLaws_df (de : DT Γ e) (dh : DT Γ h) (da : DT Γ a) :
    DP Γ (fun i => TraceLaws (e i) (h i) (a i)) := by
  unfold TraceLaws
  apply DP.and; apply Ord_df; apply app_df; assumption; assumption; apply DP.and; apply DP.all; apply DP.all; apply DP.imp; apply DT.sub; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply cap_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply cap_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply diff_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply diff_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.all; apply DP.imp; apply IsFun_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply IsFun_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.all; apply DP.imp; apply IsFun_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply IsFun_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply less_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply less_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem MoveLaws_df (de : DT Γ e) (dh : DT Γ h) (dD : DT Γ D) :
    DP Γ (fun i => MoveLaws (e i) (h i) (D i)) := by
  unfold MoveLaws
  apply DP.and; apply DP.eq; apply app_df; assumption; assumption; assumption; apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.or; apply DP.eq; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.mem; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.iff; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.and; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.sub; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply TraceLaws_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply cap_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply cap_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.iff; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption

end Definability

theorem trace_ultra (laws : TraceLaws e h a) (hi : x ∈ app e a) :
    Ultra a (trace e a x) := by
  obtain ⟨_, hc, hd, _, _⟩ := laws
  refine ⟨trace_sub _ _ _, mem_trace.mpr ⟨fun _ hz => hz, hi⟩, ?_, ?_⟩
  · intro A B hA hB
    have hab : cap A B ⊆ a := fun z hz => hA z (mem_cap.mp hz).1
    rw [mem_trace, mem_trace, mem_trace, hc A B hA hB, mem_cap]
    exact ⟨fun t => ⟨⟨hA, t.2.1⟩, ⟨hB, t.2.2⟩⟩, fun t => ⟨hab, t.1.2, t.2.2⟩⟩
  · intro A hA
    have hda : diff a A ⊆ a := fun _ hz => (mem_diff.mp hz).1
    rw [mem_trace, mem_trace, hd A hA, mem_diff]
    exact ⟨fun t u => t.2.2 u.2, fun t => ⟨hda, hi, fun z => t ⟨hA, z⟩⟩⟩

end
end Bk

/- Rank -/
/-!
# Ordinal rank in a model of ZF

We use the strict relation on the original codes, including when distinct
codes may be equivalent. No selection of representatives is required.
-/

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

/-- The union of the successors of all predecessor values. The bound
comes directly from the Kuratowski coding of pairs in the partial graph. -/
def rankStep (a : V) (R : V → V → Prop) (x g : V) : V :=
  sep (bin (un (un g)) (un (un (un g)))) (fun b =>
    ∃ z, z ∈ a ∧ R z x ∧ ∃ y, op z y ∈ g ∧ (b = y ∨ b ∈ y))

/-- The rank is a set function with domain a. -/
def rank (a : V) (R : V → V → Prop) : V :=
  recGraph a R (rankStep a R)

variable {a b x y z g h : V} {R : V → V → Prop}

theorem rank_df {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    (da : DT Γ A)
    (ds : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2)) :
    DT Γ (fun i => rank (A i) (S i)) := by
  unfold rank
  apply recGraph_df da ds
  unfold rankStep
  apply sep_df
  · apply bin_df; apply un_df; apply un_df; apply DT.last; apply un_df; apply un_df; apply un_df; apply DT.last
  · apply DP.ex
    apply DP.and (.mem .last da.old.old.old.old)
    apply DP.and
    · exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.dropLast.rel
        (S := S) ds (.inl rfl)
        (.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩, rfl⟩)
    · apply DP.ex; apply DP.and; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.or; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

theorem defRank (d : D₂ R) : T₁ (fun a => rank a R) := by
  intro Γ A da
  exact rank_df (S := fun _ => R) da (d DT.last.old .last)

theorem defRankStep (a : V) (d : D₂ R) : T₂ (rankStep a R) := by
  unfold rankStep
  (repeat intro); apply sep_df; apply bin_df; apply un_df; apply un_df; assumption; apply un_df; apply un_df; apply un_df; assumption; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.and; apply d; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.ex; apply DP.and; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.or; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

theorem mem_rankStep (d : D₂ R) :
    b ∈ rankStep a R x g ↔
      ∃ z, z ∈ a ∧ R z x ∧ ∃ y, op z y ∈ g ∧ (b = y ∨ b ∈ y) := by
  unfold rankStep
  rw [mem_sep (by (repeat intro); apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.and; apply d; apply DT.last; apply DT.par; apply DP.ex; apply DP.and; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DT.par; apply DP.or; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last)]
  constructor
  · exact And.right
  · intro e
    refine ⟨?_, e⟩
    obtain ⟨z, _, _, y, hy, he | he⟩ := e
    · have hm : y ∈ un (un g) := mem_un.mpr ⟨up z y,
        mem_un.mpr ⟨op z y, hy, mem_up.mpr (.inr rfl)⟩,
        mem_up.mpr (.inr rfl)⟩
      exact mem_bin.mpr (.inl (he.symm ▸ hm))
    · have hm : y ∈ un (un g) := mem_un.mpr ⟨up z y,
        mem_un.mpr ⟨op z y, hy, mem_up.mpr (.inr rfl)⟩,
        mem_up.mpr (.inr rfl)⟩
      exact mem_bin.mpr (.inr (mem_un.mpr ⟨y, hm, he⟩))

theorem rankStep_local (a : V) (d : D₂ R) : PredLocal a R (rankStep a R) := by
  intro x _ u v e
  apply ext
  intro b
  rw [mem_rankStep d, mem_rankStep d]
  constructor
  · rintro ⟨z, hz, hr, y, hp, h⟩
    exact ⟨z, hz, hr, y, (e z hz hr y).mp hp, h⟩
  · rintro ⟨z, hz, hr, y, hp, h⟩
    exact ⟨z, hz, hr, y, (e z hz hr y).mpr hp, h⟩

theorem rank_app (d : D₂ R) (hx : x ∈ a) :
    app (rank a R) x = recVal a R (rankStep a R) x :=
  app_recGraph d (defRankStep a d) hx

theorem mem_rank_graph (d : D₂ R) :
    z ∈ rank a R ↔ ∃ x, x ∈ a ∧ z = op x (app (rank a R) x) := by
  have dt := @defRecVal V _ R (rankStep a R) a d (defRankStep a d)
  unfold rank recGraph
  rw [mem_graph dt]
  constructor
  · rintro ⟨x, hx, hz⟩
    exact ⟨x, hx, by rw [app_graph dt hx, hz]⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨x, hx, by rw [app_graph dt hx] at hz; exact hz⟩

theorem op_mem_rank (d : D₂ R) :
    op x y ∈ rank a R ↔ x ∈ a ∧ y = app (rank a R) x := by
  rw [mem_rank_graph d]
  constructor
  · rintro ⟨z, hz, hp⟩
    obtain ⟨rfl, rfl⟩ := op_inj hp
    exact ⟨hz, rfl⟩
  · exact fun ⟨hx, e⟩ => ⟨x, hx, congrArg (op x) e⟩

theorem WFOn.rank_mem_iff (wf : WFOn a R) (d : D₂ R) (hx : x ∈ a) :
    b ∈ app (rank a R) x ↔ ∃ z, z ∈ a ∧ R z x ∧
      (b = app (rank a R) z ∨ b ∈ app (rank a R) z) := by
  have step : app (rank a R) x = rankStep a R x (rank a R) :=
    wf.rec_eq d (defRankStep a d) (rankStep_local a d) hx
  rw [step, mem_rankStep d]
  constructor
  · rintro ⟨z, hz, hr, y, hp, h⟩
    obtain ⟨_, rfl⟩ := (op_mem_rank d).mp hp
    exact ⟨z, hz, hr, h⟩
  · rintro ⟨z, hz, hr, h⟩
    exact ⟨z, hz, hr, _, (op_mem_rank d).mpr ⟨hz,rfl⟩, h⟩

theorem WFOn.rank_lt (wf : WFOn a R) (d : D₂ R)
    (hx : x ∈ a) (hy : y ∈ a) (hr : R x y) :
    app (rank a R) x ∈ app (rank a R) y :=
  (wf.rank_mem_iff d hy).mpr ⟨x,hx,hr,.inl rfl⟩

theorem WFOn.rankOrd (wf : WFOn a R) (d : D₂ R) (hx : x ∈ a) :
    Ord (app (rank a R) x) := by
  refine wf.induction (fun t => Ord (app (rank a R) t)) (by (repeat intro); apply Ord_df; apply app_df; apply DT.par; assumption) ?_ x hx
  intro t ht ih
  constructor
  · intro u hu v hv
    obtain ⟨z, hz, hr, he | he⟩ := (wf.rank_mem_iff d ht).mp hu
    · subst u
      exact (wf.rank_mem_iff d ht).mpr ⟨z,hz,hr,.inr hv⟩
    · exact (wf.rank_mem_iff d ht).mpr
        ⟨z,hz,hr,.inr ((ih z hz hr).mem_trans he hv)⟩
  · intro u hu
    obtain ⟨z, hz, hr, he | he⟩ := (wf.rank_mem_iff d ht).mp hu
    · subst u; exact (ih z hz hr).1
    · exact (ih z hz hr).2 u he

/-- The entire range of the rank is downward closed, with no need to
choose representatives simultaneously. -/
theorem WFOn.rank_below (wf : WFOn a R) (d : D₂ R) (hx : x ∈ a)
    (hb : b ∈ app (rank a R) x) : ∃ y, y ∈ a ∧ app (rank a R) y = b := by
  refine wf.induction
    (fun t => ∀ u, u ∈ app (rank a R) t → ∃ y, y ∈ a ∧ app (rank a R) y = u)
    (by (repeat intro); apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply app_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.eq; apply app_df; apply DT.par; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last) ?_ x hx b hb
  intro t ht ih u hu
  obtain ⟨z,hz,hr,he | he⟩ := (wf.rank_mem_iff d ht).mp hu
  · exact ⟨z,hz,he.symm⟩
  · exact ih z hz hr u he

/-- Rank is the smallest ordinal measure for a well-founded relation. -/
theorem WFOn.rank_le (wf : WFOn a R) (d : D₂ R)
    (f : V → V) (df : T₁ f) (ho : ∀ x, x ∈ a → Ord (f x))
    (hl : ∀ x, x ∈ a → ∀ y, y ∈ a → R x y → f x ∈ f y) (hx : x ∈ a) :
    app (rank a R) x ⊆ f x := by
  refine wf.induction (fun t => app (rank a R) t ⊆ f t) (by (repeat intro); apply DT.sub; apply app_df; apply DT.par; assumption; apply df; assumption) ?_ x hx
  intro t ht ih b hb
  obtain ⟨z,hz,hr,he⟩ := (wf.rank_mem_iff d ht).mp hb
  have hzlt := hl z hz t ht hr
  rcases he with e | e
  · subst b
    exact (ho t ht).subset_mem (wf.rankOrd d hz) hzlt (ih z hz hr)
  · exact (ho t ht).mem_trans hzlt (ih z hz hr _ e)

/-- The no-small-surjection version of the rank bound. Only the
subdomain consisting of points whose rank is below h is needed. -/
theorem WFOn.rank_bound (wf : WFOn a R) (d : D₂ R) (hh : Ord h)
    (hno : ∀ s : V, s ⊆ a → ∀ g : V, IsFun g s h →
      ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y)
    (hx : x ∈ a) : app (rank a R) x ∈ h := by
  classical
  apply Classical.byContradiction
  intro hn
  have hr : h ⊆ app (rank a R) x := hh.of_not_mem (wf.rankOrd d hx) hn
  let f := fun y => app (rank a R) y
  let s := sep a (fun y => f y ∈ h)
  have df : T₁ f := by unfold f; (repeat intro); apply app_df; apply DT.par; assumption
  have dp : D₁ (fun y => f y ∈ h) := by (repeat intro); apply DP.mem; apply df; assumption; apply DT.par
  have hs : s ⊆ a := fun _ hy => ((mem_sep dp).mp hy).1
  have hg : IsFun (graph s f) s h :=
    isFun_graph df (fun _ hy => ((mem_sep dp).mp hy).2)
  apply hno s hs _ hg
  intro y hy
  obtain ⟨z, hz, he⟩ := wf.rank_below d hx (hr y hy)
  have hzs : z ∈ s := (mem_sep dp).mpr ⟨hz, by unfold f; rw [he]; exact hy⟩
  exact ⟨z, hzs, (app_graph df hzs).trans he⟩

theorem isFun_rank (d : D₂ R) (hi : ∀ x, x ∈ a → app (rank a R) x ∈ b) :
    IsFun (rank a R) a b := by
  exact isFun_graph (defRecVal a d (defRankStep a d))
    (fun x hx => by rw [← rank_app d hx]; exact hi x hx)

theorem WFOn.isFun_rank_bound (wf : WFOn a R) (d : D₂ R) (hh : Ord h)
    (hno : ∀ s : V, s ⊆ a → ∀ g : V, IsFun g s h →
      ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y) :
    IsFun (rank a R) a h :=
  isFun_rank d (fun _ hx => wf.rank_bound d hh hno hx)

end

end Bk

/- Ketonen -/
/-!
# A local Ketonen order

All well-foundedness statements quantify over sets of the model. We compare
functions directly. For a proper initial segment of h we include the bound
on the canonical ranks in the definition of KW. Traces and sums preserve
that bound, so the comparison does not require a quotient construction.
-/


namespace Bk
noncomputable section

variable {V : Type} [ZF V]

def fRel (a D f g : V) : Prop := less a f g ∈ D

def fRank (h a D f : V) : V := app (rank (funcs a h) (fRel a D)) f

/-- On a proper initial segment of h, every function must have rank below h. -/
def KW (h a : V) : V :=
  sep (pow (pow a)) (fun D => Ultra a D ∧ WFOn (funcs a h) (fRel a D) ∧
    (a ∈ h → ∀ f : V, f ∈ funcs a h → fRank h a D f ∈ h))

section Definability
variable {Γ : Ctx V} {a h D e f g : Γ.I → V}

theorem fRel_df (da : DT Γ a) (dD : DT Γ D) (df : DT Γ f) (dg : DT Γ g) :
    DP Γ (fun i => fRel (a i) (D i) (f i) (g i)) := by
  unfold fRel
  apply DP.mem; apply less_df; assumption; assumption; assumption; assumption

theorem fRank_df (dh : DT Γ h) (da : DT Γ a) (dD : DT Γ D) (df : DT Γ f) :
    DT Γ (fun i => fRank (h i) (a i) (D i) (f i)) := by
  unfold fRank
  apply app_df; apply rank_df; apply funcs_df; assumption; assumption; apply fRel_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; assumption

theorem KW_df (dh : DT Γ h) (da : DT Γ a) :
    DT Γ (fun i => KW (h i) (a i)) := by
  unfold KW
  apply sep_df; apply pow_df; apply pow_df; assumption; apply DP.and; apply Ultra_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply WFOn_df; apply funcs_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply fRel_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.imp; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply funcs_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply fRank_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption

end Definability

variable {a h D E C A B w v x y f g e p : V}

theorem mem_KW : D ∈ KW h a ↔ Ultra a D ∧ WFOn (funcs a h) (fRel a D) ∧
    (a ∈ h → ∀ f : V, f ∈ funcs a h → fRank h a D f ∈ h) := by
  have d : D₁ (fun D => Ultra a D ∧ WFOn (funcs a h) (fRel a D) ∧
      (a ∈ h → ∀ f : V, f ∈ funcs a h → fRank h a D f ∈ h)) := by (repeat intro); apply DP.and; apply Ultra_df; apply DT.par; assumption; apply DP.and; apply WFOn_df; apply DT.par; apply fRel_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.imp; apply DP.mem; apply DT.par; apply DT.par; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply DT.par; apply DP.mem; apply fRank_df; apply DT.par; apply DT.par; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.par
  unfold KW
  rw [mem_sep d]
  exact ⟨fun t => t.2, fun t => ⟨mem_pow.mpr t.1.subset, t⟩⟩

theorem ultra_of_mem_KW (hD : D ∈ KW h a) : Ultra a D := (mem_KW.mp hD).1

theorem KW_sub (h a : V) : KW h a ⊆ pow (pow a) :=
  fun _ hu => mem_pow.mpr (ultra_of_mem_KW hu).subset

theorem fWF (hD : D ∈ KW h a) : WFOn (funcs a h) (fRel a D) :=
  (mem_KW.mp hD).2.1

theorem fRank_bound (hD : D ∈ KW h a) (ha : a ∈ h) (hf : f ∈ funcs a h) :
    fRank h a D f ∈ h := (mem_KW.mp hD).2.2 ha f hf

theorem fRel_def (a D : V) : D₂ (fRel a D) := by (repeat intro); apply fRel_df; apply DT.par; apply DT.par; assumption; assumption

theorem fRank_ord (hD : D ∈ KW h a) (hf : f ∈ funcs a h) :
    Ord (fRank h a D f) := (fWF hD).rankOrd (fRel_def a D) hf

theorem fRank_lt (hD : D ∈ KW h a) (hf : f ∈ funcs a h) (hg : g ∈ funcs a h)
    (hlt : fRel a D f g) : fRank h a D f ∈ fRank h a D g :=
  (fWF hD).rank_lt (fRel_def a D) hf hg hlt

/-- A definable ordinal measure is enough. On a lower level, its bound
passes to the canonical rank by well-founded induction. -/
theorem mem_KW_of_measure (hu : Ultra a D)
    (m : V → V) (dm : T₁ m)
    (om : ∀ f, f ∈ funcs a h → Ord (m f))
    (sm : ∀ f, f ∈ funcs a h → ∀ g, g ∈ funcs a h → fRel a D f g → m f ∈ m g)
    (oh : a ∈ h → Ord h)
    (bm : a ∈ h → ∀ f, f ∈ funcs a h → m f ∈ h) : D ∈ KW h a := by
  have hw := WFOn.of_measure (funcs a h) (fRel a D) m dm om sm
  refine mem_KW.mpr ⟨hu, hw, ?_⟩
  intro ha f hf
  exact (oh ha).subset_mem (hw.rankOrd (fRel_def a D) hf) (bm ha f hf)
    (hw.rank_le (fRel_def a D) m dm om sm hf)

/-- The order comparison for a trace is witnessed by evaluation of image
functions. On the lower levels the codomain h is fixed. -/
theorem trace_mem_KW (laws : TraceLaws e h a) (hi : x ∈ app e a)
    (small : a ∈ h → app e h = h) : trace e a x ∈ KW h a := by
  have hu := trace_ultra laws hi
  obtain ⟨oo, _, _, hf, hc⟩ := laws
  have hm : ∀ f, f ∈ funcs a h → app (app e f) x ∈ app e h :=
    fun f hF => (hf f (mem_funcs.mp hF)).app hi
  refine mem_KW_of_measure hu (fun f => app (app e f) x) (by (repeat intro); apply app_df; apply app_df; apply DT.par; assumption; apply DT.par)
    (fun f hF => oo.mem (hm f hF)) ?_ (fun ha => (small ha) ▸ oo) ?_
  · intro f hF g hG hfg
    have t := (mem_trace.mp hfg).2
    rw [hc f g (mem_funcs.mp hF) (mem_funcs.mp hG)] at t
    exact (mem_less.mp t).2
  · intro ha f hF
    exact (small ha) ▸ hm f hF

/-- Coordinates at which the local ultrafilter is available. -/
def kValid (h a w : V) := sep a (fun x => app w x ∈ KW h x)

/-- Coordinates at which the local ultrafilter accepts the initial segment. -/
def kPull (a w A : V) := sep a (fun x => cap A x ∈ app w x)

def kSum (a E w : V) := sep (pow a) (fun A => kPull a w A ∈ E)

/-- The representing set w is used only through the values app w x.
A restriction to a smaller domain therefore needs no new choices. -/
def KRel (h a D E : V) : Prop :=
  ∃ w : V, kValid h a w ∈ E ∧ D = kSum a E w

def kRank (h a : V) := rank (KW h a) (KRel h a)

section Definability
variable {Γ : Ctx V} {h a w A D E : Γ.I → V}

theorem kValid_df (dh : DT Γ h) (da : DT Γ a) (dw : DT Γ w) :
    DT Γ (fun i => kValid (h i) (a i) (w i)) := by
  unfold kValid
  apply sep_df; assumption; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply KW_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem kPull_df (da : DT Γ a) (dw : DT Γ w) (dA : DT Γ A) :
    DT Γ (fun i => kPull (a i) (w i) (A i)) := by
  unfold kPull
  apply sep_df; assumption; apply DP.mem; apply cap_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem kSum_df (da : DT Γ a) (dE : DT Γ E) (dw : DT Γ w) :
    DT Γ (fun i => kSum (a i) (E i) (w i)) := by
  unfold kSum
  apply sep_df; apply pow_df; assumption; apply DP.mem; apply kPull_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

theorem KRel_df (dh : DT Γ h) (da : DT Γ a) (dD : DT Γ D) (dE : DT Γ E) :
    DP Γ (fun i => KRel (h i) (a i) (D i) (E i)) := by
  unfold KRel
  apply DP.ex; apply DP.and; apply DP.mem; apply kValid_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); assumption; apply kSum_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem kRank_df (dh : DT Γ h) (da : DT Γ a) :
    DT Γ (fun i => kRank (h i) (a i)) := by
  unfold kRank
  apply rank_df; apply KW_df; assumption; assumption; apply KRel_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

end Definability

theorem KRel_def (h a : V) : D₂ (KRel h a) := by (repeat intro); apply KRel_df; apply DT.par; apply DT.par; assumption; assumption

theorem mem_kValid : x ∈ kValid h a w ↔ x ∈ a ∧ app w x ∈ KW h x := by
  unfold kValid
  apply mem_sep
  (repeat intro); apply DP.mem; apply app_df; apply DT.par; assumption; apply KW_df; apply DT.par; assumption

theorem mem_kPull : x ∈ kPull a w A ↔ x ∈ a ∧ cap A x ∈ app w x := by
  unfold kPull
  apply mem_sep
  (repeat intro); apply DP.mem; apply cap_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption

theorem mem_kSum : A ∈ kSum a E w ↔ A ⊆ a ∧ kPull a w A ∈ E := by
  have d : D₁ (fun A => kPull a w A ∈ E) := by (repeat intro); apply DP.mem; apply kPull_df; apply DT.par; apply DT.par; assumption; apply DT.par
  unfold kSum
  rw [mem_sep d, mem_pow]

theorem kPull_sub (a w A : V) : kPull a w A ⊆ a := fun _ hz => (mem_kPull.mp hz).1

theorem kValid_sub (h a w : V) : kValid h a w ⊆ a := fun _ hz => (mem_kValid.mp hz).1

private theorem cap_left (a b : V) : cap a b ⊆ a :=
  fun _ hz => (mem_cap.mp hz).1

private theorem cap_right (a b : V) : cap a b ⊆ b :=
  fun _ hz => (mem_cap.mp hz).2

private theorem cap_sub_right (hx : x ⊆ a) : cap a x = x := by
  apply ext
  intro z
  exact ⟨fun h => (mem_cap.mp h).2, fun h => mem_cap.mpr ⟨hx z h, h⟩⟩

private theorem cap_meet (A B x : V) : cap (cap A B) x = cap (cap A x) (cap B x) := by
  apply ext
  intro z
  simp only [mem_cap]
  exact ⟨fun t => ⟨⟨t.1.1, t.2⟩, ⟨t.1.2, t.2⟩⟩,
         fun t => ⟨⟨t.1.1, t.2.1⟩, t.1.2⟩⟩

private theorem cap_diff (hx : x ⊆ a) (A : V) :
    cap (diff a A) x = diff x (cap A x) := by
  apply ext
  intro z
  simp only [mem_diff, mem_cap]
  exact ⟨fun t => ⟨t.2, fun u => t.1.2 u.1⟩,
         fun t => ⟨⟨hx z t.1, fun u => t.2 ⟨u, t.1⟩⟩, t.1⟩⟩

/-- Binary intersection and complement can be checked on the valid coordinates. -/
theorem kSum_ultra (oa : Ord a) (u : Ultra a E) (hw : kValid h a w ∈ E) :
    Ultra a (kSum a E w) := by
  refine ⟨fun _ ht => mem_pow.mpr (mem_kSum.mp ht).1,
    mem_kSum.mpr ⟨fun _ hz => hz, ?_⟩, ?_, ?_⟩
  · refine u.mono hw ?_ (kPull_sub _ _ _)
    intro x hx
    obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
    refine mem_kPull.mpr ⟨hxa, ?_⟩
    rw [cap_sub_right (oa.mem_subset hxa)]
    exact (ultra_of_mem_KW hxw).full
  · intro A B hA hB
    have hab : cap A B ⊆ a := fun z hz => hA z (mem_cap.mp hz).1
    have hsub : cap (kPull a w A) (kPull a w B) ⊆ a :=
      fun z hz => kPull_sub _ _ _ z (mem_cap.mp hz).1
    have he : kPull a w (cap A B) ∈ E ↔ cap (kPull a w A) (kPull a w B) ∈ E := by
      apply u.iff_of_agree hw (kPull_sub _ _ _) hsub
      intro x hx
      obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
      have hf := ultra_of_mem_KW hxw
      rw [mem_kPull, cap_meet, hf.cap_iff (cap_right _ _) (cap_right _ _)]
      simp only [mem_cap, mem_kPull, hxa, true_and]
    rw [mem_kSum, mem_kSum, mem_kSum, he, u.cap_iff (kPull_sub _ _ _) (kPull_sub _ _ _)]
    exact ⟨fun t => ⟨⟨hA, t.2.1⟩, ⟨hB, t.2.2⟩⟩, fun t => ⟨hab, t.1.2, t.2.2⟩⟩
  · intro A hA
    have hda : diff a A ⊆ a := fun _ hz => (mem_diff.mp hz).1
    have hsub : diff a (kPull a w A) ⊆ a := fun _ hz => (mem_diff.mp hz).1
    have he : kPull a w (diff a A) ∈ E ↔ diff a (kPull a w A) ∈ E := by
      apply u.iff_of_agree hw (kPull_sub _ _ _) hsub
      intro x hx
      obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
      have hf := ultra_of_mem_KW hxw
      rw [mem_kPull, cap_diff (oa.mem_subset hxa), hf.diff_iff (cap_right _ _)]
      simp only [mem_diff, mem_kPull, hxa, true_and]
    rw [mem_kSum, mem_kSum, he, u.diff_iff (kPull_sub _ _ _)]
    exact ⟨fun t v => t.2 v.2, fun t => ⟨hda, fun y => t ⟨hA, y⟩⟩⟩

/-- On irrelevant coordinates x the default value x already lies in h. -/
def kBoundedGraph (h a : V) (F : V → V) : V :=
  graph a (fun x => ifSet (F x ∈ h) (F x) x)

theorem kBoundedGraph_df {Γ : Ctx V} {H A : Γ.I → V} {F : Γ.I → V → V}
    (dH : DT Γ H) (dA : DT Γ A)
    (dF : DT Γ.more (fun i => F i.1 i.2)) :
    DT Γ (fun i => kBoundedGraph (H i) (A i) (F i)) := by
  unfold kBoundedGraph
  apply graph_df dA
  exact ifSet_df (.mem dF dH.old) dF DT.last

theorem kBoundedGraph_mem {F : V → V} (sub : a ⊆ h) (d : T₁ F) :
    kBoundedGraph h a F ∈ funcs a h := by
  unfold kBoundedGraph
  apply mem_funcs.mpr
  apply isFun_graph (by (repeat intro); apply ifSet_df; apply DP.mem; apply d; assumption; apply DT.par; apply d; assumption; assumption)
  intro x hx
  by_cases hxF : F x ∈ h
  · rw [ifSet_pos hxF]
    exact hxF
  · rw [ifSet_neg hxF]
    exact sub x hx

theorem app_kBoundedGraph {F : V → V} (d : T₁ F) (hx : x ∈ a) (hF : F x ∈ h) :
    app (kBoundedGraph h a F) x = F x := by
  unfold kBoundedGraph
  rw [app_graph (by (repeat intro); apply ifSet_df; apply DP.mem; apply d; assumption; apply DT.par; apply d; assumption; assumption) hx, ifSet_pos hF]

private theorem restrict_mem (hxa : x ⊆ a) (hf : f ∈ funcs a h) :
    graph x (app f) ∈ funcs x h :=
  mem_funcs.mpr (isFun_graph (by (repeat intro); apply app_df; apply DT.par; assumption)
    (fun z hz => (mem_funcs.mp hf).app (hxa z hz)))

private theorem restrict_less (hxa : x ⊆ a) (f g : V) :
    less x (graph x (app f)) (graph x (app g)) = cap (less a f g) x := by
  apply ext
  intro z
  rw [mem_less, mem_cap, mem_less]
  constructor
  · rintro ⟨hx, hfg⟩
    rw [app_graph (by (repeat intro); apply app_df; apply DT.par; assumption) hx, app_graph (by (repeat intro); apply app_df; apply DT.par; assumption) hx] at hfg
    exact ⟨⟨hxa z hx, hfg⟩, hx⟩
  · rintro ⟨⟨_, hfg⟩, hx⟩
    rw [app_graph (by (repeat intro); apply app_df; apply DT.par; assumption) hx, app_graph (by (repeat intro); apply app_df; apply DT.par; assumption) hx]
    exact ⟨hx, hfg⟩

/-- Code the function f by the ranks of its initial segments modulo w. -/
def kProject (h a w f : V) : V :=
  kBoundedGraph h a (fun x => fRank h x (app w x) (graph x (app f)))

theorem kProject_df {Γ : Ctx V} {H A W F : Γ.I → V}
    (dH : DT Γ H) (dA : DT Γ A) (dW : DT Γ W) (dF : DT Γ F) :
    DT Γ (fun i => kProject (H i) (A i) (W i) (F i)) := by
  unfold kProject
  apply kBoundedGraph_df; assumption; assumption; apply fRank_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply graph_df; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem kProject_mem (sub : a ⊆ h) (w f : V) : kProject h a w f ∈ funcs a h :=
  kBoundedGraph_mem sub (by (repeat intro); apply fRank_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption; apply graph_df; assumption; apply app_df; apply DT.par; apply DT.last)

theorem app_kProject (oa : Ord a) (sub : a ⊆ h) (hx : x ∈ kValid h a w)
    (hf : f ∈ funcs a h) :
    app (kProject h a w f) x = fRank h x (app w x) (graph x (app f)) := by
  obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
  unfold kProject
  apply app_kBoundedGraph (by (repeat intro); apply fRank_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption; apply graph_df; assumption; apply app_df; apply DT.par; apply DT.last) hxa
  exact fRank_bound hxw (sub x hxa) (restrict_mem (oa.mem_subset hxa) hf)

theorem kProject_lt (oa : Ord a) (sub : a ⊆ h) (u : Ultra a E)
    (hw : kValid h a w ∈ E) (hf : f ∈ funcs a h) (hg : g ∈ funcs a h)
    (hlt : fRel a (kSum a E w) f g) :
    fRel a E (kProject h a w f) (kProject h a w g) := by
  have hbig := u.cap_mem hw (mem_kSum.mp hlt).2
  unfold fRel
  refine u.mono hbig ?_ (fun _ hz => (mem_less.mp hz).1)
  intro x hx
  obtain ⟨hv, hp⟩ := mem_cap.mp hx
  obtain ⟨hxa,hl⟩ := mem_kPull.mp hp
  have hsub := oa.mem_subset hxa
  refine mem_less.mpr ⟨hxa, ?_⟩
  rw [app_kProject oa sub hv hf, app_kProject oa sub hv hg]
  apply fRank_lt (mem_kValid.mp hv).2 (restrict_mem hsub hf) (restrict_mem hsub hg)
  unfold fRel
  rw [restrict_less hsub]
  exact hl

/-- Closure under sums, including the bound on lower levels. -/
theorem kSum_mem_KW (ho : Ord h) (oa : Ord a) (sub : a ⊆ h)
    (hE : E ∈ KW h a) (hw : kValid h a w ∈ E) : kSum a E w ∈ KW h a := by
  have u := ultra_of_mem_KW hE
  refine mem_KW_of_measure (kSum_ultra oa u hw)
    (fun f => fRank h a E (kProject h a w f)) (by (repeat intro); apply fRank_df; apply DT.par; apply DT.par; apply DT.par; apply kProject_df; apply DT.par; apply DT.par; apply DT.par; assumption)
    (fun f _ => fRank_ord hE (kProject_mem sub w f)) ?_ (fun _ => ho)
    (fun ha f _ => fRank_bound hE ha (kProject_mem sub w f))
  intro f hf g hg hfg
  exact fRank_lt hE (kProject_mem sub w f) (kProject_mem sub w g)
    (kProject_lt oa sub u hw hf hg hfg)

/-! ## Composition of witnesses -/

def kCompose (a w v : V) : V :=
  graph a (fun x => kSum x (app w x) v)

theorem kCompose_df {Γ : Ctx V} {A W Y : Γ.I → V}
    (dA : DT Γ A) (dW : DT Γ W) (dY : DT Γ Y) :
    DT Γ (fun i => kCompose (A i) (W i) (Y i)) := by
  unfold kCompose
  apply graph_df; assumption; apply kSum_df; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

theorem app_kCompose (hx : x ∈ a) (w v : V) :
    app (kCompose a w v) x = kSum x (app w x) v :=
  app_graph (by (repeat intro); apply kSum_df; assumption; apply app_df; apply DT.par; assumption; apply DT.par) hx

private theorem cap_nested (A : V) (hyx : y ⊆ x) : cap (cap A x) y = cap A y := by
  apply ext
  intro z
  simp only [mem_cap]
  exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, hyx z t.2⟩, t.2⟩⟩

theorem kValid_trim (hxa : x ⊆ a) (h v : V) :
    kValid h x v = cap (kValid h a v) x := by
  apply ext
  intro z
  simp only [mem_kValid, mem_cap]
  exact ⟨fun t => ⟨⟨hxa z t.1, t.2⟩, t.1⟩, fun t => ⟨t.2, t.1.2⟩⟩

theorem kPull_trim (ox : Ord x) (hxa : x ⊆ a) (v A : V) :
    kPull x v (cap A x) = cap (kPull a v A) x := by
  apply ext
  intro z
  simp only [mem_kPull, mem_cap]
  constructor
  · rintro ⟨hz, hw⟩
    rw [cap_nested A (ox.mem_subset hz)] at hw
    exact ⟨⟨hxa z hz, hw⟩, hz⟩
  · rintro ⟨⟨_, hw⟩, hz⟩
    rw [cap_nested A (ox.mem_subset hz)]
    exact ⟨hz, hw⟩

theorem kPull_compose (oa : Ord a) (w v A : V) :
    kPull a (kCompose a w v) A = kPull a w (kPull a v A) := by
  apply ext
  intro x
  rw [mem_kPull, mem_kPull]
  constructor
  · rintro ⟨hx, ht⟩
    rw [app_kCompose hx, mem_kSum, kPull_trim (oa.mem hx) (oa.mem_subset hx)] at ht
    exact ⟨hx, ht.2⟩
  · rintro ⟨hx, ht⟩
    rw [app_kCompose hx, mem_kSum, kPull_trim (oa.mem hx) (oa.mem_subset hx)]
    exact ⟨hx, cap_right _ _, ht⟩

theorem kSum_compose (oa : Ord a) (E w v : V) :
    kSum a E (kCompose a w v) = kSum a (kSum a E w) v := by
  apply ext
  intro A
  rw [mem_kSum, mem_kSum, kPull_compose oa, mem_kSum]
  exact ⟨fun t => ⟨t.1, kPull_sub _ _ _, t.2⟩, fun t => ⟨t.1, t.2.2⟩⟩

/-- If w represents D below E and v represents C below D, then on an
E-large set the coordinate of their composition lies below that of w. -/
theorem kCompose_point (ho : Ord h) (oa : Ord a) (sub : a ⊆ h)
    (hw : x ∈ kValid h a w) (hv : x ∈ kPull a w (kValid h a v)) :
    app (kCompose a w v) x ∈ KW h x ∧
      KRel h x (app (kCompose a w v) x) (app w x) := by
  obtain ⟨hx, hu⟩ := mem_kValid.mp hw
  have hvx : kValid h x v ∈ app w x := by
    rw [kValid_trim (oa.mem_subset hx)]
    exact (mem_kPull.mp hv).2
  rw [app_kCompose hx]
  exact ⟨kSum_mem_KW ho (oa.mem hx) (ho.mem_subset (sub x hx)) hu hvx,
    ⟨v, hvx, rfl⟩⟩

theorem kCompose_valid (ho : Ord h) (oa : Ord a) (sub : a ⊆ h)
    (u : Ultra a E) (hw : kValid h a w ∈ E) (hv : kValid h a v ∈ kSum a E w) :
    kValid h a (kCompose a w v) ∈ E := by
  refine u.mono (u.cap_mem hw (mem_kSum.mp hv).2) ?_ (kValid_sub _ _ _)
  intro x hx
  obtain ⟨hwx, hvx⟩ := mem_cap.mp hx
  exact mem_kValid.mpr ⟨(mem_kValid.mp hwx).1,
    (kCompose_point ho oa sub hwx hvx).1⟩

/-! ## Internal well-foundedness -/

/-- The bound needed at the lower levels of the induction. -/
def KSmall (h : V) : Prop :=
  ∀ a, a ∈ h → WFOn (KW h a) (KRel h a) →
    ∀ D, D ∈ KW h a → app (kRank h a) D ∈ h

theorem KSmall_df {Γ : Ctx V} {H : Γ.I → V} (dH : DT Γ H) :
    DP Γ (fun i => KSmall (H i)) := by
  unfold KSmall
  apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply WFOn_df; apply KW_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply KRel_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply KW_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.mem; apply app_df; apply kRank_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption

/-- Record the ranks of a family's coordinates as a function a → h. -/
def kScore (h a w : V) :=
  kBoundedGraph h a (fun x => app (kRank h x) (app w x))

theorem kScore_df {Γ : Ctx V} {H A W : Γ.I → V}
    (dH : DT Γ H) (dA : DT Γ A) (dW : DT Γ W) :
    DT Γ (fun i => kScore (H i) (A i) (W i)) := by
  unfold kScore
  apply kBoundedGraph_df; assumption; assumption; apply app_df; apply kRank_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem kScore_mem (sub : a ⊆ h) (w : V) : kScore h a w ∈ funcs a h :=
  kBoundedGraph_mem sub (by (repeat intro); apply app_df; apply kRank_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption)

theorem app_kScore (sub : a ⊆ h) (sm : KSmall h)
    (ih : ∀ x, x ∈ a → WFOn (KW h x) (KRel h x)) (hx : x ∈ kValid h a w) :
    app (kScore h a w) x = app (kRank h x) (app w x) := by
  obtain ⟨hxa, hw⟩ := mem_kValid.mp hx
  unfold kScore
  apply app_kBoundedGraph (by (repeat intro); apply app_df; apply kRank_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption) hxa
  exact sm x (sub x hxa) (ih x hxa) _ hw

theorem kScore_lt (ho : Ord h) (oa : Ord a) (sub : a ⊆ h) (sm : KSmall h)
    (ih : ∀ x, x ∈ a → WFOn (KW h x) (KRel h x))
    (u : Ultra a E) (hw : kValid h a w ∈ E) (hv : kValid h a v ∈ kSum a E w) :
    fRel a E (kScore h a (kCompose a w v)) (kScore h a w) := by
  unfold fRel
  refine u.mono (u.cap_mem hw (mem_kSum.mp hv).2) ?_ (fun _ hz => (mem_less.mp hz).1)
  intro x hx
  obtain ⟨hwx, hvx⟩ := mem_cap.mp hx
  obtain ⟨hxa, hkw⟩ := mem_kValid.mp hwx
  obtain ⟨hkc, hkrel⟩ := kCompose_point ho oa sub hwx hvx
  have hcx : x ∈ kValid h a (kCompose a w v) := mem_kValid.mpr ⟨hxa, hkc⟩
  refine mem_less.mpr ⟨hxa, ?_⟩
  rw [app_kScore sub sm ih hcx, app_kScore sub sm ih hwx]
  exact (ih x hxa).rank_lt (KRel_def h x) hkc hkw hkrel

/-- Minimize over the set of all scores of representations below a
fixed E. No choice of a representative for each predecessor occurs. -/
theorem kWF_step (ho : Ord h) (oa : Ord a) (sub : a ⊆ h) (sm : KSmall h)
    (ih : ∀ x, x ∈ a → WFOn (KW h x) (KRel h x)) :
    WFOn (KW h a) (KRel h a) := by
  intro Y hy hn
  obtain ⟨E, hEY⟩ := exists_mem hn
  have hE := hy _ hEY
  have u := ultra_of_mem_KW hE
  by_cases hb : ∃ D : V, D ∈ Y ∧ KRel h a D E
  · obtain ⟨D, hDY, w₀, hw₀, rfl⟩ := hb
    let P := fun f : V => ∃ w : V, kValid h a w ∈ E ∧ kSum a E w ∈ Y ∧ f = kScore h a w
    have dp : D₁ P := by
      unfold P
      (repeat intro); apply DP.ex; apply DP.and; apply DP.mem; apply kValid_df; apply DT.par; apply DT.par; apply DT.last; apply DT.par; apply DP.and; apply DP.mem; apply kSum_df; apply DT.par; apply DT.par; apply DT.last; apply DT.par; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); assumption; apply kScore_df; apply DT.par; apply DT.par; apply DT.last
    have hinit : kScore h a w₀ ∈ sep (funcs a h) P :=
      (mem_sep dp).mpr ⟨kScore_mem sub _, w₀, hw₀, hDY, rfl⟩
    obtain ⟨f, hf, hmin⟩ := fWF hE (sep (funcs a h) P)
      (fun _ hz => ((mem_sep dp).mp hz).1) (neEmpty_of_mem hinit)
    obtain ⟨w, hw, hD, rfl⟩ := ((mem_sep dp).mp hf).2
    refine ⟨kSum a E w, hD, ?_⟩
    rintro C hC ⟨v, hv, rfl⟩
    have hc : kSum a E (kCompose a w v) ∈ Y := by
      rw [kSum_compose oa]
      exact hC
    have hs : kScore h a (kCompose a w v) ∈ sep (funcs a h) P :=
      (mem_sep dp).mpr ⟨kScore_mem sub _, kCompose a w v,
        kCompose_valid ho oa sub u hw hv, hc, rfl⟩
    exact hmin _ hs (kScore_lt ho oa sub sm ih u hw hv)
  · exact ⟨E, hEY, fun D hd hde => hb ⟨D, hd, hde⟩⟩

theorem kWF_lower (ho : Ord h) (sm : KSmall h) :
    ∀ a, a ∈ h → WFOn (KW h a) (KRel h a) :=
  ho.induction (fun a => WFOn (KW h a) (KRel h a)) (by (repeat intro); apply WFOn_df; apply KW_df; apply DT.par; assumption; apply KRel_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last)
    (fun _ ha => kWF_step ho (ho.mem ha) (ho.mem_subset ha) sm)

theorem kWF (ho : Ord h)
    (small : ∀ a, a ∈ h → WFOn (KW h a) (KRel h a) →
      ∀ D, D ∈ KW h a → app (kRank h a) D ∈ h) :
    WFOn (KW h h) (KRel h h) :=
  kWF_step ho ho (fun _ hx => hx) small (kWF_lower ho small)

/-! ## Comparing an ultrafilter with its image -/

/-- On a large set of moved points, the derived ultrafilters represent D
as a sum over its image. -/
theorem movedSet_KRel (ho : Ord h) (laws : MoveLaws p h D)
    (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (hm : movedSet p h ∈ app p D) : KRel h h D (app p D) := by
  obtain ⟨hfix, _, _, himage, htrace, hcap, hd⟩ := laws
  have u := ultra_of_mem_KW hpD
  let w := graph h (fun x => trace p x x)
  have hw : ∀ x, x ∈ h → app w x = trace p x x :=
    fun _ hx => app_graph (by (repeat intro); apply trace_df; apply DT.par; assumption; assumption) hx
  have hv : kValid h h w ∈ app p D := by
    refine u.mono hm ?_ (kValid_sub _ _ _)
    intro x hx
    obtain ⟨hxh, hmoved⟩ := mem_movedSet.mp hx
    rw [mem_kValid, hw x hxh]
    exact ⟨hxh, trace_mem_KW (htrace x hxh) hmoved (fun _ => hfix)⟩
  refine ⟨w, hv, ?_⟩
  apply (ultra_of_mem_KW hD).ext_iff (kSum_ultra ho u hv)
  intro A hA
  have he : kPull h w A ∈ app p D ↔ app p A ∈ app p D := by
    refine u.iff_of_agree hm (kPull_sub _ _ _) (himage A hA) ?_
    intro x hx
    obtain ⟨hxh, hmoved⟩ := mem_movedSet.mp hx
    rw [mem_kPull, hw x hxh, mem_trace, hcap A hA x hxh, mem_cap]
    exact ⟨fun z => z.2.2.1, fun z => ⟨hxh, cap_right _ _, z, hmoved⟩⟩
  rw [mem_kSum, he, hd A hA]
  exact ⟨fun h => ⟨hA, h⟩, And.right⟩

/-- An ultrafilter whose image differs from it must concentrate, in its
image, on the moved points. -/
theorem movedSet_mem_of_ne (laws : MoveLaws p h D)
    (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (hne : app p D ≠ D) : movedSet p h ∈ app p D := by
  obtain ⟨_, hmono, hpoint, himage, _, _, hd⟩ := laws
  have u := ultra_of_mem_KW hpD
  apply Classical.byContradiction
  intro hn
  have hz := (u.diff_iff (movedSet_sub p h)).mpr hn
  apply hne
  apply u.ext_iff (ultra_of_mem_KW hD)
  intro A hA
  refine Iff.trans ?_ (hd A hA).symm
  refine u.iff_of_agree hz hA (himage A hA) ?_
  intro x hx
  obtain ⟨hxh, hnot⟩ := mem_diff.mp hx
  have heq := (hmono x hxh).resolve_right (fun hlt => hnot (mem_movedSet.mpr ⟨hxh,hlt⟩))
  have hh := hpoint A hA x hxh
  rw [← heq] at hh
  exact hh

theorem moved_KRel (ho : Ord h) (laws : MoveLaws p h D)
    (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (hne : app p D ≠ D) : KRel h h D (app p D) :=
  movedSet_KRel ho laws hD hpD (movedSet_mem_of_ne laws hD hpD hne)

/-! ## Consequences used by the main argument -/

/-- The no-surjection hypothesis at double power sets yields all lower
rank bounds needed in the induction. -/
theorem KSmall.of_no_surj (ho : Ord h)
    (hno : ∀ a, a ∈ h → ∀ s : V, s ⊆ pow (pow a) → ∀ g : V, IsFun g s h →
      ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y) : KSmall h := by
  intro a ha wf D hD
  exact wf.rank_bound (KRel_def h a) ho
    (fun s hs => hno a ha s (fun x hx => KW_sub h a x (hs x hx))) hD

theorem kRank_isFun {L : V} (wf : WFOn (KW h h) (KRel h h)) (ol : Ord L)
    (hno : ∀ s : V, s ⊆ pow (pow h) → ∀ g : V, IsFun g s L →
      ¬ ∀ y, y ∈ L → ∃ x, x ∈ s ∧ app g x = y) :
    IsFun (kRank h h) (KW h h) L :=
  wf.isFun_rank_bound (KRel_def h h) ol
    (fun s hs => hno s (fun x hx => KW_sub h h x (hs x hx)))

theorem kRank_lt (wf : WFOn (KW h a) (KRel h a))
    (hD : D ∈ KW h a) (hE : E ∈ KW h a) (hr : KRel h a D E) :
    app (kRank h a) D ∈ app (kRank h a) E :=
  wf.rank_lt (KRel_def h a) hD hE hr

theorem fixed_of_rank_eq (ho : Ord h) (wf : WFOn (KW h h) (KRel h h))
    (laws : MoveLaws p h D) (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (he : app (kRank h h) (app p D) = app (kRank h h) D) : app p D = D := by
  apply Classical.byContradiction
  intro hn
  have hr := kRank_lt wf hD hpD (moved_KRel ho laws hD hpD hn)
  rw [he] at hr
  exact mem_not_self _ hr

/-- The comparison also rules out a large set of moved points for a
fixed D. This gives the fixed-point conclusion without diagonal recursion. -/
theorem large_of_fixed (ho : Ord h) (wf : WFOn (KW h h) (KRel h h))
    (laws : MoveLaws p h D) (hD : D ∈ KW h h) (hf : app p D = D)
    (ha : A ⊆ h) (hs : ∀ x, x ∈ h → app p x = x → x ∈ A) : A ∈ D := by
  have u := ultra_of_mem_KW hD
  have hm : movedSet p h ∉ D := by
    intro hM
    have hpD : app p D ∈ KW h h := hf.symm ▸ hD
    have hb : movedSet p h ∈ app p D := by rw [hf]; exact hM
    have hr := movedSet_KRel ho laws hD hpD hb
    rw [hf] at hr
    exact mem_not_self _ (kRank_lt wf hD hD hr)
  refine u.mono ((u.diff_iff (movedSet_sub p h)).mpr hm) ?_ ha
  intro x hx
  obtain ⟨hxh, hnot⟩ := mem_diff.mp hx
  have he := (laws.2.1 x hxh).resolve_right
    (fun hlt => hnot (mem_movedSet.mpr ⟨hxh, hlt⟩))
  exact hs x hxh he.symm

end
end Bk

/- Arena -/
/-!
# A bounded domain for the finite tests
For an ordinal θ, the domain includes all smaller ordinals, their
ultrafilters, the relevant graphs, and countable lists of ultrafilters.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ a b c x y f s : V}

def base (θ : V) := bin θ (omega V)
def shelf (θ : V) := pow (pow (base θ))
def arena (θ : V) := pow (pow (pow (shelf θ)))

theorem pow_mono (h : a ⊆ b) : pow a ⊆ pow b :=
  fun _ z => mem_pow.mpr fun _ k => h _ (mem_pow.mp z _ k)

theorem TransSet.pow_trans (ha : TransSet a) : TransSet (pow a) := by
  intro x hx y hy
  exact mem_pow.mpr (ha _ (mem_pow.mp hx _ hy))

theorem TransSet.raise (ha : TransSet a) : a ⊆ pow a :=
  fun _ hx => mem_pow.mpr (ha _ hx)

theorem trans_base (ho : Ord θ) : TransSet (base θ) := by
  intro x hx y hy
  apply mem_bin.mpr
  rcases mem_bin.mp hx with m|m
  · exact .inl (ho.mem_trans m hy)
  · exact .inr (ord_omega.mem_trans m hy)

theorem trans_shelf (ho : Ord θ) : TransSet (shelf θ) :=
  (trans_base ho).pow_trans.pow_trans

theorem trans_arena (ho : Ord θ) : TransSet (arena θ) :=
  (trans_shelf ho).pow_trans.pow_trans.pow_trans

theorem arena_shelf (ho : Ord θ) : shelf θ ⊆ arena θ :=
  fun x hx => (trans_shelf ho).pow_trans.pow_trans.raise x
    ((trans_shelf ho).pow_trans.raise x ((trans_shelf ho).raise x hx))

theorem shelf_base (ho : Ord θ) : base θ ⊆ shelf θ :=
  fun x hx => (trans_base ho).pow_trans.raise x ((trans_base ho).raise x hx)

theorem arena_ord (ho : Ord θ) (hx : x ∈ θ) : x ∈ arena θ :=
  arena_shelf ho _ (shelf_base ho _ (mem_bin.mpr (.inl hx)))

theorem shelf_ord (ho : Ord θ) (ha : a ⊆ θ) : a ⊆ shelf θ :=
  fun _ hx => shelf_base ho _ (mem_bin.mpr (.inl (ha _ hx)))

theorem arena_sub (ho : Ord θ) (ha : a ⊆ θ) : a ∈ arena θ := by
  have h : a ∈ pow (base θ) := mem_pow.mpr fun x hx => mem_bin.mpr (.inl (ha _ hx))
  exact arena_shelf ho _ ((trans_base ho).pow_trans.raise _ h)

theorem pow2_shelf (ha : a ⊆ θ) : pow (pow a) ⊆ shelf θ :=
  pow_mono (pow_mono (fun _ hx => mem_bin.mpr (.inl (ha _ hx))))

theorem sub_shelf_arena (ho : Ord θ) (ha : a ⊆ shelf θ) : a ∈ arena θ :=
  (trans_shelf ho).pow_trans.pow_trans.raise _ ((trans_shelf ho).pow_trans.raise _
    (mem_pow.mpr ha))

theorem small_graph (ha : a ⊆ shelf θ) (hb : b ⊆ shelf θ) (hf : IsFun f a b) :
    f ∈ arena θ := by
  apply mem_pow.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hf.mem.mp hz
  exact op_mem_pow (ha _ hx) (hb _ (hf.app hx))

theorem arena_graph (ho : Ord θ) (ha : a ⊆ θ) (hb : b ⊆ θ) (hf : IsFun f a b) :
    f ∈ arena θ :=
  small_graph (shelf_ord ho ha) (shelf_ord ho hb) hf

theorem arena_countable (ho : Ord θ) (ha : a ⊆ θ)
    (hs : IsFun s (omega V) (pow (pow a))) : s ∈ arena θ :=
  small_graph (fun _ hx => shelf_base ho _ (mem_bin.mpr (.inr hx))) (pow2_shelf ha) hs

theorem arena_ultra (ho : Ord θ) (ha : a ⊆ θ) (hx : x ∈ KW a a) :
    x ∈ arena θ :=
  arena_shelf ho _ (pow2_shelf ha _ (KW_sub a a _ hx))

theorem arena_num (ho : Ord θ) (hx : x ∈ omega V) : x ∈ arena θ :=
  arena_shelf ho _ (shelf_base ho _ (mem_bin.mpr (.inr hx)))

theorem arena_sub_ord (ho : Ord θ) (ha : a ∈ θ) (hx : x ⊆ a) : x ∈ arena θ :=
  arena_sub ho (fun _ h => ho.mem_trans ha (hx _ h))

end
end Bk

/- Action -/
/-!
# Transport on a fixed set of arguments

The maps have set-sized graphs. An agreement hypothesis allows the second
map to be a restriction of the first one to the indicated domain.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ j p x y a b f g k D : V}

def ListAt (k s : V) : Prop := IsFun s (omega V) (pow (pow k))
theorem ListAt_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DP Γ (fun i => ListAt (u i) (v i)) := by unfold ListAt; apply IsFun_df; assumption; apply DT.par; apply pow_df; apply pow_df; assumption

def Agree (θ j p : V) := ∀ x, x ∈ arena θ → app p x = app j x
theorem agree_refl (θ j : V) : Agree θ j j := fun _ _ => rfl

/-- These consequences of finitely many parameter requests will be used
for both the upper and lower embeddings. They are proved below. -/
structure Action (θ j : V) : Prop where
  ord : ∀ x, x ∈ θ → app j x ∈ θ
  num : ∀ x, x ∈ omega V → app j x = x
  closed : ∀ x, x ∈ arena θ → app j x ∈ arena θ
  mem : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ → (x ∈ y ↔ app j x ∈ app j y)
  sub : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ → (x ⊆ y ↔ app j x ⊆ app j y)
  cut : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ →
    app j (cap x y) = cap (app j x) (app j y)
  remove : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ →
    app j (diff x y) = diff (app j x) (app j y)
  eval : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ →
    app j (app x y) = app (app j x) (app j y)
  maps : ∀ f, f ∈ arena θ → ∀ a, a ∈ arena θ → ∀ b, b ∈ arena θ →
    (IsFun f a b ↔ IsFun (app j f) (app j a) (app j b))
  compare : ∀ a, a ∈ arena θ → ∀ f, f ∈ arena θ → ∀ g, g ∈ arena θ →
    app j (less a f g) = less (app j a) (app j f) (app j g)
  kw : ∀ k, k ∈ θ → ∀ D, D ∈ arena θ →
    (D ∈ KW k k ↔ app j D ∈ KW (app j k) (app j k))
  kr : ∀ k, k ∈ θ → ∀ D, D ∈ arena θ →
    app j (app (kRank k k) D) = app (kRank (app j k) (app j k)) (app j D)
  lists : ∀ k, k ∈ θ → ∀ s, s ∈ arena θ →
    (ListAt k s ↔ ListAt (app j k) (app j s))

theorem control_num (V : Type) [ZF V] :
    Control (fun j => ∀ x, x ∈ omega V → app j x = x) :=
  ((control_fixed ∅).and (control_op1 (omega V) succ defSucc)).imply
    fun _ h => omega_fixed (by (repeat intro); apply app_df; apply DT.par; assumption) h.1 h.2

theorem control_action (θ : V) : Control (Action θ) := by
  let U := arena θ
  have c₁ := ((control_closed θ).and (control_num V)).and (control_closed U)
  have c₂ := (control_mem U).and (control_pred2 U U (fun x y => x ⊆ y) (by (repeat intro); apply DT.sub; assumption; assumption))
  have c₃ := ((control_op2 U U cap (by (repeat intro); apply cap_df; assumption; assumption)).and
    (control_op2 U U diff (by (repeat intro); apply diff_df; assumption; assumption))).and (control_op2 U U app (by (repeat intro); apply app_df; assumption; assumption))
  have c₄ := (control_pred3 U U U IsFun (by (repeat intro); apply IsFun_df; assumption; assumption; assumption)).and
    (control_op3 U U U less (by (repeat intro); apply less_df; assumption; assumption; assumption))
  have c₅ := ((control_pred2 θ U (fun k D => D ∈ KW k k) (by (repeat intro); apply DP.mem; assumption; apply KW_df; assumption; assumption)).and
    (control_op2 θ U (fun k D => app (kRank k k) D) (by (repeat intro); apply app_df; apply kRank_df; assumption; assumption; assumption))).and
    (control_pred2 θ U ListAt (by (repeat intro); apply ListAt_df; assumption; assumption))
  refine (((c₁.and c₂).and (c₃.and c₄)).and c₅).imply ?_
  rintro j ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩,⟨⟨h₆,h₇⟩,h₈⟩,h₉,h₁₀⟩,⟨h₁₁,h₁₂⟩,h₁₃⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩

theorem Action.increasing (s : Action θ j) (ho : Ord θ) (hx : x ∈ θ) :
    x = app j x ∨ x ∈ app j x := by
  have all := ho.induction (fun a => a ⊆ app j a) (by (repeat intro); apply DT.sub; assumption; apply app_df; apply DT.par; assumption) (by
    intro a ha ih b hb
    have hbθ := ho.mem_trans ha hb
    have hi := (s.mem _ (arena_ord ho hbθ) _ (arena_ord ho ha)).mp hb
    exact (ho.mem (s.ord a ha)).subset_mem (ho.mem hbθ) hi (ih b hb))
  exact ((ho.mem hx).subset_iff (ho.mem (s.ord x hx))).mp (all _ hx) |>.symm

theorem Action.traceLaws (s : Action θ j) (ho : Ord θ) (r : Agree θ j p)
    (hk : k ∈ θ) (ha : a ∈ θ) : TraceLaws p k a := by
  have ak := arena_ord ho hk
  have aa := arena_ord ho ha
  have af : ∀ f, IsFun f a k → f ∈ arena θ :=
    fun _ hf => arena_graph ho (ho.mem_subset ha) (ho.mem_subset hk) hf
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [r _ ak]
    exact ho.mem (s.ord k hk)
  · intro A B hA hB
    have aA := arena_sub_ord ho ha hA
    have aB := arena_sub_ord ho ha hB
    have au : cap A B ∈ arena θ :=
      arena_sub_ord ho ha (fun _ hu => hA _ (mem_cap.mp hu).1)
    rw [r _ au,r _ aA,r _ aB]
    exact s.cut A aA B aB
  · intro A hA
    have aA := arena_sub_ord ho ha hA
    have au : diff a A ∈ arena θ :=
      arena_sub_ord ho ha (fun _ hu => (mem_diff.mp hu).1)
    rw [r _ au,r _ aa,r _ aA]
    exact s.remove a aa A aA
  · intro f hf
    rw [r _ (af f hf),r _ aa,r _ ak]
    exact (s.maps f (af f hf) _ aa _ ak).mp hf
  · intro f g hf hg
    have al : less a f g ∈ arena θ :=
      arena_sub_ord ho ha (fun _ hu => (mem_less.mp hu).1)
    rw [r _ al,r _ aa,r _ (af _ hf),r _ (af _ hg)]
    exact s.compare _ aa _ (af _ hf) _ (af _ hg)

theorem Action.moveLaws (s : Action θ j) (ho : Ord θ) (r : Agree θ j p)
    (hk : k ∈ θ) (hfix : app p k = k) (hD : D ∈ KW k k) : MoveLaws p k D := by
  have ak := arena_ord ho hk
  have jk := (r k ak).symm.trans hfix
  refine ⟨hfix,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have m := ho.mem_trans hk hx
    rw [r _ (arena_ord ho m)]
    exact s.increasing ho m
  · intro A hA y hy
    have aA := arena_sub_ord ho hk hA
    have ay := arena_ord ho (ho.mem_trans hk hy)
    rw [r _ ay,r _ aA]
    exact s.mem _ ay _ aA
  · intro A hA
    have aA := arena_sub_ord ho hk hA
    rw [r _ aA]
    have u := (s.sub _ aA _ ak).mp hA
    rw [jk] at u
    exact u
  · exact fun x hx => s.traceLaws ho r hk (ho.mem_trans hk hx)
  · intro A hA x hx
    exact (s.traceLaws ho r hk hk).2.1 A x hA ((ho.mem hk).mem_subset hx)
  · intro A hA
    have aA := arena_sub_ord ho hk hA
    have aD := arena_ultra ho (ho.mem_subset hk) hD
    rw [r _ aA,r _ aD]
    exact s.mem _ aA _ aD

/-- Tests to be met by a map on ordinals which fixes k. The rank
condition has a guard. No bound on ranks at arbitrary levels is assumed. -/
def Tests (θ k p : V) : Prop :=
  (∀ D, D ∈ KW k k →
    MoveLaws p k D ∧ app p D ∈ KW k k ∧
    (app (kRank k k) D ∈ θ →
      app p (app (kRank k k) D) = app (kRank k k) (app p D))) ∧
  (∀ s, ListAt k s →
    (∀ n, n ∈ omega V → app p (app s n) = app s n) → app p s = s)

theorem Tests_df {Γ : Ctx V} {u v w : Γ.I → V}
    (hu : DT Γ u) (hv : DT Γ v) (hw : DT Γ w) :
    DP Γ (fun i => Tests (u i) (v i) (w i)) := by
  unfold Tests
  apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply KW_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply MoveLaws_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply KW_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DP.mem; apply app_df; apply kRank_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; apply kRank_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; apply kRank_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.all; apply DP.imp; apply ListAt_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.imp; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply DT.par; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.last

theorem Action.tests (s : Action θ j) (ho : Ord θ) (r : Agree θ j p)
    (hk : k ∈ θ) (hfix : app p k = k) : Tests θ k p := by
  have ak := arena_ord ho hk
  have jk := (r k ak).symm.trans hfix
  constructor
  · intro D hD
    have aD := arena_ultra ho (ho.mem_subset hk) hD
    refine ⟨s.moveLaws ho r hk hfix hD,?_,?_⟩
    · have i := (s.kw k hk D aD).mp hD
      rw [jk,←r D aD] at i
      exact i
    · intro hb
      rw [r _ (arena_ord ho hb),r D aD,s.kr _ hk _ aD,jk]
  · intro σ hσ hall
    have aσ := arena_countable ho (ho.mem_subset hk) hσ
    have hi := (s.lists k hk σ aσ).mp hσ
    rw [jk] at hi
    rw [r _ aσ]
    apply IsFun.ext hi hσ
    intro n hn
    have an := arena_num ho hn
    have ad := arena_shelf ho _ (pow2_shelf (ho.mem_subset hk) _ (IsFun.app hσ hn))
    have he := s.eval σ aσ n an
    rw [s.num n hn,← r _ ad,hall n hn] at he
    exact he.symm

theorem Tests.reject_moved (t : Tests θ k p) (ok : Ord k)
    (wf : WFOn (KW k k) (KRel k k)) (hD : D ∈ KW k k)
    (hfix : app p D = D) : movedSet p k ∉ D := by
  intro h
  have hi : movedSet p k ∈ app p D := by rw [hfix]; exact h
  have laws := t.1 D hD
  have m := movedSet_KRel ok laws.1 hD laws.2.1 hi
  rw [hfix] at m
  exact mem_not_self _ (kRank_lt wf hD hD m)

theorem Tests.fixed (t : Tests θ k p) (ok : Ord k)
    (wf : WFOn (KW k k) (KRel k k)) (hD : D ∈ KW k k)
    (hb : app (kRank k k) D ∈ θ)
    (hfix : app p (app (kRank k k) D) = app (kRank k k) D) :
    app p D = D := by
  obtain ⟨laws,i,pr⟩ := t.1 D hD
  exact fixed_of_rank_eq ok wf laws hD i ((pr hb).symm.trans hfix)

end
end Bk

/- Thin -/
/-! We need just the absence of partial surjections from double power
sets below a critical point. This holds in any of the models in use. -/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def Onto (g s h : V) : Prop :=
  IsFun g s h ∧ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y

def Thin (h : V) : Prop :=
  ∀ a, a ∈ h → ∀ s, s ⊆ pow (pow a) → ∀ g, ¬ Onto g s h

theorem Onto_df {Γ : Ctx V} {g s h : Γ.I → V} (dg : DT Γ g)
    (ds : DT Γ s) (dh : DT Γ h) : DP Γ (fun i => Onto (g i) (s i) (h i)) := by
  unfold Onto
  apply DP.and; apply IsFun_df; assumption; assumption; assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last
theorem Thin_df {Γ : Ctx V} {h : Γ.I → V} (dh : DT Γ h) :
    DP Γ (fun i => Thin (h i)) := by unfold Thin; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DT.sub; apply DT.last; apply pow_df; apply pow_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DP.all; apply DP.neg; apply Onto_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption

variable {θ e h L a b D : V}

theorem Thin.no_surj (th : Thin h) (ha : a ∈ h) {s : V} (hs : s ⊆ pow (pow a))
    (g : V) (hg : IsFun g s h) :
    ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y :=
  fun hc => th a ha s hs g ⟨hg,hc⟩

theorem Thin.kwf (th : Thin h) (oh : Ord h) : WFOn (KW h h) (KRel h h) :=
  kWF oh (KSmall.of_no_surj oh (fun _ ha _ hs => th.no_surj ha hs))

theorem Thin.bound (th : Thin h) (oh : Ord h) (tl : Thin L) (ol : Ord L)
    (hl : h ∈ L) : IsFun (kRank h h) (KW h h) L :=
  kRank_isFun (th.kwf oh) ol (fun _ hs => tl.no_surj hl hs)

structure ThinAction (θ e : V) : Prop extends Action θ e where
  pow1 : ∀ x, x ∈ θ → app e (pow x) = pow (app e x)
  pow2 : ∀ x, x ∈ θ → app e (pow (pow x)) = pow (pow (app e x))
  surj : ∀ g, g ∈ arena θ → ∀ s, s ∈ arena θ → ∀ k, k ∈ θ →
    (Onto g s k ↔ Onto (app e g) (app e s) (app e k))
  thin : ∀ k, k ∈ θ → (Thin k ↔ Thin (app e k))

theorem control_thinAction (θ : V) : Control (ThinAction θ) := by
  have c := ((control_action θ).and (control_op1 θ pow (by (repeat intro); apply pow_df; assumption))).and (control_op1 θ (fun x => pow (pow x)) (by (repeat intro); apply pow_df; apply pow_df; assumption))
  have d := (control_pred3 (arena θ) (arena θ) θ Onto (by (repeat intro); apply Onto_df; assumption; assumption; assumption)).and
    (control_pred1 θ Thin (by (repeat intro); apply Thin_df; assumption))
  exact (c.and d).imply fun _ h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2.1,h.2.2⟩

theorem Action.fixes_subset (act : Action θ e)
    (ha : a ∈ arena θ) (hb : b ∈ arena θ) (ha' : a ⊆ arena θ)
    (hba : b ⊆ a) (ea : app e a = a) (each : ∀ x, x ∈ a → app e x = x) :
    app e b = b := by
  have ib := (act.sub _ hb _ ha).mp hba
  rw [ea] at ib
  apply ext
  intro x
  by_cases hx : x ∈ a
  · have u := act.mem x (ha' _ hx) b hb
    rw [each _ hx] at u
    exact u.symm
  · exact ⟨fun z => (hx (ib _ z)).elim,fun z => (hx (hba _ z)).elim⟩

theorem ThinAction.fixes_pow2 (act : ThinAction θ e) (ot : Ord θ) (hc : h ∈ θ)
    (cp : CriticalAt e h) (ha : a ∈ h) (hD : D ∈ pow (pow a)) :
    app e D = D := by
  have ma := ot.mem_trans hc ha
  have ma' := ot.mem_subset ma
  have aD := arena_shelf ot _ (pow2_shelf ma' _ hD)
  have ap : pow a ∈ arena θ :=
    arena_shelf ot _ (pow2_shelf ma' _ (mem_pow.mpr (fun _ h => h)))
  have ia : a ∈ arena θ := arena_ord ot ma
  have fix : ∀ x, x ∈ a → app e x = x := fun x hx => cp.2.2 x (cp.1.mem_trans ha hx)
  have q : ∀ A, A ∈ pow a → app e A = A := fun _ hA =>
    act.fixes_subset ia (arena_sub_ord ot ma (mem_pow.mp hA)) ((trans_arena ot) _ ia)
      (mem_pow.mp hA) (cp.2.2 a ha) fix
  have pa := act.pow1 _ ma
  rw [cp.2.2 a ha] at pa
  exact act.fixes_subset ap aD ((trans_arena ot) _ ap) (mem_pow.mp hD) pa q

theorem ThinAction.bounds (act : ThinAction θ e) (ot : Ord θ)
    (hc : h ∈ θ) (cp : CriticalAt e h) : h ∈ app e h ∧ Thin h ∧ Thin (app e h) := by
  have step := (act.increasing ot hc).resolve_left (Ne.symm cp.2.1)
  suffices z : Thin h from ⟨step,z,(act.thin _ hc).mp z⟩
  intro a ha s hs g hg
  have ma := ot.mem_trans hc ha
  have sub := pow2_shelf (ot.mem_subset ma)
  have ssub : s ⊆ shelf θ := fun _ h => sub _ (hs _ h)
  have sa := sub_shelf_arena ot ssub
  have da := sub_shelf_arena ot sub
  have ga := small_graph ssub (shelf_ord ot (ot.mem_subset hc)) hg.1
  have s' := (act.sub s sa _ da).mp hs
  rw [act.pow2 _ ma,cp.2.2 _ ha] at s'
  have hi := (act.surj g ga s sa h hc).mp hg
  obtain ⟨D,hD,eq⟩ := hi.2 h step
  have uh := s' _ hD
  have mt := arena_shelf ot _ (sub _ uh)
  have ed := act.fixes_pow2 ot hc cp ha uh
  have ds : D ∈ s := (act.mem D mt s sa).mpr (by rw [ed]; exact hD)
  have val := hg.1.app ds
  have eq' := act.eval g ga D mt
  rw [ed,cp.2.2 _ val,eq] at eq'
  exact mem_not_self h (eq' ▸ val)

end
end Bk

/- Candidates -/
/-!
# Finite tests replacing a satisfaction predicate

For each h, G(h)(s) records the least ordinal moved by an admissible map
passing the list s, if there is one. At h we demand respect only for the
previous rows of G. The resulting recursion is on a set of ordinals in
the given model. This avoids coding the model's satisfaction relation.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def Pass (h s t : V) : Prop :=
  ∀ n, n ∈ omega V → movedSet t h ∉ app s n

def Respects (θ G k t : V) : Prop :=
  ∀ s, s ∈ arena θ → app t s = s → app (app G k) s ∈ k →
    app t (app (app G k) s) = app (app G k) s

def Good (θ G h t : V) : Prop :=
  (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) ∧
  (∀ k, k ∈ h → app t k = k → Tests θ k t ∧ Respects θ G k t)

def witnesses (θ G h s : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (arena θ) (arena θ) ∧
    Good θ G h t ∧ Pass h s t ∧ app t x ≠ x)

def first (a : V) : V := desc (fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y)

def makeRow (θ h G : V) : V :=
  graph (arena θ) (fun s => first (witnesses θ G h s))

def record (θ : V) : V := recGraph θ (fun x y => x ∈ y) (makeRow θ)

section Formulas
variable {Γ : Ctx V} {a h s t G : Γ.I → V}
theorem Pass_df (dh : DT Γ h) (ds : DT Γ s) (dt : DT Γ t) :
    DP Γ (fun i => Pass (h i) (s i) (t i)) := by
  unfold Pass
  apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply DT.par; apply DP.neg; apply DP.mem; apply movedSet_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem base_df (da : DT Γ a) : DT Γ (fun i => base (a i)) := by
  unfold base
  apply bin_df; assumption; apply DT.par
theorem shelf_df (da : DT Γ a) : DT Γ (fun i => shelf (a i)) := by
  unfold shelf
  apply pow_df; apply pow_df; apply base_df; assumption
theorem arena_df (da : DT Γ a) : DT Γ (fun i => arena (a i)) := by
  unfold arena
  apply pow_df; apply pow_df; apply pow_df; apply shelf_df; assumption

theorem Respects_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => Respects (a i) (G i) (h i) (t i)) := by
  unfold Respects
  apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply arena_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.last; apply DP.imp; apply DP.mem; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem Good_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => Good (a i) (G i) (h i) (t i)) := by
  unfold Good
  apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.or; apply DP.eq; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.mem; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.last; apply DP.and; apply Tests_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply Respects_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

theorem witnesses_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (ds : DT Γ s) :
    DT Γ (fun i => witnesses (a i) (G i) (h i) (s i)) := by
  unfold witnesses
  apply sep_df; assumption; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply funcs_df; apply arena_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply arena_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply Good_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply Pass_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.ne; apply app_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last

theorem first_df (da : DT Γ a) : DT Γ (fun i => first (a i)) := by
  unfold first
  apply desc_df; apply DP.and; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.sub; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

theorem makeRow_df (da : DT Γ a) (dh : DT Γ h) (dG : DT Γ G) :
    DT Γ (fun i => makeRow (a i) (h i) (G i)) := by
  unfold makeRow
  apply graph_df; apply arena_df; assumption; apply first_df; apply witnesses_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
end Formulas

variable {θ G H h k s t x y a : V}

theorem mem_witnesses : x ∈ witnesses θ G h s ↔ x ∈ h ∧
    ∃ t, t ∈ funcs (arena θ) (arena θ) ∧ Good θ G h t ∧ Pass h s t ∧ app t x ≠ x :=
  mem_sep (by (repeat intro); apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.and; apply Good_df; apply DT.par; apply DT.par; apply DT.par; apply DT.last; apply DP.and; apply Pass_df; apply DT.par; apply DT.par; apply DT.last; apply DT.ne; apply app_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption)

theorem first_mem (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) : first a ∈ a := by
  obtain ⟨z,hz,hmin⟩ := oh.minimal sub hn
  have eq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz,hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u,hmin w hw.1 u⟩
  rw [eq]
  exact hz

theorem app_eq_on {u v y : V} (he : ∀ z, op y z ∈ u ↔ op y z ∈ v) :
    app u y = app v y := by
  unfold app
  exact congrArg desc (funext fun z => propext (he z))

theorem Good.agree (he : ∀ k, k ∈ h → app G k = app H k)
    (hg : Good θ G h t) : Good θ H h t := by
  refine ⟨hg.1,?_⟩
  intro k hk e
  have r := hg.2 k hk e
  refine ⟨r.1,?_⟩
  unfold Respects
  rw [←he _ hk]
  exact r.2

theorem makeRow_local (ot : Ord θ) : PredLocal θ (fun x y => x ∈ y) (makeRow θ) := by
  intro h hh u v he
  have r : ∀ k, k ∈ h → app u k = app v k :=
    fun k hk => app_eq_on (he k (ot.mem_trans hh hk) hk)
  have eq : ∀ s, witnesses θ u h s = witnesses θ v h s := by
    intro s
    apply ext
    intro x
    rw [mem_witnesses,mem_witnesses]
    constructor
    · rintro ⟨hx,t,ht,g,p,m⟩
      exact ⟨hx,t,ht,Good.agree r g,p,m⟩
    · rintro ⟨hx,t,ht,g,p,m⟩
      exact ⟨hx,t,ht,Good.agree (fun k hk => (r k hk).symm) g,p,m⟩
  exact congrArg (graph (arena θ)) (funext fun s => congrArg first (eq s))

theorem record_spec (ot : Ord θ) (hh : h ∈ θ) (hs : s ∈ arena θ) :
    app (app (record θ) h) s = first (witnesses θ (record θ) h s) := by
  have he : app (record θ) h = makeRow θ h (record θ) :=
    (mem_wfOn θ).rec_eq (by (repeat intro); apply DP.mem; assumption; assumption) (by (repeat intro); apply makeRow_df; apply DT.par; assumption; assumption) (makeRow_local ot) hh
  rw [he,makeRow,app_graph (by (repeat intro); apply first_df; apply witnesses_df; apply DT.par; apply DT.par; apply DT.par; assumption) hs]

theorem record_witness (ot : Ord θ) (hh : h ∈ θ) (hs : s ∈ arena θ)
    (hn : witnesses θ (record θ) h s ≠ ∅) :
    app (app (record θ) h) s ∈ witnesses θ (record θ) h s := by
  rw [record_spec ot hh hs]
  exact first_mem (ot.mem hh) (fun _ hx => (mem_witnesses.mp hx).1) hn

end
end Bk

/- Lower -/
/-!
# The lower response

A proto-Berkeley ordinal yields an admissible map passing any prescribed
list of locally well-founded ultrafilters at a larger height h. The request
is a single ordinary parameter.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ G δ j h t c s : V}

structure LowerMap (θ G j : V) : Prop extends Action θ j where
  previous : ∀ k, k ∈ θ → ∀ a, a ∈ arena θ →
    app j (app (app G k) a) = app (app G (app j k)) (app j a)

theorem control_lower (θ G : V) : Control (LowerMap θ G) :=
  ((control_action θ).and
    (control_op2 θ (arena θ) (fun k a => app (app G k) a) (by (repeat intro); apply app_df; apply app_df; apply DT.par; assumption; assumption))).imply
    fun _ z => ⟨z.1,z.2⟩

theorem LowerMap.good (m : LowerMap θ G j) (ot : Ord θ) (hh : h ∈ θ)
    (fix : app j h = h) (r : Agree θ j t) : Good θ G h t := by
  constructor
  · intro x hx
    have hx' := ot.mem_trans hh hx
    have ax := arena_ord ot hx'
    have step := (m.mem x ax h (arena_ord ot hh)).mp hx
    rw [fix] at step
    rw [r x ax]
    exact ⟨step,m.increasing ot hx'⟩
  · intro k hk ek
    have mk := ot.mem_trans hh hk
    refine ⟨m.tests ot r mk ek,?_⟩
    intro a ha ea iv
    have jk := (r k (arena_ord ot mk)).symm.trans ek
    have ja := (r a ha).symm.trans ea
    have av := arena_ord ot (ot.mem_trans mk iv)
    rw [r _ av,m.previous k mk a ha,jk,ja]

theorem LowerMap.passing (m : LowerMap θ G j) (ot : Ord θ) (hh : h ∈ θ)
    (fix : app j h = h) (r : Agree θ j t) (wf : WFOn (KW h h) (KRel h h))
    (ls : ListAt h s) (each : ∀ n, n ∈ omega V → app s n ∈ KW h h)
    (fs : app j s = s) : Pass h s t := by
  have hs := arena_countable ot (ot.mem_subset hh) ls
  have st := m.tests ot r hh ((r h (arena_ord ot hh)).trans fix)
  intro n hn
  apply st.reject_moved (ot.mem hh) wf (each _ hn)
  have an := arena_num ot hn
  have ad := arena_ultra ot (ot.mem_subset hh) (each _ hn)
  rw [r _ ad,m.eval s hs n an,m.num n hn,fs]

theorem WeakProto.gives_move (pr : WeakProto δ) (ot : Ord θ)
    (hh : h ∈ θ) (dh : δ ⊆ h)
    (wf : WFOn (KW h h) (KRel h h))
    (ls : ListAt h s) (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) (G : V) :
    witnesses θ G h s ≠ ∅ := by
  have c := ((control_lower θ G).and (control_fixed h)).and (control_fixed s)
  obtain ⟨q,x,hq,hx,_,⟨m,eqh⟩,eqs⟩ := pr.2.obtain_control c
  let f := graph (arena θ) (app q)
  have d : T₁ (app q) := by (repeat intro); apply app_df; apply DT.par; assumption
  have r : Agree θ q f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena θ) (arena θ) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have live := m.good ot hh eqh r
  have pass := m.passing ot hh eqh r wf ls each eqs
  have hxh := dh _ hx
  have moved : app f x ≠ x := by
    rw [r _ (arena_ord ot (ot.mem_trans hh hxh))]
    exact hq.2.1
  exact neEmpty_of_mem (mem_witnesses.mpr ⟨hxh,f,ht,live,pass,moved⟩)

end
end Bk

/- Upper -/
/-!
# The upper map and the countable list

The upper map is chosen before any of the derived ultrafilters.
Only operations on bounded sets are in its parameter request.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ G e h t n s b : V}

structure UpperMap (θ G e : V) : Prop extends ThinAction θ e where
  lift : ∀ a, a ∈ θ → ∀ t, t ∈ funcs (arena θ) (arena θ) →
    (Good θ G a t ↔ Good θ G (app e a) (app e t))
  moves : ∀ t, t ∈ funcs (arena θ) (arena θ) → ∀ a, a ∈ θ →
    app e (movedSet t a) = movedSet (app e t) (app e a)
  evalMap : ∀ t, t ∈ funcs (arena θ) (arena θ) → ∀ x, x ∈ θ →
    app e (app t x) = app (app e t) (app e x)

theorem control_upper (θ G : V) : Control (UpperMap θ G) := by
  let S := funcs (arena θ) (arena θ)
  have h₁ := (control_thinAction θ).and (control_pred2 θ S (Good θ G) (by (repeat intro); apply Good_df; apply DT.par; apply DT.par; assumption; assumption))
  have h₂ := (control_op2 S θ movedSet (by (repeat intro); apply movedSet_df; assumption; assumption)).and
    (control_op2 S θ app (by (repeat intro); apply app_df; assumption; assumption))
  exact (h₁.and h₂).imply fun _ h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩

/-- b records the ordinal tests and s their associated ultrafilters.
The two sequences are sets in the model. -/
structure Series (e h b s : V) : Prop where
  firstSeed : app b ∅ = h
  inTarget : ∀ n, n ∈ omega V → app b n ∈ app e h
  next : ∀ n, n ∈ omega V → app b (succ n) = app (kRank h h) (app s n)
  list : ListAt h s
  each : ∀ n, n ∈ omega V → app s n ∈ KW h h
  derived : ∀ n, n ∈ omega V → app s n = trace e h (app b n)

theorem ThinAction.series (u : ThinAction θ e) (ot : Ord θ) (hh : h ∈ θ)
    (cp : CriticalAt e h) : ∃ b s, Series e h b s := by
  obtain ⟨step,th,tl⟩ := u.bounds ot hh cp
  have ol := ot.mem (u.ord _ hh)
  have kr := th.bound cp.1 tl ol step
  have law := u.traceLaws ot (agree_refl _ _) hh hh
  have tr : ∀ y, y ∈ app e h → trace e h y ∈ KW h h :=
    fun _ iy => trace_mem_KW law iy (fun bad => (mem_not_self _ bad).elim)
  let F := fun y => app (kRank h h) (trace e h y)
  have df : T₁ F := by unfold F; (repeat intro); apply app_df; apply DT.par; apply trace_df; apply DT.par; apply DT.par; assumption
  let b := omegaRec h F
  have bi : ∀ n, n ∈ omega V → app b n ∈ app e h :=
    omegaRec_closed df step (fun y iy => kr.app (tr y iy))
  let T := fun n => trace e h (app b n)
  have dt : T₁ T := by unfold T; (repeat intro); apply trace_df; apply DT.par; apply DT.par; apply app_df; apply DT.par; assumption
  let s := graph (omega V) T
  have se : ∀ n, n ∈ omega V → app s n = trace e h (app b n) :=
    fun _ hn => app_graph dt hn
  refine ⟨b,s,omegaRec_zero df,bi,?_,?_,?_,se⟩
  · intro n hn
    rw [se _ hn]
    exact omegaRec_succ df hn
  · exact isFun_graph dt fun n hn => KW_sub h h _ (tr _ (bi n hn))
  · intro n hn
    rw [se _ hn]
    exact tr _ (bi n hn)

theorem UpperMap.protects (u : UpperMap θ G e) (ot : Ord θ)
    (hh : h ∈ θ) (cp : CriticalAt e h)
    (w : Series e h b s) (ht : t ∈ funcs (arena θ) (arena θ))
    (g : Good θ G h t) (pass : Pass h s t) :
    app (app e t) h = h ∧ app (app e t) s = s := by
  have high := (u.lift h hh t ht).mp g
  have seeds : ∀ n, n ∈ omega V → app (app e t) (app b n) = app b n := by
    intro n hn
    have ib := w.inTarget n hn
    rcases (high.1 _ ib).2 with he|he
    · exact he.symm
    · apply False.elim
      apply pass n hn
      rw [w.derived n hn,mem_trace,u.moves _ ht _ hh]
      exact ⟨movedSet_sub t h,mem_movedSet.mpr ⟨ib,he⟩⟩
  have fix := seeds _ empty_mem_omega
  rw [w.firstSeed] at fix
  obtain ⟨step,th,_⟩ := u.bounds ot hh cp
  have tst := (high.2 h step fix).1
  refine ⟨fix,tst.2 s w.list ?_⟩
  intro n hn
  apply tst.fixed cp.1 (th.kwf cp.1) (w.each n hn)
  · rw [←w.next n hn]
    exact ot.mem_trans (u.ord _ hh) (w.inTarget _ (succ_mem_omega hn))
  · rw [←w.next n hn]
    exact seeds _ (succ_mem_omega hn)

theorem UpperMap.no_move (u : UpperMap θ (record θ) e) (ot : Ord θ)
    (hh : h ∈ θ) (cp : CriticalAt e h)
    (w : Series e h b s) : witnesses θ (record θ) h s = ∅ := by
  apply Classical.byContradiction
  intro hn
  have sa := arena_countable ot (ot.mem_subset hh) w.list
  have it := record_witness ot hh sa hn
  let x := app (app (record θ) h) s
  obtain ⟨xm,t,ht,g,pass,ne⟩ := mem_witnesses.mp it
  have high := (u.lift h hh t ht).mp g
  have step := (u.bounds ot hh cp).1
  obtain ⟨fix,eqs⟩ := u.protects ot hh cp w ht g pass
  have ex : app (app e t) x = x := (high.2 h step fix).2 s sa eqs xm
  have eq := u.evalMap t ht x (ot.mem_trans hh xm)
  rw [cp.2.2 _ (g.1 x xm).1,cp.2.2 _ xm,ex] at eq
  exact ne eq

end
end Bk

/- Escape -/
/-!
# An ordinal image cannot be predicted from a fixed small restriction

Consider an arbitrary definable operation F on two sets. For any alleged
proto-Berkeley ordinal δ we can defeat the prediction j(h) = F(h,j|δ) at
some thin ordinal h containing δ. The map can also satisfy any prescribed
test obtainable by control, uniformly for heights in a given ordinal.

There is no cofinality assumption. We bound the outputs for every code in
the set of all δ-to-δ functions, then diagonalize over a sequence of
length δ indexed by the ordinals moved by the response.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def aboveSet (A : V) : V := succ (un (sep A Ord))

theorem aboveSet_df {Γ : Ctx V} {a : Γ.I → V} (ha : DT Γ a) :
    DT Γ (fun i => aboveSet (a i)) := by
  unfold aboveSet
  apply succ_df; apply un_df; apply sep_df; assumption; apply Ord_df; apply DT.last

theorem ord_aboveSet (A : V) : Ord (aboveSet A) :=
  (ord_un_of_ord_members (fun _ h => ((mem_sep defOrd).mp h).2)).succ

theorem mem_aboveSet {x A : V} (ox : Ord x) (hx : x ∈ A) : x ∈ aboveSet A :=
  (ord_aboveSet A).subset_mem ox (self_mem_succ _)
    (fun _ hy => mem_un.mpr ⟨x,(mem_sep defOrd).mpr ⟨hx,ox⟩,hy⟩)

/-- Choose a thin ordinal strictly above all the ordinals in a set. -/
def past (A : V) : V :=
  desc (fun h => Ord h ∧ Thin h ∧ aboveSet A ∈ h ∧
    ∀ x, Ord x → Thin x → aboveSet A ∈ x → h ⊆ x)

theorem past_df {Γ : Ctx V} {a : Γ.I → V} (ha : DT Γ a) :
    DT Γ (fun i => past (a i)) := by
  unfold past
  apply desc_df; apply DP.and; apply Ord_df; apply DT.last; apply DP.and; apply Thin_df; apply DT.last; apply DP.and; apply DP.mem; apply aboveSet_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.all; apply DP.imp; apply Ord_df; apply DT.last; apply DP.imp; apply Thin_df; apply DT.last; apply DP.imp; apply DP.mem; apply aboveSet_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.sub; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

theorem past_spec (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h) (A : V) :
    Ord (past A) ∧ Thin (past A) ∧ (∀ x, Ord x → x ∈ A → x ∈ past A) := by
  obtain ⟨h,oh,th,hi⟩ := many _ (ord_aboveSet A)
  let P := fun (b : V) => Thin b ∧ aboveSet A ∈ b
  have dp : D₁ P := by unfold P; (repeat intro); apply DP.and; apply Thin_df; assumption; apply DP.mem; apply DT.par; assumption
  have mh : h ∈ sep (succ h) P := (mem_sep dp).mpr ⟨self_mem_succ _,th,hi⟩
  obtain ⟨m,hm,least⟩ := oh.succ.minimal
    (fun _ hx => ((mem_sep dp).mp hx).1) (neEmpty_of_mem mh)
  obtain ⟨bm,tm,im⟩ := (mem_sep dp).mp hm
  have om := oh.succ.mem bm
  have low : ∀ x, Ord x → Thin x → aboveSet A ∈ x → m ⊆ x := by
    intro x ox tx ix
    by_cases bx : x ∈ succ h
    · exact least x ((mem_sep dp).mpr ⟨bx,tx,ix⟩)
    · exact fun _ z => oh.succ.of_not_mem ox bx _ (oh.succ.mem_trans bm z)
  have eq : past A = m := by
    unfold past
    apply desc_eq ⟨om,tm,im,low⟩
    rintro x ⟨ox,tx,ix,minx⟩
    exact ext fun z => ⟨minx m om tm im z,low x ox tx ix z⟩
  rw [eq]
  exact ⟨om,tm,fun _ ox hx => om.mem_trans im (mem_aboveSet ox hx)⟩

variable {δ : V} {F : V → V → V}

/-- The arguments of a prediction are an earlier height and a small map. -/
def nextTest (δ : V) (F : V → V → V) (i H : V) : V :=
  past (bin (up δ δ)
    (un (repl i (fun x => repl (funcs δ δ) (fun z => F (app H x) z)))))

theorem nextTest_def (δ : V) (df : T₂ F) : T₂ (nextTest δ F) := by
  unfold nextTest
  (repeat intro); apply past_df; apply bin_df; apply DT.par; apply un_df; apply repl_df; assumption; apply repl_df; apply DT.par; apply df; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

theorem nextTest_local (od : Ord δ) (df : T₂ F) :
    PredLocal δ (fun x y => x ∈ y) (nextTest δ F) := by
  intro i hi u v eq
  let B := fun H x => repl (funcs δ δ) (fun z => F (app H x) z)
  have same : repl i (B u) = repl i (B v) := by
    apply ext
    intro y
    have du : T₁ (B u) := by unfold B; (repeat intro); apply repl_df; apply DT.par; apply df; apply app_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
    have dv : T₁ (B v) := by unfold B; (repeat intro); apply repl_df; apply DT.par; apply df; apply app_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
    have r : ∀ x, x ∈ i → B u x = B v x := by
      intro x hx
      unfold B
      rw [app_eq_on (eq x (od.mem_trans hi hx) hx)]
    rw [mem_repl du,mem_repl dv]
    exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,e.trans (r _ hx)⟩,
      fun ⟨x,hx,e⟩ => ⟨x,hx,e.trans (r _ hx).symm⟩⟩
  exact congrArg (fun s => past (bin (up δ δ) (un s))) same

theorem test_sequence (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h)
    (od : Ord δ) (df : T₂ F) :
    ∃ H : V, ∀ i, i ∈ δ → Ord (app H i) ∧ Thin (app H i) ∧ δ ∈ app H i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (F (app H x) z) → F (app H x) z ∈ app H i := by
  let H := recGraph δ (fun x y => x ∈ y) (nextTest δ F)
  refine ⟨H,?_⟩
  intro i hi
  have ev : app H i = nextTest δ F i H :=
    (mem_wfOn δ).rec_eq (by (repeat intro); apply DP.mem; assumption; assumption) (nextTest_def _ df) (nextTest_local od df) hi
  rw [ev]
  let B := fun x => repl (funcs δ δ) (fun z => F (app H x) z)
  have db : T₁ B := by unfold B; (repeat intro); apply repl_df; apply DT.par; apply df; apply app_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last
  obtain ⟨o,t,cover⟩ := past_spec many (bin (up δ δ) (un (repl i B)))
  refine ⟨o,t,cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))),?_⟩
  intro x hx z hz ofv
  have dz : T₁ (F (app H x)) := by (repeat intro); apply df; apply DT.par; assumption
  exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
    ⟨B x,(mem_repl db).mpr ⟨x,hx,rfl⟩,(mem_repl dz).mpr ⟨z,hz,rfl⟩⟩)))

/-- A single request defeats any proposed first-order prediction. The
prediction need not be ordinal-valued at unrealized arguments. -/
theorem WeakProto.escape (pr : WeakProto δ)
    (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h)
    (df : T₂ F) {P : V → V → Prop}
    (req : ∀ θ : V, Ord θ → Control (fun j => ∀ h, h ∈ θ → Thin h → P h j)) :
    ∃ h j : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ P h j ∧
      app j h ≠ F h (graph δ (app j)) := by
  obtain ⟨H,spec⟩ := test_sequence many pr.1 df
  let θ := aboveSet (repl δ (app H))
  have ot : Ord θ := ord_aboveSet _
  have d : T₁ (app H) := by (repeat intro); apply app_df; apply DT.par; assumption
  have b : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (spec _ hi).1 ((mem_repl d).mpr ⟨i,hi,rfl⟩)
  have tests := ((control_action δ).and (control_op1 δ (app H) d)).and (req θ ot)
  obtain ⟨j,c,cp,hc,_,⟨act,eval⟩,use⟩ := pr.2.obtain_control tests
  have cc := (act.increasing pr.1 hc).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh,th,dh,_⟩ := spec c hc
  refine ⟨app H c,j,oh,th,dh,use _ (b _ hc) th,?_⟩
  intro eq
  have ev := (eval _ hc).symm.trans eq
  have z : graph δ (app j) ∈ funcs δ δ :=
    mem_funcs.mpr (isFun_graph (by (repeat intro); apply app_df; apply DT.par; assumption) act.ord)
  have all := spec (app j c) (act.ord _ hc)
  have ofv : Ord (F (app H c) (graph δ (app j))) := ev ▸ all.1
  have lt := all.2.2.2 _ cc _ z ofv
  rw [←ev] at lt
  exact mem_not_self _ lt

/-- Find the common restriction before constructing any list of tests.
If every profile determined a unique output height, the resulting
description (defaulting to the empty set) would be a prediction. -/
theorem WeakProto.fork (pr : WeakProto δ)
    (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h)
    {P : V → V → Prop} (dp : D₂ P)
    (req : ∀ θ : V, Ord θ → Control (fun j => ∀ h, h ∈ θ → Thin h → P h j))
    (ord : ∀ h j, P h j → Ord (app j h)) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ P h d ∧ P h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  let F := fun (h z : V) => desc (fun k => ∃ i : V,
    P h i ∧ graph δ (app i) = z ∧ app i h = k)
  have df : T₂ F := by unfold F; (repeat intro); apply desc_df; apply DP.ex; apply DP.and; apply dp; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.eq; apply graph_df; apply DT.par; apply app_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last
  obtain ⟨h,j,oh,th,dh,pj,bad⟩ := pr.escape many df req
  have wit : ∃ i : V, P h i ∧ graph δ (app i) = graph δ (app j) ∧
      app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F
    apply desc_eq ⟨j,pj,rfl,rfl⟩
    rintro k ⟨i,pi,eq,rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i,pi,eq,ne⟩
  obtain ⟨i,pi,eq,ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by (repeat intro); apply app_df; apply DT.par; assumption
    have dj : T₁ (app j) := by (repeat intro); apply app_df; apply DT.par; assumption
    rw [← app_graph di hx,eq,app_graph dj hx]
  rcases (ord h i pi).trichotomy (ord h j pj) with lt|same|gt
  · exact ⟨h,i,j,oh,th,dh,pi,pj,lt,matchOn⟩
  · exact (ne same).elim
  · exact ⟨h,j,i,oh,th,dh,pj,pi,gt,fun x hx => (matchOn x hx).symm⟩

end
end Bk

/- ThinHeights -/
/-!
# Arbitrarily high thin ordinals in ZF

The bound on an ordinal image of a subset of A is obtained by coding the
pullback of its order on all of A. The union of the internal omega iteration
of this bound on double power sets is thin. No sequence of representatives
or regular cardinals is used.
-/

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

namespace Height

variable {a b x y r f s h : V}

/-- Bound a function rank on one point, using zero for a nonordinal value. -/
def cover (x : V) : V := ifSet (Ord x) (succ x) ∅

/-- A relation on A is coded by its set of ordered pairs. -/
def pointRank (a r x : V) : V :=
  app (rank a (fun z t => op z t ∈ r)) x

def onRel (a r : V) : V := un (repl a (fun x => cover (pointRank a r x)))

def bound (a : V) : V := un (repl (pow (pow (pow a))) (onRel a))

section
variable {Γ : Ctx V} {A R X : Γ.I → V}

theorem cover_df (dx : DT Γ X) : DT Γ (fun i => cover (X i)) := by
  unfold cover
  apply ifSet_df; apply Ord_df; assumption; apply succ_df; assumption; apply DT.par

theorem pointRank_df (da : DT Γ A) (dr : DT Γ R) (dx : DT Γ X) :
    DT Γ (fun i => pointRank (A i) (R i) (X i)) := by
  unfold pointRank
  apply app_df; apply rank_df; assumption; apply DP.mem; apply op_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; assumption

theorem onRel_df (da : DT Γ A) (dr : DT Γ R) :
    DT Γ (fun i => onRel (A i) (R i)) := by
  unfold onRel
  apply un_df; apply repl_df; assumption; apply Height.cover_df; apply Height.pointRank_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem bound_df (da : DT Γ A) : DT Γ (fun i => bound (A i)) := by
  unfold bound
  apply un_df; apply repl_df; apply pow_df; apply pow_df; apply pow_df; assumption; apply Height.onRel_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

end

theorem ord_cover (x : V) : Ord (cover x) := by
  unfold cover
  by_cases h : Ord x
  · rw [ifSet_pos h]
    exact h.succ
  · rw [ifSet_neg h]
    exact ord_empty

theorem ord_onRel (a r : V) : Ord (onRel a r) := by
  apply ord_un_of_ord_members
  intro x hx
  obtain ⟨y,_,rfl⟩ := (mem_repl (by (repeat intro); apply Height.cover_df; apply Height.pointRank_df; apply DT.par; apply DT.par; assumption)).mp hx
  exact ord_cover _

theorem ord_bound (a : V) : Ord (bound a) := by
  apply ord_un_of_ord_members
  intro x hx
  obtain ⟨r,_,rfl⟩ := (mem_repl (by (repeat intro); apply Height.onRel_df; apply DT.par; assumption)).mp hx
  exact ord_onRel _ _

theorem pointRank_lt (hr : r ∈ pow (pow (pow a))) (hx : x ∈ a)
    (ho : Ord (pointRank a r x)) : pointRank a r x ∈ bound a := by
  refine mem_un.mpr ⟨onRel a r, (mem_repl (by (repeat intro); apply Height.onRel_df; apply DT.par; assumption)).mpr ⟨r, hr, rfl⟩, ?_⟩
  refine mem_un.mpr ⟨cover (pointRank a r x), (mem_repl (by (repeat intro); apply Height.cover_df; apply Height.pointRank_df; apply DT.par; apply DT.par; assumption)).mpr ⟨x,hx,rfl⟩, ?_⟩
  rw [cover, ifSet_pos ho]
  exact self_mem_succ _

def pull (a s f : V) : V := sep (pow (pow a)) fun z =>
  ∃ x, x ∈ s ∧ ∃ y, y ∈ s ∧ z = op x y ∧ app f x ∈ app f y

theorem mem_pull (hs : s ⊆ a) :
    op x y ∈ pull a s f ↔ x ∈ s ∧ y ∈ s ∧ app f x ∈ app f y := by
  unfold pull
  rw [mem_sep (by (repeat intro); apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.and; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply op_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.mem; apply app_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; apply DT.par; apply DT.last)]
  constructor
  · rintro ⟨_, z, hz, t, ht, e, h⟩
    obtain ⟨rfl,rfl⟩ := op_inj e
    exact ⟨hz, ht, h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨op_mem_pow (hs _ hx) (hs _ hy),x,hx,y,hy,rfl,h⟩

theorem wf_pull (hs : s ⊆ a) (oh : Ord h) (hf : IsFun f s h) :
    WFOn a (fun x y => op x y ∈ pull a s f) := by
  apply WFOn.of_measure _ _ (fun x => ifSet (x ∈ s) (app f x) ∅) (by (repeat intro); apply ifSet_df; apply DP.mem; assumption; apply DT.par; apply app_df; apply DT.par; assumption; apply DT.par)
  · intro t _
    by_cases ht : t ∈ s
    · rw [ifSet_pos ht]
      exact oh.mem (hf.app ht)
    · rw [ifSet_neg ht]
      exact ord_empty
  · intro x _ y _ hxy
    obtain ⟨hx,hy,hlt⟩ := (mem_pull hs).mp hxy
    rw [ifSet_pos hx,ifSet_pos hy]
    exact hlt

/-- Each image ordinal is contained in the rank bound for all relations. -/
theorem onto_bound (hs : s ⊆ a) (oh : Ord h) (hf : Onto f s h) : h ⊆ bound a := by
  let r := pull a s f
  have hr : r ∈ pow (pow (pow a)) := mem_pow.mpr fun z hz =>
    ((mem_sep (by (repeat intro); apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.and; apply DP.eq; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply op_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.mem; apply app_df; apply DT.par; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; apply DT.par; apply DT.last)).mp hz).1
  have d : D₂ (fun x y => op x y ∈ r) := by (repeat intro); apply DP.mem; apply op_df; assumption; assumption; apply DT.par
  have wf : WFOn a (fun x y => op x y ∈ r) := wf_pull hs oh hf.1
  have covers : ∀ x, x ∈ a → x ∈ s → app f x ⊆ pointRank a r x := by
    apply wf.induction (fun t => t ∈ s → app f t ⊆ pointRank a r t) (by (repeat intro); apply DP.imp; apply DP.mem; assumption; apply DT.par; apply DT.sub; apply app_df; apply DT.par; assumption; apply Height.pointRank_df; apply DT.par; apply DT.par; assumption)
    intro t ht ih hs' z hz
    obtain ⟨u, hu, he⟩ := hf.2 _ (oh.mem_trans (hf.1.app hs') hz)
    have rel : op u t ∈ r := (mem_pull hs).mpr ⟨hu,hs',he.symm ▸ hz⟩
    rw [← he]
    exact (wf.rankOrd d ht).subset_mem (oh.mem (hf.1.app hu))
      (wf.rank_lt d (hs u hu) ht rel) (ih u (hs u hu) rel hu)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hf.2 y hy
  exact (ord_bound a).subset_mem (oh.mem hy)
    (pointRank_lt hr (hs z hz) (wf.rankOrd d (hs z hz))) (covers z (hs z hz) hz)

/-- Step over both the previous ordinal and the bound for its double power set. -/
def step (a : V) : V := bin (succ a) (succ (bound (pow (pow a))))

theorem defStep : T₁ (step (V := V)) := by unfold step; (repeat intro); apply bin_df; apply succ_df; assumption; apply succ_df; apply Height.bound_df; apply pow_df; apply pow_df; assumption

theorem ord_step (ha : Ord a) : Ord (step a) := by
  apply ord_un_of_ord_members
  intro x hx
  rcases mem_up.mp hx with rfl | rfl
  · exact ha.succ
  · exact (ord_bound _).succ

theorem mem_step (a : V) : a ∈ step a :=
  mem_bin.mpr (.inl (self_mem_succ _))

theorem bound_mem_step (a : V) : bound (pow (pow a)) ∈ step a :=
  mem_bin.mpr (.inr (self_mem_succ _))

end Height

/-- Thin ordinals occur above every prescribed ordinal. The indexing set is
the model's omega, and the union is taken inside the model. -/
theorem exists_thin_above {a : V} (ha : Ord a) :
    ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h := by
  let f := omegaRec a Height.step
  let h := un (repl (omega V) (app f))
  have df : T₁ (app f) := by (repeat intro); apply app_df; apply DT.par; assumption
  have hs (n : V) (hn : n ∈ omega V) :
      app f (succ n) = Height.step (app f n) :=
    omegaRec_succ Height.defStep hn
  have h0 : app f ∅ = a := omegaRec_zero Height.defStep
  have ho : ∀ n, n ∈ omega V → Ord (app f n) := by
    apply omega_induction (fun n => Ord (app f n)) (by (repeat intro); apply Ord_df; apply app_df; apply DT.par; assumption)
    · rw [h0]
      exact ha
    · intro n hn ih
      rw [hs n hn]
      exact Height.ord_step ih
  have oh : Ord h := by
    apply ord_un_of_ord_members
    intro x hx
    obtain ⟨n,hn,rfl⟩ := (mem_repl df).mp hx
    exact ho n hn
  have stepSub (n : V) (hn : n ∈ omega V) : Height.step (app f n) ⊆ h := by
    intro x hx
    exact mem_un.mpr ⟨_,(mem_repl df).mpr ⟨succ n,succ_mem_omega hn,(hs n hn).symm⟩,hx⟩
  refine ⟨h,oh,?_,?_⟩
  · intro b hb s hs' g hg
    obtain ⟨y,hy,hby⟩ := mem_un.mp hb
    obtain ⟨n,hn,rfl⟩ := (mem_repl df).mp hy
    have sub : s ⊆ pow (pow (app f n)) :=
      fun _ hx => pow_mono (pow_mono ((ho _ hn).mem_subset hby)) _ (hs' _ hx)
    have le := Height.onto_bound sub oh hg
    have lt := stepSub n hn _ (Height.bound_mem_step _)
    exact mem_not_self _ (le _ lt)
  · have above := stepSub ∅ empty_mem_omega _ (Height.mem_step _)
    rw [h0] at above
    exact above

end

end Bk

/- LocalRows -/
/-!
# Local rows of least moved ordinals

At level h the domain of each candidate is determined by h alone.
An admissible candidate respects the values of the earlier rows at fixed
lists. Recursion in two different initial segments gives the same rows
on their intersection. This lets different maps use different domains.
-/


namespace Bk
noncomputable section

variable {V : Type} [ZF V]

def LocalRespects (G k t : V) : Prop :=
  ∀ s, ListAt k s → app t s = s → app (app G k) s ∈ k →
    app t (app (app G k) s) = app (app G k) s

def RowGood (h G t : V) : Prop :=
  (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) ∧
  (∀ k, k ∈ h → app t k = k → Tests (succ h) k t ∧ LocalRespects G k t)

def rowMoves (h G s : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
    RowGood h G t ∧ Pass h s t ∧ app t x ≠ x)

def localMakeRow (h G : V) : V :=
  graph (arena (succ h)) (fun s => first (rowMoves h G s))

def localRecord (θ : V) := recGraph θ (fun x y => x ∈ y) localMakeRow

def LocalGood (h t : V) : Prop :=
  RowGood h (localRecord (succ h)) t

def row (h s : V) : V :=
  app (app (localRecord (succ h)) h) s

section Formulas
variable {Γ : Ctx V} {θ h s t G : Γ.I → V}

theorem LocalRespects_df (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => LocalRespects (G i) (h i) (t i)) := by
  unfold LocalRespects
  apply DP.all; apply DP.imp; apply ListAt_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.imp; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.last; apply DP.imp; apply DP.mem; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem RowGood_df (dh : DT Γ h) (dG : DT Γ G) (dt : DT Γ t) :
    DP Γ (fun i => RowGood (h i) (G i) (t i)) := by
  unfold RowGood
  apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.or; apply DP.eq; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.mem; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.last; apply DP.and; apply Tests_df; apply succ_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply LocalRespects_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption

theorem rowMoves_df (dh : DT Γ h) (dG : DT Γ G) (ds : DT Γ s) :
    DT Γ (fun i => rowMoves (h i) (G i) (s i)) := by
  unfold rowMoves
  apply sep_df; assumption; apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply funcs_df; apply arena_df; apply succ_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply arena_df; apply succ_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply RowGood_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply Pass_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DT.ne; apply app_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last; refine DT.previous ?_ (fun _ => rfl); apply DT.last

theorem localMakeRow_df (dh : DT Γ h) (dG : DT Γ G) :
    DT Γ (fun i => localMakeRow (h i) (G i)) := by
  unfold localMakeRow
  apply graph_df; apply arena_df; apply succ_df; assumption; apply first_df; apply rowMoves_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem localRecord_df (dθ : DT Γ θ) :
    DT Γ (fun i => localRecord (θ i)) := by
  unfold localRecord
  apply recGraph_df; assumption; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply localMakeRow_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last

theorem LocalGood_df (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => LocalGood (h i) (t i)) := by
  unfold LocalGood
  apply RowGood_df; assumption; apply localRecord_df; apply succ_df; assumption; assumption

theorem row_df (dh : DT Γ h) (ds : DT Γ s) :
    DT Γ (fun i => row (h i) (s i)) := by
  unfold row
  apply app_df; apply app_df; apply localRecord_df; apply succ_df; assumption; assumption; assumption

end Formulas

variable {θ δ G H h k s t x : V}

theorem mem_rowMoves : x ∈ rowMoves h G s ↔ x ∈ h ∧
    ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      RowGood h G t ∧ Pass h s t ∧ app t x ≠ x :=
  mem_sep (by (repeat intro); apply DP.ex; apply DP.and; apply DP.mem; apply DT.last; apply DT.par; apply DP.and; apply RowGood_df; apply DT.par; apply DT.par; apply DT.last; apply DP.and; apply Pass_df; apply DT.par; apply DT.par; apply DT.last; apply DT.ne; apply app_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption)

theorem RowGood.agree (he : ∀ k, k ∈ h → app G k = app H k)
    (hg : RowGood h G t) : RowGood h H t := by
  refine ⟨hg.1, ?_⟩
  intro k hk e
  have r := hg.2 k hk e
  refine ⟨r.1, ?_⟩
  unfold LocalRespects
  rw [← he _ hk]
  exact r.2

theorem localMakeRow_agree (he : ∀ k, k ∈ h → app G k = app H k) :
    localMakeRow h G = localMakeRow h H := by
  have eq : ∀ s, rowMoves h G s = rowMoves h H s := by
    intro s
    apply ext
    intro x
    rw [mem_rowMoves, mem_rowMoves]
    constructor
    · rintro ⟨hx, t, ht, g, p, m⟩
      exact ⟨hx, t, ht, RowGood.agree he g, p, m⟩
    · rintro ⟨hx, t, ht, g, p, m⟩
      exact ⟨hx, t, ht, RowGood.agree (fun k hk => (he k hk).symm) g, p, m⟩
  exact congrArg (graph (arena (succ h))) (funext fun s => congrArg first (eq s))

theorem localMakeRow_local (ot : Ord θ) :
    PredLocal θ (fun x y => x ∈ y) localMakeRow := by
  intro h hh u v he
  exact localMakeRow_agree fun k hk => app_eq_on (he k (ot.mem_trans hh hk) hk)

theorem localRecord_eq (ot : Ord θ) (hh : h ∈ θ) :
    app (localRecord θ) h = localMakeRow h (localRecord θ) :=
  (mem_wfOn θ).rec_eq (by (repeat intro); apply DP.mem; assumption; assumption) (by (repeat intro); apply localMakeRow_df; assumption; assumption) (localMakeRow_local ot) hh

/-- The two tables agree at every ordinal in their common domain. -/
theorem localRecord_agree (ot : Ord θ) (oh : Ord h) (kt : k ∈ θ) (kh : k ∈ h) :
    app (localRecord θ) k = app (localRecord h) k := by
  refine ot.induction
    (fun u => u ∈ h → app (localRecord θ) u = app (localRecord h) u)
    (by (repeat intro); apply DP.imp; apply DP.mem; assumption; apply DT.par; apply DP.eq; apply app_df; apply DT.par; assumption; apply app_df; apply DT.par; assumption) ?_ k kt kh
  intro u ut ih uh
  rw [localRecord_eq ot ut, localRecord_eq oh uh]
  exact localMakeRow_agree fun v vu => ih v vu (oh.mem_trans uh vu)

theorem LocalGood.low (g : LocalGood h t) :
    ∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x) := g.1

theorem LocalGood.test (g : LocalGood h t) (_oh : Ord h) (hk : k ∈ h)
    (fix : app t k = k) : Tests (succ h) k t := (g.2 k hk fix).1

theorem LocalGood.protect (g : LocalGood h t) (oh : Ord h) (hk : k ∈ h)
    (fix : app t k = k) (ls : ListAt k s) (fs : app t s = s)
    (inK : row k s ∈ k) : app t (row k s) = row k s := by
  have e := localRecord_agree oh.succ (oh.mem hk).succ
    (mem_succ.mpr (Or.inl hk)) (self_mem_succ k)
  have r := (g.2 k hk fix).2 s ls fs
  rw [e] at r
  exact r inK

theorem row_eq (oh : Ord h) (ls : ListAt h s) :
    row h s = first (rowMoves h (localRecord (succ h)) s) := by
  have hs := arena_countable oh.succ (oh.succ.mem_subset (self_mem_succ h)) ls
  rw [row, localRecord_eq oh.succ (self_mem_succ h), localMakeRow,
    app_graph (by (repeat intro); apply first_df; apply rowMoves_df; apply DT.par; apply DT.par; assumption) hs]

/-- The least move is at most the move given by any one witness. -/
theorem row_min (oh : Ord h) (ls : ListAt h s)
    (hx : x ∈ rowMoves h (localRecord (succ h)) s) :
    row h s ∈ rowMoves h (localRecord (succ h)) s ∧ row h s ⊆ x := by
  let a := rowMoves h (localRecord (succ h)) s
  have sub : a ⊆ h := fun _ hy => (mem_rowMoves.mp hy).1
  obtain ⟨z, hz, hmin⟩ := oh.minimal sub (neEmpty_of_mem hx)
  have eq : first a = z := by
    apply desc_eq (p := fun y => y ∈ a ∧ ∀ u, u ∈ a → y ⊆ u) ⟨hz, hmin⟩
    intro y hy
    exact ext fun u => ⟨hy.2 z hz u, hmin y hy.1 u⟩
  rw [(row_eq oh ls).trans eq]
  exact ⟨hz, hmin x hx⟩

theorem Good.toRowGood (g : Good (succ h) G h t) (oh : Ord h) :
    RowGood h G t := by
  refine ⟨g.1, ?_⟩
  intro k hk fix
  have r := g.2 k hk fix
  refine ⟨r.1, ?_⟩
  intro s ls
  exact r.2 s (arena_countable oh.succ (oh.succ.mem_subset (mem_succ.mpr (Or.inl hk))) ls)

/-- A single response puts a moved point below δ in the local search.
Minimality keeps the selected point below δ without adding δ to the
definition of a row. -/
theorem WeakProto.localWitness (pr : WeakProto δ) (oh : Ord h) (dh : δ ⊆ h)
    (wf : WFOn (KW h h) (KRel h h)) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have c := ((control_lower (succ h) (localRecord (succ h))).and
    (control_fixed h)).and (control_fixed s)
  obtain ⟨q, x, hq, hx, _, ⟨m, eqh⟩, eqs⟩ := pr.2.obtain_control c
  let f := graph (arena (succ h)) (app q)
  have d : T₁ (app q) := by (repeat intro); apply app_df; apply DT.par; assumption
  have r : Agree (succ h) q f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena (succ h)) (arena (succ h)) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have hh := self_mem_succ h
  have live := (m.good oh.succ hh eqh r).toRowGood oh
  have pass := m.passing oh.succ hh eqh r wf ls each eqs
  have hxh := dh _ hx
  have moved : app f x ≠ x := by
    rw [r _ (arena_ord oh.succ (oh.succ.mem_trans hh hxh))]
    exact hq.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hxh, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨pr.1.subset_mem (oh.mem hr) hx le, w⟩

end
end Bk

/- Landings -/
/-!
# Transport tests at a variable height

The definition of Landing only asks for a fixed finite collection of
laws at h. It makes no reference to the auxiliary ordinal θ used to
obtain them. This independence is what lets us apply Replacement to
images predicted from a restriction, even when θ varies.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def testMaps (h : V) : V := funcs (arena (succ h)) (arena (succ h))

def CarryLists (h j : V) : Prop :=
  (∀ D, D ∈ KW h h → app j D ∈ KW (app j h) (app j h)) ∧
  (∀ s, ListAt h s →
    ListAt (app j h) (app j s) ∧
    (∀ n, n ∈ omega V → app j (app s n) = app (app j s) n) ∧
    app j (row h s) = row (app j h) (app j s))

def CarryMaps (h j : V) : Prop :=
  ∀ t, t ∈ testMaps h → LocalGood h t →
    LocalGood (app j h) (app j t) ∧
    app j (movedSet t h) = movedSet (app j t) (app j h) ∧
    ∀ x, x ∈ h → app j (app t x) = app (app j t) (app j x)

def Landing (h j : V) : Prop :=
  Thin (app j h) ∧ TraceLaws j h h ∧
  (∀ x, x ∈ h → app j x ∈ app j h) ∧
  (∀ x, x ∈ h → ∀ y, y ∈ h → x ∈ y → app j x ∈ app j y) ∧
  CarryLists h j ∧ CarryMaps h j

section Formulas
variable {Γ : Ctx V} {u v : Γ.I → V}

theorem testMaps_df (du : DT Γ u) : DT Γ (fun i => testMaps (u i)) := by
  unfold testMaps
  apply funcs_df; apply arena_df; apply succ_df; assumption; apply arena_df; apply succ_df; assumption

theorem CarryLists_df (du : DT Γ u) (dv : DT Γ v) :
    DP Γ (fun i => CarryLists (u i) (v i)) := by
  unfold CarryLists
  apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply KW_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply KW_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply ListAt_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply ListAt_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply DT.par; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply row_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply row_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem CarryMaps_df (du : DT Γ u) (dv : DT Γ v) :
    DP Γ (fun i => CarryMaps (u i) (v i)) := by
  unfold CarryMaps
  apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; apply testMaps_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply LocalGood_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply LocalGood_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply movedSet_df; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply movedSet_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.eq; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply app_df; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply app_df; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last

theorem landing_def : D₂ (Landing (V := V)) := by
  unfold Landing
  (repeat intro); apply DP.and; apply Thin_df; apply app_df; assumption; assumption; apply DP.and; apply TraceLaws_df; assumption; assumption; assumption; apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.and; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.all; apply DP.imp; apply DP.mem; apply DT.last; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DP.imp; apply DP.mem; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply DT.last; apply DP.mem; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; refine DT.previous ?_ (fun _ => rfl); apply DT.last; apply app_df; refine DT.previous ?_ (fun _ => rfl); refine DT.previous ?_ (fun _ => rfl); assumption; apply DT.last; apply DP.and; apply CarryLists_df; assumption; assumption; apply CarryMaps_df; assumption; assumption

end Formulas

variable {h j θ x δ : V}

theorem Landing.ord (m : Landing h j) : Ord (app j h) := m.2.1.1

theorem Landing.kw (m : Landing h j) {D : V} (hd : D ∈ KW h h) :
    app j D ∈ KW (app j h) (app j h) := m.2.2.2.2.1.1 D hd

theorem Landing.trace (m : Landing h j) (hx : x ∈ app j h) :
    Bk.trace j h x ∈ KW h h :=
  trace_mem_KW m.2.1 hx (fun bad => (mem_not_self _ bad).elim)

theorem control_carryMaps (ot : Ord θ) :
    Control (fun j => ∀ h, h ∈ θ → CarryMaps h j) := by
  let M := un (repl θ testMaps)
  have i : ∀ h, h ∈ θ → testMaps h ⊆ M := fun h hh _ ht =>
    mem_un.mpr ⟨_,(mem_repl (show T₁ testMaps by (repeat intro); apply testMaps_df; assumption)).mpr ⟨h,hh,rfl⟩,ht⟩
  have c := (control_pred2 θ M LocalGood (by (repeat intro); apply LocalGood_df; assumption; assumption)).and
    ((control_op2 M θ movedSet (by (repeat intro); apply movedSet_df; assumption; assumption)).and (control_op2 M θ app (by (repeat intro); apply app_df; assumption; assumption)))
  apply c.imply
  rintro j ⟨good,moves,ev⟩ h hh t ht g
  have it := i h hh t ht
  exact ⟨(good _ hh _ it).mp g, moves _ it _ hh,fun _ hx => ev _ it _ (ot.mem_trans hh hx)⟩

theorem control_landing (θ : V) (ot : Ord θ) :
    Control (fun j => ∀ h, h ∈ θ → Thin h → Landing h j) := by
  have c := ((control_thinAction θ).and
    (control_op2 θ (arena θ) row (by (repeat intro); apply row_df; assumption; assumption))).and (control_carryMaps ot)
  apply c.imply
  rintro j ⟨⟨m,rows⟩,maps⟩ h hh th
  have bh := ot.mem_subset hh
  have ar : ∀ x, x ∈ h → x ∈ arena θ :=
    fun _ hx => arena_ord ot (ot.mem_trans hh hx)
  refine ⟨(m.thin _ hh).mp th, m.traceLaws ot (agree_refl _ _) hh hh,
    fun _ hx => (m.mem _ (ar _ hx) _ (arena_ord ot hh)).mp hx,
    fun _ hx _ hy => (m.mem _ (ar _ hx) _ (ar _ hy)).mp,
    ⟨fun _ hd => (m.kw _ hh _ (arena_ultra ot bh hd)).mp hd,?_⟩,maps _ hh⟩
  intro s ls
  have hs := arena_countable ot bh ls
  refine ⟨(m.lists _ hh _ hs).mp ls,?_,rows _ hh _ hs⟩
  intro n hn
  rw [m.eval _ hs _ (arena_num ot hn),m.num _ hn]

theorem WeakProto.two_maps (pr : WeakProto δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) :=
  pr.fork (fun _ ha => exists_thin_above ha) landing_def control_landing
    (fun _ _ m => m.ord)

end
end Bk

/- TwoMaps -/
/-!
# Two embeddings and one test for a single proto-Berkeley ordinal

The trace at each seed is taken along e. Before forming its comparison
rank we transport that ultrafilter along d. As a result the test protects
the image, along d, of the entire countable list. Only in the last step
do we use agreement below δ.
-/
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

structure TwinSeries (h d e b s : V) : Prop where
  start : app b ∅ = app d h
  bounded : ∀ n, n ∈ omega V → app b n ∈ app e h
  step : ∀ n, n ∈ omega V →
    app b (succ n) = app (kRank (app d h) (app d h)) (app d (app s n))
  list : ListAt h s
  each : ∀ n, n ∈ omega V → app s n ∈ KW h h
  derived : ∀ n, n ∈ omega V → app s n = trace e h (app b n)

variable {h d e b s t δ : V}

theorem build_series (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h) :
    ∃ b s, TwinSeries h d e b s := by
  have bound := md.1.bound md.ord me.1 me.ord kl
  let F := fun y => app (kRank (app d h) (app d h)) (app d (trace e h y))
  have df : T₁ F := by unfold F; (repeat intro); apply app_df; apply DT.par; apply app_df; apply DT.par; apply trace_df; apply DT.par; apply DT.par; assumption
  let b := omegaRec (app d h) F
  have bi : ∀ n, n ∈ omega V → app b n ∈ app e h :=
    omegaRec_closed df kl (fun y iy => bound.app (md.kw (me.trace iy)))
  let T := fun n => trace e h (app b n)
  have dt : T₁ T := by unfold T; (repeat intro); apply trace_df; apply DT.par; apply DT.par; apply app_df; apply DT.par; assumption
  let s := graph (omega V) T
  have se : ∀ n, n ∈ omega V → app s n = trace e h (app b n) :=
    fun _ hn => app_graph dt hn
  refine ⟨b,s,omegaRec_zero df,bi,?_,?_,?_,se⟩
  · intro n hn
    rw [se _ hn]
    exact omegaRec_succ df hn
  · exact isFun_graph dt fun n hn => KW_sub h h _ (me.trace (bi n hn))
  · intro n hn
    rw [se _ hn]
    exact me.trace (bi n hn)

theorem TwinSeries.fixes_seeds (w : TwinSeries h d e b s)
    (me : Landing h e) (ht : t ∈ testMaps h) (g : LocalGood h t) (pass : Pass h s t) :
    ∀ n, n ∈ omega V → app (app e t) (app b n) = app b n := by
  obtain ⟨high,moves,_⟩ := me.2.2.2.2.2 _ ht g
  intro n hn
  have ib := w.bounded n hn
  rcases (high.low _ ib).2 with fix|step
  · exact fix.symm
  · apply False.elim
    apply pass n hn
    rw [w.derived n hn,mem_trace,moves]
    exact ⟨movedSet_sub t h,mem_movedSet.mpr ⟨ib,step⟩⟩

/-- Fixing the whole test fixes d's image of the least move. -/
theorem TwinSeries.fixes_move (w : TwinSeries h d e b s)
    (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h)
    (ht : t ∈ testMaps h) (g : LocalGood h t) (pass : Pass h s t)
    (xh : row h s ∈ h) :
    app (app e t) (app d (row h s)) = app d (row h s) := by
  have high := (me.2.2.2.2.2 _ ht g).1
  have seeds := w.fixes_seeds me ht g pass
  have fix := seeds _ empty_mem_omega
  rw [w.start] at fix
  have checks := high.test me.ord kl fix
  obtain ⟨ls,values,transport⟩ := md.2.2.2.2.1.2 s w.list
  have keep : app (app e t) (app d s) = app d s := by
    apply checks.2 _ ls
    intro n hn
    rw [← values _ hn]
    apply checks.fixed md.ord (md.1.kwf md.ord) (md.kw (w.each n hn))
    · rw [←w.step n hn]
      exact mem_succ.mpr (.inl (w.bounded _ (succ_mem_omega hn)))
    · rw [←w.step n hn]
      exact seeds _ (succ_mem_omega hn)
  have ii := md.2.2.1 _ xh
  rw [transport] at ii ⊢
  exact high.protect me.ord kl fix ls keep ii

theorem WeakProto.impossible (pr : WeakProto δ) : False := by
  obtain ⟨h,d,e,oh,th,dh,md,me,kl,agree⟩ := pr.two_maps
  obtain ⟨b,s,w⟩ := build_series md me kl
  obtain ⟨xd,t,ht,g,pass,moved⟩ :=
    pr.localWitness oh (oh.mem_subset dh) (th.kwf oh) w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val,keep] at strict
  exact mem_not_self _ strict

theorem no_weak_proto (δ : V) : ¬ WeakProto δ :=
  fun pr => pr.impossible

theorem no_proto_berkeley (δ : V) : ¬ ProtoBerkeley δ :=
  fun pr => pr.weak.impossible

theorem no_berkeley (δ : V) : ¬ Berkeley δ :=
  fun bc => bc.weak.proto.impossible

end
end Bk
/-!
# Elimination of descriptions and parameters

This file connects the closure rules for DT and DP with ordinary formulas
using just membership, equality, negation, conjunction and universal
quantification. It assumes no set-theoretic axioms.
-/
namespace Bk
variable {V : Type} [Membership V V] {α β : Type}
namespace Formula

/-- Evaluation in the entire membership structure. -/
def holds : {α : Type} → Formula α → (α → V) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ v j
  | _, .neg a, v => ¬ a.holds v
  | _, .and a b, v => a.holds v ∧ b.holds v
  | _, .all a, v => ∀ x : V, a.holds (extendEnv v x)

def ex (φ : Formula (Option α)) : Formula α := φ.neg.all.neg

theorem holds_ex {v : α → V} {φ : Formula (Option α)} :
    φ.ex.holds v ↔ ∃ x, φ.holds (extendEnv v x) := by simp [ex,holds]

theorem holds_imp {v : α → V} {φ ψ : Formula α} :
    (φ.imp ψ).holds v ↔ (φ.holds v → ψ.holds v) := by simp [imp,holds]

theorem holds_or {v : α → V} {φ ψ : Formula α} :
    (φ.or ψ).holds v ↔ φ.holds v ∨ ψ.holds v := by
  simp only [or,holds]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun ha =>
    Classical.byContradiction fun hb => h ⟨ha,hb⟩),fun h n => h.elim n.1 n.2⟩

theorem holds_equiv {v : α → V} {φ ψ : Formula α} :
    (φ.equiv ψ).holds v ↔ (φ.holds v ↔ ψ.holds v) := by
  simp only [equiv,holds,holds_imp,iff_iff_implies_and_implies]

def ren : {α β : Type} → Formula α → (α → β) → Formula β
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .neg a, f => .neg (a.ren f)
  | _, _, .and a b, f => .and (a.ren f) (b.ren f)
  | _, _, .all a, f => .all (a.ren (Option.map f))

theorem holds_ren (φ : Formula α) {v : α → V} {w : β → V} (f : α → β)
    (e : ∀ i, w (f i) = v i) : (φ.ren f).holds w ↔ φ.holds v := by
  induction φ generalizing β with
  | eq i j => simp only [ren,holds,e]
  | mem i j => simp only [ren,holds,e]
  | neg φ ih => exact not_congr (ih _ e)
  | and φ ψ ih ik => exact and_congr (ih _ e) (ik _ e)
  | all φ ih =>
    simp only [ren,holds]
    apply forall_congr'
    intro x
    apply ih
    intro i
    cases i with
    | none => rfl
    | some i => exact e i

/-- Introduce two witnesses for the respective term graphs. -/
def compare (φ ψ : Formula (Option α)) (op : Formula (Option (Option α))) :
    Formula α :=
  ex (ex ((φ.ren some).and ((ψ.ren (Option.map some)).and op)))

theorem holds_compare (φ ψ : Formula (Option α))
    (op : Formula (Option (Option α))) (v : α → V) :
    (compare φ ψ op).holds v ↔
      ∃ x y, φ.holds (extendEnv v x) ∧ ψ.holds (extendEnv v y) ∧
        op.holds (extendEnv (extendEnv v x) y) := by
  simp only [compare,holds_ex,holds]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  exact and_congr (holds_ren _ _ (fun _ => rfl))
    (and_congr (holds_ren _ _ (by intro i; cases i <;> rfl)) Iff.rfl)

end Formula

/-- The names need only cover the allowed variables and parameters. -/
structure Names {Γ : Ctx V} (v : Γ.I → α → V) : Prop where
  parameter : ∀ z, ∃ a, ∀ i, v i a = z
  variableAt : ∀ x, Γ.var x → ∃ a, ∀ i, v i a = x i

omit [Membership V V] in
theorem Names.more {Γ : Ctx V} {v : Γ.I → α → V}
    (h : Names (Γ := Γ) v) :
    Names (Γ := Γ.more) (fun i => extendEnv (v i.1) i.2) := by
  constructor
  · intro z
    obtain ⟨a,ha⟩ := h.parameter z
    exact ⟨some a, fun i => ha i.1⟩
  · rintro _ (rfl|⟨x,hx,rfl⟩)
    · exact ⟨none,fun _ => rfl⟩
    · obtain ⟨a,ha⟩ := h.variableAt x hx
      exact ⟨some a,fun i => ha i.1⟩

theorem names_nil (V : Type) :
    Names (Γ := Ctx.nil V) (fun _ => id) :=
  ⟨fun z => ⟨z,fun _ => rfl⟩,fun _ h => False.elim h⟩

mutual

theorem DT.compile {Γ : Ctx V} {x : Γ.I → V} (d : DT Γ x)
    {α : Type} {v : Γ.I → α → V} (h : Names (Γ := Γ) v) :
    ∃ φ : Formula (Option α), ∀ i y, φ.holds (extendEnv (v i) y) ↔ y = x i :=
  match d with
  | .par c => by
    obtain ⟨a,ha⟩ := h.parameter c
    exact ⟨.eq none (some a), fun i y => by simp [Formula.holds, extendEnv,ha]⟩
  | .var hx => by
    obtain ⟨a,ha⟩ := h.variableAt _ hx
    exact ⟨.eq none (some a), fun i y => by simp [Formula.holds, extendEnv,ha]⟩
  | .unique hp u => by
    obtain ⟨φ,hφ⟩ := hp.compile h.more
    exact ⟨φ,fun i y => (hφ (i,y)).trans (u i y)⟩

theorem DP.compile {Γ : Ctx V} {p : Γ.I → Prop} (d : DP Γ p)
    {α : Type} {v : Γ.I → α → V} (h : Names (Γ := Γ) v) :
    ∃ φ : Formula α, ∀ i, φ.holds (v i) ↔ p i :=
  match d with
  | .mem hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    refine ⟨.compare a b (.mem (some none) none),?_⟩
    intro i
    simp [Formula.holds_compare,Formula.holds,extendEnv,ha,hb]
  | .eq hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    refine ⟨.compare a b (.eq (some none) none),?_⟩
    intro i
    simp [Formula.holds_compare,Formula.holds,extendEnv,ha,hb]
  | .neg hx => by
    obtain ⟨a,ha⟩ := hx.compile h
    exact ⟨a.neg,fun i => not_congr (ha i)⟩
  | .and hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.and b,fun i => and_congr (ha i) (hb i)⟩
  | .or hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.or b,fun i => Formula.holds_or.trans (or_congr (ha i) (hb i))⟩
  | .imp hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.imp b,fun i => Formula.holds_imp.trans (imp_congr (ha i) (hb i))⟩
  | .iff hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.equiv b,fun i => Formula.holds_equiv.trans (iff_congr (ha i) (hb i))⟩
  | .all hx => by
    obtain ⟨a,ha⟩ := hx.compile h.more
    exact ⟨a.all,fun i => forall_congr' fun x => ha (i,x)⟩
  | .ex hx => by
    obtain ⟨a,ha⟩ := hx.compile h.more
    exact ⟨a.ex,fun i => Formula.holds_ex.trans (exists_congr fun x => ha (i,x))⟩
end

end Bk

/- 从类模型提取集合模型。只在模型内部的集合上解释 Bk 的量词。 -/
namespace Bridge
open OMA.S_mo_507371 FirstOrder FirstOrder.Language
noncomputable section

abbrev V (E : ℕ → ℕ → Prop) := {x : ℕ // IsSet E x}
variable {E : ℕ → ℕ → Prop}
instance setMem : Membership (V E) (V E) := ⟨fun y x => E x.val y.val⟩
variable {I A : Type} {v : I → A → ℕ}

def Named (v : I → A → ℕ) (x : I → ℕ) := ∃ a, ∀ i, v i a = x i
def Params (v : I → A → ℕ) := ∀ c : ℕ, Named v (fun _ => c)

def Rep (E : ℕ → ℕ → Prop) (v : I → A → ℕ) (p : I → Prop) :=
  let _ := classStructure E
  ∃ φ : classLanguage.Formula A, ∀ i, φ.Realize (v i) ↔ p i

def push (E : ℕ → ℕ → Prop) (v : I → A → ℕ) (i : I × V E) : A ⊕ Unit → ℕ :=
  Sum.elim (v i.1) (fun _ => i.2.val)

theorem Named.old {x : I → ℕ} (h : Named v x) :
    Named (push E v) (fun i => x i.1) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.inl a, fun i => ha i.1⟩

theorem last : Named (push E v) (fun i => i.2.val) := ⟨.inr (),fun _ => rfl⟩

theorem Params.old (h : Params v) : Params (push E v) := fun c => (h c).old

variable {p q : I → Prop}

theorem Rep.congr (h : Rep E v p) (e : ∀ i, p i ↔ q i) : Rep E v q :=
  (funext fun i => propext (e i)) ▸ h

theorem Rep.and (h : Rep E v p) (g : Rep E v q) : Rep E v (fun i => p i ∧ q i) := by
  let _ := classStructure E
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ ⊓ ψ,fun i => Formula.realize_inf.trans (and_congr (hφ i) (hψ i))⟩

theorem Rep.neg (h : Rep E v p) : Rep E v (fun i => ¬ p i) := by
  let _ := classStructure E
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.not,fun i => Formula.realize_not.trans (not_congr (hφ i))⟩

theorem Rep.or (h : Rep E v p) (g : Rep E v q) : Rep E v (fun i => p i ∨ q i) := by
  let _ := classStructure E
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ ⊔ ψ,fun i => Formula.realize_sup.trans (or_congr (hφ i) (hψ i))⟩

theorem Rep.iff (h : Rep E v p) (g : Rep E v q) : Rep E v (fun i => p i ↔ q i) := by
  let _ := classStructure E
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ.iff ψ,fun i => Formula.realize_iff.trans (iff_congr (hφ i) (hψ i))⟩

theorem Named.mem {x y : I → ℕ} (hx : Named v x) (hy : Named v y) :
    Rep E v (fun i => E (x i) (y i)) := by
  let _ := classStructure E
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let R : classLanguage.Relations 2 := MembershipSymbol.mem
  refine ⟨R.formula₂ (.var a) (.var b),fun i => Formula.realize_rel₂.trans ?_⟩
  change E (v i a) (v i b) ↔ _
  rw [ha,hb]

theorem Named.eq {x y : I → V E} (hx : Named v (fun i => (x i).val))
    (hy : Named v (fun i => (y i).val)) : Rep E v (fun i => x i = y i) := by
  let _ := classStructure E
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨Term.equal (.var a) (.var b),fun i => Formula.realize_equal.trans ?_⟩
  change v i a = v i b ↔ _
  rw [ha,hb,Subtype.val_inj]

theorem Rep.ex {r : I → V E → Prop}
    (h : Rep E (push E v) (fun i => r i.1 i.2)) : Rep E v (fun i => ∃ x, r i x) := by
  let _ := classStructure E
  obtain ⟨φ,hφ⟩ := h
  let R : classLanguage.Relations 2 := MembershipSymbol.mem
  let test : classLanguage.Formula ((A ⊕ Unit) ⊕ Unit) :=
    R.formula₂ (.var (.inl (.inr ()))) (.var (.inr ()))
  refine ⟨((test.iExs Unit ⊓ φ : classLanguage.Formula _).iExs Unit), fun i => ?_⟩
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hg,hp⟩ := Formula.realize_inf.mp hf
    obtain ⟨g,hg⟩ := Formula.realize_iExs.mp hg
    have he : E (f ()) (g ()) := Formula.realize_rel₂.mp hg
    let a : V E := ⟨f (),g (),he⟩
    exact ⟨a,(hφ (i,a)).mp hp⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := a.property
    refine ⟨fun _ => a.val, Formula.realize_inf.mpr ⟨?_, (hφ (i,a)).mpr ha⟩⟩
    exact Formula.realize_iExs.mpr ⟨fun _ => b, Formula.realize_rel₂.mpr hb⟩

theorem Rep.all {r : I → V E → Prop}
    (h : Rep E (push E v) (fun i => r i.1 i.2)) : Rep E v (fun i => ∀ x, r i x) :=
  (Rep.ex (r := fun i x => ¬ r i x) h.neg).neg.congr fun _ => by simp

theorem represent {α : Type} (φ : Bk.Formula α) (w : I → α → V E)
    (h : ∀ a, Named v (fun i => (w i a).val)) :
    Rep E v (fun i => φ.holds (w i)) := by
  induction φ generalizing I A with
  | eq a b =>
    simp only [Bk.Formula.holds]
    exact Named.eq (x := fun i => w i a) (y := fun i => w i b) (h a) (h b)
  | mem a b =>
    simp only [Bk.Formula.holds]
    exact Named.mem (h a) (h b)
  | neg φ ih =>
    simp only [Bk.Formula.holds]
    exact (ih w h).neg
  | and φ ψ ih ik =>
    simp only [Bk.Formula.holds]
    exact (ih w h).and (ik w h)
  | all φ ih =>
    simp only [Bk.Formula.holds]
    apply Rep.all
    apply ih
    intro a
    cases a with
    | none => exact last
    | some a => exact (h a).old

def base (E : ℕ → ℕ → Prop) (x : V E) : ℕ ⊕ Unit → ℕ :=
  Sum.elim id (fun _ => x.val)
theorem params : Params (base E) := fun c => ⟨.inl c,fun _ => rfl⟩
theorem selfName : Named (base E) (fun x => x.val) := ⟨.inr (),fun _ => rfl⟩

/-- 把公式实际出现的参数重新编号，保留第零位给待检验的集合。 -/
theorem collect (mk : ModelsMKWithoutChoice E) {p : V E → Prop} (hp : Rep E (base E) p) :
    ∃ b, ∀ x : V E, E x.val b ↔ p x := by
  let _ := classStructure E
  obtain ⟨φ,hφ⟩ := hp
  let n := Fintype.card φ.freeVarFinset
  let e : φ.freeVarFinset ≃ Fin n := Fintype.equivFin _
  let f : φ.freeVarFinset → Fin (n+1) := fun a =>
    Sum.elim (fun _ => (e a).succ) (fun _ => 0) a.val
  let u : Fin n → ℕ := fun i => Sum.elim id (fun _ => 0) (e.symm i).val
  obtain ⟨b,hb⟩ := mk.2.1 n (φ.restrictFreeVar f) u
  refine ⟨b, fun x => (hb x.val).trans ((and_iff_right x.property).trans ?_)⟩
  refine Iff.trans ?_ (hφ x)
  apply BoundedFormula.realize_restrictFreeVar (v' := base E x)
  intro a
  rcases a with ⟨a,ha⟩
  cases a <;> simp [f,u,base]

theorem extV (mk : ModelsMKWithoutChoice E) {a b : V E}
    (h : ∀ z : V E, z ∈ a ↔ z ∈ b) : a = b := by
  apply Subtype.ext
  apply mk.1
  intro z
  exact ⟨fun hz => (h ⟨z,a.val,hz⟩).mp hz, fun hz => (h ⟨z,b.val,hz⟩).mpr hz⟩

def Two (z x y : V E) := ∀ u : V E, u ∈ z ↔ u = x ∨ u = y

theorem two_iff {z x y : V E} : Two z x y ↔ IsPair E z.val x.val y.val := by
  constructor
  · intro h
    refine ⟨z.property, fun u => ⟨fun hu => ?_, ?_⟩⟩
    · exact ((h ⟨u,z.val,hu⟩).mp hu).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h u
    exact (h.2 u.val).trans (or_congr Subtype.val_inj Subtype.val_inj)

theorem pairExists (mk : ModelsMKWithoutChoice E) (x y : V E) : ∃ z, Two z x y := by
  obtain ⟨z,hz⟩ := mk.2.2.1 x.val y.val x.property y.property
  exact ⟨⟨z,hz.1⟩,two_iff.mpr hz⟩

theorem pairUnique (mk : ModelsMKWithoutChoice E) {u v a b : ℕ}
    (h : IsPair E u a b) (k : IsPair E v a b) : u = v :=
  mk.1 _ _ fun x => (h.2 x).trans (k.2 x).symm

theorem components {u a b : ℕ} (h : IsOrdPair E u a b) : IsSet E a ∧ IsSet E b := by
  obtain ⟨s,t,_,h,_⟩ := h
  exact ⟨⟨t,(h.2 _).mpr (.inl rfl)⟩,⟨t,(h.2 _).mpr (.inr rfl)⟩⟩

theorem ordUnique (mk : ModelsMKWithoutChoice E) {u v x y : ℕ}
    (h : IsOrdPair E u x y) (g : IsOrdPair E v x y) : u = v := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,g⟩ := g
  obtain rfl := pairUnique mk ha hc
  obtain rfl := pairUnique mk hb hd
  exact pairUnique mk h g

theorem ordInj {z a b c d : ℕ} (h : IsOrdPair E z a b) (g : IsOrdPair E z c d) :
    a = c ∧ b = d := by
  obtain ⟨s,t,hs,ht,hz⟩ := h
  obtain ⟨u,v,hu,hv,gz⟩ := g
  have allA : ∀ x, E x z → E a x := by
    intro x hx
    rcases (hz.2 x).mp hx with rfl|rfl
    · exact (hs.2 _).mpr (.inl rfl)
    · exact (ht.2 _).mpr (.inl rfl)
  have e := (hu.2 _).mp (allA u ((gz.2 u).mpr (.inl rfl)))
  have ac := e.elim id id
  subst c
  have hb : b = a ∨ b = d := by
    have bt := (ht.2 b).mpr (.inr rfl)
    rcases (gz.2 _).mp ((hz.2 t).mpr (.inr rfl)) with e|e
    · exact .inl (((hu.2 b).mp (e ▸ bt)).elim id id)
    · exact (hv.2 b).mp (e ▸ bt)
  refine ⟨rfl,?_⟩
  rcases hb with rfl|e
  · have dv := (hv.2 d).mpr (.inr rfl)
    rcases (hz.2 _).mp ((gz.2 v).mpr (.inr rfl)) with e|e
    · exact (((hs.2 d).mp (e ▸ dv)).elim id id).symm
    · exact (((ht.2 d).mp (e ▸ dv)).elim id id).symm
  · exact e

theorem ordExists (mk : ModelsMKWithoutChoice E) (x y : V E) :
    ∃ z : V E, IsOrdPair E z.val x.val y.val := by
  obtain ⟨s,hs⟩ := pairExists mk x x
  obtain ⟨t,ht⟩ := pairExists mk x y
  obtain ⟨z,hz⟩ := pairExists mk s t
  exact ⟨z,s.val,t.val,two_iff.mp hs,two_iff.mp ht,two_iff.mp hz⟩

abbrev N (v : I → A → ℕ) (x : I → V E) := Named v (fun i => (x i).val)

theorem repTwo {x y z : I → V E} (hz : N v z) (hx : N v x) (hy : N v y) :
    Rep E v (fun i => Two (z i) (x i) (y i)) := by
  unfold Two
  apply Rep.all
  apply Rep.iff
  · exact Named.mem last hz.old
  · apply Rep.or
    · apply Named.eq <;> first | exact last | exact hx.old
    · apply Named.eq <;> first | exact last | exact hy.old

theorem repOrd {x y z : I → V E} (hz : N v z) (hx : N v x) (hy : N v y) :
    Rep E v (fun i => IsOrdPair E (z i).val (x i).val (y i).val) := by
  let r := fun i (s t : V E) => Two s (x i) (x i) ∧ Two t (x i) (y i) ∧ Two (z i) s t
  have h : Rep E v (fun i => ∃ s t, r i s t) := by
    apply Rep.ex
    apply Rep.ex
    unfold r
    apply Rep.and
    · apply repTwo
      · exact last.old
      · exact hx.old.old
      · exact hx.old.old
    · apply Rep.and
      · apply repTwo
        · exact last
        · exact hx.old.old
        · exact hy.old.old
      · apply repTwo
        · exact hz.old.old
        · exact last.old
        · exact last
  apply h.congr
  intro i
  constructor
  · rintro ⟨s,t,hs,ht,hu⟩
    exact ⟨s.val,t.val,two_iff.mp hs,two_iff.mp ht,two_iff.mp hu⟩
  · rintro ⟨s,t,hs,ht,hu⟩
    exact ⟨⟨s,hs.1⟩,⟨t,ht.1⟩,two_iff.mpr hs,two_iff.mpr ht,two_iff.mpr hu⟩

/-- MK 中对类函数的替换同时给出分离和通常的替换。 -/
theorem image (mk : ModelsMKWithoutChoice E) (a : V E) (r : V E → V E → Prop)
    (hr : ∀ {J B : Type} {w : J → B → ℕ} {x y : J → V E},
      Params w → N w x → N w y → Rep E w (fun i => r (x i) (y i)))
    (uniq : ∀ x y z, r x y → r x z → y = z) :
    ∃ b : V E, ∀ y : V E, y ∈ b ↔ ∃ x, x ∈ a ∧ r x y := by
  have hp : Rep E (base E) (fun z => ∃ x y : V E, IsOrdPair E z.val x.val y.val ∧ r x y) := by
    apply Rep.ex
    apply Rep.ex
    apply Rep.and
    · apply repOrd
      · exact selfName.old.old
      · exact last.old
      · exact last
    · exact hr params.old.old last.old last
  obtain ⟨F,hF⟩ := collect mk hp
  have rel : ∀ x y : V E, Rel E F x.val y.val ↔ r x y := by
    intro x y
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨s,t,ho,h⟩ := (hF ⟨z,F,he⟩).mp he
      obtain ⟨hs,ht⟩ := ordInj hz ho
      exact (Subtype.ext hs : x = s).symm ▸ (Subtype.ext ht : y = t).symm ▸ h
    · intro h
      obtain ⟨z,hz⟩ := ordExists mk x y
      exact ⟨z.val,hz,(hF z).mpr ⟨x,y,hz,h⟩⟩
  have hu : ∀ x y z, Rel E F x y → Rel E F x z → y = z := by
    rintro x y z h k
    obtain ⟨hx,hy⟩ := components h.choose_spec.1
    have hz := (components k.choose_spec.1).2
    exact congrArg Subtype.val (uniq ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
      ((rel _ _).mp h) ((rel _ _).mp k))
  obtain ⟨b,sb,hb⟩ := mk.2.2.2.2.2.2.2 F a.val a.property hu
  refine ⟨⟨b,sb⟩,fun y => (hb y.val).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,a.val,hx⟩,hx,(rel _ _).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x.val,hx,(rel _ _).mpr h⟩

theorem cut (mk : ModelsMKWithoutChoice E) (a : V E) (P : V E → Prop)
    (hp : ∀ {J B : Type} {w : J → B → ℕ} {x : J → V E},
      Params w → N w x → Rep E w (fun i => P (x i))) :
    ∃ b : V E, ∀ y : V E, y ∈ b ↔ y ∈ a ∧ P y := by
  obtain ⟨b,hb⟩ := image mk a (fun x y => x = y ∧ P x)
    (by
      intro J B w x y hw hx hy
      exact (Named.eq (x := x) (y := y) hx hy).and (hp hw hx))
    (fun _ _ _ g h => g.1.symm.trans h.1)
  exact ⟨b, fun y => (hb y).trans (by simp)⟩

theorem dSeparation (mk : ModelsMKWithoutChoice E) (a : V E) (P : V E → Prop)
    (d : Bk.D₁ P) : ∃ b : V E, ∀ z : V E, z ∈ b ↔ z ∈ a ∧ P z := by
  have t : Bk.DT (Bk.Ctx.nil (V E)).more (fun i => i.2) := .var (.inl rfl)
  obtain ⟨φ,hφ⟩ := (d t).compile (Bk.names_nil (V E)).more
  apply cut mk
  intro J B w x hw hx
  refine (represent φ (fun i => Bk.extendEnv id (x i)) ?_).congr
    (fun i => hφ ((),x i))
  rintro (_|a)
  · exact hx
  · exact hw a.val

theorem dReplacement (mk : ModelsMKWithoutChoice E) (a : V E) (f : V E → V E)
    (d : Bk.T₁ f) : ∃ b : V E, ∀ z : V E, z ∈ b ↔ ∃ x, x ∈ a ∧ z = f x := by
  have t : Bk.DT (Bk.Ctx.nil (V E)).more (fun i => i.2) := .var (.inl rfl)
  obtain ⟨φ,hφ⟩ := (d t).compile (Bk.names_nil (V E)).more
  apply image mk a (fun x y => y = f x) _ (fun _ _ _ h g => h.trans g.symm)
  intro J B w x y hw hx hy
  refine (represent φ (fun i => Bk.extendEnv (Bk.extendEnv id (x i)) (y i)) ?_).congr
    (fun i => hφ ((),x i) (y i))
  rintro (_|(_|a))
  · exact hy
  · exact hx
  · exact hw a.val

theorem hasEmpty (mk : ModelsMKWithoutChoice E) : ∃ e : V E, IsEmptySet E e.val := by
  obtain ⟨a,_,⟨e,he,_⟩,_⟩ := mk.2.2.2.2.2.1
  exact ⟨⟨e,he.1⟩,he⟩

abbrev model (mk : ModelsMKWithoutChoice E) : Bk.ZF (V E) where
  toMembership := setMem
  extensionality := extV mk
  empty := (hasEmpty mk).choose
  empty_ax z := (hasEmpty mk).choose_spec.2 z.val
  pairing := pairExists mk
  union_ax := by
    intro a
    obtain ⟨b,hb,h⟩ := mk.2.2.2.1 a.val a.property
    refine ⟨⟨b,hb⟩, fun z => (h z.val).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,hy,hz⟩
      exact ⟨⟨y,a.val,hy⟩,hy,hz⟩
    · rintro ⟨y,hy,hz⟩
      exact ⟨y.val,hy,hz⟩
  power := by
    intro a
    obtain ⟨b,hb,h⟩ := mk.2.2.2.2.1 a.val a.property
    refine ⟨⟨b,hb⟩, fun z => (h z.val).trans ⟨?_,?_⟩⟩
    · exact fun hz w => hz.2 w.val
    · exact fun hz => ⟨z.property, fun w hw => hz ⟨w,z.val,hw⟩ hw⟩
  infinity := by
    obtain ⟨a,sa,⟨e,he,ha⟩,ind⟩ := mk.2.2.2.2.2.1
    have eq : (hasEmpty mk).choose.val = e := mk.1 _ _ fun x =>
      iff_of_false ((hasEmpty mk).choose_spec.2 x) (he.2 x)
    refine ⟨⟨a,sa⟩, show E (hasEmpty mk).choose.val a from eq.symm ▸ ha,?_⟩
    intro x hx
    obtain ⟨y,hy,hy'⟩ := ind x.val hx
    exact ⟨⟨y,hy.1⟩,hy',fun z => (hy.2 z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩
  regular := by
    intro a ha
    have hn : ∃ x, E x a.val := by
      by_contra! h
      exact ha (extV mk fun z => iff_of_false (h z.val) ((hasEmpty mk).choose_spec.2 _))
    obtain ⟨x,hx,h⟩ := mk.2.2.2.2.2.2.1 a.val hn
    exact ⟨⟨x,a.val,hx⟩,hx,fun z hz hza => h z.val hza hz⟩
  separate := dSeparation mk
  replace := dReplacement mk

class Laws (E : ℕ → ℕ → Prop) : Prop where
  mkTheory : ModelsMKWithoutChoice E

variable [Laws E]
instance : Bk.ZF (V E) := model Laws.mkTheory

open Bk (app graph op up mem_up mem_succ op_inj mem_graph isFun_graph app_graph
  ifSet ifSet_pos ifSet_neg T₁ DT DP)

theorem isUp (x y : V E) : IsPair E (up x y).val x.val y.val :=
  two_iff.mp (fun _ => mem_up)

theorem isOp (x y : V E) : IsOrdPair E (op x y).val x.val y.val :=
  ⟨_,_,isUp x x,isUp x y,isUp _ _⟩

theorem ordEq {z x y : V E} (h : IsOrdPair E z.val x.val y.val) : z = op x y :=
  Subtype.ext (ordUnique Laws.mkTheory h (isOp _ _))

theorem relOp {F x y : V E} : Rel E F.val x.val y.val ↔ op x y ∈ F := by
  constructor
  · rintro ⟨z,hz,h⟩
    have eq : z = (op x y).val := ordUnique Laws.mkTheory hz (isOp x y)
    exact (show E (op x y).val F.val from eq ▸ h)
  · exact fun h => ⟨_,isOp x y,h⟩

omit [Laws E] in
theorem relSets {F x y : ℕ} (h : Rel E F x y) : IsSet E x ∧ IsSet E y :=
  components h.choose_spec.1

/-- 一个集合上的类自映射的图被其二重幂集所界。 -/
theorem smallGraph {j : ℕ} {M : V E} (h : IsFun E j M.val M.val) : IsSet E j := by
  obtain ⟨a,ha⟩ := cut Laws.mkTheory (Bk.pow (Bk.pow M)) (fun z => E z.val j)
    (by intro J B w x hw hx; exact Named.mem hx (hw j))
  have eq : j = a.val := by
    apply (Laws.mkTheory (E := E)).1
    intro z
    constructor
    · intro hz
      obtain ⟨x,y,hx,hy,ho⟩ := h.1 z hz
      let u : V E := ⟨x,M.val,hx⟩
      let v : V E := ⟨y,M.val,hy⟩
      let t : V E := ⟨z,j,hz⟩
      have et : t = op u v := ordEq ho
      exact (ha t).mpr ⟨et.symm ▸ Bk.op_mem_pow (x := u) (y := v) hx hy,hz⟩
    · intro hz
      exact ((ha ⟨z,a.val,hz⟩).mp hz).2
  exact eq.symm ▸ a.property

theorem funIn {F X Y : V E} (h : IsFun E F.val X.val Y.val) : Bk.IsFun F X Y := by
  have ev : ∀ x : V E, x ∈ X → app F x ∈ Y ∧
      ∀ y, op x y ∈ F ↔ y = app F x := by
    intro x hx
    obtain ⟨y,hy,uniq⟩ := h.2 x.val hx
    let b : V E := ⟨y,(relSets hy).2⟩
    have hb : op x b ∈ F := relOp.mp hy
    have u : ∀ t : V E, op x t ∈ F → t = b :=
      fun t ht => Subtype.ext (uniq t.val (relOp.mpr ht))
    have e : app F x = b := Bk.desc_eq (p := fun t => op x t ∈ F) hb u
    rw [e]
    obtain ⟨c,d,_,hd,ho⟩ := h.1 _ hb
    have eq : b.val = d := (ordInj (isOp x b) ho).2
    exact ⟨show E b.val Y.val from eq.symm ▸ hd,fun t => ⟨u t,fun et => et.symm ▸ hb⟩⟩
  refine ⟨Bk.ext fun z => ?_, fun x hx => (ev x hx).1⟩
  rw [mem_graph (by intro Γ t ht; exact Bk.app_df (.par _) ht)]
  constructor
  · intro hz
    obtain ⟨x,y,hx,hy,ho⟩ := h.1 z.val hz
    let u : V E := ⟨x,X.val,hx⟩
    let v : V E := ⟨y,Y.val,hy⟩
    have e : z = op u v := ordEq ho
    exact ⟨u,hx,e.trans (congrArg (op u) (((ev u hx).2 v).mp (e ▸ hz)))⟩
  · rintro ⟨x,hx,rfl⟩
    exact ((ev x hx).2 _).mpr rfl

theorem funOut {F X Y : V E} (h : Bk.IsFun F X Y) : IsFun E F.val X.val Y.val := by
  constructor
  · intro z hz
    let t : V E := ⟨z,F.val,hz⟩
    obtain ⟨x,hx,he⟩ := h.mem.mp (show t ∈ F from hz)
    refine ⟨x.val,(app F x).val,hx,h.app hx,?_⟩
    change IsOrdPair E t.val _ _
    rw [he]
    exact isOp _ _
  · intro x hx
    let u : V E := ⟨x,X.val,hx⟩
    refine ⟨(app F u).val, (relOp (x := u)).mpr (h.op_mem.mpr ⟨hx,rfl⟩),?_⟩
    intro y hy
    let v : V E := ⟨y,(relSets hy).2⟩
    exact congrArg Subtype.val (h.op_mem.mp ((relOp (x := u) (y := v)).mp hy)).2

theorem evalRel {F X Y : V E} (h : Bk.IsFun F X Y) {x : V E} (hx : x ∈ X) {y : ℕ} :
    Rel E F.val x.val y ↔ y = (app F x).val := by
  constructor
  · intro hy
    let v : V E := ⟨y,(relSets hy).2⟩
    exact congrArg Subtype.val (h.op_mem.mp ((relOp (y := v)).mp hy)).2
  · intro e
    rw [e]
    exact relOp.mpr (h.op_mem.mpr ⟨hx,rfl⟩)

theorem transIn {M : V E} (h : IsTransitive E M.val) : Bk.TransSet M :=
  fun x hx y hy => h x.val hx y.val hy

theorem transOut {M : V E} (h : Bk.TransSet M) : IsTransitive E M.val :=
  fun x hx y hy => h ⟨x,M.val,hx⟩ hx ⟨y,x,hy⟩ hy

theorem ordIn {k : V E} (h : IsOrdinal E k.val) : Bk.Ord k :=
  ⟨transIn h.2.1, fun x hx => transIn (h.2.2 x.val hx)⟩

/- 在内部的 ω 中选取标准变量编号。 -/
def numeral (E : ℕ → ℕ → Prop) [Laws E] : ℕ → V E
  | 0 => ∅
  | n + 1 => Bk.succ (numeral E n)

theorem isSucc (x : V E) : IsSucc E (Bk.succ x).val x.val := by
  refine ⟨(Bk.succ x).property, fun y => ⟨?_,?_⟩⟩
  · intro hy
    let t : V E := ⟨y,_,hy⟩
    exact (mem_succ.mp (show t ∈ Bk.succ x from hy)).imp id (congrArg Subtype.val)
  · rintro (hy|rfl)
    · exact mem_succ.mpr (.inl (show (⟨y,_,hy⟩ : V E) ∈ x from hy))
    · exact Bk.self_mem_succ x

theorem numeralSpec (n : ℕ) : IsNumeral E n (numeral E n).val := by
  induction n with
  | zero => exact (hasEmpty (Laws.mkTheory (E := E))).choose_spec
  | succ n ih => exact ⟨_,ih,isSucc _⟩

theorem numeralMem {w : V E} (hw : IsOmega E w.val) (n : ℕ) : numeral E n ∈ w := by
  induction n with
  | zero =>
    obtain ⟨e,he,hew⟩ := hw.2.1.1
    have hs : IsEmptySet E (numeral E 0).val := numeralSpec 0
    have eq : e = (numeral E 0).val := (Laws.mkTheory (E := E)).1 _ _
      fun y => iff_of_false (he.2 y) (hs.2 y)
    exact (show E (numeral E 0).val w.val from eq ▸ hew)
  | succ n ih =>
    obtain ⟨s,hs,hsw⟩ := hw.2.1.2 _ ih
    have eq : s = (Bk.succ (numeral E n)).val := (Laws.mkTheory (E := E)).1 _ _
      fun y => (hs.2 y).trans ((isSucc _).2 y).symm
    exact (show E (Bk.succ (numeral E n)).val w.val from eq ▸ hsw)

def code (n : ℕ) (a b : V E) := op (numeral E n) (op a b)
theorem codeSpec (n : ℕ) (a b : V E) : IsCode E n (code n a b).val a.val b.val :=
  ⟨_,_,numeralSpec n,isOp a b,isOp _ _⟩

variable {w M s t i j a b c : V E} {T : ℕ}

theorem assign (h : Bk.IsFun s w M) : IsAssignment E w.val M.val s.val :=
  ⟨s.property,funOut h⟩

/-- 改变一个变量，并用替换得到的图作为新赋值。 -/
theorem update (hs : Bk.IsFun s w M) (hi : i ∈ w) {x : V E} (hx : x ∈ M) :
    ∃ t, Bk.IsFun t w M ∧ AgreeOff E w.val s.val t.val i.val ∧ app t i = x := by
  let f := fun u : V E => ifSet (u = i) x (app s u)
  have df : T₁ f := by
    intro Γ u hu
    exact Bk.ifSet_df (.eq hu (.par i)) (.par x) (Bk.app_df (.par s) hu)
  have ht : Bk.IsFun (graph w f) w M := by
    apply isFun_graph df
    intro u hu
    unfold f
    by_cases e : u = i
    · rwa [ifSet_pos e]
    · rw [ifSet_neg e]
      exact hs.app hu
  refine ⟨_,ht,?_,(app_graph df hi).trans (ifSet_pos rfl)⟩
  intro k hk hki y
  let u : V E := ⟨k,w.val,hk⟩
  have hu : u ∈ w := hk
  have ne : u ≠ i := fun e => hki (congrArg Subtype.val e)
  change Rel E s.val u.val y ↔ Rel E (graph w f).val u.val y
  rw [evalRel hs hu,evalRel ht hu,app_graph df hu]
  unfold f
  rw [ifSet_neg ne]

theorem agree (hs : Bk.IsFun s w M) (ht : Bk.IsFun t w M)
    (h : AgreeOff E w.val s.val t.val i.val) (ha : a ∈ w) (hne : a ≠ i) :
    app t a = app s a := by
  have e := (h a.val ha (fun eq => hne (Subtype.ext eq)) (app s a).val).mp
    ((evalRel hs ha).mpr rfl)
  exact Subtype.ext ((evalRel ht ha).mp e).symm

/-- 这里只要求一个标准公式有正确的内部编码，不对非标准公式作外部归纳。 -/
def Express (w M : V E) (T : ℕ) (P : V E → Prop) : Prop :=
  ∃ c : V E, IsFormulaCode E w.val c.val ∧ ∀ s, Bk.IsFun s w M → (Rel E T c.val s.val ↔ P s)

variable {P Q : V E → Prop}

theorem memExpr (ht : IsSatisfaction E w.val M.val T) (ha : a ∈ w) (hb : b ∈ w) :
    Express w M T (fun s => app s a ∈ app s b) := by
  refine ⟨code 0 a b,fun _ atms _ _ => atms _ _ _ ha hb (.inl (codeSpec 0 a b)),?_⟩
  intro s hs
  refine ((ht _ (assign hs)).1 _ _ _ ha hb (codeSpec 0 a b)).trans ?_
  simp only [evalRel hs ha,evalRel hs hb]
  change (∃ x y, x = _ ∧ y = _ ∧ E x y) ↔ E _ _
  simp

theorem eqExpr (ht : IsSatisfaction E w.val M.val T) (ha : a ∈ w) (hb : b ∈ w) :
    Express w M T (fun s => app s a = app s b) := by
  refine ⟨code 1 a b,fun _ atms _ _ => atms _ _ _ ha hb (.inr (codeSpec 1 a b)),?_⟩
  intro s hs
  refine ((ht _ (assign hs)).2.1 _ _ _ ha hb (codeSpec 1 a b)).trans ?_
  simp only [evalRel hs ha,evalRel hs hb,exists_eq_left,Subtype.val_inj]

theorem Express.imp (hp : Express w M T P) (hq : Express w M T Q)
    (ht : IsSatisfaction E w.val M.val T) : Express w M T (fun s => P s → Q s) := by
  obtain ⟨a,ha,pa⟩ := hp
  obtain ⟨b,hb,pb⟩ := hq
  refine ⟨code 2 a b,fun X m f g => f _ _ _ (ha X m f g) (hb X m f g) (codeSpec 2 a b),?_⟩
  intro s hs
  exact ((ht _ (assign hs)).2.2.1 _ _ _ ha hb (codeSpec 2 a b)).trans
    (imp_congr (pa s hs) (pb s hs))

theorem Express.or (hp : Express w M T P) (hq : Express w M T Q)
    (ht : IsSatisfaction E w.val M.val T) : Express w M T (fun s => P s ∨ Q s) := by
  have h : (fun s => P s ∨ Q s) = (fun s => (P s → Q s) → Q s) := by
    funext s
    apply propext
    tauto
  rw [h]
  exact (hp.imp hq ht).imp hq ht

theorem Express.all (hp : Express w M T P) (ht : IsSatisfaction E w.val M.val T)
    (hi : i ∈ w) (R : V E → V E → Prop)
    (hR : ∀ s t, Bk.IsFun s w M → Bk.IsFun t w M → AgreeOff E w.val s.val t.val i.val →
      (P t ↔ R s (app t i))) : Express w M T (fun s => ∀ x, x ∈ M → R s x) := by
  obtain ⟨c,hc,pc⟩ := hp
  refine ⟨code 3 i c,fun X m f g => g _ _ _ hi (hc X m f g) (codeSpec 3 i c),?_⟩
  intro s hs
  refine ((ht _ (assign hs)).2.2.2 _ _ _ hi hc (codeSpec 3 i c)).trans ⟨?_,?_⟩
  · intro h x hx
    obtain ⟨t,ft,hst,e⟩ := update hs hi hx
    exact e ▸ (hR s t hs ft hst).mp ((pc t ft).mp (h _ (assign ft) hst))
  · intro h u hu he
    let t : V E := ⟨u,hu.1⟩
    have ft : Bk.IsFun t w M := funIn hu.2
    exact (pc t ft).mpr ((hR s t hs ft he).mpr (h _ (ft.app hi)))

theorem topExpr (ht : IsSatisfaction E w.val M.val T) (ha : a ∈ w) (hi : i ∈ w)
    (ne : a ≠ i) : Express w M T (fun s => Bk.Top M (app s a)) := by
  have hp := (memExpr ht ha hi).imp (memExpr ht hi hi) ht
  apply hp.all ht hi (fun s x => app s a ∉ x)
  intro s t hs ft he
  rw [agree hs ft he ha ne]
  exact imp_congr Iff.rfl (iff_false_intro (Bk.mem_not_self _))

theorem pairExpr (ht : IsSatisfaction E w.val M.val T) (ha : a ∈ w) (hb : b ∈ w)
    (hc : c ∈ w) (hi : i ∈ w) (na : a ≠ i) (nb : b ≠ i) (nc : c ≠ i) :
    Express w M T (fun s => ∀ z, z ∈ M → z ∈ app s c → z = app s a ∨ z = app s b) := by
  have hp := (memExpr ht hi hc).imp ((eqExpr ht hi ha).or (eqExpr ht hi hb) ht) ht
  apply hp.all ht hi (fun s z => z ∈ app s c → z = app s a ∨ z = app s b)
  intro s t hs ft he
  rw [agree hs ft he ha na,agree hs ft he hb nb,agree hs ft he hc nc]

/-- 用集合函数的取值书写题设的赋值传送条件。 -/
def Preserves (w M j : V E) (T : ℕ) :=
  ∀ c s t : V E, IsFormulaCode E w.val c.val → Bk.IsFun s w M → Bk.IsFun t w M →
    (∀ u, u ∈ w → app t u = app j (app s u)) → (Rel E T c.val s.val ↔ Rel E T c.val t.val)

theorem transport (fj : Bk.IsFun j M M) (hp : Preserves w M j T)
    (ha : a ∈ w) (hb : b ∈ w) (hc : c ∈ w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (R : V E → V E → V E → Prop)
    (hr : Express w M T (fun s => R (app s a) (app s b) (app s c)))
    {x y z : V E} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    R x y z ↔ R (app j x) (app j y) (app j z) := by
  let f := fun u : V E => ifSet (u = a) x (ifSet (u = b) y z)
  have df : T₁ f := by
    intro Γ u h
    exact Bk.ifSet_df (.eq h (.par a)) (.par x)
      (Bk.ifSet_df (.eq h (.par b)) (.par y) (.par z))
  let s := graph w f
  have fs : Bk.IsFun s w M := by
    apply isFun_graph df
    intro u _
    unfold f
    by_cases h : u = a
    · rwa [ifSet_pos h]
    rw [ifSet_neg h]
    by_cases k : u = b
    · rwa [ifSet_pos k]
    · rwa [ifSet_neg k]
  have ea : app s a = x := (app_graph df ha).trans (ifSet_pos rfl)
  have eb : app s b = y := (app_graph df hb).trans
    ((ifSet_neg (Ne.symm ab)).trans (ifSet_pos rfl))
  have ec : app s c = z := (app_graph df hc).trans
    ((ifSet_neg (Ne.symm ac)).trans (ifSet_neg (Ne.symm bc)))
  let g := fun u => app j (app s u)
  have dg : T₁ g := by
    intro Γ u h
    exact Bk.app_df (.par j) (Bk.app_df (.par s) h)
  let t := graph w g
  have ft : Bk.IsFun t w M := isFun_graph dg fun _ hu => fj.app (fs.app hu)
  have et : ∀ u, u ∈ w → app t u = app j (app s u) := fun _ hu => app_graph dg hu
  obtain ⟨d,hd,pd⟩ := hr
  have e := (pd s fs).symm.trans ((hp d s t hd fs ft et).trans (pd t ft))
  change R (app s a) (app s b) (app s c) ↔ R (app t a) (app t b) (app t c) at e
  rwa [et _ ha,et _ hb,et _ hc,ea,eb,ec] at e

theorem numNe {u v : ℕ} (h : u < v) : numeral E u ≠ numeral E v := by
  have hu : numeral E u ∈ numeral E v := by
    induction v with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ v ih =>
      rw [numeral,mem_succ]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with k|k
      · exact .inl (ih k)
      · exact .inr (congrArg (numeral E) k)
  exact fun e => Bk.mem_not_self _ (e ▸ hu : numeral E v ∈ numeral E v)

theorem fragment (tr : Bk.TransSet M) (el : IsElementary E j.val M.val) :
    Bk.Fragment M j := by
  obtain ⟨hj,W,T,hW,ht,he⟩ := el
  let w : V E := ⟨W,hW.1⟩
  have fj : Bk.IsFun j M M := funIn hj
  have hp : Preserves w M j T := by
    intro c s t hc fs ft et
    apply he _ _ _ hc (assign fs) (assign ft)
    intro u x y hu hx hy
    let d : V E := ⟨u,W,hu⟩
    have hd : d ∈ w := hu
    have ex := (evalRel fs hd).mp hx
    subst x
    have ey := (evalRel fj (fs.app hd)).mp hy
    exact (evalRel ft hd).mpr (ey.trans (congrArg Subtype.val (et d hd).symm))
  have hw : IsOmega E w.val := hW
  have st : IsSatisfaction E w.val M.val T := ht
  have ha := numeralMem hw 0
  have hb := numeralMem hw 1
  have hc := numeralMem hw 2
  have hi := numeralMem hw 3
  have move := transport fj hp ha hb hc (numNe (by decide)) (numNe (by decide)) (numNe (by decide))
  have mem : ∀ {x y : V E}, x ∈ M → y ∈ M → (x ∈ y ↔ app j x ∈ app j y) :=
    fun hx hy => move (fun x y _ => x ∈ y) (memExpr st ha hb) hx hy hx
  refine ⟨fj,mem,?_,?_,?_⟩
  · intro x y hx hy
    exact move (fun x y _ => x = y) (eqExpr st ha hb) hx hy hx
  · intro x hx
    exact (move (fun x _ _ => Bk.Top M x) (topExpr st ha hi (numNe (by decide))) hx hx hx).mp
  · intro x y hu
    obtain ⟨hx,hy⟩ := Bk.up_parts tr hu
    have pairTest := pairExpr st ha hb hc hi (numNe (by decide)) (numNe (by decide))
      (numNe (by decide))
    have sub := (move (fun x y u => ∀ z, z ∈ M → z ∈ u → z = x ∨ z = y)
      pairTest hx hy hu).mp (fun _ _ => mem_up.mp)
    apply Bk.ext
    intro z
    rw [mem_up]
    constructor
    · exact fun h => sub z (tr _ (fj.app hu) _ h) h
    · rintro (rfl|rfl)
      · exact (mem hx hu).mp (mem_up.mpr (.inl rfl))
      · exact (mem hy hu).mp (mem_up.mpr (.inr rfl))

/-- 对所有传递类的要求蕴涵集合域的弱 proto-Berkeley 条件。 -/
theorem weak {k : V E} (h : IsClassBerkeley E k.val) : Bk.WeakProto k := by
  obtain ⟨card,⟨a,ha⟩,ber⟩ := h
  refine ⟨ordIn card.1,?_⟩
  intro M tr hk
  obtain ⟨J,m,el,crit,_,hm⟩ := ber M.val (transOut tr) hk a ha
  let j : V E := ⟨J,smallGraph el.1⟩
  let c : V E := ⟨m,k.val,hm⟩
  have hc : c ∈ M := tr k hk c hm
  have f : Bk.Fragment M j := fragment tr el
  refine ⟨j,c,f,⟨ordIn crit.1,?_,?_⟩,hm,trivial⟩
  · obtain ⟨y,hy,hn⟩ := crit.2.1
    exact fun e => hn (((evalRel f.selfMap hc).mp hy).trans (congrArg Subtype.val e))
  · intro x hx
    exact Subtype.ext ((evalRel f.selfMap (tr c hc x hx)).mp (crit.2.2 x.val hx)).symm

end
end Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507371.main) := by
  rintro ⟨E,mk,k,hk⟩
  let _ : Bridge.Laws E := ⟨mk⟩
  let d : Bridge.V E := ⟨k,hk.1.1.1⟩
  exact Bk.no_weak_proto d (Bridge.weak (k := d) hk)
