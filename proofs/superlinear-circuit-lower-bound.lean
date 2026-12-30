import OMAStatements.S_superlinear_circuit_lower_bound

/- 超线性电路下界
电路、符号和、对角化与网络压缩改编自 Anthropic 的 Claude 所作 note 000139
及同仓库 note 000017 的 Shared 数学库，按 CC0 1.0 使用。
https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000139-p-needs-superlinear-circuits
有限分布与有界循环编译器沿用 monotone-circuit-truly-exponential 中的改写
（编译器源自 note 000153），这里扩展为逐位输出一个等长串。

阅读顺序可从末尾 Conclusion 开始。我们只使用一个查表函数。当 p 为正时，
在长度 4p·2^p 的输入中交错放置宽度标记、行号、查询地址和表项。
前 p·2^p 个输出位是全部查询结果。若每个充分长的输入长度都有线性电路，
则查表以及平移检验都可以批量低成本完成。这会给出 Halving，与对角化矛盾。
-/

noncomputable section
namespace Complexity

abbrev F2 : Type := ZMod 2

class Bits (α : Type) : Type 1 where

  Idx : Type
  [finite : Finite Idx]

  bit : Idx → α → F2

export Bits (Idx bit)
instance {α : Type} [Bits α] : Finite (Idx α) := Bits.finite

instance : Bits F2 := ⟨Unit,fun _ b => b⟩
instance : Bits Bool := ⟨Unit,fun _ b => if b then 1 else 0⟩
instance {α β : Type} [Bits α] [Bits β] : Bits (α × β) :=
  ⟨Idx α ⊕ Idx β,Sum.elim (fun i x => bit i x.1) (fun i x => bit i x.2)⟩

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i,Bits (α i)] : Bits (∀ i,α i) :=
  ⟨Σ i,Idx (α i),fun p x => bit p.2 (x p.1)⟩
instance : Bits Unit := ⟨Empty,fun i => i.elim⟩
instance {m n α : Type} [Finite m] [Finite n] [Bits α] : Bits (Matrix m n α) := inferInstanceAs (Bits (m → n → α))

def len (α : Type) [Bits α] : ℕ := Nat.card (Idx α)

def inputs (α : Type) [Bits α] : Set (α → F2) := Set.range bit ∪ Set.range fun c _ => c

inductive AddGates {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : AddGates A 0 A
  | gate {n : ℕ} {S : Set (X → F2)} {a b : X → F2} (op : F2 → F2 → F2) :
      AddGates A n S → a ∈ S → b ∈ S → AddGates A (n + 1) (insert (fun x => op (a x) (b x)) S)

def HasCirc {α β : Type} [Bits α] [Bits β] (f : α → β) (s : ℕ) : Prop :=
  ∃ n ≤ s,∃ S,AddGates (inputs α) n S ∧ ∀ j,(fun x => bit j (f x)) ∈ S

end Complexity
end

noncomputable section
class BitType (B : Type) where

  toBool : B ≃ Bool

instance : BitType Bool := ⟨Equiv.refl _⟩
instance : BitType (ZMod 2) := ⟨fun b => b = 1,fun b => if b then 1 else 0,by decide,by decide⟩

variable {ι : Type*} {B : Type} [BitType B]

def bitSign (b : B) : ℝ := if BitType.toBool b then -1 else 1

variable {κ : Type*}
open Finset
def BitType.not (b : B) : B := BitType.toBool.symm (!BitType.toBool b)

theorem BitType.eq_or_eq_not (a b : B) : a = b ∨ a = BitType.not b := by
  rw [← BitType.toBool.injective.eq_iff,BitType.not,Equiv.eq_symm_apply]
  cases BitType.toBool a <;> cases BitType.toBool b <;> simp
theorem bitSign_eq_or (b : B) : bitSign b = 1 ∨ bitSign b = -1 := by
  unfold bitSign
  split_ifs <;> simp
@[simp] theorem bitSign_mul_self (b : B) : bitSign b*bitSign b = 1 := by rcases bitSign_eq_or b with h | h <;> simp [h]
@[simp] theorem bitSign_bitNot (b : B) : bitSign (BitType.not b) = -bitSign b := by
  simp only [bitSign,BitType.not,Equiv.apply_symm_apply]
  cases BitType.toBool b <;> simp
theorem bitSign_mul_bitSign [DecidableEq B] (a b : B) : bitSign a*bitSign b = if a = b then 1 else -1 := by
  split_ifs with h
  · rw [h,bitSign_mul_self]
  · rw [(BitType.eq_or_eq_not a b).resolve_left h,bitSign_bitNot,neg_mul,bitSign_mul_self]

theorem bitSign_zmod (b : ZMod 2) : bitSign b = if b = 1 then -1 else 1 := by
  show (if decide (b = 1) = true then (-1 : ℝ) else 1) = _
  simp only [decide_eq_true_eq]
@[simp] theorem bitSign_zero : bitSign (0 : ZMod 2) = 1 := by rw [bitSign_zmod,if_neg (by decide)]
@[simp] theorem bitSign_one : bitSign (1 : ZMod 2) = -1 := by rw [bitSign_zmod,if_pos rfl]
theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a*bitSign b := by
  rw [bitSign_mul_bitSign,bitSign_zmod]
  simp only [(by decide : ∀ a b : ZMod 2,a + b = 1 ↔ ¬a = b),ite_not]
namespace Superlinear
open Complexity
abbrev Word (w : ℕ) : Type := Fin w → F2

def signedValue (b : F2 × F2) : ℝ := if b.1 = 0 then 0 else bitSign b.2

def lookups (p m : ℕ) : (Word p → F2 × F2) × (Word m → Word p) → ℝ
  | (table,address) => ∏ i,signedValue (table (address i))

open Classical in

def translations (p S : ℕ) : Word p × (Fin S → Word p → F2) × (Fin S → Word p → F2) → ℝ
  | (g,x,y) => if ∀ ι f,y ι (f + g) = x ι f then 1 else 0

end Superlinear
end

noncomputable section
namespace Complexity

theorem F2.eq_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by decide +revert
theorem F2.eq_one_of_ne_zero {c : F2} (h : c ≠ 0) : c = 1 := (F2.eq_zero_or_one c).resolve_left h
theorem F2.eq_ite (a : F2) : a = if a = 1 then 1 else 0 := by decide +revert

theorem F2.ite_eq (a b : F2) [Decidable (a = b)] : (if a = b then 1 else 0 : F2) = a + b + 1 := by
  have key : ∀ a b : F2,(if a = b then 1 else 0 : F2) = a + b + 1 := by decide
  convert key a b

theorem F2.cast_val {R : Type} [AddMonoidWithOne R] (b : F2) : (b.val : R) = if b = 1 then 1 else 0 := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [ZMod.val_one]

theorem F2.prod_eq_ite {ι : Type} (s : Finset ι) (f : ι → F2) {c : Prop} [Decidable c] (h : c ↔ ∀ i ∈ s,f i = 1) :
    (if c then 1 else 0) = ∏ i ∈ s,f i := by
  split_ifs with hc
  · exact (Finset.prod_eq_one (h.1 hc)).symm
  · obtain ⟨i,hi,hne⟩ : ∃ i ∈ s,f i ≠ 1 := by simpa [h] using hc
    exact (Finset.prod_eq_zero hi ((F2.eq_zero_or_one _).resolve_right hne)).symm

theorem F2.prod_add_add_one {ι : Type} [Fintype ι] (x v : ι → F2) [Decidable (x = v)] :
    ∏ i,(x i + v i + 1) = if x = v then 1 else 0 :=
  (F2.prod_eq_ite _ _ (by simp [← F2.ite_eq,funext_iff])).symm

section Module
variable {M : Type} [AddCommGroup M] [Module F2 M]

theorem F2.module_add_self (x : M) : x + x = 0 := ZModModule.add_self x

abbrev F2.linearMap {N : Type} [AddCommGroup N] [Module F2 N] (φ : M →+ N) : M →ₗ[F2] N := φ.toZModLinearMap 2

theorem add_add_cancel_right (x y : M) : x + y + y = x := by rw [add_assoc,F2.module_add_self,add_zero]

theorem add_add_cancel_left (x y : M) : x + (x + y) = y := by rw [← add_assoc,F2.module_add_self,zero_add]

end Module

end Complexity
end

noncomputable section
namespace Complexity

variable {α β γ : Type}

noncomputable instance [Bits α] : Fintype (Idx α) := Fintype.ofFinite _

def bits [Bits α] (x : α) : Idx α → F2 := fun i => bit i x

abbrev Bits.comap [Bits β] (e : α → β) : Bits α := ⟨Idx β,fun i x => bit i (e x)⟩

class Faithful (α : Type) [Bits α] : Prop where
  inj : Function.Injective (bits : α → Idx α → F2)

class LinearBits (α : Type) [AddCommGroup α] [Bits α] : Prop extends Faithful α where
  bit_add : ∀ (i : Idx α) (x y : α),bit i (x + y) = bit i x + bit i y
  surj : Function.Surjective (bits : α → Idx α → F2)

instance : LinearBits F2 :=
  { inj := fun _ _ h => congrFun h (),bit_add := fun _ _ _ => rfl,surj := fun v => ⟨v (),rfl⟩ }

instance : Faithful Unit := ⟨fun _ _ _ => rfl⟩
instance : Faithful Bool := ⟨fun a b h => by
  have h : (if a then (1 : F2) else 0) = if b then 1 else 0 := congrFun h ()
  revert h
  cases a <;> cases b <;> decide⟩
instance [Bits α] [Bits β] [Faithful α] [Faithful β] : Faithful (α × β) :=
  ⟨fun _ _ h => Prod.ext (Faithful.inj (funext fun i => congrFun h (.inl i)))
    (Faithful.inj (funext fun i => congrFun h (.inr i)))⟩

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i,Bits (α i)] [∀ i,Faithful (α i)] : Faithful (∀ i,α i) :=
  ⟨fun _ _ h => funext fun i => Faithful.inj (funext fun j => congrFun h ⟨i,j⟩)⟩

instance [AddCommGroup α] [AddCommGroup β] [Bits α] [Bits β] [LinearBits α] [LinearBits β] :
    LinearBits (α × β) :=
  { bit_add := by
      rintro (i | i) x y
      · exact LinearBits.bit_add i x.1 y.1
      · exact LinearBits.bit_add i x.2 y.2
    surj := fun v => by
      obtain ⟨a,ha⟩ := LinearBits.surj (α := α) fun i => v (.inl i)
      obtain ⟨b,hb⟩ := LinearBits.surj (α := β) fun i => v (.inr i)
      refine ⟨(a,b),funext ?_⟩
      rintro (i | i)
      · exact congrFun ha i
      · exact congrFun hb i }

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i,AddCommGroup (α i)] [∀ i,Bits (α i)] [∀ i,LinearBits (α i)] :
    LinearBits (∀ i,α i) :=
  { bit_add := fun p x y => LinearBits.bit_add p.2 (x p.1) (y p.1)
    surj := fun v => by
      choose a ha using fun i => LinearBits.surj (α := α i) fun j => v ⟨i,j⟩
      exact ⟨a,funext fun p => congrFun (ha p.1) p.2⟩ }

@[simp] theorem len_F2 : len F2 = 1 := Nat.card_unique (α := Unit)
@[simp] theorem len_bool : len Bool = 1 := Nat.card_unique (α := Unit)
@[simp] theorem len_unit : len Unit = 0 := Nat.card_of_isEmpty (α := Empty)
@[simp] theorem len_prod [Bits α] [Bits β] : len (α × β) = len α + len β := Nat.card_sum (α := Idx α) (β := Idx β)
@[simp] theorem len_fun {ι : Type} [Fintype ι] [Bits α] : len (ι → α) = Fintype.card ι*len α := by
  have : len (ι → α) = ∑ _ : ι,len α := Nat.card_sigma (β := fun _ : ι => Idx α)
  simpa using this

theorem card_idx [Bits α] : Fintype.card (Idx α) = len α := Nat.card_eq_fintype_card.symm
noncomputable def bitsEquiv (α : Type) [AddCommGroup α] [Bits α] [LinearBits α] : α ≃+ (Idx α → F2) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' bits fun x y => funext fun i => LinearBits.bit_add i x y)
    ⟨Faithful.inj,LinearBits.surj⟩

section Linear
variable [Bits β]

theorem bit_zero [AddCommGroup β] [LinearBits β] (j : Idx β) : bit j (0 : β) = 0 :=
  congrFun (map_zero (bitsEquiv β)) j

theorem LinearBits.add_self [AddCommGroup β] [LinearBits β] (x : β) : x + x = 0 :=
  Faithful.inj (funext fun j => by simp [bits,LinearBits.bit_add,CharTwo.add_self_eq_zero,bit_zero])

theorem LinearBits.add_add_cancel_right [AddCommGroup β] [LinearBits β] (x y : β) : x + y + y = x := by
  rw [add_assoc,add_self,add_zero]

theorem LinearBits.add_add_cancel_left [AddCommGroup β] [LinearBits β] (x y : β) : x + (x + y) = y := by
  rw [← add_assoc,add_self,zero_add]

theorem bit_smul [AddCommGroup β] [LinearBits β] [Module F2 β] (j : Idx β) (c : F2) (y : β) :
    bit j (c • y) = c*bit j y := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · rw [zero_smul,zero_mul,bit_zero]
  · rw [one_smul,one_mul]

theorem bit_bitsEquiv_symm [AddCommGroup β] [LinearBits β] (j : Idx β) (v : Idx β → F2) :
    bit j ((bitsEquiv β).symm v) = v j :=
  congrFun ((bitsEquiv β).apply_symm_apply v) j

end Linear

theorem ite_eq_prod_bits [Bits β] [Faithful β] [DecidableEq β] (a b : β) :
    (if a = b then (1 : F2) else 0) = ∏ j,(bit j a + bit j b + 1) := by
  classical
  exact (if_congr Faithful.inj.eq_iff.symm rfl rfl).trans (F2.prod_add_add_one (bits a) (bits b)).symm

end Complexity
end

noncomputable section
namespace Complexity

variable {α β γ : Type}

def orZero [Zero α] {n : ℕ} (f : Fin n → α) (i : ℕ) : α := if h : i < n then f ⟨i,h⟩ else 0

def IsNumbering {κ ι : Type} (o : κ → Option ι) : Prop := ∀ i,∃! k,o k = some i

end Complexity
end

noncomputable section
namespace Complexity

variable {α β γ : Type}

def IsProj [Bits α] [Bits β] (f : α → β) : Prop := ∀ j,(fun x => bit j (f x)) ∈ inputs α

section Proj
variable [Bits α] [Bits β] [Bits γ]
theorem bit_mem_inputs (i : Idx α) : (bit i : α → F2) ∈ inputs α := .inl ⟨i,rfl⟩
theorem const_mem_inputs (c : F2) : (fun _ : α => c) ∈ inputs α := .inr ⟨c,rfl⟩

def wire (w : Idx α ⊕ F2) (x : α) : F2 := w.elim (bit · x) id

theorem comp_mem_of_mem_inputs {X : Type} {S : Set (X → F2)} {f : X → β} (hf : ∀ j,(fun x => bit j (f x)) ∈ S)
    (hc : ∀ c,(fun _ => c) ∈ S) {w : β → F2} (hw : w ∈ inputs β) : (fun x => w (f x)) ∈ S := by
  rcases hw with ⟨j,rfl⟩ | ⟨c,rfl⟩
  exacts [hf j,hc c]

theorem IsProj.id : IsProj fun x : α => x := fun j => bit_mem_inputs j

theorem IsProj.const (c : β) : IsProj fun _ : α => c := fun _ => const_mem_inputs _
theorem IsProj.comp {g : β → γ} {f : α → β} (hg : IsProj g) (hf : IsProj f) :
    IsProj fun x => g (f x) := fun j => comp_mem_of_mem_inputs hf const_mem_inputs (hg j)
theorem IsProj.apply {ι : Type} [Finite ι] {δ : ι → Type} [∀ i,Bits (δ i)] (i : ι) :
    IsProj fun x : ∀ i,δ i => x i := fun j => bit_mem_inputs (α := ∀ i,δ i) (Sigma.mk i j)
theorem IsProj.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i,Bits (δ i)] {f : α → ∀ i,δ i}
    (h : ∀ i,IsProj fun x => f x i) : IsProj fun x i => f x i := fun p => h p.1 p.2
theorem IsProj.fst {f : α → β × γ} (h : IsProj f) : IsProj fun x => (f x).1 := fun j => h (.inl j)
theorem IsProj.snd {f : α → β × γ} (h : IsProj f) : IsProj fun x => (f x).2 := fun j => h (.inr j)
theorem IsProj.prodMk {f : α → β} {g : α → γ} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => (f x,g x) := by
  rintro (j | j)
  exacts [hf j,hg j]

theorem IsProj.ite (c : Prop) [Decidable c] {f g : α → β} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => if c then f x else g x := by
  by_cases hc : c
  · simpa only [hc,ite_true] using hf
  · simpa only [hc,ite_false] using hg

theorem IsProj.bit (j : Idx β) {f : α → β} (h : IsProj f) : IsProj fun x => bit j (f x) := fun _ => h j
theorem IsProj.sumElim {ι κ : Type} [Finite ι] [Finite κ] {f : α → ι → β} {g : α → κ → β}
    (hf : IsProj f) (hg : IsProj g) : IsProj fun x => Sum.elim (f x) (g x) := by
  rintro ⟨i | i,j⟩
  exacts [hf ⟨i,j⟩,hg ⟨i,j⟩]

variable {m n : ℕ}

theorem IsProj.cons {b : α → β} {w : α → Fin n → β} (hb : IsProj b) (hw : IsProj w) :
    IsProj fun a => (Fin.cons (b a) (w a) : Fin (n + 1) → β) :=
  IsProj.pi fun i => Fin.cases hb (fun i => (IsProj.apply i).comp hw) i

theorem IsProj.append {f : α → Fin m → β} {g : α → Fin n → β} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => Fin.append (f x) (g x) := by
  refine IsProj.pi fun i => ?_
  induction i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using (IsProj.apply i).comp hf
  | right i => simpa only [Fin.append_right] using (IsProj.apply i).comp hg

theorem IsProj.snoc {w : α → Fin n → β} {b : α → β} (hw : IsProj w) (hb : IsProj b) :
    IsProj fun a => (Fin.snoc (w a) (b a) : Fin (n + 1) → β) := by
  refine IsProj.pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hb
  | cast i => simpa only [Fin.snoc_castSucc] using (IsProj.apply i).comp hw

end Proj

end Complexity
end

noncomputable section
namespace Complexity

section Wires
variable {X Y : Type} {A S : Set (X → F2)} {B T : Set (Y → F2)} {n m t : ℕ}

theorem AddGates.subset (h : AddGates A n S) : A ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem AddGates.append (hA : AddGates A n S) (hB : AddGates B m T) (f : X → Y)
    (hf : ∀ w ∈ B,(fun x => w (f x)) ∈ S) :
    ∃ S',AddGates A (n + m) S' ∧ S ⊆ S' ∧ ∀ w ∈ T,(fun x => w (f x)) ∈ S' := by
  induction hB with
  | start => exact ⟨S,hA,subset_rfl,hf⟩
  | gate op _ ha hb ih =>
    obtain ⟨S',hS',hsub,hT⟩ := ih
    refine ⟨_,hS'.gate op (hT _ ha) (hT _ hb),hsub.trans (Set.subset_insert _ _),?_⟩
    rintro w (rfl | hw)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hT w hw)

theorem AddGates.union {T : Set (X → F2)} (hS : AddGates A n S) (hT : AddGates A m T) :
    ∃ S',AddGates A (n + m) S' ∧ S ⊆ S' ∧ T ⊆ S' :=
  hS.append hT (fun x => x) fun _ hw => hS.subset hw

end Wires

end Complexity
end

noncomputable section
namespace Complexity

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t : ℕ}

theorem HasCirc.mono {f : α → β} (h : HasCirc f s) (hst : s ≤ t) : HasCirc f t :=
  let ⟨n,hn,hS⟩ := h; ⟨n,hn.trans hst,hS⟩
theorem HasCirc.congr {f g : α → β} (h : HasCirc f s) (e : ∀ x,g x = f x) : HasCirc g s :=
  (funext e : g = f) ▸ h
theorem IsProj.hasCirc {f : α → β} (h : IsProj f) : HasCirc f s := ⟨0,s.zero_le,_,.start,h⟩
theorem hasCirc_F2 {f : α → F2} : HasCirc f s ↔ ∃ n ≤ s,∃ S,AddGates (inputs α) n S ∧ f ∈ S :=
  ⟨fun ⟨n,hn,S,hS,h⟩ => ⟨n,hn,S,hS,h ()⟩,fun ⟨n,hn,S,hS,h⟩ => ⟨n,hn,S,hS,fun _ => h⟩⟩
theorem hasCirc_bits {f : α → β} : HasCirc (fun x => bits (f x)) s ↔ HasCirc f s :=
  ⟨fun ⟨n,hn,S,hS,h⟩ => ⟨n,hn,S,hS,fun j => h ⟨j,()⟩⟩,fun ⟨n,hn,S,hS,h⟩ => ⟨n,hn,S,hS,fun j => h j.1⟩⟩
theorem HasCirc.comp {g : β → γ} {f : α → β} (hg : HasCirc g s) (hf : HasCirc f t) :
    HasCirc (fun x => g (f x)) (s + t) := by
  obtain ⟨m,hm,T,hT,hg⟩ := hg
  obtain ⟨n,hn,S,hS,hf⟩ := hf
  obtain ⟨S',hS',-,h⟩ := hS.append hT f <| by
    rintro _ (⟨j,rfl⟩ | ⟨c,rfl⟩)
    exacts [hf j,hS.subset (const_mem_inputs c)]
  exact ⟨_,by omega,S',hS',fun j => h _ (hg j)⟩
theorem HasCirc.comp_proj {g : β → γ} {f : α → β} (hg : HasCirc g s) (hf : IsProj f) :
    HasCirc (fun x => g (f x)) s := hg.comp (hf.hasCirc (s := 0))
theorem IsProj.comp_circ {g : β → γ} {f : α → β} (hg : IsProj g) (hf : HasCirc f s) :
    HasCirc (fun x => g (f x)) s := ((hg.hasCirc (s := 0)).comp hf).mono (by omega)
theorem HasCirc.prodMk {f : α → β} {g : α → γ} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => (f x,g x)) (s + t) := by
  obtain ⟨n,hn,S,hS,hf⟩ := hf
  obtain ⟨m,hm,T,hT,hg⟩ := hg
  obtain ⟨U,hU,hSU,hTU⟩ := hS.union hT
  refine ⟨_,by omega,U,hU,?_⟩
  rintro (j | j)
  exacts [hSU (hf j),hTU (hg j)]

theorem HasCirc.share {f : α → β} {g : α × β → γ} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => g (x,f x)) (s + t) :=
  (hg.comp ((IsProj.id.hasCirc (s := 0)).prodMk hf)).mono (by omega)
theorem HasCirc.pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i,Bits (δ i)] {f : α → ∀ i,δ i} {s : ι → ℕ}
    (h : ∀ i,HasCirc (fun x => f x i) (s i)) : HasCirc f (∑ i,s i) := by
  classical
  have key : ∀ T : Finset ι,∃ n ≤ ∑ i ∈ T,s i,∃ S,AddGates (inputs α) n S ∧
      ∀ i ∈ T,∀ j,(fun x => bit j (f x i)) ∈ S := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0,by simp,_,.start,by simp⟩
    | insert a T ha ih =>
      obtain ⟨n,hn,S,hS,hT⟩ := ih
      obtain ⟨m,hm,S',hS',ha'⟩ := h a
      obtain ⟨U,hU,h1,h2⟩ := hS.union hS'
      refine ⟨_,by rw [Finset.sum_insert ha]; omega,U,hU,fun i hi j => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [h2 (ha' j),h1 (hT i hi j)]
  obtain ⟨n,hn,S,hS,hT⟩ := key Finset.univ
  exact ⟨n,hn,S,hS,fun j => hT j.1 (Finset.mem_univ _) j.2⟩
theorem HasCirc.pi_const {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i,Bits (δ i)] {f : α → ∀ i,δ i}
    (h : ∀ i,HasCirc (fun x => f x i) s) : HasCirc f (Fintype.card ι*s) := by
  simpa using HasCirc.pi h
theorem HasCirc.of_bits {f : α → β} (h : ∀ j,HasCirc (fun x => bit j (f x)) s) : HasCirc f (len β*s) :=
  card_idx (α := β) ▸ hasCirc_bits.1 (HasCirc.pi_const h)
theorem HasCirc.op (op : F2 → F2 → F2) {f g : α → F2} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => op (f x) (g x)) (s + t + 1) := by
  obtain ⟨n,hn,S,hS,h⟩ := hf.prodMk hg
  exact hasCirc_F2.2 ⟨n + 1,by omega,_,hS.gate op (h (.inl ())) (h (.inr ())),Set.mem_insert _ _⟩

theorem IsProj.op (op : F2 → F2 → F2) {f g : α → F2} (hf : IsProj f) (hg : IsProj g) :
    HasCirc (fun x => op (f x) (g x)) 1 := (hf.hasCirc (s := 0)).op op (hg.hasCirc (s := 0))

theorem HasCirc.comp₂ {δ : Type} [Bits δ] {u : ℕ} {φ : β → γ → δ} {f : α → β} {g : α → γ}
    (h : HasCirc (fun p : β × γ => φ p.1 p.2) u) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => φ (f x) (g x)) (s + t + u) := (h.comp (hf.prodMk hg)).mono (by omega)
theorem HasCirc.mul {f g : α → F2} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x*g x) (s + t + 1) := hf.op (·*·) hg
theorem HasCirc.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x + g x) (s + t + len β) := by
  refine HasCirc.comp₂ (φ := (· + ·)) ((HasCirc.of_bits fun j => ?_).mono (Nat.mul_one _).le) hf hg
  exact (IsProj.op (· + ·) (IsProj.id.fst.bit j) (IsProj.id.snd.bit j)).congr fun p => LinearBits.bit_add j _ _
theorem HasCirc.smul [AddCommGroup β] [Module F2 β] [LinearBits β] {f : α → F2} {g : α → β} (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => f x • g x) (s + t + len β) := by
  refine HasCirc.comp₂ (φ := (· • ·)) ((HasCirc.of_bits fun j => ?_).mono (Nat.mul_one _).le) hf hg
  exact (IsProj.op (·*·) IsProj.id.fst (IsProj.id.snd.bit j)).congr fun p => bit_smul j _ _
theorem HasCirc.sum [AddCommGroup β] [LinearBits β] {ι : Type} (T : Finset ι) {f : ι → α → β}
    (h : ∀ i ∈ T,HasCirc (f i) s) : HasCirc (fun x => ∑ i ∈ T,f i x) (T.card*(s + len β)) := by
  induction T using Finset.cons_induction with
  | empty => exact (IsProj.const 0).hasCirc
  | cons a T ha ih =>
    have := (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
    exact (this.congr fun x => Finset.sum_cons ha).mono (by rw [Finset.card_cons,Nat.succ_mul]; omega)

theorem HasCirc.prod_unary {ι : Type} (T : Finset ι) (φ : ι → F2 → F2) {f : ι → α → F2}
    (h : ∀ i ∈ T,HasCirc (f i) s) : HasCirc (fun x => ∏ i ∈ T,φ i (f i x)) (T.card*(s + 1)) := by
  induction T using Finset.cons_induction with
  | empty => exact (IsProj.const 1).hasCirc
  | cons a T ha ih =>
    have := (h a (by simp)).op (fun y z => φ a y*z) (ih fun i hi => h i (by simp [hi]))
    exact (this.congr fun x => Finset.prod_cons ha).mono (by rw [Finset.card_cons,Nat.succ_mul]; omega)
theorem HasCirc.prod {ι : Type} (T : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ T,HasCirc (f i) s) :
    HasCirc (fun x => ∏ i ∈ T,f i x) (T.card*(s + 1)) := HasCirc.prod_unary T (fun _ y => y) h

theorem HasCirc.ite {c : α → F2} {f g : α → β} {u : ℕ} (hc : HasCirc c u) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if c x = 1 then f x else g x) (u + s + t + 3*len β) := by
  have sel : HasCirc (fun p : F2 × β × β => if p.1 = 1 then p.2.1 else p.2.2) (len β*3) := by
    refine HasCirc.of_bits fun j => ?_
    refine ((IsProj.op (fun y z => if y = 1 then z else 0) IsProj.id.fst (IsProj.id.snd.fst.bit j)).op (· + ·)
      (IsProj.op (fun y z => if y = 1 then 0 else z) IsProj.id.fst (IsProj.id.snd.snd.bit j))).congr fun p => ?_
    split_ifs <;> simp
  exact (sel.comp (hc.prodMk (hf.prodMk hg))).mono (by omega)

theorem HasCirc.eqTest [Faithful β] [DecidableEq β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if f x = g x then (1 : F2) else 0) (s + t + 2*len β) := by
  refine HasCirc.comp₂ (φ := fun a b => if a = b then (1 : F2) else 0) ?_ hf hg
  have := HasCirc.prod Finset.univ fun (j : Idx β) _ =>
    IsProj.op (· + · + 1) ((IsProj.id (α := β × β)).fst.bit j) (IsProj.id.snd.bit j)
  exact (this.congr fun p => ite_eq_prod_bits _ _).mono (by simp [card_idx,Nat.mul_comm])

theorem hasCirc_eq_const [Faithful β] [DecidableEq β] (b : β) :
    HasCirc (fun a => if a = b then (1 : F2) else 0) (len β) := by
  have := HasCirc.prod_unary Finset.univ (fun j y => y + bit j b + 1) fun (j : Idx β) _ =>
    ((IsProj.id (α := β)).bit j).hasCirc (s := 0)
  exact (this.congr fun a => ite_eq_prod_bits _ _).mono (by simp [card_idx])

theorem HasCirc.cases {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {f : ν → α → β} {a : α → ν}
    (ha : HasCirc a t) (h : ∀ v,HasCirc (f v) s) :
    HasCirc (fun x => f (a x) x) (t + Fintype.card ν*(s + len ν + 2*len β)) := by
  classical
  have := HasCirc.sum Finset.univ fun (v : ν) _ =>
    ((hasCirc_eq_const v).comp_proj (IsProj.id (α := α × ν)).snd).smul
      (hasCirc_bits.2 ((h v).comp_proj IsProj.id.fst))
  refine hasCirc_bits.1 (((ha.share this).congr fun x => by simp).mono (le_of_eq ?_))
  simp only [Finset.card_univ,len_fun,card_idx,len_F2]
  congr 2
  omega

theorem HasCirc.table [Faithful α] [Fintype α] (f : α → β) : HasCirc f (Fintype.card α*(len α + 2*len β)) := by
  simpa using HasCirc.cases (f := fun v _ => f v) (IsProj.id.hasCirc (s := 0)) fun v =>
    (IsProj.const (f v)).hasCirc (s := 0)

theorem HasCirc.lookup {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {T : α → ν → β} {a : α → ν}
    (hT : HasCirc T s) (ha : HasCirc a t) :
    HasCirc (fun x => T x (a x)) (s + t + Fintype.card ν*(len ν + 2*len β)) := by
  refine HasCirc.comp₂ (φ := fun T a => T a) ?_ hT ha
  simpa using HasCirc.cases (f := fun v (p : (ν → β) × ν) => p.1 v) (IsProj.id.snd.hasCirc (s := 0)) fun v =>
    ((IsProj.apply v).comp IsProj.id.fst).hasCirc (s := 0)

theorem HasCirc.iterate {st : ℕ → α → β} {step : ℕ → α × β → β} {n : ℕ} (h0 : HasCirc (st 0) t)
    (hs : ∀ i < n,HasCirc (step i) s) (e : ∀ i < n,∀ x,st (i + 1) x = step i (x,st i x)) :
    HasCirc (st n) (t + n*s) := by
  induction n with
  | zero => exact h0.mono (by omega)
  | succ n ih =>
    have := (ih (fun i hi => hs i (by omega)) fun i hi => e i (by omega)).share (hs n (by omega))
    exact (this.congr (e n (by omega))).mono (by rw [Nat.succ_mul]; omega)

end Complexity
end

noncomputable section
namespace Complexity

def binDigit (n i : ℕ) : F2 := if n.testBit i then 1 else 0

def bin (b n : ℕ) : Fin b → F2 := fun i => binDigit n i

def num {b : ℕ} (x : Fin b → F2) : ℕ := ∑ i,(x i).val*2^(i : ℕ)

theorem num_succ {b : ℕ} (x : Fin (b + 1) → F2) : num x = 2^b*(x (Fin.last b)).val + num (Fin.init x) := by
  simp [num,Fin.sum_univ_castSucc,Fin.init,add_comm,mul_comm]
theorem num_lt {b : ℕ} (x : Fin b → F2) : num x < 2^b := (finFunctionFinEquiv (m := 2) x).2
@[simp] theorem bin_num {b : ℕ} (x : Fin b → F2) : bin b (num x) = x := by
  induction b with
  | zero => exact Subsingleton.elim _ _
  | succ b ih =>
    ext i
    rw [bin,binDigit,num_succ,Nat.testBit_two_pow_mul_add _ (num_lt _)]
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,lt_irrefl,ite_false,Nat.sub_self]
      generalize x (Fin.last b) = c
      decide +revert
    | cast i => simpa [bin,binDigit,Fin.init] using congrFun (ih (Fin.init x)) i
theorem num_injective {b : ℕ} : Function.Injective (num : (Fin b → F2) → ℕ) := Function.LeftInverse.injective bin_num
theorem num_bin_eq_mod (b n : ℕ) : num (bin b n) = n % 2^b := by
  induction b with
  | zero => simp [num,Nat.mod_one]
  | succ b ih =>
    have digit : (bin (b + 1) n (Fin.last b)).val = n / 2^b % 2 := by
      rw [bin,binDigit,Fin.val_last,Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2^b) with h | h <;> rw [h] <;> rfl
    rw [num_succ,digit,Nat.mod_pow_succ,← ih,add_comm]
    rfl
theorem num_bin {b n : ℕ} (h : n < 2^b) : num (bin b n) = n := by rw [num_bin_eq_mod,Nat.mod_eq_of_lt h]

def binEquiv (b : ℕ) : Fin (2^b) ≃ (Fin b → F2) where
  toFun n := bin b n
  invFun x := ⟨num x,num_lt x⟩
  left_inv n := Fin.ext (num_bin n.2)
  right_inv := bin_num

theorem ite_num_lt_succ {b : ℕ} (x y : Fin (b + 1) → F2) : (if num x < num y then 1 else 0 : F2) =
    (x (Fin.last b) + 1)*y (Fin.last b) +
      (if num (Fin.init x) < num (Fin.init y) then 1 else 0)*(x (Fin.last b) + y (Fin.last b) + 1) := by
  have hx := num_lt (Fin.init x)
  have hy := num_lt (Fin.init y)
  rw [num_succ x,num_succ y]
  rcases F2.eq_zero_or_one (x (Fin.last b)) with h | h <;> rcases F2.eq_zero_or_one (y (Fin.last b)) with h' | h' <;>
    simp only [h,h',ZMod.val_zero,ZMod.val_one] <;> split_ifs <;> first | rfl | omega

end Complexity
end

noncomputable section
namespace Superlinear
open Complexity

class Strings (α : Type) : Type 1 extends Bits α where
  bijective : Function.Bijective (bits (α := α))

instance (priority := 50) {α : Type} [Strings α] : Bits α := Strings.toBits

variable {α β : Type}

instance (priority := 50) Strings.faithful [Strings α] : Faithful α := ⟨Strings.bijective.1⟩

def ofBits (α : Type) [Strings α] (v : Idx α → F2) : α := (Strings.bijective.2 v).choose

@[simp] theorem bit_ofBits [Strings α] (v : Idx α → F2) (i : Idx α) : bit i (ofBits α v) = v i :=
  congrFun (Strings.bijective.2 v).choose_spec i

theorem ext_bits [Bits α] [Faithful α] {x y : α} (h : ∀ i,bit i x = bit i y) : x = y := Faithful.inj (funext h)

def blank (α : Type) [Strings α] : α := ofBits α 0

instance (priority := 50) Strings.nonempty [Strings α] : Nonempty α := ⟨blank α⟩

instance : Strings F2 := { bijective := ⟨Faithful.inj,LinearBits.surj⟩ }

instance : Strings Unit := { bijective := ⟨Faithful.inj,fun _ => ⟨(),funext fun i => Empty.elim i⟩⟩ }

instance : Strings Bool :=
  { bijective := ⟨Faithful.inj,fun v => ⟨decide (v () = 1),funext fun _ =>
      (by decide : ∀ b : F2,(if decide (b = 1) = true then 1 else 0) = b) (v ())⟩⟩ }

instance [Strings α] [Strings β] : Strings (α × β) :=
  { bijective := ⟨Faithful.inj,fun v => ⟨(ofBits α fun i => v (.inl i),ofBits β fun i => v (.inr i)),funext fun
      | .inl i => bit_ofBits _ i
      | .inr i => bit_ofBits _ i⟩⟩ }

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i,Strings (α i)] : Strings (∀ i,α i) :=
  { bijective := ⟨Faithful.inj,fun v => ⟨fun i => ofBits (α i) fun j => v ⟨i,j⟩,funext fun p => bit_ofBits _ p.2⟩⟩ }

open Classical in

scoped instance propBits : Bits Prop := ⟨Unit,fun _ P => if P then 1 else 0⟩

@[simp] theorem len_prop : len Prop = 1 := Nat.card_unique (α := Unit)

@[simp] theorem len_word (k : ℕ) : len (Word k) = k := by simp

theorem card_strings (α : Type) [Strings α] [Fintype α] : Fintype.card α = 2^len α := by
  classical
  simpa [card_idx] using Fintype.card_of_bijective (Strings.bijective (α := α))

@[simp] theorem card_word (k : ℕ) {_ : Fintype (Word k)} : Fintype.card (Word k) = 2^k := by
  rw [card_strings,len_word]

def place (α : Type) [Bits α] : Idx α ≃ Fin (len α) := Fintype.equivFinOfCardEq card_idx

def recode (β : Type) [Strings β] [Bits α] (x : α) : β :=
  ofBits β fun j => if h : (place β j).val < len α then bit ((place α).symm ⟨_,h⟩) x else 0

theorem recode_recode [Strings α] [Strings β] (h : len α ≤ len β) (x : α) : recode α (recode β x) = x :=
  ext_bits fun i => by simp [recode,(place α i).2.trans_le h]

theorem recode_injective [Strings α] [Strings β] (h : len α ≤ len β) : Function.Injective (recode β : α → β) :=
  Function.LeftInverse.injective (recode_recode h)

def recodeEquiv [Strings α] [Strings β] (h : len α = len β) : α ≃ β :=
  ⟨recode β,recode α,recode_recode h.le,recode_recode h.ge⟩

theorem isProj_recode [Bits α] [Strings β] : IsProj (recode β : α → β) := by
  intro j
  by_cases h : (place β j).val < len α
  · simpa only [recode,bit_ofBits,dif_pos h] using bit_mem_inputs _
  · simpa only [recode,bit_ofBits,dif_neg h] using const_mem_inputs 0

end Superlinear
end

noncomputable section
namespace Complexity

def F2.ofBool (b : Bool) : F2 := if b then 1 else 0

def F2.toBool (c : F2) : Bool := decide (c = 1)

@[simp] theorem F2.toBool_ofBool (b : Bool) : F2.toBool (F2.ofBool b) = b := by decide +revert
@[simp] theorem F2.ofBool_toBool (c : F2) : F2.ofBool (F2.toBool c) = c := by decide +revert
@[simp] theorem F2.toBool_eq_true {c : F2} : F2.toBool c = true ↔ c = 1 := decide_eq_true_iff

variable {α β ι κ : Type} [Bits α] [Bits β] {s t : ℕ}

theorem IsProj.toBool {f : α → F2} (h : IsProj f) : IsProj fun x => F2.toBool (f x) := by
  have : IsProj fun x => F2.ofBool (F2.toBool (f x)) := by simpa only [F2.ofBool_toBool] using h
  exact this

theorem HasCirc.ofBool {f : α → Bool} (h : HasCirc f s) : HasCirc (fun x => F2.ofBool (f x)) s := h

theorem HasCirc.toBool {f : α → F2} (h : HasCirc f s) : HasCirc (fun x => F2.toBool (f x)) s :=
  IsProj.id.toBool.comp_circ h

theorem hasCirc_decide {p : α → Prop} [DecidablePred p] :
    HasCirc (fun x => decide (p x)) s ↔ HasCirc (fun x => if p x then (1 : F2) else 0) s :=
  ⟨fun h => h.ofBool.congr fun x => by simp [F2.ofBool],
    fun h => h.toBool.congr fun x => by by_cases hx : p x <;> simp [hx,F2.toBool]⟩

end Complexity
end

noncomputable section
namespace Complexity

private theorem isProj_init (b : ℕ) :
    IsProj fun p : (Fin (b + 1) → F2) × (Fin (b + 1) → F2) => (Fin.init p.1,Fin.init p.2) := by
  exact (IsProj.pi fun i => (IsProj.apply (Fin.castSucc i)).comp IsProj.id.fst).prodMk (IsProj.pi fun i => (IsProj.apply (Fin.castSucc i)).comp IsProj.id.snd)

theorem hasCirc_num_lt (b : ℕ) : HasCirc (fun p : (Fin b → F2) × (Fin b → F2) => decide (num p.1 < num p.2)) (4*b) := by
  rw [hasCirc_decide]
  induction b with
  | zero => exact (IsProj.const (0 : F2)).hasCirc.congr fun p => by simp [num]
  | succ b ih =>
    have x : IsProj fun p : (Fin (b + 1) → F2) × (Fin (b + 1) → F2) => p.1 (Fin.last b) := (IsProj.apply (Fin.last b)).comp IsProj.id.fst
    have y : IsProj fun p : (Fin (b + 1) → F2) × (Fin (b + 1) → F2) => p.2 (Fin.last b) := (IsProj.apply (Fin.last b)).comp IsProj.id.snd
    exact (((x.op (fun u v => (u + 1)*v) y).op (· + ·) ((ih.comp_proj (isProj_init b)).mul (x.op (· + · + 1) y))).congr
      fun p => ite_num_lt_succ p.1 p.2).mono (by omega)

theorem hasCirc_num_add (b : ℕ) : HasCirc (fun p : (Fin b → F2) × (Fin b → F2) => bin (b + 1) (num p.1 + num p.2)) (5*b) := by
  suffices ∃ f : (Fin b → F2) × (Fin b → F2) → Fin (b + 1) → F2,HasCirc f (5*b) ∧ ∀ p,num (f p) = num p.1 + num p.2 by
    obtain ⟨f,hf,sum⟩ := this
    exact hf.congr fun p => by rw [← sum,bin_num]
  have adder : HasCirc (fun t : F2 × F2 × F2 => (t.1 + t.2.1 + t.2.2,t.1*t.2.1 + (t.1 + t.2.1)*t.2.2)) 5 :=
    have all := IsProj.id (α := (F2 × F2 × F2) × F2)
    (IsProj.id.fst.op (· + ·) IsProj.id.snd.fst).share ((all.snd.op (· + ·) all.fst.snd.snd).prodMk
      ((all.fst.fst.op (·*·) all.fst.snd.fst).op (· + ·) (all.snd.op (·*·) all.fst.snd.snd)))
  have adds : ∀ x y c : F2,2*(x*y + (x + y)*c).val + (x + y + c).val = x.val + y.val + c.val := by decide
  induction b with
  | zero => exact ⟨fun _ => 0,(IsProj.const _).hasCirc,by simp [num]⟩
  | succ b ih =>
    obtain ⟨f,hf,sum⟩ := ih
    let X := ((Fin (b + 1) → F2) × (Fin (b + 1) → F2)) × (Fin (b + 1) → F2)
    have top : IsProj fun q : X => (q.1.1 (Fin.last b),q.1.2 (Fin.last b),q.2 (Fin.last b)) := by
      unfold X
      exact ((IsProj.apply (Fin.last b)).comp IsProj.id.fst.fst).prodMk (((IsProj.apply (Fin.last b)).comp IsProj.id.fst.snd).prodMk ((IsProj.apply (Fin.last b)).comp IsProj.id.snd))
    have result : IsProj fun r : X × F2 × F2 => (Fin.snoc (Fin.snoc (Fin.init r.1.2) r.2.1 : Fin (b + 1) → F2) r.2.2 : Fin (b + 2) → F2) :=
      ((IsProj.pi fun i => (IsProj.apply (Fin.castSucc i)).comp IsProj.id.fst.snd).snoc IsProj.id.snd.fst).snoc IsProj.id.snd.snd
    refine ⟨_,((hf.comp_proj (isProj_init b)).share ((adder.comp_proj top).share (result.hasCirc (s := 0)))).mono (by omega),
      fun p => ?_⟩
    have low := (num_succ _).symm.trans (sum (Fin.init p.1,Fin.init p.2))
    have high := congrArg (2^b*·) (adds (p.1 (Fin.last b)) (p.2 (Fin.last b)) (f (Fin.init p.1,Fin.init p.2) (Fin.last b)))
    simp only [num_succ,Fin.snoc_last,Fin.init_snoc,Nat.pow_succ] at low high ⊢
    linarith

end Complexity
end
noncomputable section
namespace Superlinear
open Complexity Finset

namespace Circ
variable {α β γ ι κ : Type} [Bits α] [Bits β] [Bits γ] {s t u n m : ℕ}

protected theorem id : HasCirc (fun x : α => x) 0 := IsProj.id.hasCirc

theorem const (y : β) : HasCirc (fun _ : α => y) 0 := (IsProj.const y).hasCirc

theorem rewire {f : α → β} {g : α → γ} (hf : HasCirc f s) (h : ∀ j,∃ i,∀ x,bit j (g x) = bit i (f x)) :
    HasCirc g s := by
  obtain ⟨n,hn,S,hS,outputs⟩ := hf
  refine ⟨n,hn,S,hS,fun j => ?_⟩
  obtain ⟨i,hi⟩ := h j
  rw [funext hi]
  exact outputs i

theorem entry [Finite ι] {δ : ι → Type} [∀ i,Bits (δ i)] {f : α → ∀ i,δ i} (h : HasCirc f s) (i : ι) :
    HasCirc (fun x => f x i) s := (IsProj.apply i).comp_circ h

theorem reindex [Finite ι] [Finite κ] {f : α → ι → β} (h : HasCirc f s) (r : κ → ι) :
    HasCirc (fun x i => f x (r i)) s :=
  rewire h fun j => ⟨⟨r j.1,j.2⟩,fun _ => rfl⟩

theorem fst {f : α → β × γ} (h : HasCirc f s) : HasCirc (fun x => (f x).1) s := IsProj.id.fst.comp_circ h

theorem snd {f : α → β × γ} (h : HasCirc f s) : HasCirc (fun x => (f x).2) s := IsProj.id.snd.comp_circ h

protected theorem bit {f : α → β} {j : Idx β} (h : HasCirc f s) : HasCirc (fun x => bit j (f x)) s :=
  rewire h fun _ => ⟨j,fun _ => rfl⟩

protected theorem bits {f : α → β} (h : HasCirc f s) : HasCirc (fun x => bits (f x)) s := hasCirc_bits.2 h

protected theorem ofBits {δ : Type} [Strings δ] {f : α → Idx δ → F2} (h : HasCirc f s) :
    HasCirc (fun x => ofBits δ (f x)) s := rewire h fun j => ⟨⟨j,()⟩,fun _ => bit_ofBits _ _⟩

protected theorem recode {δ : Type} [Strings δ] {f : α → β} (h : HasCirc f s) :
    HasCirc (fun x => recode δ (f x)) s := isProj_recode.comp_circ h

theorem cons {f : α → β} {g : α → Fin n → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => (Fin.cons (f x) (g x) : Fin (n + 1) → β)) (s + t) :=
  (IsProj.cons IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

theorem snoc {f : α → Fin n → β} {g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => (Fin.snoc (f x) (g x) : Fin (n + 1) → β)) (s + t) :=
  (IsProj.snoc IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

theorem append {f : α → Fin m → β} {g : α → Fin n → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => Fin.append (f x) (g x)) (s + t) :=
  (IsProj.append IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

theorem sumElim [Finite ι] [Finite κ] {f : α → ι → β} {g : α → κ → β} (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => Sum.elim (f x) (g x)) (s + t) :=
  (IsProj.sumElim IsProj.id.fst IsProj.id.snd).comp_circ (hf.prodMk hg)

theorem fixed_ite {P : Prop} {_ : Decidable P} {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if P then f x else g x) (max s t) := by
  by_cases h : P
  · exact (hf.congr fun _ => if_pos h).mono (le_max_left _ _)
  · exact (hg.congr fun _ => if_neg h).mono (le_max_right _ _)

theorem fixed_dite {P : Prop} {_ : Decidable P} {f : α → P → β} {g : α → ¬P → β}
    (hf : ∀ h,HasCirc (fun x => f x h) s) (hg : ∀ h,HasCirc (fun x => g x h) t) :
    HasCirc (fun x => if h : P then f x h else g x h) (max s t) := by
  by_cases h : P
  · exact ((hf h).congr fun _ => dif_pos h).mono (le_max_left _ _)
  · exact ((hg h).congr fun _ => dif_neg h).mono (le_max_right _ _)

variable {P Q : α → Prop}

theorem of_iff (hP : HasCirc P s) (h : ∀ x,Q x ↔ P x) : HasCirc Q s := hP.congr fun x => propext (h x)

theorem indicator {_ : ∀ x,Decidable (P x)} (h : HasCirc P s) :
    HasCirc (fun x => if P x then (1 : F2) else 0) s :=
  rewire h fun _ => ⟨(),fun _ => @if_congr F2 _ _ _ (Classical.propDecidable _) _ _ _ _ Iff.rfl rfl rfl⟩

theorem of_indicator {_ : ∀ x,Decidable (P x)} (h : HasCirc (fun x => if P x then (1 : F2) else 0) s) : HasCirc P s :=
  rewire h fun _ => ⟨(),fun _ => @if_congr F2 _ _ (Classical.propDecidable _) _ _ _ _ _ Iff.rfl rfl rfl⟩

theorem eq_one {f : α → F2} (h : HasCirc f s) : HasCirc (fun x => f x = 1) s :=
  of_indicator (h.congr fun x => (F2.eq_ite (f x)).symm)

protected theorem ite {_ : ∀ x,Decidable (P x)} {f g : α → β} (hP : HasCirc P u) (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => if P x then f x else g x) (u + s + t + 3*len β) :=
  (HasCirc.ite (c := fun x => if P x then 1 else 0) (indicator hP) hf hg).congr fun x => by
    by_cases h : P x <;> simp [h]

theorem connective (op : Prop → Prop → Prop) (hP : HasCirc P s) (hQ : HasCirc Q t) :
    HasCirc (fun x => op (P x) (Q x)) (s + t + 1) := by
  classical
  have gate := HasCirc.op (f := fun x => if P x then 1 else 0) (g := fun x => if Q x then 1 else 0)
    (fun a b => if op (a = 1) (b = 1) then 1 else 0) (indicator hP) (indicator hQ)
  have isOne (R : Prop) : (if R then (1 : F2) else 0) = 1 ↔ R := by by_cases h : R <;> simp [h]
  exact of_iff (eq_one gate) fun x => by rw [isOne,isOne,isOne]

protected theorem not (h : HasCirc P s) : HasCirc (fun x => ¬P x) (s + 1) :=
  connective (fun a _ => ¬a) h (const True)

protected theorem and (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x ∧ Q x) (s + t + 1) :=
  connective And hP hQ

protected theorem or (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x ∨ Q x) (s + t + 1) :=
  connective Or hP hQ

protected theorem iff (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x ↔ Q x) (s + t + 1) :=
  connective Iff hP hQ

theorem imp (hP : HasCirc P s) (hQ : HasCirc Q t) : HasCirc (fun x => P x → Q x) (s + t + 1) :=
  connective (· → ·) hP hQ

protected theorem eq [Faithful β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x = g x) (s + t + 2*len β) := by
  classical
  exact of_indicator (hf.eqTest hg)

protected theorem ne [Faithful β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x ≠ g x) (s + t + 2*len β + 1) := Circ.not (Circ.eq hf hg)

variable {R : α → ι → Prop} {S : Finset ι}

theorem all_mem (h : ∀ i ∈ S,HasCirc (fun x => R x i) s) :
    HasCirc (fun x => ∀ i ∈ S,R x i) (S.card*(s + 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (of_iff (const True) (by simp)).mono (Nat.zero_le _)
  | insert i S hi ih =>
    refine (of_iff (Circ.and (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) (by simp)).mono ?_
    rw [card_insert_of_notMem hi,Nat.succ_mul S.card]
    omega

theorem all [Fintype ι] (h : ∀ i,HasCirc (fun x => R x i) s) :
    HasCirc (fun x => ∀ i,R x i) (Fintype.card ι*(s + 1)) := of_iff (all_mem (S := univ) fun i _ => h i) (by simp)

end Circ
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset
variable {α ι : Type} [Bits α] {s t u j k n : ℕ}

theorem two_pow_le {a b : ℕ} (h : a ≤ b := by omega) : 2^a ≤ 2^b := Nat.pow_le_pow_right (by omega) h

theorem num_nil (x : Word 0) : num x = 0 := Fin.sum_univ_zero _

theorem num_eq_head_add (x : Word (k + 1)) : num x = (x 0).val + 2*num fun i : Fin k => x i.succ := by
  rw [num,num,Fin.sum_univ_succ,mul_sum]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by rw [Fin.val_succ,Nat.pow_succ]; ring

theorem bin_head_add (b : F2) (n : ℕ) : bin (k + 1) (b.val + 2*n) = Fin.cons b (bin k n) := by
  have := ZMod.val_lt b
  refine num_injective ?_
  rw [num_eq_head_add (Fin.cons _ _)]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [num_bin_eq_mod,num_bin_eq_mod,Nat.pow_succ',Nat.mod_mul,show (b.val + 2*n) / 2 = n by omega]
  omega

theorem sum_num {M : Type} [AddCommMonoid M] (F : ℕ → M) {_ : Fintype (Word k)} :
    ∑ x : Word k,F (num x) = ∑ i ∈ range (2^k),F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (binEquiv k) _ _ fun i => congrArg F (num_bin i.2).symm).symm

theorem full_adder : ∀ a b c : F2,a.val + b.val + c.val = (a + b + c).val + 2*(a*b + (a + b)*c).val := by decide

namespace Circ
variable {M N : α → ℕ}

theorem bin_num {f : α → Word j} (h : HasCirc f s) : HasCirc (fun x => bin k (num (f x))) s := by
  have pad : HasCirc (fun (y : Word j) (i : Fin k) => if h : i.val < j then y ⟨i,h⟩ else 0) 0 := by (refine HasCirc.mono (HasCirc.pi_const fun i => (fixed_dite (fun h => (entry (Circ.id (α := Word j)) (⟨↑i,h⟩ : Fin j))) fun h => (const 0))) ?_; ((try simp only [Fintype.card_fin,Nat.mul_zero,Nat.max_self]) <;> try omega))
  refine ((pad.comp h).mono (by omega)).congr fun x => funext fun i => ?_
  split_ifs with hi
  · exact congrFun (Complexity.bin_num (f x)) ⟨i,hi⟩
  · have := (num_lt (f x)).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
    simp [bin,binDigit,Nat.testBit_lt_two_pow this]

theorem bin_narrow (h : HasCirc (fun x => bin j (N x)) s) (hk : k ≤ j) : HasCirc (fun x => bin k (N x)) s :=
  reindex h fun i : Fin k => ⟨i.val,by omega⟩

theorem bin_shift (h : HasCirc (fun x => bin k (N x)) s) : HasCirc (fun x => bin k (N x*2^j)) s := by
  have shift : HasCirc (fun (y : Word k) (i : Fin k) =>
      if j ≤ i.val then y ⟨i - j,Nat.sub_lt_of_lt i.2⟩ else 0) 0 := by (refine HasCirc.mono (HasCirc.pi_const fun i => (fixed_ite ((entry (Circ.id (α := Word k)) (⟨↑i - j,Nat.sub_lt_of_lt (Fin.isLt i)⟩ : Fin k))) ((const 0)))) ?_; ((try simp only [Fintype.card_fin,Nat.mul_zero,Nat.max_self]) <;> try omega))
  refine ((shift.comp h).mono (by omega)).congr fun x => funext fun i => ?_
  by_cases hi : j ≤ i.val <;> simp [bin,binDigit,Nat.testBit_mul_two_pow,hi]

theorem bin_add (hM : HasCirc (fun x => bin k (M x)) s) (hN : HasCirc (fun x => bin k (N x)) t) :
    HasCirc (fun x => bin k (M x + N x)) (s + t + 5*k) := by
  refine ((bin_narrow ((hasCirc_num_add k).comp (hM.prodMk hN)) k.le_succ).mono (by omega)).congr fun x => ?_
  refine num_injective ?_
  simp only [num_bin_eq_mod]
  exact Nat.add_mod ..

theorem bin_ite {P : α → Prop} {_ : ∀ x,Decidable (P x)} (hP : HasCirc P u)
    (hM : HasCirc (fun x => bin k (M x)) s) (hN : HasCirc (fun x => bin k (N x)) t) :
    HasCirc (fun x => bin k (if P x then M x else N x)) (u + s + t + 3*k) :=
  ((Circ.ite hP hM hN).congr fun _ => apply_ite ..).mono (by rw [len_word])

theorem bin_sum {S : Finset ι} {N : α → ι → ℕ} (h : ∀ i ∈ S,HasCirc (fun x => bin k (N x i)) s) :
    HasCirc (fun x => bin k (∑ i ∈ S,N x i)) (S.card*(s + 5*k)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ((const (bin k 0)).congr fun x => by rw [sum_empty]).mono (Nat.zero_le _)
  | insert i S hi ih =>
    refine ((bin_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))).congr fun x => by rw [sum_insert hi]).mono ?_
    rw [card_insert_of_notMem hi,Nat.succ_mul S.card]
    omega

theorem carry_save (y : α → ℕ → F2) (hy : ∀ i,HasCirc (fun x => y x i) 0) : ∀ m,∃ f : α → F2 × Word m,
    HasCirc f (5*m) ∧ ∀ x,∑ i ∈ range (2*m + 1),(y x i).val = (f x).1.val + 2*∑ i,((f x).2 i).val
  | 0 => ⟨fun x => (y x 0,0),by (refine HasCirc.mono (HasCirc.prodMk ((hy 0)) ((const 0))) ?_; exact le_rfl),fun x => by simp⟩
  | m + 1 => by
    obtain ⟨f,circuit,total⟩ := carry_save y hy m
    refine ⟨fun x =>
      let z := f x
      let low := y x (2*m + 1) + y x (2*m + 2)
      (low + z.1,Fin.cons (y x (2*m + 1)*y x (2*m + 2) + low*z.1) z.2),by (refine HasCirc.mono (HasCirc.share circuit ((HasCirc.share ((HasCirc.add ((HasCirc.comp (hy (2*m + 1)) ((fst Circ.id)))) ((HasCirc.comp (hy (2*m + 2)) ((fst Circ.id)))))) ((HasCirc.prodMk ((HasCirc.add ((snd Circ.id)) ((fst ((snd ((fst Circ.id)))))))) ((cons ((HasCirc.add ((HasCirc.mul ((HasCirc.comp (hy (2*m + 1)) ((fst ((fst Circ.id)))))) ((HasCirc.comp (hy (2*m + 2)) ((fst ((fst Circ.id)))))))) ((HasCirc.mul ((snd Circ.id)) ((fst ((snd ((fst Circ.id)))))))))) ((snd ((snd ((fst Circ.id))))))))))))) ?_; ((try simp only [Complexity.len_F2,Nat.zero_add,Nat.add_zero]) <;> omega)),fun x => ?_⟩
    have := full_adder (y x (2*m + 1)) (y x (2*m + 2)) (f x).1
    rw [show 2*(m + 1) + 1 = 2*m + 1 + 1 + 1 by omega,sum_range_succ,sum_range_succ,total,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Nat.add_assoc,Nat.reduceAdd] at this ⊢
    omega

theorem count_ones : ∀ k n,HasCirc (fun x : Word n => bin k (∑ i,(x i).val)) (5*n)
  | 0,n => ((const 0).congr fun _ => funext fun i => i.elim0).mono (Nat.zero_le _)
  | k + 1,n => by
    obtain ⟨f,circuit,total⟩ :=
      carry_save (fun (x : Word n) i => if h : i < n then x ⟨i,h⟩ else 0) (fun i => by (refine HasCirc.mono (fixed_dite (fun h => (entry (Circ.id (α := Word n)) (⟨i,h⟩ : Fin n))) fun h => (const 0)) ?_; ((try simp only [Nat.max_self]) <;> try omega))) (n / 2)
    have digits := (cons (fst Circ.id) ((count_ones k (n / 2)).comp (snd Circ.id))).comp circuit
    refine (digits.congr fun x => ?_).mono (by omega)
    refine Eq.trans (congrArg _ ?_) (bin_head_add _ _)
    rw [← total,← sum_subset (s₁ := range n) (fun i hi => by simp at hi ⊢; omega)
      (fun i _ hi => by rw [dif_neg (by simpa using hi)]; rfl),← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [dif_pos i.2]

theorem bin_sum_val [Fintype ι] {f : α → ι → F2} (h : HasCirc f s) :
    HasCirc (fun x => bin k (∑ i,(f x i).val)) (5*Fintype.card ι + s) :=
  ((count_ones k _).comp (reindex h (Fintype.equivFin ι).symm)).congr fun x =>
    congrArg _ (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => (f x i).val).symm

theorem bin_sum_num [Fintype ι] {f : α → ι → Word j} (h : HasCirc f s) :
    HasCirc (fun x => bin k (∑ i,num (f x i))) (j*(5*Fintype.card ι + 5*k) + s) := by
  have byDigits : HasCirc (fun y : ι → Word j => bin k (∑ d : Fin j,(∑ i,(y i d).val)*2^d.val))
      (j*(5*Fintype.card ι + 5*k)) :=
    (bin_sum (s := 5*Fintype.card ι) fun d _ => by (refine HasCirc.mono (bin_shift ((bin_sum_val ((HasCirc.pi_const fun i => (entry ((entry Circ.id i)) d)))))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega))).mono (by simp)
  refine (byDigits.comp h).congr fun x => congrArg _ ?_
  simp only [num,sum_mul]
  exact sum_comm

variable {f g : α → Word k}

theorem num_lt_num (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => num (f x) < num (g x)) (6*k + (s + t)) :=
  (of_indicator (hasCirc_decide.1 ((hasCirc_num_lt k).comp (hf.prodMk hg)))).mono (by omega)

theorem num_lt_const (hf : HasCirc f s) : HasCirc (fun x => num (f x) < n) (6*k + s) := by
  by_cases h : n < 2^k
  · exact of_iff (num_lt_num hf (const (bin k n))) fun x => by rw [num_bin h]
  · exact (of_iff (const True) fun x => iff_true_intro (by have := num_lt (f x); omega)).mono (Nat.zero_le _)

theorem num_le_const (hf : HasCirc f s) : HasCirc (fun x => num (f x) ≤ n) (6*k + s) :=
  of_iff (num_lt_const (n := n + 1) hf) fun _ => by omega

end Circ

theorem num_complement {k : ℕ} (x : Word k) : (num fun i => x i + 1) + num x + 1 = 2^k := by
  induction k with
  | zero => simp [num_nil]
  | succ k ih =>
    have := ih fun i => x i.succ
    have := (by decide : ∀ b : F2,(b + 1).val + b.val = 1) (x 0)
    rw [num_eq_head_add,num_eq_head_add x,Nat.pow_succ]
    omega

theorem Circ.subtractor (k : ℕ) : HasCirc (fun p : Word k × Word k => bin k (num p.1 - num p.2)) (20*k) := by
  have circuit : HasCirc (fun p : Word k × Word k =>
    bin k (if num p.1 < num p.2 then 0 else num p.1 + (num fun i => p.2 i + 1) + 1)) (20*k) := by (refine HasCirc.mono (bin_ite ((num_lt_num ((fst Circ.id)) ((snd Circ.id)))) ((const (bin k 0))) ((bin_add ((bin_add ((bin_num ((fst Circ.id)))) ((bin_num ((HasCirc.pi_const fun i => (HasCirc.add ((entry ((snd Circ.id)) i)) ((const 1))))))))) ((const (bin k 1)))))) ?_; ((try simp only [Complexity.len_F2,Fintype.card_fin,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega))
  refine circuit.congr fun p => num_injective ?_
  have := num_complement p.2
  rw [num_bin_eq_mod,num_bin_eq_mod]
  split_ifs
  · congr 1; omega
  · rw [← Nat.add_mod_right]; congr 1; omega

end Superlinear
end

noncomputable section
namespace Superlinear
open Finset

open Classical in

def ind (P : Prop) : ℝ := if P then 1 else 0

variable {P Q : Prop} {ι : Type}

theorem ind_pos (h : P) : (ind (P)) = 1 := if_pos h

theorem ind_neg (h : ¬P) : (ind (P)) = 0 := if_neg h

@[simp] theorem ind_true : (ind (True)) = 1 := ind_pos trivial

@[simp] theorem ind_false : (ind (False)) = 0 := ind_neg id

theorem ind_eq_ite [Decidable P] : (ind (P)) = if P then 1 else 0 := by by_cases h : P <;> simp [h]

theorem ind_congr (h : P ↔ Q) : (ind (P)) = (ind (Q)) := by rw [h]

theorem ind_nonneg (P : Prop) : 0 ≤ (ind (P)) := by by_cases h : P <;> simp [h]

theorem ind_le_one (P : Prop) : (ind (P)) ≤ 1 := by by_cases h : P <;> simp [h]

@[simp] theorem ind_eq_zero : (ind (P)) = 0 ↔ ¬P := by by_cases h : P <;> simp [h]

theorem ind_and (P Q : Prop) : (ind (P ∧ Q)) = (ind (P))*(ind (Q)) := by by_cases h : P <;> simp [h]

theorem ind_add_ind_not (P : Prop) : (ind (P)) + (ind (¬P)) = 1 := by by_cases h : P <;> simp [h]

theorem prod_ind [Fintype ι] (P : ι → Prop) : ∏ i,(ind (P i)) = (ind (∀ i,P i)) := by
  classical
  simp only [ind_eq_ite,Fintype.prod_boole]

@[simp] theorem sum_ind_eq [Fintype ι] (a : ι) (f : ι → ℝ) : ∑ i,(ind (i = a))*f i = f a := by
  classical
  simp [ind_eq_ite]

@[simp] theorem sum_ind_eq' [Fintype ι] (a : ι) (f : ι → ℝ) : ∑ i,(ind (a = i))*f i = f a := by
  classical
  simp [ind_eq_ite]

def HasHeight (h : ℕ) (t : ℝ) : Prop := (∃ z : ℤ,t = z) ∧ |t| ≤ 2^h

namespace HasHeight
variable {h h' : ℕ} {a b : ℝ}

theorem mono (ha : HasHeight h a) (le : h ≤ h') : HasHeight h' a :=
  ⟨ha.1,ha.2.trans (pow_le_pow_right₀ (by norm_num) le)⟩

theorem zero : HasHeight h 0 := ⟨⟨0,by simp⟩,by simp⟩

theorem two_pow (h : ℕ) : HasHeight h (2^h) := ⟨⟨2^h,by simp⟩,by simp⟩

theorem one : HasHeight h 1 := by simpa using (two_pow 0).mono h.zero_le

protected theorem ind (P : Prop) : HasHeight h (ind (P)) := by by_cases p : P <;> simp [p,one,zero]

theorem neg (ha : HasHeight h a) : HasHeight h (-a) := by
  obtain ⟨⟨z,rfl⟩,bound⟩ := ha
  exact ⟨⟨-z,by simp⟩,by rwa [abs_neg]⟩

theorem mul (ha : HasHeight h a) (hb : HasHeight h' b) : HasHeight (h + h') (a*b) := by
  obtain ⟨⟨y,rfl⟩,hy⟩ := ha
  obtain ⟨⟨z,rfl⟩,hz⟩ := hb
  exact ⟨⟨y*z,by simp⟩,by rw [abs_mul,pow_add]; gcongr⟩

theorem prod {S : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ S,HasHeight h (f i)) : HasHeight (S.card*h) (∏ i ∈ S,f i) := by
  choose! z hz using fun i hi => (hf i hi).1
  refine ⟨⟨∏ i ∈ S,z i,by rw [prod_congr rfl hz,Int.cast_prod]⟩,?_⟩
  rw [abs_prod,pow_mul',← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => (hf i hi).2

theorem sum {S : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ S,HasHeight h (f i)) (few : S.card ≤ 2^h') :
    HasHeight (h' + h) (∑ i ∈ S,f i) := by
  choose! z hz using fun i hi => (hf i hi).1
  refine ⟨⟨∑ i ∈ S,z i,by rw [sum_congr rfl hz,Int.cast_sum]⟩,?_⟩
  calc |∑ i ∈ S,f i| ≤ ∑ _i ∈ S,(2 : ℝ)^h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (hf i hi).2)
    _ = S.card*2^h := by simp
    _ ≤ 2^(h' + h) := by rw [pow_add]; gcongr; exact_mod_cast few

theorem zero_iff : HasHeight 0 a ↔ a = 0 ∨ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨⟨z,rfl⟩,bound⟩
    have small : |z| ≤ 1 := by exact_mod_cast bound
    rcases Int.abs_le_one_iff.1 small with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [zero,one,one.neg]

end HasHeight
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset
variable {α β γ ι : Type} [Bits α] [Bits β] [Strings γ] [Fintype γ] {s t u k n : ℕ}

@[simp] theorem signedValue_zero (b : F2) : signedValue (0,b) = 0 := if_pos rfl

@[simp] theorem signedValue_one (b : F2) : signedValue (1,b) = bitSign b := if_neg (by decide : ¬(1 : F2) = 0)

theorem signedValue_test (P : Prop) [Decidable P] : signedValue (if P then 1 else 0,0) = (ind (P)) := by
  split_ifs with h
  · rw [signedValue_one,bitSign_zero,ind_pos h]
  · rw [signedValue_zero,ind_neg h]

theorem signedValue_mul (a b : F2 × F2) : signedValue (a.1*b.1,a.2 + b.2) = signedValue a*signedValue b := by
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [bitSign_add]

theorem hasHeight_signedValue (a : F2 × F2) : HasHeight 0 (signedValue a) := by
  rw [HasHeight.zero_iff,signedValue]
  split_ifs
  exacts [.inl rfl,.inr (bitSign_eq_or _)]

theorem HasHeight.exists_signedValue {t : ℝ} (h : HasHeight 0 t) : ∃ a,t = signedValue a := by
  rcases HasHeight.zero_iff.1 h with rfl | rfl | rfl
  exacts [⟨(0,1),by simp⟩,⟨(1,0),by simp⟩,⟨(1,1),by rw [signedValue_one,bitSign_one]⟩]

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset

structure Translations (G Δ : Type) [AddCommGroup G] [Bits Δ] where
  act : G → Δ → Δ
  act_zero : ∀ δ,act 0 δ = δ
  act_act : ∀ a b δ,act a (act b δ) = act (a + b) δ
  wiring : ∀ a,HasCirc (act a) 0

namespace Translations
variable {G Δ : Type} [AddCommGroup G] [Bits Δ] (A : Translations G Δ)
@[simp] theorem zero_apply (δ : Δ) : A.act 0 δ = δ := A.act_zero δ
@[simp] theorem act_apply (a b : G) (δ : Δ) : A.act a (A.act b δ) = A.act (a+b) δ := A.act_act a b δ
end Translations

variable {G K Δ Δ' α γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits Δ] [Bits Δ'] [Bits α]

namespace Translations

theorem circ {A : Translations G Δ} {a : G} {f : α → Δ} {s : ℕ} (h : HasCirc f s) :
    HasCirc (fun x => A.act a (f x)) s := ((A.wiring a).comp h).mono (by omega)

def arrays (G α : Type) [AddCommGroup G] [Finite G] [Bits α] : Translations G (G → α) :=
  ⟨fun a D b => D (b + a),by simp,by simp [add_assoc],fun _ => Circ.reindex Circ.id _⟩

def common (G α : Type) [AddCommGroup G] [Bits α] : Translations G α :=
  ⟨fun _ x => x,by simp,by simp,fun _ => Circ.id⟩

def prod (A : Translations G Δ) (B : Translations G Δ') : Translations G (Δ × Δ') :=
  ⟨fun a p => (A.act a p.1,B.act a p.2),by simp,by simp,fun a => by (refine HasCirc.mono (HasCirc.prodMk ((circ ((Circ.fst Circ.id)))) ((circ ((Circ.snd Circ.id))))) ?_; exact le_rfl)⟩

abbrev withArray [Finite G] (A : Translations G Δ) (γ : Type) [Bits γ] : Translations G (Δ × (G → γ)) :=
  A.prod (arrays G γ)

def restrict (A : Translations G Δ) (β : K →+ G) : Translations K Δ :=
  ⟨fun b => A.act (β b),by simp,by simp,fun _ => A.wiring _⟩

@[simp] theorem arrays_act [Finite G] (a : G) (D : G → α) : (arrays G α).act a D = fun b => D (b + a) := rfl

@[simp] theorem common_act (a : G) (x : α) : (common G α).act a x = x := rfl

@[simp] theorem prod_act (A : Translations G Δ) (B : Translations G Δ') (a : G) (p : Δ × Δ') :
    (A.prod B).act a p = (A.act a p.1,B.act a p.2) := rfl

@[simp] theorem restrict_act (A : Translations G Δ) (β : K →+ G) (b : K) (δ : Δ) :
    (A.restrict β).act b δ = A.act (β b) δ := rfl

end Translations

def joinSites (k a : ℕ) : Word a × Word k ≃+ Word (k + a) :=
  { (Equiv.prodComm _ _).trans (Fin.appendEquiv k a) with
    map_add' := fun p q => by
      show Fin.append (p.2 + q.2) (p.1 + q.1) = Fin.append p.2 p.1 + Fin.append q.2 q.1
      exact funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i }

def remaining {H K : Type} [AddCommGroup H] [AddCommGroup K] (φ : H × K ≃+ G) : K →+ G :=
  φ.toAddMonoidHom.comp (.inr H K)

@[simp] theorem remaining_apply {H K : Type} [AddCommGroup H] [AddCommGroup K] (φ : H × K ≃+ G) (b : K) :
    remaining φ b = φ (0,b) := rfl

theorem remaining_injective {H K : Type} [AddCommGroup H] [AddCommGroup K] (φ : H × K ≃+ G) :
    Function.Injective (remaining φ) := fun _ _ same => congrArg Prod.snd (φ.injective same)

variable [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] [Strings γ] [Fintype γ]

theorem exists_cosets {β : K →+ G} (injective : Function.Injective β) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (site : I × K ≃ G),
      ∀ i a b,site (i,a + b) = site (i,a) + β b := by
  classical

  obtain ⟨leaders,complement,-⟩ := β.range.exists_isComplement_left 0
  exact ⟨leaders,inferInstance,inferInstance,
    ((Equiv.refl _).prodCongr (β.ofInjective injective).toEquiv).trans (.ofBijective _ complement),
    fun i a b => (by simp [add_assoc] : i.1 + β (a + b) = i.1 + β a + β b)⟩

theorem card_cosets {I : Type} [Fintype I] (site : I × K ≃ G) {index : ℕ}
    (sites : Fintype.card G = index*Fintype.card K) : Fintype.card I = index := by
  rw [← Fintype.card_congr site,Fintype.card_prod] at sites
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := K)) sites

def byCosets {I : Type} (site : I × K ≃ G) (γ : Type) : (K → I → γ) ≃ (G → γ) where
  toFun Y g := Y (site.symm g).2 (site.symm g).1
  invFun Y b i := Y (site (i,b))
  left_inv Y := by simp
  right_inv Y := by simp

theorem byCosets_shift {I : Type} {β : K →+ G} {site : I × K ≃ G} (h : ∀ i a b,site (i,a + b) = site (i,a) + β b)
    (Y : K → I → γ) (a : K) : byCosets site γ (fun b => Y (b + a)) = fun g => byCosets site γ Y (g + β a) := by
  funext g
  obtain ⟨⟨i,b⟩,rfl⟩ := site.surjective g
  simp [byCosets,← h]

theorem byCosets_wiring {I : Type} [Fintype I] (site : I × K ≃ G) : HasCirc (fun Y => byCosets site γ Y) 0 := by
  show HasCirc (fun (Y : K → I → γ) g => Y (site.symm g).2 (site.symm g).1) 0
  (refine HasCirc.mono (HasCirc.pi_const fun i => (Circ.entry ((Circ.entry Circ.id (Prod.snd ((Equiv.symm site) i)))) (Prod.fst ((Equiv.symm site) i)))) ?_; ((try simp only [Nat.mul_zero]) <;> try omega))

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

variable {G K Δ Δ' α γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits Δ] [Bits Δ'] [Bits α]
variable [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] [Strings γ] [Fintype γ] {s t : ℕ}

-- 对每个平移位置使用同一个局部电路，并对全部辅助数组求和。
def IsArrayCount (A : Translations G Δ) (Φ : Δ → ℝ) (s : ℕ) : Prop :=
  ∃ (γ : Type) (_ : Strings γ) (_ : Fintype γ) (σ : Δ × (G → γ) → F2 × F2),len γ ≤ s ∧ HasCirc σ s ∧
    ∀ δ,Φ δ = ∑ Y : G → γ,∏ a,signedValue (σ (A.act a δ,fun b => Y (b + a)))

def IsArraySum (A : Translations G Δ) (Φ : Δ → ℝ) (s : ℕ) : Prop :=
  ∃ e ≤ s*Fintype.card G,IsArrayCount A (fun δ => 2^e*Φ δ) s

theorem signedValue_prod {ι : Type} (S : Finset ι) (x : ι → F2 × F2) :
    signedValue (∏ i ∈ S,(x i).1,∑ i ∈ S,(x i).2) = ∏ i ∈ S,signedValue (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [prod_insert hi,prod_insert hi,sum_insert hi,← ih,← signedValue_mul]

theorem sum_array_pairs {γ' : Type} [Fintype γ'] (f : (G → γ) → (G → γ') → ℝ) :
    ∑ Y : G → γ × γ',f (fun a => (Y a).1) (fun a => (Y a).2) = ∑ Y,∑ Y',f Y Y' :=
  ((Equiv.arrowProdEquivProdArrow G (fun _ => γ) fun _ => γ').sum_comp fun p => f p.1 p.2).trans
    (Fintype.sum_prod_type _)

namespace IsArrayCount
variable {A : Translations G Δ} {Φ Ψ : Δ → ℝ}

theorem mono (h : IsArrayCount A Φ s) (le : s ≤ t) : IsArrayCount A Φ t := by
  obtain ⟨γ,_,_,σ,short,circuit,value⟩ := h
  exact ⟨γ,_,_,σ,short.trans le,circuit.mono le,value⟩

theorem congr (h : IsArrayCount A Φ s) (eq : ∀ δ,Ψ δ = Φ δ) : IsArrayCount A Ψ s := (funext eq : Ψ = Φ) ▸ h

theorem height (h : IsArrayCount A Φ s) (δ : Δ) : HasHeight (s*Fintype.card G) (Φ δ) := by
  obtain ⟨γ,_,_,σ,short,-,value⟩ := h
  rw [value]
  refine HasHeight.sum (h := 0) (fun Y _ => HasHeight.prod (h := 0) fun a _ => hasHeight_signedValue _) ?_
  rw [card_univ,card_strings,len_fun,Nat.mul_comm]
  exact two_pow_le (Nat.mul_le_mul_right _ short)

open Classical in

theorem test (A : Translations G Δ) {P : Δ → Prop} (h : HasCirc P s) :
    IsArrayCount A (fun δ => (ind (∀ a,P (A.act a δ)))) s :=
  ⟨Unit,inferInstance,inferInstance,fun p => (if P p.1 then 1 else 0,0),by simp,by (refine HasCirc.mono (HasCirc.prodMk ((Circ.indicator ((HasCirc.comp h ((Circ.fst Circ.id)))))) ((Circ.const 0))) ?_; ((try simp only [Nat.add_zero]) <;> try omega)),
    fun δ => by simp [signedValue_test,prod_ind]⟩

theorem values (A : Translations G Δ) {Q : Type} [Fintype Q] {σ : Δ → Q → F2 × F2} (h : HasCirc σ s) :
    IsArrayCount A (fun δ => ∏ a,∏ q,signedValue (σ (A.act a δ) q)) (Fintype.card Q*2 + s) := by
  have product : HasCirc (fun x : Q → F2 × F2 => (∏ q,(x q).1,∑ q,(x q).2)) (Fintype.card Q*2) := by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prod univ fun i a => (Circ.fst ((Circ.entry Circ.id i))))) ((HasCirc.sum univ fun i a => (Circ.snd ((Circ.entry Circ.id i)))))) ?_; ((try simp only [Complexity.len_F2,Finset.card_univ,Nat.zero_add,Nat.mul_one]) <;> omega))
  exact ⟨Unit,inferInstance,inferInstance,_,by simp,product.comp (h.comp (Circ.fst Circ.id)),
    fun δ => by simp [signedValue_prod]⟩

theorem mul (hΦ : IsArrayCount A Φ s) (hΨ : IsArrayCount A Ψ t) :
    IsArrayCount A (fun δ => Φ δ*Ψ δ) (s + t + 2) := by
  obtain ⟨γ,_,_,σ,short,circuit,value⟩ := hΦ
  obtain ⟨γ',_,_,σ',short',circuit',value'⟩ := hΨ
  refine ⟨γ × γ',inferInstance,inferInstance,
    fun p =>
      let x := σ (p.1,fun a => (p.2 a).1)
      let y := σ' (p.1,fun a => (p.2 a).2)
      (x.1*y.1,x.2 + y.2),
    by (try simp only [Complexity.len_prod]); omega,by (refine HasCirc.mono (HasCirc.share ((HasCirc.comp circuit ((HasCirc.prodMk ((Circ.fst Circ.id)) ((HasCirc.pi_const fun i => (Circ.fst ((Circ.entry ((Circ.snd Circ.id)) i))))))))) ((HasCirc.share ((HasCirc.comp circuit' ((HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((HasCirc.pi_const fun i => (Circ.snd ((Circ.entry ((Circ.snd ((Circ.fst Circ.id)))) i))))))))) ((HasCirc.prodMk ((HasCirc.mul ((Circ.fst ((Circ.snd ((Circ.fst Circ.id)))))) ((Circ.fst ((Circ.snd Circ.id)))))) ((HasCirc.add ((Circ.snd ((Circ.snd ((Circ.fst Circ.id)))))) ((Circ.snd ((Circ.snd Circ.id))))))))))) ?_; ((try simp only [Complexity.len_F2,Nat.zero_add,Nat.add_zero,Nat.mul_zero]) <;> omega)),fun δ => ?_⟩
  simp only [signedValue_mul,prod_mul_distrib]
  rw [value,value',sum_mul_sum,← sum_array_pairs]

theorem sum {Φ : Δ × (G → γ) → ℝ} (h : IsArrayCount (A.withArray γ) Φ s) :
    IsArrayCount A (fun δ => ∑ Y,Φ (δ,Y)) (s + len γ) := by
  obtain ⟨γ',_,_,σ,short,circuit,value⟩ := h
  refine ⟨γ × γ',inferInstance,inferInstance,fun p => σ ((p.1,fun a => (p.2 a).1),fun a => (p.2 a).2),
    by (try simp only [Complexity.len_prod]); omega,by (refine HasCirc.mono (HasCirc.comp circuit ((HasCirc.prodMk ((HasCirc.prodMk ((Circ.fst Circ.id)) ((HasCirc.pi_const fun i => (Circ.fst ((Circ.entry ((Circ.snd Circ.id)) i))))))) ((HasCirc.pi_const fun i => (Circ.snd ((Circ.entry ((Circ.snd Circ.id)) i)))))))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> omega)),fun δ => ?_⟩
  simp only [value]
  rw [← sum_array_pairs]
  rfl

theorem comp {B : Translations G Δ'} {g : Δ' → Δ} (h : IsArrayCount A Φ s) (hg : HasCirc g t)
    (commutes : ∀ a δ,g (B.act a δ) = A.act a (g δ)) : IsArrayCount B (fun δ => Φ (g δ)) (s + t) := by
  obtain ⟨γ,_,_,σ,short,circuit,value⟩ := h
  exact ⟨γ,inferInstance,inferInstance,fun p => σ (g p.1,p.2),by omega,by (refine HasCirc.mono (HasCirc.comp circuit ((HasCirc.prodMk ((HasCirc.comp hg ((Circ.fst Circ.id)))) ((Circ.snd Circ.id))))) ?_; ((try simp only [Nat.add_zero]) <;> try omega)),
    fun δ => by simp only [value,commutes]⟩

theorem check (A : Translations G Δ) {g : Δ → γ} (hg : HasCirc g t) :
    IsArrayCount (A.withArray γ) (fun p => (ind (p.2 = fun a => g (A.act a p.1)))) (t + 2*len γ) :=
  (test (A.withArray γ) (P := fun p => p.2 0 = g p.1) (by (refine HasCirc.mono (Circ.eq ((Circ.entry ((Circ.snd Circ.id)) 0)) ((HasCirc.comp hg ((Circ.fst Circ.id))))) ?_; ((try simp only [Nat.zero_add,Nat.add_zero]) <;> try omega)))).congr fun p => by simp [funext_iff]

theorem subst {Φ : Δ × (G → γ) → ℝ} {g : Δ → γ} (h : IsArrayCount (A.withArray γ) Φ s) (hg : HasCirc g t) :
    IsArrayCount A (fun δ => Φ (δ,fun a => g (A.act a δ))) (s + t + 3*len γ + 2) :=
  (((check A hg).mul h).sum.congr fun δ => by simp).mono (by omega)

theorem sum_common {Φ : Δ × γ → ℝ} (h : IsArrayCount (A.prod (common G γ)) Φ s) :
    IsArrayCount A (fun δ => ∑ y,Φ (δ,y)) (s + Fintype.card G*(2*len γ + 1) + len γ + 2) := by
  obtain ⟨γ',_,_,σ,short,circuit,value⟩ := h
  have ownCopy : IsArrayCount (A.withArray γ)
      (fun p => ∑ Y : G → γ',∏ a,signedValue (σ ((A.act a p.1,p.2 a),fun b => Y (b + a)))) s :=
    ⟨γ',inferInstance,inferInstance,fun p => σ ((p.1.1,p.1.2 0),p.2),short,by (refine HasCirc.mono (HasCirc.comp circuit ((HasCirc.prodMk ((HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((Circ.entry ((Circ.snd ((Circ.fst Circ.id)))) 0)))) ((Circ.snd Circ.id))))) ?_; ((try simp only [Nat.add_zero]) <;> try omega)),fun p => by simp⟩
  have compare : HasCirc (fun p : Δ × (G → γ) => ∀ b,p.2 b = p.2 0) (Fintype.card G*(2*len γ + 1)) := by (refine HasCirc.mono (Circ.all fun i => (Circ.eq ((Circ.entry ((Circ.snd Circ.id)) i)) ((Circ.entry ((Circ.snd Circ.id)) 0)))) ?_; ((try simp only [Nat.zero_add,Nat.add_zero]) <;> try omega))
  refine (((test (A.withArray γ) compare).mul ownCopy).sum.congr fun δ => ?_).mono (by omega)
  have constant (Y : G → γ) : (ind (∀ a b,Y (b + a) = Y (0 + a))) = ∑ y,(ind (Y = fun _ => y)) := by
    rw [sum_eq_single (Y 0) (fun y _ hy => ind_neg fun h => hy (congrFun h 0).symm) (by simp)]
    exact ind_congr ⟨fun h => funext fun b => by simpa using h 0 b,fun h a b => by rw [h]⟩
  simp only [prod_act,arrays_act,constant,sum_mul]
  rw [sum_comm]
  simp only [sum_ind_eq,value,prod_act,common_act]

theorem restrict (h : IsArrayCount A Φ s) {β : K →+ G} (injective : Function.Injective β) {index : ℕ}
    (sites : Fintype.card G = index*Fintype.card K) : IsArrayCount (A.restrict β) Φ (index*(s + 2)) := by
  obtain ⟨γ,_,_,σ,short,circuit,value⟩ := h
  obtain ⟨I,_,_,site,cosets⟩ := exists_cosets injective
  obtain rfl := card_cosets site sites
  have copies : HasCirc (fun (p : Δ × (K → I → γ)) i =>
      σ (A.act (site (i,0)) p.1,fun g => byCosets site γ p.2 (g + site (i,0)))) (Fintype.card I*s) := by
    (refine HasCirc.mono (HasCirc.pi_const fun i => (HasCirc.comp circuit ((HasCirc.prodMk ((circ ((Circ.fst Circ.id)))) ((HasCirc.pi_const fun i_1 => (Circ.entry ((HasCirc.comp (byCosets_wiring site) ((Circ.snd Circ.id)))) (i_1 + site (i,0))))))))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega))
  have product : HasCirc (fun x : I → F2 × F2 => (∏ i,(x i).1,∑ i,(x i).2)) (Fintype.card I*2) := by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prod univ fun i a => (Circ.fst ((Circ.entry Circ.id i))))) ((HasCirc.sum univ fun i a => (Circ.snd ((Circ.entry Circ.id i)))))) ?_; ((try simp only [Complexity.len_F2,Finset.card_univ,Nat.zero_add,Nat.mul_one]) <;> omega))
  refine ⟨I → γ,inferInstance,inferInstance,_,by (try simp only [Complexity.len_fun]); gcongr; omega,
    (product.comp copies).mono (le_of_eq (by ring)),fun δ => ?_⟩
  rw [value,← (byCosets site γ).sum_comp]
  refine sum_congr rfl fun Y _ => ?_
  rw [← site.prod_comp,Fintype.prod_prod_type,prod_comm]
  refine prod_congr rfl fun a _ => ?_
  simp only [signedValue_prod,byCosets_shift cosets,restrict_act,act_act,add_assoc,← cosets,zero_add]

theorem of_columns {F : Δ → ℝ} (h : IsArrayCount A F s) (φ : K ≃+ G) {γ : Type} [Bits γ] {column : Δ → γ}
    {assemble : (G → γ) → Δ} (wiring : HasCirc assemble 0) (inverse : ∀ δ,(assemble fun a => column (A.act a δ)) = δ) :
    ∃ Φ,IsArrayCount (arrays K γ) Φ (s + 2) ∧ ∀ δ,F δ = Φ fun p => column (A.act (φ p) δ) := by
  have sites : Fintype.card G = 1*Fintype.card K := by rw [Nat.one_mul,Fintype.card_congr φ.toEquiv]
  obtain ⟨γ',_,_,σ,short,circuit,value⟩ := h.restrict (β := φ.toAddMonoidHom) φ.injective sites
  refine ⟨_,⟨γ',inferInstance,inferInstance,fun p => σ (assemble fun g => p.1 (φ.symm g),p.2),
    by omega,by (refine HasCirc.mono (HasCirc.comp circuit ((HasCirc.prodMk ((HasCirc.comp wiring ((HasCirc.pi_const fun i => (Circ.entry ((Circ.fst Circ.id)) ((AddEquiv.symm φ) i)))))) ((Circ.snd Circ.id))))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega)),fun _ => rfl⟩,fun δ => ?_⟩
  simp only [value,arrays_act,map_add,AddEquiv.apply_symm_apply,← A.act_act,inverse]
  rfl

theorem isArraySum (h : IsArrayCount A Φ s) : IsArraySum A Φ s := ⟨0,Nat.zero_le _,h.congr fun δ => by simp⟩

end IsArrayCount

namespace IsArraySum
variable {A : Translations G Δ} {Φ Ψ : Δ → ℝ}

theorem mono (h : IsArraySum A Φ s) (le : s ≤ t) : IsArraySum A Φ t :=
  let ⟨e,he,count⟩ := h
  ⟨e,he.trans (Nat.mul_le_mul_right _ le),count.mono le⟩

theorem congr (h : IsArraySum A Φ s) (eq : ∀ δ,Ψ δ = Φ δ) : IsArraySum A Ψ s := (funext eq : Ψ = Φ) ▸ h

theorem mul (hΦ : IsArraySum A Φ s) (hΨ : IsArraySum A Ψ t) : IsArraySum A (fun δ => Φ δ*Ψ δ) (s + t + 2) :=
  let ⟨e,he,count⟩ := hΦ
  let ⟨e',he',count'⟩ := hΨ
  ⟨e + e',by simp only [Nat.add_mul]; omega,(count.mul count').congr fun δ => by ring⟩

theorem sum {Φ : Δ × (G → γ) → ℝ} (h : IsArraySum (A.withArray γ) Φ s) :
    IsArraySum A (fun δ => ∑ Y,Φ (δ,Y)) (s + len γ) :=
  let ⟨e,he,count⟩ := h
  ⟨e,he.trans (Nat.mul_le_mul_right _ (by omega)),count.sum.congr fun _ => mul_sum ..⟩

theorem comp {B : Translations G Δ'} {g : Δ' → Δ} (h : IsArraySum A Φ s) (hg : HasCirc g t)
    (commutes : ∀ a δ,g (B.act a δ) = A.act a (g δ)) : IsArraySum B (fun δ => Φ (g δ)) (s + t) :=
  let ⟨e,he,count⟩ := h
  ⟨e,he.trans (Nat.mul_le_mul_right _ (by omega)),count.comp hg commutes⟩

theorem subst {Φ : Δ × (G → γ) → ℝ} {g : Δ → γ} (h : IsArraySum (A.withArray γ) Φ s) (hg : HasCirc g t) :
    IsArraySum A (fun δ => Φ (δ,fun a => g (A.act a δ))) (s + t + 3*len γ + 2) :=
  let ⟨e,he,count⟩ := h
  ⟨e,he.trans (Nat.mul_le_mul_right _ (by omega)),count.subst hg⟩

theorem restrict (h : IsArraySum A Φ s) {β : K →+ G} (injective : Function.Injective β) {index : ℕ}
    (sites : Fintype.card G = index*Fintype.card K) : IsArraySum (A.restrict β) Φ (index*(s + 2)) :=
  let ⟨e,he,count⟩ := h
  ⟨e,he.trans (by rw [sites]; linarith [Nat.zero_le (index*Fintype.card K)]),count.restrict injective sites⟩

theorem sum_larger {B : Translations K Δ} {β : K →+ G} {Φ : Δ × (G → γ) → ℝ}
    (h : IsArraySum (B.prod ((arrays G γ).restrict β)) Φ s) (injective : Function.Injective β) {index : ℕ}
    (sites : Fintype.card G = index*Fintype.card K) :
    IsArraySum B (fun δ => ∑ Y,Φ (δ,Y)) (s + index*len γ) := by
  obtain ⟨I,_,_,site,cosets⟩ := exists_cosets injective
  obtain rfl := card_cosets site sites
  have grouped : IsArraySum (B.withArray (I → γ)) (fun p => Φ (p.1,byCosets site γ p.2)) (s + 0) :=
    h.comp (by (refine HasCirc.mono (HasCirc.prodMk ((Circ.fst Circ.id)) ((HasCirc.comp (byCosets_wiring site) ((Circ.snd Circ.id))))) ?_; exact le_rfl)) fun a p => by simp [byCosets_shift cosets]
  exact (grouped.sum.congr fun δ => ((byCosets site γ).sum_comp fun Y => Φ (δ,Y)).symm).mono (by simp)

end IsArraySum
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset
variable {Δ Δ' α β ι : Type} [Bits Δ] [Bits Δ'] {r r' : ℕ}

def Reads (r : ℕ) (f : Δ → α) : Prop :=
  ∃ S : Finset (Idx Δ),S.card ≤ r ∧ ∀ δ δ',(∀ i ∈ S,bit i δ = bit i δ') → f δ = f δ'

namespace Reads
variable {f : Δ → α} {g : Δ → β}

theorem mono (h : Reads r f) (le : r ≤ r') : Reads r' f := h.imp fun _ h => ⟨h.1.trans le,h.2⟩

theorem const (x : α) : Reads r fun _ : Δ => x := ⟨∅,by simp,fun _ _ _ => rfl⟩

theorem determines (h : Reads r f) (determined : ∀ δ δ',f δ = f δ' → g δ = g δ') : Reads r g :=
  h.imp fun _ h => ⟨h.1,fun δ δ' same => determined δ δ' (h.2 δ δ' same)⟩

theorem map (h : Reads r f) (φ : α → β) : Reads r fun δ => φ (f δ) := h.determines fun _ _ => congrArg φ

theorem pair (hf : Reads r f) (hg : Reads r' g) : Reads (r + r') fun δ => (f δ,g δ) := by
  classical
  obtain ⟨S,hS,hf⟩ := hf
  obtain ⟨T,hT,hg⟩ := hg
  exact ⟨S ∪ T,(card_union_le _ _).trans (by omega),fun δ δ' same =>
    Prod.ext (hf δ δ' fun i hi => same i (by simp [hi])) (hg δ δ' fun i hi => same i (by simp [hi]))⟩

theorem of_family (T : Finset ι) {f : ι → Δ → α} (h : ∀ i,Reads r (f i))
    (determined : ∀ δ δ',(∀ i ∈ T,f i δ = f i δ') → g δ = g δ') : Reads (T.card*r) g := by
  classical
  choose S few depends using h
  exact ⟨T.biUnion S,card_biUnion_le_card_mul _ _ _ fun i _ => few i,fun δ δ' same =>
    determined δ δ' fun i hi => depends i δ δ' fun j hj => same j (mem_biUnion.2 ⟨i,hi,hj⟩)⟩

theorem all [Faithful Δ] (f : Δ → α) : Reads (len Δ) f :=
  ⟨univ,card_idx.le,fun _ _ same => congrArg f (ext_bits fun i => same i (mem_univ i))⟩

theorem comp {φ : Δ' → Δ} (h : Reads r f) (wiring : HasCirc φ 0) : Reads r fun δ => f (φ δ) := by
  obtain ⟨S,few,depends⟩ := h
  obtain ⟨n,zero,W,circuit,outputs⟩ := wiring
  obtain rfl := Nat.le_zero.1 zero
  cases circuit
  have one (j : Idx Δ) : Reads 1 fun δ => bit j (φ δ) := by
    rcases outputs j with ⟨i,hi⟩ | ⟨c,hc⟩
    · exact hi ▸ ⟨{i},by simp,fun _ _ same => same i (by simp)⟩
    · exact hc ▸ const c
  exact (of_family S one fun δ δ' => depends _ _).mono (by omega)

theorem exists_table [Nonempty α] (h : Reads r f) :
    ∃ (address : Δ → Word r) (table : Word r → α),HasCirc address 0 ∧ ∀ δ,f δ = table (address δ) := by
  obtain ⟨S,few,depends⟩ := h
  let address (δ : Δ) := recode (Word r) fun i : S => bit i.1 δ
  have determined : f.FactorsThrough address := fun δ δ' same =>
    depends δ δ' fun i hi => congrFun (recode_injective (α := S → F2) (by simpa using few) same) ⟨i,hi⟩
  obtain ⟨table,value⟩ := (Function.factorsThrough_iff f).1 determined
  exact ⟨address,table,by unfold address; (refine HasCirc.mono (Circ.recode ((HasCirc.pi_const fun i => (Circ.bit Circ.id)))) ?_; ((try simp only [Nat.mul_zero]) <;> try omega)),congrFun value⟩

theorem hasCirc [Bits α] [Nonempty α] (h : Reads r f) : HasCirc f (2^r*(r + 2*len α)) := by
  obtain ⟨address,table,wiring,value⟩ := h.exists_table
  exact (((HasCirc.table table).comp wiring).congr value).mono (by simp)

end Reads
end Superlinear
end

noncomputable section
namespace Superlinear
open Finset

def NearModOne (ε u v : ℝ) : Prop := dist (u : UnitAddCircle) (v : UnitAddCircle) ≤ ε

namespace NearModOne
variable {ε ε' u v w u' v' : ℝ}

theorem of_abs (h : |u - v| ≤ ε) : NearModOne ε u v := by
  rw [NearModOne,dist_eq_norm,← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans h

theorem of_eq (h : u = v) : NearModOne 0 u v := of_abs (by simp [h])

theorem intCast (y z : ℤ) : NearModOne 0 y z := by
  have zero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n,by simp⟩
  rw [NearModOne,zero,zero,dist_self]

theorem mono (h : NearModOne ε u v) (le : ε ≤ ε') : NearModOne ε' u v := le_trans h le

theorem add (h : NearModOne ε u v) (h' : NearModOne ε' u' v') : NearModOne (ε + ε') (u + u') (v + v') := by
  rw [NearModOne,AddCircle.coe_add,AddCircle.coe_add]
  exact (dist_add_add_le (u : UnitAddCircle) u' v v').trans (add_le_add h h')

theorem trans (h : NearModOne ε u v) (h' : NearModOne ε' v w) : NearModOne (ε + ε') u w :=
  (dist_triangle _ _ _).trans (add_le_add h h')

theorem mul {n : ℕ} {c : ℝ} (h : NearModOne ε u v) (hc : HasHeight n c) :
    NearModOne (2^n*ε) (c*u) (c*v) := by
  obtain ⟨⟨c,rfl⟩,bound⟩ := hc
  rw [NearModOne,dist_eq_norm] at h ⊢
  simp only [← zsmul_eq_mul,AddCircle.coe_zsmul,← smul_sub]
  exact (norm_zsmul_le _ _).trans (mul_le_mul bound h (norm_nonneg _) (by positivity))

theorem sum {ι : Type} [Fintype ι] {u v : ι → ℝ} (h : ∀ i,NearModOne ε (u i) (v i)) :
    NearModOne (Fintype.card ι*ε) (∑ i,u i) (∑ i,v i) := by
  simpa [NearModOne] using dist_sum_sum_le_of_le univ fun i _ => h i

end NearModOne

theorem not_nearModOne_half_add (u : ℝ) : ¬NearModOne (1 / 4) (1 / 2 + u) u := by
  rw [NearModOne,AddCircle.coe_add,dist_add_self_left,AddCircle.norm_half_period_eq]
  norm_num

def Splits {X : Type} (Piece : (X → ℝ) → Prop) (m : ℕ) (ε : ℝ) (P : X → Prop) (F : X → ℝ) : Prop :=
  ∃ pieces : List (X → ℝ),pieces.length ≤ m ∧ (∀ S ∈ pieces,Piece S) ∧
    ∀ x,P x → NearModOne ε (F x) (pieces.sum x)

namespace Splits
variable {X X' : Type} {Piece : (X → ℝ) → Prop} {m m' : ℕ} {ε ε' : ℝ} {P : X → Prop} {F : X → ℝ}

theorem single {S : X → ℝ} (piece : Piece S) (near : ∀ x,P x → NearModOne ε (F x) (S x)) : Splits Piece 1 ε P F :=
  ⟨[S],le_rfl,by simpa using piece,by simpa using near⟩

theorem map {Piece' : (X' → ℝ) → Prop} {P' : X' → Prop} {F' : X' → ℝ} (h : Splits Piece m ε P F)
    (T : (X → ℝ) → X' → ℝ) (additive : ∀ S S' x,T (S + S') x = T S x + T S' x) (le : m ≤ m')
    (closed : ∀ S,Piece S → Piece' (T S))
    (near : ∀ S : X → ℝ,(∀ x,P x → NearModOne ε (F x) (S x)) → ∀ x,P' x → NearModOne ε' (F' x) (T S x)) :
    Splits Piece' m' ε' P' F' := by
  obtain ⟨pieces,few,kind,value⟩ := h
  have total : T pieces.sum = (pieces.map T).sum :=
    map_list_sum (AddMonoidHom.mk' T fun S S' => funext (additive S S')) pieces
  exact ⟨pieces.map T,by simpa using few.trans le,List.forall_mem_map.2 fun S hS => closed S (kind S hS),
    total ▸ near _ value⟩

theorem add {F' : X → ℝ} (h : Splits Piece m ε P F) (h' : Splits Piece m' ε' P F') :
    Splits Piece (m + m') (ε + ε') P fun x => F x + F' x := by
  obtain ⟨l,few,kind,value⟩ := h
  obtain ⟨l',few',kind',value'⟩ := h'
  refine ⟨l ++ l',by simp; omega,fun S hS => (List.mem_append.1 hS).elim (kind S) (kind' S),fun x hx => ?_⟩
  rw [List.sum_append]
  exact (value x hx).add (value' x hx)

theorem mono {Piece' : (X → ℝ) → Prop} (h : Splits Piece m ε P F) (kind : ∀ S,Piece S → Piece' S) (hm : m ≤ m')
    (hε : ε ≤ ε') : Splits Piece' m' ε' P F :=
  h.map id (fun _ _ _ => rfl) hm kind fun _ near x hx => (near x hx).mono hε

theorem bind {Piece' : (X → ℝ) → Prop} (h : Splits Piece m ε P F) (ε0 : 0 ≤ ε')
    (again : ∀ S,Piece S → Splits Piece' m' ε' P S) : Splits Piece' (m*m') (ε + m*ε') P F := by
  obtain ⟨pieces,few,kind,value⟩ := h
  have total : Splits Piece' (pieces.length*m') (pieces.length*ε') P pieces.sum := by
    clear few value
    induction pieces with
    | nil => exact ⟨[],by simp,by simp,fun _ _ => .of_abs (by simp)⟩
    | cons S l ih =>
      exact ((again S (kind S (by simp))).add (ih fun S hS => kind S (by simp [hS]))).mono (fun _ h => h)
        (le_of_eq (by rw [List.length_cons]; ring)) (le_of_eq (by rw [List.length_cons]; push_cast; ring))
  exact total.map id (fun _ _ _ => rfl) (by gcongr) (fun _ h => h) fun S near x hx =>
    ((value x hx).trans (near x hx)).mono (by gcongr)

end Splits
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

variable {G K X X' γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits X] [Bits X']

def IsInvariantSum (A : Translations G X) (w k S : ℕ) (F : X → ℝ) : Prop :=
  ∃ (β : Word k →+ G) (count : X × Word w → ℝ) (s : ℕ),Function.Injective β ∧ s*2^k ≤ S ∧
    IsArrayCount ((A.restrict β).prod (common _ _)) count s ∧ ∀ x,F x = ∑ τ,count (x,τ) / 2^num τ

-- 每次减半降低规模指数，产生有界个数的近似项。
def Halving (a c : ℕ) : Prop :=
  ∀ (K d w k σ : ℕ) (F : (Word K → Word d) → ℝ),c*(2^K*d + w*4^k) ≤ 2^σ → σ + c ≤ w →
    IsInvariantSum (arrays _ _) w (k + a) (2^(σ + 1)) F →
    Splits (IsInvariantSum (arrays _ _) w k (2^σ)) c (1 / 2^k) (fun _ => True) F

theorem two_pow_le_card [Fintype G] {k : ℕ} {β : Word k →+ G} (h : Function.Injective β) :
    2^k ≤ Fintype.card G := by
  simpa using Fintype.card_le_of_injective β h

namespace IsInvariantSum
variable {A : Translations G X} {w k S S' s t : ℕ} {F : X → ℝ}

theorem mono (h : IsInvariantSum A w k S F) (le : S ≤ S') : IsInvariantSum A w k S' F :=
  let ⟨β,count,s,injective,size,rest⟩ := h
  ⟨β,count,s,injective,size.trans le,rest⟩

theorem of_restrict {α : K →+ G} (injective : Function.Injective α) (h : IsInvariantSum (A.restrict α) w k S F) :
    IsInvariantSum A w k S F :=
  let ⟨β,count,s,injective',rest⟩ := h
  ⟨α.comp β,count,s,injective.comp injective',rest⟩

variable [Fintype G] [DecidableEq G]

theorem comp {B : Translations G X'} {g : X' → X} (h : IsInvariantSum A w k S F) (hg : HasCirc g t)
    (commutes : ∀ a x,g (B.act a x) = A.act a (g x)) :
    IsInvariantSum B w k (S + t*Fintype.card G) fun x => F (g x) := by
  obtain ⟨β,count,s,injective,size,isCount,value⟩ := h
  have changed : IsArrayCount ((B.restrict β).prod (common _ (Word w))) (fun p => count (g p.1,p.2)) (s + t) :=
    isCount.comp (g := fun p : X' × Word w => (g p.1,p.2)) (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.comp hg ((Circ.fst Circ.id)))) ((Circ.snd Circ.id))) ?_; ((try simp only [Nat.add_zero]) <;> try omega))) fun a p => by simp [commutes]
  refine ⟨β,_,_,injective,?_,changed,fun x => value _⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add size (Nat.mul_le_mul_left _ (two_pow_le_card injective))

theorem mul {C : X → ℝ} (h : IsInvariantSum A w k S F) (hC : IsArrayCount A C t) :
    IsInvariantSum A w k (S + (t + 4)*Fintype.card G) fun x => C x*F x := by
  obtain ⟨β,count,s,injective,size,isCount,value⟩ := h
  obtain ⟨I,_,_,site,-⟩ := exists_cosets injective
  have sites : Fintype.card G = Fintype.card I*Fintype.card (Word k) := by
    rw [← Fintype.card_congr site,Fintype.card_prod]
  have factor : IsArrayCount ((A.restrict β).prod (common _ (Word w))) (fun p => C p.1) _ :=
    (hC.restrict injective sites).comp (Circ.fst Circ.id) fun _ _ => rfl
  refine ⟨β,_,_,injective,?_,factor.mul isCount,fun x => by simp only [value,mul_sum,mul_div_assoc]⟩
  have fewer := two_pow_le_card injective
  rw [sites,card_word] at fewer ⊢
  linarith

theorem sum [Strings γ] [Fintype γ] {F : X × (G → γ) → ℝ} (h : IsInvariantSum (A.withArray γ) w k S F) :
    IsInvariantSum A w k (S + len γ*Fintype.card G) fun x => ∑ Y,F (x,Y) := by
  obtain ⟨β,count,s,injective,size,isCount,value⟩ := h
  obtain ⟨I,_,_,site,cosets⟩ := exists_cosets injective
  have grouped : IsArrayCount (((A.restrict β).prod (common _ (Word w))).withArray (I → γ))
      (fun p => count ((p.1.1,byCosets site γ p.2),p.1.2)) (s + 0) :=
    isCount.comp (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((HasCirc.comp (byCosets_wiring site) ((Circ.snd Circ.id)))))) ((Circ.snd ((Circ.fst Circ.id))))) ?_; exact le_rfl)) fun a p => by simp [byCosets_shift cosets]
  refine ⟨β,_,_,injective,?_,grouped.sum,fun x => ?_⟩
  · rw [← Fintype.card_congr site]
    (try simp only [Complexity.len_fun,Superlinear.card_word,Fintype.card_prod,Nat.add_zero])
    linarith
  · simp only [value,Finset.sum_div]
    rw [← (byCosets site γ).sum_comp,sum_comm]

theorem sum_common [Strings γ] [Fintype γ] {F : X × γ → ℝ} (h : IsInvariantSum (A.prod (common G γ)) w k S F) :
    IsInvariantSum A w k (S + (Fintype.card G*(2*len γ + 1) + len γ + 2)*Fintype.card G)
      fun x => ∑ y,F (x,y) := by
  obtain ⟨β,count,s,injective,size,isCount,value⟩ := h
  have reordered : IsArrayCount (((A.restrict β).prod (common _ (Word w))).prod (common _ γ))
      (fun p => count ((p.1.1,p.2),p.1.2)) (s + 0) := isCount.comp (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((Circ.snd Circ.id)))) ((Circ.snd ((Circ.fst Circ.id))))) ?_; exact le_rfl)) fun _ _ => rfl
  refine ⟨β,_,_,injective,?_,reordered.sum_common,fun x => ?_⟩
  · have fewer := two_pow_le_card injective
    calc _ = s*2^k + (2^k*(2*len γ + 1) + len γ + 2)*2^k := by rw [card_word]; ring
      _ ≤ _ := by gcongr
  · simp only [value,Finset.sum_div]
    rw [sum_comm]

theorem truncate {w' : ℕ} (h : IsInvariantSum A w' k S F) (le : w ≤ w') :
    ∃ F',IsInvariantSum A w k S F' ∧ ∀ x,|F x - F' x| ≤ 2^w'*(2^S / 2^2^w) := by
  obtain ⟨β,count,s,injective,size,isCount,value⟩ := h
  have padded : IsArrayCount ((A.restrict β).prod (common _ (Word w))) (fun p => count (p.1,bin w' (num p.2))) s :=
    isCount.comp (g := fun p : X × Word w => (p.1,bin w' (num p.2))) (t := 0) (by (refine HasCirc.mono (HasCirc.prodMk ((Circ.fst Circ.id)) ((Circ.bin_num ((Circ.snd Circ.id))))) ?_; exact le_rfl)) fun _ _ => rfl
  refine ⟨_,⟨β,_,s,injective,size,padded,fun _ => rfl⟩,fun x => ?_⟩
  let term (τ : ℕ) := count (x,bin w' τ) / 2^τ
  have all : F x = ∑ τ ∈ range (2^w'),term τ :=
    (value x).trans ((sum_congr rfl fun τ _ => by simp only [term,Complexity.bin_num]).trans (sum_num term))
  have small (τ : ℕ) (large : 2^w ≤ τ) : |term τ| ≤ 2^S / 2^2^w := by
    rw [abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^τ)]
    exact div_le_div₀ (by positivity) ((isCount.height _).mono (by simpa using size)).2 (by positivity)
      (pow_le_pow_right₀ (by norm_num) large)
  show |F x - ∑ τ : Word w,term (num τ)| ≤ _
  rw [all,sum_num term,← sum_range_add_sum_Ico term (two_pow_le le),add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun τ hτ => small τ (mem_Ico.1 hτ).1).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  gcongr
  exact_mod_cast Nat.sub_le _ _

end IsInvariantSum
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

structure Budget where

  k : ℕ

  size : ℕ

  accuracy : ℕ

  unit : ℕ

  w : ℕ
  unit_pos : 0 < unit
  w_pos : 0 < w

def Budget.Allows (t : Budget) (G : Type) [Fintype G] : Prop := t.w*Fintype.card G*Fintype.card G ≤ t.unit

variable {G K Δ Δ' γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits Δ] [Bits Δ'] [Strings γ] [Fintype γ]

def Easy (t : Budget) (A : Translations G Δ) (g : ℕ) (P : Δ → Prop) (F : Δ → ℝ) : Prop :=
  Splits (IsInvariantSum (A.prod (common G (Word (2*t.w)))) (2*t.w) t.k (t.size + g*t.unit))
    (m := g)
    (ε := 2^(g*t.unit) / 2^t.accuracy)
    (P := fun p => P p.1 ∧ num p.2 + g*2^t.w < 2^(2*t.w))
    (F := fun p => F p.1 / 2^num p.2)

namespace Budget
variable (t : Budget) {g g' n τ : ℕ}

theorem size_mono (le : g ≤ g' := by omega) : t.size + g*t.unit ≤ t.size + g'*t.unit := by gcongr

theorem room_mono (room : τ + g'*2^t.w < 2^(2*t.w)) (le : g ≤ g' := by omega) :
    τ + g*2^t.w < 2^(2*t.w) := lt_of_le_of_lt (by gcongr) room

theorem error_mono (le : g ≤ g' := by omega) :
    (2 : ℝ)^(g*t.unit) / 2^t.accuracy ≤ 2^(g'*t.unit) / 2^t.accuracy := by gcongr; norm_num

theorem error_magnified (cost : n ≤ g'*t.unit) :
    (2 : ℝ)^n*(2^(g*t.unit) / 2^t.accuracy) ≤ 2^((g + g')*t.unit) / 2^t.accuracy := by
  rw [← mul_div_assoc,← pow_add,Nat.add_mul]
  gcongr 2^?_ / _
  exacts [one_le_two,by omega]

theorem error_doubled : (2 : ℝ)^(g*t.unit) / 2^t.accuracy + 2^(g*t.unit) / 2^t.accuracy ≤
    2^((g + 1)*t.unit) / 2^t.accuracy :=
  le_trans (le_of_eq (by ring)) (t.error_magnified (n := 1) (g := g) (by have := t.unit_pos; omega))

end Budget

namespace Easy
variable {t : Budget} {A : Translations G Δ} {g g' s : ℕ} {P P' : Δ → Prop} {F F' : Δ → ℝ}

theorem weaken (h : Easy t A g P F) (le : g ≤ g') (same : ∀ δ,P' δ → P δ ∧ F' δ = F δ) : Easy t A g' P' F' := by
  refine Splits.map h id (fun _ _ _ => rfl) le (fun S piece => piece.mono t.size_mono) fun S near p hp => ?_
  obtain ⟨holds,equal⟩ := same _ hp.1
  show NearModOne _ (F' p.1 / _) _
  rw [equal]
  exact (near p ⟨holds,t.room_mono hp.2⟩).mono t.error_mono

theorem mono (h : Easy t A g P F) (le : g ≤ g') : Easy t A g' P F := h.weaken le fun _ h => ⟨h,rfl⟩

theorem of_restrict {β : K →+ G} (injective : Function.Injective β) (h : Easy t (A.restrict β) g P F) :
    Easy t A g P F :=
  Splits.mono h (fun _ piece => .of_restrict injective piece) le_rfl le_rfl

theorem add (h : Easy t A g P F) (h' : Easy t A g P F') : Easy t A (2*g + 1) P fun δ => F δ + F' δ := by
  refine (Splits.add h h').map id (fun _ _ _ => rfl) (by omega) (fun S piece => piece.mono t.size_mono)
    fun S near p hp => ?_
  show NearModOne _ ((F p.1 + F' p.1) / _) _
  rw [add_div]
  exact (near p ⟨hp.1,t.room_mono hp.2⟩).mono (t.error_doubled.trans t.error_mono)

theorem approx (h : Easy t A g P F) (close : ∀ δ,|F' δ - F δ| ≤ 1 / 2^t.accuracy) : Easy t A (g + 1) P F' := by
  refine Splits.map h id (fun _ _ _ => rfl) (by omega) (fun S piece => piece.mono t.size_mono) fun S near p hp => ?_
  have scaled : |F' p.1 / 2^num p.2 - F p.1 / 2^num p.2| ≤ 2^(g*t.unit) / 2^t.accuracy :=
    calc _ = |F' p.1 - F p.1| / 2^num p.2 := by
          rw [← sub_div,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^num p.2)]
      _ ≤ |F' p.1 - F p.1| := div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
      _ ≤ 1 / 2^t.accuracy := close _
      _ ≤ _ := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  exact ((NearModOne.of_abs scaled).trans (near p ⟨hp.1,t.room_mono hp.2⟩)).mono t.error_doubled

variable [Fintype G] [DecidableEq G]

theorem mul {C : Δ → ℝ} (h : Easy t A g P F) (hC : IsArrayCount A C s)
    (cost : (s + 4)*Fintype.card G ≤ g'*t.unit) :
    Easy t A (g + g') (fun δ => C δ ≠ 0 → P δ) fun δ => C δ*F δ := by
  have factor : IsArrayCount (A.prod (common G (Word (2*t.w)))) (fun p => C p.1) s :=
    hC.comp (Circ.fst Circ.id) fun _ _ => rfl
  refine Splits.map h (fun S p => C p.1*S p) (fun _ _ _ => mul_add ..) (by omega)
    (fun S piece => (piece.mul factor).mono (by rw [Nat.add_mul g]; omega)) fun S near p hp => ?_
  show NearModOne _ (C p.1*F p.1 / _) _
  by_cases zero : C p.1 = 0
  · exact (NearModOne.of_eq (by simp [zero])).mono (by positivity)
  rw [mul_div_assoc]
  exact ((near p ⟨hp.1 zero,t.room_mono hp.2⟩).mul (hC.height p.1)).mono
    (t.error_magnified (by rw [Nat.add_mul] at cost; omega))

theorem sum {P : Δ × (G → γ) → Prop} {F : Δ × (G → γ) → ℝ} (h : Easy t (A.withArray γ) g P F)
    (cost : len γ*Fintype.card G ≤ g'*t.unit) :
    Easy t A (g + g') (fun δ => ∀ Y,P (δ,Y)) fun δ => ∑ Y,F (δ,Y) := by
  refine Splits.map h (fun S p => ∑ Y,S ((p.1,Y),p.2)) (fun _ _ _ => sum_add_distrib) (by omega)
    (fun S piece => ?_) fun S near p hp => ?_
  · have reordered := piece.comp (B := (A.prod (common G (Word (2*t.w)))).withArray γ) (t := 0)
      (g := fun p => ((p.1.1,p.2),p.1.2)) (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((Circ.snd Circ.id)))) ((Circ.snd ((Circ.fst Circ.id))))) ?_; exact le_rfl)) fun _ _ => rfl
    exact reordered.sum.mono (by rw [Nat.add_mul g]; omega)
  show NearModOne _ ((∑ Y,F (p.1,Y)) / _) _
  rw [Finset.sum_div]
  refine (NearModOne.sum fun Y => near ((p.1,Y),p.2) ⟨hp.1 Y,t.room_mono hp.2⟩).mono ?_
  rw [card_strings,len_fun,Nat.cast_pow,Nat.cast_ofNat]
  exact t.error_magnified (by rwa [Nat.mul_comm])

theorem transform {B : Translations G Δ'} {P' : Δ' → Prop} {F' : Δ' → ℝ} (h : Easy t A g P F)
    (f : Δ' × Word (2*t.w) → Δ × Word (2*t.w)) (circuit : HasCirc f s) (cost : s*Fintype.card G ≤ g'*t.unit)
    (commutes : ∀ a p,f (B.act a p.1,p.2) = (A.act a (f p).1,(f p).2))
    (same : ∀ p,P' p.1 → num p.2 + (g + g')*2^t.w < 2^(2*t.w) →
      (P (f p).1 ∧ num (f p).2 + g*2^t.w < 2^(2*t.w)) ∧
      NearModOne 0 (F' p.1 / 2^num p.2) (F (f p).1 / 2^num (f p).2)) :
    Easy t B (g + g') P' F' := by
  refine Splits.map h (fun S p => S (f p)) (fun _ _ _ => rfl) (by omega)
    (fun S piece => (piece.comp circuit commutes).mono (by rw [Nat.add_mul]; omega)) fun S near p hp => ?_
  obtain ⟨inRange,sameValue⟩ := same p hp.1 hp.2
  exact (sameValue.trans (near _ inRange)).mono ((zero_add _).trans_le t.error_mono)

theorem div_two_pow (h : Easy t A g P F) (few : t.Allows G) {e : ℕ} (he : e ≤ g'*2^t.w) :
    Easy t A (g + (g' + 10)) P fun δ => F δ / 2^e := by
  have counters : t.w*Fintype.card G ≤ t.unit := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans few
  have adder : HasCirc (fun p : Δ × Word (2*t.w) => (p.1,bin (2*t.w) (num p.2 + e))) (10*t.w) := by (refine HasCirc.mono (HasCirc.prodMk ((Circ.fst Circ.id)) ((Circ.bin_add ((Circ.bin_num ((Circ.snd Circ.id)))) ((Circ.const (bin (2*Budget.w t) e)))))) ?_; ((try simp only [Nat.zero_add,Nat.add_zero]) <;> try omega))
  refine h.transform _ adder (by linarith [Nat.zero_le (g'*t.unit)]) (fun _ _ => rfl) fun p hp room => ?_
  simp only [Nat.add_mul] at room
  simp only [num_bin (by omega : num p.2 + e < 2^(2*t.w))]
  exact ⟨⟨hp,by omega⟩,.of_eq (by rw [pow_add,div_div,mul_comm ((2 : ℝ)^e)])⟩

theorem of_count {β : Word t.k →+ G} (injective : Function.Injective β) (few : t.Allows G)
    (h : IsArrayCount (A.restrict β) F s) (small : s*2^t.k ≤ t.size) : Easy t A 6 (fun _ => True) F := by
  let B := ((A.prod (common G (Word (2*t.w)))).restrict β).prod (common _ (Word (2*t.w)))
  have sameScale := IsArrayCount.test B (P := fun p => p.2 = p.1.2) (s := 4*t.w) (by (refine HasCirc.mono (Circ.eq ((Circ.snd Circ.id)) ((Circ.snd ((Circ.fst Circ.id))))) ?_; ((try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega)))
  have count : IsArrayCount B (fun p => F p.1.1) s := h.comp (Circ.fst (Circ.fst Circ.id)) fun _ _ => rfl
  have cost : t.w*2^t.k ≤ t.unit :=
    calc _ ≤ t.w*Fintype.card G := Nat.mul_le_mul_left _ (two_pow_le_card injective)
      _ ≤ t.unit := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans few
  have piece : IsInvariantSum (A.prod (common G (Word (2*t.w)))) (2*t.w) t.k (t.size + 6*t.unit)
      fun p => F p.1 / 2^num p.2 :=
    ⟨β,_,_,injective,by linarith [Nat.le_mul_of_pos_left (2^t.k) t.w_pos],sameScale.mul count,
      fun p => by simp [B,mul_div_assoc]⟩
  exact (Splits.single piece fun _ _ => .of_eq rfl).mono (m' := 6) (ε' := 2^(6*t.unit) / 2^t.accuracy)
    (fun _ h => h) (by omega) (by positivity)

end Easy
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset
variable {a b c : ℕ}

theorem two_pow_div_le (h : a ≤ b + c) : 2^a / 2^b ≤ 2^c :=
  Nat.div_le_of_le_mul (pow_add 2 b c ▸ two_pow_le h)

theorem smaller_error (h : b ≤ a) : (1 : ℝ) / 2^a ≤ 1 / 2^b :=
  one_div_pow_le_one_div_pow_of_le (by norm_num) h

theorem magnified_error (h : c + b ≤ a) : (2 : ℝ)^c / 2^a ≤ 1 / 2^b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem error_of_sum {γ : Type} [Strings γ] {_ : Fintype γ} {x y : γ → ℝ} (close : ∀ i,|x i - y i| ≤ 1 / 2^a)
    (room : len γ + b ≤ a) : |∑ i,x i - ∑ i,y i| ≤ 1 / 2^b := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => close i).trans ?_)
  rw [sum_const,card_univ,card_strings,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
  exact magnified_error room

theorem HasHeight.error_of_mul {factor x y : ℝ} (height : HasHeight c factor) (close : |x - y| ≤ 1 / 2^a)
    (room : c + b ≤ a) : |factor*x - factor*y| ≤ 1 / 2^b := by
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul height.2 close (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_one_div]
  exact magnified_error room

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

structure Network (G Δ : Type) : Type 1 where

  Node : Type

  Wire : Type
  [finiteNode : Fintype Node] [finiteWire : Fintype Wire] [decNode : DecidableEq Node] [decWire : DecidableEq Wire]

  node : Wire × Bool → Node

  offset : Wire × Bool → G

  load : Wire → Δ → ℕ

  tensor : Node → Δ → (Wire × Bool → ℕ) → ℝ

  tensor_local : ∀ u δ z z',(∀ i,node i = u → z i = z' i) → tensor u δ z = tensor u δ z'

instance {G Δ : Type} (N : Network G Δ) : Fintype N.Wire := N.finiteWire
instance {G Δ : Type} (N : Network G Δ) : DecidableEq N.Wire := N.decWire
instance {G Δ : Type} (N : Network G Δ) : Fintype N.Node := N.finiteNode
instance {G Δ : Type} (N : Network G Δ) : DecidableEq N.Node := N.decNode

variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

namespace Network
variable (N : Network G Δ) (A : Translations G Δ)

def assignments (δ : Δ) : Finset (N.Wire × G → ℕ) := Fintype.piFinset fun e => range (2^N.load e.1 (A.act e.2 δ))

def contraction (δ : Δ) : ℝ :=
  ∑ z ∈ N.assignments A δ,∏ a,∏ u,N.tensor u (A.act a δ) fun i => z (i.1,a + N.offset i)

def term (δ : Δ) (Z : N.Wire × Bool → G → ℕ) : ℝ := ∏ a,∏ u,N.tensor u (A.act a δ) fun i => Z i (a + N.offset i)

def ends (u : N.Node) : Finset (N.Wire × Bool) := univ.filter fun i => N.node i = u

def DegreeAtMost (D : ℕ) : Prop := ∀ u,(N.ends u).card ≤ D

def IsStatic (l : ℕ) : Prop := ∀ e δ,N.load e δ = l

abbrev loadAtEnd (i : N.Wire × Bool) (δ : Δ) : ℕ := N.load i.1 (A.act (N.offset i) δ)

def totalLoad (δ : Δ) : ℕ := ∑ a,∑ e,N.load e (A.act a δ)

def energy (δ : Δ) : ℕ := ∑ a,∑ e,N.load e (A.act a δ)^2

theorem totalLoad_sq_le (δ : Δ) : N.totalLoad A δ^2 ≤ Fintype.card N.Wire*Fintype.card G*N.energy A δ := by
  have schwarz := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : G × N.Wire => N.load x.2 (A.act x.1 δ))
  rwa [Fintype.sum_prod_type,Fintype.sum_prod_type,card_univ,Fintype.card_prod,Nat.mul_comm (Fintype.card G)]
    at schwarz

structure Tame (l r c : ℕ) : Prop where
  degree : N.DegreeAtMost c
  load_le : ∀ e δ,N.load e δ ≤ c*l
  load_reads : ∀ e,Reads c (N.load e)
  tensor_reads : ∀ u,Reads (c*r) (N.tensor u)
  height : ∀ u δ z,HasHeight (c*l^2) (N.tensor u δ z)

variable {N} {l r c c' D D' : ℕ}

@[simp] theorem mem_ends {u : N.Node} {i : N.Wire × Bool} : i ∈ N.ends u ↔ N.node i = u := by simp [ends]

theorem DegreeAtMost.mono (h : N.DegreeAtMost D) (le : D ≤ D') : N.DegreeAtMost D' := fun u => (h u).trans le

theorem DegreeAtMost.card_wire (h : N.DegreeAtMost D) : 2*Fintype.card N.Wire ≤ Fintype.card N.Node*D :=
  calc 2*Fintype.card N.Wire = (univ : Finset (N.Wire × Bool)).card := by simp [Nat.mul_comm 2]
    _ = ∑ u,(N.ends u).card := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ Fintype.card N.Node*D := sum_le_card_nsmul _ _ _ fun u _ => h u

theorem DegreeAtMost.card_at_node (h : N.DegreeAtMost D) {X : Type} [Fintype X] {place : X → N.Wire × Bool}
    (injective : Function.Injective place) (u : N.Node) : (univ.filter fun x => N.node (place x) = u).card ≤ D :=
  (card_le_card_of_injOn place (fun _ here => mem_ends.2 (mem_filter.1 here).2) injective.injOn).trans (h u)

theorem Tame.mono (h : N.Tame l r c) (le : c ≤ c') : N.Tame l r c' where
  degree := h.degree.mono le
  load_le e δ := (h.load_le e δ).trans (by gcongr)
  load_reads e := (h.load_reads e).mono le
  tensor_reads u := (h.tensor_reads u).mono (by gcongr)
  height u δ z := (h.height u δ z).mono (by gcongr)

theorem Tame.reads_nearby (h : N.Tame l r c) (r_pos : 0 < r) (u : N.Node) {β : Type} {f : Δ → β}
    (determined : ∀ δ δ',N.tensor u δ = N.tensor u δ' →
      (∀ i,N.node i = u → N.loadAtEnd A i δ = N.loadAtEnd A i δ') → f δ = f δ') :
    Reads ((c + c*c)*r) f := by
  have loads : Reads ((N.ends u).card*c) fun δ (i : N.ends u) => N.loadAtEnd A i δ :=
    .of_family (N.ends u) (fun i => (h.load_reads i.1).comp (A.wiring (N.offset i)))
      fun δ δ' same => funext fun i => same i.1 i.2
  have few : c*r + (N.ends u).card*c ≤ (c + c*c)*r := by
    linarith [Nat.mul_le_mul_right c (h.degree u),Nat.le_mul_of_pos_right (c*c) r_pos]
  refine (((h.tensor_reads u).pair loads).mono few).determines fun δ δ' same => ?_
  obtain ⟨sameTensor,sameLoads⟩ := Prod.mk.inj same
  exact determined δ δ' sameTensor fun i here => congrFun sameLoads ⟨i,mem_ends.2 here⟩

structure Ports (N : Network G Δ) (Port : Type) where
  port : N.Wire × Bool → Port
  distinct : ∀ i i',N.node i = N.node i' → port i = port i' → i = i'

theorem DegreeAtMost.nonempty_ports (Port : Type) [Fintype Port] [Nonempty Port]
    (h : N.DegreeAtMost (Fintype.card Port)) : Nonempty (N.Ports Port) := by
  have atOneNode (u : N.Node) : ∃ port : N.Wire × Bool → Port,Set.InjOn port (N.ends u) := by
    obtain ⟨name⟩ : Nonempty (N.ends u ↪ Port) :=
      Function.Embedding.nonempty_of_card_le ((Fintype.card_coe _).trans_le (h u))
    exact Set.exists_injOn_iff_injective.2 ⟨name,name.injective⟩
  choose port distinct using atOneNode
  refine ⟨fun i => port (N.node i) i,fun i i' sameNode same => ?_⟩
  rw [sameNode] at same
  exact distinct (N.node i') (mem_ends.2 sameNode) (mem_ends.2 rfl) same

end Network

section
variable {B : Type} [Fintype B]

variable (B) in

def wireBits (z : ℕ) : B → F2 := recode _ (bin (Fintype.card B) z)

def wireNumber (y : B → F2) : ℕ := num (recode (Word (Fintype.card B)) y)

@[simp] theorem wireBits_wireNumber (y : B → F2) : wireBits B (wireNumber y) = y := by
  rw [wireBits,wireNumber,Complexity.bin_num,recode_recode (by simp)]

theorem wireNumber_lt (y : B → F2) : wireNumber y < 2^Fintype.card B := num_lt _

theorem wireNumber_wireBits {z : ℕ} (fits : z < 2^Fintype.card B) : wireNumber (wireBits B z) = z := by
  rw [wireBits,wireNumber,recode_recode (by simp),num_bin fits]

end

theorem Network.contraction_static (N : Network G Δ) (A : Translations G Δ) (B : Type) [Fintype B] [DecidableEq B]
    (static : N.IsStatic (Fintype.card B)) (δ : Δ) :
    N.contraction A δ =
      ∑ Z : N.Wire × G → B → F2,∏ a,∏ u,N.tensor u (A.act a δ) fun i => wireNumber (Z (i.1,a + N.offset i)) := by
  have member (z : N.Wire × G → ℕ) : z ∈ N.assignments A δ ↔ ∀ e,z e < 2^Fintype.card B := by
    simp only [assignments,Fintype.mem_piFinset,mem_range,static _ _]
  symm
  refine sum_nbij' (fun Z e => wireNumber (Z e)) (fun z e => wireBits B (z e))
    (fun Z _ => (member _).2 fun e => wireNumber_lt _) (fun _ _ => mem_univ _) (fun Z _ => by simp) (fun z fits => ?_)
    fun _ _ => rfl
  exact funext fun e => wireNumber_wireBits ((member z).1 fits e)

def IsBundledSum (A : Translations G Δ) (l n r : ℕ) (F : Δ → ℝ) : Prop :=
  ∃ (H J : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H) (_ : Fintype J) (_ : DecidableEq J)
    (Φ : (H × G → J → F2) → ℝ) (table : J → Δ → (H → F2) → ℝ),
    Fintype.card H = l ∧ Fintype.card J ≤ n ∧ IsArrayCount (arrays _ _) Φ n ∧
    (∀ j,Reads r (table j)) ∧ (∀ j δ y,HasHeight 0 (table j δ y)) ∧
    ∀ δ,F δ = ∑ Y,Φ Y*∏ a,∏ j,table j (A.act a δ) fun f => Y (f,a) j

theorem IsBundledSum.mono {A : Translations G Δ} {l n n' r r' : ℕ} {F : Δ → ℝ} (h : IsBundledSum A l n r F)
    (hn : n ≤ n') (hr : r ≤ r') : IsBundledSum A l n' r' F := by
  obtain ⟨H,J,_,_,_,_,_,Φ,table,thickness,few,count,reads,rest⟩ := h
  exact ⟨H,J,_,_,_,_,_,Φ,table,thickness,few.trans hn,count.mono hn,fun j => (reads j).mono hr,rest⟩

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

theorem Budget.Allows.fewer {t : Budget} {k k' : ℕ} (h : t.Allows (Word k)) (le : k' ≤ k := by omega) :
    t.Allows (Word k') := by
  simp only [Budget.Allows,card_word] at h ⊢
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (two_pow_le le)) (two_pow_le le)).trans h

structure Budget.Affords (t : Budget) (dim nodes : ℕ) : Prop where
  sites : t.Allows (Word dim)
  nodes : nodes*2^dim ≤ t.unit

structure Frame where
  budget : Budget
  (h r : ℕ)
  r_pos : 0 < r
  counters : budget.unit*2^(3*h) ≤ 2^budget.w

def Budget.BundlesAreEasy (t : Budget) (dim bundles thickness reads cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (F : Δ → ℝ),
    IsBundledSum A thickness bundles reads F → Easy t A cost (fun _ => True) F

def Frame.StaticAreEasy (f : Frame) (dim nodes degree load tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    Fintype.card N.Node ≤ nodes → N.DegreeAtMost degree → N.IsStatic load → N.Tame (2^f.h) f.r tame →
    Easy f.budget A cost (fun _ => True) (N.contraction A)

def Frame.LightAreEasy (f : Frame) (dim nodes degree load total tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    Fintype.card N.Node ≤ nodes → N.DegreeAtMost degree → (∀ e δ,N.load e δ ≤ load) → N.Tame (2^f.h) f.r tame →
    Easy f.budget A cost (fun δ => N.totalLoad A δ ≤ total) (N.contraction A)

def BundlesAreNetworks : Prop :=
  ∀ (f : Frame) (k n g : ℕ),0 < n →
    f.StaticAreEasy (dim := k) (nodes := 8*n) (degree := 128) (load := 2^f.h) (tame := 128) (cost := g) →
    f.budget.BundlesAreEasy (dim := k) (bundles := n) (thickness := 2^f.h) (reads := f.r) (cost := g)

def CrossingsSaveBits : Prop :=
  ∃ M,∀ s > 0,∃ a c d,d ≤ 2^(M*s) ∧ ∀ (f : Frame) (k n g : ℕ),c ≤ f.h → f.budget.Affords (k + a) n →
    f.LightAreEasy (dim := k) (nodes := 2^(M*s)*(2^a*n) / 2^d) (degree := 2^d)
      (load := 2^(M*s)*2^f.h) (total := n*2^(k + a)*2^f.h / 2^s) (tame := c) (cost := g) →
    f.StaticAreEasy (dim := k + a) (nodes := n) (degree := 128) (load := 2^f.h) (tame := 128) (cost := c*(g + f.h))

def LoadsCanBeBalanced : Prop :=
  ∃ c₀,∀ i d v c,2^(c₀*(i + 1))*(d + 1) ≤ v → ∃ c',∀ (f : Frame) (k n y u g : ℕ),
    0 < u → u ≤ 2^f.h → 2^c₀*(2^d*y) ≤ 2^v*u → 4*2^k ≤ n → f.budget.Affords k n →
    f.StaticAreEasy (dim := k) (nodes := (i + 1)*n) (degree := 2^v) (load := u) (tame := c') (cost := g) →
    f.LightAreEasy (dim := k) (nodes := 2^i*n) (degree := 2^d) (load := y) (total := n*2^k*(2^d*y))
      (tame := c) (cost := g + c')

def DegreeCanBeRestored (v j : ℕ) : Prop :=
  ∃ c₀,∀ (f : Frame) (k m u c g : ℕ),c ≤ f.h → c₀ + u + k ≤ m → j + v + u ≤ 3*f.h →
    f.budget.Affords (k + v) (2^m) → f.budget.accuracy ≤ 2^(m + v + (v + u + k)) →
    f.budget.BundlesAreEasy (dim := k) (bundles := 2^(j + (m + v))) (thickness := 2^(v + u))
      (reads := c*f.r + 3*f.h) (cost := g) →
    f.StaticAreEasy (dim := k + v) (nodes := 2^m) (degree := 2^v) (load := 2^u) (tame := c)
      (cost := g + c₀*(f.h + 1))

variable {t : Budget} {f : Frame} {k k' m m' n n' l r r' D T T' c g g' : ℕ}

theorem Budget.Affords.fewer (h : t.Affords k (2^m)) (sites : k' ≤ k := by omega)
    (nodes : m' + k' ≤ m + k := by omega) : t.Affords k' (2^m') :=
  ⟨h.sites.fewer sites,le_trans (by (try simp only [← pow_add]; first | (with_reducible refine two_pow_div_le ?_) | refine two_pow_le ?_; omega)) h.nodes⟩

theorem Budget.BundlesAreEasy.mono (easy : t.BundlesAreEasy k n l r g) (bundles : n' ≤ n) (reads : r' ≤ r)
    (cost : g ≤ g') : t.BundlesAreEasy k n' l r' g' :=
  fun Δ _ A F bundled => (easy Δ A F (bundled.mono bundles reads)).mono cost

theorem Frame.StaticAreEasy.mono (easy : f.StaticAreEasy k n D l c g) (nodes : n' ≤ n) :
    f.StaticAreEasy k n' D l c g :=
  fun Δ _ A N few => easy Δ A N (few.trans nodes)

theorem Frame.LightAreEasy.mono (easy : f.LightAreEasy k n D l T c g) (nodes : n' ≤ n) (total : T' ≤ T)
    (cost : g ≤ g') : f.LightAreEasy k n' D l T' c g' :=
  fun Δ _ A N few degree loads tame =>
    (easy Δ A N (few.trans nodes) degree loads tame).weaken cost fun _ light => ⟨light.trans total,rfl⟩

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {t : Budget} {A : Translations G Δ}
  {g g' s n : ℕ} {P : Δ → Prop} {F : Δ → ℝ} {q : Δ → ℕ}

def counterTotal (Z : G → Word n) : Word n := bin n (∑ a,num (Z a))

theorem counterTotal_circ : HasCirc (counterTotal (G := G) (n := n)) (Fintype.card G*(5*n)) :=
  (Circ.bin_sum (s := 0) fun a _ => by (refine HasCirc.mono (Circ.bin_num ((Circ.entry Circ.id a))) ?_; exact le_rfl)).mono (le_of_eq (by (try simp only [Finset.card_univ,Nat.zero_add])))

theorem counterTotal_shift (Z : G → Word n) (b : G) : (counterTotal fun a => Z (a + b)) = counterTotal Z :=
  congrArg (bin n) (Equiv.sum_comp (Equiv.addRight b) fun a => num (Z a))

theorem num_counterTotal {q : G → ℕ} (fits : ∑ a,q a < 2^n) :
    num (counterTotal fun a => bin n (q a)) = ∑ a,q a := by
  have each (a : G) : num (bin n (q a)) = q a :=
    num_bin ((single_le_sum (f := q) (by simp) (mem_univ a)).trans_lt fits)
  simp only [counterTotal,each,num_bin fits]

theorem IsArrayCount.test_total (A : Translations G Δ) {R : ℕ → Prop} {u : ℕ}
    (circuit : HasCirc (fun δ => bin n (q δ)) s) (fits : ∀ δ,∑ a,q (A.act a δ) < 2^n)
    (hR : HasCirc (fun x : Word n => R (num x)) u) :
    IsArrayCount A (fun δ => (ind (R (∑ a,q (A.act a δ))))) (u + Fintype.card G*(5*n) + s + 3*n + 2) := by
  have given := IsArrayCount.test (A.withArray (Word n)) (hR.comp (counterTotal_circ.comp (Circ.snd Circ.id)))
  refine ((given.subst circuit).congr fun δ => ?_).mono (by (try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.add_zero,Nat.mul_one]); omega)
  simp only [prod_act,arrays_act,counterTotal_shift fun a => bin n (q (A.act a δ)),num_counterTotal (fits δ),
    forall_const]

namespace Easy

theorem counter_costs (few : t.Allows G) : Fintype.card G ≤ t.w*Fintype.card G ∧ t.w*Fintype.card G ≤ t.unit ∧
    t.w*Fintype.card G*Fintype.card G ≤ t.unit :=
  ⟨Nat.le_mul_of_pos_left _ t.w_pos,(Nat.le_mul_of_pos_right _ Fintype.card_pos).trans few,few⟩

theorem cases (few : t.Allows G) (circuit : HasCirc (fun δ => bin (2*t.w) (q δ)) s)
    (cost : s*Fintype.card G ≤ g'*t.unit) (fits : ∀ δ,∑ a,q (A.act a δ) < 2^(2*t.w)) (θ : ℕ)
    (below : Easy t A g (fun δ => P δ ∧ ∑ a,q (A.act a δ) ≤ θ) F)
    (above : Easy t A g (fun δ => P δ ∧ θ < ∑ a,q (A.act a δ)) F) : Easy t A (2*g + 2*g' + 81) P F := by
  obtain ⟨_,_,_⟩ := counter_costs few

  have side (R : ℕ → Prop) (hR : HasCirc (fun x : Word (2*t.w) => R (num x)) (12*t.w + 1))
      (h : Easy t A g (fun δ => P δ ∧ R (∑ a,q (A.act a δ))) F) :
      Easy t A (g + (g' + 40)) P fun δ => (ind (R (∑ a,q (A.act a δ))))*F δ :=
    (h.mul (.test_total A circuit fits hR) (g' := g' + 40) (by linarith)).weaken le_rfl fun δ hδ =>
      ⟨fun holds => ⟨hδ,by simpa using holds⟩,rfl⟩
  have first := side (· ≤ θ) (by (refine HasCirc.mono (Circ.num_le_const Circ.id) ?_; ((try simp only [Nat.add_zero]) <;> try omega))) below
  have second := side (¬· ≤ θ) (by (refine HasCirc.mono (Circ.not ((Circ.num_le_const Circ.id))) ?_; ((try simp only [Nat.add_zero]) <;> try omega))) (by simpa using above)
  refine (first.add second).weaken (by omega) fun δ hδ => ⟨hδ,?_⟩
  simp only [← add_mul,ind_add_ind_not,one_mul]

theorem nearModOne_lower_scale (z : ℤ) (e τ : ℕ) : NearModOne 0 (2^e*z / 2^τ) (z / 2^(τ - e)) := by
  rcases Nat.le_total e τ with le | le <;> obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  · exact .of_eq (by rw [Nat.add_sub_cancel_left,pow_add]; field_simp)
  · convert NearModOne.intCast (2^d*z) z using 1
    · push_cast
      field
    · simp

theorem mul_two_pow (few : t.Allows G) (circuit : HasCirc (fun δ => bin (2*t.w) (q δ)) s)
    (cost : s*Fintype.card G ≤ g'*t.unit) (fits : ∀ δ,∑ a,q (A.act a δ) < 2^(2*t.w))
    (integer : ∀ δ,∃ z : ℤ,F δ = z) (h : Easy t A g P F) :
    Easy t A (g + g' + 60) P fun δ => 2^(∑ a,q (A.act a δ))*F δ := by
  obtain ⟨_,_,_⟩ := counter_costs few

  have subtract : HasCirc (fun p : (Δ × (G → Word (2*t.w))) × Word (2*t.w) =>
      (p.1.1,bin (2*t.w) (num p.2 - num (counterTotal p.1.2)))) (Fintype.card G*(5*(2*t.w)) + 40*t.w) := by
    have base := Circ.id (α := (Δ × (G → Word (2*t.w))) × Word (2*t.w))
    have first := Circ.fst base
    have rhs := (counterTotal_circ (G := G) (n := 2*t.w)).comp (Circ.snd first)
    have diff := (Circ.subtractor (2*t.w)).comp ((Circ.snd base).prodMk rhs)
    exact ((Circ.fst first).prodMk diff).mono (by omega)
  have given : Easy t (A.withArray (Word (2*t.w))) (g + 50) (fun p => P p.1)
      fun p => 2^num (counterTotal p.2)*F p.1 := by
    refine h.transform _ subtract (by linarith) (fun b p => ?_) fun p hp room => ?_
    · simp only [prod_act,arrays_act,counterTotal_shift p.1.2]
    obtain ⟨z,value⟩ := integer p.1.1
    rw [Nat.add_mul] at room
    simp only [num_bin (by omega : num p.2 - num (counterTotal p.1.2) < 2^(2*t.w)),value]
    exact ⟨⟨hp,by omega⟩,nearModOne_lower_scale ..⟩

  have checked := given.mul (IsArrayCount.check A circuit) (g' := g' + 8) (by (try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.mul_one]); linarith)
  refine (checked.sum (g' := 2) (by (try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.mul_one]); linarith)).weaken (by omega) fun δ hδ => ⟨fun _ _ => hδ,?_⟩
  simp only [sum_ind_eq,num_counterTotal (fits δ)]

end Easy
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {β : Type} [Bits β]

def ProductWithin (G J : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] (I : β → ℝ) (s : ℕ) (ε : ℝ) :
    Prop :=
  ∃ Φ,IsArraySum (arrays G (J → β)) Φ s ∧ ∀ D,|Φ D - ∏ a,∏ j,I (D a j)| ≤ ε

def HasOverheadInBulk (I : β → ℝ) (data κ : ℕ) : Prop :=
  ∃ c,∀ (G J : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] (n : ℕ),
    Fintype.card J ≤ n → 2^c*Fintype.card G ≤ n →
    ProductWithin G J I (κ*(data*n)) (1 / 2^(data*n*Fintype.card G))

structure StepsTo (p C E j : ℕ) : Prop where
  low : 2^(C*j) ≤ p
  high : p < 2^(C*(j + 1))
  many : E < j
  slack : E*j ≤ 2^j

end Superlinear
end

noncomputable section
namespace Superlinear
open Filter

structure Budget.Fits (t : Budget) (c k m h : ℕ) : Prop where

  thick : c ≤ h

  many : k + h + c ≤ m

  affords : t.Affords k (2^(m + c))

  counters : t.unit*2^(3*h) ≤ 2^t.w

  accuracy : t.accuracy ≤ 2^(m + k + h - c)

structure Stage (a b c : ℕ) : Prop where
  thickening_lt : b < c
  halves : ∀ {t : Budget} {k m m' h r g : ℕ},t.Fits c (k + a) m h → h ≤ r → h ≤ g →
    k + m' + (h + b) + 1 = k + a + m + h →
    t.BundlesAreEasy (dim := k) (bundles := 2^m') (thickness := 2^(h + b)) (reads := c*r) (cost := g) →
    t.BundlesAreEasy (dim := k + a) (bundles := 2^m) (thickness := 2^h) (reads := r) (cost := c*g)

end Superlinear
end
noncomputable section
section
structure Law (α : Type*) where
  ex : (α → ℝ) → ℝ
  isAverage : ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → α),
    (∀ i,0 ≤ p i) ∧ ∑ i,p i = 1 ∧ ∀ φ,ex φ = ∑ i,p i*φ (x i)
variable {α β γ ι : Type*}
namespace Law
open Classical in
def pr (μ : Law α) (E : α → Prop) : ℝ := μ.ex fun a => if E a then 1 else 0
def mass (μ : Law α) (a : α) : ℝ := μ.pr (· = a)
theorem finite_support (μ : Law α) : {a | μ.mass a ≠ 0}.Finite := by
  obtain ⟨ι,_,p,x,-,-,h⟩ := μ.isAverage
  refine (Set.finite_range x).subset fun a ha => ?_
  by_contra hx
  exact ha ((h _).trans (Finset.sum_eq_zero fun i _ => by rw [if_neg fun e => hx ⟨i,e⟩,mul_zero]))
def support (μ : Law α) : Finset α := μ.finite_support.toFinset
theorem ex_eq_sum_support (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a ∈ μ.support,μ.mass a*φ a := by
  classical
  obtain ⟨ι,_,p,x,-,-,h⟩ := μ.isAverage
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image x)) fun a _ ha => by
    rw [show μ.mass a = 0 by simpa [support] using ha,zero_mul]]
  simp only [mass,pr,h,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
theorem mass_nonneg (μ : Law α) (a : α) : 0 ≤ μ.mass a := by
  obtain ⟨ι,_,p,x,hp,-,h⟩ := μ.isAverage
  exact (h _).ge.trans' (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num))
theorem sum_support_mass (μ : Law α) : ∑ a ∈ μ.support,μ.mass a = 1 := by
  obtain ⟨ι,_,p,x,-,hp,h⟩ := μ.isAverage
  simpa [h,hp] using (μ.ex_eq_sum_support fun _ => 1).symm
def variance (μ : Law α) (X : α → ℝ) : ℝ := μ.ex fun a => (X a - μ.ex X)^2
def ofFinset (s : Finset α) (p : α → ℝ) (nonneg : ∀ a ∈ s,0 ≤ p a) (total : ∑ a ∈ s,p a = 1) : Law α where
  ex φ := ∑ a ∈ s,p a*φ a
  isAverage :=
    have sum (f : α → ℝ) : ∑ a ∈ s,f a = ∑ i,f (s.equivFin.symm i) :=
      (Finset.sum_coe_sort s f).symm.trans (Equiv.sum_comp s.equivFin.symm fun a => f a).symm
    ⟨Fin s.card,inferInstance,fun i => p (s.equivFin.symm i),fun i => s.equivFin.symm i,
      fun i => nonneg _ (s.equivFin.symm i).2,(sum p).symm.trans total,fun _ => sum _⟩
protected def pure (a : α) : Law α where
  ex φ := φ a
  isAverage := ⟨Unit,inferInstance,fun _ => 1,fun _ => a,by simp⟩
protected def bind (μ : Law α) (f : α → Law β) : Law β where
  ex φ := μ.ex fun a => (f a).ex φ
  isAverage := by
    obtain ⟨ι,_,p,x,p0,p1,hp⟩ := μ.isAverage
    choose κ fin q y q0 q1 hq using fun i => (f (x i)).isAverage
    refine ⟨Σ i,κ i,inferInstance,fun k => p k.1*q k.1 k.2,fun k => y k.1 k.2,
      fun k => mul_nonneg (p0 _) (q0 _ _),?_,fun φ => ?_⟩
    · simp only [Fintype.sum_sigma,← Finset.mul_sum,q1,mul_one,p1]
    · simp only [Fintype.sum_sigma,hp,hq,Finset.mul_sum,mul_assoc]
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun a => Law.pure (f a)
instance : Monad Law where
  pure := Law.pure
  bind := Law.bind
def prod (μ : Law α) (ν : Law β) : Law (α × β) := μ.bind fun a => ν.map fun b => (a,b)
open Classical in
def piRaw [Finite ι] {α : ι → Type*} (μ : ∀ i,Law (α i)) : Law (∀ i,α i) :=
  letI := Fintype.ofFinite ι
  ofFinset (Fintype.piFinset fun i => (μ i).support) (fun x => ∏ i,(μ i).mass (x i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => mass_nonneg _ _)
    (by rw [← Finset.prod_univ_sum]; exact Finset.prod_eq_one fun i _ => sum_support_mass _)
theorem prodLawExists [Finite ι] {α : ι → Type*} (μ : ∀ i,Law (α i)) :
    ∃ ν : Law (∀ i,α i),ν = piRaw μ := ⟨_,rfl⟩
def pi [Finite ι] {α : ι → Type*} (μ : ∀ i,Law (α i)) : Law (∀ i,α i) :=
  (prodLawExists μ).choose
theorem pi_spec [Finite ι] {α : ι → Type*} (μ : ∀ i,Law (α i)) : pi μ = piRaw μ :=
  (prodLawExists μ).choose_spec
abbrev iid (μ : Law α) (ι : Type*) [Finite ι] : Law (ι → α) := pi fun _ => μ
end Law
def unifOn (s : Finset α) (h : s.Nonempty) : Law α :=
  .ofFinset s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [h.ne_empty])
def unif (Ω : Type*) [Finite Ω] [Nonempty Ω] : Law Ω :=
  letI := Fintype.ofFinite Ω
  unifOn Finset.univ Finset.univ_nonempty
def law {Ω : Type*} [Finite Ω] [Nonempty Ω] (X : Ω → α) : Law α := (unif Ω).map X
end

section
namespace Law
variable {α β γ ι : Type*}
theorem ext' {μ ν : Law α} (h : ∀ φ,μ.ex φ = ν.ex φ) : μ = ν := by
  obtain ⟨μ,_⟩ := μ
  obtain ⟨ν,_⟩ := ν
  obtain rfl : μ = ν := funext h
  rfl
theorem ex_congr (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a,φ a = ψ a) : μ.ex φ = μ.ex ψ := congrArg μ.ex (funext h)
@[simp] theorem ex_const (μ : Law α) (c : ℝ) : (μ.ex fun _ => c) = c := by
  rw [ex_eq_sum_support,← Finset.sum_mul,sum_support_mass,one_mul]
theorem ex_add (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a + ψ a) = μ.ex φ + μ.ex ψ := by
  simp only [ex_eq_sum_support,mul_add,Finset.sum_add_distrib]
theorem ex_const_mul (μ : Law α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => c*φ a) = c*μ.ex φ := by
  simp only [ex_eq_sum_support,Finset.mul_sum,mul_left_comm c]
theorem ex_mul_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a*c) = μ.ex φ*c := by
  simp only [ex_eq_sum_support,Finset.sum_mul,mul_assoc]
theorem ex_sum (μ : Law α) (s : Finset ι) (φ : ι → α → ℝ) :
    (μ.ex fun a => ∑ i ∈ s,φ i a) = ∑ i ∈ s,μ.ex (φ i) := by
  simp only [ex_eq_sum_support,Finset.mul_sum]
  exact Finset.sum_comm
theorem pr_eq (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = μ.ex fun a => if E a then 1 else 0 :=
  μ.ex_congr fun a => by split_ifs <;> rfl
theorem mem_support {μ : Law α} {a : α} : a ∈ μ.support ↔ μ.mass a ≠ 0 := by simp [support]
theorem mem_support_iff_pos {μ : Law α} {a : α} : a ∈ μ.support ↔ 0 < μ.mass a :=
  mem_support.trans ⟨fun h => lt_of_le_of_ne (μ.mass_nonneg a) h.symm,fun h => h.ne'⟩
theorem mass_pos {μ : Law α} {a : α} (h : a ∈ μ.support) : 0 < μ.mass a := mem_support_iff_pos.1 h
theorem mass_eq_zero {μ : Law α} {a : α} (h : a ∉ μ.support) : μ.mass a = 0 := not_not.1 (mt mem_support.2 h)
theorem support_nonempty (μ : Law α) : μ.support.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun h => by simpa [h] using μ.sum_support_mass
protected theorem nonempty (μ : Law α) : Nonempty α := ⟨μ.support_nonempty.choose⟩
theorem ex_eq_sum_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) (φ : α → ℝ) :
    μ.ex φ = ∑ a ∈ s,μ.mass a*φ a :=
  (μ.ex_eq_sum_support φ).trans (Finset.sum_subset h fun a _ ha => by rw [mass_eq_zero ha,zero_mul])
theorem ext_mass {μ ν : Law α} (h : ∀ a,μ.mass a = ν.mass a) : μ = ν := by
  have : μ.support = ν.support := Finset.ext fun a => by rw [mem_support,mem_support,h]
  exact ext' fun φ => by simp only [ex_eq_sum_support,this,h]
instance [Subsingleton α] : Subsingleton (Law α) := ⟨fun μ ν => ext' fun φ => by
  obtain ⟨a⟩ := μ.nonempty
  rw [show φ = fun _ => φ a from funext fun _ => congrArg φ (Subsingleton.elim _ _),μ.ex_const,ν.ex_const]⟩
instance [Nonempty α] : Nonempty (Law α) := ‹Nonempty α›.map Law.pure
theorem ex_ofFinset (s : Finset α) (p : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (ofFinset s p h0 h1).ex φ = ∑ a ∈ s,p a*φ a := rfl
theorem mass_ofFinset [DecidableEq α] (s : Finset α) (p : α → ℝ) (h0 h1) (a : α) :
    (ofFinset s p h0 h1).mass a = if a ∈ s then p a else 0 := by
  rw [mass,pr_eq,ex_ofFinset]
  simp
def ofMass [Fintype α] (p : α → ℝ) (nonneg : ∀ a,0 ≤ p a) (total : ∑ a,p a = 1) : Law α :=
  ofFinset Finset.univ p (fun a _ => nonneg a) total
theorem ex_mono_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support,φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a)
theorem ex_mono (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a,φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ :=
  μ.ex_mono_support fun a _ => h a
@[simp] theorem pr_map (μ : Law α) (f : α → β) (E : β → Prop) : (μ.map f).pr E = μ.pr fun a => E (f a) := rfl
theorem mass_map_of_injective (μ : Law α) {f : α → β} (h : Function.Injective f) (a : α) :
    (μ.map f).mass (f a) = μ.mass a := by simp only [mass,pr_map,h.eq_iff]
@[simp] theorem bind_const (μ : Law α) (ν : Law β) : (μ.bind fun _ => ν) = ν := ext' fun _ => μ.ex_const _
end Law
end

section
namespace Law
variable {α β ι : Type*}
theorem pr_congr (μ : Law α) {E F : α → Prop} (h : ∀ a,E a ↔ F a) : μ.pr E = μ.pr F :=
  congrArg μ.pr (funext fun a => propext (h a))
@[simp] theorem pr_true (μ : Law α) : (μ.pr fun _ => True) = 1 := by simp [pr]
@[simp] theorem pr_false (μ : Law α) : (μ.pr fun _ => False) = 0 := by simp [pr]
theorem pr_mono_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support,E a → F a) : μ.pr E ≤ μ.pr F :=
  μ.ex_mono_support fun a ha => by
    by_cases hE : E a
    · rw [if_pos hE,if_pos (h a ha hE)]
    · rw [if_neg hE]
      split_ifs <;> norm_num
theorem pr_mono (μ : Law α) {E E' : α → Prop} (h : ∀ a,E a → E' a) : μ.pr E ≤ μ.pr E' :=
  μ.pr_mono_support fun a _ => h a
theorem pr_nonneg (μ : Law α) (E : α → Prop) : 0 ≤ μ.pr E := μ.pr_false ▸ μ.pr_mono fun _ => False.elim
theorem mass_le_pr (μ : Law α) {E : α → Prop} {a : α} (h : E a) : μ.mass a ≤ μ.pr E := μ.pr_mono fun _ e => e ▸ h
theorem pr_and_add_pr_and_not (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∧ F a) + μ.pr fun a => E a ∧ ¬F a) = μ.pr E := by
  simp only [pr,← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h,h']
theorem pr_not (μ : Law α) (E : α → Prop) : (μ.pr fun a => ¬E a) = 1 - μ.pr E := by
  have h := μ.pr_and_add_pr_and_not (fun _ => True) E
  simp only [true_and,pr_true] at h
  exact eq_sub_of_add_eq' h
theorem pr_eq_zero_iff {μ : Law α} {E : α → Prop} : μ.pr E = 0 ↔ ∀ a ∈ μ.support,¬E a :=
  ⟨fun h _ ha hE => ((mass_pos ha).trans_le (μ.mass_le_pr hE)).ne' h,
    fun h => le_antisymm ((μ.pr_mono_support h).trans_eq μ.pr_false) (μ.pr_nonneg E)⟩
theorem pr_pos_iff {μ : Law α} {E : α → Prop} : 0 < μ.pr E ↔ ∃ a ∈ μ.support,E a := by
  refine ⟨fun h => ?_,fun ⟨a,ha,hE⟩ => (mass_pos ha).trans_le (μ.mass_le_pr hE)⟩
  by_contra none
  exact h.ne' (pr_eq_zero_iff.2 fun a ha hE => none ⟨a,ha,hE⟩)
theorem exists_not_of_pr_lt_one (μ : Law α) {E : α → Prop} (h : μ.pr E < 1) : ∃ a ∈ μ.support,¬E a :=
  pr_pos_iff.1 (μ.pr_not E ▸ sub_pos.2 h)
theorem ex_card_filter (μ : Law α) (s : Finset ι) (E : ι → α → Prop) [∀ i a,Decidable (E i a)] :
    (μ.ex fun a => ((s.filter fun i => E i a).card : ℝ)) = ∑ i ∈ s,μ.pr (E i) := by
  simp only [pr_eq,← ex_sum,Finset.sum_boole]
theorem pr_le_ex (μ : Law α) {E : α → Prop} {φ : α → ℝ} (h0 : ∀ a,0 ≤ φ a) (h1 : ∀ a,E a → 1 ≤ φ a) :
    μ.pr E ≤ μ.ex φ :=
  μ.ex_mono fun a => by split_ifs with h; exacts [h1 a h,h0 a]
theorem pr_exists_mem_le (μ : Law α) (s : Finset ι) (E : ι → α → Prop) :
    (μ.pr fun a => ∃ i ∈ s,E i a) ≤ ∑ i ∈ s,μ.pr (E i) := by
  classical
  rw [← ex_card_filter]
  exact μ.pr_le_ex (fun _ => Nat.cast_nonneg _) fun a ⟨i,hi,h⟩ =>
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i,Finset.mem_filter.2 ⟨hi,h⟩⟩)
theorem pr_exists_mem_le_card_mul (μ : Law α) (s : Finset ι) {E : ι → α → Prop} {p : ℝ} (h : ∀ i ∈ s,μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i ∈ s,E i a) ≤ s.card*p :=
  (μ.pr_exists_mem_le s E).trans ((Finset.sum_le_card_nsmul _ _ p h).trans_eq (nsmul_eq_mul _ _))
end Law
end

section
namespace Law
variable {α β γ δ ι κ : Type*}
theorem ex_prod (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a,b) := rfl
theorem ex_prod_mul (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    ((μ.prod ν).ex fun w => f w.1*g w.2) = μ.ex f*ν.ex g := by
  simp only [ex_prod,ex_const_mul,ex_mul_const]
theorem pr_prod_and (μ : Law α) (ν : Law β) (E : α → Prop) (F : β → Prop) :
    ((μ.prod ν).pr fun w => E w.1 ∧ F w.2) = μ.pr E*ν.pr F := by
  simp only [pr,← ex_prod_mul]
  exact ex_congr _ fun w => by by_cases h : E w.1 <;> by_cases h' : F w.2 <;> simp [h,h']
theorem mass_prod (μ : Law α) (ν : Law β) (w : α × β) : (μ.prod ν).mass w = μ.mass w.1*ν.mass w.2 :=
  (pr_congr _ fun _ => Prod.ext_iff).trans (μ.pr_prod_and ν (· = w.1) (· = w.2))
variable {A B : ι → Type*}
theorem mass_pi [Fintype ι] (μ : ∀ i,Law (A i)) (x : ∀ i,A i) : (pi μ).mass x = ∏ i,(μ i).mass (x i) := by
  classical
  have e : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [pi_spec,piRaw,mass_ofFinset,e]
  split_ifs with h
  · rfl
  · obtain ⟨i,hi⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 h)
    exact (Finset.prod_eq_zero (f := fun i => (μ i).mass (x i)) (Finset.mem_univ i) (mass_eq_zero hi)).symm
@[simp] theorem mem_support_pi [Finite ι] {μ : ∀ i,Law (A i)} {x : ∀ i,A i} :
    x ∈ (pi μ).support ↔ ∀ i,x i ∈ (μ i).support := by
  have := Fintype.ofFinite ι
  simp only [mem_support,mass_pi,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]
theorem ex_pi_prod [Fintype ι] (μ : ∀ i,Law (A i)) (φ : ∀ i,A i → ℝ) :
    ((pi μ).ex fun x => ∏ i,φ i (x i)) = ∏ i,(μ i).ex (φ i) := by
  classical
  rw [ex_eq_sum_of_subset _ (s := Fintype.piFinset fun i => (μ i).support)
    fun x hx => Fintype.mem_piFinset.2 (mem_support_pi.1 hx)]
  simp only [ex_eq_sum_support,Finset.prod_univ_sum,mass_pi,Finset.prod_mul_distrib]
theorem ex_pi_prod_finset [Finite ι] (μ : ∀ i,Law (A i)) (S : Finset ι) (φ : ∀ i,A i → ℝ) :
    ((pi μ).ex fun x => ∏ i ∈ S,φ i (x i)) = ∏ i ∈ S,(μ i).ex (φ i) := by
  classical
  have := Fintype.ofFinite ι
  have all (f : ι → ℝ) : ∏ i ∈ S,f i = ∏ i,if i ∈ S then f i else 1 := by simp
  simp only [all]
  rw [ex_pi_prod μ fun i a => if i ∈ S then φ i a else 1]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
theorem pr_pi_forall_mem [Finite ι] (μ : ∀ i,Law (A i)) (S : Finset ι) (E : ∀ i,A i → Prop) :
    ((pi μ).pr fun x => ∀ i ∈ S,E i (x i)) = ∏ i ∈ S,(μ i).pr (E i) := by
  classical
  simp only [pr_eq,← ex_pi_prod_finset,Finset.prod_boole]
theorem eq_map_of_mass_equiv (e : α ≃ β) {μ : Law α} {ν : Law β} (h : ∀ a,ν.mass (e a) = μ.mass a) : ν = μ.map e :=
  ext_mass fun b => by
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [mass_map_of_injective _ e.injective,h]
end Law
end

section
namespace Law
variable {α β ι : Type*} {μ : Law α} {E F : α → Prop}
def tilt (μ : Law α) (f : α → ℝ) (h0 : ∀ a,0 ≤ f a) (h1 : μ.ex f = 1) : Law α :=
  ofFinset μ.support (fun a => μ.mass a*f a) (fun a _ => mul_nonneg (μ.mass_nonneg a) (h0 a))
    ((μ.ex_eq_sum_support f).symm.trans h1)
end Law
end

section
variable {α β γ Ω Ω' Ξ ι : Type*}
theorem ex_unifOn (s : Finset α) (h : s.Nonempty) (φ : α → ℝ) : (unifOn s h).ex φ = (∑ a ∈ s,φ a) / s.card := by
  rw [unifOn,Law.ex_ofFinset,← Finset.mul_sum,inv_mul_eq_div]
theorem pr_unifOn (s : Finset α) (h : s.Nonempty) (E : α → Prop) [DecidablePred E] :
    (unifOn s h).pr E = (s.filter E).card / s.card := by rw [Law.pr_eq,ex_unifOn,Finset.sum_boole]
theorem mass_unifOn [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    (unifOn s h).mass a = if a ∈ s then 1 / (s.card : ℝ) else 0 := by rw [unifOn,Law.mass_ofFinset,one_div]
theorem unif_eq_unifOn (Ω : Type*) [Fintype Ω] [Nonempty Ω] : unif Ω = unifOn Finset.univ Finset.univ_nonempty := by
  rw [unif]
  exact congrArg (fun i : Fintype Ω => unifOn (@Finset.univ Ω i) (@Finset.univ_nonempty Ω i _))
    (Subsingleton.elim (Fintype.ofFinite Ω) _)
theorem pr_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    (unif Ω).pr E = (Finset.univ.filter E).card / Fintype.card Ω := by rw [unif_eq_unifOn,pr_unifOn,Finset.card_univ]
theorem pr_unif_mem [Fintype Ω] [Nonempty Ω] (s : Finset Ω) : (unif Ω).pr (· ∈ s) = s.card / Fintype.card Ω := by
  classical
  rw [pr_unif,show Finset.univ.filter (· ∈ s) = s by ext; simp]
theorem mass_unif [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).mass a = 1 / Fintype.card Ω := by
  classical
  rw [unif_eq_unifOn,mass_unifOn,if_pos (Finset.mem_univ a),Finset.card_univ]
theorem pr_unif_eq [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).pr (· = a) = 1 / Fintype.card Ω := mass_unif a
section Uniform
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
theorem mass_unif' (a : Ω) : (unif Ω).mass a = 1 / Nat.card Ω := by
  have := Fintype.ofFinite Ω
  rw [mass_unif,Nat.card_eq_fintype_card]
theorem law_congr {X Y : Ω → α} (h : ∀ ω,X ω = Y ω) : law X = law Y :=
  congrArg law (funext h)
theorem law_bijective {e : Ω → Ω'} (h : Function.Bijective e) : law e = unif Ω' := by
  refine (Law.eq_map_of_mass_equiv (Equiv.ofBijective e h) fun ω => ?_).symm
  rw [mass_unif',mass_unif',Nat.card_congr (Equiv.ofBijective e h)]
theorem law_equiv (e : Ω' ≃ Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) (law_bijective e.bijective)
theorem law_comp {e : Ω' → Ω} (h : law e = unif Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) h
theorem unif_prod_unif : (unif Ξ).prod (unif Ω) = unif (Ξ × Ω) :=
  Law.ext_mass fun w => by simp only [Law.mass_prod,mass_unif',Nat.card_prod,Nat.cast_mul,one_div,mul_inv]
theorem law_prod (X : Ξ × Ω → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ξ,ω) :=
  congrArg (·.map X) unif_prod_unif.symm
theorem law_prod' (X : Ω × Ξ → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ω,ξ) :=
  (law_equiv (Equiv.prodComm Ξ Ω) X).symm.trans (law_prod _)
theorem law_add_left [AddGroup Ω] (c : Ω) : (law fun ω : Ω => c + ω) = unif Ω :=
  law_bijective (Equiv.addLeft c).bijective
theorem law_add_right [AddGroup Ω] (c : Ω) : (law fun ω : Ω => ω + c) = unif Ω :=
  law_bijective (Equiv.addRight c).bijective
theorem law_of_surjective [AddGroup Ω] [AddGroup Ω'] (f : Ω →+ Ω') (h : Function.Surjective f) : law f = unif Ω' := by
  have shift : ∀ y,(law fun ω => f ω + y) = law f := fun y => by
    obtain ⟨c,rfl⟩ := h y
    exact (law_congr fun ω => (map_add f ω c).symm).trans (law_comp (law_add_right c) f)
  calc law f = (unif Ω').bind fun y => law fun ω => f ω + y := by simp only [shift,Law.bind_const]
    _ = law fun p : Ω × Ω' => f p.1 + p.2 := (law_prod' fun p : Ω × Ω' => f p.1 + p.2).symm
    _ = unif Ω' := by simp only [law_prod fun p : Ω × Ω' => f p.1 + p.2,law_add_left,Law.bind_const]
end Uniform
theorem unif_pi [Finite ι] (Ω : ι → Type*) [∀ i,Finite (Ω i)] [∀ i,Nonempty (Ω i)] :
    unif (∀ i,Ω i) = Law.pi fun i => unif (Ω i) := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Ω i)
  exact Law.ext_mass fun x => by
    simp only [Law.mass_pi,mass_unif,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one]
end
end

noncomputable section
open Matrix

variable {F m n : Type*} [Field F] [Fintype F]

theorem law_sum_smul {V : Type*} [AddCommGroup V] [Module F V] [Finite V] [Fintype n] {c : n → F} (hc : c ≠ 0) :
    (law fun B : n → V => ∑ q,c q • B q) = unif V := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hc
  refine law_of_surjective (AddMonoidHom.mk' (fun B : n → V => ∑ q,c q • B q) fun B B' => by
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]) fun z => ⟨Pi.single i ((c i)⁻¹ • z),?_⟩
  exact (Finset.sum_eq_single i (fun q _ h => by simp [h]) (by simp)).trans
    (by rw [Pi.single_eq_same,smul_smul,mul_inv_cancel₀ hi,one_smul])
end

noncomputable section
open Finset
open Real (exp)

namespace Nat

variable {j k m n : ℕ}

theorem pow_self_le_exp_mul_factorial (n : ℕ) : (n : ℝ)^n ≤ exp n*n ! :=
  (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp _ n.cast_nonneg n)

theorem div_exp_one_pow_le_factorial (n : ℕ) : (n / exp 1 : ℝ)^n ≤ n ! := by
  rw [_root_.div_pow,Real.exp_one_pow,div_le_iff₀' (Real.exp_pos _)]; exact pow_self_le_exp_mul_factorial n

theorem choose_le_exp_mul_div_pow (n k : ℕ) : (n.choose k : ℝ) ≤ (exp 1*n / k)^k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  calc (n.choose k : ℝ) ≤ n^k / k ! := choose_le_pow_div k n
    _ ≤ n^k / (k / exp 1)^k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (div_exp_one_pow_le_factorial k)
    _ = _ := by rw [← _root_.div_pow,div_div_eq_mul_div,mul_comm]

end Nat
end


-- 通用模拟。用置换网络将描述中的端口连到相应输入。
noncomputable section
namespace Complexity.Benes

open Function

theorem exists_coloring {X : Type} [Finite X] {u v : X → X} (uu : ∀ x,u (u x) = x) (vv : ∀ x,v (v x) = x)
    (hu : ∀ x,u x ≠ x) (hv : ∀ x,v x ≠ x) : ∃ c : X → Bool,∀ x,c (u x) ≠ c x ∧ c (v x) ≠ c x := by
  classical
  let g (x : X) := v (u x)
  have inj : Injective g := (LeftInverse.injective vv).comp (LeftInverse.injective uu)

  have apart (j : ℕ) : (∀ x,g^[j] x ≠ u x) ∧ ∀ x,g^[j + 1] x ≠ u x := by
    induction j with
    | zero => exact ⟨fun x => (hu x).symm,fun x => hv (u x)⟩
    | succ j ih =>
      refine ⟨ih.2,fun x h => ih.1 (g x) (inj ?_)⟩
      rw [iterate_succ_apply',iterate_succ_apply] at h
      exact h.trans (by simp only [g,uu,vv])
  let orbit (x : X) : Set X := Set.range fun j => g^[j] x
  have next (x) : orbit (g x) = orbit x := by
    obtain ⟨d,back⟩ : ∃ d,g^[d] (g x) = x := by
      obtain ⟨_ | d,pos,h⟩ := inj.mem_periodicPts x
      exacts [absurd pos (lt_irrefl 0),⟨d,h⟩]
    exact Set.ext fun y => ⟨fun ⟨j,h⟩ => ⟨j + 1,h⟩,fun ⟨j,h⟩ => ⟨j + d,by simpa only [iterate_add_apply,back] using h⟩⟩
  let name (x : X) := Finite.equivFin (Set X) (orbit x)
  have differ (x) : name x ≠ name (u x) := fun h => by
    obtain ⟨j,hj⟩ : u x ∈ orbit x := (Finite.equivFin _).injective h ▸ ⟨0,rfl⟩
    exact (apart j).1 x hj
  have same (x) : name (v x) = name (u x) := congrArg (Finite.equivFin (Set X)) (by simpa only [g,uu] using next (u x))
  have key (x) : decide (name (u x) < name x) ≠ decide (name x < name (u x)) := by
    rcases lt_or_gt_of_ne (differ x) with h | h <;> simp [h,h.le]
  refine ⟨fun x => decide (name x < name (u x)),fun x => ⟨?_,?_⟩⟩
  · simpa only [uu] using key x
  · dsimp only
    rw [← same (v x),vv,same]
    exact key x

variable {ι : Type} [Finite ι]

def Switches (i : ι) (σ : Equiv.Perm (ι → Bool)) : Prop := ∀ x,∀ j ≠ i,σ x j = x j

theorem exists_layers (σ : Equiv.Perm (ι → Bool)) (i : ι) :
    ∃ a b : Equiv.Perm (ι → Bool),Switches i a ∧ Switches i b ∧ ∀ x,b (σ x) i = a x i := by
  classical
  let u (x : ι → Bool) := update x i (!x i)
  have uu (x) : u (u x) = x := by simp [u]
  have hu (x) : u x ≠ x := fun h => by simpa [u] using congrFun h i
  have layer (c : (ι → Bool) → Bool) (hc : ∀ x,c (u x) ≠ c x) : ∃ a : Equiv.Perm (ι → Bool),Switches i a ∧ ∀ x,a x i = c x := by
    have inj : Injective fun x => update x i (c x) := fun x y h => by
      have rest (j) (hj : j ≠ i) : x j = y j := by simpa [hj] using congrFun h j
      have color : c x = c y := by simpa using congrFun h i
      by_cases bit : x i = y i
      · exact funext fun j => (eq_or_ne j i).elim (· ▸ bit) (rest j)
      · refine absurd ((congrArg c (funext fun j => ?_)).trans color.symm) (hc x)
        rcases eq_or_ne j i with rfl | hj
        · simpa [u] using Bool.not_eq.2 bit
        · simpa [u,hj] using rest j hj
    refine ⟨.ofBijective _ (Finite.injective_iff_bijective.1 inj),fun x j hj => update_of_ne hj _ _,fun x => ?_⟩
    change update x i (c x) i = c x
    simp
  obtain ⟨c,hc⟩ := exists_coloring (u := u) (v := fun x => σ.symm (u (σ x))) uu (by simp [uu]) hu
    fun x h => hu _ (σ.symm_apply_eq.1 h)
  obtain ⟨a,ha,ea⟩ := layer c fun x => (hc x).1
  obtain ⟨b,hb,eb⟩ := layer (fun y => c (σ.symm y)) fun y => by simpa using (hc (σ.symm y)).2
  exact ⟨a,b,ha,hb,fun x => by rw [ea,eb,σ.symm_apply_apply]⟩

theorem exists_factors (l : List ι) (i : ι) (σ : Equiv.Perm (ι → Bool)) (h : ∀ x,∀ j ≠ i,j ∉ l → σ x j = x j) :
    ∃ layers : List (Equiv.Perm (ι → Bool)),List.Forall₂ Switches (l ++ i :: l.reverse) layers ∧ layers.prod = σ := by
  induction l generalizing σ with
  | nil => exact ⟨[σ],.cons (fun x j hj => h x j hj List.not_mem_nil) .nil,by simp⟩
  | cons k l ih =>
    obtain ⟨a,b,ha,hb,keep⟩ := exists_layers σ k
    obtain ⟨middle,switches,prod⟩ := ih (b*σ*a⁻¹) <| a.surjective.forall.2 fun x j hj hl => by
      rw [show (b*σ*a⁻¹) (a x) = b (σ x) by simp]
      rcases eq_or_ne j k with rfl | ne
      · exact keep x
      · rw [hb _ j ne,ha _ j ne,h x j hj (by simp [ne,hl])]
    have rest := List.rel_append switches (.cons ha .nil)
    refine ⟨b⁻¹ :: (middle ++ [a]),.cons (fun x j hj => by simpa using (hb (b⁻¹ x) j hj).symm) (by simpa using rest),?_⟩
    simp [prod]

end Complexity.Benes
end

noncomputable section
namespace Superlinear.Universal
open Complexity Finset
variable {V B C Ω : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup Ω]

def route : {T : ℕ} → (direction : Fin T → V) → (control : V → Word T) → V → V
  | 0,_,_,q => q
  | _ + 1,direction,control,q =>
    route (fun i => direction i.succ) (fun q i => control q i.succ) (if control q 0 = 1 then q + direction 0 else q)

inductive Layers (view : V → C) : List V → (V → V) → Prop
  | nil : Layers view [] fun q => q
  | cons (δ : V) (control : C → F2) {ds : List V} {f : V → V} : Layers view ds f →
    Layers view (δ :: ds) fun q => f (if control (view q) = 1 then q + δ else q)

section
variable {view : V → C} {ds es : List V} {f g : V → V}

theorem Layers.exists_control (h : Layers view ds f) :
    ∃ control : C → Word ds.length,route ds.get (fun q => control (view q)) = f := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | @cons δ first ds f _ ih =>
    obtain ⟨rest,rfl⟩ := ih
    exact ⟨fun c => (Fin.cons (first c) (rest c) : Word (ds.length + 1)),rfl⟩

theorem Layers.congr (h : Layers view ds f) (eq : ∀ q,g q = f q) : Layers view ds g := (funext eq : g = f) ▸ h

theorem Layers.append (hf : Layers view ds f) (hg : Layers view es g) : Layers view (ds ++ es) fun q => g (f q) := by
  induction hf with
  | nil => exact hg
  | cons δ control _ ih => exact .cons δ control ih

end

variable [Bits V] [LinearBits V] [Bits B] [LinearBits B]

open Classical in

def unitAt (i : Idx V) : V := (bitsEquiv V).symm (Pi.single i 1)

theorem bit_add_unitAt [DecidableEq (Idx V)] (x : V) (i j : Idx V) :
    bit j (x + unitAt i) = bit j x + if j = i then 1 else 0 := by
  simp [LinearBits.bit_add,unitAt,bit_bitsEquiv_symm,Pi.single_apply]

def setBit (i : Idx V) (color : V → F2) (x : V) : V := if bit i x + color x = 1 then x + unitAt i else x

section
variable [DecidableEq (Idx V)]

theorem bit_setBit (i : Idx V) (color : V → F2) (x : V) (j : Idx V) :
    bit j (setBit i color x) = if j = i then color x else bit j x := by
  simp only [setBit,apply_ite (bit j),bit_add_unitAt]
  by_cases h : j = i
  · subst h
    simp only [ite_true]
    exact (by decide : ∀ a b : F2,(if a + b = 1 then a + 1 else a) = b) _ _
  · simp [h]

theorem setBit_involutive {i : Idx V} {color : V → F2} (proper : ∀ x,color (x + unitAt i) ≠ color x) :
    Function.Involutive (setBit i color) := fun x => by
  by_cases h : bit i x + color x = 1
  · have back : bit i (x + unitAt i) + color (x + unitAt i) = 1 := by
      rw [bit_add_unitAt,if_pos rfl]
      exact (by decide : ∀ a b b' : F2,a + b = 1 → b' ≠ b → a + 1 + b' = 1) _ _ _ h (proper x)
    simp only [setBit,if_pos h,if_pos back,LinearBits.add_add_cancel_right]
  · simp only [setBit,if_neg h]

theorem exists_outer_layers {π : Equiv.Perm V} {i : Idx V} {S : Finset (Idx V)}
    (keeps : ∀ j ∉ insert i S,∀ x,bit j (π x) = bit j x) :
    ∃ (before after : V → F2) (inner : Equiv.Perm V),(∀ j ∉ S,∀ x,bit j (inner x) = bit j x) ∧
      ∀ x,π x = setBit i after (inner (setBit i before x)) := by

  have : Finite V := .of_equiv _ (bitsEquiv V).symm.toEquiv
  have moves (x : V) : x + unitAt i ≠ x := fun same => by simpa [bit_add_unitAt] using congrArg (bit i) same
  obtain ⟨side,proper⟩ := Benes.exists_coloring (u := (· + unitAt i)) (v := fun x => π.symm (π x + unitAt i))
    (fun x => LinearBits.add_add_cancel_right _ _) (fun x => by simp [LinearBits.add_add_cancel_right]) moves
    fun x same => moves (π x) (π.symm_apply_eq.1 same)
  have asBit : Bool ≃ F2 := Fintype.equivOfCardEq rfl
  let color (x : V) : F2 := asBit (side x)
  let after (y : V) : F2 := color (π.symm y)
  have first : Function.Involutive (setBit i color) := setBit_involutive fun x => asBit.injective.ne (proper x).1
  have last : Function.Involutive (setBit i after) :=
    setBit_involutive fun y => by simpa [after,color] using (proper (π.symm y)).2

  refine ⟨color,after,((first.toPerm _).trans π).trans (last.toPerm _),fun j hj x => ?_,fun x => ?_⟩
  · show bit j (setBit i after (π (setBit i color x))) = bit j x
    rw [bit_setBit]
    split_ifs with h
    · show color (π.symm (π _)) = _
      rw [π.symm_apply_apply,← (bit_setBit i color (setBit i color x) j).trans (if_pos h),first x]
    · rw [keeps j (by simp [h,hj]),bit_setBit,if_neg h]
  · show π x = setBit i after (setBit i after (π (setBit i color (setBit i color x))))
    rw [first x,last _]

theorem benes (S : Finset (Idx V)) : ∃ ds : List V,ds.length = 2*S.card ∧
    ∀ π : Equiv.Perm V,(∀ j ∉ S,∀ x,bit j (π x) = bit j x) → Layers id ds π := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],rfl,fun π keeps => Layers.nil.congr fun x => ext_bits fun j => keeps j (by simp) x⟩
  | insert i S new ih =>
    obtain ⟨ds,length,middle⟩ := ih
    refine ⟨[unitAt i] ++ ds ++ [unitAt i],by rw [card_insert_of_notMem new]; simp; omega,fun π keeps => ?_⟩
    obtain ⟨before,after,inner,keeps,value⟩ := exists_outer_layers keeps
    have layer (color : V → F2) : Layers id [unitAt i] (setBit i color) := .cons _ (fun x => bit i x + color x) .nil
    exact (((layer before).append (middle inner keeps)).append (layer after)).congr value

end

theorem Layers.on_slots (ψ : Ω ≃+ V × B) {ds : List V} {f : V → V} (h : Layers id ds f) :
    Layers (fun q => (ψ q).1) (ds.map fun δ => ψ.symm (δ,0)) fun q => ψ.symm (f (ψ q).1,(ψ q).2) := by
  induction h with
  | nil => exact Layers.nil.congr (by simp)
  | cons δ control _ ih =>
    exact (Layers.cons _ control ih).congr fun q => by by_cases h : control (ψ q).1 = 1 <;> simp [h]

theorem layers_jump (ψ : Ω ≃+ V × B) (l : List (Idx B)) (jump : V → B) (zero : ∀ j ∉ l,∀ p,bit j (jump p) = 0) :
    Layers (fun q => (ψ q).1) (l.map fun i => ψ.symm (0,unitAt i))
      fun q => ψ.symm ((ψ q).1,(ψ q).2 + jump (ψ q).1) := by
  have : DecidableEq (Idx B) := Classical.decEq _
  induction l generalizing jump with
  | nil =>
    refine Layers.nil.congr fun q => ?_
    simp [show jump (ψ q).1 = 0 from ext_bits fun j => (zero j (by simp) _).trans (bit_zero j).symm]
  | cons i l ih =>
    have later := ih (fun p => if bit i (jump p) = 1 then jump p + unitAt i else jump p) fun j hj p => by
      rw [apply_ite (bit j),bit_add_unitAt]
      by_cases h : j = i
      · rw [if_pos h,h]
        exact (by decide : ∀ a : F2,(if a = 1 then a + 1 else a) = 0) _
      · simp [h,zero j (by simp [h,hj]) p]
    refine (Layers.cons _ (fun p => bit i (jump p)) later).congr fun q => ?_
    by_cases h : bit i (jump (ψ q).1) = 1 <;> simp [h,add_comm (jump _),add_assoc,LinearBits.add_add_cancel_left]

theorem permutation_network (ψ : Ω ≃+ V × B) {T : ℕ} (layers : T = len B + 2*len V) :
    ∃ direction : Fin T → Ω,∀ (next : Equiv.Perm V) (jump : V → B),∃ control : V → Word T,
      route direction (fun q => control (ψ q).1) = fun q => ψ.symm (next (ψ q).1,(ψ q).2 + jump (ψ q).1) := by
  have : DecidableEq (Idx V) := Classical.decEq _
  obtain ⟨ds,length,permutes⟩ := benes (univ : Finset (Idx V))
  let all : List Ω := (univ.toList.map fun i => ψ.symm (0,unitAt i)) ++ ds.map fun δ => ψ.symm (δ,0)
  obtain rfl : T = all.length := by simp [all,layers,length,card_idx]
  refine ⟨all.get,fun next jump => Layers.exists_control ?_⟩
  exact ((layers_jump ψ univ.toList jump (by simp)).append ((permutes next (by simp)).on_slots ψ)).congr (by simp)

end Superlinear.Universal
end

noncomputable section
namespace Superlinear.Universal
open Complexity Finset Translations
variable {G P Δ γ γ' : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] [Strings γ] [Fintype γ]
  [Strings γ'] [Fintype γ'] {A : Translations G Δ} {s t T : ℕ}

def IsArrayMap (A : Translations G Δ) (f : Δ → G → γ) (s : ℕ) : Prop :=
  IsArrayCount (A.withArray γ) (fun p => (ind (p.2 = f p.1))) s

theorem IsArrayMap.use {f : Δ → G → γ} {Φ : Δ × (G → γ) → ℝ} (hf : IsArrayMap A f s)
    (h : IsArrayCount (A.withArray γ) Φ t) : IsArrayCount A (fun δ => Φ (δ,f δ)) (s + t + 2 + len γ) :=
  (IsArrayCount.mul hf h).sum.congr fun δ => by simp

theorem IsArrayMap.step {f : Δ → G → γ} {g : Δ × (G → γ) → γ'} (hf : IsArrayMap A f s) (hg : HasCirc g t) :
    IsArrayMap A (fun δ a => g (A.act a δ,fun b => f δ (b + a))) (s + (t + 2*len γ') + 2 + len γ) := by
  have old : IsArrayMap (A.withArray γ') (fun p => f p.1) s :=
    IsArrayCount.comp hf (g := fun p : (Δ × (G → γ')) × (G → γ) => (p.1.1,p.2)) (t := 0) (by (refine HasCirc.mono (HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((Circ.snd Circ.id))) ?_; exact le_rfl)) fun _ _ => rfl
  exact old.use ((IsArrayCount.check (A.withArray γ) hg).comp (B := (A.withArray γ').withArray γ) (t := 0)
    (g := fun p => ((p.1.1,p.2),p.1.2)) (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prodMk ((Circ.fst ((Circ.fst Circ.id)))) ((Circ.snd Circ.id)))) ((Circ.snd ((Circ.fst Circ.id))))) ?_; exact le_rfl)) fun _ _ => rfl)

variable [AddCommGroup P] [Fintype P] [DecidableEq P]

def fetch (direction : Fin T → G × P) (control : G → P → Word T) (item : G → P → γ) (a : G) (p : P) : γ :=
  let q := route direction (fun q => control q.1 q.2) (a,p)
  item q.1 q.2

theorem isArrayMap_fetch (A : Translations G Δ) (direction : Fin T → G × P) {control : Δ → P → Word T}
    {item : Δ → P → γ} (controls : HasCirc control 0) (items : HasCirc item 0) :
    IsArrayMap A (fun δ => fetch direction (fun a => control (A.act a δ)) fun a => item (A.act a δ))
      ((T + 1)*(6*(Fintype.card P*len γ) + 2)) := by
  induction T with
  | zero => exact (IsArrayCount.check A items).mono (by (try simp only [Complexity.len_fun,Nat.zero_add]); omega)
  | succ T ih =>

    have later := ih (fun i => direction i.succ) (control := fun δ p i => control δ p i.succ)
      (Circ.rewire controls fun j => ⟨⟨j.1,j.2.1.succ,()⟩,fun _ => rfl⟩)
    have switch (p : P) : HasCirc (fun x : Δ × (G → P → γ) => control x.1 p 0 = 1) 0 :=
      Circ.eq_one (Circ.entry (Circ.entry (controls.comp (Circ.fst Circ.id)) p) _)
    have layer : HasCirc (fun (x : Δ × (G → P → γ)) p =>
        if control x.1 p 0 = 1 then x.2 (direction 0).1 (p + (direction 0).2) else x.2 0 p)
        (Fintype.card P*(3*len γ)) :=
      HasCirc.pi_const fun p => (Circ.ite (switch p) (s := 0) (t := 0) (by (refine HasCirc.mono (Circ.entry ((Circ.entry ((Circ.snd Circ.id)) (Prod.fst (direction 0)))) (p + Prod.snd (direction 0))) ?_; exact le_rfl)) (by (refine HasCirc.mono (Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) p) ?_; exact le_rfl))).mono (by omega)
    refine (IsArrayCount.congr (later.step layer) fun x => ?_).mono (le_of_eq (by (try simp only [Complexity.len_fun]); ring))
    refine congrArg (fun z => ind (x.2 = z)) (funext fun a => funext fun p => ?_)
    simp only [fetch,route,zero_add,add_comm (direction 0).1]
    split_ifs <;> rfl

end Superlinear.Universal
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

section
variable {α : Type} [Bits α] {n s : ℕ} {S : Set (α → F2)}

structure PinsDown (S : Set (α → F2)) (values : α → Word n) (check : Fin n → α × Word n → Prop) : Prop where

  reads : ∀ i,Reads 3 (check i)

  unique : ∀ x y,(∀ i,check i (x,y)) ↔ y = values x

  wires : ∀ w ∈ S,∃ w' : α × Word n → F2,Reads 1 w' ∧ ∀ x,w' (x,values x) = w x

theorem Reads.of_wire {w : α → F2} (h : HasCirc w 0) : Reads 1 w := ((Reads.all fun b : F2 => b).comp h).mono (by simp)

theorem pinsDown_inputs : PinsDown (inputs α) (fun _ => (0 : Word 1)) fun _ p => p.2 = 0 where
  reads _ := ((Reads.all fun y : Word 1 => y = 0).comp (Circ.snd Circ.id)).mono (by simp)
  unique x y := by simp
  wires w hw :=
    ⟨fun p => w p.1,.of_wire (IsProj.comp_circ (g := w) (fun _ => hw) (Circ.fst Circ.id)),fun _ => rfl⟩

theorem PinsDown.gate {values : α → Word n} {check : Fin n → α × Word n → Prop} (h : PinsDown S values check)
    (op : F2 → F2 → F2) {a b : α → F2} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ (values' : α → Word (n + 1)) (check' : _),PinsDown (insert (fun x => op (a x) (b x)) S) values' check' := by
  obtain ⟨a',readsA,valueA⟩ := h.wires a ha
  obtain ⟨b',readsB,valueB⟩ := h.wires b hb

  let old (p : α × Word (n + 1)) : α × Word n := (p.1,fun i => p.2 i.succ)
  have wiring : HasCirc old 0 := by unfold old; (refine HasCirc.mono (HasCirc.prodMk ((Circ.fst Circ.id)) ((HasCirc.pi_const fun i => (Circ.entry ((Circ.snd Circ.id)) (Fin.succ i))))) ?_; ((try simp only [Fintype.card_fin,Nat.add_zero,Nat.mul_zero]) <;> try omega))
  have new : Reads 1 fun p : α × Word (n + 1) => p.2 0 := .of_wire (by (refine HasCirc.mono (Circ.entry ((Circ.snd Circ.id)) 0) ?_; exact le_rfl))
  have newCheck : Reads 3 fun p : α × Word (n + 1) => p.2 0 = op (a' (old p)) (b' (old p)) :=
    (new.pair ((readsA.pair readsB).comp wiring)).map fun x => x.1 = op x.2.1 x.2.2
  refine ⟨fun x => Fin.cons (op (a x) (b x)) (values x),
    Fin.cons (fun p => p.2 0 = op (a' (old p)) (b' (old p))) fun i p => check i (old p),
    Fin.cases newCheck fun i => (h.reads i).comp wiring,fun x y => ?_,?_⟩
  · rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,old,h.unique]
    constructor
    · rintro ⟨head,tail⟩
      rw [tail,valueA,valueB] at head
      exact funext (Fin.cases head (congrFun tail))
    · rintro rfl
      simp [valueA,valueB]
  · rintro w (rfl | hw)
    · exact ⟨_,new,fun _ => rfl⟩
    · obtain ⟨w',reads,value⟩ := h.wires w hw
      exact ⟨_,reads.comp wiring,value⟩

theorem tseitin (circuit : AddGates (inputs α) n S) :
    ∃ (values : α → Word (n + 1)) (check : _),PinsDown S values check := by
  induction circuit with
  | start => exact ⟨_,_,pinsDown_inputs⟩
  | gate op _ ha hb ih =>
    obtain ⟨values,check,pinned⟩ := ih
    exact pinned.gate op ha hb

structure IsLocalFactor (f : α → ℝ) : Prop where
  reads : Reads 3 f
  values : ∀ x,HasHeight 0 (f x)

theorem pad_local_factors {ι : Type} [Fintype ι] {factor : ι → α → ℝ} (h : ∀ i,IsLocalFactor (factor i)) (Q : Type)
    [Fintype Q] (enough : Fintype.card ι ≤ Fintype.card Q) :
    ∃ padded : Q → α → ℝ,(∀ q,IsLocalFactor (padded q)) ∧ ∀ x,∏ q,padded q x = ∏ i,factor i x := by
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨Function.extend name factor fun _ _ => 1,fun q => ?_,fun x => ?_⟩
  · by_cases used : ∃ i,name i = q
    · obtain ⟨i,rfl⟩ := used
      rw [name.injective.extend_apply]
      exact h i
    · rw [Function.extend_apply' _ _ q used]
      exact ⟨.const _,fun _ => .one⟩
  · symm
    exact Fintype.prod_of_injective name name.injective _ _
      (fun q other => congrFun (Function.extend_apply' _ _ q other) x)
      fun i => (congrFun (name.injective.extend_apply _ _ i) x).symm

theorem signedCircuit_local_factors {σ : α → F2 × F2} (h : HasCirc σ s) (Q : Type) [Fintype Q]
    (enough : s + 2 ≤ Fintype.card Q) :
    ∃ n ≤ s,∃ factor : Q → α × Word (n + 1) → ℝ,(∀ q,IsLocalFactor (factor q)) ∧
      ∀ x,signedValue (σ x) = ∑ y,∏ q,factor q (x,y) := by
  obtain ⟨n,few,S,circuit,outputs⟩ := h
  obtain ⟨values,check,pinned⟩ := tseitin circuit
  obtain ⟨first,readsFirst,valueFirst⟩ := pinned.wires (fun x => (σ x).1) (outputs (.inl ()))
  obtain ⟨second,readsSecond,valueSecond⟩ := pinned.wires (fun x => (σ x).2) (outputs (.inr ()))
  let factor : Fin (n + 1 + 1) → α × Word (n + 1) → ℝ :=
    Fin.cons (fun p => signedValue (first p,second p)) fun i p => (ind (check i p))
  have isLocal : ∀ i,IsLocalFactor (factor i) := Fin.cases
    ⟨((readsFirst.pair readsSecond).map signedValue).mono (by omega),fun _ => hasHeight_signedValue _⟩
    fun i => ⟨(pinned.reads i).map ind,fun _ => .ind _⟩
  obtain ⟨padded,isLocal,same⟩ := pad_local_factors isLocal Q (by rw [Fintype.card_fin]; omega)
  refine ⟨n,few,padded,isLocal,fun x => ?_⟩
  simp only [same,Fin.prod_univ_succ (n := n + 1),factor,Fin.cons_zero,Fin.cons_succ]
  simp only [prod_ind,pinned.unique,mul_comm _ (ind _),sum_ind_eq,valueFirst,valueSecond]

end

variable {G J W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype W]

theorem IsLocalFactor.exists_table [Nonempty W] {f : (G → W → F2) → ℝ} (h : IsLocalFactor f) :
    ∃ (arg : Fin 3 → G × W) (table : Word 3 → F2 × F2),
      ∀ Y,f Y = signedValue (table fun i => Y (arg i).1 (arg i).2) := by
  obtain ⟨S,few,depends⟩ := h.reads
  choose code isCode using fun Y => (h.values Y).exists_signedValue
  obtain ⟨number⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin 3) (by simpa using few)
  let arg : Fin 3 → G × W := Function.extend number (fun j => (j.1.1,j.1.2.1)) fun _ => Classical.arbitrary _
  let view (Y : G → W → F2) : Word 3 := fun i => Y (arg i).1 (arg i).2

  refine ⟨arg,fun y => code (Function.invFun view y),fun Y => ?_⟩
  refine (depends _ _ fun j hj => ?_).trans (isCode _)
  have seen (Y : G → W → F2) : bit j Y = view Y (number ⟨j,hj⟩) := by
    simp only [view,arg,number.injective.extend_apply]; rfl
  rw [seen,seen]
  exact congrFun (Function.invFun_eq (f := view) ⟨Y,rfl⟩).symm _

theorem IsArrayCount.local_factors {Φ : (G → J → F2) → ℝ} {s : ℕ} (h : IsArrayCount (arrays _ _) Φ s) (Q : Type)
    [Fintype Q] (enough : s + 2 ≤ Fintype.card Q) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W) (factor : Q → (G → J ⊕ W → F2) → ℝ),
      Fintype.card W ≤ 2*s + 1 ∧ (∀ q,IsLocalFactor (factor q)) ∧
      ∀ f : (G → J → F2) → ℝ,∑ D,Φ D*f D =
        ∑ Y : G → J ⊕ W → F2,(∏ a,∏ q,factor q fun b => Y (b + a))*f fun a j => Y a (.inl j) := by
  obtain ⟨γ,_,_,σ,short,circuit,value⟩ := h
  obtain ⟨n,few,factor,isLocal,guessed⟩ := signedCircuit_local_factors circuit Q enough
  have : DecidableEq (Idx γ) := Classical.decEq _

  let parts : (G → J ⊕ Idx γ ⊕ Fin (n + 1) → F2) ≃ (G → J → F2) × (G → γ) × (G → Word (n + 1)) :=
    { toFun Y :=
        (fun a j => Y a (.inl j),fun a => ofBits γ fun i => Y a (.inr (.inl i)),fun a i => Y a (.inr (.inr i)))
      invFun p a := Sum.elim (p.1 a) (Sum.elim (bit · (p.2.1 a)) (p.2.2 a))
      left_inv Y := by funext a j; rcases j with j | j | j <;> simp
      right_inv p := Prod.ext rfl (Prod.ext (funext fun a => ext_bits fun i => bit_ofBits _ i) rfl) }

  let seen (Y : G → J ⊕ Idx γ ⊕ Fin (n + 1) → F2) := (((parts Y).1,(parts Y).2.1),(parts Y).2.2 0)
  have wiring : HasCirc seen 0 := by simp only [seen,parts,Equiv.coe_fn_mk]; (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.prodMk ((HasCirc.pi_const fun i => (HasCirc.pi_const fun i_1 => (Circ.entry ((Circ.entry Circ.id i)) (Sum.inl i_1))))) ((HasCirc.pi_const fun i => (Circ.ofBits ((HasCirc.pi_const fun i_1 => (Circ.entry ((Circ.entry Circ.id i)) (Sum.inr (Sum.inl i_1)))))))))) ((HasCirc.pi_const fun i => (Circ.entry ((Circ.entry Circ.id 0)) (Sum.inr (Sum.inr i)))))) ?_; ((try simp only [Fintype.card_fin,Nat.add_zero,Nat.mul_zero]) <;> try omega))
  refine ⟨Idx γ ⊕ Fin (n + 1),inferInstance,inferInstance,⟨.inr 0⟩,fun q Y => factor q (seen Y),
    by (try simp only [Fintype.card_fin,Fintype.card_sum]); rw [card_idx]; omega,fun q => ⟨(isLocal q).reads.comp wiring,fun _ => (isLocal q).values _⟩,
    fun f => ?_⟩
  simp only [value,guessed,Fintype.prod_sum,sum_mul,← Fintype.sum_prod_type']
  rw [← parts.sum_comp]
  simp only [seen,parts,Equiv.coe_fn_mk,arrays_act,zero_add]

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G J Q S W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype Q]
  [Fintype S] [DecidableEq S]

def Consistent (next : S → S) (jump : S → G) (Z : G → S → F2) : Prop := ∀ a p,Z (a + jump p) (next p) = Z a p

theorem exists_copy_constraints {var : S → W} (onto : Function.Surjective var) (offset : S → G) :
    ∃ (next : Equiv.Perm S) (jump : S → G),∀ Z,
      Consistent next jump Z ↔ ∃ Y : G → W → F2,(fun a p => Y (offset p + a) (var p)) = Z := by
  classical

  choose cycle isCycle _ using fun w => (univ : Finset {p // var p = w}).exists_cycleOn
  let next : Equiv.Perm S :=
    ((Equiv.sigmaFiberEquiv var).symm.trans (Equiv.sigmaCongrRight cycle)).trans (Equiv.sigmaFiberEquiv var)
  have same (p : S) : var (next p) = var p := (cycle (var p) ⟨p,rfl⟩).2
  refine ⟨next,fun p => offset p - offset (next p),fun Z => ⟨fun consistent => ?_,?_⟩⟩
  ·
    choose first isFirst using onto
    refine ⟨fun a w => Z (a - offset (first w)) (first w),funext fun a => funext fun p => ?_⟩
    have step (w : W) (x : {p // var p = w}) (b : G) : Z (b - offset (cycle w x)) (cycle w x) = Z (b - offset x) x := by
      obtain ⟨x,rfl⟩ := x
      rw [← consistent (b - offset x) x,sub_add_sub_cancel]
      rfl
    obtain ⟨n,-,reaches⟩ := (isCycle (var p)).exists_pow_eq (mem_univ ⟨p,rfl⟩) (mem_univ ⟨_,isFirst _⟩)
    have along := Function.Iterate.rec (fun x : {q // var q = var p} => Z (offset p + a - offset x) x = Z a p)
      (a := ⟨p,rfl⟩) (by simp) (fun x h => (step _ x _).trans h) n
    rwa [Equiv.Perm.iterate_eq_pow,reaches] at along
  · rintro ⟨Y,rfl⟩ a p
    exact congrArg₂ Y (by beta_reduce; abel) (same p)

theorem IsArrayCount.cells {Φ : (G → J → F2) → ℝ} {s : ℕ} (h : IsArrayCount (arrays _ _) Φ s)
    (slot : J ⊕ Q × Option (Fin 3) ↪ S) (enough : 2*s + 2 ≤ Fintype.card Q) :
    ∃ (table : Q → Word 3 → F2 × F2) (next : Equiv.Perm S) (jump : S → G),∀ f : (G → J → F2) → ℝ,
      ∑ D,Φ D*f D = ∑ Z : G → S → F2,(ind (Consistent next jump Z)) *
        ((∏ a,∏ q,signedValue (table q fun i => Z a (slot (.inr (q,some i))))) *
          f fun a j => Z a (slot (.inl j))) := by
  obtain ⟨W,_,_,_,factor,few,isLocal,value⟩ := h.local_factors Q (by omega)
  have : Nonempty (J ⊕ W) := ⟨.inr (Classical.arbitrary W)⟩
  choose arg table isTable using fun q => (isLocal q).exists_table

  obtain ⟨spare⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := Q) (by omega)
  let meaning : J ⊕ Q × Option (Fin 3) → G × (J ⊕ W)
    | .inl j => (0,.inl j)
    | .inr (q,some i) => arg q i
    | .inr (q,none) => (0,.inr (Function.invFun spare q))
  obtain ⟨content,content_slot⟩ : ∃ content : S → G × (J ⊕ W),∀ x,content (slot x) = meaning x :=
    ⟨_,slot.injective.extend_apply meaning fun _ => Classical.arbitrary _⟩
  have onto : Function.Surjective fun p => (content p).2
    | .inl j => ⟨slot (.inl j),by simp [content_slot,meaning]⟩
    | .inr w => ⟨slot (.inr (spare w,none)),by
      simp [content_slot,meaning,Function.leftInverse_invFun spare.injective w]⟩
  obtain ⟨next,jump,consistent⟩ := exists_copy_constraints onto fun p => (content p).1

  let fill (Y : G → J ⊕ W → F2) (a : G) (p : S) : F2 := Y ((content p).1 + a) (content p).2
  have injective : Function.Injective fill := fun Y Y' same => by
    funext a w
    obtain ⟨p,rfl⟩ := onto w
    simpa [fill] using congrFun (congrFun same (-(content p).1 + a)) p
  refine ⟨table,next,jump,fun f => (value f).trans ?_⟩
  refine Fintype.sum_of_injective fill injective _ _
    (fun Z other => mul_eq_zero_of_left (ind_neg (mt (consistent Z).1 other)) _) fun Y => ?_
  rw [ind_pos ((consistent (fill Y)).2 ⟨Y,rfl⟩),one_mul]
  simp only [fill,content_slot,meaning,zero_add,isTable]

end Superlinear
end

noncomputable section
namespace Superlinear.Universal
open Complexity Finset Translations

abbrev Site (r k : ℕ) : Type := Word r × Word k

abbrev Cell (m : ℕ) : Type := Word (m + 2)

abbrev Slot (m : ℕ) : Type := Word (m + 5)

def depth (k r m : ℕ) : ℕ := k + 2*(r + (m + 5))

abbrev Description (m T : ℕ) : Type := (Slot m → Word T) × (Cell m → Word 3 → F2 × F2)

section
variable {r k m T : ℕ} {E : Type} [Fintype E] [DecidableEq E] (direction : Fin T → Site r k × Slot m)
  (slot : E ⊕ Cell m × Option (Fin 3) ↪ Slot m)

def simulator (input : Site r k → E → F2) (description : Site r k → Description m T) : ℝ :=
  ∑ Z : Site r k → Slot m → F2,
    (ind (fetch direction (fun a => (description a).1) Z = Z)) *
      ((∏ a,∏ q,signedValue ((description a).2 q fun i => Z a (slot (.inr (q,some i))))) *
        (ind (∀ a e,Z a (slot (.inl e)) = input a e)))

set_option synthInstance.maxSize 4096 in
theorem isArrayCount_simulator (few : Fintype.card E ≤ 2^m) :
    IsArrayCount (arrays (Site r k) ((E → F2) × Description m T))
      (fun D => simulator direction slot (fun a => (D a).1) fun a => (D a).2) ((T + 3)*(200*2^m)) := by

  let A := (arrays (Site r k) ((E → F2) × Description m T)).withArray (Slot m → F2)
  have fetched := isArrayMap_fetch A direction (control := fun x => (x.1 0).2.1) (item := fun x => x.2 0)
    (by (refine HasCirc.mono (Circ.fst ((Circ.snd ((Circ.entry ((Circ.fst Circ.id)) 0))))) ?_; exact le_rfl)) (by (refine HasCirc.mono (Circ.entry ((Circ.snd Circ.id)) 0) ?_; exact le_rfl))
  have unchanged := fetched.use (IsArrayCount.check A (g := fun x => x.2 0) (t := 0) (by (refine HasCirc.mono (Circ.entry ((Circ.snd Circ.id)) 0) ?_; exact le_rfl)))
  have tables := IsArrayCount.values A (σ := fun x q => (x.1 0).2.2 q fun i => x.2 0 (slot (.inr (q,some i))))
    (s := 2^(m + 2)*56) (by (refine HasCirc.mono (HasCirc.pi_const fun i => (HasCirc.lookup ((Circ.entry ((Circ.snd ((Circ.snd ((Circ.entry ((Circ.fst Circ.id)) 0)))))) i)) ((HasCirc.pi_const fun i_1 => (Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) (slot (Sum.inr (i,some i_1)))))))) ?_; ((try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.mul_one]) <;> omega)))
  have inputs := IsArrayCount.test A (P := fun x => ∀ e,x.2 0 (slot (.inl e)) = (x.1 0).1 e)
    (s := 3*2^m) (by (refine HasCirc.mono (Circ.all fun i => (Circ.eq ((Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) (slot (Sum.inl i)))) ((Circ.entry ((Circ.fst ((Circ.entry ((Circ.fst Circ.id)) 0)))) i)))) ?_; ((try simp only [Complexity.len_F2,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega)))
  refine ((unchanged.mul (tables.mul inputs)).sum.congr fun D => ?_).mono ?_
  · simp only [simulator,A,prod_act,arrays_act,zero_add]
  · (try simp only [Complexity.len_F2,Complexity.len_fun,Superlinear.card_word,Nat.mul_one])
    simp only [pow_add]
    linarith [Nat.two_pow_pos m,Nat.le_mul_of_pos_right T (Nat.two_pow_pos m)]

theorem simulator_eq_cells (table : Word r × Cell m → Word 3 → F2 × F2) {next : Word r × Slot m → Word r × Slot m}
    {jump : Word r × Slot m → Word k} {control : Word r × Slot m → Word T}
    (routes : route direction (fun q => control (q.1.1,q.2)) =
      fun q => (((next (q.1.1,q.2)).1,q.1.2 + jump (q.1.1,q.2)),(next (q.1.1,q.2)).2))
    (input : Site r k → E → F2) :
    simulator direction slot input (fun a => (fun p => control (a.1,p),fun q => table (a.1,q))) =
      ∑ Z : Word k → Word r × Slot m → F2,(ind (Consistent next jump Z)) *
        ((∏ b,∏ q,signedValue (table q fun i => Z b (q.1,slot (.inr (q.2,some i))))) *
          (ind ((fun b (j : Word r × E) => Z b (j.1,slot (.inl j.2))) = fun b j => input (j.1,b) j.2))) := by
  refine Fintype.sum_equiv ⟨fun Z b p => Z (p.1,b) p.2,fun Z a p => Z a.2 (a.1,p),fun _ => rfl,fun _ => rfl⟩ _ _
    fun Z => ?_
  unfold fetch
  simp only [routes,Equiv.coe_fn_mk]
  refine congrArg₂ _ (ind_congr ?copies) (congrArg₂ _ ?tables (ind_congr ?inputs))
  case copies =>
    exact ⟨fun h b p => congrFun (congrFun h (p.1,b)) p.2,fun h => funext fun a => funext fun p => h a.2 (a.1,p)⟩
  case tables =>
    rw [Fintype.prod_prod_type,prod_comm]
    exact prod_congr rfl fun b _ => by rw [Fintype.prod_prod_type]
  case inputs =>
    exact ⟨fun h => funext fun b => funext fun j => h (j.1,b) j.2,fun h a e => congrFun (congrFun h a.2) (a.1,e)⟩

end

def Simulates {r k m T : ℕ} {E : Type} [Fintype E] (U : (Site r k → (E → F2) × Description m T) → ℝ) : Prop :=
  ∀ (Φ : (Word k → Word r × E → F2) → ℝ) (s : ℕ),IsArrayCount (arrays _ _) Φ s → s < 2*2^(r + m) →
    ∃ description : Word r → Description m T,∀ input : Site r k → E → F2,
      U (fun a => (input a,description a.1)) = Φ fun b j => input (j.1,b) j.2

theorem exists_simulator (k r m : ℕ) (E : Type) [Fintype E] [DecidableEq E] (few : Fintype.card E ≤ 2^m) :
    ∃ U : (Site r k → (E → F2) × Description m (depth k r m)) → ℝ,
      IsArrayCount (arrays _ _) U ((depth k r m + 3)*(200*2^m)) ∧ Simulates U := by

  let regroup : Site r k × Slot m ≃+ (Word r × Slot m) × Word k :=
    ⟨⟨fun q => ((q.1.1,q.2),q.1.2),fun q => ((q.1.1,q.2),q.1.2),fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨direction,network⟩ := permutation_network regroup (T := depth k r m) (by unfold depth; (try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Fintype.card_fin,Nat.mul_one]))
  obtain ⟨slot⟩ : Nonempty (E ⊕ Cell m × Option (Fin 3) ↪ Slot m) :=
    Function.Embedding.nonempty_of_card_le (by simp [pow_add]; omega)
  refine ⟨_,isArrayCount_simulator direction slot few,fun Φ s count small => ?_⟩

  let slots : (Word r × E) ⊕ (Word r × Cell m) × Option (Fin 3) ↪ Word r × Slot m :=
    ⟨Sum.elim (fun j => (j.1,slot (.inl j.2))) fun x => (x.1.1,slot (.inr (x.1.2,x.2))),by
      rintro (x | x) (y | y) <;> simp +contextual [Prod.ext_iff,slot.injective.eq_iff]⟩
  obtain ⟨table,next,jump,cells⟩ := count.cells slots (by (try simp only [Superlinear.card_word,Fintype.card_prod]); simp only [pow_add] at small ⊢; linarith)
  obtain ⟨control,routes⟩ := network next jump
  refine ⟨fun share => (fun p => control (share,p),fun q => table (share,q)),fun input => ?_⟩
  have value := cells fun D => (ind (D = fun b j => input (j.1,b) j.2))
  rw [sum_congr rfl fun D _ => mul_comm (Φ D) _,sum_ind_eq] at value
  rw [value]
  exact simulator_eq_cells direction slot table (next := next) (jump := jump) (control := control) routes input

end Superlinear.Universal
end

noncomputable section
namespace Superlinear
open Complexity

theorem Circ.translate (v : ℕ) (α : Type) [Bits α] :
    HasCirc (fun (p : Word v × (Word v → α)) f => p.2 (f + p.1)) (v*(3*(2^v*len α))) := by

  let after (i : ℕ) (p : Word v × (Word v → α)) (f : Word v) : α := p.2 (f + fun j => if j.val < i then p.1 j else 0)
  let layer (i : ℕ) (q : (Word v × (Word v → α)) × (Word v → α)) : Word v → α :=
    if h : i < v then
      if q.1.1 ⟨i,h⟩ = 1 then fun f => q.2 (f + fun j => if j.val = i then 1 else 0) else q.2
    else q.2
  have start : HasCirc (after 0) 0 :=
    (Circ.snd Circ.id).congr fun p => funext fun f => congrArg p.2 (funext fun j => by simp)
  have switches (i : ℕ) : HasCirc (layer i) (3*(2^v*len α)) := by unfold layer; (refine HasCirc.mono (fixed_dite (fun h => (Circ.ite ((eq_one ((entry ((fst ((fst Circ.id)))) (⟨i,h⟩ : Fin v))))) ((HasCirc.pi_const fun i_1 : Word v => (entry ((snd Circ.id)) (i_1 + fun j : Fin v => if j.val = i then 1 else 0)))) ((snd Circ.id)))) fun h => (snd Circ.id)) ?_; ((try simp only [Complexity.len_fun,Superlinear.card_word,Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.max_zero]) <;> omega))
  refine ((HasCirc.iterate (st := after) (step := layer) (n := v) start (fun i _ => switches i)
    fun i hi p => ?_).congr (by simp [after])).mono (by omega)
  simp only [layer,after,dif_pos hi]
  funext f
  rcases F2.eq_zero_or_one (p.1 ⟨i,hi⟩) with bit | bit
  all_goals
    simp only [bit,ite_true,zero_ne_one,ite_false]
    refine congrArg p.2 (funext fun j => ?_)
    rcases lt_trichotomy j.val i with h | rfl | h <;> simp only [Pi.add_apply] <;> grind

end Superlinear
end

noncomputable section
namespace Superlinear.Universal
open Complexity Finset Translations
variable {r k m d w T chunk s : ℕ}

theorem exists_count_of_shares {S : (Word (k + r) → Word d) → ℝ} (h : IsInvariantSum (arrays _ _) w k (s*2^k) S) :
    ∃ (source : Site r k ≃ Word (k + r)) (Φ : (Word k → Word r × (Fin d ⊕ Fin w) → F2) → ℝ),
      IsArrayCount (arrays _ _) Φ (s + 2) ∧
      ∀ x,S x = ∑ τ : Word w,Φ (fun b j => Sum.elim (x (source (j.1,b))) τ j.2) / 2^num τ := by
  obtain ⟨β,count,s',injective,size,isCount,value⟩ := h
  replace isCount := isCount.mono (Nat.le_of_mul_le_mul_right size (Nat.two_pow_pos k))

  obtain ⟨I,_,_,site,cosets⟩ := exists_cosets injective
  have name : Word r ≃ I := Fintype.equivOfCardEq (card_cosets site (by (try simp only [Superlinear.card_word]); ring)).symm
  obtain ⟨Φ,isCount,same⟩ := isCount.of_columns (AddEquiv.refl _)
    (column := fun p (j : Word r × (Fin d ⊕ Fin w)) => Sum.elim (p.1 (site (name j.1,0))) p.2 j.2)
    (assemble := fun D => (fun g i => D (site.symm g).2 (name.symm (site.symm g).1,.inl i),fun i => D 0 (0,.inr i)))
    (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.pi_const fun i => (HasCirc.pi_const fun i_1 => (Circ.entry ((Circ.entry Circ.id (Prod.snd ((Equiv.symm site) i)))) ((Equiv.symm name) (Prod.fst ((Equiv.symm site) i)),Sum.inl i_1))))) ((HasCirc.pi_const fun i => (Circ.entry ((Circ.entry Circ.id 0)) (0,Sum.inr i))))) ?_; ((try simp only [Superlinear.card_word,Fintype.card_fin,Nat.add_zero,Nat.mul_zero]) <;> try omega))) fun p => by simp [← cosets]
  exact ⟨(name.prodCongr (.refl _)).trans site,Φ,isCount,fun x => by simp [value,same,← cosets]⟩

def gatherChunks (X : Site r k → Word k × Word chunk) (b : Word k) : Word chunk := (X (0,b + (X 0).1)).2

theorem gatherChunks_circ : HasCirc (gatherChunks (r := r) (k := k) (chunk := chunk)) (k*(3*(2^k*chunk))) :=
  ((Circ.translate k (Word chunk)).comp (t := 0)
    (f := fun X : Site r k → Word k × Word chunk => ((X 0).1,fun b => (X (0,b)).2)) (by (refine HasCirc.mono (HasCirc.prodMk ((Circ.fst ((Circ.entry Circ.id 0)))) ((HasCirc.pi_const fun i => (Circ.snd ((Circ.entry Circ.id (0,i))))))) ?_; ((try simp only [Superlinear.card_word,Nat.add_zero,Nat.mul_zero]) <;> try omega)))).mono (by simp)

theorem gatherChunks_eq (chunks : Word r → Word k → Word chunk) (a : Site r k) :
    gatherChunks (fun b => ((b + a).2,chunks (b + a).1 (b + a).2)) = chunks a.1 := by
  funext b
  simp only [gatherChunks,Prod.fst_add,Prod.snd_add,Prod.snd_zero,zero_add,LinearBits.add_add_cancel_right]

def moveWords (direction : Fin T → Site r k × Word 0) (control : Site r k → Word T) (word : Site r k → Word d)
    (a : Site r k) : Word d := fetch direction (fun a _ => control a) (fun a _ => word a) a 0

theorem exists_word_network (r k d : ℕ) : ∃ direction : Fin (2*(r + k)) → Site r k × Word 0,
    ∀ π : Equiv.Perm (Site r k),∃ control,∀ word a,moveWords (d := d) direction control word a = word (π a) := by
  obtain ⟨direction,network⟩ :=
    permutation_network (AddEquiv.refl (Site r k × Word 0)) (T := 2*(r + k)) (by (try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Fintype.card_fin,Nat.zero_add,Nat.mul_one]))
  refine ⟨direction,fun π => ?_⟩
  obtain ⟨control,routes⟩ := network π 0
  exact ⟨control,fun word a => congrArg (word ∘ Prod.fst) (congrFun routes (a,0))⟩

abbrev Entry (k r chunk : ℕ) : Type := (Word k × Word chunk) × Word (2*(r + k))

section
variable (U : (Site r k → (Fin d ⊕ Fin w → F2) × Description m T) → ℝ)
  (direction : Fin (2*(r + k)) → Site r k × Word 0)

def interpreter (word : Site r k → Word d) (entry : Site r k → Entry k r chunk) (τ : Word w) : ℝ :=
  U fun a => (Sum.elim (moveWords direction (fun a => (entry a).2) word a) τ,
    recode (Description m T) (gatherChunks fun b => (entry (b + a)).1))

set_option synthInstance.maxSize 4096 in
theorem isArrayCount_interpreter (isCount : IsArrayCount (arrays _ _) U s) :
    IsArrayCount ((arrays (Site r k) (Word d × Entry k r chunk)).prod (common _ (Word w)))
      (fun x => interpreter U direction (fun a => (x.1 a).1) (fun a => (x.1 a).2) x.2)
      (s + (2*(r + k) + 1)*(6*d + 2) + 3*k*(2^k*chunk) + 4*(d + w + len (Description m T) + 1)) := by
  let A := (arrays (Site r k) (Word d × Entry k r chunk)).prod (common _ (Word w))
  have moved := isArrayMap_fetch A direction (control := fun x _ => (x.1 0).2.2) (item := fun x _ => (x.1 0).1)
    (by (refine HasCirc.mono (HasCirc.pi_const fun i => (Circ.snd ((Circ.snd ((Circ.entry ((Circ.fst Circ.id)) 0)))))) ?_; ((try simp only [Superlinear.card_word,Nat.mul_zero]) <;> try omega))) (by (refine HasCirc.mono (HasCirc.pi_const fun i => (Circ.fst ((Circ.entry ((Circ.fst Circ.id)) 0)))) ?_; ((try simp only [Superlinear.card_word,Nat.mul_zero]) <;> try omega)))
  have prepared := moved.step (t := k*(3*(2^k*chunk)))
    (g := fun (((X,τ),words) : ((Site r k → Word d × Entry k r chunk) × Word w) × (Site r k → Word 0 → Word d)) =>
      (Sum.elim (words 0 0) τ,recode (Description m T) (gatherChunks fun b => (X b).2.1)))
    (by (refine HasCirc.mono (HasCirc.prodMk ((Circ.sumElim ((Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) 0)) ((Circ.snd ((Circ.fst Circ.id)))))) ((Circ.recode ((HasCirc.comp gatherChunks_circ ((HasCirc.pi_const fun i => (Circ.fst ((Circ.snd ((Circ.entry ((Circ.fst ((Circ.fst Circ.id)))) i)))))))))))) ?_; ((try simp only [Superlinear.card_word,Fintype.card_prod,Nat.zero_add,Nat.add_zero,Nat.mul_zero]) <;> try omega)))
  refine ((prepared.use (isCount.comp (Circ.snd Circ.id) fun _ _ => rfl)).congr fun x => ?_).mono ?_
  · simp only [interpreter,moveWords,A,prod_act,arrays_act,common_act,zero_add]
  · simp only [len_prod,len_fun,len_F2,card_word,Fintype.card_sum,Fintype.card_fin,Nat.mul_one]
    simp only [pow_zero]
    linarith [Nat.zero_le (2^(m + 5)*T),Nat.zero_le (2^(m + 2))]

end

structure HasRoom (k r m d w chunk : ℕ) : Prop where

  input : d + w + 2 < 2^m

  description : 2^m*(32*depth k r m + 64) ≤ 2^k*chunk

theorem HasRoom.len_description (room : HasRoom k r m d w chunk) :
    len (Description m (depth k r m)) ≤ 2^k*chunk := by
  (try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Nat.mul_one])
  simp only [pow_add]
  linarith [room.description]

theorem HasRoom.interpreter_size (room : HasRoom k r m d w chunk) :
    (depth k r m + 3)*(200*2^m) + (2*(r + k) + 1)*(6*d + 2) + 3*k*(2^k*chunk) +
      4*(d + w + len (Description m (depth k r m)) + 1) ≤ (3*k + 20)*(2^k*chunk) := by
  have input := room.input
  have moving : (2*(r + k) + 1)*(6*d + 2) ≤ 2*depth k r m*(6*2^m) :=
    Nat.mul_le_mul (by unfold depth; omega) (by omega)
  linarith [room.description,room.len_description,Nat.zero_le (depth k r m*2^m)]

theorem exists_interpreter (room : HasRoom k r m d w chunk) :
    ∃ count : (Site r k → Word d × Entry k r chunk) × Word w → ℝ,
      IsArrayCount ((arrays _ _).prod (common _ _)) count ((3*k + 20)*(2^k*chunk)) ∧
      ∀ S,IsInvariantSum (arrays (Word (k + r)) (Word d)) w k (2^(r + m)*2^k) S →
        ∃ entry : Site r k → Entry k r chunk,
          ∀ x,S x = ∑ τ,count (fun a => (x (joinSites k r a),entry a),τ) / 2^num τ := by
  have input := room.input
  obtain ⟨U,isCount,simulates⟩ := exists_simulator k r m (Fin d ⊕ Fin w) (by (try simp only [Fintype.card_fin,Fintype.card_sum]); omega)
  obtain ⟨direction,network⟩ := exists_word_network r k d
  refine ⟨_,(isArrayCount_interpreter U direction isCount).mono room.interpreter_size,fun S isSum => ?_⟩

  obtain ⟨source,Φ,count,value⟩ := exists_count_of_shares isSum
  obtain ⟨description,simulated⟩ := simulates Φ _ count (by have : 2^m ≤ 2^(r + m) := two_pow_le; omega)
  obtain ⟨control,moves⟩ := network (source.trans (joinSites k r).toEquiv.symm)
  have arrives (a : Site r k) : joinSites k r (source.trans (joinSites k r).toEquiv.symm a) = source a :=
    (joinSites k r).toEquiv.apply_symm_apply _

  obtain ⟨chunks,complete⟩ : ∃ chunks : Word r → Word k → Word chunk,
      ∀ share,recode (Description m (depth k r m)) (chunks share) = description share :=
    ⟨fun share => recode _ (description share),fun _ =>
      recode_recode (room.len_description.trans_eq (by (try simp only [Complexity.len_F2,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Nat.mul_one]))) _⟩
  refine ⟨fun a => ((a.2,chunks a.1 a.2),control a),fun x => ?_⟩
  simp only [value,interpreter,moves,arrives,gatherChunks_eq,complete,simulated]

end Superlinear.Universal
end

namespace Superlinear
open Filter
theorem quadEventually : ∀ᶠ t : ℕ in atTop,t*t ≤ 2^t := by
  refine eventually_atTop.2 ⟨4,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem linearEventually (c : ℕ) : ∀ᶠ n : ℕ in atTop,c*n ≤ 2^n := by
  filter_upwards [quadEventually,eventually_ge_atTop c] with n h hc
  exact (Nat.mul_le_mul_right n hc).trans h
end Superlinear
noncomputable section
namespace Superlinear
open Complexity Finset Translations Filter

namespace Universal
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {k r m d w chunk b s n : ℕ}

theorem isArrayCount_sum_index {E : Type} [Strings E] [Fintype E] {count : (G → Word d × E) × Word w → ℝ}
    (h : IsArrayCount ((arrays _ _).prod (common _ _)) count s) (b : ℕ) :
    IsArrayCount ((arrays G (Word d)).prod (common G (Word w)))
      (fun x => ∑ i : Word b,count (fun a => (x.1 a,recode (Word b → E) (x.1 a) i),x.2))
      (s + 2^b*(b + 2*len E) + 3*len E + Fintype.card G*(2*b + 1) + b + 4) := by
  let A := ((arrays G (Word d)).prod (common G (Word w))).prod (common G (Word b))
  have given := h.comp (B := A.withArray E) (t := 0) (g := fun (((x,τ),_),entry) => (fun a => (x a,entry a),τ))
    (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.pi_const fun i => (HasCirc.prodMk ((Circ.entry ((Circ.fst ((Circ.fst ((Circ.fst Circ.id)))))) i)) ((Circ.entry ((Circ.snd Circ.id)) i))))) ((Circ.snd ((Circ.fst ((Circ.fst Circ.id))))))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega))) fun _ _ => rfl
  have select : HasCirc (fun x : ((G → Word d) × Word w) × Word b => recode (Word b → E) (x.1.1 0) x.2)
      (2^b*(b + 2*len E)) := by (refine HasCirc.mono (HasCirc.lookup ((Circ.recode ((Circ.entry ((Circ.fst ((Circ.fst Circ.id)))) 0)))) ((Circ.snd Circ.id))) ?_; ((try simp only [Complexity.len_F2,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega))
  refine ((given.subst select).sum_common.congr fun x => ?_).mono (by (try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.add_zero,Nat.mul_one]); omega)
  simp only [A,prod_act,arrays_act,common_act,zero_add]

theorem isInvariantSum_of_count {K : ℕ} (φ : G ≃+ Word K) {count : (G → Word d) × Word w → ℝ}
    (h : IsArrayCount ((arrays _ _).prod (common _ _)) count s) :
    IsInvariantSum (arrays (Word K) (Word d)) w K ((s + 2)*2^K)
      fun x => ∑ τ,count (fun a => x (φ a),τ) / 2^num τ := by
  have sites : Fintype.card G = 1*Fintype.card (Word K) := by rw [Nat.one_mul,Fintype.card_congr φ.toEquiv]
  have renamed := (h.restrict (β := φ.symm.toAddMonoidHom) φ.symm.injective sites).comp
    (B := ((arrays (Word K) (Word d)).restrict (AddMonoidHom.id _)).prod (common _ (Word w)))
    (g := fun x => (fun a => x.1 (φ a),x.2)) (t := 0) (by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.pi_const fun i => (Circ.entry ((Circ.fst Circ.id)) (φ i)))) ((Circ.snd Circ.id))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega))) fun a x => by simp
  exact ⟨AddMonoidHom.id _,_,_,fun _ _ h => h,Nat.mul_le_mul_right _ (by omega),renamed,fun _ => rfl⟩

structure HasRoomFor (b k r m d w chunk : ℕ) : Prop extends HasRoom k r m d w chunk where

  entries : 2^b*(k + chunk + 2*(r + k)) ≤ d

  index : b ≤ k

  sites : 2^r*2^k*(2*b + 1) ≤ 2^m

theorem exists_universal (room : HasRoomFor b k r m d w chunk) : ∃ V : (Word (k + r) → Word d) → ℝ,
    IsInvariantSum (arrays _ _) w (k + r) ((3*k + 21)*(2^k*chunk)*2^(k + r)) V ∧
    ∀ S : Word b → (Word (k + r) → Word d) → ℝ,(∀ i,IsInvariantSum (arrays _ _) w k (2^(r + m)*2^k) (S i)) →
      ∃ x,V x = ∑ i,S i x := by
  obtain ⟨count,isCount,interprets⟩ := exists_interpreter room.toHasRoom
  have isSum := isInvariantSum_of_count (joinSites k r) (isArrayCount_sum_index isCount b)
  refine ⟨_,isSum.mono (Nat.mul_le_mul_right _ ?size),fun S small => ?value⟩
  case size =>
    have entry := Nat.le_mul_of_pos_left (k + chunk + 2*(r + k)) (Nat.two_pow_pos b)
    have indices := Nat.mul_le_mul_left (2^b) (room.index.trans (by omega : k ≤ k + chunk + 2*(r + k)))
    (try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Fintype.card_prod,Nat.mul_one])
    linarith [room.input,room.description,room.entries,room.index,room.sites,Nat.zero_le (2^m*depth k r m)]
  case value =>
    choose entry value using fun i => interprets _ (small i)
    refine ⟨fun g => recode _ fun i => entry i ((joinSites k r).symm g),?_⟩
    simp only [value,Finset.sum_div,AddEquiv.symm_apply_apply,
      recode_recode (α := Word b → Entry k r chunk) (β := Word d) (by (try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Nat.mul_one]); exact room.entries)]
    exact sum_comm

theorem hasRoomFor (positive : 0 < n) (large : 4000*n ≤ 2^n) (hr : r ≤ n) :
    HasRoomFor (b := n) (k := 3*n) r (m := 20*n) (d := 2^(19*n)) (w := 30*n)
      (chunk := 2000*n*2^(17*n)) where
  input := by
    have scale : 2^n ≤ 2^(19*n) := two_pow_le
    have word : 2^(19*n + 1) ≤ 2^(20*n) := two_pow_le
    omega
  description :=
    calc _ ≤ 2^(20*n)*(2000*n) := Nat.mul_le_mul_left _ (by unfold depth; omega)
      _ = _ := by ring
  entries :=
    calc _ ≤ 2^n*(4000*n*2^(17*n)) :=
          Nat.mul_le_mul_left _ (by linarith [Nat.le_mul_of_pos_right n (Nat.two_pow_pos (17*n))])
      _ ≤ 2^n*(2^n*2^(17*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ large)
      _ = _ := by ring
  index := by omega
  sites :=
    calc _ ≤ 2^r*2^(3*n)*2^n := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by simp only [← pow_add]; exact two_pow_le

theorem isInvariantSum_half (P : Prop) (w0 : 0 < w) :
    IsInvariantSum (arrays (Word (k + r)) (Word d)) w k ((2*w + 1)*2^k) fun _ => (ind (P)) / 2 :=
  ⟨remaining (joinSites k r),_,_,remaining_injective _,le_rfl,
    .test _ (P := fun p => p.2 = bin w 1 ∧ P) (by (refine HasCirc.mono (Circ.and ((Circ.eq ((Circ.snd Circ.id)) ((Circ.const (bin w 1))))) ((Circ.const P))) ?_; ((try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega))),
    fun x => by simp [ind_and,mul_div_assoc,num_bin (Nat.one_lt_two_pow w0.ne')]⟩

theorem exists_padded_family {X : Type} {Piece : (X → ℝ) → Prop} (zero : Piece 0) {pieces : List (X → ℝ)}
    (kind : ∀ S ∈ pieces,Piece S) (ι : Type) [Fintype ι] (few : pieces.length ≤ Fintype.card ι) :
    ∃ family : ι → X → ℝ,(∀ i,Piece (family i)) ∧ ∑ i,family i = pieces.sum := by
  let padded := pieces ++ List.replicate (Fintype.card ι - pieces.length) 0
  have all : ∀ S ∈ padded,Piece S := List.forall_mem_append.2 ⟨kind,List.forall_mem_replicate.2 (.inr zero)⟩
  have number : ι ≃ Fin padded.length := Fintype.equivFinOfCardEq (by simp [padded,few])
  refine ⟨fun i => padded.get (number i),fun i => all _ (padded.get_mem _),?_⟩
  rw [number.sum_comp,← List.sum_ofFn,List.ofFn_get]
  simp [padded]

end Universal

open Universal in

theorem universal_sum : ∀ᶠ n : ℕ in atTop,∀ r ≤ n,∃ V : (Word (3*n + r) → Word (2^(19*n))) → ℝ,
    IsInvariantSum (arrays _ _) (30*n) (3*n + r) (n^3*2^(23*n + r)) V ∧
    ∀ pieces : List _,pieces.length < 2^n →
      (∀ S ∈ pieces,IsInvariantSum (arrays _ _) (30*n) (3*n) (2^(23*n + r)) S) →
      ∃ x,V x = 1 / 2 + pieces.sum x := by
  filter_upwards [eventually_ge_atTop 20000,(linearEventually 4000 : ∀ᶠ n : ℕ in atTop,4000*n ≤ 2^n)] with n large linear r hr
  obtain ⟨V,isSum,universal⟩ := exists_universal (hasRoomFor (by omega) linear hr)
  rw [← pow_add,show r + 20*n + 3*n = 23*n + r by omega] at universal
  refine ⟨V,isSum.mono ?_,fun pieces few small => ?_⟩
  · have factor : (3*(3*n) + 21)*2000 ≤ n*n := le_trans (by omega) (Nat.mul_le_mul_right n large)
    calc _ = (3*(3*n) + 21)*2000*(n*2^(23*n + r)) := by ring
      _ ≤ n*n*(n*2^(23*n + r)) := Nat.mul_le_mul_right _ factor
      _ = _ := by ring

  let Small := IsInvariantSum (arrays (Word (3*n + r)) (Word (2^(19*n)))) (30*n) (3*n) (2^(23*n + r))
  have constant (P : Prop) : Small fun _ => (ind (P)) / 2 := (isInvariantSum_half P (by omega)).mono <|
    calc _ ≤ 2^n*2^(3*n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_add]; exact two_pow_le
  have half : Small fun _ => 1 / 2 := by simpa only [ind_true] using constant True
  have zero : Small fun _ => 0 := by simpa only [ind_false,zero_div] using constant False
  obtain ⟨family,allSmall,total⟩ :=
    exists_padded_family zero (List.forall_mem_cons.2 ⟨half,small⟩) (Word n) (by rwa [card_word])
  obtain ⟨x,value⟩ := universal family allSmall
  exact ⟨x,by rw [value,← Finset.sum_apply,total,List.sum_cons,Pi.add_apply]⟩

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Filter

theorem Halving.iterate {a c : ℕ} (halving : Halving a c) {K d w k σ : ℕ} (R : ℕ) {F : (Word K → Word d) → ℝ}
    (short : c*(2^K*d + w*4^(k + a*R)) ≤ 2^σ) (scales : σ + R + c ≤ w)
    (isSum : IsInvariantSum (arrays _ _) w (k + a*R) (2^(σ + R)) F) :
    Splits (IsInvariantSum (arrays _ _) w k (2^σ)) ((c + 1)^R) ((c + 1)^R / 2^k) (fun _ => True) F := by
  induction R generalizing F with
  | zero => exact .single isSum fun _ _ => (NearModOne.of_eq rfl).mono (by positivity)
  | succ R ih =>
    replace short : c*(2^K*d + w*4^(k + a*R)) ≤ 2^σ := le_trans (by gcongr <;> omega) short
    rw [Nat.mul_succ,← Nat.add_assoc] at isSum

    have once := halving K d w (k + a*R) (σ + R) F (short.trans two_pow_le) (by omega) isSum
    have all := once.bind (by positivity) fun S piece => ih short (by omega) piece
    refine all.mono (fun _ h => h) (by rw [Nat.pow_succ']; gcongr; omega) ?_
    have firstError : (1 : ℝ) / 2^(k + a*R) ≤ (c + 1)^R / 2^k :=
      div_le_div₀ (by positivity) (one_le_pow₀ (by simp)) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (add_le_add firstError le_rfl).trans (le_of_eq (by ring))

theorem exists_few_halvings (C n₀ : ℕ) : ∃ n ≥ n₀,∃ R > 0,n^3 = 2^R ∧ C*R ≤ n := by
  obtain ⟨t,large,square⟩ :=
    ((eventually_ge_atTop (n₀ + 3*C + 1)).and (quadEventually : ∀ᶠ t : ℕ in atTop,t*t ≤ 2^t)).exists
  refine ⟨2^t,le_trans (by omega) Nat.lt_two_pow_self.le,3*t,by omega,by ring,?_⟩
  linarith [Nat.mul_le_mul_right t (by omega : 3*C ≤ t)]

theorem universal_input_short {c n r : ℕ} (few : r + c < n) :
    c*(2^(3*n + r)*2^(19*n) + 30*n*4^(3*n + r)) ≤ 2^(23*n + r) := by
  have input : 2^(3*n + r)*2^(19*n) ≤ 2^(22*n + r) := by rw [← pow_add]; exact two_pow_le
  have sites : 30*n*4^(3*n + r) ≤ 2^(22*n + r) :=
    calc _ ≤ 2^5*2^n*(2^2)^(3*n + r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) Nat.lt_two_pow_self.le)
      _ ≤ _ := by rw [← pow_mul,← pow_add,← pow_add]; exact two_pow_le
  calc _ ≤ 2^c*2^(22*n + r + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le (by rw [pow_succ]; omega)
    _ ≤ _ := by rw [← pow_add]; exact two_pow_le

-- 把通用求和器用于自身的描述。累积误差不足以抵消模一的半单位偏差。
theorem no_halving (a c : ℕ) : ¬Halving a c := by
  intro halving
  obtain ⟨n₀,universal⟩ := eventually_atTop.1 universal_sum
  obtain ⟨n,large,R,R0,factor,few⟩ := exists_few_halvings (a + c + 2) n₀
  have cR : c ≤ c*R := Nat.le_mul_of_pos_right c R0
  simp only [Nat.add_mul] at few
  have fewPieces : (c + 1)^R*4 ≤ 2^n :=
    calc _ ≤ (2^c)^R*2^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
      _ ≤ 2^n := by rw [← pow_mul,← pow_add]; exact two_pow_le
  have smallError : ((c : ℝ) + 1)^R / 2^(3*n) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast fewPieces.trans (two_pow_le (b := 3*n))

  obtain ⟨V,isSum,universal⟩ := universal n large (a*R) (by omega)

  obtain ⟨pieces,count,small,near⟩ := halving.iterate R (universal_input_short (by omega)) (by omega)
    (isSum.mono (le_of_eq (by rw [factor]; ring)))

  obtain ⟨x,value⟩ := universal pieces (by have := Nat.two_pow_pos n; omega) small

  have close : NearModOne (1 / 4) (V x) (pieces.sum x) := (near x trivial).mono smallError
  exact not_nearModOne_half_add _ (value ▸ close)

end Superlinear
end

-- 从批量查表回到电路，迭代固定阶段以实现一次减半。
noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G H K Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ]

def HasColumns (A : Translations G Δ) (ρ : ℕ) : Prop :=
  ∃ (γ : Type) (_ : Strings γ) (_ : Fintype γ) (column : Δ → γ) (assemble : (G → γ) → Δ),
    len γ ≤ ρ ∧ HasCirc column 0 ∧ HasCirc assemble 0 ∧ ∀ δ,(assemble fun a => column (A.act a δ)) = δ

theorem hasColumns_input {β : K →+ G} (injective : Function.Injective β) {d w ρ : ℕ}
    (short : Fintype.card G*d ≤ ρ*Fintype.card K) :
    HasColumns (((arrays G (Word d)).restrict β).prod (common K (Word w))) (ρ + w) := by
  obtain ⟨I,_,_,site,cosets⟩ := exists_cosets injective
  rw [← Fintype.card_congr site,Fintype.card_prod,Nat.mul_right_comm] at short
  refine ⟨(I → Word d) × Word w,inferInstance,inferInstance,fun p => (fun i => p.1 (site (i,0)),p.2),
    fun D => (fun g => (D (site.symm g).2).1 (site.symm g).1,(D 0).2),?_,by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.pi_const fun i => (Circ.entry ((Circ.fst Circ.id)) (site (i,0))))) ((Circ.snd Circ.id))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega)),by (refine HasCirc.mono (HasCirc.prodMk ((HasCirc.pi_const fun i => (Circ.entry ((Circ.fst ((Circ.entry Circ.id (Prod.snd ((Equiv.symm site) i)))))) (Prod.fst ((Equiv.symm site) i))))) ((Circ.snd ((Circ.entry Circ.id 0))))) ?_; ((try simp only [Nat.add_zero,Nat.mul_zero]) <;> try omega)),
    fun p => by simp [← cosets]⟩
  (try simp only [Complexity.len_F2,Complexity.len_prod,Complexity.len_fun,Fintype.card_fin,Nat.mul_one])
  exact Nat.add_le_add_right (Nat.le_of_mul_le_mul_right short Fintype.card_pos) _

theorem IsArrayCount.bundle {A : Translations G Δ} {F : Δ → ℝ} {s ρ : ℕ} (h : IsArrayCount A F s)
    (columns : HasColumns A ρ) (φ : H × K ≃+ G) :
    IsBundledSum (A.restrict (remaining φ)) (Fintype.card H) (s + 4 + ρ*(Fintype.card H + 3)) 1 F := by
  obtain ⟨γ,_,_,column,assemble,short,columnWiring,wiring,inverse⟩ := columns
  obtain ⟨Φ,count,value⟩ := h.of_columns φ wiring inverse
  have : DecidableEq (Idx γ) := Classical.decEq _

  let content (j : Idx γ × H) (δ : Δ) (f : H) : F2 := if f = j.2 then bit j.1 (column (A.act (φ (j.2,0)) δ)) else 0
  have reads (j : Idx γ × H) : Reads 1 fun δ y => (ind (y = content j δ)) := by
    have oneBit :=
      (Reads.all fun b : F2 => b).comp (φ := fun δ => bit j.1 (column (A.act (φ (j.2,0)) δ))) (by (refine HasCirc.mono (Circ.bit ((HasCirc.comp columnWiring ((circ Circ.id))))) ?_; exact le_rfl))
    exact (oneBit.mono (by simp)).determines fun δ δ' same => by simp only [content,same]
  have forced (δ : Δ) (Y : H × K → Idx γ × H → F2) :
      (∀ a j,(fun f => Y (f,a) j) = content j (A.act (φ (0,a)) δ)) ↔
        Y = fun p j => content j (A.act (φ (0,p.2)) δ) p.1 :=
    ⟨fun h => funext fun p => funext fun j => congrFun (h p.2 j) p.1,fun h a j => by rw [h]⟩

  have collect : HasCirc (fun Y : H × K → Idx γ × H → F2 => ofBits γ fun j => ∑ f₀,Y 0 (j,f₀))
      (len γ*Fintype.card H) := by
    (refine HasCirc.mono (Circ.ofBits ((HasCirc.pi_const fun i => (HasCirc.sum univ fun i_1 a => (Circ.entry ((Circ.entry Circ.id 0)) (i,i_1)))))) ?_; ((try simp only [Complexity.len_F2,Finset.card_univ,Nat.zero_add,Nat.mul_one]) <;> try omega))
    rw [card_idx]
  have circuit :=
    (count.comp (B := (arrays (H × K) (Idx γ × H → F2)).withArray γ) (Circ.snd Circ.id) fun _ _ => rfl).subst collect
  have := Nat.mul_le_mul_right (Fintype.card H) short
  refine ⟨H,Idx γ × H,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,
    fun j δ y => (ind (y = content j δ)),rfl,by rw [Fintype.card_prod,card_idx,Nat.mul_add]; omega,
    circuit.mono (by rw [Nat.mul_add]; omega),reads,fun _ _ _ => .ind _,fun δ => ?_⟩
  simp only [restrict_act,remaining_apply,prod_ind,forced,mul_comm _ (ind _),sum_ind_eq]
  rw [value]
  refine congrArg Φ (funext fun p => ext_bits fun j => ?_)
  simp [content,← map_add]

theorem IsArrayCount.bundle_of_short_columns {k h n y ρ : ℕ} {A : Translations (Word (k + h)) Δ} {F : Δ → ℝ}
    (count : IsArrayCount A F (2^n)) (columns : HasColumns A ρ) (size : ρ ≤ 2^y) (short : y + h + 5 ≤ n) :
    IsBundledSum (A.restrict (remaining (joinSites k h))) (2^h) (2^(n + 1)) 1 F := by
  have bundled := count.bundle columns (joinSites k h)
  rw [card_word] at bundled
  have forData : ρ*(2^h + 3) ≤ 2^y*2^(h + 2) :=
    Nat.mul_le_mul size (by have := Nat.two_pow_pos h; rw [pow_add]; omega)
  have room : 2^3*(2^y*2^(h + 2)) ≤ 2^n := by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))
  have : 0 < 2^y*2^(h + 2) := by positivity
  exact bundled.mono (by rw [pow_succ 2 n]; omega) le_rfl

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

structure Budget.Yields (t : Budget) (g S : ℕ) : Prop where

  size : t.size + (g + 6)*t.unit ≤ S

  accurate : (g + 6)*t.unit ≤ t.accuracy

  error : t.k < t.unit

  long : 2*S ≤ 2^t.w

section
variable {G X : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits X]
  {t : Budget} {A : Translations G X} {g S : ℕ}

theorem Budget.Yields.small (yields : t.Yields g S) (sites : t.Allows G) :
    t.w ≤ t.unit ∧ g + 6*t.unit ≤ S ∧ g < 2^t.w := by
  have scale : t.w ≤ t.unit := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Easy.counter_costs sites).2.1
  have pieces : g + 6*t.unit ≤ S := by linarith [yields.size,Nat.le_mul_of_pos_right g t.unit_pos,t.size.zero_le]
  exact ⟨scale,pieces,by have := yields.long; have := t.unit_pos; omega⟩

theorem Easy.sum_over_scales {count : X × Word t.w → ℝ}
    (easy : Easy t (A.prod (common G (Word t.w))) g (fun _ => True) count)
    (sites : t.Allows G) (yields : t.Yields g S) :
    Splits (IsInvariantSum A (2*t.w) t.k S) g (1 / 2^(t.k + 1)) (fun _ => True)
      fun x => ∑ τ,count (x,τ) / 2^num τ := by
  obtain ⟨scale,-,pieces⟩ := yields.small sites
  refine Splits.map easy (fun piece x => ∑ τ : Word t.w,piece ((x,τ),bin _ (num τ))) (fun _ _ _ => sum_add_distrib)
    le_rfl (fun piece isSum => ?size) fun piece near x _ => ?error
  case size =>
    obtain ⟨fewer,_,_⟩ := Easy.counter_costs sites
    have atScale := isSum.comp (B := A.prod (common G (Word t.w))) (g := fun p => (p,bin _ (num p.2))) (t := 0)
      (by (refine HasCirc.mono (HasCirc.prodMk Circ.id ((Circ.bin_num ((Circ.snd Circ.id))))) ?_; exact le_rfl)) fun _ _ => rfl
    exact atScale.sum_common.mono (by (try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.mul_one]); linarith [yields.size,Nat.mul_le_mul_right (Fintype.card G) fewer])
  case error =>

    have valid (τ : Word t.w) : num τ + g*2^t.w < 2^(2*t.w) := by
      rw [Nat.two_mul,pow_add]
      linarith [num_lt τ,Nat.mul_le_mul_right (2^t.w) (show g + 1 ≤ 2^t.w from pieces)]
    have each (τ : Word t.w) := near ((x,τ),bin _ (num τ))
    simp only [fun τ => num_bin (Nat.lt_of_add_right_lt (valid τ)),valid,and_self,forall_const] at each
    refine (NearModOne.sum each).mono ?_
    rw [card_word,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,← pow_add]
    exact magnified_error (by linarith [yields.accurate,yields.error,t.unit_pos])

theorem Splits.shorten_scales {F : X → ℝ}
    (splits : Splits (IsInvariantSum A (2*t.w) t.k S) g (1 / 2^(t.k + 1)) (fun _ => True) F) (sites : t.Allows G)
    (yields : t.Yields g S) : Splits (IsInvariantSum A t.w t.k S) g (1 / 2^t.k) (fun _ => True) F := by
  obtain ⟨scale,size,pieces⟩ := yields.small sites
  have shortened (piece : X → ℝ) (isSum : IsInvariantSum A (2*t.w) t.k S piece) :
      Splits (IsInvariantSum A t.w t.k S) 1 (1 / 2^(t.w + (t.k + 1))) (fun _ => True) piece := by
    obtain ⟨short,isSum,close⟩ := isSum.truncate (w := t.w) (by omega)
    refine .single isSum fun x _ => .of_abs ((close x).trans ?_)
    rw [← mul_div_assoc,← pow_add]
    exact magnified_error (by have := yields.long; have := yields.error; omega)
  refine (splits.bind (by positivity) shortened).mono (fun _ h => h) (by omega) ?_
  have few : (g : ℝ) ≤ 2^t.w := by exact_mod_cast pieces.le
  calc _ ≤ 1 / 2^(t.k + 1) + (2 : ℝ)^t.w*(1 / 2^(t.w + (t.k + 1))) := by gcongr
    _ ≤ 1 / 2^(t.k + 1) + 1 / 2^(t.k + 1) := add_le_add le_rfl ((mul_one_div ..).trans_le (magnified_error le_rfl))
    _ = 1 / 2^t.k := by ring

end

theorem IsInvariantSum.splits_of_easy {t : Budget} {K d k n h y g S : ℕ} {F : (Word K → Word d) → ℝ}
    (isSum : IsInvariantSum (arrays _ _) t.w (k + h) (2^(n + (k + h))) F)
    (easy : t.BundlesAreEasy (dim := k) (bundles := 2^(n + 1)) (thickness := 2^h) (reads := 1) (cost := g))
    (input : 2^K*d ≤ 2^(y + (k + h))) (scale : t.w ≤ 2^y) (short : y + h + 6 ≤ n) (sites : t.Allows (Word k))
    (yields : t.Yields g S) : Splits (IsInvariantSum (arrays _ _) t.w t.k S) g (1 / 2^t.k) (fun _ => True) F := by
  obtain ⟨β,count,s,injective,size,isCount,value⟩ := isSum
  have gateSize : s ≤ 2^n := Nat.le_of_mul_le_mul_right (by rwa [← pow_add]) (Nat.two_pow_pos (k + h))
  have columns := hasColumns_input (d := d) (w := t.w) (ρ := 2^y) injective (by rwa [card_word,card_word,← pow_add])
  have bundled := (isCount.mono gateSize).bundle_of_short_columns (y := y + 1) columns (by rw [pow_succ]; omega) (by omega)
  have splits := (Easy.sum_over_scales (A := ((arrays _ _).restrict β).restrict (remaining (joinSites k h)))
    (easy _ _ count bundled) sites yields).shorten_scales sites yields
  rw [funext value]
  exact splits.mono (fun _ piece => .of_restrict injective (.of_restrict (remaining_injective _) piece)) le_rfl le_rfl

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G K H J Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] [Bits Δ] {p m κ : ℕ}

theorem Reads.exists_lookup {f : Δ → ℝ} (h : Reads p f) (values : ∀ δ,HasHeight 0 (f δ)) :
    ∃ (address : Δ → Word p) (table : Word p → F2 × F2),
      HasCirc address 0 ∧ ∀ δ,f δ = signedValue (table (address δ)) := by
  obtain ⟨address,table,wiring,value⟩ := h.exists_table
  refine ⟨address,fun x => Function.invFun signedValue (table x),wiring,fun δ => ?_⟩
  simp only [← value,Function.invFun_eq ((values δ).exists_signedValue.imp fun _ => Eq.symm)]

abbrev finalSites (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (φ : Word m × K ≃+ G) : K →+ H × G :=
  (remaining (AddEquiv.refl (H × G))).comp (remaining φ)

set_option synthInstance.maxSize 4096 in
theorem exists_lookup_calls (A : Translations G Δ) (φ : Word m × K ≃+ G) {table : J → Δ → (H → F2) → ℝ} {r : ℕ}
    (reads : ∀ j,Reads r (table j)) (values : ∀ j δ y,HasHeight 0 (table j δ y)) (room : r + Fintype.card H ≤ p) :
    ∃ calls : Δ × (H × G → J → F2) → K → J → (Word p → F2 × F2) × (Word m → Word p),HasCirc calls 0 ∧
      (∀ a x,calls (((A.restrict (remaining φ)).prod ((arrays _ _).restrict (finalSites H φ))).act a x) =
        (arrays K _).act a (calls x)) ∧
      ∀ δ Y,(∏ a,∏ j,table j (A.act a δ) fun f => Y (f,a) j) = ∏ b,∏ j,lookups p m (calls (δ,Y) b j) := by
  have short (j : J) : Reads p fun x : Δ × (H → F2) => table j x.1 x.2 :=
    have data := (reads j).comp (Circ.fst (Circ.id (α := Δ × (H → F2))))
    have bundle := (Reads.all fun y : H → F2 => y).comp (Circ.snd (Circ.id (α := Δ × (H → F2))))
    ((data.pair bundle).map fun x => x.1 x.2).mono (by (try simp only [Complexity.len_F2,Complexity.len_fun,Nat.mul_one]); omega)
  choose address entries wiring lookedUp using fun j => (short j).exists_lookup fun x => values j x.1 x.2
  refine ⟨fun x b j => (entries j,fun i => address j (A.act (φ (i,b)) x.1,fun f => x.2 (f,φ (i,b)) j)),by (refine HasCirc.mono (HasCirc.pi_const fun i => (HasCirc.pi_const fun i_1 => (HasCirc.prodMk ((Circ.const (entries i_1))) ((HasCirc.pi_const fun i_2 => (HasCirc.comp (wiring i_1) ((HasCirc.prodMk ((circ (A := A) (a := φ (i_2,i)) (Circ.fst (Circ.id (α := Δ × (H × G → J → F2)))))) ((HasCirc.pi_const fun i_3 => (Circ.entry ((Circ.entry ((Circ.snd Circ.id)) (i_3,φ (i_2,i)))) i_1))))))))))) ?_; ((try simp only [Superlinear.card_word,Nat.add_zero,Nat.mul_zero]) <;> try omega)),
    fun a x => ?_,fun δ Y => ?_⟩
  · have : finalSites H φ a = (0,φ (0,a)) := rfl
    simp [this,← map_add]
  · rw [← φ.toEquiv.prod_comp,Fintype.prod_prod_type,prod_comm]
    refine prod_congr rfl fun b _ => prod_comm.trans ?_
    exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => lookedUp j (_,_)

set_option synthInstance.maxSize 4096 in
theorem HasOverheadInBulk.back_to_gates (cheap : HasOverheadInBulk (lookups p m) (p*2^m) κ) :
    ∃ c,∀ (k l n : ℕ) (Δ : Type) [Bits Δ] (A : Translations (Word (k + m)) Δ) (F : Δ → ℝ),
      IsBundledSum A l n l F → 4*l ≤ p → 2^(c + k) ≤ n →
      ∃ F',IsArraySum (A.restrict (remaining (joinSites k m))) F' ((κ + 2)*(p*2^m*n)) ∧
        ∀ δ,|F δ - F' δ| ≤ 1 / 2^(l*n*2^(k + m)) := by
  obtain ⟨c,cheap⟩ := cheap
  refine ⟨c,?_⟩
  rintro k l n Δ _ A F ⟨H,J,_,_,_,_,_,Φ,table,thickness,few,count,reads,values,value⟩ short many
  obtain ⟨calls,wiring,commutes,product⟩ := exists_lookup_calls (p := p) A (joinSites k m) reads values (by omega)
  obtain ⟨Ψ,isSum,close⟩ := cheap (Word k) J n few (by rwa [card_word,← pow_add])
  have injective : Function.Injective (finalSites H (joinSites k m)) :=
    (remaining_injective (AddEquiv.refl (H × Word (k + m)))).comp (remaining_injective (joinSites k m))
  have index : Fintype.card (H × Word (k + m)) = l*2^m*Fintype.card (Word k) := by
    rw [Fintype.card_prod,card_word,card_word,pow_add]
    rw [thickness]
    ring
  refine ⟨fun δ => ∑ Y,Φ Y*Ψ (calls (δ,Y)),?size,fun δ => ?error⟩
  case size =>

    have tables := isSum.comp wiring commutes
    have terms := ((count.isArraySum.restrict injective index).comp (Circ.snd Circ.id) (by intros; rfl)).mul tables
    refine (terms.sum_larger injective index).mono ?_
    have n0 : 0 < n := (Nat.two_pow_pos _).trans_le many
    have positions : 0 < l*2^m := Nat.mul_pos (thickness ▸ Fintype.card_pos) (Nat.two_pow_pos m)
    simp only [len_fun,len_F2,Nat.mul_one]
    linarith [Nat.mul_le_mul_right (2^m*n) short,Nat.mul_le_mul_left (l*2^m) few,
      Nat.le_mul_of_pos_right (l*2^m) n0]
  case error =>

    rw [value]
    refine error_of_sum (a := 2*(l*n*2^(k + m))) (fun Y => ?_) ?_
    · rw [product,abs_sub_comm]
      refine (count.height Y).error_of_mul (close _) ?_
      rw [index,card_word,pow_add]
      linarith [Nat.mul_le_mul_right (2^m*n*2^k) short,Nat.zero_le (l*(2^m*n*2^k))]
    · rw [len_fun,len_fun,len_F2,index,card_word,pow_add]
      linarith [Nat.mul_le_mul_left (l*2^m*2^k) few]

structure Budget.PaysFor (t : Budget) (m n h price : ℕ) : Prop where
  sites : t.Allows (Word (t.k + m))

  size : 2^(price + n + (t.k + m)) ≤ t.size

  scale : t.size ≤ 2^t.w

  accuracy : t.accuracy ≤ 2^(h + n + (t.k + m))

theorem HasOverheadInBulk.bundlesAreEasy {j : ℕ} (cheap : HasOverheadInBulk (lookups p m) (p*2^m) (2^j)) :
    ∃ c,∀ (t : Budget) (n h P : ℕ),2^(h + 2) ≤ p → p ≤ 2^P → c + t.k ≤ n → t.PaysFor m n h (j + 2 + P) →
      t.BundlesAreEasy (dim := t.k + m) (bundles := 2^n) (thickness := 2^h) (reads := 2^h) (cost := 18) := by
  obtain ⟨c,toGates⟩ := cheap.back_to_gates
  refine ⟨c,fun t n h P low high many ⟨sites,size,scale,accuracy⟩ Δ _ A F bundled => ?_⟩
  obtain ⟨F',⟨e,he,isCount⟩,close⟩ :=
    toGates t.k _ _ Δ A F bundled (by rw [pow_add] at low; omega) (two_pow_le many)
  have small : (2^j + 2)*(p*2^m*2^n)*2^t.k ≤ t.size :=
    have : 2^j + 2 ≤ 2^(j + 2) := by have := Nat.two_pow_pos j; rw [pow_add]; omega
    calc _ ≤ 2^(j + 2)*(2^P*2^m*2^n)*2^t.k := by gcongr
      _ ≤ t.size := le_trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) size
  rw [card_word] at he

  have counted := Easy.of_count (t := t) (remaining_injective _) sites isCount small
  refine (counted.div_two_pow (g' := 1) (e := e) sites (by omega)).approx fun δ => ?_
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact (close δ).trans (smaller_error (accuracy.trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)))))

end Superlinear
end

noncomputable section
namespace Superlinear
open Filter
variable {a b c : ℕ}

theorem Stage.iterate (stage : Stage a b c) {t : Budget} {k m m' h H r g : ℕ} (J : ℕ)
    (thickness : h + b*J = H) (bits : k + m' + H + J = k + a*J + m + h) (reads : H ≤ r) (cost : H ≤ g)
    (thick : c ≤ h) (many : k + 2*(a*J) + H + c ≤ m') (affords : t.Affords (k + a*J) (2^(m + c)))
    (counters : t.unit*2^(3*H) ≤ 2^t.w) (accuracy : t.accuracy ≤ 2^(k + m' + H - c))
    (last : t.BundlesAreEasy (dim := k) (bundles := 2^m') (thickness := 2^H) (reads := c^J*r) (cost := g)) :
    t.BundlesAreEasy (dim := k + a*J) (bundles := 2^m) (thickness := 2^h) (reads := r) (cost := c^J*g) := by
  have slow := stage.thickening_lt
  have c0 : 0 < c := by omega
  induction J generalizing m h r with
  | zero =>
    obtain rfl : h = H := by omega
    obtain rfl : m = m' := by omega
    simpa using last
  | succ J ih =>
    rw [Nat.mul_succ] at thickness bits many affords ⊢
    have others := ih (m := m + a - (b + 1)) (h := h + b) (r := c*r) (by omega) (by omega)
      (reads.trans (Nat.le_mul_of_pos_left r c0)) (by omega) (by omega) affords.fewer
      (by rwa [← Nat.mul_assoc,← Nat.pow_succ])
    have fits : t.Fits c (k + a*J + a) m h :=
      { thick
        many := by omega
        affords := affords.fewer
        counters := (Nat.mul_le_mul_left _ two_pow_le).trans counters
        accuracy := accuracy.trans two_pow_le }
    rw [← Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
    have := Nat.le_mul_of_pos_left g (Nat.pow_pos (n := J) c0)
    exact stage.halves fits (by omega) (by omega) (by omega) others

theorem exists_thickness (b c : ℕ) {J : ℕ} (J0 : 0 < J) (slack : (b + c + 4)*J ≤ 2^J) :
    ∃ h H B,h + b*J = H ∧ (b + c + 4)*J = H + 2 ∧ c^J*H ≤ 2^B ∧ B + 3*J = h + 2 := by
  obtain ⟨h,hh⟩ : ∃ h,h + 2 = c*J + 4*J := ⟨c*J + 4*J - 2,by omega⟩
  simp only [Nat.add_mul] at slack ⊢
  refine ⟨h,_,c*J + J,rfl,by omega,?_,by omega⟩
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by omega)

theorem exists_input_exponent {Z input w k σ : ℕ} (short : 2^Z*(input + w*4^k) ≤ 2^σ) (w0 : 0 < w) :
    ∃ y,σ = Z + (y + 2*k) ∧ input ≤ 2^(y + 2*k) ∧ w ≤ 2^y := by
  rw [show 4^k = 2^(2*k) by rw [pow_mul]; rfl] at short
  have sites : 2^(Z + 2*k) ≤ 2^σ := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ w0).trans (Nat.le_add_left _ _))).trans short
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 sites
  obtain ⟨y,hy⟩ : ∃ y,σ = Z + (y + 2*k) := ⟨σ - (Z + 2*k),by omega⟩
  rw [hy,pow_add 2 Z] at short
  have both := Nat.le_of_mul_le_mul_left short (Nat.two_pow_pos Z)
  exact ⟨y,hy,by omega,Nat.le_of_mul_le_mul_right (by rw [← pow_add]; omega) (Nat.two_pow_pos (2*k))⟩

theorem Stage.halving (stage : Stage a b c) {p m J : ℕ} (steps : StepsTo p (b + c + 4) (3*(b + c + 4)) J)
    (cheap : HasOverheadInBulk (lookups p m) (p*2^m) (2^(J - 3*(b + c + 4)))) : ∃ a c,Halving a c := by
  obtain ⟨low,high,many,slack⟩ := steps
  obtain ⟨c₁,lookups⟩ := cheap.bundlesAreEasy
  obtain ⟨h,H,B,thickness,top,bookkeeping,thin⟩ :=
    exists_thickness b c (by omega : 0 < J) ((Nat.mul_le_mul_right J (by omega)).trans slack)
  rw [Nat.mul_succ] at high
  rw [top] at low high
  clear top slack

  obtain ⟨Z,hZ⟩ : ∃ Z,Z = 2*(m + a*J) + 4*H + c₁ + 20 := ⟨_,rfl⟩
  refine ⟨m + a*J + h,2^Z,fun K d w k σ F short long isSum => ?_⟩
  replace long : σ + Z < w := (Nat.add_lt_add_left Nat.lt_two_pow_self σ).trans_le long
  obtain ⟨y,hy,input,scale⟩ := exists_input_exponent short (by omega)
  clear short

  obtain ⟨n,hn⟩ : ∃ n,n + (k + m + a*J + h) = σ + 1 := ⟨σ + 1 - (k + m + a*J + h),by omega⟩
  obtain ⟨n',hn'⟩ : ∃ n',k + m + n' + H + J = σ + 2 := ⟨σ + 2 - (k + m + H + J),by omega⟩
  obtain ⟨half,hσ⟩ : ∃ half,σ = half + 1 := ⟨σ - 1,by omega⟩

  let t : Budget :=
    { k,w
      size := 2^half
      unit := 2^(n + 1 + c + (k + m + a*J))
      accuracy := 2^(k + m + n' + H - c)
      unit_pos := Nat.two_pow_pos _
      w_pos := by omega }
  have sites : t.Allows (Word (k + m + a*J)) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)).trans ?_
    rw [card_word]
    ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))
  have yields : t.Yields (c^J*H) (2^σ) :=
    have total : (c^J*H + 6)*t.unit ≤ 2^B*2^3*2^(n + 1 + c + (k + m + a*J)) :=
      Nat.mul_le_mul_right _ (by linarith only [bookkeeping,Nat.two_pow_pos B])
    { size := (Nat.add_le_add_left (total.trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)))) _).trans (hσ ▸ (Nat.two_pow_succ half).ge)
      accurate := total.trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)))
      error := Nat.lt_two_pow_self.trans_le (two_pow_le (a := k))
      long := show 2^1*_ ≤ 2^w by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)) }

  have last := lookups t n' H _ low high.le (show c₁ + k ≤ n' by omega)
    { sites := sites.fewer (k' := k + m)
      size := by dsimp only [t]; ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))
      scale := two_pow_le (b := w)
      accuracy := by dsimp only [t]; ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)) }

  have first := stage.iterate (t := t) (k := k + m) (m := n + 1) (m' := n') (r := H) (g := H) J thickness
    (bits := by omega) (reads := le_rfl) (cost := le_rfl) (thick := by omega) (many := by omega)
    (affords := ⟨sites,(pow_add ..).ge⟩) (counters := by dsimp only [t]; ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) (accuracy := le_rfl)
    (last.mono le_rfl (bookkeeping.trans two_pow_le) (by omega))

  rw [← hn,← Nat.add_assoc k,← Nat.add_assoc k] at isSum
  have splits := isSum.splits_of_easy (t := t) (y := y + k) (first.mono le_rfl (by omega) le_rfl)
    (input.trans two_pow_le) (scale.trans two_pow_le) (by omega) sites yields
  exact splits.mono (fun _ piece => piece) (bookkeeping.trans two_pow_le) le_rfl

end Superlinear
end

-- 把局部和改写为网络收缩。配对交叉线路并降低网络能量。
noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

section

variable {H U : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype U] [DecidableEq U]
  (next : Equiv.Perm (U × Option (Fin 3))) (jump : U × Option (Fin 3) → H × G)
  (table : U → Δ → (Option (Fin 3) → H → F2) → ℝ)

abbrev slotNetwork : Network G Δ where
  Node := U
  Wire := U × Option (Fin 3)
  node i := if i.2 then (next.symm i.1).1 else i.1.1
  offset i := if i.2 then (jump (next.symm i.1)).2 else 0
  load _ _ := Fintype.card H
  tensor u δ z :=
    (ind (∀ i f,wireBits H (z (next (u,i),true)) (f + (jump (u,i)).1) = wireBits H (z ((u,i),false)) f)) *
      table u δ fun i => wireBits H (z ((u,i),false))
  tensor_local u δ z z' same := by
    simp only [fun i => same (next (u,i),true) (by simp),fun i => same ((u,i),false) (by simp)]

theorem slotNetwork_degree : (slotNetwork next jump table).DegreeAtMost 8 := fun u => by
  let wireEnd (x : Option (Fin 3) × Bool) := (if x.2 then next (u,x.1) else (u,x.1),x.2)
  refine (card_le_card (t := univ.image wireEnd) ?_).trans (card_image_le.trans (by simp))
  rintro ⟨p,side⟩ here
  obtain rfl := (mem_filter.1 here).2
  exact mem_image.2 ⟨(if side then (next.symm p).2 else p.2,side),mem_univ _,by cases side <;> simp [wireEnd]⟩

theorem slotNetwork_tame {r : ℕ} (reads : ∀ u,Reads r (table u)) (values : ∀ u δ y,HasHeight 0 (table u δ y)) :
    (slotNetwork next jump table).Tame (Fintype.card H) r 8 where
  degree := slotNetwork_degree next jump table
  load_le _ _ := Nat.le_mul_of_pos_left _ (by omega)
  load_reads _ := .const _
  tensor_reads u := ((reads u).mono (by omega)).determines fun δ δ' same => by simp only [same]
  height u δ _ := ((HasHeight.ind (h := 0) _).mul (values u δ _)).mono (Nat.zero_le _)

theorem slotNetwork_contraction (A : Translations G Δ) (δ : Δ) : (slotNetwork next jump table).contraction A δ =
    ∑ Z : H × G → U × Option (Fin 3) → F2,
      (ind (Consistent next jump Z))*∏ a,∏ u,table u (A.act a δ) fun i f => Z (f,a) (u,i) := by
  rw [Network.contraction_static _ A H fun _ _ => rfl]
  refine Fintype.sum_equiv ⟨fun Z x p => Z (p,x.2) x.1,fun Z e f => Z (f,e.2) e.1,fun _ => rfl,fun _ => rfl⟩ _ _
    fun Z => ?_
  simp only [wireBits_wireNumber,ite_true,Bool.false_eq_true,ite_false,add_zero,Equiv.symm_apply_apply,
    prod_mul_distrib,prod_ind]
  exact congrArg (·*_) (ind_congr ⟨fun h x p => h x.2 p.1 p.2 x.1,fun h a u i f => h (f,a) (u,i)⟩)

end

theorem IsBundledSum.exists_network {A : Translations G Δ} {l n r : ℕ} {F : Δ → ℝ} (h : IsBundledSum A l n r F) :
    ∃ N : Network G Δ,Fintype.card N.Node ≤ 3*n + 2 ∧ N.IsStatic l ∧ N.Tame l r 8 ∧ F = N.contraction A := by
  obtain ⟨H,J,_,_,_,_,_,Φ,table,rfl,few,count,reads,values,value⟩ := h

  let slot : J ⊕ Fin (2*n + 2) × Option (Fin 3) ↪ (J ⊕ Fin (2*n + 2)) × Option (Fin 3) :=
    ⟨Sum.elim (fun j => (.inl j,none)) fun x => (.inr x.1,x.2),by rintro (x | x) (y | y) <;> simp [Prod.ext_iff]⟩
  obtain ⟨gate,next,jump,cells⟩ := count.cells slot (by simp)

  let tensor : J ⊕ Fin (2*n + 2) → Δ → (Option (Fin 3) → H → F2) → ℝ :=
    Sum.elim (fun j δ y => table j δ (y none)) fun q _ y => ∏ f,signedValue (gate q fun i => y (some i) f)
  have tensorReads : ∀ u,Reads r (tensor u)
    | .inl j => (reads j).map fun t (y : Option (Fin 3) → H → F2) => t (y none)
    | .inr _ => (Reads.const ()).determines fun _ _ _ => rfl
  have tensorValues : ∀ u δ y,HasHeight 0 (tensor u δ y)
    | .inl j,_,_ => values _ _ _
    | .inr _,_,_ => HasHeight.prod (h := 0) fun _ _ => hasHeight_signedValue _
  refine ⟨slotNetwork next jump tensor,by simp; omega,fun _ _ => rfl,
    slotNetwork_tame next jump tensor tensorReads tensorValues,funext fun δ => ?_⟩
  rw [value,cells,slotNetwork_contraction]
  refine sum_congr rfl fun Z _ => congrArg _ ?_
  rw [mul_comm,Fintype.prod_prod_type,prod_comm (s := (univ : Finset H)),← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum_type,prod_comm (s := (univ : Finset H))]
  rfl

theorem bundles_are_networks : BundlesAreNetworks := by
  intro f k n g n0 easy Δ _ A F bundled
  obtain ⟨N,few,static,tame,rfl⟩ := bundled.exists_network
  exact easy Δ A N (by omega) (tame.degree.mono (by omega)) static (tame.mono (by omega))

end Superlinear
end

noncomputable section
namespace Superlinear.Crossing
open Finset

def newton (c : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ range (j + 1),j.choose i*c i

theorem abs_newton_le {c : ℕ → ℤ} {b : ℤ} (small : ∀ i,|c i| ≤ b) (j : ℕ) : |newton c j| ≤ 2^j*b :=
  calc _ ≤ ∑ i ∈ range (j + 1),|j.choose i*c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (j + 1),j.choose i*b := sum_le_sum fun i _ => by grw [abs_mul,Nat.abs_cast,small]
    _ = 2^j*b := by rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

def antidifference (x : ℤ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => x
  | i + 1 => c i

theorem newton_antidifference_succ (x : ℤ) (c : ℕ → ℤ) (j : ℕ) :
    newton (antidifference x c) (j + 1) = newton (antidifference x c) j + newton c j :=
  sum_choose_succ_mul (fun i _ => antidifference x c i) j

theorem exists_constant_term {c : ℕ → ℤ} {b : ℤ} (small : ∀ i,|c i| ≤ b) (low : ℕ) (value : ℤ) :
    ∃ x,|x| ≤ |value| + 2^low*b ∧ newton (antidifference x c) low = value := by
  have linear (x : ℤ) (j : ℕ) : newton (antidifference x c) j = x + newton (antidifference 0 c) j := by
    induction j with
    | zero => simp [newton,antidifference]
    | succ j ih => rw [newton_antidifference_succ,newton_antidifference_succ,ih,add_assoc]
  have small : ∀ i,|antidifference 0 c i| ≤ b
    | 0 => abs_zero.trans_le ((abs_nonneg _).trans (small 0))
    | i + 1 => small i
  refine ⟨value - newton (antidifference 0 c) low,?_,by rw [linear,sub_add_cancel]⟩
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_newton_le small low))

theorem interpolate_sign (low D : ℕ) (s : ℤ) : ∃ c : ℕ → ℤ,
    (∀ i,D ≤ i → c i = 0) ∧ (∀ i,|c i| ≤ 2^((low + 2)*D)*|s|) ∧
    ∀ j < D,newton c (low + j) = s*(-1)^(low + j) := by
  induction D generalizing s with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ D ih =>

    obtain ⟨c,degree,small,differences⟩ := ih (-2*s)
    obtain ⟨x,constant,first⟩ := exists_constant_term small low (s*(-1)^low)
    refine ⟨antidifference x c,?degree,?size,fun j => ?agrees⟩
    case degree =>
      rintro (_ | i) high
      exacts [by omega,degree i (by omega)]
    case size =>
      rw [abs_mul (-2),show |(-2 : ℤ)| = 2 by decide] at small constant
      rw [abs_mul,abs_neg_one_pow,mul_one] at constant
      rw [show (2 : ℤ)^((low + 2)*(D + 1))*|s| = 2*(2^low*(2^((low + 2)*D)*(2*|s|))) by ring]
      have grows {y : ℤ} (nonneg : 0 ≤ y) (n : ℕ) : y ≤ 2^n*y :=
        le_mul_of_one_le_left nonneg (one_le_pow₀ (by decide))
      have nonneg := abs_nonneg s
      have old := grows (y := 2*|s|) (by omega) ((low + 2)*D)
      generalize (2 : ℤ)^((low + 2)*D)*(2*|s|) = b at small constant old ⊢
      have new := grows (y := b) (by omega) low
      rintro (_ | i)
      exacts [constant.trans (by omega),(small i).trans (by omega)]
    case agrees =>
      induction j with
      | zero => exact fun _ => first
      | succ j ih =>
        intro inside
        rw [← Nat.add_assoc,newton_antidifference_succ,ih (by omega),differences j (by omega)]
        ring

end Superlinear.Crossing
end

noncomputable section
namespace Superlinear.Crossing
open Finset
variable {T : Type} {N : ℕ}

def expansion (f : ℕ → ℤ) (α β : Fin N → ℤ) : ℤ := ∑ S : Finset (Fin N),f #S*((∏ i ∈ S,α i)*∏ i ∈ Sᶜ,β i)

theorem expansion_add (f g : ℕ → ℤ) (α β : Fin N → ℤ) :
    expansion (fun j => f j + g j) α β = expansion f α β + expansion g α β := by
  simp only [expansion,add_mul,sum_add_distrib]

theorem expansion_pow (t : ℤ) (α β : Fin N → ℤ) : expansion (t^·) α β = ∏ i,(t*α i + β i) := by
  simp only [expansion,Fintype.prod_add,prod_mul_distrib,prod_const,mul_assoc]

theorem expansion_newton (c : ℕ → ℤ) (α β : Fin N → ℤ) :
    expansion (newton c) α β = expansion c α fun i => α i + β i := by
  have subsets (S : Finset (Fin N)) : newton c #S = ∑ R ∈ S.powerset,c #R := by
    simp only [newton,sum_powerset_apply_card,nsmul_eq_mul]
  have supersets (R : Finset (Fin N)) :
      (∏ i ∈ R,α i)*∏ i ∈ Rᶜ,(α i + β i) = ∑ S with R ⊆ S,(∏ i ∈ S,α i)*∏ i ∈ Sᶜ,β i :=
    calc _ = ∏ i,(α i + if i ∉ R then β i else 0) := by
          rw [← prod_mul_prod_compl R]
          congr 1 <;> exact prod_congr rfl (by simp +contextual)
      _ = _ := by
          simp only [Fintype.prod_add,prod_ite_zero,sum_filter,mul_ite,mul_zero,mem_compl,not_imp_not,subset_iff]
  simp only [expansion,subsets,supersets,sum_mul,mul_sum]
  exact sum_comm' (by simp)

def marks (marked : T → Bool) (word : Fin N → T) : ℕ := #{i | marked (word i)}

theorem marks_add_unmarked (marked : T → Bool) (word : Fin N → T) : marks marked word + marks (!marked ·) word = N := by
  simpa [marks] using card_filter_add_card_filter_not (s := univ) fun i => marked (word i)

variable [Fintype T]

theorem sum_words (marked : T → Bool) (f : ℕ → ℤ) (W : Fin N → T → ℤ) :
    ∑ word : Fin N → T,f (marks marked word)*∏ i,W i (word i) =
      expansion f (fun i => ∑ x,if marked x then W i x else 0) fun i => ∑ x,if marked x then 0 else W i x := by

  let positions (word : Fin N → T) : Finset (Fin N) := {i | marked (word i)}
  rw [← sum_fiberwise univ positions]
  refine sum_congr rfl fun S _ => ?_
  calc _ = ∑ word with positions word = S,f #S*∏ i,W i (word i) :=
        sum_congr rfl fun word member => by rw [← (mem_filter.1 member).2,marks]
    _ = f #S*∏ i,∑ x with marked x ↔ i ∈ S,W i x := by
        rw [prod_univ_sum,mul_sum]
        exact sum_congr (by simp [positions,Finset.ext_iff]) fun _ _ => rfl
    _ = _ := by
        rw [← prod_mul_prod_compl S]
        congr 2 <;> exact prod_congr rfl (by simp +contextual [sum_ite])

theorem few_words (marked : T → Bool) (e total a : ℕ) {S : Finset (Fin N → T)}
    (many : ∀ word ∈ S,a ≤ marks marked word) (alphabet : (∑ x,2^(e*if marked x then 1 else 0)) = total) :
    #S*2^(e*a) ≤ total^N :=
  calc _ ≤ ∑ word ∈ S,2^(e*marks marked word) :=
        card_nsmul_le_sum _ _ _ fun word h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left e (many word h))
    _ ≤ ∑ word : Fin N → T,2^(e*marks marked word) := sum_le_sum_of_subset (subset_univ S)
    _ = total^N := by
        rw [← alphabet,Fintype.sum_pow]
        simp only [marks,card_filter,mul_sum,prod_pow_eq_pow_sum]

theorem le_two_pow_of_log (p q : ℕ) {n b total r : ℕ} (bound : n*2^b ≤ total^N)
    (log : total^q ≤ 2^p ∧ q ≠ 0) (exponents : p*N ≤ (r + b)*q) : n ≤ 2^r := by
  refine Nat.le_of_mul_le_mul_right (bound.trans ((Nat.pow_le_pow_iff_left log.2).1 ?_)) (Nat.two_pow_pos b)
  calc (total^N)^q = (total^q)^N := pow_right_comm _ _ _
    _ ≤ 2^(p*N) := (Nat.pow_le_pow_left log.1 N).trans (pow_mul 2 p N).ge
    _ ≤ 2^((r + b)*q) := Nat.pow_le_pow_right two_pos exponents
    _ = (2^r*2^b)^q := by rw [pow_mul,pow_add]

end Superlinear.Crossing
end

noncomputable section
namespace Superlinear
open Finset

def Sends {X Y : Type} (r height : ℕ) (Ψ : X → Y → ℝ) : Prop :=
  ∃ (f : X → ℕ → ℝ) (g : Y → ℕ → ℝ),(∀ x z,HasHeight height (f x z)) ∧ (∀ y z,HasHeight height (g y z)) ∧
    ∀ x y,Ψ x y = ∑ z ∈ range (2^r),f x z*g y z

theorem Sends.of_sum {X Y T : Type} [Fintype T] {r height : ℕ} {f : X → T → ℤ} {g : Y → T → ℤ} {S : Finset T}
    (few : S.card ≤ 2^r) (support : ∀ x,∀ t ∉ S,f x t = 0) (f_small : ∀ x t,|f x t| ≤ 2^height)
    (g_small : ∀ y t,|g y t| ≤ 2^height) : Sends r height fun x y => ((∑ t,f x t*g y t : ℤ) : ℝ) := by

  let listed (u : T → ℤ) (z : ℕ) : ℝ := if h : z < S.card then u (S.equivFin.symm ⟨z,h⟩) else 0
  have heights {u : T → ℤ} (small : ∀ t,|u t| ≤ 2^height) (z : ℕ) : HasHeight height (listed u z) := by
    simp only [listed]
    split_ifs
    exacts [⟨⟨_,rfl⟩,by exact_mod_cast small _⟩,.zero]
  refine ⟨fun x => listed (f x),fun y => listed (g y),fun x => heights (f_small x),fun y => heights (g_small y),
    fun x y => ?_⟩
  calc _ = ((∑ t ∈ S,f x t*g y t : ℤ) : ℝ) := by
        rw [sum_subset (subset_univ S) fun t _ outside => by simp [support x t outside]]
    _ = ∑ z ∈ range S.card,listed (f x) z*listed (g y) z := by
        rw [← sum_coe_sort S,← S.equivFin.symm.sum_comp,← Fin.sum_univ_eq_sum_range]
        simp [listed]
    _ = _ := sum_subset (range_mono few) fun z _ padding => mul_eq_zero_of_left (dif_neg (by simpa using padding)) _

namespace Crossing

def α (a a' b b' : Bool) : ℤ := (a.toInt - b'.toInt)*(a'.toInt - b.toInt)

def β (a a' b b' : Bool) : ℤ := 2*(a == a' && b == b').toInt - α a a' b b'

theorem one_bit : ∀ a a' b b' : Bool,β a a' b b' - α a a' b b' = if a = b ∧ a' = b' then 2 else 0 := by decide

def top : Option (Bool × Bool) → Bool → Bool → ℤ
  | none,a,a' => 2*(a == a').toInt
  | some value,a,a' => (value == (a,a')).toInt

def bottom : Option (Bool × Bool) → Bool → Bool → ℤ
  | none,b,b' => (b == b').toInt
  | some value,b,b' => α value.1 value.2 b b'

theorem top_bottom (a a' b b' : Bool) :
    (∑ t,if Option.isSome t then top t a a'*bottom t b b' else 0) = α a a' b b' ∧
    (∑ t,if Option.isSome t then 0 else top t a a'*bottom t b b') = α a a' b b' + β a a' b b' := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  revert a a' b b'
  decide

def side (factor : ℤ) : Bool × Bool → Bool → Bool → ℤ
  | (true,true),x,y => x.toInt - y.toInt
  | (true,false),x,y => (x != y).toInt
  | (false,value),x,y => factor*(x == value && y == value).toInt

def isAlpha (t : Bool × Bool) : Bool := t.1 && t.2

theorem left_right (a a' b b' : Bool) :
    (∑ t,if isAlpha t then side 2 t a b'*side 1 t a' b else 0) = α a a' b b' ∧
    (∑ t,if isAlpha t then 0 else side 2 t a b'*side 1 t a' b) = β a a' b b' := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  revert a a' b b'
  decide

variable {T : Type} {N : ℕ} {c : ℕ → ℤ}

def bitwise (f : T → Bool → Bool → ℤ) (x : ℕ × ℕ) (word : Fin N → T) : ℤ :=
  ∏ i,f (word i) (x.1.testBit i) (x.2.testBit i)

variable (N c) in

def firstSum (x y : ℕ × ℕ) : ℤ :=
  ∑ word : Fin N → _,c (marks Option.isSome word)*bitwise top x word*bitwise bottom y word

variable (c) in

def signError (j : ℕ) : ℤ := (-1)^j - newton c j

variable (N c) in

def secondSum (x y : ℕ × ℕ) : ℤ :=
  ∑ word : Fin N → _,signError c (marks isAlpha word)*bitwise (side 2) x word*bitwise (side 1) y word

theorem bits_eq_iff {x y : ℕ} (hx : x < 2^N) (hy : y < 2^N) : (∀ i : Fin N,x.testBit i = y.testBit i) ↔ x = y := by
  refine ⟨fun same => ?_,fun same _ => same ▸ rfl⟩
  rw [← Nat.mod_eq_of_lt hx,← Nat.mod_eq_of_lt hy]
  exact Nat.eq_of_testBit_eq fun i => by by_cases hi : i < N <;> simp [hi,fun hi => same ⟨i,hi⟩]

theorem firstSum_add_secondSum {a a' b b' : ℕ} (ha : a < 2^N) (ha' : a' < 2^N) (hb : b < 2^N) (hb' : b' < 2^N) :
    firstSum N c (a,a') (b,b') + secondSum N c (a,b') (a',b) = if a = b ∧ a' = b' then 2^N else 0 :=
  let αs (i : Fin N) := α (a.testBit i) (a'.testBit i) (b.testBit i) (b'.testBit i)
  let βs (i : Fin N) := β (a.testBit i) (a'.testBit i) (b.testBit i) (b'.testBit i)
  have first : firstSum N c (a,a') (b,b') = expansion (newton c) αs βs := by
    simp only [firstSum,mul_assoc,bitwise,← prod_mul_distrib]
    rw [sum_words _ c fun i t => top t (a.testBit i) (a'.testBit i)*bottom t (b.testBit i) (b'.testBit i)]
    simp only [top_bottom,expansion_newton,αs,βs]
  have second : secondSum N c (a,b') (a',b) = expansion (signError c) αs βs := by
    simp only [secondSum,mul_assoc,bitwise,← prod_mul_distrib]
    rw [sum_words _ _ fun i t => side 2 t (a.testBit i) (b'.testBit i)*side 1 t (a'.testBit i) (b.testBit i)]
    simp only [left_right,αs,βs]
  calc _ = expansion ((-1)^·) αs βs := by
        rw [first,second,← expansion_add]
        simp only [signError,add_sub_cancel]
    _ = ∏ i,(βs i - αs i) := by simp only [expansion_pow,neg_one_mul,neg_add_eq_sub]
    _ = _ := by
        simp only [αs,βs,one_bit,Fintype.prod_ite_zero,Fin.prod_const,forall_and,bits_eq_iff ha hb,
          bits_eq_iff ha' hb']

abbrev Typical (N j : ℕ) : Prop := 3*N / 16 ≤ j ∧ j ≤ 21*N / 64

abbrev width (N : ℕ) : ℕ := 21*N / 64 + 1 - 3*N / 16

variable (N c) in

structure Interpolates : Prop where
  degree : ∀ i,width N ≤ i → c i = 0
  small : ∀ i,|c i| ≤ 2^(2*(N + 1)^2)
  agrees : ∀ j,Typical N j → signError c j = 0

theorem exists_interpolates (N : ℕ) : ∃ c,Interpolates N c := by
  obtain ⟨c,degree,small,agrees⟩ := interpolate_sign (3*N / 16) (width N) 1
  refine ⟨c,degree,fun i => (small i).trans ?_,fun j typical => ?_⟩
  · rw [abs_one,mul_one,sq,← Nat.mul_assoc]
    exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul (by omega) (by unfold width; omega))
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le typical.1
    rw [signError,agrees i (by unfold width; omega),one_mul,sub_self]

theorem card_low_degree (N : ℕ) :
    #{word : Fin N → Option (Bool × Bool) | marks Option.isSome word < width N} ≤ 2^(57*N / 64 + 11) := by
  unfold width
  refine le_two_pow_of_log 83 16 (few_words (!·.isSome) (e := 5) (total := 36) (N - (21*N / 64 + 1 - 3*N / 16))
    (fun word low => ?_) (by simp [Fintype.sum_option])) (by decide) (by omega)
  have := And.intro (mem_filter.1 low).2 (marks_add_unmarked Option.isSome word)
  omega

theorem card_atypical (N : ℕ) :
    #{word : Fin N → Bool × Bool | ¬Typical N (marks isAlpha word)} ≤ 2^(511*N / 256 + 2) := by

  have tooFew : #{word : Fin N → Bool × Bool | marks isAlpha word < 3*N / 16} ≤ 2^(511*N / 256 + 1) := by
    refine le_two_pow_of_log 719 256 (few_words (!isAlpha ·) (e := 1) (total := 7) (N - 3*N / 16)
      (fun word few => ?_) (by simp [Fintype.sum_prod_type,isAlpha])) (by decide +kernel) (by omega)
    have := And.intro (mem_filter.1 few).2 (marks_add_unmarked isAlpha word)
    omega

  have tooMany : #{word : Fin N → Bool × Bool | 21*N / 64 < marks isAlpha word} ≤ 2^(511*N / 256 + 1) :=
    le_two_pow_of_log 595 256 (few_words isAlpha (e := 1) (total := 5) (21*N / 64 + 1)
      (fun _ many => (mem_filter.1 many).2) (by simp [Fintype.sum_prod_type,isAlpha])) (by decide +kernel) (by omega)
  refine le_trans (card_le_card fun word => ?_)
    (((card_union_le _ _).trans (Nat.add_le_add tooFew tooMany)).trans (Nat.two_pow_succ _).ge)
  simp only [mem_union,mem_filter,mem_univ,true_and,Typical]
  omega

theorem abs_bitwise_le {f : T → Bool → Bool → ℤ} (small : ∀ t x y,|f t x y| ≤ 2) (x : ℕ × ℕ) (word : Fin N → T) :
    |bitwise f x word| ≤ 2^N := by
  rw [bitwise,abs_prod]
  exact (prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => small _ _ _).trans (by simp)

theorem Interpolates.abs_signError_le (interpolates : Interpolates N c) {j : ℕ} (le : j ≤ N) :
    |signError c j| ≤ 2^(N + 2*(N + 1)^2 + 1) := by
  have polynomial : |newton c j| ≤ 2^(N + 2*(N + 1)^2) :=
    ((abs_newton_le interpolates.small j).trans (pow_add _ _ _).ge).trans (pow_le_pow_right₀ (by decide) (by omega))
  have sign : |(-1 : ℤ)^j| ≤ 2^(N + 2*(N + 1)^2) := (abs_neg_one_pow j).trans_le (one_le_pow₀ (by decide))
  rw [pow_succ (2 : ℤ),mul_two]
  exact (abs_sub _ _).trans (add_le_add sign polynomial)

theorem sends_of_words [Fintype T] {r h : ℕ} {coefficient : (Fin N → T) → ℤ} {f g : T → Bool → Bool → ℤ}
    {S : Finset (Fin N → T)} (few : S.card ≤ 2^r) (support : ∀ word ∉ S,coefficient word = 0)
    (height : ∀ word,|coefficient word| ≤ 2^h) (room : h + N ≤ 512*(N + 1)^2)
    (f_small : ∀ t x y,|f t x y| ≤ 2) (g_small : ∀ t x y,|g t x y| ≤ 2) :
    Sends r (512*(N + 1)^2) fun x y =>
      ((∑ word,coefficient word*bitwise f x word*bitwise g y word : ℤ) : ℝ) := by
  refine .of_sum few (fun x word outside => by rw [support word outside,zero_mul]) (fun x word => ?_)
    fun y word => (abs_bitwise_le g_small y word).trans (pow_le_pow_right₀ (by decide) (by omega))
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) room)
  rw [abs_mul,pow_add]
  exact mul_le_mul (height word) (abs_bitwise_le f_small x word) (abs_nonneg _) (by positivity)

theorem Interpolates.firstSum_sends (interpolates : Interpolates N c) :
    Sends (57*N / 64 + 11) (512*(N + 1)^2) fun x y => firstSum N c x y :=
  have := Nat.le_self_pow two_ne_zero (N + 1)
  sends_of_words (card_low_degree N) (fun word high => interpolates.degree _ (by simpa using high))
    (fun _ => interpolates.small _) (by omega) (by decide) (by decide)

theorem Interpolates.secondSum_sends (interpolates : Interpolates N c) :
    Sends (511*N / 256 + 2) (512*(N + 1)^2) fun x y => secondSum N c x y :=
  have := Nat.le_self_pow two_ne_zero (N + 1)
  sends_of_words (card_atypical N)
    (fun word outside => interpolates.agrees _ (of_not_not fun h => outside (mem_filter.2 ⟨mem_univ _,h⟩)))
    (fun word => interpolates.abs_signError_le (Nat.le.intro (marks_add_unmarked isAlpha word)))
    (by omega) (by decide) (by decide)

end Crossing

open Crossing in

theorem crossing_wires (N : ℕ) : ∃ (r r' : ℕ) (vertical horizontal : ℕ × ℕ → ℕ × ℕ → ℝ),
    10*r ≤ 9*N + 512 ∧ 256*r' ≤ 511*N + 512 ∧
    Sends r (512*(N + 1)^2) vertical ∧ Sends r' (512*(N + 1)^2) horizontal ∧
    ∀ a < 2^N,∀ a' < 2^N,∀ b < 2^N,∀ b' < 2^N,
      vertical (a,a') (b,b') + horizontal (a,b') (a',b) = 2^N*(ind (a = b ∧ a' = b')) := by
  obtain ⟨c,interpolates⟩ := exists_interpolates N
  refine ⟨_,_,_,_,by omega,by omega,interpolates.firstSum_sends,interpolates.secondSum_sends,
    fun a ha a' ha' b hb b' hb' => ?_⟩
  rw [← Int.cast_add,firstSum_add_secondSum ha ha' hb hb']
  split_ifs with same <;> simp [same]

end Superlinear
end

noncomputable section
namespace Superlinear
open Finset

inductive Merging | inward | outward
  deriving DecidableEq,Inhabited

instance : Fintype Merging := ⟨{.inward,.outward},by rintro (_ | _) <;> simp⟩

abbrev Terminal : Type := Bool × Bool

abbrev nearEnd (k : Bool) : Terminal := (k,false)

abbrev farEnd (k : Bool) : Terminal := (k,true)

def Merging.Together (o : Merging) (i j : Terminal) : Prop :=
  i = j ∨ if o = .outward then i = (!j.1,!j.2) else i.2 = false ∧ j.2 = false

instance (o : Merging) (i j : Terminal) : Decidable (o.Together i j) := by unfold Merging.Together; infer_instance

def Merging.attached (o : Merging) (i : Terminal) : Terminal :=
  if o = .inward ∧ i = nearEnd true then farEnd false else i

abbrev FitsPair (p : Bool → ℕ) (x : Terminal → ℕ) : Prop := ∀ i,x i < 2^p i.1

structure Gadget (o : Merging) where

  load : Bool → ℕ

  factor : Terminal → (Terminal → ℕ) → (Terminal → ℕ) → ℝ

  factor_local : ∀ t x x' z z',(∀ i,o.Together i t → x i = x' i) → (∀ i,o.Together (o.attached i) t → z i = z' i) →
    factor t x z = factor t x' z'

namespace Gadget
variable {o : Merging} (g : Gadget o)

def value (x : Terminal → ℕ) : ℝ :=
  ∑ z ∈ range (2^g.load false) ×ˢ range (2^g.load true),∏ t,g.factor t x fun i => if i.1 then z.2 else z.1

def energy : ℕ := ∑ k,g.load k^2

structure Computes (p : Bool → ℕ) (h : ℕ) (Ψ : (Terminal → ℕ) → ℝ) : Prop where
  height : ∀ t x z,HasHeight h (g.factor t x z)
  value_eq : ∀ x,FitsPair p x → g.value x = Ψ x

end Gadget

abbrev ofTopAndBottom (Φ : ℕ × ℕ → ℕ × ℕ → ℝ) (x : Terminal → ℕ) : ℝ :=
  Φ (x (nearEnd false),x (nearEnd true)) (x (farEnd false),x (farEnd true))

abbrev ofLeftAndRight (Φ : ℕ × ℕ → ℕ × ℕ → ℝ) (x : Terminal → ℕ) : ℝ :=
  Φ (x (nearEnd false),x (farEnd true)) (x (nearEnd true),x (farEnd false))

theorem sum_range_product (m n : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ range m ×ˢ range n,f (n*z.1 + z.2) = ∑ z ∈ range (n*m),f z := by
  rw [sum_product]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

namespace Sends
variable {r h : ℕ} {Φ : ℕ × ℕ → ℕ × ℕ → ℝ} {Ψ : (Terminal → ℕ) → ℝ} {p : Bool → ℕ}

theorem scale (sends : Sends r h Φ) (e : ℕ) {h' : ℕ} (le : e + h ≤ h') : Sends r h' fun x y => 2^e*Φ x y := by
  obtain ⟨f,g,f_height,g_height,value⟩ := sends
  exact ⟨fun x z => 2^e*f x z,g,fun x z => ((HasHeight.two_pow e).mul (f_height x z)).mono le,
    fun y z => (g_height y z).mono (by omega),fun x y => by simp only [value,mul_sum,mul_assoc]⟩

theorem height (sends : Sends r h Φ) (x y : ℕ × ℕ) : HasHeight (r + (h + h)) (Φ x y) := by
  obtain ⟨f,g,f_height,g_height,value⟩ := sends
  exact value x y ▸ .sum (fun z _ => (f_height x z).mul (g_height y z)) (by simp)

theorem everything (height : ∀ x y,HasHeight h (Φ x y)) (m n : ℕ) :
    ∃ Φ',Sends (m + n) h Φ' ∧ ∀ x y,x.1 < 2^m → x.2 < 2^n → Φ' x y = Φ x y := by
  let encode (x : ℕ × ℕ) (z : ℕ) := (ind (z = 2^n*x.1 + x.2))
  let decode (y : ℕ × ℕ) (z : ℕ) := Φ (z / 2^n,z % 2^n) y
  refine ⟨_,⟨encode,decode,fun _ _ => .ind _,fun _ _ => height _ _,fun _ _ => rfl⟩,fun x y first second => ?_⟩
  have fits : 2^n*x.1 + x.2 < 2^(m + n) := by
    rw [pow_add]
    linarith [Nat.mul_le_mul_left (2^n) (Nat.add_one_le_of_lt first)]
  simp [encode,decode,ind_eq_ite,fits,Nat.mul_add_div (Nat.two_pow_pos n),Nat.div_eq_of_lt second,
    Nat.mod_eq_of_lt second]

theorem outward_gadget (sends : Sends r h Φ) (same : ∀ x,FitsPair p x → ofLeftAndRight Φ x = Ψ x) :
    ∃ g : Gadget .outward,g.Computes p h Ψ ∧ g.load = fun _ => (r + 1) / 2 := by
  obtain ⟨f,g,f_height,g_height,value⟩ := sends
  have enough : 2^r ≤ 2^((r + 1) / 2)*2^((r + 1) / 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize (r + 1) / 2 = half at enough

  let left (x : Terminal → ℕ) (z : ℕ) := (ind (z < 2^r))*f (x (nearEnd false),x (farEnd true)) z
  let right (x : Terminal → ℕ) (z : ℕ) := g (x (nearEnd true),x (farEnd false)) z
  let factor (t : Terminal) (x z : Terminal → ℕ) : ℝ := match t with
    | (false,false) => left x (2^half*z (nearEnd false) + z (farEnd true))
    | (true,false) => right x (2^half*z (farEnd false) + z (nearEnd true))
    | (_,true) => 1
  refine ⟨⟨fun _ => half,factor,?_⟩,⟨?_,fun x fits => ?_⟩,rfl⟩
  · rintro ⟨_ | _,_ | _⟩ x x' z z' old new <;> simp (disch := decide) [factor,left,right,old,new]
  · rintro ⟨_ | _,_ | _⟩ x z
    exacts [((HasHeight.ind (h := 0) _).mul (f_height _ _)).mono (by omega),.one,g_height _ _,.one]
  calc _ = ∑ z ∈ range (2^half*2^half),left x z*right x z := by
        rw [← sum_range_product]
        exact sum_congr rfl fun z _ => by simp [factor,Fintype.prod_prod_type,mul_comm (right _ _)]
    _ = ∑ z ∈ range (2^r),left x z*right x z :=
        (sum_subset (range_mono enough) fun z _ high => by simp [left,mt mem_range.2 high]).symm
    _ = Ψ x := by
        rw [← same x fits,ofLeftAndRight,value]
        exact sum_congr rfl fun z low => by simp [left,right,mem_range.1 low]

theorem inward_gadget (sends : Sends r h Φ) (same : ∀ x,FitsPair p x → ofTopAndBottom Φ x = Ψ x) :
    ∃ g : Gadget .inward,g.Computes p h Ψ ∧ g.load = fun second => if second then p true else r := by
  obtain ⟨f,g,f_height,g_height,value⟩ := sends
  let factor (t : Terminal) (x z : Terminal → ℕ) : ℝ := match t with
    | (false,false) => f (x (nearEnd false),x (nearEnd true)) (z (nearEnd false))
    | (false,true) => g (x (farEnd false),z (nearEnd true)) (z (farEnd false))
    | (true,false) => 1
    | (true,true) => (ind (z (farEnd true) = x (farEnd true)))
  refine ⟨⟨fun second => if second then p true else r,factor,?_⟩,⟨?_,fun x fits => ?_⟩,rfl⟩
  · rintro ⟨_ | _,_ | _⟩ x x' z z' old new <;> simp (disch := decide) [factor,old,new]
  · rintro ⟨_ | _,_ | _⟩ x z
    exacts [f_height _ _,g_height _ _,.one,.ind _]
  rw [← same x fits,ofTopAndBottom,value,Gadget.value,sum_product]
  simp [factor,Fintype.prod_prod_type,ind_eq_ite,fits (farEnd true),mul_comm (g _ _)]

end Sends

section
variable {h : ℕ} {Φ : ℕ → ℕ → ℕ → ℕ → ℝ} (p : Bool → ℕ) (height : ∀ a a' b b',HasHeight h (Φ a a' b b'))
include height

theorem plain_outward_gadget : ∃ g : Gadget .outward,
    g.Computes p h (fun x => Φ (x (nearEnd false)) (x (nearEnd true)) (x (farEnd false)) (x (farEnd true))) ∧
    g.load = fun _ => (p false + p true + 1) / 2 := by
  obtain ⟨Φ',sends,same⟩ := Sends.everything (fun l r => height l.1 r.1 r.2 l.2) (p false) (p true)
  exact sends.outward_gadget fun x fits => same _ _ (fits (nearEnd false)) (fits (farEnd true))

theorem plain_inward_gadget : ∃ g : Gadget .inward,
    g.Computes p h (fun x => Φ (x (nearEnd false)) (x (nearEnd true)) (x (farEnd false)) (x (farEnd true))) ∧
    g.load = fun second => if second then p true else p false + p true := by
  obtain ⟨Φ',sends,same⟩ := Sends.everything (fun t b => height t.1 t.2 b.1 b.2) (p false) (p true)
  exact sends.inward_gadget fun x fits => same _ _ (fits (nearEnd false)) (fits (nearEnd true))

end
end Superlinear
end

noncomputable section
namespace Superlinear
open Finset
variable {X X' V : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype V] [DecidableEq V]

abbrev box (n : X → ℕ) : Finset (X → ℕ) := Fintype.piFinset fun x => range (2^n x)

theorem card_box (n : X → ℕ) : (box n).card = 2^∑ x,n x := by simp [Fintype.card_piFinset,prod_pow_eq_pow_sum]

theorem sum_box_rename (e : X ≃ X') (n : X' → ℕ) (f : (X → ℕ) → ℝ) :
    ∑ y ∈ box fun x => n (e x),f y = ∑ y ∈ box n,f fun x => y (e x) :=
  sum_equiv (e.piCongrLeft' fun _ => ℕ) (by simp [e.surjective.forall]) (by simp)

theorem prod_sum_owned (owner : X → V) (n : X → ℕ) (f : V → (X → ℕ) → ℝ)
    (own : ∀ v y y',(∀ x,owner x = v → y x = y' x) → f v y = f v y') :
    ∏ v,∑ y ∈ box (fun x => if owner x = v then n x else 0),f v y = ∑ y ∈ box n,∏ v,f v y := by
  rw [prod_univ_sum]

  refine sum_nbij' (fun Y x => Y (owner x) x) (fun y v x => if owner x = v then y x else 0) ?joined ?split ?back
    (by simp) fun Y _ => prod_congr rfl fun v _ => own v _ _ fun x owned => by rw [owned]
  all_goals simp only [Fintype.mem_piFinset,mem_range]
  case joined => exact fun Y fits x => by simpa using fits (owner x) x
  case split =>
    intro y fits v x
    split_ifs
    exacts [fits x,by omega]
  case back =>
    refine fun Y fits => funext fun v => funext fun x => ?_
    have fits := fits v x
    split_ifs at fits ⊢ with owned
    exacts [by rw [owned],by omega]

end Superlinear
end

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations
variable {G Δ U O : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] [Fintype U] [DecidableEq U]
  [Fintype O] [DecidableEq O] (N : Network G Δ) (A : Translations G Δ) {l r c b : ℕ}

def nodeLoad (u : N.Node) (δ : Δ) : ℕ := ∑ i ∈ N.ends u,N.load i.1 (A.act (N.offset i) δ)

theorem sum_nodeLoad (δ : Δ) : ∑ u,∑ a,N.nodeLoad A u (A.act a δ) = 2*N.totalLoad A δ := by
  have shift (i : N.Wire × Bool) : ∑ a,N.load i.1 (A.act (N.offset i + a) δ) = ∑ a,N.load i.1 (A.act a δ) :=
    Equiv.sum_comp (Equiv.addLeft (N.offset i)) fun a => N.load i.1 (A.act a δ)
  simp only [nodeLoad,act_act,sum_comm (s := (univ : Finset G)),shift,ends,totalLoad]
  rw [sum_fiberwise,Fintype.sum_prod_type,mul_sum]
  simp

abbrev ignoring (Z : Type) : Network G (Δ × Z) where
  Node := N.Node
  Wire := N.Wire
  node := N.node
  offset := N.offset
  load e x := N.load e x.1
  tensor u x := N.tensor u x.1
  tensor_local u x := N.tensor_local u x.1

theorem Tame.ignoring {N : Network G Δ} (h : N.Tame l r c) (Z : Type) [Bits Z] : (N.ignoring Z).Tame l r c where
  degree := h.degree
  load_le e x := h.load_le e x.1
  load_reads e := (h.load_reads e).comp (Circ.fst Circ.id)
  tensor_reads u := (h.tensor_reads u).comp (Circ.fst Circ.id)
  height u x := h.height u x.1

abbrev merge (host : N.Node → U) (lag : N.Node → G) : Network G Δ where
  Node := U
  Wire := N.Wire
  node i := host (N.node i)
  offset i := lag (N.node i) + N.offset i
  load := N.load
  tensor v δ z := ∏ u ∈ univ.filter (host · = v),N.tensor u (A.act (lag u) δ) z
  tensor_local _ _ z z' same := prod_congr rfl fun u guest =>
    N.tensor_local u _ z z' fun i here => same i ((congrArg host here).trans (mem_filter.1 guest).2)

variable (host : N.Node → U) (lag : N.Node → G)

theorem term_merge (δ : Δ) (Z : N.Wire × Bool → G → ℕ) : (N.merge A host lag).term A δ Z = N.term A δ Z := by
  show ∏ a,∏ v,∏ u ∈ univ.filter (host · = v),_ = ∏ a,∏ u,_
  simp only [prod_fiberwise,prod_comm (s := (univ : Finset G))]
  refine prod_congr rfl fun u _ => Fintype.prod_equiv (Equiv.addLeft (lag u)) _ _ fun a => ?_
  rw [act_act]
  refine N.tensor_local _ _ _ _ fun i here => congrArg (Z i) ?_
  show a + (lag (N.node i) + N.offset i) = lag u + a + N.offset i
  rw [here]
  abel

theorem contraction_merge (δ : Δ) : (N.merge A host lag).contraction A δ = N.contraction A δ :=
  sum_congr rfl fun z _ => N.term_merge A host lag δ fun i b => z (i.1,b)

theorem sum_ends_merge (v : U) (f : N.Wire × Bool → ℕ) :
    ∑ i ∈ (N.merge A host lag).ends v,f i = ∑ u ∈ univ.filter (host · = v),∑ i ∈ N.ends u,f i := by
  simp only [ends]
  rw [sum_fiberwise_eq_sum_filter]
  simp

theorem card_ends_merge (v : U) :
    ((N.merge A host lag).ends v).card = ∑ u ∈ univ.filter (host · = v),(N.ends u).card := by
  simpa using N.sum_ends_merge A host lag v fun _ => 1

theorem nodeLoad_merge (v : U) (δ : Δ) :
    (N.merge A host lag).nodeLoad A v δ = ∑ u ∈ univ.filter (host · = v),N.nodeLoad A u (A.act (lag u) δ) := by
  refine (N.sum_ends_merge A host lag v _).trans (sum_congr rfl fun u _ => sum_congr rfl fun i here => ?_)
  rw [act_act,add_comm (N.offset i),← mem_ends.1 here]

theorem Tame.merge {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) {host : N.Node → U} (lag : N.Node → G)
    (guests : ∀ v,(univ.filter (host · = v)).card ≤ b) (b_pos : 0 < b) : (N.merge A host lag).Tame l r (b*c) :=
  have allGuests (v : U) (x : ℕ) : (univ.filter (host · = v)).card*(c*x) ≤ b*c*x :=
    (Nat.mul_le_mul_right _ (guests v)).trans (Nat.mul_assoc b c x).ge
  have weaker := h.mono (Nat.le_mul_of_pos_left c b_pos)
  { degree v := (N.card_ends_merge A host lag v).trans_le
      ((sum_le_card_nsmul _ _ c fun u _ => h.degree u).trans (Nat.mul_le_mul_right _ (guests v)))
    load_le := weaker.load_le
    load_reads := weaker.load_reads
    tensor_reads v := (Reads.of_family (univ.filter (host · = v)) (fun u => (h.tensor_reads u).comp (A.wiring (lag u)))
      fun _ _ same => funext fun z => prod_congr rfl fun u guest => congrFun (same u guest) z).mono (allGuests v _)
    height v _ _ := (HasHeight.prod fun u _ => h.height u _ _).mono (allGuests v _) }

variable (choice : N.Node → Δ → O)

def chosenAtEnds (e : N.Wire) (δ : Δ) (side : Bool) : O := choice (N.node (e,side)) (A.act (-N.offset (e,side)) δ)

abbrev copies : Network G Δ where
  Node := N.Node × O
  Wire := N.Wire × (Bool → O)
  node i := (N.node (i.1.1,i.2),i.1.2 i.2)
  offset i := N.offset (i.1.1,i.2)
  load e δ := if e.2 = N.chosenAtEnds A choice e.1 δ then N.load e.1 δ else 0
  tensor u δ z :=
    if choice u.1 δ = u.2 then
      N.tensor u.1 δ fun i => ∑ o ∈ univ.filter fun o : Bool → O => o i.2 = u.2,z ((i.1,o),i.2)
    else 1
  tensor_local u δ _ _ same := if_congr Iff.rfl (N.tensor_local u.1 δ _ _ fun i here =>
    sum_congr rfl fun o option => same ((i.1,o),i.2) (Prod.ext here (mem_filter.1 option).2)) rfl

theorem contraction_copies (δ : Δ) : (N.copies A choice).contraction A δ = N.contraction A δ := by
  symm

  refine sum_nbij' (fun z e => if e.1.2 = N.chosenAtEnds A choice e.1.1 (A.act e.2 δ) then z (e.1.1,e.2) else 0)
    (fun z e => z ((e.1,N.chosenAtEnds A choice e.1 (A.act e.2 δ)),e.2)) ?moved ?fetched (by simp) ?back ?term
  case term =>
    refine fun z _ => prod_congr rfl fun a _ => ?_
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun u _ => ?_
    simp only [prod_ite_eq,mem_univ,ite_true]
    exact N.tensor_local _ _ _ _ fun i here => by simp [chosenAtEnds,here]
  all_goals simp only [assignments,Fintype.mem_piFinset,mem_range]
  case moved =>
    intro z fits e
    split_ifs
    exacts [fits (e.1.1,e.2),by omega]
  case fetched =>
    intro z fits e
    simpa using fits ((e.1,N.chosenAtEnds A choice e.1 (A.act e.2 δ)),e.2)
  case back =>
    refine fun z fits => funext fun e => ?_
    have fits := fits e
    split_ifs at fits ⊢ with chosen
    exacts [by rw [← chosen],by omega]

theorem totalLoad_copies (δ : Δ) : (N.copies A choice).totalLoad A δ = N.totalLoad A δ := by
  simp [totalLoad,Fintype.sum_prod_type]

theorem sum_ends_copies (u : N.Node × O) (f : (N.Wire × (Bool → O)) × Bool → ℕ) :
    ∑ i ∈ (N.copies A choice).ends u,f i =
      ∑ i ∈ N.ends u.1,∑ o ∈ univ.filter fun o : Bool → O => o i.2 = u.2,f ((i.1,o),i.2) := by
  rw [sum_sigma']
  refine sum_nbij' (fun i => ⟨(i.1.1,i.2),i.1.2⟩) (fun x => ((x.1.1,x.2),x.1.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  all_goals simp +contextual [ends,Prod.ext_iff]

theorem card_ends_copies (u : N.Node × O) :
    ((N.copies A choice).ends u).card ≤ (N.ends u.1).card*Fintype.card O^2 := by
  rw [card_eq_sum_ones,sum_ends_copies]
  exact sum_le_card_nsmul _ _ _ fun i _ => (card_eq_sum_ones _).ge.trans ((card_le_univ _).trans (by simp))

theorem nodeLoad_copies (u : N.Node × O) (δ : Δ) :
    (N.copies A choice).nodeLoad A u δ = if choice u.1 δ = u.2 then N.nodeLoad A u.1 δ else 0 :=
  calc _ = ∑ i ∈ N.ends u.1,if choice u.1 δ = u.2 then N.loadAtEnd A i δ else 0 := by
        rw [nodeLoad,sum_ends_copies]
        exact sum_congr rfl fun i here => by simp [chosenAtEnds,mem_ends.1 here]
    _ = _ := by split_ifs <;> simp [nodeLoad]

theorem Tame.copies {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) {choice : N.Node → Δ → O}
    (r_pos : 0 < r) (reads : ∀ u,Reads b (choice u)) :
    (N.copies A choice).Tame l r (c*Fintype.card O^2 + c + 2*b) where
  degree u := by
    linarith [N.card_ends_copies A choice u,Nat.mul_le_mul_right (Fintype.card O^2) (h.degree u.1)]
  load_le e δ := by
    dsimp only
    split_ifs
    exacts [(h.mono (by omega)).load_le e.1 δ,Nat.zero_le _]
  load_reads e := by
    have options : Reads _ (N.chosenAtEnds A choice e.1) :=
      .of_family univ (fun side => (reads (N.node (e.1,side))).comp (A.wiring (-N.offset (e.1,side))))
        fun _ _ same => funext fun side => same side (mem_univ side)
    exact ((options.pair (h.load_reads e.1)).map fun x => if e.2 = x.1 then x.2 else 0).mono (by simp; omega)
  tensor_reads u := by
    have few : b + c*r ≤ (c*Fintype.card O^2 + c + 2*b)*r := by
      have := Nat.le_mul_of_pos_right (2*b) r_pos
      simp only [Nat.add_mul]
      omega
    refine (((reads u.1).pair (h.tensor_reads u.1)).mono few).determines fun δ δ' same => ?_
    simp only [(Prod.mk.inj same).1,(Prod.mk.inj same).2]
  height u δ z := by
    dsimp only
    split_ifs
    exacts [(h.mono (by omega)).height _ _ _,.one]

end Superlinear.Network
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

structure Pairing (W : Type) : Type 1 where

  Pair : Type

  Rest : Type
  [finitePair : Fintype Pair] [decPair : DecidableEq Pair] [finiteRest : Fintype Rest] [decRest : DecidableEq Rest]

  kind : W ≃ Pair × Bool ⊕ Rest

instance {W : Type} (N : Pairing W) : Fintype N.Pair := N.finitePair
instance {W : Type} (N : Pairing W) : DecidableEq N.Pair := N.decPair
instance {W : Type} (N : Pairing W) : Fintype N.Rest := N.finiteRest
instance {W : Type} (N : Pairing W) : DecidableEq N.Rest := N.decRest

namespace Pairing
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

section
variable {W : Type} (P : Pairing W)

open Classical in

abbrev ofInjective {Pair : Type} [Fintype W] [Fintype Pair] {f : Pair × Bool → W} (injective : Function.Injective f) :
    Pairing W where
  Pair := Pair
  Rest := {e // e ∉ Set.range f}
  kind := (((Equiv.ofInjective f injective).sumCongr (.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))).symm

def wire (p : P.Pair) (k : Bool) : W := P.kind.symm (.inl (p,k))

def single (r : P.Rest) : W := P.kind.symm (.inr r)

abbrev terminal (x : P.Pair × Terminal) : W × Bool := (P.wire x.1 x.2.1,x.2.2)

@[simp] theorem kind_wire (p : P.Pair) (k : Bool) : P.kind (P.wire p k) = .inl (p,k) := P.kind.apply_symm_apply _

@[simp] theorem kind_single (r : P.Rest) : P.kind (P.single r) = .inr r := P.kind.apply_symm_apply _

theorem paired_or_single (e : W) : (∃ p k,e = P.wire p k) ∨ ∃ r,e = P.single r := by
  obtain ⟨x | r,rfl⟩ := P.kind.symm.surjective e
  exacts [.inl ⟨x.1,x.2,rfl⟩,.inr ⟨r,rfl⟩]

theorem terminal_injective : Function.Injective P.terminal := fun x y same => by
  simpa [wire,Prod.ext_iff,and_assoc] using same

theorem card_pair_le [Fintype W] : Fintype.card P.Pair ≤ Fintype.card W := by
  rw [Fintype.card_congr P.kind]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem sum_wires [Fintype W] (f : W → ℕ) : ∑ e,f e = ∑ p,∑ k,f (P.wire p k) + ∑ r,f (P.single r) := by
  rw [← P.kind.symm.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

theorem sum_box [Fintype W] [DecidableEq W] (n : W × G → ℕ) (f : (W × G → ℕ) → ℝ) :
    ∑ z ∈ box n,f z =
      ∑ y ∈ Fintype.piFinset fun p : P.Pair × G =>
        range (2^n (P.wire p.1 false,p.2)) ×ˢ range (2^n (P.wire p.1 true,p.2)),
      ∑ z ∈ box fun r : P.Rest × G => n (P.single r.1,r.2),
      f fun w =>
        (P.kind w.1).elim (fun x => if x.2 then (y (x.1,w.2)).2 else (y (x.1,w.2)).1) fun r => z (r,w.2) := by
  rw [← sum_product']
  symm
  refine sum_nbij'
    (fun (y : (P.Pair × G → ℕ × ℕ) × (P.Rest × G → ℕ)) (w : W × G) =>
      (P.kind w.1).elim (fun x => if x.2 then (y.1 (x.1,w.2)).2 else (y.1 (x.1,w.2)).1) fun r => y.2 (r,w.2))
    (fun z => (fun p => (z (P.wire p.1 false,p.2),z (P.wire p.1 true,p.2)),fun r => z (P.single r.1,r.2)))
    ?joined ?split (by simp) ?back fun _ _ => rfl
  all_goals simp only [mem_product,Fintype.mem_piFinset]
  case joined =>
    rintro x fits ⟨e,a⟩
    rcases P.paired_or_single e with ⟨p,_ | _,rfl⟩ | ⟨r,rfl⟩
    exacts [by simpa using (fits.1 (p,a)).1,by simpa using (fits.1 (p,a)).2,by simpa using fits.2 (r,a)]
  case split => exact fun z fits => ⟨fun _ => ⟨fits _,fits _⟩,fun _ => fits _⟩
  case back =>
    refine fun z _ => funext fun ⟨e,a⟩ => ?_
    rcases P.paired_or_single e with ⟨p,_ | _,rfl⟩ | ⟨r,rfl⟩ <;> simp

def numberAtEnd (Y : P.Pair × G → Terminal → ℕ) (z : P.Rest × G → ℕ) (i : W × Bool) (b : G) : ℕ :=
  (P.kind i.1).elim (fun x => Y (x.1,b) (x.2,i.2)) fun r => z (r,b)

end

variable {N : Network G Δ} (P : Pairing N.Wire) (A : Translations G Δ)

def endValues (δ : Δ) : Finset (P.Pair × G → Terminal → ℕ) :=
  Fintype.piFinset fun p => box fun i => N.load (P.wire p.1 i.1) (A.act p.2 δ)

theorem mem_endValues {δ : Δ} {Y : P.Pair × G → Terminal → ℕ} :
    Y ∈ P.endValues A δ ↔ ∀ p i,Y p i < 2^N.load (P.wire p.1 i.1) (A.act p.2 δ) := by
  simp only [endValues,Fintype.mem_piFinset,mem_range]

def opened (δ : Δ) (Y : P.Pair × G → Terminal → ℕ) : ℝ :=
  ∑ z ∈ box fun r : P.Rest × G => N.load (P.single r.1) (A.act r.2 δ),N.term A δ (P.numberAtEnd Y z)

theorem contraction_eq_opened (δ : Δ) : N.contraction A δ =
    ∑ Y ∈ P.endValues A δ,(∏ p,(ind (∀ k,Y p (nearEnd k) = Y p (farEnd k))))*P.opened A δ Y := by
  rw [Network.contraction,Network.assignments,P.sum_box fun e => N.load e.1 (A.act e.2 δ)]

  refine sum_of_injOn (fun y p i => if i.1 then (y p).2 else (y p).1) ?injective ?fits ?others ?term
  case injective =>
    refine fun y _ y' _ same => funext fun p => ?_
    exact Prod.ext (congrFun (congrFun same p) (nearEnd false)) (congrFun (congrFun same p) (nearEnd true))
  case fits =>
    intro y fits
    simp only [mem_coe,Fintype.mem_piFinset,mem_product,mem_range] at fits
    rw [mem_coe,mem_endValues]
    rintro p ⟨_ | _,_⟩
    exacts [(fits p).1,(fits p).2]
  case others =>
    intro Y fits other
    rw [mem_endValues] at fits
    rw [prod_ind]
    refine mul_eq_zero_of_left (ind_neg fun agree => other ?_) _
    refine ⟨fun p => (Y p (nearEnd false),Y p (nearEnd true)),?_,funext fun p => funext ?_⟩
    · simp only [mem_coe,Fintype.mem_piFinset,mem_product,mem_range]
      exact fun p => ⟨fits p (nearEnd false),fits p (nearEnd true)⟩
    · rintro ⟨_ | _,_ | _⟩
      exacts [rfl,agree p false,rfl,agree p true]
  case term =>
    intro y _
    simp only [implies_true,ind_true,prod_const_one,one_mul]
    refine sum_congr rfl fun z _ => prod_congr rfl fun a _ => prod_congr rfl fun u _ => congrArg _ (funext ?_)
    rintro ⟨e,side⟩
    rcases P.paired_or_single e with ⟨p,k,rfl⟩ | ⟨r,rfl⟩ <;> simp [numberAtEnd]

theorem opened_merge {U : Type} [Fintype U] [DecidableEq U] (host : N.Node → U) (lag : N.Node → G) (δ : Δ)
    (Y : P.Pair × G → Terminal → ℕ) : opened (N := N.merge A host lag) P A δ Y = P.opened A δ Y :=
  sum_congr rfl fun _ _ => N.term_merge A host lag δ _

def energy (δ : Δ) : ℕ := ∑ a,∑ p,∑ k,N.load (P.wire p k) (A.act a δ)^2

variable (N) in

def Merged (o : Merging) : Prop :=
  ∀ p i j,o.Together i j →
    N.node (P.terminal (p,i)) = N.node (P.terminal (p,j)) ∧
    N.offset (P.terminal (p,i)) = N.offset (P.terminal (p,j))

end Pairing
end Superlinear
end

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations
variable {G H K Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ] (N : Network G Δ) (A : Translations G Δ) {l r c : ℕ}

abbrev restrict (φ : H × K ≃+ G) : Network K Δ where
  Node := N.Node × H
  Wire := N.Wire × H
  node i := (N.node (i.1.1,i.2),i.1.2 - (φ.symm (N.offset (i.1.1,i.2))).1)
  offset i := (φ.symm (N.offset (i.1.1,i.2))).2
  load e δ := N.load e.1 (A.act (φ (e.2,0)) δ)
  tensor u δ z := N.tensor u.1 (A.act (φ (u.2,0)) δ) fun i => z ((i.1,u.2 + (φ.symm (N.offset i)).1),i.2)
  tensor_local _ _ _ _ same := N.tensor_local _ _ _ _ fun _ here => same _ (Prod.ext here (add_sub_cancel_right _ _))

variable (φ : H × K ≃+ G)

theorem act_copy (f : H) (b : K) (δ : Δ) :
    A.act (φ (f,0)) ((A.restrict (remaining φ)).act b δ) = A.act (φ (f,b)) δ := by
  simp [← map_add]

theorem contraction_restrict (δ : Δ) :
    (N.restrict A φ).contraction (A.restrict (remaining φ)) δ = N.contraction A δ := by

  let oldName : (N.Wire × H) × K ≃ N.Wire × G := (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr φ.toEquiv)
  simp only [contraction,assignments,act_copy]
  refine (sum_box_rename oldName (fun e => N.load e.1 (A.act e.2 δ)) _).trans (sum_congr rfl fun z _ => ?_)

  symm
  rw [← φ.toEquiv.prod_comp,Fintype.prod_prod_type,prod_comm]
  refine prod_congr rfl fun b _ => ?_
  rw [Fintype.prod_prod_type,prod_comm]
  refine prod_congr rfl fun u _ => prod_congr rfl fun f _ => congrArg _ (funext fun i => ?_)
  have sameWire : φ (f,b) + N.offset i = φ ((f,b) + φ.symm (N.offset i)) := by rw [map_add,φ.apply_symm_apply]
  exact congrArg (fun a => z (i.1,a)) sameWire

theorem energy_restrict (δ : Δ) : (N.restrict A φ).energy (A.restrict (remaining φ)) δ = N.energy A δ := by
  simp only [energy,act_copy]
  rw [← φ.toEquiv.sum_comp,Fintype.sum_prod_type,sum_comm (s := (univ : Finset H))]
  exact sum_congr rfl fun b _ => (Fintype.sum_prod_type _).trans sum_comm

theorem card_ends_restrict (u : N.Node × H) : ((N.restrict A φ).ends u).card ≤ (N.ends u.1).card := by
  refine card_le_card_of_injOn (fun i => (i.1.1,i.2))
    (fun i here => mem_ends.2 (congrArg Prod.fst (mem_ends.1 here) :)) ?_
  rintro ⟨⟨e,f⟩,side⟩ here ⟨⟨e',f'⟩,side'⟩ here' same
  obtain ⟨rfl,rfl⟩ : e = e' ∧ side = side' := Prod.mk.inj same
  simpa using (mem_ends.1 here).trans (mem_ends.1 here').symm

theorem Tame.restrict {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) (φ : H × K ≃+ G) :
    (N.restrict A φ).Tame l r c where
  degree u := (N.card_ends_restrict A φ u).trans (h.degree _)
  load_le _ _ := h.load_le _ _
  load_reads e := (h.load_reads e.1).comp (A.wiring _)
  tensor_reads u :=
    ((h.tensor_reads u.1).comp (A.wiring (φ (u.2,0)))).determines fun _ _ same => funext fun _ => congrFun same _
  height _ _ _ := h.height _ _ _

abbrev orient (start : N.Wire → Bool) : Network G Δ where
  Node := N.Node
  Wire := N.Wire
  node i := N.node (i.1,i.2 ^^ start i.1)
  offset i := N.offset (i.1,i.2 ^^ start i.1) - N.offset (i.1,start i.1)
  load e δ := N.load e (A.act (N.offset (e,start e)) δ)
  tensor u δ z := N.tensor u δ fun i => z (i.1,i.2 ^^ start i.1)
  tensor_local _ _ _ _ same := N.tensor_local _ _ _ _ fun _ here => same _ (by simpa using here)

variable (start : N.Wire → Bool)

theorem contraction_orient (δ : Δ) : (N.orient A start).contraction A δ = N.contraction A δ := by
  let oldName : N.Wire × G ≃ N.Wire × G := Equiv.prodCongrRight fun e => Equiv.addLeft (N.offset (e,start e))
  simp only [contraction,assignments,act_act]
  refine (sum_box_rename oldName (fun e => N.load e.1 (A.act e.2 δ)) _).trans ?_
  exact sum_congr rfl fun z _ => prod_congr rfl fun a _ => by simp [oldName,add_left_comm _ a]

theorem energy_orient (δ : Δ) : (N.orient A start).energy A δ = N.energy A δ := by
  simp only [energy,act_act,sum_comm (s := (univ : Finset G))]
  exact sum_congr rfl fun e _ => Equiv.sum_comp (Equiv.addLeft _) fun a => N.load e (A.act a δ)^2

theorem card_ends_orient (u : N.Node) : ((N.orient A start).ends u).card ≤ (N.ends u).card := by
  refine card_le_card_of_injOn (fun i => (i.1,i.2 ^^ start i.1)) (fun i here => mem_ends.2 (mem_ends.1 here :)) ?_
  rintro ⟨e,side⟩ _ ⟨e',side'⟩ _ same
  obtain rfl : e = e' := congrArg Prod.fst same
  simpa using same

theorem Tame.orient {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) (start : N.Wire → Bool) :
    (N.orient A start).Tame l r c where
  degree u := (N.card_ends_orient A start u).trans (h.degree _)
  load_le _ _ := h.load_le _ _
  load_reads e := (h.load_reads e).comp (A.wiring _)
  tensor_reads u := (h.tensor_reads u).determines fun _ _ same => funext fun _ => congrFun same _
  height _ _ _ := h.height _ _ _

end Superlinear.Network
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {G H Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Bits Δ]

def Network.share (N : Network G Δ) (H : Type) [Fintype H] (u : N.Node) : ℕ := Fintype.card H / (2*(N.ends u).card)

theorem Network.share_le (N : Network G Δ) (H : Type) [Fintype H] (u : N.Node) :
    N.share H u*2*(N.ends u).card ≤ Fintype.card H :=
  (Nat.mul_assoc ..).trans_le (Nat.div_mul_le_self _ _)

structure Indexing (N : Network G Δ) (H : Type) [Fintype H] where

  copy : N.Wire × Bool → ℕ × Bool → H

  distinct : ∀ i i' x x',N.node i = N.node i' → x.1 < N.share H (N.node i) → x'.1 < N.share H (N.node i') →
    copy i x = copy i' x' → i = i' ∧ x = x'

namespace Indexing
variable {N : Network G Δ}

theorem nonempty (N : Network G Δ) (H : Type) [Fintype H] [Nonempty H] : Nonempty (Indexing N H) := by
  have atOneNode (u : N.Node) : ∃ copy : N.Wire × Bool → ℕ × Bool → H,∀ i i' x x',i ∈ N.ends u ∧ x.1 < N.share H u →
      i' ∈ N.ends u ∧ x'.1 < N.share H u → copy i x = copy i' x' → i = i' ∧ x = x' := by
    obtain ⟨copy⟩ : Nonempty (N.ends u × Fin (N.share H u) × Bool ↪ H) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      (try simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool])
      rw [Fintype.card_coe,Nat.mul_comm]
      exact N.share_le H u
    refine ⟨fun i x => if valid : i ∈ N.ends u ∧ x.1 < N.share H u then copy (⟨i,valid.1⟩,⟨x.1,valid.2⟩,x.2)
      else Classical.arbitrary H,fun i i' x x' valid valid' same => ?_⟩
    simp only [dif_pos valid,dif_pos valid'] at same
    simpa [Prod.ext_iff] using copy.injective same
  choose copy distinct using atOneNode
  refine ⟨fun i => copy (N.node i) i,fun i i' x x' sameNode valid valid' same => ?_⟩
  rw [sameNode] at valid same
  exact distinct (N.node i') i i' x x' ⟨mem_ends.2 sameNode,valid⟩ ⟨mem_ends.2 rfl,valid'⟩ same

variable (I : Indexing N H) {i i' : N.Wire × Bool} {f : H}

def copiesOf (i : N.Wire × Bool) : Finset H := (range (N.share H (N.node i)) ×ˢ univ).image (I.copy i)

theorem mem_copiesOf : f ∈ I.copiesOf i ↔ ∃ x : ℕ × Bool,x.1 < N.share H (N.node i) ∧ I.copy i x = f := by
  simp only [copiesOf,mem_image,mem_product,mem_range,mem_univ,and_true]

theorem card_copiesOf (i : N.Wire × Bool) : (I.copiesOf i).card = N.share H (N.node i)*2 := by
  refine (card_image_of_injOn fun x valid x' valid' same => ?_).trans (by simp)
  exact (I.distinct i i x x' rfl (mem_range.1 (mem_product.1 valid).1) (mem_range.1 (mem_product.1 valid').1) same).2

theorem owner_unique (sameNode : N.node i = N.node i') (belongs : f ∈ I.copiesOf i) (belongs' : f ∈ I.copiesOf i') :
    i = i' := by
  obtain ⟨x,valid,rfl⟩ := I.mem_copiesOf.1 belongs
  obtain ⟨x',valid',same⟩ := I.mem_copiesOf.1 belongs'
  exact (I.distinct i i' x x' sameNode valid valid' same.symm).1

def leftOver (u : N.Node) : Finset H := ((N.ends u).biUnion I.copiesOf)ᶜ

theorem card_leftOver {D : ℕ} (degree : N.DegreeAtMost D) (i : N.Wire × Bool) :
    (I.leftOver (N.node i)).card ≤ 2*D := by
  have hasEnd : 0 < (N.ends (N.node i)).card := card_pos.2 ⟨i,mem_ends.2 rfl⟩
  generalize N.node i = u at hasEnd
  have given : ((N.ends u).biUnion I.copiesOf).card = (N.ends u).card*(N.share H u*2) := by
    rw [card_biUnion,sum_congr rfl fun j here => by rw [card_copiesOf,mem_ends.1 here],sum_const,smul_eq_mul]
    refine fun j here j' here' different => disjoint_left.2 fun f belongs belongs' => different ?_
    exact I.owner_unique ((mem_ends.1 here).trans (mem_ends.1 here').symm) belongs belongs'
  rw [leftOver,card_compl,given,Nat.sub_le_iff_le_add,share]
  linarith [Nat.lt_mul_div_succ (Fintype.card H) (Nat.mul_pos two_pos hasEnd),degree u]

end Indexing
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {G H K Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ]

structure Plan (N : Network K Δ) (A : Translations K Δ) (U : Type) [Fintype U] [DecidableEq U] (b : ℕ) : Type 1 where
  pairing : Pairing N.Wire
  host : Merging → N.Node → U
  lag : Merging → N.Node → K
  merged : ∀ o,Pairing.Merged (N.merge A (host o) (lag o)) pairing o
  guests : ∀ o v,#{u | host o u = v} ≤ b
  degree : ∀ o,(N.merge A (host o) (lag o)).DegreeAtMost b

abbrev oppositeEnd {W : Type} (i : W × Bool) : W × Bool := (i.1,!i.2)

namespace Network
variable (N : Network G Δ) (A : Translations G Δ) (φ : H × K ≃+ G) (S : N.Node → Bool)

abbrev Outgoing (i : N.Wire × Bool) : Prop := S (N.node i) = true ∧ S (N.node (oppositeEnd i)) = false

variable {N S} in

theorem Outgoing.side : ∀ {i : N.Wire × Bool},N.Outgoing S i → S (N.node (i.1,true)) = i.2
  | (_,false),outgoing => outgoing.2
  | (_,true),outgoing => outgoing.1

abbrev spread : Network K Δ := (N.orient A fun e => S (N.node (e,true))).restrict A φ

theorem card_ends_spread (u : N.Node × H) : ((N.spread A φ S).ends u).card ≤ (N.ends u.1).card := by
  have copies := (N.orient A fun e => S (N.node (e,true))).card_ends_restrict A φ u
  have turned := N.card_ends_orient A (fun e => S (N.node (e,true))) u.1
  exact Nat.le_trans copies turned

def farFiber (i : N.Wire × Bool) : N.Node × K :=
  (N.node (oppositeEnd i),(φ.symm (N.offset (oppositeEnd i) - N.offset i)).2)

variable (H) in

structure CrossingPair : Type where

  start : Bool → N.Wire × Bool
  index : ℕ
  outgoing : ∀ k,N.Outgoing S (start k)
  same_node : ∀ k,N.node (start (!k)) = N.node (start k)
  index_lt : ∀ k,index < N.share H (N.node (start k))

theorem CrossingPair.ext {N : Network G Δ} {S : N.Node → Bool} {p q : N.CrossingPair H S}
    (h : p.start = q.start) (i : p.index = q.index) : p = q := by
  cases p
  cases q
  congr
instance : Fintype (N.CrossingPair H S) :=
  .ofInjective (fun p => (p.start,Fin.mk p.index ((p.index_lt true).trans_le (Nat.div_le_self _ _))))
    fun _ _ same => CrossingPair.ext (Prod.mk.inj same).1 (Fin.mk.inj (Prod.mk.inj same).2)

end Network

namespace Indexing
variable {N : Network G Δ} (I : Indexing N H) (A : Translations G Δ) (φ : H × K ≃+ G) (S : N.Node → Bool)

def crossingWire (x : N.CrossingPair H S × Bool) : N.Wire × H :=
  ((x.1.start x.2).1,I.copy (x.1.start (!x.2)) (x.1.index,x.2))

theorem crossingWire_injective : Function.Injective (I.crossingWire S) := by
  rintro ⟨p,k⟩ ⟨p',k'⟩ same
  have wire : (p.start k).1 = (p'.start k').1 := (Prod.mk.inj same).1
  have own : p.start k = p'.start k' := Prod.ext wire (by rw [← (p.outgoing k).side,← (p'.outgoing k').side,wire])
  obtain ⟨other,sameCopy⟩ := I.distinct (p.start (!k)) (p'.start (!k')) (p.index,k) (p'.index,k')
    (by rw [p.same_node,p'.same_node,own]) (p.index_lt _) (p'.index_lt _) (Prod.mk.inj same).2
  obtain ⟨index,rfl⟩ := Prod.mk.inj sameCopy
  exact Prod.ext (CrossingPair.ext (funext fun b => by cases b <;> cases k <;> assumption) index) rfl

abbrev pairing : Pairing (N.spread A φ S).Wire := .ofInjective (I.crossingWire_injective S)

def destination (o : Merging) (x : N.Node × H) : N.Node × K :=
  if moves : ∃ i,o = .outward ∧ N.Outgoing S i ∧ N.node i = x.1 ∧ x.2 ∈ I.copiesOf i then N.farFiber φ moves.choose
  else (x.1,0)

theorem destination_inward (x : N.Node × H) : I.destination φ S .inward x = (x.1,0) :=
  dif_neg fun ⟨_,outward,_⟩ => Merging.noConfusion outward

theorem destination_outside (o : Merging) {u : N.Node} (outside : S u = false) (f : H) :
    I.destination φ S o (u,f) = (u,0) := by
  refine dif_neg ?_
  rintro ⟨i,-,outgoing,here,-⟩
  exact Bool.noConfusion (outgoing.1.symm.trans ((congrArg S here).trans outside))

theorem destination_outward {i : N.Wire × Bool} {f : H} (outgoing : N.Outgoing S i) (belongs : f ∈ I.copiesOf i) :
    I.destination φ S .outward (N.node i,f) = N.farFiber φ i := by
  have moves : ∃ j,Merging.outward = .outward ∧ N.Outgoing S j ∧ N.node j = N.node i ∧ f ∈ I.copiesOf j :=
    ⟨i,rfl,outgoing,rfl,belongs⟩
  obtain ⟨-,-,sameNode,belongs'⟩ := moves.choose_spec
  exact (dif_pos moves).trans (congrArg _ (I.owner_unique sameNode belongs' belongs))

theorem sum_guests (o : Merging) (v : N.Node) (weight : N.Node → ℕ)
    (small : ∀ i,weight (N.node i) ≤ (N.ends (N.node i)).card) :
    ∑ x with (I.destination φ S o x).1 = v,weight x.1 ≤ (weight v + (N.ends v).card)*Fintype.card H := by
  let own (x : N.Node × H) := if x.1 = v then weight x.1 else 0
  let sentBy (i : N.Wire × Bool) (x : N.Node × H) :=
    if x.1 = N.node i then if x.2 ∈ I.copiesOf i then weight x.1 else 0 else 0
  have origin (x : N.Node × H) (guest : (I.destination φ S o x).1 = v) :
      weight x.1 ≤ own x + ∑ i ∈ N.ends v,sentBy (oppositeEnd i) x := by
    unfold destination at guest
    split_ifs at guest with moves
    · refine le_trans ?_ ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_ends.2 guest)).trans (Nat.le_add_left _ _))
      simp [sentBy,oppositeEnd,moves.choose_spec.2.2]
    · exact (if_pos guest).ge.trans (Nat.le_add_right _ _)
  have ownTotal : ∑ x,own x = weight v*Fintype.card H := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [own,Nat.mul_comm]
  have sentTotal (i : N.Wire × Bool) : ∑ x,sentBy i x ≤ Fintype.card H := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [sentBy,card_copiesOf] using (Nat.mul_le_mul_left _ (small i)).trans (N.share_le H _)
  calc _ ≤ ∑ x,(own x + ∑ i ∈ N.ends v,sentBy (oppositeEnd i) x) :=
        (sum_le_sum fun x guest => origin x (mem_filter.1 guest).2).trans (sum_le_sum_of_subset (subset_univ _))
    _ ≤ _ := by
        rw [sum_add_distrib,sum_comm,Nat.add_mul]
        exact Nat.add_le_add ownTotal.le (sum_le_card_nsmul _ _ _ fun i _ => sentTotal _)

def position (o : Merging) (p : N.CrossingPair H S) (t : Terminal) : N.Node × K :=
  let i := (I.crossingWire S (p,t.1),t.2)
  let host := I.destination φ S o ((N.spread A φ S).node i)
  (host.1,host.2 + (N.spread A φ S).offset i)

theorem position_far (o : Merging) (p : N.CrossingPair H S) (k : Bool) :
    I.position A φ S o p (farEnd k) = N.farFiber φ (p.start k) := by
  simp [position,crossingWire,farFiber,(p.outgoing k).side,I.destination_outside φ S o (p.outgoing k).2]

theorem position_near (o : Merging) (p : N.CrossingPair H S) (k : Bool) : I.position A φ S o p (nearEnd k) =
    if o = .inward then (N.node (p.start k),0) else N.farFiber φ (p.start (!k)) := by
  have here : I.position A φ S o p (nearEnd k) =
      I.destination φ S o (N.node (p.start k),I.copy (p.start (!k)) (p.index,k)) := by
    simp [position,crossingWire,(p.outgoing k).side]
  rw [here]
  cases o
  · exact I.destination_inward φ S _
  · rw [← p.same_node]
    exact I.destination_outward φ S (p.outgoing _) (I.mem_copiesOf.2 ⟨(p.index,k),p.index_lt _,rfl⟩)

theorem position_together (o : Merging) (p : N.CrossingPair H S) :
    ∀ s t,o.Together s t → I.position A φ S o p s = I.position A φ S o p t := by
  have same : N.node (p.start true) = N.node (p.start false) := p.same_node false
  rintro ⟨_ | _,_ | _⟩ ⟨_ | _,_ | _⟩ <;> cases o <;> simp [Merging.Together,position_near,position_far,same]

def plan {D b : ℕ} (D_pos : 0 < D) (degree : N.DegreeAtMost D) (room : 2*D*Fintype.card H ≤ b) :
    Plan (N.spread A φ S) (A.restrict (remaining φ)) N.Node b where
  pairing := I.pairing A φ S
  host o x := (I.destination φ S o x).1
  lag o x := (I.destination φ S o x).2
  merged o p s t together := by exact Prod.mk.inj (I.position_together A φ S o p s t together)
  guests o v := by
    have count := I.sum_guests φ S o v (fun _ => 1) fun i => card_pos.2 ⟨i,mem_ends.2 rfl⟩
    rw [← card_eq_sum_ones] at count
    exact count.trans (le_trans (Nat.mul_le_mul_right _ (by linarith [degree v])) room)
  degree o v := by
    have count := I.sum_guests φ S o v (fun u => (N.ends u).card) fun _ => le_rfl
    have fewer := sum_le_sum (s := {x | (I.destination φ S o x).1 = v}) fun u _ => N.card_ends_spread A φ S u
    rw [card_ends_merge]
    exact (fewer.trans count).trans (le_trans (Nat.mul_le_mul_right _ (by linarith [degree v])) room)

end Indexing
end Superlinear
end

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] (N : Network G Δ) (A : Translations G Δ)

abbrev IsLoop (e : N.Wire) : Prop := N.node (e,true) = N.node (e,false) ∧ N.offset (e,true) = N.offset (e,false)

variable {N} in
theorem IsLoop.either_end {e : N.Wire} (loop : N.IsLoop e) :
    ∀ side,N.node (e,side) = N.node (e,false) ∧ N.offset (e,side) = N.offset (e,false)
  | false => ⟨rfl,rfl⟩
  | true => loop

def loopLoad (δ : Δ) (e : N.Wire) : ℕ := if N.IsLoop e then N.loadAtEnd A (e,false) δ else 0

def withLoops (y : N.Wire → ℕ) (z : {e // ¬N.IsLoop e} × Bool → ℕ) (i : N.Wire × Bool) : ℕ :=
  if loop : N.IsLoop i.1 then y i.1 else z (⟨i.1,loop⟩,i.2)

abbrev withoutLoops : Network G Δ where
  Node := N.Node
  Wire := {e // ¬N.IsLoop e}
  node i := N.node (i.1,i.2)
  offset i := N.offset (i.1,i.2)
  load e := N.load e
  tensor u δ z :=
    ∑ y ∈ box fun e => if N.node (e,false) = u then N.loopLoad A δ e else 0,N.tensor u δ (N.withLoops y z)
  tensor_local u δ z z' same := sum_congr rfl fun y _ => N.tensor_local _ _ _ _ fun i here => by
    unfold withLoops
    split_ifs
    exacts [rfl,same _ here]

theorem prod_withoutLoops (δ : Δ) (z : {e // ¬N.IsLoop e} × Bool → ℕ) :
    ∏ u,(N.withoutLoops A).tensor u δ z = ∑ y ∈ box (N.loopLoad A δ),∏ u,N.tensor u δ (N.withLoops y z) := by
  refine prod_sum_owned (fun e => N.node (e,false)) (N.loopLoad A δ) (fun u y => N.tensor u δ (N.withLoops y z))
    fun u y y' same => N.tensor_local _ _ _ _ fun i here => ?_
  unfold withLoops
  split_ifs with loop
  exacts [same _ ((loop.either_end i.2).1.symm.trans here),rfl]

theorem sum_assignments_loops (δ : Δ) (f : (N.Wire × G → ℕ) → ℝ) :
    ∑ z ∈ N.assignments A δ,f z =
      ∑ z ∈ (N.withoutLoops A).assignments A δ,∑ Y ∈ Fintype.piFinset fun a => box (N.loopLoad A (A.act a δ)),
        f fun w => if loop : N.IsLoop w.1 then Y (w.2 - N.offset (w.1,false)) w.1 else z (⟨w.1,loop⟩,w.2) := by
  rw [← sum_product']
  symm
  refine sum_nbij' _
    (fun z => (fun w => z (w.1,w.2),fun a e => if N.IsLoop e then z (e,N.offset (e,false) + a) else 0))
    ?joined ?split ?back ?forth fun _ _ => rfl
  all_goals simp only [assignments,loopLoad,loadAtEnd,mem_product,Fintype.mem_piFinset,mem_range,act_act]
  case joined =>
    intro p fits w
    split_ifs with loop
    · simpa only [if_pos loop,add_sub_cancel] using fits.2 (w.2 - N.offset (w.1,false)) w.1
    · exact fits.1 (⟨w.1,loop⟩,w.2)
  case split =>
    refine fun z fits => ⟨fun w => fits (w.1,w.2),fun a e => ?_⟩
    split_ifs
    exacts [fits (e,_),by omega]
  case back =>
    refine fun p fits => Prod.ext (funext fun w => dif_neg w.1.2) (funext fun a => funext fun e => ?_)
    have fits := fits.2 a e
    dsimp only
    split_ifs at fits ⊢
    exacts [by rw [add_sub_cancel_left],by omega]
  case forth =>
    refine fun z _ => funext fun w => ?_
    split_ifs <;> simp

theorem contraction_withoutLoops (δ : Δ) : (N.withoutLoops A).contraction A δ = N.contraction A δ := by
  rw [contraction,contraction,N.sum_assignments_loops]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_congr rfl fun a _ => N.prod_withoutLoops A (A.act a δ) _,prod_univ_sum]
  refine sum_congr rfl fun Y _ => prod_congr rfl fun a _ => prod_congr rfl fun u _ => congrArg _ (funext fun i => ?_)
  dsimp only [withLoops]
  split_ifs with loop
  exacts [by rw [(loop.either_end i.2).2,add_sub_cancel_right],rfl]

theorem energy_withoutLoops_le (δ : Δ) : (N.withoutLoops A).energy A δ ≤ N.energy A δ :=
  sum_le_sum fun a _ => le_add_self.trans_eq <|
    Fintype.sum_subtype_add_sum_subtype N.IsLoop fun e => N.load e (A.act a δ)^2

variable {N} {l r c D : ℕ}

theorem DegreeAtMost.withoutLoops (h : N.DegreeAtMost D) : (N.withoutLoops A).DegreeAtMost D :=
  h.card_at_node (X := {e // ¬N.IsLoop e} × Bool) (Subtype.val_injective.prodMap Function.injective_id)

theorem Tame.card_box_le (h : N.Tame l r c) {X : Type} [Fintype X] [DecidableEq X] {place : X → N.Wire × Bool}
    (injective : Function.Injective place) (u : N.Node) {n : X → ℕ} (short : ∀ x,n x ≤ c*l) :
    (box fun x => if N.node (place x) = u then n x else 0).card ≤ 2^(c*c*l^2) := by
  rw [card_box,← sum_filter,Nat.mul_assoc]
  refine Nat.pow_le_pow_right two_pos ((sum_le_card_nsmul _ _ _ fun x _ => short x).trans ?_)
  exact Nat.mul_le_mul (h.degree.card_at_node injective u) (Nat.mul_le_mul_left c (Nat.le_self_pow two_ne_zero l))

theorem Tame.withoutLoops (h : N.Tame l r c) (r_pos : 0 < r) : (N.withoutLoops A).Tame l r (c + c*c) where
  degree := (h.degree.withoutLoops A).mono (Nat.le_add_right _ _)
  load_le e := (h.mono (Nat.le_add_right _ _)).load_le e
  load_reads e := (h.load_reads e).mono (Nat.le_add_right _ _)
  tensor_reads u := h.reads_nearby A r_pos u fun δ δ' sameTensor sameLoads => by
    simp +contextual only [loopLoad,sameTensor,sameLoads]
  height u δ z := by
    have short (e : N.Wire) : N.loopLoad A δ e ≤ c*l := by
      unfold loopLoad
      split_ifs
      exacts [h.load_le _ _,Nat.zero_le _]
    have few := h.card_box_le (Prod.mk_left_injective false) u short
    exact (HasHeight.sum (fun _ _ => h.height _ _ _) few).mono (le_of_eq (by ring))

end Superlinear.Network
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

def Network.monochromatic {G Δ C : Type} [DecidableEq C] (N : Network G Δ) (color : N.Node → C) : Finset N.Wire :=
  {e | color (N.node (e,true)) = color (N.node (e,false))}

namespace Coloring
open Fintype (linearCombination)
variable {E J : Type} [Fintype E] [Fintype J] [DecidableEq J] {k a : ℕ}

theorem few_solutions {x : J → F2} {value : Word a} (nontrivial : x = 0 → value ≠ 0) :
    2^a*#{θ : J → Word a | linearCombination F2 θ x = value} ≤ Fintype.card (J → Word a) := by
  by_cases zero : x = 0
  · simp [zero,(nontrivial zero).symm]
  have uniform : (unif (J → Word a)).pr (linearCombination F2 · x = value) = (unif (Word a)).pr (· = value) :=
    congrArg (·.pr (· = value)) (law_sum_smul (V := Word a) zero)
  rw [pr_unif_eq,pr_unif,card_word,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm] at uniform
  exact_mod_cast uniform.le

theorem exists_solving_few (x : E → J → F2) (value : E → Word a) (nontrivial : ∀ e,x e = 0 → value e ≠ 0) :
    ∃ θ : J → Word a,2^a*#{e | linearCombination F2 θ (x e) = value e} ≤ Fintype.card E := by
  refine (exists_le_of_sum_le univ_nonempty (g := fun _ : J → Word a => Fintype.card E) ?_).imp fun _ h => h.2
  calc _ = ∑ e,2^a*#{θ : J → Word a | linearCombination F2 θ (x e) = value e} := by
        simp only [card_filter,mul_sum]
        exact sum_comm
    _ ≤ ∑ _e : E,Fintype.card (J → Word a) := sum_le_sum fun e _ => few_solutions (nontrivial e)
    _ = _ := by simp only [sum_const,card_univ,smul_eq_mul,Nat.mul_comm]

def shear (Λ : Word k →ₗ[F2] Word a) : Word a × Word k ≃+ Word a × Word k :=
  AddEquiv.prodComm.trans ((LinearEquiv.skewProd (.refl _ _) (.refl _ _) Λ).toAddEquiv.trans .prodComm)

variable {Δ : Type} [Bits Δ] (N : Network (Word (k + a)) Δ) (A : Translations (Word (k + a)) Δ)
  (θ : N.Node ⊕ Fin k → Word a)

def splitting : Word a × Word k ≃+ Word (k + a) := (shear (linearCombination F2 (θ ∘ .inr))).trans (joinSites k a)

def color (u : N.Node × Word a) : Word a := θ (.inl u.1) + u.2

def coordinates (i : N.Wire × Bool) : Word a × Word k := (joinSites k a).symm (N.offset i)

def features (i : N.Wire × Bool) : N.Node ⊕ Fin k → F2 := Sum.elim (Pi.single (N.node i) 1) (coordinates N i).2

theorem color_at_end (e : N.Wire) (f : Word a) (side : Bool) :
    color N θ ((N.restrict A (splitting N θ)).node ((e,f),side)) =
      f + (linearCombination F2 θ (features N (e,side)) - (coordinates N (e,side)).1) := by
  let Λ := linearCombination F2 (θ ∘ .inr)
  have parts : linearCombination F2 θ (features N (e,side)) =
      θ (.inl (N.node (e,side))) + Λ (coordinates N (e,side)).2 := by
    simp [Λ,Fintype.linearCombination_apply,features,Pi.single_apply]
  rw [parts]
  show θ _ + (f - ((coordinates N (e,side)).1 - Λ (coordinates N (e,side)).2)) = _
  abel

theorem isLoop_of_same {e : N.Wire} (linear : features N (e,true) = features N (e,false))
    (constant : (coordinates N (e,true)).1 = (coordinates N (e,false)).1) : N.IsLoop e := by
  refine ⟨?_,(joinSites k a).symm.injective (Prod.ext constant (funext fun j => congrFun linear (.inr j)))⟩
  by_contra different
  simpa [features,different] using congrFun linear (.inl (N.node (e,true)))

end Coloring

open Coloring in

theorem Network.exists_coloring {Δ : Type} [Bits Δ] {k a : ℕ} (N : Network (Word (k + a)) Δ)
    (A : Translations (Word (k + a)) Δ) (noLoops : ∀ e,¬N.IsLoop e) :
    ∃ (φ : Word a × Word k ≃+ Word (k + a)) (color : N.Node × Word a → Word a),
      #((N.restrict A φ).monochromatic color) ≤ Fintype.card N.Wire := by
  obtain ⟨θ,few⟩ := exists_solving_few (fun e => features N (e,true) - features N (e,false))
    (fun e => (coordinates N (e,true)).1 - (coordinates N (e,false)).1)
    fun e linear constant => noLoops e (isLoop_of_same N (sub_eq_zero.1 linear) (sub_eq_zero.1 constant))
  refine ⟨splitting N θ,color N θ,le_trans ?_ few⟩

  rw [← @card_word a inferInstance,← card_univ,Nat.mul_comm,← card_product]
  refine card_le_card fun (e,f) member => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _,?_⟩,mem_univ _⟩
  have same := ((color_at_end N A θ e f true).symm.trans (mem_filter.1 member).2).trans (color_at_end N A θ e f false)
  rw [map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 (add_left_cancel same)

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network

theorem one_in_eight {C : Type} [Fintype C] [DecidableEq C] {c c₁ c₂ : C} (first : c₁ ≠ c) (second : c₂ ≠ c) :
    Fintype.card (C → Bool) ≤ 8*#{S : C → Bool | S c = true ∧ S c₁ = false ∧ S c₂ = false} := by

  let encode (S : C → Bool) :=
    ((S c,S c₁,S c₂),fun x => if x = c then true else if x = c₁ ∨ x = c₂ then false else S x)
  refine (card_le_card_of_injOn (s := univ)
    (t := univ ×ˢ univ.filter fun S : C → Bool => S c = true ∧ S c₁ = false ∧ S c₂ = false) encode
    (fun S _ => by simp [encode,first,second]) fun S _ S' _ same => funext fun x => ?_).trans (by simp)
  simp only [encode,Prod.mk.injEq] at same
  have := congrFun same.2 x
  grind

theorem exists_heavy_cover {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α] {n : ℕ} (X : Finset α)
    (cover : ι → Finset α) (weight : α → ℕ) (often : ∀ x ∈ X,Fintype.card ι ≤ n*#{S | x ∈ cover S}) :
    ∃ S,∑ x ∈ X,weight x ≤ n*∑ x ∈ cover S,weight x := by
  refine (exists_le_of_sum_le univ_nonempty (f := fun _ : ι => ∑ x ∈ X,weight x) ?_).imp fun _ h => h.2
  calc _ = ∑ x ∈ X,Fintype.card ι*weight x := by rw [sum_const,smul_eq_mul,mul_sum,card_univ]
    _ ≤ ∑ x,n*#{S | x ∈ cover S}*weight x :=
        (sum_le_sum fun x member => Nat.mul_le_mul_right _ (often x member)).trans
          (sum_le_sum_of_subset (subset_univ _))
    _ = n*∑ x,∑ S with x ∈ cover S,weight x := by
        simp only [mul_sum (s := (univ : Finset α)),sum_const,smul_eq_mul,Nat.mul_assoc]
    _ = _ := by
        rw [sum_comm' (t' := univ) (s' := cover) fun _ _ => by simp only [mem_filter,mem_univ,true_and,and_true],
          mul_sum]

variable {G H K Δ C : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ] [Fintype C] [DecidableEq C]

def Network.energyAt (N : Network G Δ) (A : Translations G Δ) (φ : H × K ≃+ G) (δ : Δ) (x : (N.Wire × Bool) × H) : ℕ :=
  ∑ b,N.load x.1.1 (A.act (N.offset x.1 + φ (x.2,b)) δ)^2

theorem Network.sum_energyAt (N : Network G Δ) (A : Translations G Δ) (φ : H × K ≃+ G) (δ : Δ) :
    ∑ x,N.energyAt A φ δ x = 2*N.energy A δ := by
  have oneEnd (i : N.Wire × Bool) : ∑ f,N.energyAt A φ δ (i,f) = ∑ a,N.load i.1 (A.act a δ)^2 :=
    (Fintype.sum_prod_type' _).symm.trans
      (Equiv.sum_comp (φ.toEquiv.trans (Equiv.addLeft (N.offset i))) fun a => N.load i.1 (A.act a δ)^2)
  rw [Fintype.sum_prod_type,sum_congr rfl fun i _ => oneEnd i,Fintype.sum_prod_type,energy,
    sum_comm (s := (univ : Finset G)),mul_sum]
  simp

namespace Indexing
variable {N : Network G Δ} (I : Indexing N H) (A : Translations G Δ) (φ : H × K ≃+ G) (color : N.Node → C) {D : ℕ}

abbrev Eligible (x : (N.Wire × Bool) × H) : Prop :=
  x.1.1 ∉ N.monochromatic color ∧ ∃ i,i.1 ∉ N.monochromatic color ∧ N.node i = N.node x.1 ∧ x.2 ∈ I.copiesOf i

theorem few_ineligible (degree : N.DegreeAtMost D) :
    #{x | ¬I.Eligible color x} ≤ 4*((N.monochromatic color).card*Fintype.card H + Fintype.card N.Wire*D) := by
  let badEnds : Finset (N.Wire × Bool) := N.monochromatic color ×ˢ univ

  let badWire := badEnds ×ˢ (univ : Finset H)
  let badOwner := badEnds.biUnion fun i => N.ends (N.node i) ×ˢ I.copiesOf i
  let noOwner := univ.biUnion fun i => ({i} : Finset (N.Wire × Bool)) ×ˢ I.leftOver (N.node i)
  have reasons : (univ.filter fun x => ¬I.Eligible color x) ⊆ badWire ∪ (badOwner ∪ noOwner) := by
    intro x ineligible
    rw [mem_union,mem_union]
    by_cases mono : x.1.1 ∈ N.monochromatic color
    · exact .inl (by simp [badWire,badEnds,mono])
    by_cases owned : x.2 ∈ (N.ends (N.node x.1)).biUnion I.copiesOf
    · obtain ⟨i,here,belongs⟩ := mem_biUnion.1 owned
      have bad : i.1 ∈ N.monochromatic color :=
        by_contra fun good => (mem_filter.1 ineligible).2 ⟨mono,i,good,mem_ends.1 here,belongs⟩
      exact .inr (.inl (mem_biUnion.2 ⟨i,by simp [badEnds,bad],by simp [mem_ends.1 here,belongs]⟩))
    · exact .inr (.inr (mem_biUnion.2 ⟨x.1,mem_univ _,mem_product.2 ⟨mem_singleton_self _,mem_compl.2 owned⟩⟩))
  have first : badWire.card ≤ badEnds.card*Fintype.card H := (card_product _ _).le
  have second : badOwner.card ≤ badEnds.card*Fintype.card H := card_biUnion_le_card_mul _ _ _ fun i _ => by
    rw [card_product,card_copiesOf,Nat.mul_comm]
    exact N.share_le H _
  have third : noOwner.card ≤ Fintype.card (N.Wire × Bool)*(2*D) := card_biUnion_le_card_mul _ _ _ fun i _ => by
    rw [card_product,card_singleton,Nat.one_mul]
    exact I.card_leftOver degree i
  have ends : badEnds.card = (N.monochromatic color).card*2 := card_product _ _
  rw [ends] at first second
  rw [Fintype.card_prod,Fintype.card_bool] at third
  linarith [card_le_card reasons,card_union_le badWire (badOwner ∪ noOwner),card_union_le badOwner noOwner]

def nearEnds (S : N.Node → Bool) : Finset ((N.Wire × Bool) × H) :=
  univ.image fun x : N.CrossingPair H S × Bool => (x.1.start x.2,(I.crossingWire S x).2)

theorem sum_nearEnds_le (S : N.Node → Bool) (δ : Δ) :
    ∑ x ∈ I.nearEnds S,N.energyAt A φ δ x ≤ (I.pairing A φ S).energy (A.restrict (remaining φ)) δ := by
  refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans (le_of_eq (sum_comm.trans ?_))
  refine sum_congr rfl fun b _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_)
  show _ = N.load (p.start k).1 (A.act (N.offset ((p.start k).1,S (N.node ((p.start k).1,true))))
    (A.act (φ ((I.crossingWire S (p,k)).2,0)) ((A.restrict (remaining φ)).act b δ)))^2
  rw [act_copy,(p.outgoing k).side,act_act]

theorem often_paired {x : (N.Wire × Bool) × H} (eligible : I.Eligible color x) :
    Fintype.card (C → Bool) ≤ 8*#{S : C → Bool | x ∈ I.nearEnds (S ∘ color)} := by
  have differ : ∀ i : N.Wire × Bool,i.1 ∉ N.monochromatic color → color (N.node (oppositeEnd i)) ≠ color (N.node i)
    | (_,false),good,same => good (mem_filter.2 ⟨mem_univ _,same⟩)
    | (_,true),good,same => good (mem_filter.2 ⟨mem_univ _,same.symm⟩)
  obtain ⟨good,owner,ownerGood,sameNode,belongs⟩ := eligible
  obtain ⟨⟨j,k⟩,valid,copy⟩ := I.mem_copiesOf.1 belongs
  rw [sameNode] at valid
  refine (one_in_eight (differ _ good) (sameNode ▸ differ owner ownerGood)).trans
    (Nat.mul_le_mul_left 8 (card_le_card fun S leaves => ?_))

  obtain ⟨inside,first,second⟩ := (mem_filter.1 leaves).2
  let start (k' : Bool) := if k' = k then x.1 else owner
  have crossing (k' : Bool) : N.Outgoing (S ∘ color) (start k') ∧ N.node (start (!k')) = N.node (start k') ∧
      j < N.share H (N.node (start k')) := by
    cases k <;> cases k' <;> simp [start,Outgoing,sameNode,inside,first,second,valid]
  let p : N.CrossingPair H (S ∘ color) :=
    ⟨start,j,fun k' => (crossing k').1,fun k' => (crossing k').2.1,fun k' => (crossing k').2.2⟩
  exact mem_filter.2 ⟨mem_univ _,mem_image.2 ⟨(p,k),mem_univ _,by simp [p,start,crossingWire,copy]⟩⟩

theorem exists_good_colors {Q y : ℕ} {E : ℝ} (Q_pos : 0 < Q) (degree : N.DegreeAtMost D) (loads : ∀ e δ,N.load e δ ≤ y)
    (colored : 32*Q*(N.monochromatic color).card ≤ Fintype.card N.Wire) (copies : 32*Q*D ≤ Fintype.card H)
    (largeEnergy : (Fintype.card N.Wire*Fintype.card G*y^2 : ℕ) ≤ Q*E) (δ : Δ) :
    ∃ S : C → Bool,N.energy A δ ≤ 4*(I.pairing A φ (S ∘ color)).energy (A.restrict (remaining φ)) δ + E / 8 := by

  obtain ⟨S,heavy⟩ := exists_heavy_cover (univ.filter (I.Eligible color)) (fun S : C → Bool => I.nearEnds (S ∘ color))
    (N.energyAt A φ δ) fun x eligible => I.often_paired color (mem_filter.1 eligible).2
  have paired := heavy.trans (Nat.mul_le_mul_left 8 (I.sum_nearEnds_le A φ (S ∘ color) δ))
  have total := (sum_filter_add_sum_filter_not univ (I.Eligible color) _).trans (N.sum_energyAt A φ δ)

  have few : 4*Q*#{x | ¬I.Eligible color x} ≤ Fintype.card N.Wire*Fintype.card H := by
    linarith [Nat.mul_le_mul_left Q (I.few_ineligible color degree),Nat.mul_le_mul_right (Fintype.card H) colored,
      Nat.mul_le_mul_left (Fintype.card N.Wire) copies]
  generalize univ.filter (fun x => ¬I.Eligible color x) = others at total few
  have each : ∑ x ∈ others,N.energyAt A φ δ x ≤ others.card*(Fintype.card K*y^2) :=
    sum_le_card_nsmul _ _ _ fun _ _ => sum_le_card_nsmul _ _ _ fun _ _ => Nat.pow_le_pow_left (loads _ _) 2
  generalize ∑ x ∈ others,N.energyAt A φ δ x = lost at total each
  have little : Q*(4*lost) ≤ Fintype.card N.Wire*Fintype.card G*y^2 := by
    rw [← Fintype.card_congr φ.toEquiv,Fintype.card_prod]
    linarith [Nat.mul_le_mul_left Q each,Nat.mul_le_mul_right (Fintype.card K*y^2) few]
  have little : 4*(lost : ℝ) ≤ E :=
    le_of_mul_le_mul_left (le_trans (by exact_mod_cast little) largeEnergy) (Nat.cast_pos.2 Q_pos)
  refine ⟨S,?_⟩
  generalize (I.pairing A φ (S ∘ color)).energy (A.restrict (remaining φ)) δ = onPairs at paired ⊢
  have all : (2*N.energy A δ : ℝ) ≤ 8*onPairs + lost := by
    exact_mod_cast total.ge.trans (Nat.add_le_add_right paired lost)
  linarith

end Indexing
end Superlinear
end

noncomputable section
namespace Superlinear.Pairing
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

def oldEnds {W : Type} (P : Pairing W) (y : P.Pair × Terminal → ℕ) (z : W × Bool → ℕ) (i : W × Bool) : ℕ :=
  (P.kind i.1).elim (fun x => y (x.1,x.2,i.2)) fun _ => z i

def moved {W : Type} (P : Pairing W) (o : Merging) (i : W × Bool) : W × Bool :=
  (P.kind i.1).elim (fun x => P.terminal (x.1,o.attached (x.2,i.2))) fun _ => i

variable {N : Network G Δ} (P : Pairing N.Wire) (A : Translations G Δ) {o : Merging} (gadget : P.Pair → Δ → Gadget o)

def factorAt (δ : Δ) (y : P.Pair × Terminal → ℕ) (z : N.Wire × Bool → ℕ) (x : P.Pair × Terminal) : ℝ :=
  (gadget x.1 (A.act (N.offset (P.terminal x)) δ)).factor x.2 (fun i => y (x.1,i)) fun i => z (P.terminal (x.1,i))

def withFactors (u : N.Node) (δ : Δ) (y : P.Pair × Terminal → ℕ) (z : N.Wire × Bool → ℕ) : ℝ :=
  (∏ x with N.node (P.terminal x) = u,P.factorAt A gadget δ y z x)*N.tensor u δ (P.oldEnds y z)

variable {P} (merged : P.Merged N o)
include merged

theorem withFactors_local {u : N.Node} {δ : Δ} {y y' : P.Pair × Terminal → ℕ} {z z' : N.Wire × Bool → ℕ}
    (old : ∀ x,N.node (P.terminal x) = u → y x = y' x) (new : ∀ i,N.node (P.moved o i) = u → z i = z' i) :
    P.withFactors A gadget u δ y z = P.withFactors A gadget u δ y' z' := by
  refine congrArg₂ (·*·) (prod_congr rfl fun x here => ?_) (N.tensor_local _ _ _ _ fun ⟨e,side⟩ here => ?_)
  · have atHost {i : Terminal} (together : o.Together i x.2) : N.node (P.terminal (x.1,i)) = u :=
      (merged x.1 _ _ together).1.trans (mem_filter.1 here).2
    exact Gadget.factor_local _ _ _ _ _ _ (fun i together => old _ (atHost together))
      fun i together => new _ (by simpa [moved] using atHost together)
  · rcases P.paired_or_single e with ⟨p,k,rfl⟩ | ⟨r,rfl⟩
    · simpa [oldEnds] using old (p,k,side) here
    · simpa [oldEnds] using new (P.single r,side) (by simpa [moved] using here)

abbrev rewired : Network G Δ where
  Node := N.Node
  Wire := N.Wire
  node i := N.node (P.moved o i)
  offset i := N.offset (P.moved o i)
  load e δ := (P.kind e).elim (fun x => (gadget x.1 δ).load x.2) fun _ => N.load e δ
  tensor u δ z :=
    ∑ y ∈ box fun x => if N.node (P.terminal x) = u then N.loadAtEnd A (P.terminal x) δ else 0,
      P.withFactors A gadget u δ y z
  tensor_local _ _ _ _ same := sum_congr rfl fun _ _ => withFactors_local A gadget merged (fun _ _ => rfl) same

theorem prod_factors (δ : Δ) (Y : P.Pair × G → Terminal → ℕ) (z : N.Wire × G → ℕ) :
    ∏ a,∏ x,P.factorAt A gadget (A.act a δ) (fun x => Y (x.1,a + N.offset (P.terminal x)) x.2)
      (fun i => z (i.1,a + N.offset (P.moved o i))) x =
    ∏ p : P.Pair × G,∏ t,(gadget p.1 (A.act p.2 δ)).factor t (Y p) fun i => z (P.wire p.1 i.1,p.2) := by
  simp only [factorAt,moved,kind_wire,Sum.elim_inl]
  rw [prod_comm,Fintype.prod_prod_type,Fintype.prod_prod_type]
  refine prod_congr rfl fun p _ => Eq.trans (prod_congr rfl fun t _ => ?_) prod_comm
  refine Fintype.prod_equiv (Equiv.addRight (N.offset (P.terminal (p,t)))) _ _ fun a => ?_
  dsimp only [Equiv.coe_addRight]
  rw [act_act,add_comm _ a]
  refine Gadget.factor_local _ _ _ _ _ _ (fun i together => ?_) fun i together => ?_
  all_goals rw [(merged p _ _ together).2]

theorem prod_rewired (δ : Δ) (z : N.Wire × G → ℕ) :
    (∏ a,∏ u,(rewired A gadget merged).tensor u (A.act a δ) fun i => z (i.1,a + N.offset (P.moved o i))) =
    ∑ Y ∈ P.endValues A δ,
      (∏ p,∏ t,(gadget p.1 (A.act p.2 δ)).factor t (Y p) fun i => z (P.wire p.1 i.1,p.2)) *
      N.term A δ (P.numberAtEnd Y fun r => z (P.single r.1,r.2)) := by

  have site (δ : Δ) (z : N.Wire × Bool → ℕ) : ∏ u,(rewired A gadget merged).tensor u δ z =
      ∑ y ∈ box fun x => N.loadAtEnd A (P.terminal x) δ,∏ u,P.withFactors A gadget u δ y z :=
    prod_sum_owned (fun x => N.node (P.terminal x)) (fun x => N.loadAtEnd A (P.terminal x) δ)
      (fun u y => P.withFactors A gadget u δ y z)
      fun _ _ _ same => withFactors_local A gadget merged same fun _ _ => rfl
  rw [prod_congr rfl fun a _ => site (A.act a δ) fun i => z (i.1,a + N.offset (P.moved o i)),prod_univ_sum]

  symm
  refine sum_nbij' (fun Y a x => Y (x.1,a + N.offset (P.terminal x)) x.2)
    (fun X p i => X (p.2 - N.offset (P.terminal (p.1,i))) (p.1,i))
    ?byNodes ?byPairs (fun _ _ => by simp) (fun _ _ => by simp) fun Y _ => ?term
  case byNodes =>
    simp only [mem_endValues,Fintype.mem_piFinset,mem_range,Network.loadAtEnd,act_act]
    exact fun Y fits a x => add_comm a _ ▸ fits (x.1,a + N.offset (P.terminal x)) x.2
  case byPairs =>
    simp only [mem_endValues,Fintype.mem_piFinset,mem_range,Network.loadAtEnd,act_act]
    exact fun X fits p i => by simpa only [add_sub_cancel] using fits (p.2 - N.offset (P.terminal (p.1,i))) (p.1,i)
  case term =>
    rw [← prod_factors A gadget merged]
    simp only [withFactors,prod_mul_distrib,prod_fiberwise]
    refine congrArg _ (prod_congr rfl fun a _ => prod_congr rfl fun u _ => congrArg _ (funext fun ⟨e,side⟩ => ?_))
    rcases P.paired_or_single e with ⟨p,k,rfl⟩ | ⟨r,rfl⟩ <;> simp [numberAtEnd,oldEnds,moved]

theorem contraction_rewired (δ : Δ) : (rewired A gadget merged).contraction A δ =
    ∑ Y ∈ P.endValues A δ,(∏ p,(gadget p.1 (A.act p.2 δ)).value (Y p))*P.opened A δ Y := by
  rw [Network.contraction,sum_congr rfl fun z _ => prod_rewired A gadget merged δ z,sum_comm]
  refine sum_congr rfl fun Y _ => ?_

  rw [Network.assignments,P.sum_box fun e => (rewired A gadget merged).load e.1 (A.act e.2 δ)]
  simp only [kind_wire,kind_single,Sum.elim_inl,Sum.elim_inr,Gadget.value,opened]
  rw [prod_univ_sum,sum_mul_sum]

theorem rewired_degree {D : ℕ} (degree : N.DegreeAtMost D) : (rewired A gadget merged).DegreeAtMost (2*D) := by
  intro u

  let mover (i : N.Wire × Bool) := (P.kind i.1).elim (fun x => P.terminal (x.1,nearEnd true)) fun _ => i
  have covered : (rewired A gadget merged).ends u ⊆ N.ends u ∪ (N.ends u).image mover := by
    rintro ⟨e,side⟩ here
    have here : N.node (P.moved o (e,side)) = u := (mem_filter.1 here).2
    rcases P.paired_or_single e with ⟨p,k,rfl⟩ | ⟨r,rfl⟩ <;>
      simp only [moved,kind_wire,kind_single,Sum.elim_inl,Sum.elim_inr,Merging.attached] at here
    · split_ifs at here with moves
      · exact mem_union_right _ (mem_image.2 ⟨_,Network.mem_ends.2 here,by cases moves.2; simp [mover]⟩)
      · exact mem_union_left _ (Network.mem_ends.2 here)
    · exact mem_union_left _ (Network.mem_ends.2 here)
  calc _ ≤ (N.ends u).card + ((N.ends u).image mover).card := (card_le_card covered).trans (card_union_le _ _)
    _ ≤ 2*D := by linarith [degree u,card_image_le (s := N.ends u) (f := mover)]

theorem rewired_tame {l r c : ℕ} (tame : N.Tame l r c) (r_pos : 0 < r) (reads : ∀ p,Reads c (gadget p))
    (loads : ∀ p δ k,(gadget p δ).load k ≤ c*l)
    (heights : ∀ p δ t x z,HasHeight (c*l^2) ((gadget p δ).factor t x z)) :
    (rewired A gadget merged).Tame l r (2*(c + c*c)) where
  degree := (rewired_degree A gadget merged tame.degree).mono (by omega)
  load_le e δ := by
    refine le_trans ?_ (Nat.mul_le_mul_right l (by omega : c ≤ _))
    rcases P.paired_or_single e with ⟨p,k,rfl⟩ | ⟨r,rfl⟩ <;> simp [loads,tame.load_le]
  load_reads e := by
    refine .mono (r := c) ?_ (by omega)
    rcases P.paired_or_single e with ⟨p,k,rfl⟩ | ⟨r,rfl⟩
    exacts [by simpa using (reads p).map (·.load k),by simpa using tame.load_reads (P.single r)]
  tensor_reads u := by

    let atNode := univ.filter fun x => N.node (P.terminal x) = u
    have old : Reads ((c + c*c)*r) fun δ =>
        (N.tensor u δ,fun x => if N.node (P.terminal x) = u then N.loadAtEnd A (P.terminal x) δ else 0) :=
      tame.reads_nearby A r_pos u fun δ δ' sameTensor sameLoads =>
        Prod.ext sameTensor (funext fun x => ite_congr rfl (sameLoads _) fun _ => rfl)
    have new : Reads (atNode.card*c) fun δ (x : atNode) => gadget x.1.1 (A.act (N.offset (P.terminal x)) δ) :=
      .of_family atNode (fun x => (reads x.1).comp (A.wiring (N.offset (P.terminal x))))
        fun δ δ' same => funext fun x => same x.1 x.2
    have few : (c + c*c)*r + atNode.card*c ≤ 2*(c + c*c)*r := by
      have ends : atNode.card ≤ c := tame.degree.card_at_node P.terminal_injective u
      linarith [Nat.mul_le_mul_right c ends,Nat.le_mul_of_pos_right (c*c) r_pos,Nat.zero_le (c*r)]
    refine ((old.pair new).mono few).determines fun δ δ' same => ?_
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨sameTensor,sameLoads⟩,sameGadgets⟩ := same
    refine funext fun z => sum_congr (congrArg box sameLoads) fun y _ => ?_
    refine congrArg₂ (·*·) (prod_congr rfl fun x here => ?_) (congrFun sameTensor _)
    exact congrArg (Gadget.factor · _ _ _) (congrFun sameGadgets ⟨x,here⟩)
  height u δ z := by
    have terms := tame.card_box_le P.terminal_injective u (n := fun x => N.loadAtEnd A (P.terminal x) δ)
      fun _ => tame.load_le _ _
    have factors := tame.degree.card_at_node P.terminal_injective u
    refine .mono (.sum (fun _ _ => (HasHeight.prod fun _ _ => heights _ _ _ _ _).mul (tame.height _ _ _)) terms) ?_
    linarith [Nat.mul_le_mul_right (c*l^2) factors,Nat.zero_le (c*l^2)]

end Superlinear.Pairing
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {k a D wires y c : ℕ} {Δ : Type} [Bits Δ] {f : Frame}

structure Network.Bounded (N : Network (Word k) Δ) (f : Frame) (degree wires load tame : ℕ) : Prop where
  degree_le : N.DegreeAtMost degree
  wires_le : Fintype.card N.Wire*2^k ≤ wires
  load_le : ∀ e δ,N.load e δ ≤ load
  load_tame : load ≤ tame*2^f.h
  isTame : N.Tame (2^f.h) f.r tame

def Frame.LowEnergyAreEasy (f : Frame) (dim degree ports wires load : ℕ) (energy : ℝ) (tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    N.Bounded f degree wires load tame → degree*(Fintype.card N.Node*2^dim) ≤ ports →
    Easy f.budget A cost (fun δ => N.energy A δ ≤ energy) (N.contraction A)

namespace Network.Bounded

theorem withoutLoops {N : Network (Word k) Δ} (h : N.Bounded f D wires y c) (A : Translations (Word k) Δ) :
    (N.withoutLoops A).Bounded f D wires y (c + c*c) where
  degree_le := h.degree_le.withoutLoops A
  wires_le := (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)).trans h.wires_le
  load_le _ _ := h.load_le _ _
  load_tame := h.load_tame.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  isTame := h.isTame.withoutLoops A f.r_pos

theorem restrict {N : Network (Word (k + a)) Δ} (h : N.Bounded f D wires y c) (A : Translations (Word (k + a)) Δ)
    (φ : Word a × Word k ≃+ Word (k + a)) : (N.restrict A φ).Bounded f D wires y c where
  degree_le u := (N.card_ends_restrict A φ u).trans (h.degree_le u.1)
  wires_le := by
    refine le_of_eq_of_le ?_ h.wires_le
    show Fintype.card (N.Wire × Word a)*_ = _
    rw [Fintype.card_prod,card_word]
    ring
  load_le _ _ := h.load_le _ _
  load_tame := h.load_tame
  isTame := h.isTame.restrict A φ

theorem orient {N : Network (Word k) Δ} (h : N.Bounded f D wires y c) (A : Translations (Word k) Δ)
    (start : N.Wire → Bool) : (N.orient A start).Bounded f D wires y c where
  degree_le u := (N.card_ends_orient A start u).trans (h.degree_le u)
  wires_le := h.wires_le
  load_le _ _ := h.load_le _ _
  load_tame := h.load_tame
  isTame := h.isTame.orient A start

end Network.Bounded
end Superlinear
end

noncomputable section
namespace Superlinear
open Finset

def outwardWeight : ℕ := 204*10240^2

def inwardWeight : ℕ := 20

def totalWeight : ℕ := outwardWeight + inwardWeight

def roundingEnergy (y : ℕ) : ℕ := 10^13*(y + 1)

def gadgetHeight (y : ℕ) : ℕ := 2000*(y + 1)^2

structure SavingTerm (y : ℕ) (p : Bool → ℕ) where
  value : (Terminal → ℕ) → ℝ
  gadget : ∀ o,Gadget o
  computes : ∀ o,(gadget o).Computes p (gadgetHeight y) value
  load_le : ∀ o k,(gadget o).load k ≤ 2*y + 512

  saves : outwardWeight*(gadget .outward).energy + inwardWeight*(gadget .inward).energy ≤
    (totalWeight - 1)*∑ k,p k^2 + roundingEnergy y

namespace SavingTerm
variable {y s t m d r : ℕ} {p : Bool → ℕ}

def Enough (y : ℕ) (p : Bool → ℕ) (s t : ℕ) : Prop :=
  102*10240^2*s^2 + 20*(t^2 + p true^2) ≤
    (204*10240^2 + 19)*(p false^2 + p true^2) + 10^12*(y + 1)

theorem of_gadgets {Ψ : (Terminal → ℕ) → ℝ} (loads : ∀ k,p k ≤ y) (enough : Enough y p s t)
    (outward : ∃ g : Gadget .outward,g.Computes p (gadgetHeight y) Ψ ∧ g.load = fun _ => (s + 1) / 2)
    (inward : ∃ g : Gadget .inward,g.Computes p (gadgetHeight y) Ψ ∧ g.load = fun k => if k then p true else t)
    (few : s ≤ 2*y + 2 ∧ t ≤ 2*y + 512) : ∃ term : SavingTerm y p,term.value = Ψ := by
  obtain ⟨out,out_computes,out_load⟩ := outward
  obtain ⟨inn,inn_computes,inn_load⟩ := inward
  refine ⟨⟨Ψ,fun | .inward => inn | .outward => out,fun | .inward => inn_computes | .outward => out_computes,
    ?loads,?saves⟩,rfl⟩
  case loads =>
    have := loads true
    rintro (_ | _) k <;> simp only [inn_load,out_load]
    · split_ifs <;> omega
    · omega
  case saves =>
    rw [show totalWeight - 1 = 204*10240^2 + 19 by decide]
    simp only [Gadget.energy,out_load,inn_load,Fintype.sum_bool,outwardWeight,inwardWeight,roundingEnergy,
      ite_true,Bool.false_eq_true,ite_false]
    have halves := Nat.pow_le_pow_left (Nat.mul_div_le (s + 1) 2) 2
    generalize (s + 1) / 2 = half at halves ⊢
    unfold Enough at enough
    linarith [Nat.zero_le y,few.1]

def HasLoads (p : Bool → ℕ) (m d : ℕ) : Prop := p false = m ∧ p true = m + d ∨ p false = m + d ∧ p true = m

theorem exists_hasLoads (p : Bool → ℕ) : ∃ m d,HasLoads p m d :=
  ⟨min (p false) (p true),max (p false) (p true) - min (p false) (p true),by unfold HasLoads; omega⟩

theorem HasLoads.enough_of_unequal (loads : HasLoads p m d) (unequal : m + d ≤ 10240*d) :
    Enough y p (p false + p true) (p false + p true) := by
  rcases loads with ⟨first,second⟩ | ⟨first,second⟩ <;> rw [Enough,first,second] <;>
    linarith [Nat.pow_le_pow_left unequal 2,(m*d).zero_le,(m^2).zero_le,(d^2).zero_le,y.zero_le]

theorem HasLoads.enough_of_first (loads : HasLoads p m d) (close : 10240*d ≤ m + d)
    (few : 10*r ≤ 9*(m + d) + 512) (small : m + d ≤ y) : Enough y p (p false + p true) r := by
  rcases loads with ⟨first,second⟩ | ⟨first,second⟩ <;> rw [Enough,first,second] <;>
    linarith [Nat.pow_le_pow_left few 2,Nat.mul_le_mul_left m close,Nat.mul_le_mul_left d close,(m*d).zero_le,
      (m^2).zero_le,(d^2).zero_le,y.zero_le]

theorem HasLoads.enough_of_second (loads : HasLoads p m d) (close : 10240*d ≤ m + d)
    (few : 256*r ≤ 511*(m + d) + 512) (small : m + d ≤ y) : Enough y p r (p false + p true) := by
  rcases loads with ⟨first,second⟩ | ⟨first,second⟩ <;> rw [Enough,first,second] <;>
    linarith [Nat.pow_le_pow_left few 2,Nat.mul_le_mul_left m close,Nat.mul_le_mul_left d close,(m*d).zero_le,
      (m^2).zero_le,(d^2).zero_le,y.zero_le]

def AddUpToPair (first second : SavingTerm y p) : Prop :=
  ∀ x,FitsPair p x → first.value x + second.value x = 2^y*(ind (∀ k,x (nearEnd k) = x (farEnd k)))

theorem of_unequal (small : ∀ k,p k ≤ y) (loads : HasLoads p m d) (unequal : m + d ≤ 10240*d) :
    ∃ first second : SavingTerm y p,AddUpToPair first second := by
  have height (on : Prop) (a a' b b' : ℕ) : HasHeight (gadgetHeight y) (2^y*(ind (on ∧ a = b ∧ a' = b'))) := by
    have := Nat.le_self_pow two_ne_zero (y + 1)
    exact ((HasHeight.two_pow y).mul (.ind (h := 0) _)).mono (by unfold gadgetHeight; omega)
  have term (on : Prop) := of_gadgets small (loads.enough_of_unequal unequal) (plain_outward_gadget p (height on))
    (plain_inward_gadget p (height on)) (by have := And.intro (small false) (small true); omega)
  obtain ⟨⟨first,first_value⟩,second,second_value⟩ := And.intro (term True) (term False)
  exact ⟨first,second,fun x _ => by simp [first_value,second_value]⟩

theorem of_nearly_equal (small : ∀ k,p k ≤ y) (loads : HasLoads p m d) (close : 10240*d ≤ m + d) :
    ∃ first second : SavingTerm y p,AddUpToPair first second := by
  obtain ⟨r,r',vertical,horizontal,few,few',sendsDown,sendsAcross,identity⟩ := crossing_wires (m + d)
  obtain ⟨larger,first_le,second_le⟩ : m + d ≤ y ∧ p false ≤ m + d ∧ p true ≤ m + d := by
    have := And.intro (small false) (small true)
    unfold HasLoads at loads
    omega

  have square := Nat.le_self_pow two_ne_zero (y + 1)
  have scaled : y - (m + d) + 512*(m + d + 1)^2 ≤ 513*(y + 1)^2 := by
    have := Nat.pow_le_pow_left (Nat.add_le_add_right larger 1) 2
    omega
  have height : gadgetHeight y = 2000*(y + 1)^2 := rfl

  obtain ⟨first,first_value⟩ := of_gadgets small (loads.enough_of_first close few larger)
    (plain_outward_gadget p fun a a' b b' => ((sendsDown.scale _ scaled).height (a,a') (b,b')).mono (by omega))
    ((sendsDown.scale (y - (m + d)) (by omega)).inward_gadget fun _ _ => rfl) (by omega)

  obtain ⟨second,second_value⟩ := of_gadgets small (loads.enough_of_second close few' larger)
    ((sendsAcross.scale (y - (m + d)) (by omega)).outward_gadget fun _ _ => rfl)
    (plain_inward_gadget p fun a a' b b' => ((sendsAcross.scale _ scaled).height (a,b') (a',b)).mono (by omega))
    (by omega)
  refine ⟨first,second,fun x fits => ?_⟩
  have fits (i : Terminal) : x i < 2^(m + d) :=
    (fits i).trans_le (Nat.pow_le_pow_right two_pos (by cases i.1 <;> assumption))
  simp only [first_value,second_value,Bool.forall_bool,ofLeftAndRight]
  rw [← mul_add,identity _ (fits _) _ (fits _) _ (fits _) _ (fits _),← mul_assoc,← pow_add,
    Nat.sub_add_cancel larger]

end SavingTerm

open SavingTerm in

theorem rewrite_pair {y : ℕ} {p : Bool → ℕ} (small : ∀ k,p k ≤ y) : ∃ term : Bool → SavingTerm y p,
    ∀ x,FitsPair p x → ∑ ξ,(term ξ).value x = 2^y*(ind (∀ k,x (nearEnd k) = x (farEnd k))) := by
  obtain ⟨m,d,loads⟩ := exists_hasLoads p
  obtain ⟨first,second,total⟩ :=
    (Nat.le_total (m + d) (10240*d)).elim (of_unequal small loads) (of_nearly_equal small loads)
  exact ⟨fun ξ => cond ξ first second,fun x fits => (Fintype.sum_bool _).trans (total x fits)⟩

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

section
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

def Budget.IsLocalSum (t : Budget) (A : Translations G Δ) (g : ℕ) (total : Δ → ℕ) : Prop :=
  ∃ (q : Δ → ℕ) (s : ℕ),(total = fun δ => ∑ a,q (A.act a δ)) ∧ (∀ δ,total δ < 2^(2*t.w)) ∧
    HasCirc (fun δ => bin (2*t.w) (q δ)) s ∧ s*Fintype.card G ≤ g*t.unit

variable {t : Budget} {A : Translations G Δ} {g g' : ℕ} {θ : ℝ} {F : Δ → ℝ}

theorem Budget.IsLocalSum.mono {total : Δ → ℕ} (h : t.IsLocalSum A g total) (le : g ≤ g') :
    t.IsLocalSum A g' total := by
  obtain ⟨q,s,sum,fits,circuit,cost⟩ := h
  exact ⟨q,s,sum,fits,circuit,cost.trans (Nat.mul_le_mul_right _ le)⟩

theorem Easy.or_small {total : Δ → ℕ} {P : Δ → Prop} (sites : t.Allows G) (g_pos : 0 < g) (θ_nonneg : 0 ≤ θ)
    (isLocal : t.IsLocalSum A g total) (small : Easy t A g (fun δ => total δ ≤ θ) F) (other : Easy t A g P F) :
    Easy t A (85*g) (fun δ => total δ ≤ θ ∨ P δ) F := by
  obtain ⟨q,s,rfl,fits,circuit,cost⟩ := isLocal
  refine (Easy.cases (g := g) sites circuit cost fits ⌊θ⌋₊ ?below ?above).mono (by omega)
  case below => exact small.weaken le_rfl fun δ h => ⟨(Nat.le_floor_iff θ_nonneg).1 h.2,rfl⟩
  case above => exact other.weaken le_rfl fun δ h => ⟨h.1.resolve_left fun low => h.2.not_ge (Nat.le_floor low),rfl⟩

theorem Easy.of_some_small {ι : Type} [Fintype ι] [Nonempty ι] {total : ι → Δ → ℕ} (sites : t.Allows G) (g_pos : 0 < g)
    (θ_nonneg : 0 ≤ θ) (isLocal : ∀ i,t.IsLocalSum A g (total i)) (each : ∀ i,Easy t A g (fun δ => total i δ ≤ θ) F) :
    Easy t A (85^Fintype.card ι*g) (fun δ => ∃ i,total i δ ≤ θ) F := by
  classical
  suffices tried : ∀ S : Finset ι,Easy t A (85^S.card*g) (fun δ => ∃ i ∈ S,total i δ ≤ θ) F from
    (tried univ).weaken le_rfl fun δ some => ⟨some.imp fun i low => ⟨mem_univ i,low⟩,rfl⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact (each (Classical.arbitrary ι)).weaken (by simp) (by simp)
  | insert i S new ih =>
    have grown : g ≤ 85^S.card*g := Nat.le_mul_of_pos_left g (Nat.pow_pos (by omega))
    refine (or_small sites (g_pos.trans_le grown) θ_nonneg ((isLocal i).mono grown) ((each i).mono grown) ih).weaken ?_
      fun δ some => ⟨by simpa only [mem_insert,exists_eq_or_imp] using some,rfl⟩
    rw [card_insert_of_notMem new,pow_succ',Nat.mul_assoc]

end

variable {k D wires y c g : ℕ} {Δ : Type} [Bits Δ] {f : Frame} {A : Translations (Word k) Δ}

def Network.weightedEnergy (N : Network (Word k) Δ) (A : Translations (Word k) Δ) (weight : N.Wire → ℕ) (δ : Δ) : ℕ :=
  ∑ a,∑ e,weight e*N.load e (A.act a δ)^2

theorem Network.weightedEnergy_one (N : Network (Word k) Δ) (δ : Δ) :
    N.weightedEnergy A (fun _ => 1) δ = N.energy A δ := by
  simp only [weightedEnergy,energy,Nat.one_mul]

structure Frame.CanCount (f : Frame) (dim wires least cost : ℕ) : Prop where
  sites : f.budget.Allows (Word dim)
  wires_le : wires ≤ 64*f.budget.unit

  thick : least ≤ f.h

  cost_ge : f.h ≤ cost

theorem Frame.CanCount.mono {k' least least' g' : ℕ} (h : f.CanCount k wires least g) (dim : k' ≤ k := by omega)
    (thick : least' ≤ least := by omega) (cost : g ≤ g' := by omega) : f.CanCount k' wires least' g' :=
  ⟨h.sites.fewer dim,h.wires_le,thick.trans h.thick,h.cost_ge.trans cost⟩

def countingCost (c : ℕ) : ℕ := totalWeight*c^2 + 64*(2^c*(c + 6)) + 990

theorem countingCost_pos (c : ℕ) : 0 < countingCost c := Nat.succ_pos _

theorem Network.Bounded.isLocalSum {N : Network (Word k) Δ} {weight : N.Wire → ℕ} (bounded : N.Bounded f D wires y c)
    (counts : f.CanCount k wires (countingCost c) g) (weights : ∀ e,weight e ≤ totalWeight) :
    f.budget.IsLocalSum A (countingCost c*f.h) (N.weightedEnergy A weight) := by
  have few := bounded.wires_le.trans counts.wires_le
  have thick := counts.thick
  unfold countingCost at thick ⊢

  have short (e δ) : weight e*N.load e δ^2 < 2^(3*f.h) :=
    calc _ ≤ totalWeight*(c*2^f.h)^2 :=
          Nat.mul_le_mul (weights e) (Nat.pow_le_pow_left (bounded.isTame.load_le e δ) 2)
      _ = totalWeight*c^2*(2^f.h)^2 := by ring
      _ < 2^f.h*(2^f.h)^2 :=
          Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self) (by positivity)
      _ = _ := by ring
  have table (e) : HasCirc (fun δ => bin (3*f.h) (weight e*N.load e δ^2)) (2^c*((c + 6)*f.h)) := by
    refine ((bounded.isTame.load_reads e).map fun n => bin (3*f.h) (weight e*n^2)).hasCirc.mono ?_
    rw [len_word]
    exact Nat.mul_le_mul_left _ (by linarith [Nat.le_mul_of_pos_right c (by omega : 0 < f.h)])
  have circuit : HasCirc (fun δ => bin (2*f.budget.w) (∑ e,weight e*N.load e δ^2)) _ :=
    (Circ.bin_sum_num (HasCirc.pi_const table)).congr fun δ => by simp only [num_bin (short _ _)]
  refine ⟨_,_,rfl,fun δ => ?fits,circuit,?cost⟩
  case fits =>
    have long : 2^7 ≤ 2^f.budget.w := (Nat.pow_le_pow_right two_pos (by omega)).trans
      ((Nat.le_mul_of_pos_left _ f.budget.unit_pos).trans f.counters)
    refine (sum_le_card_nsmul _ _ _ fun a _ => sum_le_card_nsmul _ _ _ fun e _ => (short e _).le).trans_lt ?_
    simp only [smul_eq_mul,card_univ,card_word,Nat.two_mul,pow_add 2 f.budget.w]
    linarith [Nat.mul_le_mul_right (2^(3*f.h)) few,f.counters,Nat.mul_le_mul_right (2^f.budget.w) long]
  case cost =>
    have counters := Nat.mul_le_mul_left f.h (Easy.counter_costs counts.sites).2.1
    rw [card_word] at counters ⊢
    linarith [Nat.mul_le_mul_left f.h few,Nat.mul_le_mul_left (2^c*((c + 6)*f.h)) few,
      Nat.zero_le (totalWeight*c^2*f.h*f.budget.unit)]

theorem Easy.of_some_low_energy {ι : Type} [Fintype ι] [Nonempty ι] {θ : ℝ} {F : Δ → ℝ} (N : ι → Network (Word k) Δ)
    (weight : ∀ i,(N i).Wire → ℕ) (counts : f.CanCount k wires (countingCost c) g)
    (bounded : ∀ i,(N i).Bounded f D wires y c) (weights : ∀ i e,weight i e ≤ totalWeight) (θ_nonneg : 0 ≤ θ)
    (each : ∀ i,Easy f.budget A g (fun δ => (N i).weightedEnergy A (weight i) δ ≤ θ) F) :
    Easy f.budget A (85^Fintype.card ι*(countingCost c*g))
      (fun δ => ∃ i,(N i).weightedEnergy A (weight i) δ ≤ θ) F :=
  have g_pos : 0 < g := (countingCost_pos c).trans_le (counts.thick.trans counts.cost_ge)
  of_some_small counts.sites (Nat.mul_pos (countingCost_pos c) g_pos) θ_nonneg
    (fun i => ((bounded i).isLocalSum counts (weights i)).mono (Nat.mul_le_mul_left _ counts.cost_ge))
    fun i => (each i).mono (Nat.le_mul_of_pos_left g (countingCost_pos c))

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {k b c D wires y : ℕ} {Δ U : Type} [Bits Δ] [Fintype U] [DecidableEq U] {f : Frame}
  {N : Network (Word k) Δ} {A : Translations (Word k) Δ}

def savingTerm (y : ℕ) (p : Bool → ℕ) : Bool → SavingTerm y fun k => min (p k) y :=
  (rewrite_pair fun k => min_le_right (p k) y).choose

theorem sum_savingTerm {p : Bool → ℕ} {x : Terminal → ℕ} (fits : FitsPair (fun k => min (p k) y) x) :
    ∑ ξ,(savingTerm y p ξ).value x = 2^y*(ind (∀ k,x (nearEnd k) = x (farEnd k))) :=
  (rewrite_pair fun k => min_le_right (p k) y).choose_spec x fits

def Pairing.weight {W : Type} (P : Pairing W) (e : W) : ℕ :=
  (P.kind e).elim (fun _ => totalWeight - 1) fun _ => totalWeight

theorem Pairing.weight_le {W : Type} (P : Pairing W) (e : W) : P.weight e ≤ totalWeight := by
  unfold weight
  cases P.kind e
  exacts [Nat.sub_le _ _,le_rfl]

theorem Pairing.weightedEnergy_add_energy (P : Pairing N.Wire) (A : Translations (Word k) Δ) (δ : Δ) :
    N.weightedEnergy A P.weight δ + P.energy A δ = totalWeight*N.energy A δ := by
  rw [weightedEnergy,Pairing.energy,Network.energy,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  obtain ⟨n,total⟩ : ∃ n,totalWeight = n + 1 := ⟨outwardWeight + 19,rfl⟩
  simp only [P.sum_wires,weight,P.kind_wire,P.kind_single,Sum.elim_inl,Sum.elim_inr,← mul_sum,total,
    Nat.add_sub_cancel]
  ring

namespace Plan
variable (plan : Plan N A U b)

abbrev Selection : Type := Word k → plan.pairing.Pair → Bool

def loads (p : plan.pairing.Pair) (δ : Δ) (second : Bool) : ℕ := N.load (plan.pairing.wire p second) δ

def gadget (y : ℕ) (o : Merging) (p : plan.pairing.Pair) (x : Δ × plan.Selection) : Gadget o :=
  (savingTerm y (plan.loads p x.1) (x.2 0 p)).gadget o

abbrev afterMerge (o : Merging) : Network (Word k) (Δ × plan.Selection) :=
  (N.ignoring plan.Selection).merge (A.withArray _) (plan.host o) (plan.lag o)

abbrev rewritten (y : ℕ) (o : Merging) : Network (Word k) (Δ × plan.Selection) :=
  Pairing.rewired (N := plan.afterMerge o) (P := plan.pairing) (A.withArray _) (plan.gadget y o) (plan.merged o)

theorem fitsPair (small : ∀ e δ,N.load e δ ≤ y) {δ : Δ} {Y : plan.pairing.Pair × Word k → Terminal → ℕ}
    (fits : Y ∈ plan.pairing.endValues A δ) (p : plan.pairing.Pair × Word k) :
    FitsPair (fun second => min (plan.loads p.1 (A.act p.2 δ) second) y) (Y p) := fun i => by
  simpa only [loads,min_eq_left (small _ _)] using (plan.pairing.mem_endValues A).1 fits p i

theorem contraction_rewritten (small : ∀ e δ,N.load e δ ≤ y) (o : Merging) (δ : Δ) (ξ : plan.Selection) :
    (plan.rewritten y o).contraction (A.withArray _) (δ,ξ) = ∑ Y ∈ plan.pairing.endValues A δ,
      (∏ p,(savingTerm y (plan.loads p.1 (A.act p.2 δ)) (ξ p.2 p.1)).value (Y p))*plan.pairing.opened A δ Y := by
  refine (Pairing.contraction_rewired ..).trans (sum_congr rfl fun Y fits => congrArg₂ (·*·) ?_ ?_)
  · refine prod_congr rfl fun p _ => ?_
    simp only [gadget,prod_act,arrays_act,zero_add]
    exact ((savingTerm y _ _).computes o).value_eq _ (plan.fitsPair small fits p)
  · exact Pairing.opened_merge (N := N.ignoring plan.Selection) plan.pairing (A.withArray _) _ _ (δ,ξ) Y

theorem sum_rewritten (small : ∀ e δ,N.load e δ ≤ y) (o : Merging) (δ : Δ) :
    ∑ ξ,(plan.rewritten y o).contraction (A.withArray _) (δ,ξ) =
      2^(y*Fintype.card (plan.pairing.Pair × Word k))*N.contraction A δ := by
  rw [sum_congr rfl fun ξ _ => plan.contraction_rewritten small o δ ξ,plan.pairing.contraction_eq_opened,mul_sum]
  refine sum_comm.trans (sum_congr rfl fun Y fits => ?_)
  rw [← sum_mul,← mul_assoc,pow_mul,← card_univ,← prod_const,← prod_mul_distrib,
    ← prod_congr rfl fun p _ => sum_savingTerm (plan.fitsPair small fits p),Fintype.prod_sum]
  let uncurry : plan.Selection ≃ (plan.pairing.Pair × Word k → Bool) := (Equiv.piComm _).trans (Equiv.curry ..).symm
  exact congrArg (·*_) (Fintype.sum_equiv uncurry _ _ fun _ => rfl)

def mergedTame (c b : ℕ) : ℕ := b*c + 3*c + 8000*c^2 + 1

def rewrittenTame (c b : ℕ) : ℕ := 2*(mergedTame c b + mergedTame c b*mergedTame c b)

theorem gadget_reads (reads : ∀ e,Reads c (N.load e)) (o : Merging) (p : plan.pairing.Pair) :
    Reads (2*c + 1) (plan.gadget y o p) := by
  have both : Reads _ (plan.loads p) := .of_family univ (fun second => reads (plan.pairing.wire p second))
    fun _ _ same => funext fun second => same second (mem_univ second)
  have selected := (Reads.all fun ξ : Bool => ξ).comp (φ := fun x : Δ × plan.Selection => x.2 0 p)
    (Circ.entry (Circ.entry (Circ.snd Circ.id) 0) p)
  exact (((both.comp (Circ.fst Circ.id)).pair selected).map fun x => (savingTerm y x.1 x.2).gadget o).mono (by simp)

theorem rewritten_bounded (bounded : N.Bounded f D wires y c) (b_pos : 0 < b) (large : 512 ≤ y) (o : Merging) :
    (plan.rewritten y o).Bounded f (2*b) wires (3*y) (rewrittenTame c b) := by
  have small := bounded.load_tame
  have merged : (plan.afterMerge o).Tame (2^f.h) f.r (mergedTame c b) :=
    ((bounded.isTame.ignoring _).merge _ _ (plan.guests o) b_pos).mono (by unfold mergedTame; omega)
  have loads (p x second) : (plan.gadget y o p x).load second ≤ 3*y :=
    ((savingTerm y _ _).load_le o second).trans (by omega)
  have loadsTame : 3*y ≤ mergedTame c b*2^f.h :=
    calc _ ≤ 3*c*2^f.h := by linarith
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold mergedTame; omega)
  have heightsTame : gadgetHeight y ≤ mergedTame c b*(2^f.h)^2 :=
    calc 2000*(y + 1)^2 ≤ 2000*(2*(c*2^f.h))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 8000*c^2*(2^f.h)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold mergedTame; omega)
  exact
    { degree_le := Pairing.rewired_degree _ _ _ (plan.degree o)
      wires_le := bounded.wires_le
      load_le e x := by
        show (plan.pairing.kind e).elim _ _ ≤ _
        cases plan.pairing.kind e
        exacts [loads _ _ _,(bounded.load_le _ _).trans (by omega)]
      load_tame := loadsTame.trans (Nat.mul_le_mul_right _ (by unfold rewrittenTame; omega))
      isTame := Pairing.rewired_tame _ _ _ merged f.r_pos
        (reads := fun p => (plan.gadget_reads bounded.isTame.load_reads o p).mono (by unfold mergedTame; omega))
        (loads := fun p x second => (loads p x second).trans loadsTame)
        (heights := fun _ _ _ _ _ => (((savingTerm y _ _).computes o).height _ _ _).mono heightsTame) }

theorem energy_rewritten (small : ∀ e δ,N.load e δ ≤ y) (x : Δ × plan.Selection) :
    outwardWeight*(plan.rewritten y .outward).energy (A.withArray _) x +
      inwardWeight*(plan.rewritten y .inward).energy (A.withArray _) x ≤
    N.weightedEnergy A plan.pairing.weight x.1 + 2^k*(Fintype.card plan.pairing.Pair*roundingEnergy y) := by

  have site (x : Δ × plan.Selection) :
      outwardWeight*∑ e : N.Wire,(plan.rewritten y .outward).load e x^2 +
        inwardWeight*∑ e : N.Wire,(plan.rewritten y .inward).load e x^2 ≤
      ∑ e,plan.pairing.weight e*N.load e x.1^2 + Fintype.card plan.pairing.Pair*roundingEnergy y := by
    have capped (p second) : min (plan.loads p x.1 second) y = N.load (plan.pairing.wire p second) x.1 :=
      min_eq_left (small _ _)
    have pairs := sum_le_sum (s := univ) fun p _ => (savingTerm y (plan.loads p x.1) (x.2 0 p)).saves
    simp only [Gadget.energy,capped,sum_add_distrib,sum_const,← mul_sum,card_univ,smul_eq_mul] at pairs
    simp only [gadget,plan.pairing.sum_wires,Pairing.weight,Pairing.kind_wire,Pairing.kind_single,Sum.elim_inl,
      Sum.elim_inr,← mul_sum]
    generalize totalWeight - 1 = pairedWeight at pairs ⊢
    rw [totalWeight]
    linarith
  have total := sum_le_sum (s := univ) fun a _ => site ((A.withArray _).act a x)
  rwa [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,← mul_sum,card_univ,card_word] at total

end Plan

def savingFactor : ℝ := 1 - 1 / (16*totalWeight)

theorem savingFactor_bounds : 1 / 2 ≤ savingFactor ∧ savingFactor < 1 := by
  norm_num [savingFactor,totalWeight,outwardWeight,inwardWeight]

theorem exists_low_merging {energy : Merging → ℕ} {promised rounding : ℕ} {E : ℝ}
    (average : outwardWeight*energy .outward + inwardWeight*energy .inward ≤ promised + rounding)
    (low : promised ≤ (totalWeight - 1 / 8)*E) (negligible : 16*rounding ≤ E) :
    ∃ o,energy o ≤ savingFactor*E := by
  by_contra! high
  have outward := high .outward
  have inward := high .inward
  have average := (Nat.cast_le (α := ℝ)).2 average
  norm_num [savingFactor,totalWeight,outwardWeight,inwardWeight] at average outward inward low
  linarith

def Plan.cost (c b : ℕ) : ℕ := 85^Fintype.card Merging*countingCost (Plan.rewrittenTame c b) + (64*c + 74)

theorem Plan.easy {ports g : ℕ} {E : ℝ} (plan : Plan N A U b) (bounded : N.Bounded f D wires y c) (b_pos : 0 < b)
    (counts : f.CanCount k wires (countingCost (rewrittenTame c b)) g) (large : 512 ≤ y)
    (negligible : 16*(wires*roundingEnergy y : ℕ) ≤ E) (hosts : 2*b*(Fintype.card U*2^k) ≤ ports)
    (easy : f.LowEnergyAreEasy k (2*b) ports wires (3*y) (savingFactor*E) (rewrittenTame c b) g) :
    Easy f.budget A (Plan.cost c b*g) (fun δ => N.weightedEnergy A plan.pairing.weight δ ≤ (totalWeight - 1 / 8)*E)
      (N.contraction A) := by
  have shape := plan.rewritten_bounded bounded b_pos large
  have pairs : Fintype.card plan.pairing.Pair*2^k ≤ wires :=
    (Nat.mul_le_mul_right _ plan.pairing.card_pair_le).trans bounded.wires_le
  have affordable := pairs.trans counts.wires_le

  have either := Easy.of_some_low_energy (A := A.withArray _) (θ := savingFactor*E)
    (F := (plan.rewritten y .outward).contraction (A.withArray _)) (plan.rewritten y) (fun _ _ => 1) counts shape
    (weights := fun _ _ => by decide)
    (θ_nonneg := mul_nonneg (by linarith [savingFactor_bounds.1]) (le_trans (by positivity) negligible))
    fun o => (easy _ _ _ (shape o) hosts).weaken le_rfl fun (δ,ξ) low => ⟨by rwa [weightedEnergy_one] at low,
      by rw [plan.contraction_rewritten bounded.load_le,plan.contraction_rewritten bounded.load_le]⟩

  have summed := either.sum (g' := 64) (by (try simp only [Complexity.len_bool,Complexity.len_fun,Superlinear.card_word,Nat.mul_one]); exact affordable)
  have exponent : y*Fintype.card (plan.pairing.Pair × Word k) ≤ 64*c*2^f.budget.w := by
    have counter : f.budget.unit*2^f.h ≤ 2^f.budget.w :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))).trans f.counters
    (try simp only [Superlinear.card_word,Fintype.card_prod])
    linarith [Nat.mul_le_mul bounded.load_tame affordable,Nat.mul_le_mul_left c counter]
  refine (summed.div_two_pow counts.sites exponent).weaken ?cost fun δ low => ⟨fun ξ => ?covered,?value⟩
  case value => rw [plan.sum_rewritten bounded.load_le,mul_div_cancel_left₀ _ (by positivity)]
  case covered =>

    simp only [weightedEnergy_one]
    refine exists_low_merging ((plan.energy_rewritten bounded.load_le (δ,ξ)).trans ?_) low negligible
    exact Nat.add_le_add_left (by linarith [Nat.mul_le_mul_right (roundingEnergy y) pairs]) _
  case cost =>
    have g_pos : 0 < g := (countingCost_pos _).trans_le (counts.thick.trans counts.cost_ge)
    unfold Plan.cost
    linarith [Nat.le_mul_of_pos_right (64*c + 74) g_pos]

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network

theorem promise_of_paired {weighted paired all : ℕ} {E : ℝ} (split : weighted + paired = totalWeight*all)
    (much : all ≤ 4*paired + E / 8) (low : all ≤ E) : weighted ≤ (totalWeight - 1 / 8)*E := by
  have split : (weighted + paired : ℝ) = totalWeight*all := by exact_mod_cast split
  norm_num [totalWeight,outwardWeight,inwardWeight] at split ⊢
  linarith [Nat.cast_nonneg (α := ℝ) all]

theorem rounding_negligible {q wires y : ℕ} {E : ℝ} (large : 2^q*(32*10^13) ≤ y)
    (largeEnergy : (wires*y^2 : ℕ) ≤ 2^q*E) : 16*(wires*roundingEnergy y : ℕ) ≤ E := by
  have positive := Nat.two_pow_pos q
  have small : 2^q*(16*(wires*roundingEnergy y)) ≤ wires*y^2 := by
    unfold roundingEnergy
    linarith [Nat.mul_le_mul_left wires (Nat.mul_le_mul large (by omega : y + 1 ≤ 2*y))]
  exact le_of_mul_le_mul_left (le_trans (by exact_mod_cast small) largeEnergy) (by positivity)

theorem saving_step_colored (d q c : ℕ) : ∃ c' least,∃ M > 0,∀ (f : Frame) (k ports wires y g : ℕ) (E : ℝ),
    f.CanCount k wires least g → 2^f.h ≤ y → (wires*y^2 : ℕ) ≤ 2^q*E →
    f.LowEnergyAreEasy k (2^(2*d + q + 7)) (4*ports) wires (3*y) (savingFactor*E) c' g →
    ∀ (Δ : Type) [Bits Δ] (A : Translations (Word (k + (q + 5 + d))) Δ) (N : Network (Word (k + (q + 5 + d))) Δ)
      (color : N.Node → Word (q + 5)),
      N.Bounded f (2^d) wires y c → 2^d*(Fintype.card N.Node*2^(k + (q + 5 + d))) ≤ ports →
      32*2^q*(N.monochromatic color).card ≤ Fintype.card N.Wire →
      Easy f.budget A (M*g) (fun δ => N.energy A δ ≤ E) (N.contraction A) := by

  obtain ⟨b,hb⟩ : ∃ b,b = 2*2^d*2^(q + 5 + d) := ⟨_,rfl⟩
  have newDegree : 2^(2*d + q + 7) = 2*b := by rw [hb]; ring
  have cost_pos : 0 < Plan.cost c b := by unfold Plan.cost; omega
  refine ⟨Plan.rewrittenTame c b,countingCost c + countingCost (Plan.rewrittenTame c b) + 2^q*(32*10^13),
    85^Fintype.card (Word (q + 5) → Bool)*(countingCost c*Plan.cost c b),
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (countingCost_pos c) cost_pos),?_⟩
  intro f k ports wires y g E counts largeLoad largeEnergy easy Δ _ A N color bounded fewNodes colored
  have large := counts.thick.trans (Nat.lt_two_pow_self.le.trans largeLoad)
  have E_nonneg : 0 ≤ E := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans largeEnergy) (by positivity)

  let φ := joinSites k (q + 5 + d)
  obtain ⟨I⟩ := Indexing.nonempty N (Word (q + 5 + d))

  let spread (S : Word (q + 5) → Bool) := N.spread A φ (S ∘ color)
  let plan (S : Word (q + 5) → Bool) : Plan (spread S) (A.restrict (remaining φ)) N.Node b :=
    I.plan A φ (S ∘ color) (Nat.two_pow_pos d) bounded.degree_le (by rw [card_word,hb])
  have shape (S) : (spread S).Bounded f (2^d) wires y c := (bounded.orient A _).restrict A φ
  let Promising (S : Word (q + 5) → Bool) (δ : Δ) : Prop :=
    (spread S).weightedEnergy (A.restrict (remaining φ)) (plan S).pairing.weight δ ≤ (totalWeight - 1 / 8)*E

  have covered (δ : Δ) (low : N.energy A δ ≤ E) : ∃ S,Promising S δ := by
    obtain ⟨S,much⟩ := I.exists_good_colors A φ color (E := E) (Nat.two_pow_pos q) bounded.degree_le bounded.load_le
      colored (copies := le_of_eq (by rw [card_word]; ring)) (δ := δ) (largeEnergy := by
        rw [card_word,Nat.cast_pow 2]
        exact le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ bounded.wires_le)) largeEnergy)
    have split := (I.pairing A φ (S ∘ color)).weightedEnergy_add_energy (A.restrict (remaining φ)) δ
    rw [energy_restrict,energy_orient] at split
    exact ⟨S,promise_of_paired split much low⟩

  have rewritten (S) :
      Easy f.budget (A.restrict (remaining φ)) (Plan.cost c b*g) (Promising S) (N.contraction A) := by
    have hosts : 2*b*(Fintype.card N.Node*2^k) ≤ 4*ports :=
      le_of_eq_of_le (by rw [hb]; ring) (Nat.mul_le_mul_left 4 fewNodes)
    have positive := Nat.two_pow_pos q
    have easy := (plan S).easy (shape S) (b_pos := by rw [hb]; positivity) counts.mono (large := by omega)
      (rounding_negligible (by omega) largeEnergy) hosts (newDegree ▸ easy)
    exact easy.weaken le_rfl fun δ promising => ⟨promising,by rw [contraction_restrict,contraction_orient]⟩

  have chosen := Easy.of_some_low_energy spread (fun S => (plan S).pairing.weight)
    (counts.mono (cost := Nat.le_mul_of_pos_left g cost_pos)) shape (fun S => (plan S).pairing.weight_le)
    (mul_nonneg (by norm_num [totalWeight,outwardWeight,inwardWeight]) E_nonneg) rewritten
  exact (chosen.of_restrict (remaining_injective φ)).weaken (by simp only [Nat.mul_assoc,le_rfl])
    fun δ low => ⟨covered δ low,rfl⟩

theorem saving_step (d q c : ℕ) : ∃ a c' least,∃ M > 0,∀ (f : Frame) (k ports wires y g : ℕ) (E : ℝ),
    f.CanCount k wires least g → 2^f.h ≤ y → (wires*y^2 : ℕ) ≤ 2^q*E →
    f.LowEnergyAreEasy (dim := k) (degree := 2^(2*d + q + 7)) (ports := 4*ports) (wires := wires)
      (load := 3*y) (energy := savingFactor*E) (tame := c') (cost := g) →
    f.LowEnergyAreEasy (dim := k + a) (degree := 2^d) (ports := ports) (wires := wires)
      (load := y) (energy := E) (tame := c) (cost := M*g) := by
  obtain ⟨c',least,M,M_pos,rest⟩ := saving_step_colored d q (c + c*c)
  refine ⟨(q + 5 + d) + (q + 5),c',least,M,M_pos,fun f k ports wires y g E counts largeLoad largeEnergy easy => ?_⟩
  rw [← Nat.add_assoc k]
  intro Δ _ A N bounded fewNodes

  obtain ⟨φ,color,colored⟩ := (N.withoutLoops A).exists_coloring A fun e => e.2
  have easy := rest f k ports wires y g E counts largeLoad largeEnergy easy Δ (A.restrict (remaining φ))
    ((N.withoutLoops A).restrict A φ) color ((bounded.withoutLoops A).restrict A φ) ?nodes ?colors
  case nodes =>
    refine le_of_eq_of_le ?_ fewNodes
    rw [Fintype.card_prod N.Node,card_word]
    ring
  case colors =>
    refine (Nat.mul_le_mul_left _ colored).trans (le_of_eq ?_)
    rw [Fintype.card_prod (N.withoutLoops A).Wire,card_word]
    ring

  refine (easy.of_restrict (remaining_injective φ)).weaken le_rfl fun δ low => ⟨?_,?_⟩
  · rw [energy_restrict]
    exact le_trans (Nat.cast_le.2 (N.energy_withoutLoops_le A δ)) low
  · rw [contraction_restrict,contraction_withoutLoops]

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network

theorem energy_stays_large (j wires h : ℕ) :
    (wires*(3^j*2^h)^2 : ℕ) ≤ 2^(5*j)*(savingFactor^j*(wires*(2^h)^2)) :=
  calc _ = ((3 : ℝ)^2)^j*(wires*(2^h)^2) := by rw [← pow_mul 3]; push_cast; ring
    _ ≤ (2^5*savingFactor)^j*(wires*(2^h)^2) := by gcongr; linarith [savingFactor_bounds.1]
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

theorem saving_steps (j : ℕ) : ∃ a c d least M,d + 5*j + 12 ≤ 19*2^j ∧
    ∀ (f : Frame) (k ports wires g : ℕ),f.CanCount (k + a) wires least g →
    f.LowEnergyAreEasy (dim := k) (degree := 2^d) (ports := 4^j*ports) (wires := wires)
      (load := 3^j*2^f.h) (energy := savingFactor^j*(wires*(2^f.h)^2)) (tame := c) (cost := g) →
    f.LowEnergyAreEasy (dim := k + a) (degree := 128) (ports := ports) (wires := wires)
      (load := 2^f.h) (energy := wires*(2^f.h)^2) (tame := 128) (cost := M*g) := by
  induction j with
  | zero =>
    refine ⟨0,128,7,0,1,by omega,fun f k ports wires g _ easy => ?_⟩
    simp only [pow_zero,one_mul] at easy ⊢
    exact easy
  | succ j ih =>
    obtain ⟨a,c,d,least,M,degree,earlier⟩ := ih
    obtain ⟨a',c',least',M',M'_pos,last⟩ := saving_step d (5*j) c
    refine ⟨a' + a,c',2*d + 5*j + 7,least + least',M*M',by omega,fun f k ports wires g counts easy => ?_⟩
    rw [pow_succ' 4,pow_succ' 3,pow_succ' savingFactor,mul_assoc 4,mul_assoc 3,mul_assoc savingFactor] at easy
    rw [← Nat.add_assoc k,Nat.mul_assoc M]
    refine earlier f (k + a') ports wires (M'*g) (counts.mono (cost := Nat.le_mul_of_pos_left g M'_pos)) ?_
    have largeLoad : 2^f.h ≤ 3^j*2^f.h := Nat.le_mul_of_pos_left _ (by positivity)
    exact last f k _ wires _ g _ counts.mono largeLoad (energy_stays_large j wires f.h) easy

variable {f : Frame} {k n D ports wires y y' c c' g s room bits : ℕ} {E : ℝ}

theorem Frame.LowEnergyAreEasy.static
    (easy : f.LowEnergyAreEasy k 128 (128*(n*2^k)) (64*(n*2^k)) (2^f.h)
      ((64*(n*2^k) : ℕ)*(2^f.h)^2) 128 g) :
    f.StaticAreEasy k n 128 (2^f.h) 128 g := by
  intro Δ _ A N fewNodes degree static tame
  have fewWires : Fintype.card N.Wire*2^k ≤ 64*(n*2^k) := by
    linarith [Nat.mul_le_mul_right (2^k) (degree.card_wire.trans (Nat.mul_le_mul_right 128 fewNodes))]
  have bounded : N.Bounded f 128 (64*(n*2^k)) (2^f.h) 128 :=
    ⟨degree,fewWires,fun e δ => (static e δ).le,by omega,tame⟩
  have full (δ : Δ) : N.energy A δ ≤ 64*(n*2^k)*(2^f.h)^2 := by
    simp only [energy,static _ _,sum_const,card_univ,card_word,smul_eq_mul]
    linarith [Nat.mul_le_mul_right ((2^f.h)^2) fewWires]
  exact (easy Δ A N bounded (by gcongr)).weaken le_rfl fun δ _ => ⟨by exact_mod_cast full δ,rfl⟩

theorem Frame.LightAreEasy.lowEnergy (easy : f.LightAreEasy k (room / D) D y' (bits / 2^s) c' g) (D_pos : 0 < D)
    (nodes : ports ≤ room*2^k) (loads : y ≤ y') (tame : c ≤ c') (light : (2^s)^2*(wires*E) ≤ bits^2) :
    f.LowEnergyAreEasy k D ports wires y E c g := by
  intro Δ _ A N bounded fewNodes
  have fewNodes : Fintype.card N.Node ≤ room / D :=
    (Nat.le_div_iff_mul_le D_pos).2 (Nat.le_of_mul_le_mul_right (by linarith) (Nat.two_pow_pos k))
  refine (easy Δ A N fewNodes bounded.degree_le (fun e δ => (bounded.load_le e δ).trans loads)
    (bounded.isTame.mono tame)).weaken le_rfl fun δ low => ⟨?_,rfl⟩
  have schwarz : N.totalLoad A δ^2 ≤ wires*N.energy A δ :=
    (N.totalLoad_sq_le A δ).trans (Nat.mul_le_mul_right _ (by simpa only [card_word] using bounded.wires_le))
  have schwarz : (N.totalLoad A δ : ℝ)^2 ≤ wires*E :=
    le_trans (by exact_mod_cast schwarz) (mul_le_mul_of_nonneg_left low wires.cast_nonneg)
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos s),← Nat.pow_le_pow_iff_left two_ne_zero,Nat.mul_comm,mul_pow]
  exact_mod_cast (mul_le_mul_of_nonneg_left schwarz (by positivity)).trans light

theorem enough_steps {m s : ℕ} (small : savingFactor^m < 1 / 2^14) (s_pos : 0 < s) :
    (2^s)^2*64^2*savingFactor^(m*s) ≤ 1 :=
  have nonneg : 0 ≤ savingFactor := by linarith [savingFactor_bounds.1]
  calc _ = ((2 : ℝ)^2)^s*64^2*(savingFactor^m)^s := by rw [pow_mul,pow_right_comm 2 s]
    _ ≤ (2^2)^s*(64^2)^s*(1 / 2^14)^s := by
        gcongr _*?_*?_^s
        exact le_self_pow₀ (by norm_num) s_pos.ne'
    _ = 1 := by rw [← mul_pow,← mul_pow]; norm_num

theorem crossings_save_bits : CrossingsSaveBits := by
  obtain ⟨m,small⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2^14) savingFactor_bounds.2
  refine ⟨2*m + 7,fun s s_pos => ?_⟩

  obtain ⟨a,c,d,least,M,degree,steps⟩ := saving_steps (m*s)
  have growth : 4^(m*s)*128 ≤ 2^((2*m + 7)*s) := by
    rw [Nat.add_mul,pow_add,Nat.mul_assoc,pow_mul 2 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega : 7 ≤ 7*s))
  have slower := And.intro (Nat.pow_le_pow_left (by omega : 2 ≤ 4) (m*s))
    (Nat.pow_le_pow_left (by omega : 3 ≤ 4) (m*s))
  refine ⟨a,c + least + M,d,by omega,fun f k n g thick affords light => ?_⟩
  have counts : f.CanCount (k + a) (64*(n*2^(k + a))) least (g + f.h) :=
    ⟨affords.sites,Nat.mul_le_mul_left 64 affords.nodes,by omega,by omega⟩

  have light := light.mono le_rfl le_rfl (Nat.le_add_right g f.h)
  have static := (steps f k _ _ _ counts (light.lowEnergy (Nat.two_pow_pos d) ?nodes ?loads (by omega) ?bits)).static
  · exact fun Δ _ A N few degree full tame => (static Δ A N few degree full tame).mono (by gcongr; omega)
  case nodes =>
    rw [pow_add 2 k]
    linarith [Nat.mul_le_mul_right (2^a*n*2^k) growth]
  case loads => exact Nat.mul_le_mul_right _ (by omega)
  case bits =>
    generalize n*2^(k + a) = nodes
    push_cast
    linarith [mul_le_mul_of_nonneg_right (enough_steps small s_pos) (sq_nonneg (nodes*2^f.h : ℝ))]

end Superlinear
end

-- 用有唯一邻居的图、带符号的匹配和绕行路径平衡负载。
noncomputable section
namespace Superlinear
open Complexity Finset
variable {V I R : Type}

def HasUniqueNeighbor (edge : V → I → R) (A : Finset V) : Prop :=
  ∃ v ∈ A,∃ i,∀ u ∈ A,∀ j,edge u j = edge v i → u = v

def IsMatching (edge : V → Fin 8 → R) (p : V → Word 8) : Prop :=
  ∀ u i v j,p u i = 1 → p v j = 1 → edge u i = edge v j → u = v

def selectionParity (x : Word 8) : F2 := if x = 0 then 0 else 1 + ∑ i,x i

def selectionSign [Fintype V] (edge : V → Fin 8 → R) (A : V → Prop) (p : V → Word 8) : ℝ :=
  (ind (IsMatching edge p ∧ ∀ v,A v ↔ p v ≠ 0))*∏ v,bitSign (selectionParity (p v))

def chosenEdge (x : Word 8) : Fin 8 := Function.invFun x 1

theorem chosenEdge_selected {x : Word 8} (h : x ≠ 0) : x (chosenEdge x) = 1 :=
  Function.invFun_eq ((Function.ne_iff.1 h).imp fun _ => F2.eq_one_of_ne_zero)

variable {edge : V → Fin 8 → R} {p : V → Word 8}

theorem IsMatching.chosen_injective (h : IsMatching edge p) {u v : V} (hu : p u ≠ 0) (hv : p v ≠ 0)
    (same : edge u (chosenEdge (p u)) = edge v (chosenEdge (p v))) : u = v :=
  h _ _ _ _ (chosenEdge_selected hu) (chosenEdge_selected hv) same

variable [Fintype V]

theorem of_selectionSign_ne_zero {A : V → Prop} (h : selectionSign edge A p ≠ 0) :
    IsMatching edge p ∧ ∀ v,A v ↔ p v ≠ 0 :=
  by_contra fun no => h (by rw [selectionSign,ind_neg no,zero_mul])

namespace Cancellation
variable [DecidableEq V] {A : Finset V} {v : V} {i : Fin 8}

def FreeAt (edge : V → Fin 8 → R) (A : Finset V) (v : V) (p : V → Word 8) : Prop :=
  IsMatching edge p ∧ ∀ u ≠ v,(u ∈ A ↔ p u ≠ 0)

def freeSign (edge : V → Fin 8 → R) (A : Finset V) (v : V) (p : V → Word 8) : ℝ :=
  (ind (FreeAt edge A v p))*(bitSign (∑ j,p v j)*∏ u ∈ univ.erase v,bitSign (selectionParity (p u)))

theorem selectionSign_eq_sub (hv : v ∈ A) (p : V → Word 8) :
    selectionSign edge (· ∈ A) p = selectionSign edge (· ∈ A.erase v) p - freeSign edge A v p := by
  have withV : (IsMatching edge p ∧ ∀ u,u ∈ A ↔ p u ≠ 0) ↔ FreeAt edge A v p ∧ p v ≠ 0 := by
    unfold FreeAt
    grind
  have withoutV : (IsMatching edge p ∧ ∀ u,u ∈ A.erase v ↔ p u ≠ 0) ↔ FreeAt edge A v p ∧ p v = 0 := by
    simp only [FreeAt,mem_erase]
    grind
  rw [selectionSign,selectionSign,withV,withoutV,← mul_prod_erase univ _ (mem_univ v),selectionParity]
  by_cases empty : p v = 0 <;> simp [freeSign,empty,bitSign_add]

def toggle (v : V) (i : Fin 8) (p : V → Word 8) : V → Word 8 := fun u j => p u j + if u = v ∧ j = i then 1 else 0

theorem toggle_involutive (v : V) (i : Fin 8) : Function.Involutive (toggle v i) := fun _ =>
  funext fun _ => funext fun _ => CharTwo.add_cancel_right _ _

theorem toggle_of_ne {u : V} (other : u ≠ v) : toggle v i p u = p u := funext fun j => by simp [toggle,other]

variable (hv : v ∈ A) (unique : ∀ u ∈ A,∀ j,edge u j = edge v i → u = v)
include hv unique

theorem FreeAt.toggled (h : FreeAt edge A v p) : FreeAt edge A v (toggle v i p) := by
  have selected {u : V} {j : Fin 8} (hj : toggle v i p u j = 1) : u ∈ A ∧ ((u = v ∧ j = i) ∨ p u j = 1) := by
    by_cases new : u = v ∧ j = i
    · exact ⟨new.1 ▸ hv,.inl new⟩
    have old : p u j = 1 := by simpa only [toggle,if_neg new,add_zero] using hj
    by_cases hu : u = v
    · exact ⟨hu ▸ hv,.inr old⟩
    · exact ⟨(h.2 u hu).2 fun zero => by simp [zero] at old,.inr old⟩
  refine ⟨fun u j u' j' hj hj' same => ?_,fun u hu => by rw [toggle_of_ne hu]; exact h.2 u hu⟩
  obtain ⟨hu,⟨rfl,rfl⟩ | old⟩ := selected hj
  · exact (unique u' (selected hj').1 j' same.symm).symm
  obtain ⟨-,⟨rfl,rfl⟩ | old'⟩ := selected hj'
  · exact unique u hu j same
  · exact h.1 u j u' j' old old' same

theorem freeSign_toggle (p : V → Word 8) : freeSign edge A v (toggle v i p) = -freeSign edge A v p := by
  have same : FreeAt edge A v (toggle v i p) ↔ FreeAt edge A v p :=
    ⟨fun h => toggle_involutive v i p ▸ h.toggled hv unique,fun h => h.toggled hv unique⟩
  have parity : ∑ j,toggle v i p v j = ∑ j,p v j + 1 := by simp [toggle,sum_add_distrib]
  unfold freeSign
  rw [same,parity,prod_congr rfl fun u hu => by rw [toggle_of_ne (mem_erase.1 hu).1],bitSign_add,bitSign_one]
  ring

end Cancellation

open Cancellation in

theorem sum_selectionSign_erase [DecidableEq V] {_ : Fintype (V → Word 8)} {A : Finset V} {v : V} {i : Fin 8}
    (hv : v ∈ A) (unique : ∀ u ∈ A,∀ j,edge u j = edge v i → u = v) :
    ∑ p,selectionSign edge (· ∈ A) p = ∑ p,selectionSign edge (· ∈ A.erase v) p := by
  have cancel : ∑ p,freeSign edge A v (toggle v i p) = ∑ p,freeSign edge A v p :=
    Equiv.sum_comp ((toggle_involutive v i).toPerm _) (freeSign edge A v)
  simp only [freeSign_toggle hv unique,sum_neg_distrib] at cancel
  simp only [selectionSign_eq_sub hv,sum_sub_distrib]
  linarith

theorem sum_selectionSign {_ : Fintype (V → Word 8)} (A : Finset V)
    (h : ∀ B ⊆ A,B.Nonempty → HasUniqueNeighbor edge B) : ∑ p,selectionSign edge (· ∈ A) p = 1 := by
  classical
  induction A using Finset.eraseInduction with | H A ih
  rcases A.eq_empty_or_nonempty with rfl | nonempty
  · rw [Fintype.sum_eq_single (0 : V → Word 8) fun p hp => ?_]
    · simp [selectionSign,IsMatching,selectionParity]
    · by_contra nonzero
      exact hp (funext fun v => by simpa using (of_selectionSign_ne_zero nonzero).2 v)
  · obtain ⟨v,hv,i,unique⟩ := h A subset_rfl nonempty
    rw [sum_selectionSign_erase hv unique]
    exact ih v hv fun B hB => h B (hB.trans (erase_subset _ _))

end Superlinear
end

noncomputable section
namespace Superlinear
open Finset
variable {J : Type} [Fintype J] {m : ℕ}

theorem chance_all_in [NeZero m] {E : Type} [Finite E] (X : Finset E) (T : Finset (Fin m)) :
    ((unif (E → Fin m)).pr fun w => ∀ e ∈ X,w e ∈ T) = (T.card / m : ℝ)^X.card := by
  rw [unif_pi,Law.pr_pi_forall_mem _ X fun _ x => x ∈ T,prod_const,pr_unif_mem,Fintype.card_fin]

theorem crowded_term_le {N s : ℕ} (hs : 0 < s) (hm : 0 < m) (small : 216*N*s ≤ m^2) :
    N.choose s*(m.choose (2*s)*((2*s : ℕ) / m : ℝ)^(s*4)) ≤ (1 / 2)^s := by
  have e := Real.exp_one_lt_three.le
  calc _ ≤ (3*N / s : ℝ)^s*((3*m / (2*s : ℕ) : ℝ)^(2*s)*((2*s : ℕ) / m : ℝ)^(s*4)) := by
        gcongr <;> exact (Nat.choose_le_exp_mul_div_pow _ _).trans (by gcongr)
    _ = (108*N*s / m^2 : ℝ)^s := by
        rw [pow_mul,mul_comm s 4,pow_mul,← mul_pow,← mul_pow]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ (1 / 2)^s := by
        have : (216*N*s : ℝ) ≤ m^2 := by exact_mod_cast small
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 (by linarith)) _

def Crowded (s : ℕ) (w : J × Fin 4 → Fin m) : Prop :=
  ∃ S ∈ powersetCard s (univ : Finset J),∃ T ∈ powersetCard (2*s) univ,∀ e ∈ S ×ˢ univ,w e ∈ T

theorem crowded_of_no_uniqueNeighbor (w : J × Fin 4 → Fin m) {S : Finset J} (room : 2*S.card ≤ m)
    (h : ¬HasUniqueNeighbor (fun j i => w (j,i)) S) : Crowded S.card w := by
  classical
  have shared : 2*((S ×ˢ univ).image w).card ≤ (S ×ˢ (univ : Finset (Fin 4))).card := by
    refine mul_card_image_le_card _ _ fun r hr => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.1 hr
    by_contra single
    refine h ⟨e.1,(mem_product.1 he).1,e.2,fun u hu j same => ?_⟩
    exact congrArg Prod.fst (card_le_one.1 (Nat.le_of_lt_succ (Nat.lt_of_not_le single)) (u,j)
      (mem_filter.2 ⟨mem_product.2 ⟨hu,mem_univ _⟩,same⟩) e (mem_filter.2 ⟨he,rfl⟩))
  rw [card_product,card_univ,Fintype.card_fin] at shared
  obtain ⟨T,hT,-,size⟩ :=
    exists_subsuperset_card_eq (subset_univ ((S ×ˢ univ).image w)) (n := 2*S.card) (by omega) (by simpa using room)
  exact ⟨S,by simp,T,by simpa,fun e he => hT (mem_image_of_mem _ he)⟩

theorem pr_crowded_le [NeZero m] {s : ℕ} (hs : 0 < s) (small : 216*Fintype.card J*s ≤ m^2) :
    (unif (J × Fin 4 → Fin m)).pr (Crowded s) ≤ (1 / 2)^s := by
  refine (Law.pr_exists_mem_le_card_mul _ _ fun S hS =>
    Law.pr_exists_mem_le_card_mul _ _ (p := ((2*s : ℕ) / m)^(s*4)) fun T hT => ?_).trans ?_
  · rw [chance_all_in,card_product,mem_powersetCard_univ.1 hS,mem_powersetCard_univ.1 hT,card_fin]
  · simpa only [card_powersetCard,card_univ,Fintype.card_fin] using crowded_term_le hs (NeZero.pos m) small

theorem exists_uniqueNeighbor_expander (hm : 0 < m) (hJ : Fintype.card J ≤ 16*m) :
    ∃ edge : J → Fin 4 → Fin m,∀ S : Finset J,S.Nonempty → 4096*S.card ≤ m → HasUniqueNeighbor edge S := by
  have : NeZero m := ⟨hm.ne'⟩

  have unlikely : (unif (J × Fin 4 → Fin m)).pr (fun w => ∃ s ∈ Ico 1 (m / 4096 + 1),Crowded s w) < 1 :=
    calc _ ≤ ∑ s ∈ Ico 1 (m / 4096 + 1),(1 / 2 : ℝ)^s := by
          refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun s hs => ?_)
          obtain ⟨positive,small⟩ := mem_Ico.1 hs
          exact pr_crowded_le positive (by nlinarith [Nat.mul_le_mul hJ (by omega : 4096*s ≤ m)])
      _ < 1 := by
          rw [geom_sum_Ico' (by norm_num) (by omega),div_lt_one (by norm_num)]
          norm_num
  obtain ⟨w,-,uncrowded⟩ := Law.exists_not_of_pr_lt_one _ unlikely
  exact ⟨fun j i => w (j,i),fun S nonempty small => by_contra fun none =>
    uncrowded ⟨S.card,mem_Ico.2 ⟨nonempty.card_pos,by omega⟩,crowded_of_no_uniqueNeighbor w (by omega) none⟩⟩

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset
variable {V J R G : Type}

def sparsity : ℕ := 2^35

theorem sparsity_pos : 0 < sparsity := Nat.two_pow_pos _

def Concentrates (edge : V → Fin 8 → R) (m : ℕ) : Prop :=
  ∀ A : Finset V,A.Nonempty → sparsity*A.card ≤ m → HasUniqueNeighbor edge A

theorem Concentrates.sum_sign [Fintype V] {_ : Fintype (V → Word 8)} {edge : V → Fin 8 → R} {m : ℕ}
    (h : Concentrates edge m) (A : V → Prop) {_ : DecidablePred A} (sparse : sparsity*(univ.filter A).card ≤ m) :
    ∑ p,selectionSign edge A p = 1 := by
  simpa using sum_selectionSign (edge := edge) (univ.filter A) fun B hB nonempty =>
    h B nonempty ((Nat.mul_le_mul_left _ (card_le_card hB)).trans sparse)

theorem split_right_vertices {E : Type} [Fintype E] [Fintype R] (f : E → R) {n : ℕ}
    (room : 64*Fintype.card R + Fintype.card E ≤ 64*n) :
    ∃ g : E → Fin n,(∀ e e',g e = g e' → f e = f e') ∧ ∀ r,(univ.filter fun e => g e = r).card ≤ 64 := by
  classical

  let degree (r : R) := Fintype.card {e // f e = r}
  have within (r : R) : {e // f e = r} ↪ Fin (degree r / 64 + 1) × Fin 64 :=
    (Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_prod,Fintype.card_fin,degree]; omega)).some
  have number : (Σ r,Fin (degree r / 64 + 1)) ↪ Fin n := by
    refine (Function.Embedding.nonempty_of_card_le ?_).some
    have total : ∑ r,degree r = Fintype.card E := by
      rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    have : ∑ r,64*(degree r / 64 + 1) ≤ ∑ r,(64 + degree r) := sum_le_sum fun r _ => by omega
    rw [← mul_sum,sum_add_distrib (g := degree),total,sum_const,card_univ,smul_eq_mul] at this
    simp only [Fintype.card_sigma,Fintype.card_fin]
    omega

  let code (x : Σ r,{e // f e = r}) : Fin n × Fin 64 := (number ⟨x.1,(within x.1 x.2).1⟩,(within x.1 x.2).2)
  have injective : Function.Injective code := by
    rintro ⟨r,x⟩ ⟨r',x'⟩ same
    obtain ⟨rfl,part⟩ := Sigma.mk.inj (number.injective (congrArg Prod.fst same))
    exact congrArg _ ((within r).injective (Prod.ext (eq_of_heq part) (congrArg Prod.snd same :)))
  refine ⟨fun e => (code ⟨f e,e,rfl⟩).1,fun e e' same => (congrArg Sigma.fst (number.injective same) :),
    fun r => ?_⟩
  refine (card_le_card_of_injOn (t := univ) (fun e => (code ⟨f e,e,rfl⟩).2) (fun _ _ => mem_univ _) ?_).trans
    (by simp)
  intro e he e' he' same
  have := injective (Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) same)
  exact (congrArg (fun x : Σ r,{e // f e = r} => x.2.1) this :)

variable [Fintype J] [AddCommGroup G] [Fintype G] [DecidableEq G]

def lift (target : J → Fin 8 → R) (offset : J → Fin 8 → G) (v : J × G) (i : Fin 8) : R × G :=
  (target v.1 i,v.2 + offset v.1 i)

def onLine (slope : J → G) (A : Finset (J × G)) (v : J × G) : Finset (J × G) :=
  A.filter fun u => u.2 + slope u.1 = v.2 + slope v.1

theorem unique_neighbor_of_line [DecidableEq J] {base : J → Fin 4 → R} {slope : J → G} {A : Finset (J × G)} {v : J × G}
    (h : HasUniqueNeighbor base ((onLine slope A v).image Prod.fst)) :
    HasUniqueNeighbor (fun (u : J × G) i => (base u.1 i,u.2 + slope u.1)) A := by
  obtain ⟨_,member,i,unique⟩ := h
  obtain ⟨u,hu,rfl⟩ := mem_image.1 member
  obtain ⟨inA,line⟩ := mem_filter.1 hu
  refine ⟨u,inA,i,fun u' hu' i' same => ?_⟩
  obtain ⟨vertex,site⟩ := Prod.mk.inj same
  have first := unique u'.1 (mem_image_of_mem _ (mem_filter.2 ⟨hu',site.trans line⟩)) _ vertex
  rw [first] at site
  exact Prod.ext first (add_right_cancel site)

theorem card_onLine_le {q : ℕ} (spread : J ↪ G × Fin q) (A : Finset (J × G)) (v : J × G) :
    (onLine (fun j => (spread j).1) A v).card ≤ (A.image Prod.snd).card*q := by
  refine (card_le_card_of_injOn (t := A.image Prod.snd ×ˢ univ) (fun u => (u.2,(spread u.1).2))
    (fun u hu => mem_product.2 ⟨mem_image_of_mem _ (mem_filter.1 hu).1,mem_univ _⟩) ?_).trans (by simp)
  intro u hu u' hu' same
  obtain ⟨site,rank⟩ := Prod.mk.inj same
  have line := (mem_filter.1 hu).2.trans (mem_filter.1 hu').2.symm
  rw [site] at line
  exact Prod.ext (spread.injective (Prod.ext (add_left_cancel line) rank)) site

theorem exists_sparse_line {m q : ℕ} (spread : J ↪ G × Fin q) (even : q*Fintype.card G ≤ 32*m) {A : Finset (J × G)}
    (nonempty : A.Nonempty) (sparse : 2^29*A.card ≤ m*Fintype.card G) :
    ∃ diagonal : Bool,∃ v ∈ A,4096*(onLine (fun j => if diagonal then (spread j).1 else 0) A v).card ≤ m := by
  by_cases h : ∃ v ∈ A,4096*(A.filter fun u => u.2 = v.2).card ≤ m
  · obtain ⟨v,hv,few⟩ := h
    exact ⟨false,v,hv,by simpa [onLine] using few⟩

  have crowded : (A.image Prod.snd).card*(m + 1) ≤ 4096*A.card := by
    rw [card_eq_sum_card_image Prod.snd A,mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.1 ha
    exact Nat.lt_of_not_le fun few => h ⟨u,hu,few⟩
  have fewSites : 2^17*(A.image Prod.snd).card ≤ Fintype.card G :=
    Nat.le_of_mul_le_mul_right (c := m + 1) (by linarith [Nat.zero_le (Fintype.card G)]) m.succ_pos
  obtain ⟨v,hv⟩ := nonempty
  refine ⟨true,v,hv,?_⟩
  simp only [ite_true]
  linarith [card_onLine_le spread A v,Nat.mul_le_mul_left q fewSites]

theorem exists_concentrator (J G : Type) [Fintype J] [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hJ : Fintype.card J ≤ 2*n) (large : 4*Fintype.card G ≤ n) :
    ∃ (target : J → Fin 8 → Fin n) (offset : J → Fin 8 → G),
      (∀ r,(univ.filter fun e : J × Fin 8 => target e.1 e.2 = r).card ≤ 64) ∧
      Concentrates (lift target offset) (n*Fintype.card G) := by
  classical
  have sites : 0 < Fintype.card G := Fintype.card_pos

  obtain ⟨base,expands⟩ := exists_uniqueNeighbor_expander (J := J) (m := n / 4) (by omega) (by omega)
  obtain ⟨spread⟩ : Nonempty (J ↪ G × Fin (2*n / Fintype.card G + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hJ.trans (Nat.lt_mul_div_succ _ sites).le)
  have even : (2*n / Fintype.card G + 1)*Fintype.card G ≤ 32*(n / 4) := by
    have rounded := Nat.div_mul_le_self (2*n) (Fintype.card G)
    rw [Nat.add_mul]
    omega

  have copy : Fin 8 ≃ Bool × Fin 4 := Fintype.equivOfCardEq (by simp)
  let slope (diagonal : Bool) (j : J) : G := if diagonal then (spread j).1 else 0
  obtain ⟨target,finer,degree⟩ := split_right_vertices (n := n)
    (fun e : J × Fin 8 => ((copy e.2).1,base e.1 (copy e.2).2)) (by simp; omega)
  refine ⟨fun j i => target (j,i),fun j i => slope (copy i).1 j,degree,fun A nonempty sparse => ?_⟩

  replace sparse : 2^29*A.card ≤ n / 4*Fintype.card G := by
    have rounded := Nat.mul_le_mul_right (Fintype.card G) (by omega : n ≤ 8*(n / 4))
    rw [Nat.mul_assoc] at rounded
    unfold sparsity at sparse
    omega
  obtain ⟨diagonal,v,hv,few⟩ := exists_sparse_line spread even nonempty sparse
  obtain ⟨u,hu,i,unique⟩ := unique_neighbor_of_line <| expands ((onLine (slope diagonal) A v).image Prod.fst)
    ⟨v.1,mem_image_of_mem _ (mem_filter.2 ⟨hv,rfl⟩)⟩ ((Nat.mul_le_mul_left _ card_image_le).trans few)

  refine ⟨u,hu,copy.symm (diagonal,i),fun u' hu' i' same => ?_⟩
  obtain ⟨vertex,site⟩ := Prod.mk.inj same
  obtain ⟨sameCopy,vertex⟩ := Prod.mk.inj (finer _ _ vertex)
  simp only [Equiv.apply_symm_apply] at sameCopy vertex site
  rw [sameCopy] at site
  exact unique u' hu' (copy i').2 (Prod.ext vertex site)

theorem exists_plain_concentrator (V : Type) [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ 2*n) (large : 4 ≤ n) :
    ∃ edge : V → Fin 8 → Fin n,
      (∀ r,(univ.filter fun e : V × Fin 8 => edge e.1 e.2 = r).card ≤ 64) ∧ Concentrates edge n := by
  classical
  obtain ⟨edge,offset,degree,h⟩ := exists_concentrator V Unit hV (by simpa using large)
  refine ⟨edge,degree,fun A nonempty sparse => ?_⟩
  obtain ⟨_,hv,i,unique⟩ := h (A.image fun v => (v,())) (nonempty.image _)
    ((Nat.mul_le_mul_left _ card_image_le).trans (by simpa using sparse))
  obtain ⟨v,hv',rfl⟩ := mem_image.1 hv
  exact ⟨v,hv',i,fun u hu j same => congrArg Prod.fst (unique (u,()) (mem_image_of_mem _ hu) j (Prod.ext same rfl))⟩

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G J : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] {n : ℕ}
  (target : J → Fin 8 → Fin n) (offset : J → Fin 8 → G)

def incoming (r : Fin n) : Finset (J × Fin 8) := univ.filter fun e => target e.1 e.2 = r

def MatchingHere (C : G → J → Word 8) : Prop :=
  ∀ r,∀ e ∈ incoming target r,∀ e' ∈ incoming target r,
    C (-offset e.1 e.2) e.1 e.2 = 1 ∧ C (-offset e'.1 e'.2) e'.1 e'.2 = 1 →
      e.1 = e'.1 ∧ offset e.1 e.2 = offset e'.1 e'.2

theorem matching_iff (C : G → J → Word 8) :
    IsMatching (lift target offset) (fun v => C v.2 v.1) ↔ ∀ a,MatchingHere target offset fun b => C (b + a) := by
  simp only [MatchingHere,incoming,mem_filter,mem_univ,true_and]
  constructor
  · intro h a r e he e' he' selected
    simpa using h (e.1,-offset e.1 e.2 + a) e.2 (e'.1,-offset e'.1 e'.2 + a) e'.2 selected.1 selected.2
      (Prod.ext (he.trans he'.symm) (by simp only [lift]; abel))
  · rintro h ⟨j,a⟩ i ⟨j',a'⟩ i' selected selected' same
    obtain ⟨vertex,site⟩ : target j i = target j' i' ∧ a + offset j i = a' + offset j' i' := Prod.mk.inj same
    obtain ⟨first,second⟩ : j = j' ∧ offset j i = offset j' i' := h (a + offset j i) _ (j,i) vertex (j',i') rfl
      ⟨by rwa [add_comm a,neg_add_cancel_left],by rwa [site,add_comm a',neg_add_cancel_left]⟩
    exact Prod.ext first (add_right_cancel (second ▸ site))

variable {target} (degree : ∀ r,(incoming target r).card ≤ 64)
include degree

theorem matchingHere_circ : HasCirc (MatchingHere target offset) (n*12353) := by
  refine (Circ.all (s := 12352) fun r => ?_).mono (by simp)
  (refine HasCirc.mono (Circ.all_mem fun i a => (Circ.all_mem fun i_1 a => (Circ.imp ((Circ.and ((Circ.eq_one ((Circ.entry ((Circ.entry ((Circ.entry Circ.id (-offset (Prod.fst i) (Prod.snd i)))) (Prod.fst i))) (Prod.snd i))))) ((Circ.eq_one ((Circ.entry ((Circ.entry ((Circ.entry Circ.id (-offset (Prod.fst i_1) (Prod.snd i_1)))) (Prod.fst i_1))) (Prod.snd i_1))))))) ((Circ.const (Prod.fst i = Prod.fst i_1 ∧ offset (Prod.fst i) (Prod.snd i) = offset (Prod.fst i_1) (Prod.snd i_1))))))) ?_; ((try simp only [Nat.zero_add,Nat.add_zero]) <;> try omega))
  linarith [degree r,Nat.mul_le_mul (degree r) (degree r)]

theorem isArrayCount_selectionSign {Δ : Type} [Bits Δ] (A : Translations G Δ) {marked : J → Δ → Prop} {s : ℕ}
    (circuit : ∀ j,HasCirc (marked j) s) : IsArrayCount (A.withArray (J → Word 8))
      (fun x => selectionSign (lift target offset) (fun v => marked v.1 (A.act v.2 x.1)) fun v => x.2 v.2 v.1)
      (n*12353 + Fintype.card J*(s + 100) + 3) := by

  have valid := IsArrayCount.test (A.withArray (J → Word 8)) (s := n*12353 + Fintype.card J*(s + 18 + 1) + 1)
    (P := fun x => MatchingHere target offset x.2 ∧ ∀ j,marked j x.1 ↔ x.2 0 j ≠ 0)
    (Circ.and ((matchingHere_circ offset degree).comp_proj IsProj.id.snd) (Circ.all (s := s + 18) fun j => by (refine HasCirc.mono (Circ.iff ((HasCirc.comp (circuit j) ((Circ.fst Circ.id)))) ((Circ.ne ((Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) j)) ((Circ.const 0))))) ?_; ((try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega))))

  have signs := IsArrayCount.values (A.withArray (J → Word 8)) (σ := fun x j => (1,selectionParity (x.2 0 j)))
    (HasCirc.pi_const (s := 79) fun j => by unfold selectionParity; (refine HasCirc.mono (HasCirc.prodMk ((Circ.const 1)) ((Circ.ite ((Circ.eq ((Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) j)) ((Circ.const 0)))) ((Circ.const 0)) ((HasCirc.add ((Circ.const 1)) ((HasCirc.sum univ fun i a => (Circ.entry ((Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) j)) i)))))))) ?_; ((try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Finset.card_univ,Nat.zero_add,Nat.add_zero,Nat.mul_one]) <;> omega)))
  refine ((valid.mul signs).congr fun x => ?_).mono (le_of_eq (by ring))
  simp only [selectionSign,matching_iff,prod_act,arrays_act,zero_add,signedValue_one,forall_and,Prod.forall]
  rw [Fintype.prod_prod_type,prod_comm,forall_comm (α := J)]

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {G Δ S J : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] [Fintype S] [DecidableEq S] [Fintype J]
  [DecidableEq J] {n m : ℕ}

structure BalancingRound (J G : Type) [Fintype J] [AddCommGroup G] [Fintype G] (n m : ℕ) where

  bin : J → Fin n

  target : J → Fin 8 → Fin (m*n)

  offset : J → Fin 8 → G
  bin_small : ∀ b,(univ.filter (bin · = b)).card ≤ 2*m
  degree : ∀ r,(incoming target r).card ≤ 64
  concentrates : Concentrates (lift target offset) (m*n*Fintype.card G)

namespace BalancingRound

theorem nonempty (m0 : 0 < m) (few : Fintype.card J ≤ 2*(m*n)) (large : 4*Fintype.card G ≤ n) :
    Nonempty (BalancingRound J G n m) := by
  obtain ⟨target,offset,degree,concentrates⟩ :=
    exists_concentrator J G few (large.trans (Nat.le_mul_of_pos_left n m0))
  obtain ⟨place⟩ : Nonempty (J ↪ Fin n × Fin (2*m)) := Function.Embedding.nonempty_of_card_le (by (try simp only [Fintype.card_fin,Fintype.card_prod]); linarith)
  refine ⟨fun j => (place j).1,target,offset,fun b => ?_,degree,concentrates⟩
  refine (card_le_card_of_injOn (t := univ) (fun j => (place j).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
  exact fun j hj j' hj' same => place.injective (Prod.ext ((mem_filter.1 hj).2.trans (mem_filter.1 hj').2.symm) same)

variable (R : BalancingRound J G n m)

def host : (S ⊕ J) × Option (Fin 8) → (S ⊕ Fin n) ⊕ Fin (m*n)
  | (.inl s,_) => .inl (.inl s)
  | (.inr j,none) => .inl (.inr (R.bin j))
  | (.inr j,some i) => .inr (R.target j i)

def lag : (S ⊕ J) × Option (Fin 8) → G
  | (.inr j,some i) => -R.offset j i
  | _ => 0

def option (p : J → Word 8) : S ⊕ J → Option (Fin 8)
  | .inl _ => none
  | .inr j => if p j = 0 then none else some (chosenEdge (p j))

variable (N : Network G Δ) (A : Translations G Δ) (name : S ⊕ J ≃ N.Node)

abbrev result : Network G (Δ × (G → J → Word 8)) :=
  ((N.ignoring _).copies (A.withArray _) fun u x => option (x.2 0) (name.symm u)).merge (A.withArray _)
    (fun u => R.host (name.symm u.1,u.2)) fun u => R.lag (name.symm u.1,u.2)

theorem sum_guests (f : N.Node × Option (Fin 8) → ℕ) (v : (S ⊕ Fin n) ⊕ Fin (m*n)) :
    ∑ u ∈ univ.filter (fun u => R.host (name.symm u.1,u.2) = v),f u = match v with
      | .inl (.inl s) => ∑ o,f (name (.inl s),o)
      | .inl (.inr b) => ∑ j ∈ univ.filter (R.bin · = b),f (name (.inr j),none)
      | .inr r => ∑ e ∈ incoming R.target r,f (name (.inr e.1),some e.2) := by
  rw [sum_filter,Fintype.sum_prod_type,← name.sum_comp,Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  conv_lhs => enter [2,2,j]; rw [Fintype.sum_option]
  rcases v with (s | b) | r <;> simp [host,incoming,sum_filter,Fintype.sum_prod_type]

theorem result_tame {l r c : ℕ} (tame : N.Tame l r c) (r0 : 0 < r) :
    (R.result N A name).Tame l r ((2*m + 64)*(82*c + 16)) := by
  have reads : ∀ u : S ⊕ J,Reads 8 fun x : Δ × (G → J → Word 8) => option (x.2 0) u
    | .inl _ => .const none
    | .inr j => ((Reads.all fun p : Word 8 => if p = 0 then none else some (chosenEdge p)).comp
        (φ := fun x : Δ × (G → J → Word 8) => x.2 0 j) (by (refine HasCirc.mono (Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) j) ?_; exact le_rfl))).mono (by simp)
  have copies := (tame.ignoring _).copies (A.withArray (J → Word 8)) r0 fun u => reads (name.symm u)
  refine (copies.mono (by simp; omega)).merge _ _ (fun v => ?_) (by omega)
  rw [card_eq_sum_ones,R.sum_guests N name]
  rcases v with (s | b) | r <;> simp only [← card_eq_sum_ones]
  · simp
  · exact (R.bin_small b).trans (by omega)
  · exact (R.degree r).trans (by omega)

def HasDegrees (m D : ℕ) : Prop := ∀ u,(N.ends (name u)).card ≤ u.elim (fun _ => m*D) fun _ => D

theorem result_degree {D : ℕ} (degrees : HasDegrees N name (2*m) D) :
    HasDegrees (R.result N A name) (.refl _) m (2^13*D) := fun v => by
  have copy (u o) :=
    ((N.ignoring _).card_ends_copies (A.withArray (J → Word 8)) (fun u x => option (x.2 0) (name.symm u))
      (name u,o)).trans (Nat.mul_le_mul (degrees u) (by simp : _ ≤ 81))
  have := Nat.zero_le (m*D)
  rw [Equiv.refl_apply,card_ends_merge,R.sum_guests N name]
  rcases v with (s | b) | r
  · exact (sum_le_card_nsmul _ _ _ fun o _ => copy (.inl s) o).trans (by simp; linarith)
  · exact (sum_le_card_nsmul _ _ (D*81) fun j _ => copy (.inr j) _).trans
      ((Nat.mul_le_mul_right _ (R.bin_small b)).trans (by simp; linarith))
  · exact (sum_le_card_nsmul _ _ (D*81) fun e _ => copy (.inr e.1) _).trans
      ((Nat.mul_le_mul_right _ (R.degree r)).trans (by simp; omega))

theorem result_load_le {y : ℕ} (loads : ∀ e δ,N.load e δ ≤ y) (e x) : (R.result N A name).load e x ≤ y :=
  le_trans (by dsimp only; split_ifs <;> simp) (loads e.1 x.1)

theorem result_totalLoad (x) : (R.result N A name).totalLoad (A.withArray _) x = N.totalLoad A x.1 :=
  (N.ignoring _).totalLoad_copies (A.withArray _) _ x

theorem result_contraction (x) : (R.result N A name).contraction (A.withArray _) x = N.contraction A x.1 :=
  (contraction_merge ..).trans (contraction_copies ..)

def WithinLimits (M : ℕ) (δ : Δ) : Prop :=
  ∀ a u,N.nodeLoad A (name u) (A.act a δ) ≤ u.elim (fun _ => 4*sparsity*M) fun _ => M

def Heavy (m M : ℕ) (j : J) (δ : Δ) : Prop := 2*sparsity*M < m*N.nodeLoad A (name (.inr j)) δ

theorem hasCirc_heavy {l r c : ℕ} (tame : N.Tame l r c) (m M : ℕ) (j : J) :
    HasCirc (Heavy N A name m M j) (2^(c*c)*(c*c + 2)) := by
  have reads : Reads ((N.ends (name (.inr j))).card*c) (Heavy N A name m M j) :=
    .of_family _ (fun i => (tame.load_reads i.1).comp (A.wiring (N.offset i))) fun δ δ' same =>
      congrArg (_ < _*·) (sum_congr rfl same)
  exact (reads.mono (Nat.mul_le_mul_right c (tame.degree _))).hasCirc.mono (by simp)

theorem few_heavy {M : ℕ} {δ : Δ} (light : N.totalLoad A δ ≤ n*Fintype.card G*M) (heavy : Finset (J × G))
    (areHeavy : ∀ v ∈ heavy,Heavy N A name m M v.1 (A.act v.2 δ)) :
    sparsity*heavy.card ≤ m*n*Fintype.card G := by
  have total : ∑ j,∑ a,N.nodeLoad A (name (.inr j)) (A.act a δ) ≤ 2*(n*Fintype.card G*M) := by
    have all := N.sum_nodeLoad A δ
    rw [← name.sum_comp,Fintype.sum_sum_type] at all
    omega
  have markov : heavy.card*(2*sparsity*M + 1) ≤ m*(2*(n*Fintype.card G*M)) :=
    calc _ ≤ ∑ v : J × G,m*N.nodeLoad A (name (.inr v.1)) (A.act v.2 δ) :=
          (card_nsmul_le_sum heavy _ (2*sparsity*M + 1) areHeavy).trans (sum_le_sum_of_subset (subset_univ _))
      _ ≤ _ := by rw [← mul_sum,Fintype.sum_prod_type]; exact Nat.mul_le_mul_left m total
  refine Nat.le_of_mul_le_mul_right (c := 2*sparsity*M + 1) ?_ (by omega)
  linarith only [Nat.mul_le_mul_left sparsity markov,Nat.zero_le (m*n*Fintype.card G)]

def Selects (marked : J × G → Prop) (p : G → J → Word 8) : Prop :=
  IsMatching (lift R.target R.offset) (fun v => p v.2 v.1) ∧ ∀ v,marked v ↔ p v.2 v.1 ≠ 0

theorem result_withinLimits {M : ℕ} {δ : Δ} {p : G → J → Word 8} (m0 : 0 < m) (limits : WithinLimits N A name M δ)
    (selects : R.Selects (fun v => Heavy N A name m M v.1 (A.act v.2 δ)) p) :
    WithinLimits (R.result N A name) (A.withArray _) (.refl _) M (δ,p) := fun a v => by
  obtain ⟨matching,selected⟩ := selects
  have same (u x) : (N.ignoring _).nodeLoad (A.withArray (J → Word 8)) u x = N.nodeLoad A u x.1 := rfl
  rw [Equiv.refl_apply,nodeLoad_merge,R.sum_guests N name]
  rcases v with (s | b) | r <;>
    simp only [nodeLoad_copies,same,Equiv.symm_apply_apply,lag,prod_act,arrays_act,act_act,zero_add,
      Sum.elim_inl,Sum.elim_inr]
  ·
    simpa using limits a (.inl s)
  ·
    refine Nat.le_of_mul_le_mul_left ?_ m0
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (2*sparsity*M) fun j _ => ?_).trans
      ((Nat.mul_le_mul_right _ (R.bin_small b)).trans (le_of_eq (by ring)))
    by_cases stays : p a j = 0
    · simpa [option,stays,Heavy] using selected (j,a)
    · simp [option,stays]
  ·
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ M fun e _ => limits _ (.inr e.1)).trans
      ((Nat.mul_le_mul_right M (card_le_one.2 ?_)).trans (by simp))
    simp only [mem_filter,incoming,mem_univ,true_and,option,Option.ite_none_left_eq_some,Option.some.injEq]
    rintro e ⟨here,sends,edge⟩ e' ⟨here',sends',edge'⟩
    obtain ⟨first,site⟩ := Prod.mk.inj (matching.chosen_injective (u := (e.1,_)) (v := (e'.1,_)) sends sends'
      (by simp [lift,edge,edge',here,here']))
    exact Prod.ext first (by rw [← edge,site,first,edge'])

end BalancingRound
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network BalancingRound

theorem BalancingRound.easy_of_selection {G Δ J : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]
    [Fintype J] [DecidableEq J] {t : Budget} {A : Translations G Δ} {n m s g : ℕ} (R : BalancingRound J G n m)
    {marked : J → Δ → Prop} {P : Δ → Prop} {F : Δ → ℝ} (circuit : ∀ j,HasCirc (marked j) s)
    (sparse : ∀ δ,P δ → ∀ set : Finset (J × G),(∀ v ∈ set,marked v.1 (A.act v.2 δ)) →
      sparsity*set.card ≤ m*n*Fintype.card G)
    (few : Fintype.card J ≤ 2*(m*n)) (pos : 0 < m*n) (affords : n*Fintype.card G ≤ t.unit)
    (easy : Easy t (A.withArray (J → Word 8)) g (fun x => P x.1 ∧ R.Selects (fun v => marked v.1 (A.act v.2 x.1)) x.2)
      fun x => F x.1) :
    Easy t A (g + m*(2*s + 13000) + m*16) P F := by
  have nodes := Nat.mul_le_mul_left m affords
  have unsettled := Nat.mul_le_mul_right (Fintype.card G) few

  have signed := easy.mul (g' := m*(2*s + 13000)) (isArrayCount_selectionSign R.offset R.degree A circuit) <| by
    linarith [Nat.le_mul_of_pos_left (Fintype.card G) pos,Nat.mul_le_mul_left s nodes,Nat.mul_le_mul_left s unsettled,
      Nat.zero_le (m*t.unit)]

  refine (signed.sum (g' := m*16) (by (try simp only [Complexity.len_F2,Complexity.len_fun,Fintype.card_fin,Nat.mul_one]); linarith)).weaken le_rfl fun δ holds =>
    ⟨fun p nonzero => ⟨holds,of_selectionSign_ne_zero nonzero⟩,?_⟩
  have : DecidablePred fun v : J × G => marked v.1 (A.act v.2 δ) := Classical.decPred _
  have signs := @Concentrates.sum_sign _ _ _ inferInstance _ _ R.concentrates _ this
    (sparse δ holds _ fun _ member => (mem_filter.1 member).2)
  simp only [← sum_mul]
  refine (one_mul _).symm.trans (congrArg (·*_) (signs.symm.trans ?_))
  exact Fintype.sum_equiv ⟨fun p a j => p (j,a),fun p v => p v.2 v.1,fun _ => rfl,fun _ => rfl⟩ _ _ fun _ => rfl

def Frame.EvenAreEasy (f : Frame) (dim nodes degree load nodeLoad tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    Fintype.card N.Node ≤ nodes → N.DegreeAtMost degree → (∀ e δ,N.load e δ ≤ load) → N.Tame (2^f.h) f.r tame →
    Easy f.budget A cost (fun δ => ∀ a u,N.nodeLoad A u (A.act a δ) ≤ nodeLoad) (N.contraction A)

def Frame.PartlySettledAreEasy (f : Frame) (k n y M : ℕ) (excess settled degree tame cost : ℕ) : Prop :=
  ∀ (Δ S J : Type) [Bits Δ] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] (A : Translations (Word k) Δ)
    (N : Network (Word k) Δ) (name : S ⊕ J ≃ N.Node),Fintype.card S ≤ settled → Fintype.card J ≤ excess*n →
    HasDegrees N name excess degree → (∀ e δ,N.load e δ ≤ y) → N.Tame (2^f.h) f.r tame →
    Easy f.budget A cost (fun δ => N.totalLoad A δ ≤ n*2^k*M ∧ WithinLimits N A name M δ) (N.contraction A)

theorem balancing_round {m : ℕ} (m0 : 0 < m) (c : ℕ) :
    ∃ c' g',∀ {f : Frame} {k n y M s D g : ℕ},4*2^k ≤ n → f.budget.Affords k n →
      f.PartlySettledAreEasy k n y M (excess := m) (settled := s + n) (degree := 2^13*D) (tame := c') (cost := g) →
      f.PartlySettledAreEasy k n y M (excess := 2*m) (settled := s) (degree := D) (tame := c) (cost := g + g') := by
  refine ⟨(2*m + 64)*(82*c + 16),m*(2*(2^(c*c)*(c*c + 2)) + 13000) + m*16,?_⟩
  intro f k n y M s D g many affords easy Δ S J _ _ _ _ _ A N name settled unsettled degrees loads tame
  rw [Nat.mul_assoc] at unsettled
  obtain ⟨R⟩ := BalancingRound.nonempty (G := Word k) m0 unsettled (by rwa [card_word])

  have after := easy _ (S ⊕ Fin n) (Fin (m*n)) (A.withArray _) (R.result N A name) (.refl _) (by simpa using settled)
    (by simp) (R.result_degree N A name degrees) (R.result_load_le N A name loads) (R.result_tame N A name tame f.r_pos)

  rw [← Nat.add_assoc]
  refine R.easy_of_selection (hasCirc_heavy N A name tame m M)
    (fun δ light => few_heavy N A name (by rw [card_word]; exact light.1)) unsettled
    (Nat.mul_pos m0 (lt_of_lt_of_le (by positivity) many)) (by rw [card_word]; exact affords.nodes) ?_
  exact after.weaken le_rfl fun x ⟨⟨light,limits⟩,selects⟩ =>
    ⟨⟨(R.result_totalLoad N A name x).trans_le light,R.result_withinLimits N A name m0 limits selects⟩,
      (R.result_contraction N A name x).symm⟩

theorem Frame.EvenAreEasy.no_excess {f : Frame} {k n y M s D c g : ℕ}
    (easy : f.EvenAreEasy k (s + n) D y (4*sparsity*M) c g) : f.PartlySettledAreEasy k n y M 1 s D c g := by
  intro Δ S J _ _ _ _ _ A N name settled unsettled degrees loads tame
  have few : Fintype.card N.Node ≤ s + n := by rw [← Fintype.card_congr name,Fintype.card_sum]; omega
  have degree : N.DegreeAtMost D := fun u => by
    obtain ⟨u,rfl⟩ := name.surjective u
    exact (degrees u).trans (by cases u <;> simp)
  refine (easy Δ A N few degree loads tame).weaken le_rfl fun δ limits => ⟨fun a u => ?_,rfl⟩
  obtain ⟨u | u,rfl⟩ := name.surjective u
  · exact limits.2 a _
  · exact (limits.2 a _).trans (Nat.le_mul_of_pos_left M (Nat.mul_pos (by omega) sparsity_pos))

theorem balancing_rounds (i c : ℕ) :
    ∃ c' g',∀ {f : Frame} {k n y M s D g : ℕ},4*2^k ≤ n → f.budget.Affords k n →
      f.EvenAreEasy k (s + (i + 1)*n) (2^(13*i)*D) y (4*sparsity*M) c' g →
      f.PartlySettledAreEasy k n y M (2^i) s D c (g + g') := by
  induction i generalizing c with
  | zero => exact ⟨c,0,fun _ _ easy => Frame.EvenAreEasy.no_excess (by simpa using easy)⟩
  | succ i ih =>
    obtain ⟨c₁,g₁,first⟩ := balancing_round (Nat.two_pow_pos i) c
    obtain ⟨c',g',others⟩ := ih c₁
    refine ⟨c',g' + g₁,fun {f k n y M s D g} many affords easy => ?_⟩
    rw [show s + (i + 1 + 1)*n = s + n + (i + 1)*n by ring,
      show 2^(13*(i + 1))*D = 2^(13*i)*(2^13*D) by ring] at easy
    rw [Nat.pow_succ',← Nat.add_assoc]
    exact first many affords (others many affords easy)

theorem balance_nodes (i c : ℕ) : ∃ c' g',∀ {f : Frame} {k n y D g : ℕ},4*2^k ≤ n → f.budget.Affords k n →
    f.EvenAreEasy (dim := k) (nodes := (i + 1)*n) (degree := 2^(13*i)*D) (load := y)
      (nodeLoad := 4*sparsity*(D*y)) (tame := c') (cost := g) →
    f.LightAreEasy (dim := k) (nodes := 2^i*n) (degree := D) (load := y) (total := n*2^k*(D*y))
      (tame := c) (cost := g + g') := by
  obtain ⟨c',g',rounds⟩ := balancing_rounds i c
  refine ⟨c',g',fun {f k n y D g} many affords easy Δ _ A N few degree loads tame => ?_⟩

  have degrees : HasDegrees N (Equiv.emptySum Empty _) (2^i) D := fun | .inr _ => degree _
  have limits (δ : Δ) : WithinLimits N A (Equiv.emptySum Empty _) (D*y) δ := fun
    | _,.inr _ => (sum_le_card_nsmul _ _ y fun _ _ => loads _ _).trans (Nat.mul_le_mul_right y (degree _))
  have all := rounds (s := 0) (M := D*y) (D := D) (y := y) (g := g) many affords (by rwa [Nat.zero_add])
  exact (all Δ Empty N.Node A N _ (by simp) few degrees loads tame).weaken le_rfl
    fun δ light => ⟨⟨light,limits δ⟩,rfl⟩

end Superlinear
end

noncomputable section
namespace Superlinear.Walks
open Finset Function
variable {V Port : Type} {R : ℕ} (rot : V × Port → V × Port) (load : V × Port → ℕ)

abbrev State (V Port : Type) (R : ℕ) : Type := V × (Fin R → Port)

def step (t : Fin R) (x : State V Port R) : State V Port R :=
  ((rot (x.1,x.2 t)).1,update x.2 t (rot (x.1,x.2 t)).2)

def walk : List (Fin R) → State V Port R → State V Port R
  | [],x => x
  | t :: ts,x => walk ts (step rot t x)

def walkLoad : List (Fin R) → State V Port R → ℕ
  | [],_ => 0
  | t :: ts,x => load (x.1,x.2 t) + walkLoad ts (step rot t x)

def before (t : Fin R) : List (Fin R) := (List.finRange R).take t

def after (t : Fin R) : List (Fin R) := (List.finRange R).drop (t + 1)

def start (h : V × Port) (t : Fin R) (η : Fin R → Port) : State V Port R :=
  walk rot (before t).reverse (h.1,update η t h.2)

def good [Fintype Port] (R M : ℕ) (h : V × Port) : Finset (Fin R × (Fin R → Port)) :=
  univ.filter fun p => Fintype.card Port*walkLoad rot load (List.finRange R) (start rot h p.1 p.2) ≤ 4*(R*M)

theorem times_split (t : Fin R) : List.finRange R = before t ++ t :: after t := by
  conv_lhs => rw [← List.take_append_drop t (List.finRange R),List.drop_eq_getElem_cons (by simp)]
  simp [before,after]

theorem nodup_times (t : Fin R) : (before t ++ t :: after t).Nodup := times_split t ▸ List.nodup_finRange R

theorem nodup_before (t : Fin R) : (before t).reverse.Nodup :=
  List.nodup_reverse.2 (List.nodup_append.1 (nodup_times t)).1

theorem nodup_after (t : Fin R) : (after t).Nodup := (List.nodup_cons.1 (List.nodup_append.1 (nodup_times t)).2.1).2

theorem notMem_before (t : Fin R) : t ∉ (before t).reverse := fun h =>
  (List.nodup_append.1 (nodup_times t)).2.2 t (List.mem_reverse.1 h) t (by simp) rfl

theorem notMem_after (t : Fin R) : t ∉ after t := (List.nodup_cons.1 (List.nodup_append.1 (nodup_times t)).2.1).1

theorem walk_append (ts us : List (Fin R)) (x) : walk rot (ts ++ us) x = walk rot us (walk rot ts x) := by
  induction ts generalizing x <;> simp [walk, *]

theorem walkLoad_append (ts us : List (Fin R)) (x) :
    walkLoad rot load (ts ++ us) x = walkLoad rot load ts x + walkLoad rot load us (walk rot ts x) := by
  induction ts generalizing x <;> simp [walk,walkLoad,Nat.add_assoc, *]

theorem walk_update {t : Fin R} {ts : List (Fin R)} (other : t ∉ ts) (v : V) (η : Fin R → Port) (p : Port) :
    (walk rot ts (v,update η t p)).1 = (walk rot ts (v,η)).1 ∧
      walkLoad rot load ts (v,update η t p) = walkLoad rot load ts (v,η) := by
  induction ts generalizing v η with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ts ih =>
    have ne : t ≠ s := List.ne_of_not_mem_cons other
    simp only [walk,walkLoad,step,update_of_ne ne.symm,update_comm ne,
      ih (List.not_mem_of_not_mem_cons other),and_self]

theorem walk_map {f : V → V} (symmetry : ∀ v p,rot (f v,p) = (f (rot (v,p)).1,(rot (v,p)).2))
    (ts : List (Fin R)) (v : V) (η) :
    walk rot ts (f v,η) = (f (walk rot ts (v,η)).1,(walk rot ts (v,η)).2) ∧
      walkLoad rot load ts (f v,η) = walkLoad rot (fun h => load (f h.1,h.2)) ts (v,η) := by
  induction ts generalizing v η with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ts ih => simp only [walk,walkLoad,step,symmetry,ih,and_self]

theorem walkLoad_eq_sum (x : State V Port R) :
    walkLoad rot load (List.finRange R) x = ∑ t,load ((walk rot (before t) x).1,(walk rot (before t) x).2 t) := by
  have general (ts : List (Fin R)) : ∀ (x) (n) (h : ts.length = n),walkLoad rot load ts x =
      ∑ i : Fin n,load ((walk rot (ts.take i) x).1,(walk rot (ts.take i) x).2 (ts[i.val]'(h ▸ i.2))) := by
    induction ts with
    | nil => rintro x _ rfl; simp [walkLoad]
    | cons t ts ih =>
      rintro x _ rfl
      exact (congrArg (load (x.1,x.2 t) + ·) (ih _ _ rfl)).trans (Eq.symm (Fin.sum_univ_succ _))
  simpa [before] using general (List.finRange R) x R (by simp)

variable {rot load} (twice : Involutive rot)
include twice

theorem step_step (t : Fin R) (x) : step rot t (step rot t x) = x := by simp [step,twice _]

theorem walk_reverse (ts : List (Fin R)) (x) : walk rot ts.reverse (walk rot ts x) = x := by
  induction ts generalizing x <;> simp [walk,walk_append,step_step twice, *]

theorem walkLoad_reverse (symmetric : ∀ h,load (rot h) = load h) (ts : List (Fin R)) (x) :
    walkLoad rot load ts.reverse (walk rot ts x) = walkLoad rot load ts x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    rw [List.reverse_cons,walkLoad_append,walk,ih,walk_reverse twice,Nat.add_comm]
    simp [walkLoad,step,symmetric]

theorem walk_start (h : V × Port) (t : Fin R) (η) :
    walk rot (before t) (start rot h t η) = (h.1,update η t h.2) := by
  simpa [start] using walk_reverse twice (before t).reverse (h.1,update η t h.2)

theorem finish_eq (h : V × Port) (t : Fin R) (η) :
    (walk rot (List.finRange R) (start rot h t η)).1 = (walk rot (after t) ((rot h).1,η)).1 := by
  rw [times_split t,walk_append,walk_start twice]
  simp only [walk,step,update_self,update_idem]
  exact (walk_update rot 0 (notMem_after t) ..).1

theorem walkLoad_start (symmetric : ∀ h,load (rot h) = load h) (h : V × Port) (t : Fin R) (η) :
    walkLoad rot load (List.finRange R) (start rot h t η) =
      walkLoad rot load (before t).reverse (h.1,η) + (load h + walkLoad rot load (after t) ((rot h).1,η)) := by
  have back := walkLoad_reverse twice symmetric (before t).reverse (h.1,update η t h.2)
  rw [List.reverse_reverse,(walk_update rot load (notMem_before t) ..).2] at back
  rw [times_split t,walkLoad_append,walk_start twice,start,back]
  simp only [walkLoad,step,update_self,update_idem,(walk_update rot load (notMem_after t) ..).2]

omit twice

theorem card_le_twice_card_small {ι : Type} [Fintype ι] {f : ι → ℕ} {B : ℕ} (mean : ∑ i,f i ≤ Fintype.card ι*B) :
    Fintype.card ι ≤ 2*(univ.filter fun i => f i ≤ 2*B).card := by
  have all := card_filter_add_card_filter_not (s := univ) fun i => f i ≤ 2*B
  have large : (univ.filter fun i => ¬f i ≤ 2*B).card*(2*B + 1) ≤ ∑ i,f i :=
    (card_nsmul_le_sum _ f _ fun i hi => Nat.lt_of_not_le (mem_filter.1 hi).2).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [card_univ] at all
  generalize (univ.filter fun i => ¬f i ≤ 2*B).card = bad at all large
  have : 2*bad ≤ Fintype.card ι :=
    Nat.le_of_mul_le_mul_right (c := 2*B + 1) (by linarith [Nat.zero_le (Fintype.card ι)]) (by omega)
  omega

variable [Fintype Port]

theorem sum_resample (t : Fin R) (f : (Fin R → Port) → ℕ) :
    Fintype.card Port*∑ η,f η = ∑ p,∑ η : Fin R → Port,f (update η t p) := by
  have swap : Involutive fun x : Port × (Fin R → Port) => (x.2 t,update x.2 t x.1) := fun x => by simp
  have resampled := Equiv.sum_comp (swap.toPerm _) fun x => f x.2
  change ∑ x : Port × (Fin R → Port),f (update x.2 t x.1) = _ at resampled
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at resampled
  simpa only [sum_const,card_univ,smul_eq_mul] using resampled.symm

variable {M : ℕ} (light : ∀ v,∑ p,load (v,p) ≤ M)
include light

theorem mean_walkLoad {ts : List (Fin R)} (distinct : ts.Nodup) (v : V) :
    Fintype.card Port*∑ η,walkLoad rot load ts (v,η) ≤ ts.length*(Fintype.card Port^R*M) := by
  induction ts generalizing v with
  | nil => simp [walkLoad]
  | cons t ts ih =>
    rcases (Fintype.card Port).eq_zero_or_pos with noPorts | ports
    · simp [noPorts]
    rw [List.nodup_cons] at distinct
    rw [sum_resample t]
    simp only [walkLoad,step,update_self,update_idem,(walk_update rot load distinct.1 ..).2,sum_add_distrib,
      sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,← mul_sum]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.add_le_add (Nat.le_of_mul_le_mul_left ?_ ports) (Nat.mul_le_mul_left _ (light v))
    rw [mul_sum]
    exact sum_le_card_nsmul _ _ _ fun p _ => ih distinct.2 _

theorem many_good (twice : Involutive rot) (symmetric : ∀ h,load (rot h) = load h) {h : V × Port}
    (thin : Fintype.card Port*load h ≤ R*M) : R*Fintype.card Port^R ≤ 2*(good rot load R M h).card := by
  let scaledLoad (p : Fin R × (Fin R → Port)) :=
    Fintype.card Port*walkLoad rot load (List.finRange R) (start rot h p.1 p.2)

  have mean (t : Fin R) : ∑ η,scaledLoad (t,η) ≤ Fintype.card Port^R*(2*(R*M)) := by
    have back := mean_walkLoad (rot := rot) light (nodup_before t) h.1
    have forth := mean_walkLoad (rot := rot) light (nodup_after t) (rot h).1
    have length : (before t).reverse.length + (after t).length ≤ R := by simp [before,after]; omega
    simp only [scaledLoad,walkLoad_start twice symmetric,← mul_sum,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fun,Fintype.card_fin,smul_eq_mul]
    linarith [Nat.mul_le_mul_left (Fintype.card Port^R) thin,
      Nat.mul_le_mul_right (Fintype.card Port^R*M) length]
  have markov := card_le_twice_card_small (f := scaledLoad) (B := 2*(R*M)) <| by
    rw [Fintype.sum_prod_type]
    exact (sum_le_card_nsmul _ _ _ fun t _ => mean t).trans (by simp [Nat.mul_assoc])
  rw [← Nat.mul_assoc 2 2] at markov
  exact le_trans (by simp) markov

end Superlinear.Walks
end

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations Function Walks
variable {G Δ Port : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ}

namespace Ports
variable (P : N.Ports Port) (A : Translations G Δ)

def socket (x : (N.Wire × G) × Bool) : (N.Node × G) × Port :=
  ((N.node (x.1.1,x.2),x.1.2 - N.offset (x.1.1,x.2)),P.port (x.1.1,x.2))

theorem socket_injective : Injective P.socket := by
  rintro ⟨⟨e,a⟩,s⟩ ⟨⟨e',a'⟩,s'⟩ same
  simp only [socket,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (P.distinct _ _ same.1.1 same.2)
  simpa using same

def rot : (N.Node × G) × Port → (N.Node × G) × Port := extend P.socket (fun x => P.socket (x.1,!x.2)) id

def loadAt (δ : Δ) : (N.Node × G) × Port → ℕ :=
  extend P.socket (fun x => N.load x.1.1 (A.act x.1.2 δ)) fun _ => 0

@[simp] theorem rot_socket (x) : P.rot (P.socket x) = P.socket (x.1,!x.2) := P.socket_injective.extend_apply ..

@[simp] theorem loadAt_socket (δ : Δ) (x) : P.loadAt A δ (P.socket x) = N.load x.1.1 (A.act x.1.2 δ) :=
  P.socket_injective.extend_apply ..

theorem socket_shift (e : N.Wire) (a b : G) (s : Bool) :
    (((P.socket ((e,a),s)).1.1,(P.socket ((e,a),s)).1.2 + b),(P.socket ((e,a),s)).2) =
      P.socket ((e,a + b),s) := by
  simp only [socket,sub_add_eq_add_sub]

theorem used_or_unused (h : (N.Node × G) × Port) :
    (∃ x,P.socket x = h) ∨ ∀ b,¬∃ x,P.socket x = ((h.1.1,b),h.2) :=
  or_iff_not_imp_left.2 fun unused b ⟨x,hx⟩ =>
    unused ⟨((x.1.1,x.1.2 + (h.1.2 - b)),x.2),by rw [← socket_shift,hx]; simp⟩

theorem rot_unused {h} (unused : ¬∃ x,P.socket x = h) : P.rot h = h := extend_apply' _ _ _ unused

theorem loadAt_unused {h} (unused : ¬∃ x,P.socket x = h) (δ : Δ) : P.loadAt A δ h = 0 := extend_apply' _ _ _ unused

theorem rot_rot : Involutive P.rot := fun h => by
  rcases P.used_or_unused h with ⟨x,rfl⟩ | unused
  · simp
  · rw [P.rot_unused (h := h) (unused _),P.rot_unused (h := h) (unused _)]

theorem loadAt_rot (δ : Δ) (h) : P.loadAt A δ (P.rot h) = P.loadAt A δ h := by
  rcases P.used_or_unused h with ⟨x,rfl⟩ | unused
  · simp
  · rw [P.rot_unused (h := h) (unused _)]

theorem rot_shift (b : G) (h : (N.Node × G) × Port) :
    P.rot ((h.1.1,h.1.2 + b),h.2) = (((P.rot h).1.1,(P.rot h).1.2 + b),(P.rot h).2) := by
  rcases P.used_or_unused h with ⟨⟨⟨e,a⟩,s⟩,rfl⟩ | unused
  · simp only [rot_socket,socket_shift]
  · rw [P.rot_unused (h := h) (unused _),P.rot_unused (unused _)]

theorem loadAt_shift (δ : Δ) (b : G) (h : (N.Node × G) × Port) :
    P.loadAt A δ ((h.1.1,h.1.2 + b),h.2) = P.loadAt A (A.act b δ) h := by
  rcases P.used_or_unused h with ⟨⟨⟨e,a⟩,s⟩,rfl⟩ | unused
  · simp only [loadAt_socket,socket_shift,act_act]
  · rw [P.loadAt_unused A (h := h) (unused _),P.loadAt_unused A (unused _)]

theorem sum_loadAt [Fintype Port] (δ : Δ) (v : N.Node × G) :
    ∑ p,P.loadAt A δ (v,p) = N.nodeLoad A v.1 (A.act v.2 δ) := by
  symm
  refine sum_of_injOn P.port (fun i hi i' hi' => P.distinct i i' ((mem_ends.1 hi).trans (mem_ends.1 hi').symm))
    (fun _ _ => mem_univ _) (fun p _ other => ?_) fun i here => ?_
  · refine P.loadAt_unused A ?_ δ
    rintro ⟨x,hx⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    exact other ⟨(x.1.1,x.2),mem_ends.2 rfl,rfl⟩
  · rw [show (v,P.port i) = P.socket ((i.1,N.offset i + v.2),i.2) by simp [socket,mem_ends.1 here],
      loadAt_socket,act_act]

variable {R : ℕ}

theorem walk_shift (b : G) (ts : List (Fin R)) (v : N.Node × G) (η) :
    walk P.rot ts ((v.1,v.2 + b),η) =
      (((walk P.rot ts (v,η)).1.1,(walk P.rot ts (v,η)).1.2 + b),(walk P.rot ts (v,η)).2) :=
  (walk_map P.rot 0 (f := fun v => (v.1,v.2 + b)) (fun v p => P.rot_shift b (v,p)) ts v η).1

theorem start_shift (e : N.Wire) (a b : G) (t : Fin R) (η) : start P.rot (P.socket ((e,a + b),false)) t η =
    (fun x => ((x.1.1,x.1.2 + b),x.2)) (start P.rot (P.socket ((e,a),false)) t η) := by
  rw [← socket_shift]
  exact P.walk_shift ..

theorem good_shift [Fintype Port] (δ : Δ) (M : ℕ) (e : N.Wire) (a : G) :
    good P.rot (P.loadAt A (A.act a δ)) R M (P.socket ((e,0),false)) =
      good P.rot (P.loadAt A δ) R M (P.socket ((e,a),false)) := by
  refine filter_congr fun p _ => ?_
  conv_rhs => rw [← zero_add a,start_shift]
  rw [(walk_map P.rot (P.loadAt A δ) (f := fun v => (v.1,v.2 + a)) (fun v p => P.rot_shift a (v,p)) _ _ _).2]
  simp only [loadAt_shift]

theorem walkLoad_reads {c : ℕ} (reads : ∀ e,Reads c (N.load e)) (ts : List (Fin R)) (x) :
    Reads (ts.length*c) fun δ => walkLoad P.rot (P.loadAt A δ) ts x := by
  have one (h) : Reads c (P.loadAt A · h) := by
    rcases P.used_or_unused h with ⟨x,rfl⟩ | unused
    · simpa using (reads x.1.1).comp (A.wiring x.1.2)
    · simpa only [P.loadAt_unused A (h := h) (unused _)] using Reads.const 0
  induction ts generalizing x with
  | nil => exact .const 0
  | cons t ts ih =>
    exact (((one _).pair (ih _)).map fun n => n.1 + n.2).mono (by rw [List.length_cons,Nat.succ_mul]; omega)

end Ports
end Superlinear.Network
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

def Touches {Link U : Type} (node : Link × Bool → U) (offset : Link × Bool → G) (l : Link × G) (v : U × G) : Prop :=
  ∃ side,node (l.1,side) = v.1 ∧ v.2 + offset (l.1,side) = l.2

structure Detours (N : Network G Δ) : Type 1 where
  (Link Part : Type)
  [finiteLink : Fintype Link] [decLink : DecidableEq Link] [finitePart : Fintype Part] [decPart : DecidableEq Part]

  node : Link × Bool → N.Node
  offset : Link × Bool → G

  capacity : Link → ℕ

  path : N.Wire × G → Part → Option Bool → Link × G

  path_shift : ∀ e a b p hop,path (e,a + b) p hop = ((path (e,a) p hop).1,(path (e,a) p hop).2 + b)

  path_ends : ∀ w p side,Touches node offset (path w p (some side)) (N.node (w.1,side),w.2 - N.offset (w.1,side))

  path_middle : ∀ w p hop,∃ v,Touches node offset (path w p hop) v ∧ Touches node offset (path w p none) v

  part : N.Wire → Δ → ℕ → Part

instance {N : Network G Δ} (D : Detours N) : Fintype D.Link := D.finiteLink
instance {N : Network G Δ} (D : Detours N) : DecidableEq D.Link := D.decLink
instance {N : Network G Δ} (D : Detours N) : Fintype D.Part := D.finitePart
instance {N : Network G Δ} (D : Detours N) : DecidableEq D.Part := D.decPart

namespace Detours
variable {N : Network G Δ} (T : Detours N) (A : Translations G Δ) (u : ℕ)

def users (l : T.Link × G) : Finset ((N.Wire × G) × T.Part) := univ.filter fun x => ∃ hop,T.path x.1 x.2 hop = l

def bitsOfPart (δ : Δ) (x : (N.Wire × G) × T.Part) : Finset ℕ :=
  (range (N.load x.1.1 (A.act x.1.2 δ))).filter fun i => T.part x.1.1 (A.act x.1.2 δ) i = x.2

def cargo (δ : Δ) (l : T.Link × G) : Finset ((N.Wire × G) × ℕ) :=
  (T.users l).biUnion fun x => (T.bitsOfPart A δ x).image (x.1,·)

def Uncongested (δ : Δ) : Prop := ∀ l,∑ x ∈ T.users l,(T.bitsOfPart A δ x).card ≤ T.capacity l.1

theorem mem_cargo {δ : Δ} {l : T.Link × G} {x : (N.Wire × G) × ℕ} : x ∈ T.cargo A δ l ↔
    x.2 < N.load x.1.1 (A.act x.1.2 δ) ∧ ∃ hop,T.path x.1 (T.part x.1.1 (A.act x.1.2 δ) x.2) hop = l := by
  simp only [cargo,users,bitsOfPart,mem_biUnion,mem_image,mem_filter,mem_range,mem_univ,true_and]
  constructor
  · rintro ⟨y,path,i,⟨active,part⟩,rfl⟩
    exact ⟨active,by rwa [part]⟩
  · exact fun h => ⟨(x.1,_),h.2,x.2,⟨h.1,rfl⟩,rfl⟩

theorem mem_cargo_shift {δ : Δ} {l : T.Link} {e : N.Wire} {a b : G} {i : ℕ} :
    ((e,a),i) ∈ T.cargo A (A.act b δ) (l,0) ↔ ((e,a + b),i) ∈ T.cargo A δ (l,b) := by
  simp only [mem_cargo,act_act,T.path_shift,Prod.ext_iff,add_eq_right]

abbrev Wire : Type := Σ l,Fin (T.capacity l / u + 1)

abbrev Place : Type := (T.Wire u × G) × Fin u

def Carries (δ : Δ) (s : T.Place u) (x : (N.Wire × G) × ℕ) : Prop :=
  (T.cargo A (A.act s.1.2 δ) (s.1.1.1,0)).toList[u*s.1.1.2 + s.2]? = some ((x.1.1,x.1.2 - s.1.2),x.2)

def Sees (v : N.Node × G) (s : T.Place u) : Prop := Touches T.node T.offset (s.1.1.1,s.1.2) v

variable {T A u} {δ : Δ} {s s' : T.Place u} {x y : (N.Wire × G) × ℕ}

theorem carries_act (a : G) : T.Carries A u (A.act a δ) s x ↔
    T.Carries A u δ ((s.1.1,a + s.1.2),s.2) ((x.1.1,a + x.1.2),x.2) := by
  simp only [Carries,act_act,add_comm a,add_sub_add_right_eq_sub]

theorem Carries.unique (hx : T.Carries A u δ s x) (hy : T.Carries A u δ s y) : x = y := by
  simpa [Prod.ext_iff] using hx.symm.trans hy

theorem Carries.mem (h : T.Carries A u δ s x) : x ∈ T.cargo A δ (s.1.1.1,s.1.2) := by
  simpa using (T.mem_cargo_shift A).1 (mem_toList.1 (List.mem_of_getElem? h))

theorem Uncongested.card_cargo_le (h : T.Uncongested A δ) (l : T.Link × G) :
    (T.cargo A (A.act l.2 δ) (l.1,0)).card ≤ T.capacity l.1 :=
  calc _ ≤ (T.cargo A δ l).card :=
        card_le_card_of_injOn (fun x => ((x.1.1,x.1.2 + l.2),x.2)) (fun x hx => (T.mem_cargo_shift A).1 hx)
          fun x _ y _ same => by simpa [Prod.ext_iff] using same
    _ ≤ ∑ x ∈ T.users l,(T.bitsOfPart A δ x).card := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    _ ≤ T.capacity l.1 := h l

theorem Uncongested.exists_place (h : T.Uncongested A δ) (u0 : 0 < u) (active : x.2 < N.load x.1.1 (A.act x.1.2 δ))
    (hop : Option Bool) :
    ∃ s,T.Carries A u δ s x ∧ (s.1.1.1,s.1.2) = T.path x.1 (T.part x.1.1 (A.act x.1.2 δ) x.2) hop := by
  have member := (T.mem_cargo A).2 ⟨active,hop,rfl⟩
  generalize T.path x.1 (T.part x.1.1 (A.act x.1.2 δ) x.2) hop = l at member
  have listed : ((x.1.1,x.1.2 - l.2),x.2) ∈ T.cargo A (A.act l.2 δ) (l.1,0) :=
    (T.mem_cargo_shift A).2 (by simpa using member)

  obtain ⟨i,hi,found⟩ := List.getElem_of_mem (mem_toList.2 listed)
  have fits : i ≤ T.capacity l.1 := (length_toList _ ▸ hi).le.trans (h.card_cargo_le l)
  refine ⟨((⟨l.1,i / u,Nat.lt_succ_of_le (Nat.div_le_div_right fits)⟩,l.2),⟨i % u,Nat.mod_lt i u0⟩),?_,rfl⟩
  simp only [Carries,Nat.div_add_mod,List.getElem?_eq_getElem hi,found]

theorem Uncongested.seen_at_end (h : T.Uncongested A δ) (u0 : 0 < u) (active : x.2 < N.load x.1.1 (A.act x.1.2 δ))
    (side : Bool) : ∃ s,T.Carries A u δ s x ∧ T.Sees u (N.node (x.1.1,side),x.1.2 - N.offset (x.1.1,side)) s :=
  (h.exists_place u0 active (some side)).imp fun s hs => ⟨hs.1,by rw [Sees,hs.2]; exact T.path_ends ..⟩

theorem Uncongested.connected (h : T.Uncongested A δ) (u0 : 0 < u) {on : T.Place u → Prop}
    (locally : ∀ v s s',T.Sees u v s → T.Sees u v s' → T.Carries A u δ s x → T.Carries A u δ s' x → on s → on s')
    (hs : T.Carries A u δ s x) (hs' : T.Carries A u δ s' x) (start : on s) : on s' := by
  obtain ⟨middle,carries,link⟩ := h.exists_place u0 ((T.mem_cargo A).1 hs.mem).1 none
  have meets {s} (hs : T.Carries A u δ s x) : ∃ v,T.Sees u v s ∧ T.Sees u v middle := by
    obtain ⟨-,hop,path⟩ := (T.mem_cargo A).1 hs.mem
    simp only [Sees,link,← path]
    exact T.path_middle ..
  obtain ⟨v,first,second⟩ := meets hs
  obtain ⟨v',last,third⟩ := meets hs'
  exact locally v' _ _ third last carries hs' (locally v _ _ first second hs carries start)

theorem cargo_reads {c : ℕ} (loads : ∀ e,Reads c (N.load e)) (parts : ∀ e,Reads c (T.part e)) (l : T.Link × G) :
    Reads ((T.users l).card*(c + c)) (T.cargo A · l) :=
  .of_family (T.users l) (fun x => ((loads x.1.1).pair (parts x.1.1)).comp (A.wiring x.1.2)) fun δ δ' same =>
    biUnion_congr rfl fun x hx => by simp only [bitsOfPart,(Prod.mk.inj (same x hx)).1,(Prod.mk.inj (same x hx)).2]

end Detours
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Classical

def numberWith (n : ℕ) (P : ℕ → Prop) : ℕ := Nat.ofBits fun i : Fin n => P i

theorem testBit_numberWith {n i : ℕ} {P : ℕ → Prop} : (numberWith n P).testBit i ↔ i < n ∧ P i := by
  simp [numberWith,Nat.testBit_ofBits]

namespace Detours
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ} (T : Detours N)
  (A : Translations G Δ) (u : ℕ)

def ones (v : N.Node) (z : T.Wire u × Bool → ℕ) (s : T.Place u) : Prop :=
  ∃ side,T.node (s.1.1.1,side) = v ∧ T.offset (s.1.1.1,side) = s.1.2 ∧ wireBits (Fin u) (z (s.1.1,side)) s.2 = 1

def Agrees (δ : Δ) (v : N.Node × G) (on : T.Place u → Prop) : Prop :=
  ∀ s,on s → ∃ x,T.Carries A u δ s x ∧ ∀ s',T.Sees u v s' → T.Carries A u δ s' x → on s'

def decode (δ : Δ) (on : T.Place u → Prop) (w : N.Wire × G) : ℕ :=
  numberWith (N.load w.1 (A.act w.2 δ)) fun i => ∃ s,on s ∧ T.Carries A u δ s (w,i)

def encode (δ : Δ) (z : N.Wire × G → ℕ) (w : T.Wire u × G) (i : Fin u) : F2 :=
  if ∃ x,T.Carries A u δ (w,i) x ∧ (z x.1).testBit x.2 then 1 else 0

abbrev network : Network G Δ where
  Node := N.Node
  Wire := T.Wire u
  node i := T.node (i.1.1,i.2)
  offset i := T.offset (i.1.1,i.2)
  load _ _ := u
  tensor v δ z := (ind (T.Agrees A u δ (v,0) (T.ones u v z))) *
    N.tensor v δ fun i => T.decode A u δ (T.ones u v z) (i.1,N.offset i)
  tensor_local v δ z z' same := by
    have : T.ones u v z = T.ones u v z' :=
      funext fun s => propext (exists_congr fun side => and_congr_right fun here => by rw [same (s.1.1,side) here])
    rw [this]

abbrev view (Z : T.Wire u × G → Fin u → F2) (v : N.Node × G) (s : T.Place u) : Prop := T.Sees u v s ∧ Z s.1 s.2 = 1

theorem tensor_eq (δ : Δ) (Z : T.Wire u × G → Fin u → F2) (v : N.Node) (a : G) :
    (T.network A u).tensor v (A.act a δ) (fun i => wireNumber (Z (i.1,a + T.offset (i.1.1,i.2)))) =
      (ind (T.Agrees A u δ (v,a) (T.view u Z (v,a)))) *
        N.tensor v (A.act a δ) fun i => T.decode A u δ (T.view u Z (v,a)) (i.1,a + N.offset i) := by

  let move {E I : Type} : (E × G) × I ≃ (E × G) × I := ((Equiv.refl E).prodCongr (.addLeft a)).prodCongr (.refl I)
  have sees (s) : T.Sees u (v,0) s ↔ T.Sees u (v,a) (move s) := exists_congr fun side => by simp [move]
  have on (s) : T.ones u v (fun i => wireNumber (Z (i.1,a + T.offset (i.1.1,i.2)))) s ↔
      T.Sees u (v,a) (move s) ∧ Z (move s).1 (move s).2 = 1 := by
    rw [← sees,Sees,Touches,← exists_and_right]
    refine exists_congr fun side => ?_
    by_cases h : T.offset (s.1.1.1,side) = s.1.2 <;> simp [move,Prod.map,h]
  refine congrArg₂ _ (ind_congr ?_) (congrArg _ (funext fun i => ?_))
  · exact move.forall_congr fun s => imp_congr (on s) <| move.exists_congr fun x => and_congr (carries_act a) <|
      move.forall_congr fun s' => imp_congr (sees s') (imp_congr (carries_act a) (on s'))
  · exact congrArg₂ numberWith (by rw [act_act,add_comm]) (funext fun j => propext <|
      move.exists_congr fun s => and_congr (on s) (carries_act a))

variable {T A u} {δ : Δ} {z : N.Wire × G → ℕ} {s : T.Place u} {x : (N.Wire × G) × ℕ}

theorem encode_eq_one : T.encode A u δ z s.1 s.2 = 1 ↔ ∃ x,T.Carries A u δ s x ∧ (z x.1).testBit x.2 :=
  by simp [encode]

theorem Carries.encoded (carries : T.Carries A u δ s x) : T.encode A u δ z s.1 s.2 = 1 ↔ (z x.1).testBit x.2 :=
  encode_eq_one.trans ⟨fun ⟨_,other,on⟩ => other.unique carries ▸ on,fun on => ⟨x,carries,on⟩⟩

theorem agrees_encode (v : N.Node × G) : T.Agrees A u δ v (T.view u (T.encode A u δ z) v) := fun _ on =>
  (encode_eq_one.1 on.2).imp fun _ ⟨carries,one⟩ => ⟨carries,fun _ sees copy => ⟨sees,copy.encoded.2 one⟩⟩

theorem Uncongested.decode_encode (h : T.Uncongested A δ) (u0 : 0 < u) (hz : z ∈ N.assignments A δ) (w : N.Wire × G)
    (side : Bool) :
    T.decode A u δ (T.view u (T.encode A u δ z) (N.node (w.1,side),w.2 - N.offset (w.1,side))) w = z w := by
  refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 (testBit_numberWith.trans ⟨?_,fun on => ?_⟩)
  · exact fun ⟨_,s,on,carries⟩ => carries.encoded.1 on.2
  · have active : i < N.load w.1 (A.act w.2 δ) := (Nat.pow_lt_pow_iff_right one_lt_two).1 <|
      (Nat.ge_two_pow_of_testBit on).trans_lt (mem_range.1 (Fintype.mem_piFinset.1 hz w))
    obtain ⟨s,carries,sees⟩ := h.seen_at_end (x := (w,i)) u0 active side
    exact ⟨active,s,⟨sees,carries.encoded.2 on⟩,carries⟩

theorem Uncongested.encode_decode (h : T.Uncongested A δ) (u0 : 0 < u) {Z : T.Wire u × G → Fin u → F2}
    (agree : ∀ v,T.Agrees A u δ v (T.view u Z v)) : T.encode A u δ (T.decode A u δ fun s => Z s.1 s.2 = 1) = Z := by
  funext w i
  have same : ∀ a b : F2,(a = 1 ↔ b = 1) → a = b := by decide
  refine same _ _ ((encode_eq_one (s := (w,i))).trans ⟨?_,fun on => ?_⟩)
  ·
    rintro ⟨x,carries,on⟩
    obtain ⟨-,s,on,copy⟩ := testBit_numberWith.1 on
    refine h.connected (on := fun s => Z s.1 s.2 = 1) u0 ?_ copy carries on
    intro v s s' sees sees' carries carries' on
    obtain ⟨y,hy,others⟩ := agree v s ⟨sees,on⟩
    exact (others s' sees' (carries.unique hy ▸ carries')).2
  ·
    obtain ⟨x,carries,-⟩ := agree (_,w.2 - T.offset (w.1.1,false)) (w,i) ⟨⟨false,rfl,sub_add_cancel _ _⟩,on⟩
    exact ⟨x,carries,testBit_numberWith.2 ⟨((T.mem_cargo A).1 carries.mem).1,(w,i),on,carries⟩⟩

theorem Uncongested.contraction_eq (h : T.Uncongested A δ) (u0 : 0 < u) :
    N.contraction A δ = (T.network A u).contraction A δ := by
  rw [(T.network A u).contraction_static A (Fin u) fun _ _ => (Fintype.card_fin u).symm,
    sum_congr rfl fun Z _ => prod_congr rfl fun a _ => prod_congr rfl fun v _ => T.tensor_eq A u δ Z v a]
  simp only [prod_mul_distrib,prod_ind]
  refine sum_of_injOn (T.encode A u δ) ?injective (fun _ _ => mem_univ _) ?others_vanish ?same_terms
  case injective =>
    intro z hz z' hz' same
    funext w
    rw [← h.decode_encode u0 hz w false,same,h.decode_encode u0 hz']
  case others_vanish =>
    refine fun Z _ other => mul_eq_zero_of_left (ind_neg fun agree => other ?_) _
    exact ⟨T.decode A u δ fun s => Z s.1 s.2 = 1,Fintype.mem_piFinset.2 fun w => mem_range.2 (Nat.ofBits_lt_two_pow _),
      h.encode_decode u0 fun v => agree v.2 v.1⟩
  case same_terms =>
    intro z hz
    rw [ind_pos fun a v => agrees_encode (v,a),one_mul]
    refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => N.tensor_local _ _ _ _ fun i here => ?_
    simpa only [add_sub_cancel_right,Prod.mk.eta,here] using (h.decode_encode u0 hz (i.1,a + N.offset i) i.2).symm

theorem card_ends (v : N.Node) :
    ((T.network A u).ends v).card = ∑ l,∑ side,if T.node (l,side) = v then T.capacity l / u + 1 else 0 := by
  rw [Network.ends,card_filter,Fintype.sum_prod_type,Fintype.sum_sigma]
  refine sum_congr rfl fun l _ => sum_comm.trans (sum_congr rfl fun side _ => ?_)
  by_cases here : T.node (l,side) = v <;> simp [here]

theorem tensor_congr {δ' : Δ} {v : N.Node} (tensor : N.tensor v δ = N.tensor v δ')
    (carries : ∀ {s x},T.Sees u (v,0) s → (T.Carries A u δ s x ↔ T.Carries A u δ' s x))
    (loads : ∀ i ∈ N.ends v,N.load i.1 (A.act (N.offset i) δ) = N.load i.1 (A.act (N.offset i) δ')) :
    (T.network A u).tensor v δ = (T.network A u).tensor v δ' := by
  funext z
  have sees {s} (on : T.ones u v z s) : T.Sees u (v,0) s := on.imp fun _ h => ⟨h.1,(zero_add _).trans h.2.1⟩
  have check : T.Agrees A u δ (v,0) (T.ones u v z) ↔ T.Agrees A u δ' (v,0) (T.ones u v z) :=
    forall₂_congr fun s on => exists_congr fun x => and_congr (carries (sees on)) <|
      forall₂_congr fun s' sees => imp_congr (carries sees) Iff.rfl
  refine congrArg₂ (·*·) (ind_congr check) ?_
  rw [tensor]
  exact N.tensor_local _ _ _ _ fun i here => congrArg₂ numberWith (loads i (Network.mem_ends.2 here))
    (funext fun j => propext (exists_congr fun s => and_congr_right fun on => carries (sees on)))

theorem network_tame {l r c : ℕ} (tame : N.Tame l r c) (degree : (T.network A u).DegreeAtMost c)
    (parts : ∀ e,Reads c (T.part e)) (users : ∀ l,(T.users l).card ≤ c) (thin : u ≤ l) (r0 : 0 < r) :
    (T.network A u).Tame l r (c + (c*(c*(c + c)) + c*c) + 1) where
  degree := degree.mono (by omega)
  load_le _ _ := thin.trans (Nat.le_mul_of_pos_left _ (by omega))
  load_reads _ := .const _
  height v δ z := ((HasHeight.ind (h := 0) _).mul (tame.height _ _ _)).mono (by rw [Nat.zero_add]; gcongr; omega)
  tensor_reads v := by
    have link (i : T.Wire u × Bool) := ((cargo_reads (A := A) tame.load_reads parts (i.1.1,0)).mono
      (Nat.mul_le_mul_right _ (users _))).comp (A.wiring (T.offset (i.1.1,i.2)))
    have cargo : Reads (c*(c*(c + c))) fun δ (s : {s // T.Sees u (v,0) s}) => T.Carries A u δ s.1 := by
      refine (Reads.of_family ((T.network A u).ends v) link fun δ δ' same => ?_).mono
        (Nat.mul_le_mul_right _ (degree v))
      funext ⟨s,side,here,site⟩ x
      have := same (s.1.1,side) (Network.mem_ends.2 here)
      rw [zero_add] at site
      simp only [site] at this
      simp only [Carries,this]
    have loads : Reads (c*c) fun δ (i : N.ends v) => N.load i.1.1 (A.act (N.offset i) δ) :=
      (Reads.of_family (N.ends v) (fun i => (tame.load_reads i.1).comp (A.wiring (N.offset i))) fun δ δ' same =>
        funext fun i => same i.1 i.2).mono (Nat.mul_le_mul_right _ (tame.degree v))
    refine (((tame.tensor_reads v).pair (cargo.pair loads)).mono ?_).determines fun δ δ' same => ?_
    · linarith [Nat.le_mul_of_pos_right (c*(c*(c + c)) + c*c) r0]
    · simp only [Prod.mk.injEq] at same
      exact tensor_congr same.1 (fun sees => iff_of_eq (congrFun (congrFun same.2.1 ⟨_,sees⟩) _))
        fun i here => congrFun same.2.2 ⟨i,here⟩

end Detours
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Function Walks

def deal {α : Type} [Nonempty α] (S : Finset α) (i : ℕ) : α :=
  if h : 0 < S.card then S.equivFin.symm ⟨i % S.card,Nat.mod_lt i h⟩ else Classical.arbitrary α

theorem deal_mem {α : Type} [Nonempty α] {S : Finset α} (h : 0 < S.card) (i : ℕ) : deal S i ∈ S := by
  rw [deal,dif_pos h]; exact coe_mem _

theorem card_dealt {α : Type} [Nonempty α] [DecidableEq α] {S : Finset α} (h : 0 < S.card) (n : ℕ) (x : α) :
    ((range n).filter (deal S · = x)).card ≤ n / S.card + 1 := by
  refine (card_le_card_of_injOn (· / S.card) (fun i hi => mem_range.2 (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_range.1 (mem_filter.1 hi).1).le))) fun i hi j hj round => ?_).trans (card_range _).le
  have same := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
  simp only [deal,dif_pos h] at same
  exact Nat.ext_div_mod round (congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext same)))

theorem sum_comp_le_of_injOn {α β : Type} [Fintype β] {S : Finset α} (φ : α → β) (g : β → ℕ)
    (injective : Set.InjOn φ S) : ∑ x ∈ S,g (φ x) ≤ ∑ y,g y := by
  classical
  rw [← sum_image injective]
  exact sum_le_sum_of_subset (subset_univ _)

namespace Network.Ports
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ} {D R : ℕ} [NeZero D]
  [NeZero R] (P : N.Ports (Fin D)) (A : Translations G Δ)

abbrev LinkKind (R : ℕ) : Type := Option (Fin R × Bool)

abbrev WalkLink (U : Type) (D R : ℕ) : Type := LinkKind R × State U (Fin D) R

def span : LinkKind R → List (Fin R)
  | none => List.finRange R
  | some (t,false) => (before t).reverse
  | some (t,true) => after t

def linkAt (kind : LinkKind R) (x : State (N.Node × G) (Fin D) R) : WalkLink N.Node D R × G :=
  ((kind,x.1.1,x.2),x.1.2)

theorem linkAt_inj {kind kind' : LinkKind R} {x x' : State (N.Node × G) (Fin D) R} :
    linkAt kind x = linkAt kind' x' ↔ kind = kind' ∧ x = x' := by
  simp only [linkAt,Prod.ext_iff]
  tauto

def linkEnd (i : WalkLink N.Node D R × Bool) : N.Node × G :=
  (walk P.rot (if i.2 then span i.1.1 else []) ((i.1.2.1,0),i.1.2.2)).1

theorem touches_linkAt (kind : LinkKind R) (x) (side : Bool) :
    Touches (fun i => (P.linkEnd i).1) (fun i => -(P.linkEnd i).2) (linkAt kind x)
      (walk P.rot (if side then span kind else []) x).1 := by
  have shifted := P.walk_shift x.1.2 (if side then span kind else []) (x.1.1,0) x.2
  simp only [zero_add,Prod.mk.eta] at shifted
  rw [shifted]
  exact ⟨side,rfl,by simp only [linkAt,linkEnd]; abel⟩

abbrev detours (R M : ℕ) [NeZero R] : Detours N where
  Link := WalkLink N.Node D R
  Part := Fin R × (Fin R → Fin D)
  node i := (P.linkEnd i).1
  offset i := -(P.linkEnd i).2
  capacity l := (l.1.elim (4*R) fun _ => 1)*(2*M + R*D^R*D) / (R*D^R)
  path w p hop := hop.elim (linkAt none (start P.rot (P.socket (w,false)) p.1 p.2))
    fun side => linkAt (some (p.1,side)) ((P.socket (w,side)).1,p.2)
  path_shift e a b p hop := by
    cases hop
    · simp only [Option.elim,start_shift]; rfl
    · simp only [Option.elim,← socket_shift]; rfl
  path_ends w p side := P.touches_linkAt _ _ false
  path_middle w p
    | none => ⟨_,P.touches_linkAt _ _ false,P.touches_linkAt _ _ false⟩
    | some false => ⟨_,P.touches_linkAt _ _ true,
        (walk_update P.rot 0 (notMem_before p.1) (P.socket (w,false)).1 p.2 _).1 ▸ P.touches_linkAt none _ false⟩
    | some true => ⟨_,P.touches_linkAt _ _ true,by
        simpa only [ite_true,span,finish_eq P.rot_rot,rot_socket,Bool.not_false,Option.elim] using
          P.touches_linkAt none (start P.rot (P.socket (w,false)) p.1 p.2) true⟩
  part e δ := deal (good P.rot (P.loadAt A δ) R M (P.socket ((e,0),false)))

variable {M : ℕ}

theorem part_reads {c : ℕ} (reads : ∀ e,Reads c (N.load e)) (e : N.Wire) :
    Reads (R*D^R*(R*c)) ((P.detours A R M).part e) :=
  (Reads.of_family univ (fun p : Fin R × (Fin R → Fin D) =>
    P.walkLoad_reads A reads (List.finRange R) (start P.rot (P.socket ((e,0),false)) p.1 p.2))
    fun _ _ same => congrArg deal (filter_congr fun p hp => by rw [same p hp])).mono (by simp)

theorem uses_middle {y} {x : State (N.Node × G) (Fin D) R} (h : y ∈ (P.detours A R M).users (linkAt none x)) :
    start P.rot (P.socket (y.1,false)) y.2.1 y.2.2 = x := by
  obtain ⟨_ | side,same⟩ := (mem_filter.1 h).2
  exacts [(linkAt_inj.1 same).2,nomatch (linkAt_inj.1 same).1]

theorem sum_users_end (t : Fin R) (side : Bool) (x) (g : (N.Node × G) × Fin D → ℕ) :
    ∑ y ∈ (P.detours A R M).users (linkAt (some (t,side)) x),g (P.socket (y.1,side)) ≤ ∑ p,g (x.1,p) := by
  have uses {y} (h : y ∈ (P.detours A R M).users (linkAt (some (t,side)) x)) :
      (P.socket (y.1,side)).1 = x.1 ∧ y.2 = (t,x.2) := by
    obtain ⟨_ | side,same⟩ := (mem_filter.1 h).2 <;> obtain ⟨⟨⟩,rfl⟩ := linkAt_inj.1 same
    exact ⟨rfl,rfl⟩

  refine le_trans (sum_le_sum fun y h => by rw [← (uses h).1])
    (sum_comp_le_of_injOn (fun y => (P.socket (y.1,side)).2) _ fun y h y' h' port => ?_)
  have wire := P.socket_injective (Prod.ext ((uses h).1.trans (uses h').1.symm) port)
  exact Prod.ext (Prod.mk.inj wire).1 ((uses h).2.trans (uses h').2.symm)

theorem sum_users_middle (x) (g : (N.Node × G) × Fin D → ℕ) :
    ∑ y ∈ (P.detours A R M).users (linkAt none x),g (P.socket (y.1,false)) ≤
      D*∑ t,g ((walk P.rot (before t) x).1,(walk P.rot (before t) x).2 t) := by
  have uses {y} (h : y ∈ (P.detours A R M).users (linkAt none x)) :
      walk P.rot (before y.2.1) x = ((P.socket (y.1,false)).1,update y.2.2 y.2.1 (P.socket (y.1,false)).2) := by
    rw [← P.uses_middle A h,walk_start P.rot_rot]

  have determined := sum_comp_le_of_injOn (S := (P.detours A R M).users (linkAt none x))
    (fun y : _ × Fin R × (Fin R → Fin D) => (y.2.2 y.2.1,y.2.1))
    fun q => g ((walk P.rot (before q.2) x).1,(walk P.rot (before q.2) x).2 q.2)
  refine le_trans (sum_le_sum fun y h => by simp [uses h]) ((determined ?_).trans (by simp [Fintype.sum_prod_type]))
  rintro ⟨w,t,η⟩ h ⟨w',t',η'⟩ h' same
  obtain ⟨letter,rfl⟩ : η t = η' t' ∧ t = t' := Prod.mk.inj same
  have first := uses h
  have second := uses h'
  dsimp only at first second
  obtain ⟨node,string⟩ := Prod.mk.inj (first.symm.trans second)
  have sockets : P.socket (w,false) = P.socket (w',false) := Prod.ext node (by simpa using congrFun string t)
  have strings := congrArg₂ (fun (f : Fin R → Fin D) p => update f t p) string letter
  simp only [update_idem,update_eq_self] at strings
  rw [strings,(Prod.mk.inj (P.socket_injective sockets)).1]

theorem card_users (l) : ((P.detours A R M).users l).card ≤ D*R := by
  rw [card_eq_sum_ones]
  obtain ⟨⟨_ | ⟨t,side⟩,v,η⟩,a⟩ := l
  · exact (P.sum_users_middle A ((v,a),η) fun _ => 1).trans (by simp)
  · exact (P.sum_users_end A t side ((v,a),η) fun _ => 1).trans
      (le_trans (by simp) (Nat.le_mul_of_pos_right D (NeZero.pos R)))

theorem sum_linkEnd (kind : LinkKind R) (side : Bool) (v : N.Node) (n : ℕ) :
    ∑ x : State N.Node (Fin D) R,(if (P.linkEnd ((kind,x),side)).1 = v then n else 0) = D^R*n := by

  let onBase (ts : List (Fin R)) (x : State N.Node (Fin D) R) := (fun y => (y.1.1,y.2)) (walk P.rot ts ((x.1,0),x.2))
  have undone (ts) : LeftInverse (onBase ts.reverse) (onBase ts) := fun x => by
    have back (y : State (N.Node × G) (Fin D) R) := P.walk_shift (-y.1.2) ts.reverse y.1 y.2
    specialize back (walk P.rot ts ((x.1,0),x.2))
    simp only [add_neg_cancel,Prod.mk.eta,walk_reverse P.rot_rot] at back
    simp only [onBase,back]
  have permutes := (undone (if side then span kind else [])).injective.bijective_of_finite
  refine (permutes.sum_comp fun x => if x.1 = v then n else 0).trans ?_
  rw [Fintype.sum_prod_type,sum_comm]
  simp

theorem detours_degree {u : ℕ} (u0 : 0 < u) (v : N.Node) :
    u*(((P.detours A R M).network A u).ends v).card ≤ 24*M + 18*(R*D^R*D)*u := by
  rw [Detours.card_ends,sum_comm]
  conv_lhs => enter [2,2,side]; rw [Fintype.sum_prod_type]
  simp only [sum_linkEnd,Fintype.sum_option,Option.elim,sum_const,card_univ,smul_eq_mul]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have rounded (bits : ℕ) : R*D^R*(u*(bits / (R*D^R) / u)) ≤ bits :=
    (Nat.mul_le_mul_left _ (Nat.mul_div_le _ u)).trans (Nat.mul_div_le _ _)
  have middle := rounded (4*R*(2*M + R*D^R*D))
  have outer := rounded (1*(2*M + R*D^R*D))
  generalize 4*R*(2*M + R*D^R*D) / (R*D^R) / u = inMiddle at middle
  generalize 1*(2*M + R*D^R*D) / (R*D^R) / u = inOuter at outer
  replace middle : D^R*(u*inMiddle) ≤ 4*(2*M + R*D^R*D) :=
    Nat.le_of_mul_le_mul_left (by linarith) (NeZero.pos R)
  linarith [Nat.le_mul_of_pos_right (R*D^R*D) u0,Nat.le_mul_of_pos_right (R*D^R*u) (NeZero.pos D),
    Nat.le_mul_of_pos_right (D^R*u) (NeZero.pos R)]

end Network.Ports
end Superlinear
end

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations Function Walks
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ} {D R M : ℕ} [NeZero D]
  [NeZero R]

namespace Ports
variable (P : N.Ports (Fin D)) (A : Translations G Δ) {δ : Δ}

abbrev goodParts (R M : ℕ) (δ : Δ) (w : N.Wire × G) : Finset (Fin R × (Fin R → Fin D)) :=
  good P.rot (P.loadAt A δ) R M (P.socket (w,false))

theorem bitsOfPart_eq (y) : (P.detours A R M).bitsOfPart A δ y =
    (range (N.load y.1.1 (A.act y.1.2 δ))).filter (deal (P.goodParts A R M δ y.1) · = y.2) := by
  simp only [Detours.bitsOfPart,goodParts,good_shift]

variable (light : ∀ a u,N.nodeLoad A u (A.act a δ) ≤ M) (thin : ∀ e δ,D*N.load e δ ≤ R*M)
include light thin

theorem many_goodParts (w : N.Wire × G) : R*D^R ≤ 2*(P.goodParts A R M δ w).card := by
  simpa only [Fintype.card_fin] using many_good (fun v => (P.sum_loadAt A δ v).trans_le (light _ _)) P.rot_rot
    (P.loadAt_rot A δ) (R := R) (h := P.socket (w,false)) (by simpa using thin _ _)

theorem goodParts_pos (w : N.Wire × G) : 0 < (P.goodParts A R M δ w).card :=
  Nat.pos_of_mul_pos_left <|
    (Nat.mul_pos (NeZero.pos R) (Nat.pow_pos (NeZero.pos D))).trans_le (P.many_goodParts A light thin w)

theorem card_bitsOfPart (y) (side : Bool) :
    R*D^R*((P.detours A R M).bitsOfPart A δ y).card ≤ 2*P.loadAt A δ (P.socket (y.1,side)) + R*D^R := by
  rw [bitsOfPart_eq,loadAt_socket]
  refine (Nat.mul_le_mul_left _ (card_dealt (P.goodParts_pos A light thin y.1) _ _)).trans ?_
  rw [Nat.mul_succ]
  refine Nat.add_le_add_right ((Nat.mul_le_mul_right _ (P.many_goodParts A light thin y.1)).trans ?_) _
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)

theorem load_middle (x : State (N.Node × G) (Fin D) R) :
    ∑ y ∈ (P.detours A R M).users (linkAt none x),R*D^R*((P.detours A R M).bitsOfPart A δ y).card ≤
      4*R*(2*M + R*D^R*D) := by
  by_cases isGood : D*walkLoad P.rot (P.loadAt A δ) (List.finRange R) x ≤ 4*(R*M)
  · refine (sum_le_sum fun y _ => P.card_bitsOfPart A light thin y false).trans
      ((P.sum_users_middle A x fun h => 2*P.loadAt A δ h + R*D^R).trans ?_)
    simp only [sum_add_distrib,sum_const,← mul_sum,← walkLoad_eq_sum,card_univ,Fintype.card_fin,smul_eq_mul]
    linarith [Nat.zero_le (D*(R*(R*D^R)))]
  ·
    refine (sum_eq_zero fun y uses => mul_eq_zero_of_right _ ?_).trans_le (Nat.zero_le _)
    rw [bitsOfPart_eq,card_eq_zero,filter_eq_empty_iff]
    intro i _ dealt
    have := (mem_filter.1 (deal_mem (P.goodParts_pos A light thin y.1) i)).2
    exact isGood (by rwa [dealt,P.uses_middle A uses,Fintype.card_fin] at this)

theorem load_outer (t : Fin R) (side : Bool) (x : State (N.Node × G) (Fin D) R) :
    ∑ y ∈ (P.detours A R M).users (linkAt (some (t,side)) x),R*D^R*((P.detours A R M).bitsOfPart A δ y).card ≤
      1*(2*M + R*D^R*D) := by
  refine (sum_le_sum fun y _ => P.card_bitsOfPart A light thin y side).trans
    ((P.sum_users_end A t side x fun h => 2*P.loadAt A δ h + R*D^R).trans ?_)
  simp only [sum_add_distrib,sum_const,← mul_sum,card_univ,Fintype.card_fin,smul_eq_mul,sum_loadAt]
  linarith [light x.1.2 x.1.1]

theorem uncongested : (P.detours A R M).Uncongested A δ := by
  refine fun l => (Nat.le_div_iff_mul_le (Nat.mul_pos (NeZero.pos R) (Nat.pow_pos (NeZero.pos D)))).2 ?_
  rw [Nat.mul_comm _ (R*D^R),mul_sum]
  obtain ⟨⟨_ | ⟨t,side⟩,v,η⟩,a⟩ := l
  exacts [P.load_middle A light thin ((v,a),η),P.load_outer A light thin t side ((v,a),η)]

end Ports

theorem balance_wires {B : ℕ} (large : 36*(R*D^R*D) ≤ B) (c : ℕ) :
    ∃ c',∀ {k l r M u : ℕ} {Δ : Type} [Bits Δ] (A : Translations (Word k) Δ) (N : Network (Word k) Δ),
      N.Tame l r c → 0 < r → N.DegreeAtMost D → (∀ e δ,D*N.load e δ ≤ R*M) → 0 < u → u ≤ l → 48*M ≤ B*u →
      ∃ N' : Network (Word k) Δ,Fintype.card N'.Node = Fintype.card N.Node ∧ N'.DegreeAtMost B ∧ N'.IsStatic u ∧
        N'.Tame l r c' ∧ ∀ δ,(∀ a v,N.nodeLoad A v (A.act a δ) ≤ M) → N.contraction A δ = N'.contraction A δ := by
  obtain ⟨c₁,bounds⟩ : ∃ c₁,c + B + R*D^R*(R*c) + D*R ≤ c₁ := ⟨_,le_rfl⟩
  refine ⟨c₁ + (c₁*(c₁*(c₁ + c₁)) + c₁*c₁) + 1,?_⟩
  intro k l r M u Δ _ A N tame r0 degree thin u0 thinner room
  obtain ⟨P⟩ := DegreeAtMost.nonempty_ports (N := N) (Fin D) (by rwa [Fintype.card_fin])

  have degree' : ((P.detours A R M).network A u).DegreeAtMost B := fun v => by
    have count := P.detours_degree A (R := R) (M := M) u0 v
    generalize Finset.card _ = ends at count ⊢
    exact Nat.le_of_mul_le_mul_left (by linarith only [count,room,Nat.mul_le_mul_right u large]) u0
  have tame' := Detours.network_tame (c := c₁) (tame.mono (by omega)) (degree'.mono (by omega))
    (fun e => (P.part_reads A tame.load_reads e).mono (by omega)) (fun l => (P.card_users A l).trans (by omega))
    thinner r0
  exact ⟨(P.detours A R M).network A u,rfl,degree',fun _ _ => rfl,tame',
    fun δ light => (P.uncongested A light thin).contraction_eq u0⟩

end Superlinear.Network
end

noncomputable section
namespace Superlinear

theorem few_links (j d : ℕ) :
    36*(2^j*(2^j*2^d)^2^j*(2^j*2^d)) ≤ 2^(2^(j + j + 4)*(d + 1)) := by
  refine (Nat.mul_le_mul_right _ (by omega : 36 ≤ 2^6)).trans ?_
  simp only [← pow_add,← pow_mul]
  refine two_pow_le ?_
  have small := Nat.lt_two_pow_self (n := j)
  simp only [pow_add]
  generalize 2^j = R at small
  have square := Nat.le_mul_self R
  nlinarith [Nat.mul_le_mul_right R small,Nat.mul_le_mul_right d square,Nat.le_mul_of_pos_left d (by omega : 0 < R)]

theorem loads_can_be_balanced : LoadsCanBeBalanced := by

  obtain ⟨c₀,walks,room⟩ : ∃ c₀,26 ≤ c₀ ∧ 48*(4*sparsity) ≤ 2^c₀ := ⟨43,by omega,by decide⟩
  refine ⟨c₀,fun i d v c long => ?_⟩
  obtain ⟨c₁,g₁,nodes⟩ := balance_nodes i c
  have links := (few_links (13*i) d).trans <| two_pow_le <|
    (Nat.mul_le_mul_right _ (two_pow_le (by linarith only [Nat.mul_le_mul_right (i + 1) walks]))).trans long
  have : NeZero (2^(13*i)) := ⟨by positivity⟩
  have : NeZero (2^(13*i)*2^d) := ⟨by positivity⟩
  generalize 2^(13*i) = R at *
  obtain ⟨c₂,wires⟩ := Network.balance_wires links c₁
  refine ⟨c₂ + g₁,fun f k n y u g u0 thinner bits many affords easy => ?_⟩

  have even : f.EvenAreEasy k ((i + 1)*n) (R*2^d) y (4*sparsity*(2^d*y)) c₁ g := by
    intro Δ _ A N few degree loads tame
    have thin (e δ) : R*2^d*N.load e δ ≤ R*(4*sparsity*(2^d*y)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left R <|
        (Nat.mul_le_mul_left _ (loads e δ)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) sparsity_pos))
    obtain ⟨N',sameNodes,degree',static,tame',value⟩ := wires A N tame f.r_pos degree thin u0 thinner
      (by linarith only [bits,Nat.mul_le_mul_right (2^d*y) room])
    exact (easy Δ A N' (sameNodes.trans_le few) degree' static (tame'.mono (by omega))).weaken le_rfl
      fun δ light => ⟨trivial,value δ light⟩

  exact (nodes many affords even).mono le_rfl le_rfl (by omega)

end Superlinear
end

-- 平移检验保证不同端口上的副本一致，由此恢复度数上界。
noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {v S : ℕ}

theorem translations_eq_ind (x) : translations v S x = (ind (∀ ι f,x.2.2 ι (f + x.1) = x.2.1 ι f)) := by
  simp only [translations,← ind_eq_ite]

abbrev TranslationTests (G U : Type) (v : ℕ) : Type := G → Word v × (U → Word v → F2) × (U → Word v → F2)

def AllTranslated {G U : Type} (D : TranslationTests G U v) : Prop :=
  ∀ a u f,(D a).2.2 u (f + (D a).1) = (D a).2.1 u f

set_option synthInstance.maxSize 4096 in
theorem exists_translation_calls (G : Type) [AddCommGroup G] [Fintype G] {U J : Type} [Fintype U] [Fintype J]
    (room : Fintype.card U ≤ Fintype.card J*S) :
    ∃ calls : TranslationTests G U v → G → J → Word v × (Fin S → Word v → F2) × (Fin S → Word v → F2),
      HasCirc calls 0 ∧ (∀ a D,calls ((arrays G _).act a D) = (arrays G _).act a (calls D)) ∧
      ∀ D,(ind (AllTranslated D)) = ∏ a,∏ j,translations v S (calls D a j) := by
  classical
  obtain ⟨slot⟩ : Nonempty (U ↪ J × Fin S) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let fill (x : U → Word v → F2) (j : J) (ι : Fin S) : Word v → F2 :=
    if h : ∃ u,slot u = (j,ι) then x h.choose else 0
  have filled (x : U → Word v → F2) (u : U) : fill x (slot u).1 (slot u).2 = x u :=
    have found : ∃ u',slot u' = ((slot u).1,(slot u).2) := ⟨u,rfl⟩
    (dif_pos found).trans (congrArg x (slot.injective found.choose_spec))
  refine ⟨fun D a j => ((D a).1,fill (D a).2.1 j,fill (D a).2.2 j),by unfold fill; (refine HasCirc.mono (HasCirc.pi_const fun i => (HasCirc.pi_const fun i_1 => (HasCirc.prodMk ((Circ.fst ((Circ.entry Circ.id i)))) ((HasCirc.prodMk ((HasCirc.pi_const fun i_2 => (Circ.fixed_dite (fun h => (Circ.entry ((Circ.fst ((Circ.snd ((Circ.entry Circ.id i)))))) (Exists.choose h))) fun h => (Circ.const 0)))) ((HasCirc.pi_const fun i_2 => (Circ.fixed_dite (fun h => (Circ.entry ((Circ.snd ((Circ.snd ((Circ.entry Circ.id i)))))) (Exists.choose h))) fun h => (Circ.const 0))))))))) ?_; ((try simp only [Fintype.card_fin,Nat.add_zero,Nat.mul_zero,Nat.max_self]) <;> try omega)),fun _ _ => rfl,
    fun D => ?_⟩
  simp only [translations_eq_ind,prod_ind]
  refine ind_congr ⟨fun all a j ι f => ?_,fun all a u f => by simpa only [filled] using all a (slot u).1 (slot u).2 f⟩
  simp only [fill]
  split_ifs
  exacts [all _ _ _,rfl]

def TestsTranslations (v κ : ℕ) : Prop :=
  ∃ c,∀ (G U : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype U] (n : ℕ),
    Fintype.card U ≤ n → 2^c*Fintype.card G ≤ n →
    ∃ Φ : TranslationTests G U v → ℝ,IsArraySum (arrays _ _) Φ (κ*(n*2^v)) ∧
      ∀ D,|Φ D - (ind (AllTranslated D))| ≤ 1 / 2^(n*2^v*Fintype.card G)

set_option synthInstance.maxSize 4096 in
theorem HasOverheadInBulk.testsTranslations {κ : ℕ} (cheap : HasOverheadInBulk (translations v S) (S*2^v) κ)
    (S0 : 0 < S) : TestsTranslations v (2*κ) := by
  obtain ⟨c,cheap⟩ := cheap
  refine ⟨c + S,fun G U _ _ _ _ n few many => ?_⟩
  replace many : 2^c*Fintype.card G*S ≤ n := by
    rw [pow_add,Nat.mul_right_comm] at many
    exact (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans many
  obtain ⟨batches,enough,tight⟩ : ∃ batches,n ≤ batches*S ∧ batches*S ≤ 2*n := by
    have : S ≤ n := (Nat.le_mul_of_pos_left S (Nat.mul_pos (Nat.two_pow_pos c) Fintype.card_pos)).trans many
    exact ⟨n / S + 1,by linarith [Nat.lt_mul_div_succ n S0],by linarith [Nat.mul_div_le n S]⟩
  obtain ⟨calls,wiring,commutes,product⟩ :=
    exists_translation_calls (v := v) (S := S) G (J := Fin batches) (by simpa using few.trans enough)
  obtain ⟨Ψ,isSum,close⟩ :=
    cheap G (Fin batches) batches (by simp) (Nat.le_of_mul_le_mul_right (many.trans enough) S0)
  refine ⟨fun D => Ψ (calls D),(isSum.comp wiring commutes).mono ?_,fun D => ?_⟩
  · linarith [Nat.mul_le_mul_left (κ*2^v) tight]
  · rw [product]
    exact (close (calls D)).trans (smaller_error (by linarith [Nat.mul_le_mul_left (2^v*Fintype.card G) enough]))

end Superlinear
end

noncomputable section
namespace Superlinear.Transposition
open Complexity Finset Translations
variable {G K B Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup B] [Fintype B] [DecidableEq B] [Bits Δ] {v : ℕ}
variable (N : Network G Δ) (φ : Word v × K ≃+ G) (port : N.Wire × Bool → Word v)

abbrev Bundle (v : ℕ) : Type := (N.Node × Word v) ⊕ N.Wire ⊕ Fin v

abbrev Contents (v : ℕ) (B K : Type) : Type := (Word v × B) × K → Bundle N v → F2

def atPort (Z : N.Wire × G → B → F2) (u : N.Node) (j : Word v) (a : G) (z : B) : F2 :=
  if h : ∃ i,N.node i = u ∧ port i = j then Z (h.choose.1,a + N.offset h.choose) z else 0

def intended (Z : N.Wire × G → B → F2) : Contents N v B K := fun p =>
  Sum.elim (fun copy => atPort N port Z copy.1 p.1.1 (φ (copy.2,p.2)) p.1.2) <|
    Sum.elim (fun wire => Z (wire,φ (p.1.1,p.2)) p.1.2) p.1.1

def onWires (Y : Contents N v B K) (e : N.Wire × G) (z : B) : F2 :=
  Y (((φ.symm e.2).1,z),(φ.symm e.2).2) (.inr (.inl e.1))

theorem onWires_intended (Z : N.Wire × G → B → F2) : onWires N φ (intended N φ port Z) = Z := by
  funext e z
  simp [onWires,intended]

def diagonals (Y : Contents N v B K) : TranslationTests ((Word v × B) × K) N.Node v := fun p =>
  (fun k => Y p (.inr (.inr k)),fun u f => Y ((f + p.1.1,p.1.2),p.2) (.inl (u,f)),
    fun u j => atPort N port (onWires N φ Y) u j (φ (j + p.1.1,p.2)) p.1.2)

set_option synthInstance.maxSize 4096 in
theorem diagonals_wiring : HasCirc (diagonals (B := B) N φ port) 0 := by
  unfold diagonals atPort onWires
  (refine HasCirc.mono (HasCirc.pi_const fun i => (HasCirc.prodMk ((HasCirc.pi_const fun i_1 => (Circ.entry ((Circ.entry Circ.id i)) (Sum.inr (Sum.inr i_1))))) ((HasCirc.prodMk ((HasCirc.pi_const fun i_1 => (HasCirc.pi_const fun i_2 => (Circ.entry ((Circ.entry Circ.id ((i_2 + Prod.fst (Prod.fst i),Prod.snd (Prod.fst i)),Prod.snd i))) (Sum.inl (i_1,i_2)))))) ((HasCirc.pi_const fun i_1 => (HasCirc.pi_const fun i_2 => (Circ.fixed_dite (fun h => (Circ.entry ((Circ.entry Circ.id ((Prod.fst ((AddEquiv.symm φ) (φ (i_2 + Prod.fst (Prod.fst i),Prod.snd i) + Network.offset N (Exists.choose h))),Prod.snd (Prod.fst i)),Prod.snd ((AddEquiv.symm φ) (φ (i_2 + Prod.fst (Prod.fst i),Prod.snd i) + Network.offset N (Exists.choose h)))))) (Sum.inr (Sum.inl (Prod.fst (Exists.choose h)))))) fun h => (Circ.const 0))))))))) ?_; ((try simp only [Superlinear.card_word,Fintype.card_fin,Fintype.card_prod,Nat.add_zero,Nat.mul_zero,Nat.max_self]) <;> try omega))

theorem diagonals_commute (q : (Word v × B) × K) (Y : Contents N v B K) :
    diagonals N φ port (fun p => Y (p + q)) = fun p => diagonals N φ port Y (p + q) := by
  obtain ⟨⟨g',z'⟩,b'⟩ := q
  funext ⟨⟨g,z⟩,b⟩
  simp only [diagonals,atPort,onWires,Prod.mk_add_mk,map_add,AddEquiv.symm_apply_apply,Prod.fst_add,
    Prod.snd_add,add_comm,add_left_comm,add_assoc]

theorem passes_iff (Y : Contents N v B K) :
    AllTranslated (diagonals N φ port Y) ∧ (∀ p k,Y p (.inr (.inr k)) = p.1.1 k) ↔ ∃ Z,intended N φ port Z = Y := by
  constructor
  · rintro ⟨translated,named⟩
    refine ⟨onWires N φ Y,funext fun ⟨⟨j,z⟩,b⟩ => funext ?_⟩
    rintro (⟨u,f⟩ | e | k)
    · have := translated ((f + j,z),b) u f
      simp only [diagonals,named] at this
      rwa [show (fun k => (f + j) k) = f + j from rfl,LinearBits.add_add_cancel_right,
        LinearBits.add_add_cancel_left] at this
    · simp [intended,onWires]
    · exact (named _ k).symm
  · rintro ⟨Z,rfl⟩
    refine ⟨fun p u f => ?_,fun _ _ => rfl⟩
    show atPort N port (onWires N φ _) u (f + p.1.1) (φ (f + p.1.1 + p.1.1,p.2)) p.1.2 = _
    rw [onWires_intended,LinearBits.add_add_cancel_right]
    rfl

variable (A : Translations G Δ)

def table : Bundle N v → Δ → (Word v × B → F2) → ℝ
  | .inl (u,f),δ,y => N.tensor u (A.act (φ (f,0)) δ) fun i => wireNumber fun z => y (port i,z)
  | .inr (.inl _),_,_ => 1
  | .inr (.inr k),_,y => (ind (∀ x,y x = x.1 k))

theorem table_reads {r : ℕ} (reads : ∀ u,Reads r (N.tensor u)) : ∀ j,Reads r (table (B := B) N φ port A j)
  | .inl (u,f) =>
    ((reads u).comp (A.wiring (φ (f,0)))).determines fun _ _ same => funext fun _ => congrFun same _
  | .inr (.inl _) | .inr (.inr _) => (Reads.const ()).determines fun _ _ _ => rfl

theorem table_values (values : ∀ u δ z,HasHeight 0 (N.tensor u δ z)) :
    ∀ j δ y,HasHeight 0 (table (B := B) N φ port A j δ y)
  | .inl _,_,_ => values _ _ _
  | .inr (.inl _),_,_ => .one
  | .inr (.inr _),_,_ => .ind _

def allTables (δ : Δ) (Y : Contents N v B K) : ℝ :=
  ∏ b,∏ j,table N φ port A j (A.act (φ (0,b)) δ) fun x => Y (x,b) j

def nodeTables (δ : Δ) (Y : Contents N v B K) : ℝ :=
  ∏ b,∏ j,table N φ port A (.inl j) (A.act (φ (0,b)) δ) fun x => Y (x,b) (.inl j)

theorem test_mul_allTables (δ : Δ) (Y : Contents N v B K) :
    (ind (AllTranslated (diagonals N φ port Y)))*allTables N φ port A δ Y =
      (ind (∃ Z,intended N φ port Z = Y))*nodeTables N φ port A δ Y := by
  have named : (∀ b k x,Y (x,b) (.inr (.inr k)) = x.1 k) ↔ ∀ p k,Y p (.inr (.inr k)) = p.1.1 k :=
    ⟨fun h p k => h p.2 k p.1,fun h b k x => h (x,b) k⟩
  rw [← passes_iff,ind_and,← named]
  simp only [allTables,nodeTables,Fintype.prod_sum_type,prod_mul_distrib,table,prod_const_one,prod_ind]
  ring

variable (distinct : ∀ i i',N.node i = N.node i' → port i = port i' → i = i')
include distinct

theorem nodeTables_intended (δ : Δ) (Z : N.Wire × G → B → F2) : nodeTables N φ port A δ (intended N φ port Z) =
    ∏ a,∏ u,N.tensor u (A.act a δ) fun i => wireNumber (Z (i.1,a + N.offset i)) := by
  symm
  rw [← φ.toEquiv.prod_comp,Fintype.prod_prod_type,prod_comm]
  refine prod_congr rfl fun b _ => ?_
  rw [Fintype.prod_prod_type,prod_comm]
  refine prod_congr rfl fun u _ => prod_congr rfl fun f _ => ?_
  simp only [table,act_act,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  refine N.tensor_local _ _ _ _ fun i here => congrArg wireNumber (funext fun z => ?_)
  have used : ∃ i',N.node i' = u ∧ port i' = port i := ⟨i,here,rfl⟩
  refine Eq.symm ((dif_pos used).trans ?_)
  rw [distinct _ i (used.choose_spec.1.trans here.symm) used.choose_spec.2]
  rfl

theorem contraction_eq (static : N.IsStatic (Fintype.card B)) (δ : Δ) : N.contraction A δ =
    ∑ Y : Contents N v B K,(ind (AllTranslated (diagonals N φ port Y)))*allTables N φ port A δ Y := by
  rw [N.contraction_static A B static,sum_congr rfl fun Y _ => test_mul_allTables N φ port A δ Y]
  refine Fintype.sum_of_injective (intended N φ port) (Function.LeftInverse.injective (onWires_intended N φ port)) _ _
    (fun Y other => mul_eq_zero_of_left (ind_neg other) _) fun Z => ?_
  rw [ind_pos ⟨Z,rfl⟩,one_mul,nodeTables_intended N φ port A distinct]

end Superlinear.Transposition
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

def signedDigit (j : ℕ) (t : ℝ) : ℝ := SignType.sign t*((binDigit ⌊|t|⌋₊ j).val : ℝ)

theorem hasHeight_signedDigit (j : ℕ) (t : ℝ) : HasHeight 0 (signedDigit j t) := by
  rw [HasHeight.zero_iff,signedDigit,F2.cast_val]
  cases SignType.sign t <;> split_ifs <;> simp

theorem sum_signedDigit {h b : ℕ} {t : ℝ} (height : HasHeight h t) (short : h < 2^b) :
    ∑ j : Word b,2^num j*signedDigit (num j) t = t := by
  obtain ⟨⟨z,rfl⟩,bound⟩ := height
  obtain ⟨n,absolute⟩ : ∃ n : ℕ,|(z : ℝ)| = n := ⟨z.natAbs,by simp⟩

  have small : n ≤ 2^h := by exact_mod_cast absolute ▸ bound
  have digits := congrArg (Nat.cast : ℕ → ℝ) (num_bin (small.trans_lt (Nat.pow_lt_pow_right one_lt_two short)))
  simp only [num,bin,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at digits
  rw [sum_num fun j => 2^j*signedDigit j z,← Fin.sum_univ_eq_sum_range]
  simp only [signedDigit,absolute,Nat.floor_natCast,mul_comm ((2 : ℝ)^_),mul_assoc]
  rw [← mul_sum,digits,← absolute,sign_mul_abs]

namespace Network
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] (N : Network G Δ)

abbrev digits (b : ℕ) : Network G (Δ × (G → N.Node → Word b)) where
  Node := N.Node
  Wire := N.Wire
  node := N.node
  offset := N.offset
  load e x := N.load e x.1
  tensor u x z := signedDigit (num (x.2 0 u)) (N.tensor u x.1 z)
  tensor_local u x z z' same := congrArg _ (N.tensor_local u x.1 z z' same)

theorem digits_reads {r b : ℕ} (reads : ∀ u,Reads r (N.tensor u)) (u : N.Node) :
    Reads (r + b) ((N.digits b).tensor u) := by
  have position := (Reads.all fun j : Word b => j).comp (φ := fun x : Δ × (G → N.Node → Word b) => x.2 0 u) (by (refine HasCirc.mono (Circ.entry ((Circ.entry ((Circ.snd Circ.id)) 0)) u) ?_; exact le_rfl))
  have both := ((reads u).comp (Circ.fst Circ.id)).pair position
  exact (both.map fun x z => signedDigit (num x.2) (x.1 z)).mono (by simp)

theorem contraction_digits (A : Translations G Δ) {h b : ℕ} (height : ∀ u δ z,HasHeight h (N.tensor u δ z))
    (short : h < 2^b) (δ : Δ) :
    N.contraction A δ =
      ∑ ζ : G → N.Node → Word b,2^(∑ a,∑ u,num (ζ a u))*(N.digits b).contraction (A.withArray _) (δ,ζ) := by
  have expand (t : G → N.Node → ℝ) (height : ∀ a u,HasHeight h (t a u)) : ∏ a,∏ u,t a u =
      ∑ ζ : G → N.Node → Word b,2^(∑ a,∑ u,num (ζ a u))*∏ a,∏ u,signedDigit (num (ζ a u)) (t a u) := by
    conv_lhs => enter [2,a,2,u]; rw [← sum_signedDigit (height a u) short]
    simp only [Fintype.prod_sum,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [contraction,sum_congr rfl fun z _ => expand _ fun _ _ => height _ _ _,sum_comm]
  refine sum_congr rfl fun ζ _ => ?_
  rw [← mul_sum]
  simp only [contraction,assignments,prod_act,arrays_act,zero_add]

theorem contraction_integer (A : Translations G Δ) {h : ℕ} (height : ∀ u δ z,HasHeight h (N.tensor u δ z)) (δ : Δ) :
    ∃ z : ℤ,N.contraction A δ = z :=
  (HasHeight.sum (fun _ _ => .prod fun _ _ => .prod fun _ _ => height _ _ _) Nat.lt_two_pow_self.le).1

end Network
end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations

theorem Network.easy_of_digits {t : Budget} {k n b height g : ℕ} {Δ : Type} [Bits Δ] {A : Translations (Word k) Δ}
    {N : Network (Word k) Δ} (few : Fintype.card N.Node ≤ n) (values : ∀ u δ z,HasHeight height (N.tensor u δ z))
    (short : height < 2^b) (affords : t.Affords k n) (counters : t.unit*2^b ≤ 2^t.w)
    (easy : Easy t (A.withArray _) g (fun _ => True) ((N.digits b).contraction (A.withArray _))) :
    Easy t A (g + 16*b + 60) (fun _ => True) (N.contraction A) := by
  have nodes : Fintype.card N.Node*2^k ≤ t.unit := (Nat.mul_le_mul_right _ few).trans affords.nodes
  have guesses := Nat.mul_le_mul_left b nodes

  have adder : HasCirc (fun x : Δ × (Word k → N.Node → Word b) => bin (2*t.w) (∑ u,num (x.2 0 u))) _ :=
    Circ.bin_sum_num (Circ.entry (Circ.snd Circ.id) 0)
  have fits (ζ : Word k → N.Node → Word b) : ∑ a,∑ u,num (ζ a u) < 2^(2*t.w) :=
    calc _ ≤ ∑ _a : Word k,∑ _u : N.Node,2^b := sum_le_sum fun _ _ => sum_le_sum fun _ _ => (num_lt _).le
      _ = Fintype.card N.Node*2^k*2^b := by simp only [sum_const,card_univ,card_word,smul_eq_mul]; ring
      _ ≤ 2^t.w := (Nat.mul_le_mul_right _ nodes).trans counters
      _ < _ := Nat.pow_lt_pow_right (by omega) (by have := t.w_pos; omega)

  have scaled := easy.mul_two_pow (g' := 15*b) affords.sites adder
    (by
      have := Nat.mul_le_mul_left b (Easy.counter_costs affords.sites).2.1
      rw [card_word] at this ⊢
      linarith)
    (fun x => fits fun a => ((A.withArray _).act a x).2 0)
    ((N.digits b).contraction_integer _ fun _ _ _ => hasHeight_signedDigit _ _)

  refine (scaled.sum (g' := b) (by (try simp only [Complexity.len_F2,Complexity.len_fun,Superlinear.card_word,Fintype.card_fin,Nat.mul_one]); linarith)).weaken (by omega) fun δ _ => ⟨fun _ => trivial,?_⟩
  simpa only [prod_act,arrays_act,zero_add] using N.contraction_digits A values short δ

end Superlinear
end

noncomputable section
namespace Superlinear
open Complexity Finset Translations Transposition
variable {v κ : ℕ}

theorem Transposition.card_bundle_le {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]
    {N : Network G Δ} {n : ℕ} (few : Fintype.card N.Node ≤ n) (n0 : 0 < n) (degree : N.DegreeAtMost (2^v)) :
    Fintype.card (Bundle N v) ≤ 3*(n*2^v) := by
  have nodes := Nat.mul_le_mul_right (2^v) few
  have wires := degree.card_wire
  have names : v ≤ n*2^v := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ n0)
  (try simp only [Superlinear.card_word,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum])
  omega

set_option synthInstance.maxSize 4096 in
theorem TestsTranslations.degree_reduction (cheap : TestsTranslations v κ) :
    ∃ c,∀ (k u n r : ℕ) (Δ : Type) [Bits Δ] (A : Translations (Word (k + v)) Δ) (N : Network (Word (k + v)) Δ),
      Fintype.card N.Node ≤ n → 2^(c + u + k) ≤ n → N.DegreeAtMost (2^v) → N.IsStatic (2^u) →
      (∀ x,Reads r (N.tensor x)) → (∀ x δ z,HasHeight 0 (N.tensor x δ z)) →
      ∃ F,IsBundledSum (A.restrict (remaining (joinSites k v))) (2^(v + u)) ((4*κ + 3)*(n*2^v)) r F ∧
        ∃ e ≤ (4*κ + 3)*(n*2^v)*2^(v + u + k),
          ∀ δ,|N.contraction A δ - F δ / 2^e| ≤ 1 / 2^(n*2^v*2^(v + u + k)) := by
  obtain ⟨c,cheap⟩ := cheap
  refine ⟨c + v,fun k u n r Δ _ A N few many degree static reads values => ?_⟩
  obtain ⟨port,distinct⟩ := Network.DegreeAtMost.nonempty_ports (N := N) (Word v) (by rwa [card_word])
  have positions : Fintype.card ((Word v × Word u) × Word k) = 2^(v + u + k) := by (try simp only [Superlinear.card_word,Fintype.card_prod]); ring
  have bundles := card_bundle_le few ((Nat.two_pow_pos _).trans_le many) degree

  obtain ⟨test,isSum,close⟩ := cheap ((Word v × Word u) × Word k) N.Node (4*n) (by omega) <| by
    have : 2^c*2^(v + u + k) ≤ 2^(c + v + u + k) := by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))
    rw [positions]
    omega
  rw [positions] at close

  obtain ⟨e,he,count⟩ := (isSum.comp (B := arrays _ _) (diagonals_wiring N (joinSites k v) port)
    (diagonals_commute N _ port)).mono (t := (4*κ + 3)*(n*2^v)) (by linarith [Nat.zero_le (n*2^v)])
  have tables := table_values (B := Word u) N (joinSites k v) port A values
  refine ⟨fun δ => ∑ Y,2^e*test (diagonals N (joinSites k v) port Y)*allTables N (joinSites k v) port A δ Y,
    ?bundled,e,positions ▸ he,fun δ => ?error⟩
  case bundled =>
    exact ⟨Word v × Word u,Bundle N v,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,
      table N (joinSites k v) port A,by (try simp only [Superlinear.card_word,Fintype.card_prod]); ring,bundles.trans (Nat.mul_le_mul_right _ (by omega)),count,
      table_reads N _ port A reads,tables,fun _ => rfl⟩
  case error =>
    rw [contraction_eq (B := Word u) N (joinSites k v) port A distinct (by rwa [card_word]),Finset.sum_div]
    refine error_of_sum (a := 4*n*2^v*2^(v + u + k)) (fun Y => ?_) ?_
    ·
      rw [mul_assoc,mul_div_cancel_left₀ _ (by positivity),← sub_mul,abs_mul,abs_sub_comm]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (close _)
      simpa [allTables] using (HasHeight.prod (S := univ) fun b _ => .prod (S := univ) fun j _ =>
        tables j (A.act (joinSites k v (0,b)) δ) fun x => Y (x,b) j).2
    ·
      rw [len_fun,len_fun,len_F2,positions]
      linarith [Nat.mul_le_mul_left (2^(v + u + k)) bundles]

theorem TestsTranslations.degree_can_be_restored {j : ℕ} (cheap : TestsTranslations v κ)
    (overhead : 4*κ + 3 ≤ 2^j) : DegreeCanBeRestored v j := by
  obtain ⟨c₀,reduce⟩ := cheap.degree_reduction

  refine ⟨c₀ + 72,fun f k m u c g thick many short affords accuracy easy Δ _ A N few degree static tame => ?_⟩
  have height : c*(2^f.h)^2 < 2^(3*f.h) :=
    (Nat.mul_lt_mul_of_pos_right (thick.trans_lt Nat.lt_two_pow_self) (by positivity)).trans_le (le_of_eq (by ring))
  suffices digits : Easy f.budget (A.withArray _) (g + 12) (fun _ => True)
      ((N.digits (3*f.h)).contraction (A.withArray _)) from
    (N.easy_of_digits few tame.height height affords f.counters digits).mono (by rw [Nat.add_mul]; omega)
  obtain ⟨F,bundled,e,he,close⟩ := reduce k u (2^m) _ _ (A.withArray _) (N.digits (3*f.h)) few two_pow_le degree
    (fun e x => static e x.1) (N.digits_reads tame.tensor_reads) fun _ _ _ => hasHeight_signedDigit _ _
  have bundles : (4*κ + 3)*(2^m*2^v) ≤ 2^(j + (m + v)) :=
    (Nat.mul_le_mul_right _ overhead).trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)))
  have exponent : e ≤ 1*2^f.budget.w :=
    calc e ≤ 2^(j + (m + v))*2^(v + u + k) := he.trans (Nat.mul_le_mul_right _ bundles)
      _ ≤ 2^m*2^(k + v)*2^(3*f.h) := by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))
      _ ≤ f.budget.unit*2^(3*f.h) := Nat.mul_le_mul_right _ affords.nodes
      _ ≤ 1*2^f.budget.w := f.counters.trans (Nat.one_mul _).ge

  have scaled := (easy _ _ F (bundled.mono bundles le_rfl)).div_two_pow affords.sites.fewer exponent
  exact (scaled.of_restrict (remaining_injective _)).approx fun x =>
    (close x).trans (smaller_error (accuracy.trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega)))))

end Superlinear
end

noncomputable section
namespace Superlinear
open Filter
structure StageParameters (c₀ j v s d e i : ℕ) : Prop where
  saving : s = 2*j + c₀ + 4
  rounds : i = 2*e + s

  few_rounds : i + 1 ≤ 2^j

  detours : 2^(c₀*(i + 1))*(d + 1) ≤ v

  thinner : c₀ + d + e ≤ v

theorem exists_stageParameters (M c₀ : ℕ) : ∃ C > 0,∀ j v,0 < j → 2^(C*j) ≤ v → C*j ≤ 2^j →
    ∃ s > 0,∃ i,∀ d ≤ 2^(M*s),StageParameters c₀ j v s d (M*s) i := by
  refine ⟨(c₀ + 1)*(4*M + 3)*(c₀ + 6),by positivity,fun j v j0 long slack => ?_⟩
  obtain ⟨s,hs⟩ : ∃ s,s = 2*j + c₀ + 4 := ⟨_,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i,i = 2*(M*s) + s := ⟨_,rfl⟩
  have s0 : 0 < s := by omega
  have linear : c₀*(i + 1) + (i + 1) + (c₀ + M*s) + (M*s + 1) ≤ (c₀ + 1)*(4*M + 3)*(c₀ + 6)*j :=
    calc _ ≤ (c₀ + 1)*(4*M + 3)*s := by
          rw [hi]
          linarith only [Nat.le_mul_of_pos_right c₀ s0,Nat.zero_le (c₀*(M*s)),s0]
      _ ≤ (c₀ + 1)*(4*M + 3)*((c₀ + 6)*j) :=
          Nat.mul_le_mul_left _ (by linarith only [hs,j0,Nat.le_mul_of_pos_right c₀ j0])
      _ = _ := (Nat.mul_assoc ..).symm
  generalize (c₀ + 1)*(4*M + 3)*(c₀ + 6)*j = logv at long slack linear
  refine ⟨s,s0,i,fun d hd => ⟨hs,hi,by omega,?detours,?thinner⟩⟩
  case detours =>
    have : d + 1 ≤ 2^(M*s + 1) := by have := Nat.two_pow_pos (M*s); rw [pow_succ]; omega
    exact (Nat.mul_le_mul_left _ this).trans (le_trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) long)
  case thinner =>
    have : c₀ + M*s < 2^(c₀ + M*s) := Nat.lt_two_pow_self
    have : 2^(M*s) ≤ 2^(c₀ + M*s) := two_pow_le
    have : 2^(c₀ + M*s)*2^1 ≤ v := le_trans (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) long
    omega

theorem exists_stage_constant (c₁ c₂ c₃ least : ℕ) : ∃ c,c₁ + c₂ + c₃ + least ≤ c ∧
    ∀ h x,0 < h → h ≤ x → c₂*x + 3*h ≤ c*x ∧ c₁*(x + c₃*(h + 1) + c₂ + h) ≤ c*x := by
  obtain ⟨c,large⟩ : ∃ c,c₁ + c₂ + c₃ + least + 3 + c₁*(2*c₃ + c₂ + 2) ≤ c := ⟨_,le_rfl⟩
  refine ⟨c,by omega,fun h x h0 hx => ⟨?_,?_⟩⟩
  · linarith only [Nat.mul_le_mul_right x (by omega : c₂ + 3 ≤ c),hx]
  · have steps : x + c₃*(h + 1) + c₂ + h ≤ (2*c₃ + c₂ + 2)*x := by
      linarith only [Nat.mul_le_mul_left c₃ (by omega : h + 1 ≤ 2*x),Nat.le_mul_of_pos_right c₂ (h0.trans_le hx),hx]
    exact (Nat.mul_le_mul_left c₁ steps).trans (Nat.mul_assoc .. ▸ Nat.mul_le_mul_right x (by omega))

theorem stage_of_restored_degree : ∃ C > 0,∀ j v,0 < j → 2^(C*j) ≤ v → C*j ≤ 2^j →
    DegreeCanBeRestored v j → ∃ a b c,Stage a b c := by

  obtain ⟨M,saving⟩ := crossings_save_bits
  obtain ⟨c₀,balancing⟩ := loads_can_be_balanced
  obtain ⟨C,C0,parameters⟩ := exists_stageParameters M c₀
  refine ⟨C,C0,fun j v j0 long slack ⟨c₃,restoring⟩ => ?_⟩
  obtain ⟨s,s0,i,parameters⟩ := parameters j v j0 long slack
  obtain ⟨a,c₁,d,hd,saving⟩ := saving s s0
  obtain ⟨hs,hi,fewRounds,detours,thinner⟩ := parameters d hd
  obtain ⟨c₂,balancing⟩ := balancing i d v c₁ detours
  obtain ⟨c,large,absorbs⟩ := exists_stage_constant c₁ c₂ c₃ (2*v + s + 3)
  clear long slack hd detours parameters
  generalize M*s = e at saving hi thinner
  refine ⟨v + a,c₀ + d + e,c,by omega,fun {t k m m' h r g} => ?_⟩
  rw [← Nat.add_assoc k v]
  rintro ⟨thick,many,affords,counters,accuracy⟩ hr hg halved smaller
  obtain ⟨f,rfl,rfl,rfl⟩ : ∃ f : Frame,f.budget = t ∧ f.h = h ∧ f.r = r :=
    ⟨⟨t,h,r,by omega,counters⟩,rfl,rfl,rfl⟩

  obtain ⟨n,hn⟩ : ∃ n,n + d + e + s = 3 + m + a := ⟨3 + m + a - (d + e + s),by omega⟩
  obtain ⟨u,hu⟩ : ∃ u,v + u = f.h + (c₀ + d + e) := ⟨f.h + (c₀ + d + e) - v,by omega⟩
  rw [← hu] at smaller

  have balanced := restoring f k (j + n) u c₂ g (by omega) (by omega) (by omega) affords.fewer
    (accuracy.trans two_pow_le) (smaller.mono two_pow_le (absorbs f.h f.r (by omega) hr).1 le_rfl)

  have light := balancing f (k + v) (2^n) (2^e*2^f.h) (2^u) _ (Nat.two_pow_pos u) two_pow_le
    (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) (show 2^2*_ ≤ _ by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) affords.fewer
    (balanced.mono (pow_add 2 j n ▸ Nat.mul_le_mul_right _ fewRounds))

  have static := saving f (k + v) (2^(3 + m)) _ (by omega) affords.fewer
    (light.mono (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) (by ((try simp only [← pow_add]); first | exact two_pow_le (by omega) | exact two_pow_div_le (by omega))) le_rfl)

  have given := bundles_are_networks f _ (2^m) _ (Nat.two_pow_pos m) (static.mono (pow_add 2 3 m).ge)
  exact given.mono le_rfl le_rfl (absorbs f.h g (by omega) hg).2

end Superlinear
end

-- 有界循环和栈机。每个栈的字母表有限。
noncomputable section
section
namespace WordMachine
structure Env where
  input : List Bool
  var : ℕ → ℕ
def Env.bind (e : Env) (k i v : ℕ) : Env := ⟨e.input,fun j => if j = k then i else if j = k + 1 then v else e.var j⟩
structure Env.Below (e : Env) (k B : ℕ) : Prop where
  two_le : 2 ≤ B
  input : e.input.length ≤ B
  var : ∀ i < k,e.var i ≤ B
def Env.PolyBounded (k : ℕ) (f : Env → ℕ) : Prop := ∃ c,∀ e B,e.Below k B → f e ≤ B^c
def loop (start : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => start
  | i + 1 => step i (loop start step i)
inductive LogFun : ℕ → (Env → ℕ) → Prop
  | zero {k} : LogFun k fun _ => 0
  | var (k) : LogFun (k + 1) fun e => e.var k
  | length {k} : LogFun k fun e => e.input.length
  | mono {k k' f} : LogFun k f → k ≤ k' → LogFun k' f
  | succ {k f} : LogFun k f → LogFun k fun e => f e + 1
  | bit {k f} : LogFun k f → LogFun k fun e => if e.input[f e]? = some true then 1 else 0
  | bounded_loop {k start step n b} : LogFun k start → LogFun (k + 2) step → LogFun k n → Env.PolyBounded k b →
      (∀ e,∀ i ≤ n e,loop (start e) (fun i v => step (e.bind k i v)) i ≤ b e) →
      LogFun k fun e => loop (start e) (fun i v => step (e.bind k i v)) (n e)
variable {k : ℕ} {f g : Env → ℕ}
theorem Env.Below.pow_le_pow {e : Env} {B c c' : ℕ} (h : e.Below k B) (le : c ≤ c') : B^c ≤ B^c' :=
  Nat.pow_le_pow_right (by have := h.two_le; omega) le
theorem Env.PolyBounded.add (hf : Env.PolyBounded k f) (hg : Env.PolyBounded k g) : Env.PolyBounded k fun e => f e + g e := by
  obtain ⟨c,hf⟩ := hf
  obtain ⟨d,hg⟩ := hg
  refine ⟨c + d + 1,fun e B h => ?_⟩
  have := (hf e B h).trans (h.pow_le_pow (Nat.le_add_right c d))
  have := (hg e B h).trans (h.pow_le_pow (Nat.le_add_left d c))
  calc f e + g e ≤ B^(c + d)*2 := by omega
    _ ≤ B^(c + d)*B := Nat.mul_le_mul_left _ h.two_le
theorem Env.PolyBounded.mul (hf : Env.PolyBounded k f) (hg : Env.PolyBounded k g) : Env.PolyBounded k fun e => f e*g e :=
  let ⟨c,hf⟩ := hf
  let ⟨d,hg⟩ := hg
  ⟨c + d,fun e B h => Nat.pow_add B c d ▸ Nat.mul_le_mul (hf e B h) (hg e B h)⟩
theorem LogFun.polyBounded (h : LogFun k f) : Env.PolyBounded k f := by
  induction h with
  | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
  | var k => exact ⟨1,fun e B h => by simpa using h.var k k.lt_succ_self⟩
  | length => exact ⟨1,fun e B h => by simpa using h.input⟩
  | mono _ le ih => exact ih.imp fun c hc e B h => hc e B ⟨h.two_le,h.input,fun i hi => h.var i (hi.trans_le le)⟩
  | succ _ ih => exact ih.add ⟨0,fun _ _ _ => le_rfl⟩
  | bit => exact ⟨0,fun _ _ _ => by dsimp only; split <;> simp⟩
  | bounded_loop _ _ _ poly small => exact poly.imp fun c hc e B h => (small e _ le_rfl).trans (hc e B h)
theorem LogFun.eq_of_agree (h : LogFun k f) {e e' : Env} (input : e.input = e'.input) (var : ∀ i < k,e.var i = e'.var i) :
    f e = f e' := by
  induction h generalizing e e' with
  | zero => rfl
  | var k => exact var k k.lt_succ_self
  | length => exact congrArg _ input
  | mono _ le ih => exact ih input fun i hi => var i (hi.trans_le le)
  | succ _ ih => exact congrArg (· + 1) (ih input var)
  | bit _ ih => simp only [ih input var,input]
  | @bounded_loop k _ step _ _ _ _ _ _ _ start_eq step_eq n_eq =>
    have (i v : ℕ) : step (e.bind k i v) = step (e'.bind k i v) := step_eq input fun j _ => by grind [Env.bind]
    simp only [start_eq input var,n_eq input var,this]
end WordMachine
end

section
namespace WordMachine
open Finset
open Classical in
structure LogPred (k : ℕ) (p : Env → Prop) : Prop where
  indicator : LogFun k fun e => if p e then 1 else 0
abbrev LogFun₂ (k : ℕ) (f : Env → ℕ → ℕ → ℕ) : Prop :=
  ∀ k' a b,k ≤ k' → LogFun k' a → LogFun k' b → LogFun k' fun e => f e (a e) (b e)
abbrev LogPred₁ (k : ℕ) (p : Env → ℕ → Prop) : Prop := ∀ k' a,k ≤ k' → LogFun k' a → LogPred k' fun e => p e (a e)
abbrev LogPred₂ (k : ℕ) (p : Env → ℕ → ℕ → Prop) : Prop :=
  ∀ k' a b,k ≤ k' → LogFun k' a → LogFun k' b → LogPred k' fun e => p e (a e) (b e)
variable {k : ℕ} {f g n b start : Env → ℕ} {p q : Env → Prop}
theorem LogFun.congr (h : LogFun k f) (eq : ∀ e,g e = f e) : LogFun k g := funext eq ▸ h
theorem LogPred.congr (h : LogPred k p) (eq : ∀ e,q e ↔ p e) : LogPred k q := funext (fun e => propext (eq e)) ▸ h
theorem LogFun.loop_of_polyBounded {step : Env → ℕ → ℕ → ℕ} (hstart : LogFun k start) (hstep : LogFun₂ k step) (hn : LogFun k n)
    (hb : Env.PolyBounded k b) (small : ∀ e,∀ i ≤ n e,loop (start e) (step e) i ≤ b e) :
    LogFun k fun e => loop (start e) (step e) (n e) := by
  have const (c : ℕ) : LogFun k fun _ => c := c.rec .zero fun _ ih => ih.succ
  have same (e : Env) : (fun i v => step (e.bind k i v) ((e.bind k i v).var k) ((e.bind k i v).var (k + 1))) = step e := by
    funext i v
    rw [show (e.bind k i v).var k = i by simp [Env.bind],show (e.bind k i v).var (k + 1) = v by simp [Env.bind]]
    exact (hstep k _ _ le_rfl (const i) (const v)).eq_of_agree rfl fun j _ => (if_neg (by omega)).trans (if_neg (by omega))
  have body := hstep (k + 2) _ _ (by omega) ((LogFun.var k).mono (by omega)) (.var (k + 1))
  exact (hstart.bounded_loop body hn hb fun e => by rw [same]; exact small e).congr fun e => by rw [same]
theorem LogFun.recurrence (σ : Env → ℕ → ℕ) (step : Env → ℕ → ℕ → ℕ) (hstart : LogFun k fun e => σ e 0) (hstep : LogFun₂ k step)
    (hn : LogFun k n) (hb : Env.PolyBounded k b) (next : ∀ e,∀ i < n e,σ e (i + 1) = step e i (σ e i))
    (small : ∀ e,∀ i ≤ n e,σ e i ≤ b e) : LogFun k fun e => σ e (n e) := by
  have eq (e i) (hi : i ≤ n e) : σ e i = loop (σ e 0) (step e) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [loop,← ih (by omega),next e i hi]
  exact (hstart.loop_of_polyBounded hstep hn hb fun e i hi => eq e i hi ▸ small e i hi).congr fun e => eq e _ le_rfl
theorem LogFun.const (c : ℕ) : LogFun k fun _ => c := c.rec .zero fun _ ih => ih.succ
theorem LogFun.add (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e + g e :=
  .recurrence (fun e i => f e + i) (fun _ _ v => v + 1) hf (fun _ _ _ _ _ hv => hv.succ) hg (hf.polyBounded.add hg.polyBounded)
    (fun _ _ _ => rfl) fun _ _ _ => by omega
theorem LogFun.mul (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e*g e :=
  .recurrence (fun e i => f e*i) (fun e _ v => v + f e) .zero (fun _ _ _ le _ hv => hv.add (hf.mono le)) hg (hf.polyBounded.mul hg.polyBounded)
    (fun _ _ _ => rfl) fun _ _ hi => Nat.mul_le_mul_left _ hi
theorem LogFun.sub (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e - g e :=
  have pred {k v} (hv : LogFun k v) : LogFun k fun e => v e - 1 :=
    .recurrence (fun _ i => i - 1) (fun _ i _ => i) .zero (fun _ _ _ _ hi _ => hi) hv hv.polyBounded (fun _ _ _ => rfl) fun _ _ _ => by omega
  .recurrence (fun e i => f e - i) (fun _ _ v => v - 1) hf (fun _ _ _ _ _ hv => pred hv) hg hf.polyBounded
    (fun _ _ _ => rfl) fun _ _ _ => Nat.sub_le _ _
theorem LogPred.eq_zero (hf : LogFun k f) : LogPred k fun e => f e = 0 :=
  ⟨((LogFun.const 1).sub hf).congr fun _ => by split <;> omega⟩
theorem LogPred.bit (hf : LogFun k f) : LogPred k fun e => e.input[f e]? = some true :=
  ⟨hf.bit.congr fun _ => by split <;> rfl⟩
theorem LogPred.not (hp : LogPred k p) : LogPred k fun e => ¬p e := (eq_zero hp.indicator).congr fun _ => by simp
theorem LogPred.and (hp : LogPred k p) (hq : LogPred k q) : LogPred k fun e => p e ∧ q e :=
  (eq_zero (hp.indicator.mul hq.indicator)).not.congr fun _ => by simp [and_comm]
theorem LogPred.or (hp : LogPred k p) (hq : LogPred k q) : LogPred k fun e => p e ∨ q e :=
  (hp.not.and hq.not).not.congr fun _ => by tauto
theorem LogPred.le (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e ≤ g e :=
  (eq_zero (hf.sub hg)).congr fun _ => by omega
theorem LogPred.lt (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e < g e := le hf.succ hg
theorem LogPred.eq (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e = g e :=
  ((le hf hg).and (le hg hf)).congr fun _ => by omega
theorem LogFun.ite {_ : ∀ e,Decidable (p e)} (hp : LogPred k p) (hf : LogFun k f) (hg : LogFun k g) :
    LogFun k fun e => if p e then f e else g e :=
  ((hp.indicator.mul hf).add (hp.not.indicator.mul hg)).congr fun e => by by_cases h : p e <;> simp [h]
theorem LogFun.count {p : Env → ℕ → Prop} {_ : ∀ e,DecidablePred (p e)} (hn : LogFun k n) (hp : LogPred₁ k p) :
    LogFun k fun e => Nat.count (p e) (n e) :=
  .recurrence (fun e => Nat.count (p e)) (fun e i v => v + if p e i then 1 else 0) .zero (fun j i _ le hi hv => hv.add (LogFun.ite (hp j i le hi) (.const 1) .zero)) hn hn.polyBounded
    (fun _ _ _ => Nat.count_succ _ _) fun _ _ hi => (Nat.count_le _).trans hi
theorem LogPred.exists_lt {p : Env → ℕ → Prop} (hn : LogFun k n) (hp : LogPred₁ k p) :
    LogPred k fun e => ∃ i < n e,p e i := by
  classical
  exact congr (p := fun e => ¬Nat.count (p e) (n e) = 0) (LogPred.not (LogPred.eq (LogFun.count hn hp) .zero)) fun _ => Nat.count_ne_iff_exists.symm
theorem LogFun.of_lt_iff (p : Env → ℕ → Prop) (hp : LogPred₁ k p) (hb : LogFun k b) (le : ∀ e,f e ≤ b e)
    (lt_iff : ∀ e i,i < f e ↔ p e i) : LogFun k f := by
  classical
  refine congr (f := fun e => Nat.count (p e) (b e)) (LogFun.count hb hp) fun e => ?_
  obtain ⟨rest,eq⟩ := Nat.exists_eq_add_of_le (le e)
  rw [eq,Nat.count_add,Nat.count_of_forall fun i => (lt_iff e i).1,Nat.count_of_forall_not (by simp [← lt_iff]),add_zero]
theorem LogFun.div (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e / g e := by
  refine of_lt_iff (fun e i => 0 < g e ∧ (i + 1)*g e ≤ f e) (fun _ _ le hi => (LogPred.lt .zero (hg.mono le)).and (LogPred.le (hi.succ.mul (hg.mono le)) (hf.mono le))) hf (fun _ => Nat.div_le_self _ _) fun e i => ?_
  obtain zero | pos := Nat.eq_zero_or_pos (g e)
  · simp [zero]
  · rw [← Nat.le_div_iff_mul_le pos]
    omega
theorem LogFun.mod (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e % g e :=
  (hf.sub (hg.mul (hf.div hg))).congr fun _ => Nat.mod_def _ _
end WordMachine
end
namespace WordMachine.Stack
open Function Turing TM2 OMA.S_superlinear_circuit_lower_bound
abbrev Mem := ℕ → List Bool
inductive Cmd
  | pop (i : ℕ)
  | put (i j : ℕ) (f : Option Bool → Option Bool)
  | seq (c d : Cmd)
  | rep (i : ℕ) (c : Cmd)
open Cmd
def putAt (s : Mem) (j : ℕ) (o : Option Bool) : Mem :=
  match o with
  | none => s
  | some b => update s j (b :: s j)
inductive Runs : Cmd → Mem → Mem → ℕ → Prop
  | pop (s i) : Runs (.pop i) s (update s i (s i).tail) 1
  | put (s i j f) : Runs (.put i j f) s (putAt s j (f (s i).head?)) 1
  | seq {c d s t u a b} : Runs c s t a → Runs d t u b → Runs (.seq c d) s u (a + b)
  | stop {s i c} : s i = [] → Runs (.rep i c) s s 1
  | more {s t u i c a b} : s i ≠ [] → Runs c s t a → Runs (.rep i c) t u b →
      Runs (.rep i c) s u (1 + a + b)
  | le {s t c a b} : Runs c s t a → a ≤ b → Runs c s t b

def places : Cmd → Type
  | .pop _ | .put .. => Unit
  | .seq c d => places c ⊕ places d
  | .rep _ c => Option (places c)
instance (c : Cmd) : Finite (places c) := by induction c <;> unfold places <;> infer_instance
def firstPC : (c : Cmd) → places c
  | .pop _ | .put .. => ()
  | .seq c _ => .inl (firstPC c)
  | .rep .. => none
def high : Cmd → ℕ
  | .pop i => i
  | .put i j _ => max i j
  | .seq c d => max (high c) (high d)
  | .rep i c => max i (high c)
abbrev Addr (n : ℕ) := Fin (n + 1)
def addr (n i : ℕ) : Addr n := ⟨min i n,by omega⟩
def clip (n : ℕ) (s : Mem) : Addr n → List Bool := fun i => s i.val
theorem read_clip {i n} (s : Mem) (h : i ≤ n) : clip n s (addr n i) = s i := by simp [clip,addr,h]
theorem write_clip {i n} (s : Mem) (h : i ≤ n) (l : List Bool) :
    update (clip n s) (addr n i) l = clip n (update s i l) := by
  funext j
  simp [clip,update_apply,Fin.ext_iff,addr,h]
variable {Q : Type} {n : ℕ}
abbrev Code (n : ℕ) (Q : Type) := Stmt (fun _ : Addr n => Bool) Q (Option Bool)
def jump (q : Option Q) : Code n Q :=
  .load (fun _ => none) (match q with | none => .halt | some l => .goto (fun _ => l))
def instr (n : ℕ) : (c : Cmd) → (places c → Q) → Option Q → places c → Code n Q
  | .pop i,_,out,_ => .pop (addr n i) (fun _ _ => none) (jump out)
  | .put i j f,_,out,_ => .peek (addr n i) (fun _ x => f x)
      (.branch Option.isSome (.push (addr n j) (fun x => x.getD false) (jump out)) (jump out))
  | .seq c d,lab,_,.inl l => instr n c (fun i => lab (.inl i)) (lab (.inr (firstPC d))) l
  | .seq _ d,lab,out,.inr l => instr n d (fun i => lab (.inr i)) out l
  | .rep i c,lab,out,none => .peek (addr n i) (fun _ x => x)
      (.branch Option.isSome (jump (some (lab (some (firstPC c))))) (jump out))
  | .rep _ c,lab,_,some l => instr n c (fun i => lab (some i)) (lab none) l
abbrev Conf (n : ℕ) (Q : Type) := Cfg (fun _ : Addr n => Bool) Q (Option Bool)
def cfg (n : ℕ) (l : Option Q) (s : Mem) : Conf n Q := ⟨l,none,clip n s⟩
theorem jump_eq (q : Option Q) (x : Option Bool) (s : Addr n → List Bool) :
    stepAux (jump q) x s = ⟨q,none,s⟩ := by cases q <;> rfl
def Goes (m : Q → Code n Q) (a b : Conf n Q) (t : ℕ) :=
  Nonempty (StateTransition.EvalsToInTime (step m) a (some b) t)
variable {m : Q → Code n Q} {a b d : Conf n Q} {u v : ℕ}
theorem Goes.one {q : Q} {s : Mem} (eq : stepAux (m q) none (clip n s) = b) :
    Goes m (cfg n (some q) s) b 1 :=
  ⟨⟨⟨1,congrArg some eq⟩,le_rfl⟩⟩
theorem Goes.trans (h : Goes m a b u) (h' : Goes m b d v) : Goes m a d (u + v) := by
  rw [add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h.some h'.some⟩
theorem Goes.le (h : Goes m a b u) (hu : u ≤ v) : Goes m a b v :=
  ⟨⟨h.some.toEvalsTo,h.some.steps_le_m.trans hu⟩⟩

theorem Runs.exec {c s t k} (h : Runs c s t k) (bound : high c ≤ n) (lab : places c → Q) (out : Option Q)
    (part : ∀ l,m (lab l) = instr n c lab out l) :
    Goes m (cfg n (some (lab (firstPC c))) s) (cfg n out t) k := by
  induction h generalizing out with
  | pop s i =>
    change i ≤ n at bound
    apply Goes.one
    rw [part,instr,stepAux,jump_eq,read_clip s bound,write_clip s bound]
    rfl
  | put s i j f =>
    have hi : i ≤ n := (le_max_left i j).trans bound
    have hj : j ≤ n := (le_max_right i j).trans bound
    apply Goes.one
    rw [part,instr,stepAux,stepAux,read_clip s hi]
    cases f (s i).head? <;> simp [putAt,cfg,jump_eq,read_clip s hj,write_clip s hj]
  | seq _ _ hc hd =>
    rw [high,max_le_iff] at bound
    exact (hc bound.1 (fun l => lab (.inl l)) _ (fun l => part (.inl l))).trans
      (hd bound.2 (fun l => lab (.inr l)) out (fun l => part (.inr l)))
  | @stop s i c empty =>
    apply Goes.one
    rw [high,max_le_iff] at bound
    rw [part,firstPC,instr,stepAux,stepAux,read_clip s bound.1,empty]
    exact jump_eq out none _
  | @more s t z i c a b ne _ _ body rest =>
    rw [high,max_le_iff] at bound
    have start : Goes m (cfg n (some (lab none)) s) (cfg n (some (lab (some (firstPC c)))) s) 1 := by
      apply Goes.one
      erw [part (firstPC (.rep i c)),firstPC,instr,stepAux,stepAux,read_clip s bound.1]
      cases hs : s i with
      | nil => contradiction
      | cons x xs => simp [jump_eq,cfg]
    exact (start.trans (body bound.2 (fun l => lab (some l)) _ (fun l => part (some l)))).trans
      (rest (max_le bound.1 bound.2) lab out part)
  | le _ ht ih => exact (ih bound lab out part).le ht

def machine (c : Cmd) : FinTM2 where
  K := Addr (high c)
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := places c
  ΛFin := Fintype.ofFinite _
  main := firstPC c
  σ := Option Bool
  initialState := none
  m := instr (high c) c id none
def ioMem (x : List Bool) : Mem := update (fun _ => []) 0 x
theorem init_eq (c : Cmd) (x : List Bool) : initList (machine c) x = cfg (high c) (some (firstPC c)) (ioMem x) := by
  unfold initList cfg
  congr 1
  funext (j : Addr (high c))
  by_cases he : j = 0
  · subst j; simp [machine,clip,ioMem]; rfl
  · have h' : j.val ≠ 0 := fun eq => he (Fin.ext eq)
    simp [he,clip,ioMem,h',machine]
theorem halt_eq (c : Cmd) (x : List Bool) : haltList (machine c) x = cfg (high c) (none : Option (places c)) (ioMem x) := by
  have h := congrArg (fun z : (machine c).Cfg => z.stk) (init_eq c x)
  exact congrArg (fun s => (⟨none,none,s⟩ : Conf (high c) (places c))) h
theorem polyTime {c : Cmd} {p : Polynomial ℕ} {f : List Bool → List Bool}
    (h : ∀ x,Runs c (ioMem x) (ioMem (f x)) (p.eval x.length)) : PolyTime f := by
  refine ⟨{ tm := machine c,inputAlphabet := Equiv.refl _,outputAlphabet := Equiv.refl _,time := p,
            outputsFun := fun x => ?_ },fun _ => (inferInstance : Finite Bool)⟩
  have run := (h x).exec (m := instr (high c) c id none) le_rfl id none (fun _ => rfl)
  change StateTransition.EvalsToInTime _ (initList (machine c) (List.map id x))
    (some (haltList (machine c) (List.map id (f x)))) _
  erw [List.map_id,List.map_id,init_eq c x,halt_eq c (f x)]
  exact run.some
end WordMachine.Stack

namespace WordMachine.Stack
open Function Cmd
def unary (i : ℕ) := List.replicate i true
@[simp] theorem unary_len (i) : (unary i).length = i := List.length_replicate
@[simp] theorem unary_zero : unary 0 = [] := rfl
@[simp] theorem unary_succ (i) : unary (i+1) = true :: unary i := List.replicate_succ
@[simp] theorem unary_rev (i) : (unary i).reverse = unary i := List.reverse_replicate
def inc (i : ℕ) : Cmd := .put i i (fun _ => some true)
def move (i j : ℕ) : Cmd := .seq (.put i j id) (.pop i)
def transfer (i j : ℕ) := rep i (move i j)
def clearS (i : ℕ) := rep i (.pop i)
def copyLen (i j t : ℕ) := seq (rep i (seq (move i t) (inc j))) (transfer t i)
def lookup (i j t : ℕ) :=
  seq (rep j (seq (.pop j) (move i t)))
    (seq (.put i j (fun o => if o = some true then some true else none)) (transfer t i))
variable {i j t : ℕ} {s : Mem} {x : List Bool} {b : Bool}
theorem runInc (s : Mem) (i : ℕ) : Runs (inc i) s (update s i (true :: s i)) 1 :=
  Runs.put s i i (fun _ => some true)
theorem runMove (ne : i ≠ j) (h : s i = b :: x) :
    Runs (move i j) s (update (update s j (b :: s j)) i x) 2 := by
  have r := (Runs.put s i j id).seq (Runs.pop _ i)
  simpa [move,putAt,h,ne] using r
theorem runEmpty (h : s i = []) (j : ℕ) : Runs (move i j) s s 2 := by
  have r := (Runs.put s i j id).seq (Runs.pop _ i)
  have : update s i [] = s := h ▸ update_eq_self i s
  simpa [move,h,putAt,this] using r
theorem runClear (s : Mem) (i : ℕ) :
    Runs (clearS i) s (update s i []) (2*(s i).length + 1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have he : update s i [] = s := h ▸ update_eq_self i s
    rw [he]; exact .stop h
  | cons a l ih =>
    have r := Runs.more (c := .pop i) (s := s) (i := i) (by simp [h])
      (.pop s i) (ih (s := update s i (s i).tail) (by simp [h]))
    simpa [clearS,two_mul,add_assoc,add_left_comm,add_comm] using r

theorem runTransfer (s : Mem) (ne : i ≠ j) :
    Runs (transfer i j) s (update (update s i []) j ((s i).reverse ++ s j)) (3*(s i).length + 1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have he : update s i [] = s := h ▸ update_eq_self i s
    simp only [he,List.reverse_nil,List.nil_append,update_eq_self]
    exact .stop h
  | cons a l ih =>
    have r := Runs.more (i := i) (by simp [h]) (runMove ne h) (ih _ (by simp))
    rw [update_idem,update_comm ne.symm] at r
    refine Runs.le ?_ (show 1 + 2 + (3*l.length + 1) ≤ 3*(a :: l).length + 1 by simp; omega)
    simpa [transfer,ne.symm] using r

theorem runCopyAux (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (s : Mem) :
    Runs (rep i (seq (move i t) (inc j))) s
      (update (update (update s i []) t ((s i).reverse ++ s t)) j (unary (s i).length ++ s j))
      (4*(s i).length + 1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have he : update s i [] = s := h ▸ update_eq_self i s
    simp only [he,List.reverse_nil,List.nil_append,List.length_nil,unary_zero,update_eq_self]
    exact .stop h
  | cons a l ih =>
    have r := Runs.more (i := i) (by simp [h]) ((runMove hit h).seq (runInc _ j))
      (ih _ (by simp [hij]))
    rw [update_comm hij.symm,update_idem,update_comm hit.symm,update_comm hjt] at r
    refine Runs.le ?_ (show 1 + (2 + 1) + (4*l.length + 1) ≤ 4*(a :: l).length + 1 by simp; omega)
    have hu : unary (l.length + 1) = unary l.length ++ [true] := List.replicate_succ'
    simpa only [List.length_cons,List.reverse_cons,hu,List.append_assoc,List.singleton_append,
      update_of_ne hit.symm,update_of_ne hjt,update_of_ne hjt.symm,update_of_ne hij.symm,update_self,update_idem] using r

theorem runCopy (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (hj : s j = []) (ht : s t = []) :
    Runs (copyLen i j t) s (update s j (unary (s i).length)) (7*(s i).length + 2) := by
  have r := (runCopyAux hij hit hjt s).seq (runTransfer _ hit.symm)
  simp only [update_of_ne hjt.symm,update_of_ne hij,update_of_ne hit,update_self,
    hj,ht,List.append_nil,List.reverse_reverse,List.length_reverse] at r
  rw [update_comm hjt,update_idem,update_comm hij.symm,update_comm hit.symm,
    update_idem,update_eq_self,← ht,update_eq_self] at r
  exact r.le (by omega)

theorem runTake (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : ℕ) (h : s j = unary m) :
    Runs (rep j (seq (.pop j) (move i t))) s
      (update (update (update s j []) i ((s i).drop m)) t (((s i).take m).reverse ++ s t))
      (4*m + 1) := by
  induction m generalizing s with
  | zero =>
    rw [unary_zero] at h
    rw [← h,update_eq_self,List.drop_zero,update_eq_self,List.take_zero,List.reverse_nil,
      List.nil_append,update_eq_self]
    exact .stop h
  | succ m ih =>
    rw [unary_succ] at h
    have r : Runs (.pop j) s (update s j (unary m)) 1 := by simpa [h] using Runs.pop s j
    cases hi : s i with
    | nil =>
      have x := r.seq (runEmpty (i := i) (by simp [hij,hi]) t)
      have y := Runs.more (i := j) (by simp [h]) x (ih (by simp))
      simp only [update_idem,update_of_ne hij,update_of_ne hjt.symm,hi,List.drop_nil,
        List.take_nil,List.reverse_nil,List.nil_append] at y ⊢
      exact y.le (by omega)
    | cons b l =>
      have x := r.seq (runMove hit (b := b) (x := l) (by simp [hij,hi]))
      have y := Runs.more (i := j) (by simp [h]) x (ih (by simp [hij.symm,hjt]))
      simp only [update_of_ne hjt.symm,update_of_ne hit.symm,update_self,
        List.drop_succ_cons,List.take_succ_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at y ⊢
      rw [update_comm hij,update_comm hjt.symm,update_idem,update_idem,update_comm hit.symm,update_idem] at y
      exact y.le (by omega)

theorem runLookup (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : ℕ) (h : s j = unary m) (ht : s t = []) :
    Runs (lookup i j t) s (update s j (unary (if (s i)[m]? = some true then 1 else 0))) (7*m + 3) := by
  let z := update (update (update s j []) i ((s i).drop m)) t (((s i).take m).reverse ++ s t)
  have start : Runs _ s z _ := runTake hij hit hjt m h
  let f := fun o : Option Bool => if o = some true then some true else none
  have mid : Runs (.put i j f) z (update z j (unary (if (s i)[m]? = some true then 1 else 0))) 1 := by
    have z0 : z j = [] := by simp [z,hjt,hij.symm]
    have zi : (z i).head? = (s i)[m]? := by simp [z,hit]
    have e := Runs.put z i j f
    rw [zi] at e
    split <;> rename_i hb
    · simpa [f,hb,putAt,z0] using e
    · rw [unary_zero,← z0,update_eq_self]; simpa [f,hb,putAt] using e
  have r := start.seq (mid.seq (runTransfer _ hit.symm))
  simp only [z,update_of_ne hij,update_of_ne hit,update_of_ne hjt.symm,update_self,ht,
    List.append_nil,List.reverse_reverse,List.take_append_drop,List.length_reverse,List.length_take] at r
  rw [update_comm hjt,update_idem,update_comm hij.symm,update_comm hit.symm,update_idem,
    update_comm hij.symm,update_eq_self,update_comm hjt,← ht,update_eq_self,update_idem] at r
  exact r.le (by omega)
end WordMachine.Stack

namespace WordMachine.Stack
open Function Cmd Polynomial OMA.S_superlinear_circuit_lower_bound

structure Fit (k : ℕ) (ρ : ℕ → ℕ) (r : ℕ) (e : Env) (s : Mem) : Prop where
  pos : 0 < r
  inp : s 0 = e.input
  var : ∀ i < k,ρ i < r ∧ s (ρ i) = unary (e.var i)
  free : ∀ j ≥ r,s j = []
def Implements (k : ℕ) (f : Env → ℕ) : Prop :=
  ∀ (ρ : ℕ → ℕ) (r : ℕ),∃ (c : Cmd) (p : Polynomial ℕ),∀ e s B,Fit k ρ r e s → e.Below k B →
    Runs c s (update s r (unary (f e))) (p.eval B)
variable {k r B : ℕ} {ρ : ℕ → ℕ} {e : Env} {s : Mem}
theorem Fit.push (h : Fit k ρ r e s) (l : List Bool) : Fit k ρ (r+1) e (update s r l) :=
  ⟨by omega,by rw [update_of_ne h.pos.ne,h.inp],fun i hi => by
    obtain ⟨lt,eq⟩ := h.var i hi
    exact ⟨by omega,by rw [update_of_ne lt.ne,eq]⟩,
    fun j hj => by rw [update_of_ne (by omega : j ≠ r),h.free j (by omega)]⟩
def extendEnv (ρ : ℕ → ℕ) (k r i : ℕ) := if i = k then r+2 else if i = k+1 then r+1 else ρ i
def frame (s : Mem) (r m v i : ℕ) := update (update (update s r (unary m)) (r+1) (unary v)) (r+2) (unary i)
theorem Fit.frame (h : Fit k ρ r e s) (m v i : ℕ) :
    Fit (k+2) (extendEnv ρ k r) (r+3) (e.bind k i v) (Stack.frame s r m v i) := by
  have hs := ((h.push (unary m)).push (unary v)).push (unary i)
  refine ⟨by omega,hs.inp,fun j hj => ?_,hs.free⟩
  rcases (by omega : j < k ∨ j = k ∨ j = k+1) with lt | rfl | rfl
  · simpa only [if_false,extendEnv,Env.bind,lt.ne,show j ≠ k+1 by omega,Stack.frame] using hs.var j lt
  · simp [extendEnv,Env.bind,Stack.frame]
  · simp [extendEnv,Env.bind,Stack.frame]
theorem belowBind {L i v : ℕ} (h : e.Below k B) (hL : B ≤ L) (hi : i ≤ L) (hv : v ≤ L) :
    (e.bind k i v).Below (k+2) L := by
  refine ⟨h.two_le.trans hL,h.input.trans hL,fun j hj => ?_⟩
  simp only [Env.bind]
  split_ifs
  exacts [hi,hv,(h.var j (by omega)).trans hL]

def roundCmd (r : ℕ) (c : Cmd) :=
  seq c (seq (clearS (r+1)) (seq (transfer (r+3) (r+1)) (seq (inc (r+2)) (.pop r))))
theorem runRound {c : Cmd} {m v i w T : ℕ}
    (step : Runs c (frame s r (m+1) v i) (update (frame s r (m+1) v i) (r+3) (unary w)) T)
    (free : s (r+3) = []) :
    Runs (roundCmd r c) (frame s r (m+1) v i) (frame s r m w (i+1)) (T + 2*v + 3*w + 4) := by
  have h := step.seq ((runClear _ (r+1)).seq ((runTransfer _ (show r+3 ≠ r+1 by omega)).seq
    ((runInc _ (r+2)).seq (Runs.pop _ r))))
  simp only [frame,update_of_ne (by omega : r+1 ≠ r+3),update_of_ne (by omega : r+1 ≠ r+2),
    update_of_ne (by omega : r+3 ≠ r+1),update_of_ne (by omega : r+2 ≠ r+1),
    update_of_ne (by omega : r+2 ≠ r+3),update_of_ne (by omega : r ≠ r+1),
    update_of_ne (by omega : r ≠ r+2),update_of_ne (by omega : r ≠ r+3),update_self,
    unary_len,unary_rev,List.append_nil,unary_succ,List.tail_cons] at h
  refine Runs.le ?_ (show T + (2*v+1 + (3*w+1 + (1+1))) ≤ _ by omega)
  refine Eq.mp (congrArg (fun z => Runs _ _ z _) ?_) h
  funext j
  by_cases h0 : j = r
  · subst j; simp [frame]
  by_cases h1 : j = r+1
  · subst j; simp [frame]
  by_cases h2 : j = r+2
  · subst j; simp [frame]
  by_cases h3 : j = r+3
  · subst j; simp [frame,free]
  simp [frame,h0,h1,h2,h3]
def finishLoop (r : ℕ) := seq (clearS (r+2)) (transfer (r+1) r)
theorem runFinish (h : Fit k ρ r e s) (v i : ℕ) :
    Runs (finishLoop r) (frame s r 0 v i) (update s r (unary v)) (2*i+3*v+2) := by
  have a := (runClear (frame s r 0 v i) (r+2)).seq (runTransfer _ (show r+1 ≠ r by omega))
  simp [frame] at a
  refine Runs.le ?_ (show 2*i+1 + (3*v+1) ≤ _ by omega)
  refine Eq.mp (congrArg (fun z => Runs _ _ z _) ?_) a
  funext j
  by_cases h0 : j = r
  · subst j; simp
  by_cases h1 : j = r+1
  · subst j; simp [h.free _ (by omega : r ≤ r+1)]
  by_cases h2 : j = r+2
  · subst j; simp [h.free _ (by omega : r ≤ r+2)]
  simp [h0,h1,h2]

theorem runRounds {c : Cmd} {n T : ℕ} {v : ℕ → ℕ}
    (one : ∀ i m,i + m + 1 = n →
      Runs c (frame s r (m+1) (v i) i) (frame s r m (v (i+1)) (i+1)) T)
    (i m : ℕ) (h : i+m = n) :
    Runs (rep r c) (frame s r m (v i) i) (frame s r 0 (v n) n) (m*(T+1) + 1) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.add_zero] at h
    subst i
    simp only [zero_mul,zero_add]
    exact .stop (by simp [frame])
  | succ m ih =>
    refine (Runs.more (i := r) (by simp [frame]) (one i m (by omega)) (ih (i+1) (by omega))).le ?_
    rw [Nat.succ_mul]; omega

theorem implements_loop {start step n b : Env → ℕ}
    (a : Implements k start) (d : Implements (k+2) step) (l : Implements k n)
    (bound : Env.PolyBounded k b) (lengthB : Env.PolyBounded k n)
    (small : ∀ e,∀ i ≤ n e,loop (start e) (fun i v => step (e.bind k i v)) i ≤ b e) :
    Implements k (fun e => loop (start e) (fun i v => step (e.bind k i v)) (n e)) := by
  intro ρ r
  obtain ⟨cN,pN,hN⟩ := l ρ r
  obtain ⟨cA,pA,hA⟩ := a ρ (r+1)
  obtain ⟨cD,pD,hD⟩ := d (extendEnv ρ k r) (r+3)
  obtain ⟨q,hq⟩ := bound
  obtain ⟨j,hj⟩ := lengthB
  let R : Polynomial ℕ := X + X^q + X^j
  let P := pD.comp R + C 5*R + C 4
  refine ⟨seq cN (seq cA (seq (rep r (roundCmd r cD)) (finishLoop r))),
    pN + (pA + (X^j*(P+1) + 1 + (C 5*R + C 2))),fun e s B fit below => ?_⟩
  let v := loop (start e) (fun i z => step (e.bind k i z))
  have nv := hj e B below
  have bv := hq e B below
  have big : B ≤ R.eval B ∧ n e ≤ R.eval B ∧ b e ≤ R.eval B := by
    simp only [R,eval_add,eval_pow,eval_X]; omega
  have hval (i) (hi : i ≤ n e) : v i ≤ R.eval B := (small e i hi).trans big.2.2
  have hr : Runs (rep r (roundCmd r cD)) (frame s r (n e) (v 0) 0) (frame s r 0 (v (n e)) (n e))
      (n e*(P.eval B + 1) + 1) := by
    refine runRounds (v := v) (fun i m hm => ?_) 0 _ (zero_add _)
    have hv := hval i (by omega)
    have hw := hval (i+1) (by omega)
    have exec := hD _ _ _ (fit.frame (m+1) (v i) i)
      (belowBind below big.1 (by omega) hv)
    refine (runRound (w := v (i+1)) exec (fit.free _ (by omega))).le ?_
    simp only [P,eval_add,eval_mul,eval_C,eval_comp]
    omega
  have ha := hA _ _ _ (fit.push (unary (n e))) below
  have hi : frame s r (n e) (v 0) 0 = update (update s r (unary (n e))) (r+1) (unary (start e)) := by
    unfold frame
    have z : (update (update s r (unary (n e))) (r+1) (unary (v 0))) (r+2) = [] := by simp [fit.free _ (by omega : r ≤ r+2)]
    rw [unary_zero,← z,update_eq_self]
    rfl
  rw [hi] at hr
  refine ((hN _ _ _ fit below).seq (ha.seq (hr.seq (runFinish fit _ _)))).le ?_
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one]
  have := Nat.mul_le_mul_right (P.eval B + 1) nv
  have := hval (n e) le_rfl
  omega

theorem implements {f : Env → ℕ} (h : LogFun k f) : Implements k f := by
  induction h with
  | zero =>
    refine fun ρ r => ⟨.pop r,1,fun e s B fit _ => ?_⟩
    rw [eval_one]
    simpa [fit.free r le_rfl] using Runs.pop s r
  | var k =>
    refine fun ρ r => ⟨copyLen (ρ k) r (r+1),C 7*X + C 2,fun e s B fit bound => ?_⟩
    obtain ⟨lt,eq⟩ := fit.var k k.lt_succ_self
    have a := runCopy lt.ne (t := r+1) (by omega) (by omega) (fit.free _ le_rfl) (fit.free _ (by omega))
    rw [eq,unary_len] at a
    apply a.le
    simp only [eval_add,eval_mul,eval_X,eval_C]
    have := bound.var k k.lt_succ_self
    omega
  | length =>
    refine fun ρ r => ⟨copyLen 0 r (r+1),C 7*X + C 2,fun e s B fit bound => ?_⟩
    have a := runCopy fit.pos.ne (t := r+1) (by omega) (by omega) (fit.free _ le_rfl) (fit.free _ (by omega))
    rw [fit.inp] at a
    apply a.le
    simp only [eval_add,eval_mul,eval_X,eval_C]
    have := bound.input
    omega
  | mono _ le ih =>
    intro ρ r
    obtain ⟨c,p,hc⟩ := ih ρ r
    exact ⟨c,p,fun e s B fit below => hc e s B
      ⟨fit.pos,fit.inp,fun i hi => fit.var i (hi.trans_le le),fit.free⟩
      ⟨below.two_le,below.input,fun i hi => below.var i (hi.trans_le le)⟩⟩
  | succ _ ih =>
    intro ρ r
    obtain ⟨c,p,hc⟩ := ih ρ r
    refine ⟨seq c (inc r),p+1,fun e s B fit below => ?_⟩
    simpa using (hc e s B fit below).seq (runInc _ r)
  | @bit k f hf ih =>
    intro ρ r
    obtain ⟨c,p,hc⟩ := ih ρ r
    obtain ⟨j,hj⟩ := hf.polyBounded
    refine ⟨seq c (lookup 0 r (r+1)),p + (C 7*X^j + C 3),fun e s B fit below => ?_⟩
    have a := (hc e s B fit below).seq (runLookup fit.pos.ne (t := r+1) (by omega) (by omega) (f e)
      (by simp) (by simp [fit.free _ (by omega : r ≤ r+1)]))
    rw [update_of_ne fit.pos.ne,fit.inp,update_idem] at a
    apply a.le
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]
    have := hj e B below
    omega
  | bounded_loop _ _ hn hb small a d l => exact implements_loop a d l hb hn.polyBounded small

theorem Runs.finish {c : Cmd} {t u : Mem} {n : ℕ} (h : Runs c s t n) (e : t = u) : Runs c s u n := e ▸ h

end WordMachine.Stack
end

-- 从最后一位向前计算，将输出依次压栈。
noncomputable section
namespace WordMachine.Stack
open Function Cmd Polynomial OMA.S_superlinear_circuit_lower_bound

def buffers (x : List Bool) (i : ℕ) (w : List Bool) : Mem :=
  update (update (ioMem x) 1 (unary i)) 2 w

def emitCmd (c : Cmd) : Cmd :=
  seq (.pop 1) (seq c (seq (.put 3 2 (fun o => some o.isSome)) (.pop 3)))

theorem emitStep {x : List Bool} {i : ℕ} {w : List Bool} {b : Bool} {T : ℕ} {c : Cmd}
    (h : Runs c (buffers x i w) (update (buffers x i w) 3 (unary (if b then 1 else 0))) T) :
    Runs (emitCmd c) (buffers x (i+1) w) (buffers x i (b :: w)) (1 + (T + (1 + 1))) := by
  have first : Runs (.pop 1) (buffers x (i+1) w) (buffers x i w) 1 := by
    refine (Runs.pop _ _).finish ?_
    funext j
    by_cases hj : j = 1 <;> simp [buffers,hj,update_apply]
  refine first.seq (h.seq (((Runs.put _ 3 2 (fun o => some o.isSome)).seq (Runs.pop _ 3)).finish ?_))
  funext j
  cases b <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;> simp_all only [buffers,putAt,ioMem,
    update_apply,unary_succ,unary_zero,List.head?_cons,List.head?_nil,List.tail_nil,List.tail_cons,
    if_true,if_false,Bool.false_eq_true,Option.isSome_none,Option.isSome_some] <;> simp_all

theorem emitAll (x : List Bool) (f : ℕ → Bool) (c : Cmd) (T : ℕ)
    (h : ∀ i < x.length,∀ w,Runs c (buffers x i w) (update (buffers x i w) 3
      (unary (if f i then 1 else 0))) T) (n : ℕ) (hn : n ≤ x.length) (w : List Bool) :
    Runs (.rep 1 (emitCmd c)) (buffers x n w) (buffers x 0 ((List.range n).map f ++ w)) (n*(T+4) + 1) := by
  induction n generalizing w with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.nil_append,zero_mul,zero_add]
    exact .stop (by simp [buffers])
  | succ n ih =>
    have step := emitStep (h n hn w)
    have all := Runs.more (i := 1) (by simp [buffers]) step (ih (by omega) (f n :: w))
    rw [List.range_succ,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append,Nat.succ_mul]
    exact all.le (by omega)

def outputCmd (c : Cmd) :=
  seq (copyLen 0 1 3) (seq (.rep 1 (emitCmd c)) (seq (clearS 0) (seq (transfer 2 1) (transfer 1 0))))

theorem exportRun (x y : List Bool) :
    Runs (seq (clearS 0) (seq (transfer 2 1) (transfer 1 0))) (buffers x 0 y)
      (ioMem y) (2*x.length + 1 + (3*y.length + 1 + (3*y.length + 1))) := by
  have h := (runClear (buffers x 0 y) 0).seq
    ((runTransfer _ (by decide : (2 : ℕ) ≠ 1)).seq (runTransfer _ (by decide : (1 : ℕ) ≠ 0)))
  simp only [buffers,ioMem,unary_zero,update_self,update_of_ne (by decide : (0 : ℕ) ≠ 2),
    update_of_ne (by decide : (0 : ℕ) ≠ 1),update_of_ne (by decide : (1 : ℕ) ≠ 2),
    update_of_ne (by decide : (1 : ℕ) ≠ 0),update_of_ne (by decide : (2 : ℕ) ≠ 0),
    List.append_nil,List.reverse_reverse,List.length_reverse] at h
  refine h.finish ?_
  funext j
  by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> simp_all [ioMem]

open Classical in
def tabulate (P : List Bool → ℕ → Prop) (x : List Bool) := (List.range x.length).map (fun i => decide (P x i))

theorem tabulate_poly {P : List Bool → ℕ → Prop}
    (hp : LogPred 1 (fun e => P e.input (e.var 0))) : PolyTime (tabulate P) := by
  classical
  obtain ⟨c,p,hc⟩ := implements hp.indicator (fun _ => 1) 3
  apply polyTime (c := outputCmd c)
    (p := C 7*X + C 2 + (X*(p.comp (X + C 2) + C 4) + 1 + (C 8*X + C 3)))
  intro x
  have run (i : ℕ) (hi : i < x.length) (w : List Bool) :
      Runs c (buffers x i w) (update (buffers x i w) 3 (unary (if decide (P x i) then 1 else 0)))
        (p.eval (x.length+2)) := by
    have fit : Fit 1 (fun _ => 1) 3 ⟨x,fun _ => i⟩ (buffers x i w) :=
      ⟨by decide,by simp [buffers,ioMem],by simp [buffers],fun j hj => by
        simp [buffers,ioMem,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]⟩
    simp only [decide_eq_true_eq]
    exact hc _ _ _ fit ⟨by omega,by simp,fun _ _ => by dsimp; omega⟩
  have beginRun : Runs (copyLen 0 1 3) (ioMem x) (buffers x x.length []) (7*x.length+2) := by
    have a := runCopy (s := ioMem x) (by decide : (0 : ℕ) ≠ 1) (t := 3) (by decide) (by decide)
      (by simp [ioMem]) (by simp [ioMem])
    rw [show ioMem x 0 = x by simp [ioMem]] at a
    refine a.finish ?_
    funext j
    by_cases hj : j = 2 <;> simp [buffers,hj,ioMem]
  have mid := emitAll x _ c _ run x.length le_rfl []
  rw [List.append_nil] at mid
  refine (beginRun.seq (mid.seq (exportRun x (tabulate P x)))).le ?_
  simp only [tabulate,List.length_map,List.length_range,eval_add,eval_mul,eval_X,eval_C,eval_comp,eval_one]
  omega
end WordMachine.Stack
end

-- 编码与查表。标记和行号是常数，地址和表项是输入投影。
noncomputable section
namespace Superlinear
open Complexity Filter
abbrev Grid (p : ℕ) := Word p → Word p
def query (p : ℕ) (x : Grid p × Grid p) : Grid p := x.1 ∘ x.2
def Cheap : Prop := ∃ D : ℕ,∀ᶠ p : ℕ in atTop,HasCirc (query p) (D*(p*2^p))
end Superlinear

namespace DataAccess
open Complexity Superlinear
open OMA.S_superlinear_circuit_lower_bound
abbrev Enc (p : ℕ) := Grid p × Grid p

def size (p : ℕ) := 4*(p*2^p)
def label (p t : ℕ) : Word p := bin p (t / p)
def col (p t : ℕ) (hp : 0 < p) : Fin p := ⟨t % p,Nat.mod_lt t hp⟩
def atSlot (p : ℕ) (hp : 0 < p) (x : Enc p) (k : ℕ) : Bool :=
  let t := k / 4
  if k % 4 = 0 then decide (t < p)
  else if k % 4 = 1 then F2.toBool (label p t (col p t hp))
  else if k % 4 = 2 then F2.toBool (x.2 (label p t) (col p t hp))
  else F2.toBool (x.1 (label p t) (col p t hp))

def pack {p : ℕ} (hp : 0 < p) (x : Enc p) : List Bool := (List.range (size p)).map (atSlot p hp x)

@[simp] theorem pack_length {p : ℕ} (hp : 0 < p) (x : Enc p) : (pack hp x).length = size p := by
  simp [pack]

theorem get_range_map {n i : ℕ} {f : ℕ → Bool} (h : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem inSlot {p r b : ℕ} (hr : r < 2^p) (hb : b < p) : r*p + b < p*2^p := by
  rw [Nat.mul_comm p]
  exact (Nat.add_lt_add_left hb _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)

variable {p : ℕ} (hp : 0 < p) (x : Enc p)

theorem read_pack (t j : ℕ) (ht : t < p*2^p) (hj : j < 4) :
    (pack hp x)[4*t+j]? = some (atSlot p hp x (4*t+j)) :=
  get_range_map (by unfold size; omega)

theorem marker (t : ℕ) : (pack hp x)[4*t]? = some true ↔ t < p := by
  by_cases ht : t < p*2^p
  · have h := read_pack hp x t 0 ht (by decide)
    simp only [Nat.add_zero] at h
    rw [h]; simp [atSlot]
  · rw [List.getElem?_eq_none (by rw [pack_length]; unfold size; omega)]
    have := Nat.le_mul_of_pos_right p (Nat.two_pow_pos p)
    simp; omega

def width (z : List Bool) := Nat.count (fun t => z[4*t]? = some true) z.length

theorem width_pack : width (pack hp x) = p := by
  have le : p ≤ (pack hp x).length := by
    rw [pack_length]; unfold size
    have := Nat.le_mul_of_pos_right p (Nat.two_pow_pos p)
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  unfold width
  rw [hm,Nat.count_add,Nat.count_of_forall (fun i => (marker hp x i).mpr),
    Nat.count_of_forall_not (fun i _ => mt (marker hp x _).mp (by omega)),add_zero]

theorem coord (r : ℕ) (b : Fin p) : label p (r*p+b) = bin p r ∧ col p (r*p+b) hp = b := by
  simp [label,Nat.mul_add_div hp,Nat.div_eq_of_lt b.isLt,col,Nat.mod_eq_of_lt b.isLt,
    Nat.mul_comm r p]

theorem readKey (r : ℕ) (hr : r < 2^p) (b : Fin p) :
    (pack hp x)[4*(r*p+b.val)+1]? = some true ↔ bin p r b = 1 := by
  rw [read_pack hp x _ _ (inSlot hr b.isLt) (by decide)]
  simp [atSlot,show (4*(r*p+b.val)+1)/4 = r*p+b.val by omega,(coord hp r b).1,(coord hp r b).2]

theorem readQuery (r : ℕ) (hr : r < 2^p) (b : Fin p) :
    (pack hp x)[4*(r*p+b.val)+2]? = some true ↔ x.2 (bin p r) b = 1 := by
  rw [read_pack hp x _ _ (inSlot hr b.isLt) (by decide)]
  simp [atSlot,show (4*(r*p+b.val)+2)/4 = r*p+b.val by omega,(coord hp r b).1,(coord hp r b).2]

theorem readValue (r : ℕ) (hr : r < 2^p) (b : Fin p) :
    (pack hp x)[4*(r*p+b.val)+3]? = some true ↔ x.1 (bin p r) b = 1 := by
  rw [read_pack hp x _ _ (inSlot hr b.isLt) (by decide)]
  simp [atSlot,show (4*(r*p+b.val)+3)/4 = r*p+b.val by omega,(coord hp r b).1,(coord hp r b).2]

def report (z : List Bool) (i : ℕ) : Prop :=
  let w := width z
  ∃ r < z.length / (4*w),
    (¬ ∃ j < w,¬ (z[4*(r*w+j)+1]? = some true ↔ z[4*(i/w*w+j)+2]? = some true)) ∧
    z[4*(r*w+i%w)+3]? = some true

theorem report_correct (a : Word p) (b : Fin p) :
    report (pack hp x) (num a*p+b.val) ↔ query p x a b = 1 := by
  have rows : size p / (4*p) = 2^p := by
    rw [size,← Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  have rpos := num_lt a
  have coord1 : (num a*p+b.val) / p = num a := by
    rw [Nat.mul_comm,Nat.mul_add_div hp,Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have coord2 : (num a*p+b.val) % p = b.val := congrArg Fin.val (coord hp (num a) b).2
  simp only [report,width_pack,pack_length,rows,coord1,coord2]
  constructor
  · rintro ⟨r,hr,same,v⟩
    have eq : bin p r = x.2 a := by
      funext j
      have h := Classical.byContradiction (fun bad => same ⟨j.val,j.isLt,bad⟩)
      rw [readKey hp x r hr j,readQuery hp x _ rpos j,bin_num] at h
      exact (by decide : ∀ u v : F2,(u = 1 ↔ v = 1) → u = v) _ _ h
    rw [readValue hp x r hr b,eq] at v
    exact v
  · intro v
    refine ⟨num (x.2 a),num_lt _,?_,?_⟩
    · rintro ⟨j,hj,bad⟩
      apply bad
      rw [readKey hp x _ (num_lt _) ⟨j,hj⟩,readQuery hp x _ rpos ⟨j,hj⟩,bin_num,bin_num]
    · rw [readValue hp x _ (num_lt _) b,bin_num]
      exact v

theorem projection (k : ℕ) :
    (fun y : Enc p => F2.ofBool ((pack hp y).getD k false)) ∈ inputs (Enc p) := by
  by_cases hk : k < size p
  · simp only [List.getD,pack,get_range_map hk,Option.getD_some,atSlot]
    split_ifs
    · exact const_mem_inputs _
    · exact const_mem_inputs _
    · simp only [F2.ofBool_toBool]
      exact .inl ⟨.inr ⟨_,_,()⟩,rfl⟩
    · simp only [F2.ofBool_toBool]
      exact .inl ⟨.inl ⟨_,_,()⟩,rfl⟩
  · refine .inr ⟨F2.ofBool false,funext fun y => ?_⟩
    rw [List.getD,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]
    rfl

end DataAccess
end

noncomputable section
namespace DataAccess
open Complexity Superlinear WordMachine WordMachine.Stack
open OMA.S_superlinear_circuit_lower_bound

theorem logWidth {k} : LogFun k (fun e => width e.input) := by
  apply LogFun.count LogFun.length
  intro l i _ hi
  exact LogPred.bit ((LogFun.const 4).mul hi)

theorem logReport : LogPred 1 (fun e => report e.input (e.var 0)) := by
  unfold report
  apply LogPred.exists_lt (LogFun.length.div ((LogFun.const 4).mul logWidth))
  intro l r hl hr
  have hi := (LogFun.var 0).mono hl
  apply LogPred.and
  · apply LogPred.not
    apply LogPred.exists_lt logWidth
    intro m j hm hj
    have a := LogPred.bit (((LogFun.const 4).mul (((hr.mono hm).mul logWidth).add hj)).succ)
    have b := LogPred.bit (((LogFun.const 4).mul ((((hi.mono hm).div logWidth).mul logWidth).add hj)).add (.const 2))
    exact ((a.and b).or (a.not.and b.not)).not.congr fun _ => by tauto
  · exact LogPred.bit (((LogFun.const 4).mul ((hr.mul logWidth).add (hi.mod logWidth))).add (.const 3))

theorem outputBit {p : ℕ} (hp : 0 < p) (x : Enc p) (a : Word p) (b : Fin p) :
    F2.ofBool ((tabulate report (pack hp x)).getD (num a*p+b.val) false) = query p x a b := by
  classical
  have h : num a*p + b.val < (pack hp x).length := by
    rw [pack_length,size]
    have := inSlot (num_lt a) b.isLt
    omega
  rw [tabulate,List.getD,get_range_map h,Option.getD_some]
  simp only [F2.ofBool,decide_eq_true_eq,report_correct]
  exact (F2.eq_ite _).symm

def wireVal {p : ℕ} (hp : 0 < p) (c : Circuit (size p)) (k : ℕ) (x : Enc p) :=
  F2.ofBool (val c (pack hp x) k)

-- 逐门模拟 val。无效的门使用常数零，因此所需门数不会增加。
theorem wires {p : ℕ} (hp : 0 < p) (c : Circuit (size p)) (m : ℕ) :
    ∃ n ≤ m,∃ S,AddGates (inputs (Enc p)) n S ∧
      ∀ k < size p + m,wireVal hp c k ∈ S := by
  induction m with
  | zero =>
    refine ⟨0,le_rfl,_,.start,fun k hk => ?_⟩
    simp only [Nat.add_zero] at hk
    convert projection hp k using 1
    funext x
    rw [wireVal,val,if_pos hk]
  | succ m ih =>
    obtain ⟨n,hn,S,hS,wires⟩ := ih
    suffices ∃ n' ≤ m+1,∃ T,AddGates (inputs (Enc p)) n' T ∧ S ⊆ T ∧ wireVal hp c (size p + m) ∈ T by
      obtain ⟨n',h,T,hc,sub,mem⟩ := this
      refine ⟨_,h,_,hc,fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (show k ≤ size p + m by omega) with a|rfl
      · exact sub (wires k a)
      · exact mem
    have zero : (fun _ : Enc p => (0 : F2)) ∈ S := hS.subset (const_mem_inputs 0)
    cases he : c.gates[m]? with
    | none =>
      refine ⟨n,by omega,S,hS,Set.Subset.rfl,?_⟩
      convert zero using 1
      funext x
      rw [wireVal,val,if_neg (by omega),Nat.add_sub_cancel_left,he]
      rfl
    | some gate =>
      obtain ⟨o,a,b⟩ := gate
      by_cases h : a < size p + m ∧ b < size p + m
      · let op : F2 → F2 → F2 := fun u v => F2.ofBool (applyOp o u.toBool v.toBool)
        refine ⟨n+1,by omega,_,.gate op hS (wires a h.1) (wires b h.2),Set.subset_insert _ _,?_⟩
        left
        funext x
        rw [wireVal,val,if_neg (by omega),Nat.add_sub_cancel_left,he]
        simp only [dif_pos h,op,wireVal,F2.toBool_ofBool]
      · refine ⟨n,by omega,S,hS,Set.Subset.rfl,?_⟩
        convert zero using 1
        funext x
        rw [wireVal,val,if_neg (by omega),Nat.add_sub_cancel_left,he]
        simp only [dif_neg h]; rfl

theorem circuit {p : ℕ} (hp : 0 < p) (c : Circuit (size p))
    (hc : ∀ x,x.length = size p → Computes c x (tabulate report x)) :
    HasCirc (query p) c.gates.length := by
  obtain ⟨n,hn,S,hS,ws⟩ := wires hp c c.gates.length
  have all (k : ℕ) : wireVal hp c k ∈ S := by
    by_cases hk : k < size p + c.gates.length
    · exact ws k hk
    refine hS.subset (.inr ⟨0,funext fun x => ?_⟩)
    rw [wireVal,val,if_neg (by omega),List.getElem?_eq_none (by omega)]
    rfl
  refine ⟨n,hn,S,hS,?_⟩
  rintro ⟨a,b,u⟩
  change (fun x => query p x a b) ∈ S
  have out (x : Enc p) : tabulate report (pack hp x) = c.outs.map (val c (pack hp x)) :=
    hc _ (pack_length _ _)
  have hl : c.outs.length = size p := by
    simpa [tabulate] using congrArg List.length (out 0).symm
  have h : num a*p + b.val < c.outs.length := by
    rw [hl,size]
    have := inSlot (num_lt a) b.isLt
    omega
  convert all c.outs[num a*p+b.val] using 1
  funext x
  rw [← outputBit hp x a b,out,List.getD,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl
end DataAccess
end

-- 批量计算各个副本，将门数与输出位的成本一起计入。
noncomputable section
namespace Superlinear
open Complexity Finset Translations Filter

theorem batch {β I : Type} [Bits β] [Fintype I] {F : β → ℝ} {s κ d : ℕ} {σ : β → I → F2 × F2}
    (circuit : HasCirc σ s) (eq : ∀ x,F x = ∏ i,signedValue (σ x i))
    (cost : Fintype.card I*2 + s ≤ κ*d) : HasOverheadInBulk F d κ := by
  refine ⟨0,fun G J _ _ _ _ _ n hn _ => ?_⟩
  let call (x : G → J → β) (j : J) := σ (x 0 j)
  have cs : HasCirc call (Fintype.card J*s) :=
    HasCirc.pi_const fun j => circuit.comp_proj ((IsProj.apply j).comp (IsProj.apply 0))
  have flat : HasCirc (fun (x : G → J → β) (q : J × I) => call x q.1 q.2) (Fintype.card J*s) :=
    Circ.rewire cs (fun j => ⟨⟨j.1.1,j.1.2,j.2⟩,fun _ => rfl⟩)
  have val := (IsArrayCount.values (arrays G _) flat).isArraySum
  refine ⟨_,val.mono ?_,fun D => ?_⟩
  · rw [Fintype.card_prod]
    calc _ = Fintype.card J*(Fintype.card I*2 + s) := by ring
         _ ≤ n*(κ*d) := Nat.mul_le_mul hn cost
         _ = _ := by ring
  · simp only [Fintype.prod_prod_type,call,arrays_act,zero_add,← eq,sub_self,abs_zero]
    positivity

theorem cheapLookup {p D κ : ℕ} (hp : 2 ≤ p) (h : HasCirc (query p) (D*(p*2^p)))
    (hk : D+2 ≤ κ) : HasOverheadInBulk (lookups p p) (p*2^p) κ := by
  let a : Fin p := ⟨0,by omega⟩
  let b : Fin p := ⟨1,by omega⟩
  let embed (x : (Word p → F2 × F2) × Grid p) : Grid p × Grid p :=
    (fun i j => if j = a then (x.1 i).1 else (x.1 i).2,x.2)
  have proj : IsProj embed := by
    refine IsProj.prodMk (IsProj.pi fun i => IsProj.pi fun j => ?_) IsProj.id.snd
    exact IsProj.ite _ ((IsProj.apply i).comp IsProj.id.fst).fst ((IsProj.apply i).comp IsProj.id.fst).snd
  have take : IsProj fun x : Grid p => fun i => (x i a,x i b) :=
    .pi fun i => ((IsProj.apply a).comp (IsProj.apply i)).prodMk ((IsProj.apply b).comp (IsProj.apply i))
  refine batch (take.comp_circ (h.comp_proj proj)) ?_ ?_
  · rintro ⟨t,addr⟩
    have ne : b ≠ a := fun e => by cases congrArg Fin.val e
    simp [lookups,query,embed,ne]
  · rw [card_word]
    have := Nat.le_mul_of_pos_left (2^p) (by omega : 0 < p)
    linarith [Nat.mul_le_mul_right (p*2^p) hk]

theorem cheapTranslation {p D κ : ℕ} (hp : 2 ≤ p) (h : HasCirc (query p) (D*(p*2^p)))
    (hk : D+5 ≤ κ) : HasOverheadInBulk (translations p p) (p*2^p) κ := by
  classical
  let U := Word p × (Fin p → Word p → F2) × (Fin p → Word p → F2)
  let table (x : U) : Grid p := fun i b => x.2.2 b i
  let target (x : U) : Grid p := fun i b => x.2.1 b i
  let addr (x : U) : Grid p := fun i => i + x.1
  have t : IsProj table := .pi fun i => .pi fun b =>
    (IsProj.apply i).comp ((IsProj.apply b).comp IsProj.id.snd.snd)
  have a : IsProj target := .pi fun i => .pi fun b =>
    (IsProj.apply i).comp ((IsProj.apply b).comp IsProj.id.snd.fst)
  have r : HasCirc addr (2^p*p) := by
    have ci (i : Word p) : HasCirc (fun x : U => i + x.1) p := by
      exact ((Circ.const i).add (Circ.fst Circ.id)).mono (by simp)
    exact (HasCirc.pi_const (f := addr) ci).mono (by rw [card_word])
  have test := Circ.eq (h.comp ((t.hasCirc (s := 0)).prodMk r)) (a.hasCirc (s := 0))
  have single := HasCirc.pi_const (ι := Unit) (f := fun x (_ : Unit) =>
    (if query p (table x,addr x) = target x then (1:F2) else 0,(0:F2))) fun _ => (Circ.indicator test).prodMk (Circ.const (0 : F2))
  refine batch single ?_ ?_
  · rintro ⟨g,d,y⟩
    simp only [Fintype.prod_unique,signedValue_test,ind_eq_ite,translations,query,table,target,
      addr,funext_iff,Function.comp_apply]
    exact if_congr forall_comm rfl rfl
  · simp only [Fintype.card_unit,one_mul,len_fun,len_F2,card_word,Fintype.card_fin,mul_one]
    have := Nat.le_mul_of_pos_right p (Nat.two_pow_pos p)
    linarith [Nat.mul_le_mul_right (p*2^p) hk]
end Superlinear
end

namespace Conclusion
open Superlinear Complexity Filter OMA.S_superlinear_circuit_lower_bound

-- 在固定长度 4p·2^p 上，保长函数的电路给出一张表的全部并行查询。
def H1 : Prop := ∃ F : List Bool → List Bool,PolyTime F ∧ (∀ x,(F x).length = x.length) ∧
    ∀ p : ℕ,0 < p → ∀ c : Circuit (4*(p*2^p)),
      (∀ x : List Bool,x.length = 4*(p*2^p) → Computes c x (F x)) →
      HasCirc (query p) c.gates.length

-- 对角化排除可反复减半的分解。
def H2 : Prop := ∀ a c : ℕ,¬ Halving a c

-- 平移数组可恢复网络的度数，产生一个固定的减半阶段。
def H3 : Prop := Cheap → ∃ a b c,Stage a b c

-- 多个阶段之后，批量查表将网络还原为电路。
def H4 : Prop := Cheap → ∀ a b c,Stage a b c → ∃ u v,Halving u v

theorem finish : H1 → H2 → H3 → H4 → type_of% @OMA.S_superlinear_circuit_lower_bound.main := by
  rintro ⟨F,poly,length,bridge⟩ diagonal stage halve
  refine ⟨F,poly,length,fun C N => ?_⟩
  by_contra! bad
  have cheap : Cheap := by
    obtain ⟨d,hd⟩ := exists_nat_gt C
    refine ⟨d*4,?_⟩
    filter_upwards [eventually_ge_atTop (N+1)] with p hp
    have : N ≤ 4*(p*2^p) := by
      have := Nat.le_mul_of_pos_right p (Nat.two_pow_pos p)
      omega
    obtain ⟨c,size,value⟩ := bad _ this
    apply (bridge p (by omega) c value).mono
    rw [Nat.mul_assoc]
    have h : (c.gates.length : ℝ) ≤ (d : ℝ)*(↑(4*(p*2^p) : ℕ) : ℝ) :=
      size.trans (mul_le_mul_of_nonneg_right hd.le (by positivity))
    exact_mod_cast h
  obtain ⟨a,b,c,h⟩ := stage cheap
  obtain ⟨u,v,huv⟩ := halve cheap a b c h
  exact diagonal u v huv

open DataAccess WordMachine.Stack in
theorem step1 : H1 := by
  refine ⟨tabulate report,tabulate_poly logReport,fun x => ?_,fun p hp c hc => circuit hp c hc⟩
  simp [tabulate]

theorem step2 : H2 := Superlinear.no_halving

open Superlinear Filter in
theorem step3 : H3 := by
  rintro ⟨D,cheap⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 cheap
  obtain ⟨C,C0,stage⟩ := stage_of_restored_degree
  obtain ⟨j,hj,slack⟩ := ((eventually_ge_atTop (n + 8*(D + 5) + 3)).and (linearEventually C)).exists
  let v := 2^(C*j)
  have big : j < v := (Nat.le_mul_of_pos_left j C0).trans_lt Nat.lt_two_pow_self
  have bulk := cheapTranslation (by omega : 2 ≤ v) (hn v (by omega)) (le_refl (D + 5))
  have tests := bulk.testsTranslations (by omega)
  exact stage j v (by omega) le_rfl slack (tests.degree_can_be_restored (by
    have : j < 2^j := Nat.lt_two_pow_self
    omega))

open Superlinear Filter in
theorem step4 : H4 := by
  rintro ⟨D,cheap⟩ a b c stage
  obtain ⟨n,hn⟩ := eventually_atTop.1 cheap
  let C := b + c + 4
  let E := 3*C
  obtain ⟨j,hj,slack⟩ := ((eventually_ge_atTop (n + E + D + 3)).and (linearEventually E)).exists
  let p := 2^(C*j)
  have hC : 0 < C := by unfold C; omega
  have big : j < p := (Nat.le_mul_of_pos_left j hC).trans_lt Nat.lt_two_pow_self
  have steps : StepsTo p C E j := by
    refine ⟨le_rfl,?_,by omega,slack⟩
    exact Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_succ]; omega)
  have small : D+2 ≤ 2^(j-E) := by
    have : j-E < 2^(j-E) := Nat.lt_two_pow_self
    omega
  exact stage.halving steps (cheapLookup (by omega) (hn p (by omega)) small)

end Conclusion

theorem OMA.solution : type_of% @OMA.S_superlinear_circuit_lower_bound.main :=
  Conclusion.finish Conclusion.step1 Conclusion.step2 Conclusion.step3 Conclusion.step4
