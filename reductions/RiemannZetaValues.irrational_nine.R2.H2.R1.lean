import OMAReductions.R_RiemannZetaValues_irrational_nine_R2

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence/MixedTate
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 with a brief bridge to FormalConjectures.Paper.ZagierMZV.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Basic ===
section
namespace OAI.NumberTheory.Transcendence
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β M N R : Type*}
public def shufflesStep (a : α) (u : List α) (tail : List α → List (List α)) :
    List α → List (List α)
  | [] => [a :: u]
  | b :: v => (tail (b :: v)).map (a :: ·) ++ (shufflesStep a u tail v).map (b :: ·)
public def shuffles : List α → List α → List (List α)
  | [] => fun v => [v]
  | a :: u => shufflesStep a u (shuffles u)
@[simp] theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := rfl
@[simp] theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by cases u <;> rfl
theorem shuffles_cons_cons (a b : α) (u v : List α) : shuffles (a :: u) (b :: v) =
    ((shuffles u (b :: v)).map (a :: ·)) ++ ((shuffles (a :: u) v).map (b :: ·)) := rfl
variable {u v w : List α}
theorem shuffles_induction {motive : List α → List β → Prop}
    (nil_left : ∀ v, motive [] v)
    (nil_right : ∀ u, motive u [])
    (cons : ∀ a u b v, motive u (b :: v) → motive (a :: u) v → motive (a :: u) (b :: v))
    (u v) : motive u v := by
  induction u generalizing v with
  | nil => exact nil_left _
  | cons a u hu =>
    induction v with
    | nil => exact nil_right _
    | cons b v hv => exact cons _ _ _ _ (hu _) hv
theorem shuffles_comm (u v : List α) : (shuffles u v).Perm (shuffles v u) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, shuffles_cons_cons]
    exact ((h.map _).append (h'.map _)).trans List.perm_append_comm
theorem shuffles_map (f : α → β) (u v : List α) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    simp only [List.map_cons] at h h' ⊢
    rw [shuffles_cons_cons, shuffles_cons_cons, h, h']
    simp [Function.comp_def]
theorem perm_of_mem_shuffles (h : w ∈ shuffles u v) : w.Perm (u ++ v) := by
  induction u, v using shuffles_induction generalizing w with
  | nil_left => simp_all
  | nil_right => simp_all
  | cons a u b v hu hv =>
    simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact List.Perm.cons a (hu h)
    · exact (List.Perm.cons b (hv h)).trans List.perm_middle.symm
theorem length_of_mem_shuffles (h : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  rw [(perm_of_mem_shuffles h).length_eq, List.length_append]
theorem length_shuffles (u v : List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, h, h']
    simp only [List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + 1 + v.length by omega]
    exact (Nat.choose_succ_succ _ _).symm
theorem shuffles_replicate (a : α) (m n : ℕ) :
    shuffles (List.replicate m a) (List.replicate n a) =
    List.replicate ((m + n).choose m) (List.replicate (m + n) a) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_shuffles], ?_⟩
  intro w hw
  have h := perm_of_mem_shuffles hw
  rw [← List.replicate_add] at h
  rw [List.eq_replicate_iff]
  simp [h.length_eq, h.mem_iff]
section
variable [AddMonoid M] {f g : List α → M}
public def shuffleSum (f : List α → M) (u v : List α) : M :=
  ((shuffles u v).map f).sum
@[simp] theorem shuffleSum_nil_left (f : List α → M) (v : List α) :
    shuffleSum f [] v = f v := by simp [shuffleSum]
@[simp] theorem shuffleSum_nil_right (f : List α → M) (u : List α) :
    shuffleSum f u [] = f u := by simp [shuffleSum]
theorem shuffleSum_cons_cons (f : List α → M) (a b : α) (u v : List α) :
    shuffleSum f (a :: u) (b :: v) =
    shuffleSum (fun w => f (a :: w)) u (b :: v) +
    shuffleSum (fun w => f (b :: w)) (a :: u) v := by
  simp [shuffleSum, shuffles_cons_cons, Function.comp_def]
theorem shuffleSum_congr (h : ∀ w ∈ shuffles u v, f w = g w) :
    shuffleSum f u v = shuffleSum g u v := by
  unfold shuffleSum
  rw [List.map_congr_left h]
theorem map_shuffleSum [AddMonoid N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (g : F) (f : List α → M) (u v : List α) :
    g (shuffleSum f u v) = shuffleSum (fun w => g (f w)) u v := by
  simp [shuffleSum, map_list_sum, Function.comp_def]
theorem shuffleSum_map (f : List β → M) (g : α → β) (u v : List α) :
    shuffleSum f (u.map g) (v.map g) = shuffleSum (fun w => f (w.map g)) u v := by
  simp [shuffleSum, shuffles_map, Function.comp_def]
@[simp] theorem shuffleSum_zero (u v : List α) : shuffleSum (fun _ => (0 : M)) u v = 0 :=
  List.sum_map_zero
theorem shuffleSum_replicate (f : List α → M) (a : α) (m n : ℕ) :
    shuffleSum f (List.replicate m a) (List.replicate n a) =
      (m + n).choose m • f (List.replicate (m + n) a) := by
  simp [shuffleSum, shuffles_replicate]
end
theorem shuffleSum_comm [AddCommMonoid M] (f : List α → M) (u v : List α) :
    shuffleSum f u v = shuffleSum f v u := ((shuffles_comm u v).map f).sum_eq
theorem shuffleSum_add [AddCommMonoid M] (f g : List α → M) (u v : List α) :
    shuffleSum (fun w => f w + g w) u v = shuffleSum f u v + shuffleSum g u v :=
  List.sum_map_add
theorem shuffleSum_mul_left [Semiring R] (a : R) (f : List α → R) (u v : List α) :
    shuffleSum (fun w => a * f w) u v = a * shuffleSum f u v :=
  List.sum_map_mul_left _ _ _
theorem shuffleSum_mul_right [Semiring R] (f : List α → R) (a : R) (u v : List α) :
    shuffleSum (fun w => f w * a) u v = shuffleSum f u v * a :=
  List.sum_map_mul_right _ _ _
variable [Semiring R]
public structure IsShuffle (f : List α → R) : Prop where
  nil : f [] = 1
  shuffle (u v : List α) : shuffleSum f u v = f u * f v
theorem IsShuffle.map {f : List α → R} (hf : IsShuffle f)
    {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (g : F) :
    IsShuffle (fun w => g (f w)) where
  nil := by rw [hf.nil, map_one]
  shuffle u v := by rw [← map_shuffleSum, hf.shuffle, map_mul]
theorem IsShuffle.pull {f : List β → R} (hf : IsShuffle f) (g : α → β) :
    IsShuffle (fun w => f (w.map g)) where
  nil := hf.nil
  shuffle u v := by rw [← shuffleSum_map, hf.shuffle]
theorem IsShuffle.factorial_mul_replicate {f : List α → R} (hf : IsShuffle f) (a : α) (n : ℕ) :
    n.factorial * f (List.replicate n a) = f [a] ^ n := by
  induction n with
  | zero => simp [hf.nil]
  | succ n ih =>
    have h := hf.shuffle (List.replicate n a) (List.replicate 1 a)
    rw [shuffleSum_replicate, nsmul_eq_mul, Nat.choose_succ_self_right, List.replicate_one] at h
    rw [pow_succ, ← ih, Nat.factorial_succ, Nat.mul_comm, Nat.cast_mul, mul_assoc, h, mul_assoc]
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
public inductive Bound where
  | fin (n : ℕ)
  | top
deriving DecidableEq
variable {α R S T : Type*} {b c : Bound} {m n : ℕ}
namespace Bound
public def Allows (b : Bound) (n : ℕ) : Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True
public instance : Decidable (b.Allows n) := by cases b <;> unfold Allows <;> infer_instance
@[simp] theorem fin_allows : (fin m).Allows n ↔ n ≤ m := Iff.rfl
@[simp] theorem top_allows : top.Allows n := trivial
theorem Allows.mono (h : b.Allows n) (hle : m ≤ n) : b.Allows m := by
  cases b
  · exact hle.trans h
  · trivial
@[simp] theorem allows_zero (b : Bound) : b.Allows 0 := by cases b <;> simp
public instance : PartialOrder Bound where
  le b c := ∀ ⦃n⦄, b.Allows n → c.Allows n
  le_refl _ _ := id
  le_trans _ _ _ hf hg _ h := hg (hf h)
  le_antisymm b c h g := by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl
@[simp] theorem le_top (b : Bound) : b ≤ top := fun _ _ => trivial
@[simp] theorem fin_le : fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl, fun h _ hi => h.mono hi⟩
theorem Allows.of_le (h : b.Allows n) (hle : b ≤ c) : c.Allows n := hle h
end Bound
public structure BWord (α : Type*) (b : Bound) where
  val : List α
  isLe : b.Allows val.length
deriving DecidableEq
theorem _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext.{_w0} : ∀ {α : Type _w0} {b : OAI.NumberTheory.Transcendence.Curves.Bound} {x y : OAI.NumberTheory.Transcendence.Curves.BWord.{_w0} α b}, Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} x) (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} y) → Eq.{_w0 + 1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext_iff.{_w0} : ∀ {α : Type _w0} {b : OAI.NumberTheory.Transcendence.Curves.Bound} {x y : OAI.NumberTheory.Transcendence.Curves.BWord.{_w0} α b}, Eq.{_w0 + 1} x y ↔ Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} x) (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext; exact _h⟩
public instance : CoeOut (BWord α b) (List α) := ⟨BWord.val⟩
public instance : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩
public abbrev Word (α : Type*) (n : ℕ) := BWord α (.fin n)
@[simp] theorem BWord.allows_length (w : BWord α b) : b.Allows w.val.length := w.isLe
@[simp] theorem Word.length_le (w : Word α n) : w.val.length ≤ n := w.isLe
public structure Series (R : Type*) (α : Type*) (b : Bound) where
  ofFn ::
  coeff : BWord α b → R
public abbrev Words (R : Type*) (α : Type*) := Series R α .top
public abbrev TWords (R : Type*) (α : Type*) (n : ℕ) := Series R α (.fin n)
namespace Series
variable {l : List α}
public def coeffEquiv : Series R α b ≃ (BWord α b → R) where
  toFun := coeff
  invFun := ofFn
theorem coeff_injective : Function.Injective (coeff : Series R α b → _) := coeffEquiv.injective
public def of (f : List α → R) : Series R α b := ⟨fun w => f w⟩
section
variable [Zero R] (f : Series R α b)
public def get (l : List α) : R := if h : b.Allows l.length then f.coeff ⟨l, h⟩ else 0
public instance : CoeFun (Series R α b) (fun _ => List α → R) := ⟨get⟩
@[simp] theorem coeff_eq (w : BWord α b) : f.coeff w = f w :=
  by rw [get, dif_pos w.isLe]
theorem apply_long (hl : ¬ b.Allows l.length) : f l = 0 := dif_neg hl
theorem ext {f g : Series R α b}
    (h : ∀ (l : List α), b.Allows l.length → f l = g l) : f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq, coeff_eq]; exact h _ w.isLe
@[simp] theorem of_apply (p : List α → R) (hl : b.Allows l.length) :
    (of p : Series R α b) l = p l := dif_pos hl
@[simp] theorem of_get : (of f : Series R α b) = f :=
  ext fun _ hl => of_apply _ hl
@[simp] theorem ofFn_apply (p : BWord α b → R) (w : BWord α b) :
    ofFn p w = p w := (coeff_eq _ w).symm
theorem get_injective : Function.Injective (get : Series R α b → _) :=
  fun _ _ h => ext fun _ _ => congrFun h _
end
public instance [Zero R] : Zero (Series R α b) := ⟨⟨0⟩⟩
public instance [Zero R] : Inhabited (Series R α b) := ⟨0⟩
public instance [Add R] : Add (Series R α b) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
public instance [Neg R] : Neg (Series R α b) := ⟨fun f => ⟨-f.coeff⟩⟩
public instance [Sub R] : Sub (Series R α b) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
public instance [SMul S R] : SMul S (Series R α b) := ⟨fun s f => ⟨s • f.coeff⟩⟩
public instance [AddCommMonoid R] : AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommGroup R] : AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)
public instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff
public instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff
@[simp] theorem zero_apply [Zero R] (l : List α) : (0 : Series R α b) l = 0 := by
  unfold get; split <;> rfl
@[simp] theorem add_apply [AddZeroClass R] (f g : Series R α b) (l : List α) :
    (f + g) l = f l + g l := by
  unfold get; split
  · rfl
  · rw [add_zero]
@[simp] theorem neg_apply [AddGroup R] (f : Series R α b) (l : List α) :
    (-f) l = -f l := by
  unfold get; split
  · rfl
  · rw [neg_zero]
@[simp] theorem sub_apply [AddGroup R] (f g : Series R α b) (l : List α) :
    (f - g) l = f l - g l := by
  unfold get; split
  · rfl
  · rw [sub_zero]
@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s : S)
    (f : Series R α b) (l : List α) : (s • f) l = s • f l := by
  unfold get; split
  · rfl
  · rw [smul_zero]
@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Series R α b) (l : List α) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l :=
  map_sum (⟨⟨fun f => f l, zero_apply l⟩, fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s
open scoped Classical in
public def splits (l : List α) : Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i, l.drop i))
@[simp] theorem mem_splits {p : List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l := by
  classical
  obtain ⟨x, y⟩ := p
  rw [splits, Finset.mem_image]
  constructor
  · rintro ⟨_, _, h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length, by simp [Nat.lt_succ_iff], by simp⟩
@[simp] theorem splits_nil : splits ([] : List α) = {([], [])} := by
  classical
  simp [splits]
theorem split_lengths {p : List α × List α} (hp : p ∈ splits l) :
    p.1.length + p.2.length = l.length := by rw [← mem_splits.mp hp, List.length_append]
theorem allows_split (hl : b.Allows l.length)
    {p : List α × List α} (hp : p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length := by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..), hl.mono (Nat.le_add_left ..)⟩
private theorem splits_injOn (l : List α) :
    Set.InjOn (fun i => (l.take i, l.drop i))
      (Finset.range (l.length + 1) : Set ℕ) := by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h
@[simp] theorem card_splits (l : List α) : (splits l).card = l.length + 1 := by
  classical
  rw [splits, Finset.card_image_of_injOn (splits_injOn l), Finset.card_range]
section
variable [AddCommMonoid R]
theorem sum_splits (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits l, f p = ∑ i ∈ Finset.range (l.length+1), f (l.take i, l.drop i) := by
  classical
  exact Finset.sum_image (splits_injOn l)
theorem sum_splits_cons (a : α) (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits (a::l), f p =
      f ([], a::l) + ∑ p ∈ splits l, f (a::p.1, p.2) := by
  rw [sum_splits, sum_splits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp
theorem sum_splits_assoc (l : List α) (f : List α → List α → List α → R) :
    ∑ p ∈ splits l, ∑ q ∈ splits p.1, f q.1 q.2 p.2 =
      ∑ p ∈ splits l, ∑ q ∈ splits p.2, f p.1 q.1 q.2 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons, splits_nil, Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z), ← add_assoc]
end
section
variable [Semiring R]
public instance : Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l, f p.1 * g p.2⟩
theorem mul_apply (f g : Series R α b) (hl : b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l, f p.1 * g p.2 :=
  of_apply _ hl
@[simp] theorem mul_apply_nil (f g : Series R α b) :
    (f * g) [] = f [] * g [] := by simp [mul_apply]
private theorem assoc (f g h : Series R α b) : f * g * h = f * (g * h) := by
  apply Series.ext; intro l hl
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2, Finset.mul_sum]
    simp_rw [mul_assoc]
public def const (r : R) : Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)
@[simp] theorem const_apply_nil (r : R) : (const r : Series R α b) [] = r := by simp [const]
@[simp] theorem const_apply_cons (r : R) (a : α) (l : List α) :
    (const r : Series R α b) (a::l) = 0 := by
  by_cases h : b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h
theorem const_apply (r : R) (l : List α) :
    (const r : Series R α b) l = if l = [] then r else 0 := by cases l <;> simp
@[simp] theorem const_mul_apply (r : R) (f : Series R α b) (l : List α) :
    (const r * f : Series R α b) l = r * f l := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem ([], l) (by simp)]
    · simp
    · rintro ⟨_|_, q⟩ hp hne
      · simp only [mem_splits, List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, mul_zero]
@[simp] theorem mul_const_apply (f : Series R α b) (r : R) (l : List α) :
    (f * const r : Series R α b) l = f l * r := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem (l, []) (by simp)]
    · simp
    · rintro ⟨q, _|_⟩ hp hne
      · simp only [mem_splits, List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, zero_mul]
public instance : One (Series R α b) := ⟨const 1⟩
@[simp] theorem const_zero : const (0 : R) = (0 : Series R α b) := by apply Series.ext; intro l _; simp [const_apply]
@[simp] theorem const_add (r s : R) :
    const (r+s) = (const r + const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem const_one : const (1 : R) = (1 : Series R α b) := rfl
@[simp] theorem const_mul (r s : R) :
    const (r*s) = (const r * const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem one_apply (l : List α) : (1 : Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l
public instance : Semiring (Series R α b) where
  mul_assoc := by exact assoc
  one_mul f := by apply Series.ext; intro _ _; rw [← const_one, const_mul_apply, one_mul]
  mul_one f := by apply Series.ext; intro _ _; rw [← const_one, mul_const_apply, mul_one]
  zero_mul f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  mul_zero f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, add_mul, Finset.sum_add_distrib]
  natCast n := const n
  natCast_zero := by change const _ = _; simp
  natCast_succ n := by change const _ = const _ + _; simp
public def C : R →+* Series R α b where
  toFun := const
  map_add' := const_add
  map_zero' := const_zero
  map_mul' := const_mul
  map_one' := const_one
public instance [CommSemiring S] [Algebra S R] : Algebra S (Series R α b) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := by
    change (const _ * f : Series R α b) = f * const _
    apply Series.ext; intro _ _; rw [const_mul_apply, mul_const_apply, Algebra.commutes]
  smul_def' s f := by
    change _ = (const _ * f : Series R α b)
    apply Series.ext; intro _ _; rw [const_mul_apply, smul_apply, Algebra.smul_def]
theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s) := rfl
@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s : S) (l : List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _
@[simp] theorem natCast_apply (n : ℕ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
public instance [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩
end
public instance [Ring R] : Ring (Series R α b) where
  intCast n := const n
  intCast_ofNat n := by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change const _ = - const _
    apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem intCast_apply [Ring R] (n : ℤ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
section
variable [Semiring R]
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (l : List α) :
    (ofNat(n) : Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l
open scoped Classical in
public def W (l : List α) : Series R α b := of (fun q => if l = q then 1 else 0)
@[simp] theorem W_apply [DecidableEq α] (l q : List α) :
    (W l : Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0 := by
  by_cases h : b.Allows q.length
  · rw [W, of_apply _ h]
    by_cases hl : l = q <;> simp [hl, h]
  · rw [apply_long _ h]; simp [h]
theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  apply Series.ext; intro q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]
@[simp] theorem W_nil : W [] = (1 : Series R α b) := by
  classical
  apply Series.ext; intro q _
  cases q <;> simp
@[simp] theorem W_mul_W (l q : List α) :
    (W l * W q : Series R α b) = W (l ++ q) := by
  classical
  apply Series.ext; intro s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s, if (l,q) = p then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := allows_split hs hp
      simp [h1, h2, Prod.ext_iff, and_comm, ← ite_and]
    _ = _ := by simp [hs]
public def X (a : α) : Series R α b := W [a]
theorem W_singleton (a : α) : (W [a] : Series R α b) = X a := rfl
@[simp] theorem X_apply [DecidableEq α] (a : α) (q : List α) :
    (X a : Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _
@[simp] theorem X_apply_nil (a : α) : (X a : Series R α b) [] = 0 := by
  classical
  simp
theorem W_cons (a : α) (l : List α) : W (a :: l) = (X a * W l : Series R α b) :=
  (W_mul_W [a] l).symm
@[simp] theorem prod_X (l : List α) :
    (l.map X).prod = (W l : Series R α b) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, W_cons]
end
section
variable [CommSemiring R]
public def aug : Series R α b →ₐ[R] R where
  toFun f := f []
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp
theorem aug_apply (f : Series R α b) : aug f = f [] := rfl
@[simp] theorem aug_X (a : α) : aug (X a : Series R α b) = 0 := X_apply_nil _
@[simp] theorem aug_W (l : List α) :
    aug (W l : Series R α b) = if l = [] then 1 else 0 := by
  classical
  simp [aug_apply]
end
section
variable [Semiring R] [Semiring S] [Semiring T]
public def map (φ : R →+* S) : Series R α b →+* Series S α b where
  toFun f := of (fun l => φ (f l))
  map_zero' := by apply Series.ext; intro _ h; simp [h]
  map_one' := by apply Series.ext; intro _ h; simp [h, apply_ite φ]
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_mul' f g := by
    apply Series.ext; intro _ h
    rw [of_apply _ h, mul_apply _ _ h, mul_apply _ _ h, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, of_apply _ (allows_split h hp).1, of_apply _ (allows_split h hp).2]
@[simp] theorem map_apply (φ : R →+* S) (f : Series R α b) (l : List α) :
    map φ f l = φ (f l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h, apply_long _ h, map_zero]
@[simp] theorem map_id (f : Series R α b) : map (.id R) f = f := by apply Series.ext; intro _ _; simp
theorem map_map (ψ : S →+* T) (φ : R →+* S) (f : Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_W (φ : R →+* S) (l : List α) :
    map φ (W l : Series R α b) = W l := by
  classical
  apply Series.ext; intro _ _; simp [apply_ite φ]
@[simp] theorem map_X (φ : R →+* S) (a : α) :
    map φ (X a : Series R α b) = X a := map_W _ _
theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_const (φ : R →+* S) (r : R) :
    map φ (const r : Series R α b) = const (φ r) := by apply Series.ext; intro l _; cases l <;> simp
theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  apply Series.ext; intro l _
  apply h
  rw [← map_apply, ← map_apply, he]
theorem map_surjective {φ : R →+* S} (h : Function.Surjective φ) :
    Function.Surjective (map φ : Series R α b → _) := by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g, ext fun l hl => by rw [map_apply, of_apply _ hl, hg]⟩
end
public def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ : R →ₐ[T] S) : Series R α b →ₐ[T] Series S α b where
  __ := map φ.toRingHom
  toFun := map φ.toRingHom
  commutes' t := by rw [algebraMap_eq, map_const, algebraMap_eq]; simp
@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (f : Series R α b) :
    mapₐ φ f = map φ.toRingHom f := rfl
@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : Series R α b) : aug (map φ f) = φ (aug f) := map_apply _ _ _
variable [CommSemiring R]
public def trunc (h : b ≤ c) : Series R α c →ₐ[R] Series R α b where
  toFun f := of f
  map_zero' := by apply Series.ext; intro _ hl; simp [hl]
  map_one' := by apply Series.ext; intro _ hl; simp [hl]
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl]
  commutes' _ := by apply Series.ext; intro _ hl; simp [hl]
  map_mul' _ _ := by
    apply Series.ext; intro _ hl
    rw [of_apply _ hl, mul_apply _ _ (hl.of_le h), mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1, of_apply _ (allows_split hl hp).2]
@[simp] theorem trunc_apply (h : b ≤ c) (f : Series R α c) (hl : b.Allows l.length) :
    trunc h f l = f l := of_apply _ hl
@[simp] theorem trunc_refl (f : Series R α b) : trunc (le_refl b) f = f := of_get _
@[simp] theorem trunc_trunc {d : Bound} (g : b ≤ c) (h : c ≤ d) (f : Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le g]
@[simp] theorem trunc_of (h : b ≤ c) (f : List α → R) :
    trunc h (of f) = of f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le h]
theorem trunc_surjective (h : b ≤ c) :
    Function.Surjective (trunc h : Series R α c → _) :=
  fun f => ⟨of f, by rw [trunc_of, of_get]⟩
@[simp] theorem trunc_W (h : b ≤ c) (l : List α) :
    trunc h (W l : Series R α c) = W l := trunc_of _ _
@[simp] theorem trunc_X (h : b ≤ c) (a : α) :
    trunc h (X a : Series R α c) = X a := trunc_W _ _
@[simp] theorem trunc_const (h : b ≤ c) (r : R) :
    trunc h (const r : Series R α c) = const r := trunc_of _ _
@[simp] theorem aug_trunc (h : b ≤ c) (f : Series R α c) :
    aug (trunc h f) = aug f := trunc_apply _ _ (by simp)
@[simp] theorem trunc_map [CommSemiring S] (h : b ≤ c) (φ : R →+* S)
    (f : Series R α c) : trunc h (map φ f) = map φ (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]
theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl
public def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)
theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dif_pos (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl
public abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)
theorem cut_ext {f g : Words R α} (h : ∀ n, cut n f = cut n g) : f = g :=
  trunc_ext fun n _ => h n
end Series
end OAI.NumberTheory.Transcendence.Curves
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Series.ext_iff.{_w0,_w1} : ∀ {α : Type _w0} {R : Type _w1} {b : OAI.NumberTheory.Transcendence.Curves.Bound} [inst : Zero.{_w1} R] {f g : OAI.NumberTheory.Transcendence.Curves.Series.{_w1, _w0} R α b}, Eq.{max (_w0 + 1) (_w1 + 1)} f g ↔ ∀ (l : List.{_w0} α), b.Allows (List.length.{_w0} l) → Eq.{_w1 + 1} (OAI.NumberTheory.Transcendence.Curves.Series.get.{_w0, _w1} f l) (OAI.NumberTheory.Transcendence.Curves.Series.get.{_w0, _w1} g l) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}
public def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl
public instance [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm
theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i : Fin (n+1), Fintype.card α ^ i.val := by
  rw [Fintype.card_congr Word.equiv]
  simp
namespace Series
public instance [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm
theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n) := by
  classical
  rw [Fintype.card_congr coeffEquiv, Fintype.card_fun]
section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]
public def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl
@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl
public def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..
@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl
public instance [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm
end
theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)
theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)
section
variable [Semiring R] [Finite α]
public def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)
public instance : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)
@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]
@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]
theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f
theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))
variable {M : Type*} [AddCommMonoid M] [Module R M]
theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe
public def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x
@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩
theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]
end
section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]
theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]
variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx
private theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]
public def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])
@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l
@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]
theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _
end
public def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0
section
variable [Zero R] {f : Series R α b}
@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim
theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)
@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _
theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]
@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩
theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]
end
@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil
namespace OrderGE
variable {f g : Series R α b}
theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]
theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]
theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]
theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl
theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]
variable [Semiring R]
theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h
theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)
theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg
theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf
theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]
end OrderGE
section
variable [Semiring R]
@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]
theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]
end
section
variable [CommSemiring R]
theorem OrderGE.trunc {f : Series R α b} (hf : f.OrderGE n) (h : c ≤ b) :
    (trunc h f).OrderGE n := by
  intro l hl
  by_cases h' : c.Allows l.length
  · rw [trunc_apply _ _ h', hf _ hl]
  · exact apply_long _ h'
theorem trunc_eq_zero (h : Bound.fin n ≤ b) {f : Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1) := by
  constructor
  · intro hf l hl
    have hm : (Bound.fin n).Allows l.length := Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm, hf, zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)
theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n
theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)
theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih
theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)
end
section
variable [Semiring R] [DecidableEq α]
theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp
end
section
variable [CommSemiring R]
public def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_smul' _ _ := by apply Series.ext; intro _ h; simp [h]
@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]
theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]
theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  apply Series.ext; intro l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]
end
section
variable [CommSemiring R] [CommSemiring S] [Finite α]
theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))
theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]
variable [Algebra R S]
omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r
theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h
theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx
theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]
end
section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf
public def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])
theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h
end
section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx
public def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])
@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]
@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _
@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _
@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]
theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])
theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]
omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f
end
section
variable [CommSemiring R] [Finite α]
theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)
theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]
theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]
end
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))
variable [CommRing R]
private theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)
private theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩
theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]
theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)
theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1
@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]
@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
public def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual
@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl
@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property
public instance : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))
@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl
end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Structure.Jordan ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix Polynomial
variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
public def IsSS (A : Matrix n n K) : Prop := Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A)
public def IsUnip (g : GL n K) : Prop := IsNilpotent (g.val - 1)
public def Unipotent (G : Subgroup (GL n K)) : Prop := ∀ ⦃g⦄, g ∈ G → IsUnip g
private abbrev matEnd : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
theorem isSS_iff_exists_annihilator {A : Matrix n n K} :
    IsSS A ↔ ∃ p : K[X], Squarefree p ∧ aeval A p = 0 := by
  change Module.End.IsSemisimple (matEnd A) ↔ _
  constructor
  · intro h
    refine ⟨_, h.minpoly_squarefree, matEnd.injective ?_⟩
    rw [← aeval_algHom_apply, minpoly.aeval, map_zero]
  · rintro ⟨p, hp, h⟩
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
    rw [aeval_algHom_apply, h, map_zero]
theorem isSS_one : IsSS (1 : Matrix n n K) := by
  change Module.End.IsSemisimple (matEnd (1 : Matrix n n K))
  rw [map_one]
  exact Module.End.isSemisimple_id
theorem isUnip_one : IsUnip (1 : GL n K) := by simp [IsUnip]
theorem IsSS.map [PerfectField K] {A : Matrix n n K} (h : IsSS A) (σ : K →+* L) :
    IsSS (A.map σ) := by
  obtain ⟨p, hp, h⟩ := isSS_iff_exists_annihilator.mp h
  have hc : (algebraMap L (Matrix n n L)).comp σ =
      σ.mapMatrix.comp (algebraMap K (Matrix n n K)) := by
    ext a i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite σ]
  refine isSS_iff_exists_annihilator.mpr
    ⟨p.map σ, ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree, ?_⟩
  change aeval (σ.mapMatrix A) _ = _
  rw [← map_aeval_eq_aeval_map hc, h, map_zero]
theorem IsUnip.map {g : GL n K} (h : IsUnip g) (σ : K →+* L) :
    IsUnip (GeneralLinearGroup.map σ g) := by
  have hn := IsNilpotent.map h σ.mapMatrix
  rw [map_sub, map_one] at hn
  exact hn
section Perfect
variable [PerfectField K]
theorem matrix_additive_jordan_exists (A : Matrix n n K) :
    ∃ S : Matrix n n K, IsSS S ∧ IsNilpotent (A - S) ∧ Commute A S := by
  obtain ⟨N, -, S, hSm, hN, hS, h⟩ := Module.End.exists_isNilpotent_isSemisimple
    (f := matEnd A)
  have hNS : matEnd A - S = N := sub_eq_iff_eq_add.mpr h
  refine ⟨matEnd.symm S, ?_, ?_, ?_⟩
  · change Module.End.IsSemisimple (matEnd (matEnd.symm S))
    simpa only [AlgEquiv.apply_symm_apply] using hS
  · rw [← hNS] at hN
    simpa using hN.map matEnd.symm
  · have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hSm (.refl _)
    simpa using hc.map matEnd.symm
theorem matrix_additive_jordan_unique {A S T : Matrix n n K}
    (hs : IsSS S) (hns : IsNilpotent (A - S)) (hcs : Commute A S)
    (ht : IsSS T) (hnt : IsNilpotent (A - T)) (hct : Commute A T) : S = T := by
  apply matEnd.injective
  refine (Module.End.isNilpotent_isSemisimple_unique (hns.map matEnd) hs (hnt.map matEnd) ht
    ((hcs.sub_left (.refl _)).map matEnd) ((hct.sub_left (.refl _)).map matEnd) ?_).2
  simp
theorem exists_ssPart (g : GL n K) :
    ∃ s : GL n K, IsSS s.val ∧ IsNilpotent (g.val - s.val) ∧ Commute g s := by
  obtain ⟨S, hs, hn, hc⟩ := matrix_additive_jordan_exists g.val
  have hu : IsUnit S := by
    have := hn.neg.isUnit_add_right_of_commute g.isUnit
      (((Commute.refl _).sub_left hc.symm).neg_left)
    simpa using this
  exact ⟨hu.unit, hs, hn, Commute.units_val_iff.mp hc⟩
public def ssPart (g : GL n K) : GL n K := (exists_ssPart g).choose
public def uPart (g : GL n K) : GL n K := (ssPart g)⁻¹ * g
theorem isSS_ssPart (g : GL n K) : IsSS (ssPart g).val :=
  (exists_ssPart g).choose_spec.1
theorem isNilpotent_sub_ssPart (g : GL n K) : IsNilpotent (g.val - (ssPart g).val) :=
  (exists_ssPart g).choose_spec.2.1
theorem commute_ssPart (g : GL n K) : Commute g (ssPart g) :=
  (exists_ssPart g).choose_spec.2.2
theorem isUnip_uPart (g : GL n K) : IsUnip (uPart g) := by
  have := (((commute_ssPart g).symm.units_val.sub_right (.refl _)).units_inv_left).isNilpotent_mul_left
    (isNilpotent_sub_ssPart g)
  simpa [mul_sub, IsUnip, uPart] using this
theorem commute_parts (g : GL n K) : Commute (ssPart g) (uPart g) :=
  (Commute.refl _).inv_right.mul_right (commute_ssPart g).symm
theorem ssPart_mul_uPart (g : GL n K) : ssPart g * uPart g = g := mul_inv_cancel_left _ _
theorem jordan_unique {g s u : GL n K} (hs : IsSS s.val) (hu : IsUnip u) (h : Commute s u)
    (he : s * u = g) :
    ssPart g = s ∧ uPart g = u := by
  subst g
  have he : ssPart (s * u) = s := by
    apply Units.ext
    refine matrix_additive_jordan_unique (isSS_ssPart _) (isNilpotent_sub_ssPart _)
      (commute_ssPart _).units_val hs ?_ (((Commute.refl _).mul_left h.symm).units_val)
    simpa [mul_sub] using (h.units_val.sub_right (.one_right _)).isNilpotent_mul_left hu
  exact ⟨he, by rw [uPart, he, inv_mul_cancel_left]⟩
theorem IsSS.ssPart_eq {g : GL n K} (h : IsSS g.val) :
    ssPart g = g :=
  (jordan_unique h isUnip_one (.one_right _) (mul_one _)).1
theorem IsUnip.ssPart_eq {g : GL n K} (h : IsUnip g) :
    ssPart g = 1 :=
  (jordan_unique (g := g) (s := 1) isSS_one h (.one_left _) (one_mul _)).1
theorem IsUnip.eq_one_of_isSS {g : GL n K} (h : IsUnip g) (hs : IsSS g.val) :
    g = 1 :=
  hs.ssPart_eq.symm.trans h.ssPart_eq
theorem ssPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    ssPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (ssPart g) := by
  refine (jordan_unique (s := GeneralLinearGroup.map σ (ssPart g))
    ((isSS_ssPart g).map σ) ((isUnip_uPart g).map σ)
    ((commute_parts g).map (GeneralLinearGroup.map σ)) ?_).1
  rw [← map_mul, ssPart_mul_uPart]
theorem uPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    uPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (uPart g) := by
  rw [uPart, uPart, map_mul, map_inv, ssPart_map]
end Perfect
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Structure.NilExp ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
namespace NilSeries
open PowerSeries
private lemma deriv_eq_imp_eq {f g : ℚ⟦X⟧}
    (h0 : constantCoeff f = constantCoeff g)
    (hd : PowerSeries.derivative ℚ f = PowerSeries.derivative ℚ g) : f = g := by
  ext n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have h := congrArg (coeff n) hd
    simp only [coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0) h
private lemma one_add_X_mul_deriv_log :
    (1 + X : ℚ⟦X⟧) * PowerSeries.derivative ℚ (log ℚ) = 1 := by
  rw [deriv_log]
  ext n
  cases n with
  | zero => simp [add_mul, coeff_one]
  | succ n =>
    simp [add_mul, coeff_one, coeff_succ_X_mul, pow_succ]
private lemma constCoeff_subst_zero {f g : ℚ⟦X⟧} (hg : HasSubst g) (hg0 : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  change MvPowerSeries.constantCoeff (f.subst g) = constantCoeff f
  rw [constantCoeff_subst hg, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff (g ^ d) = 0 := by
      change constantCoeff (g ^ d) = 0
      rw [map_pow, hg0, zero_pow hd]
    rw [hpow, smul_zero]
private theorem log_exp : (log ℚ).subst (exp ℚ - 1) = X := by
  have hg0 : constantCoeff (exp ℚ - 1) = 0 := by
    rw [map_sub, constantCoeff_exp, map_one, sub_self]
  have hg : HasSubst (exp ℚ - 1) := HasSubst.of_constantCoeff_zero hg0
  have h1 : (exp ℚ) * (PowerSeries.derivative ℚ (log ℚ)).subst (exp ℚ - 1) = 1 := by
    have hs := congrArg (substAlgHom hg) one_add_X_mul_deriv_log
    simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at hs
    simpa [add_sub_cancel] using hs
  apply deriv_eq_imp_eq
  · rw [constCoeff_subst_zero hg hg0, constantCoeff_log, constantCoeff_X]
  · rw [derivative_subst hg, map_sub, derivative_exp, (PowerSeries.derivative ℚ).map_one_eq_zero,
        sub_zero, mul_comm, h1, derivative_X]
private theorem exp_log : (exp ℚ - 1).subst (log ℚ) = X := by
  have hlog : HasSubst (log ℚ) := HasSubst.log
  have h : (exp ℚ).subst (log ℚ) = 1 + X := by
    set f : ℚ⟦X⟧ := (exp ℚ).subst (log ℚ)
    have hode : (1 + X : ℚ⟦X⟧) * PowerSeries.derivative ℚ f = f := by
      have hd : PowerSeries.derivative ℚ f = f * PowerSeries.derivative ℚ (log ℚ) := by
        simpa [f, derivative_exp] using derivative_subst hlog (f := exp ℚ)
      rw [hd, ← mul_assoc, mul_comm (1 + X), mul_assoc, one_add_X_mul_deriv_log, mul_one]
    have hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f = (1 - (n : ℚ)) * coeff n f := by
      intro n
      have hc := congrArg (coeff n) hode
      cases n with
      | zero =>
        simp only [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative] at hc
        simpa using hc
      | succ m =>
        simp only [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative] at hc
        push_cast at hc ⊢
        linarith
    have hc0 : coeff 0 f = 1 := by
      rw [coeff_zero_eq_constantCoeff]
      rw [constCoeff_subst_zero hlog constantCoeff_log, constantCoeff_exp]
    have hc1 : coeff 1 f = 1 := by
      have h0 := hrec 0; rw [hc0] at h0; norm_num at h0; exact h0
    have hcge : ∀ k : ℕ, coeff (k + 2) f = 0 := by
      intro k
      induction k with
      | zero =>
        have h1 := hrec 1; rw [hc1] at h1; norm_num at h1; exact h1
      | succ m ih =>
        have hm := hrec (m + 2); rw [ih, mul_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left (by positivity)
    ext n
    rcases n with _ | _ | k
    · simp [hc0]
    · simp [hc1]
    · simp [hcge k, coeff_one, coeff_X]
  rw [subst_sub hlog, h, ← coe_substAlgHom hlog, map_one, add_sub_cancel_left]
variable {A : Type*} [Ring A] [Algebra ℚ A] {a : A}
private theorem exists_hom (h : IsNilpotent a) :
    ∃ f : ℚ⟦X⟧ →ₐ[ℚ] A, f X = a := by
  obtain ⟨m, hm⟩ := h
  have ht (p : Polynomial ℚ) :
      Polynomial.aeval a (trunc (m+2) (p : ℚ⟦X⟧)) = Polynomial.aeval a p := by
    have hd : Polynomial.X ^ (m+2) ∣ trunc (m+2) (p : ℚ⟦X⟧) - p :=
      Polynomial.X_pow_dvd_iff.mpr fun i hi => by simp [coeff_trunc, hi]
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X,
      pow_add, hm, zero_mul, zero_mul]
  let f : ℚ⟦X⟧ →ₐ[ℚ] A := {
    toFun x := Polynomial.aeval a (trunc (m+2) x)
    map_one' := by rw [trunc_one, map_one]
    map_zero' := by rw [map_zero, map_zero]
    map_add' := by intros; rw [map_add, map_add]
    map_mul' := by
      intro x y
      rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ht, map_mul]
    commutes' := by
      intro q
      change Polynomial.aeval a (trunc _ (C q)) = _
      rw [trunc_C, Polynomial.aeval_C]
  }
  refine ⟨f, ?_⟩
  change Polynomial.aeval a (trunc _ X) = _
  rw [trunc_X, Polynomial.aeval_X]
private theorem hom_eq_sum (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) (s : ℚ⟦X⟧) :
    f s = ∑ i ∈ Finset.range n, coeff i s • f X ^ i := by
  let t := ∑ i ∈ Finset.range n, coeff i s • (X : ℚ⟦X⟧) ^ i
  have hd : X ^ n ∣ s - t := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [t, coeff_X_pow, hi]
  have h : f s = f t := by
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, hn, zero_mul]
  rw [h]
  simp [t]
private theorem hom_exp (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (exp ℚ) = IsNilpotent.exp (f X) := by
  obtain ⟨n, hn⟩ := h
  rw [hom_eq_sum f hn, IsNilpotent.exp_eq_sum hn]
  simp [coeff_exp]
public def logOnePlus (a : A) : A :=
  ∑ i ∈ Finset.range (nilpotencyClass a), ((-1 : ℚ) ^ (i+1) / i) • a ^ i
private theorem hom_log_aux (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) :
    f (log ℚ) = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • f X ^ i := by
  rw [hom_eq_sum f hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = 0 <;> simp [h]
private theorem hom_log (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (log ℚ) = logOnePlus (f X) :=
  hom_log_aux f (pow_nilpotencyClass h)
theorem logOnePlus_eq_sum {n : ℕ} (hn : a ^ n = 0) :
    logOnePlus a = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • a ^ i := by
  have h : IsNilpotent a := ⟨n, hn⟩
  obtain ⟨f, rfl⟩ := exists_hom h
  rw [← hom_log f h, hom_log_aux f hn]
theorem isNilpotent_log (h : IsNilpotent a) : IsNilpotent (logOnePlus a) := by
  obtain ⟨f, rfl⟩ := exists_hom h
  obtain ⟨s, hs⟩ := X_dvd_iff.mpr (constantCoeff_log (A := ℚ))
  rw [← hom_log f h, hs, map_mul]
  exact ((Commute.all X s).map f).isNilpotent_mul_right h
theorem logOnePlus_exp_sub_one (h : IsNilpotent a) :
    logOnePlus (IsNilpotent.exp a - 1) = a := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.exp_sub_one)
  have hg : g X = IsNilpotent.exp (f X) - 1 := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, map_sub, map_one, hom_exp f h]
  rw [← hg, ← hom_log g (hg.symm ▸ h.isNilpotent_exp_sub_one)]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, log_exp]
theorem exp_logOnePlus (h : IsNilpotent a) :
    IsNilpotent.exp (logOnePlus a) = a + 1 := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.log)
  have hg : g X = logOnePlus (f X) := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, hom_log f h]
  rw [← hg, ← hom_exp g (hg.symm ▸ isNilpotent_log h), ← sub_eq_iff_eq_add, ← map_one g,
    ← map_sub]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, exp_log]
end NilSeries
open Matrix
variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
variable {X Y : Matrix n n K} {g h : GL n K}
theorem isNilpotent_iff_pow_card : IsNilpotent X ↔ X ^ Fintype.card n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨_, h⟩⟩
  have he := X.aeval_self_charpoly
  rw [sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero,
    map_pow, Polynomial.aeval_X] at he
  exact he
variable [CharZero K] [CharZero L]
open Classical in
public def nilExp (X : Matrix n n K) : GL n K :=
  if h : IsNilpotent X then h.isUnit_exp.unit else 1
public def nilLog (g : GL n K) : Matrix n n K :=
  ∑ i ∈ Finset.range (Fintype.card n),
    ((-1 : ℚ) ^ (i+1) / i) • (g.val - 1) ^ i
theorem nilExp_val (hX : IsNilpotent X) : (nilExp X).val = IsNilpotent.exp X := by
  rw [nilExp, dif_pos hX, IsUnit.unit_spec]
theorem nilExp_val_sum (hX : IsNilpotent X) :
    (nilExp X).val =
      ∑ i ∈ Finset.range (Fintype.card n), (i.factorial : ℚ)⁻¹ • X ^ i :=
  (nilExp_val hX).trans (IsNilpotent.exp_eq_sum (isNilpotent_iff_pow_card.mp hX))
theorem isUnip_nilExp (X : Matrix n n K) : IsUnip (nilExp X) := by
  by_cases h : IsNilpotent X
  · rw [IsUnip, nilExp_val h]
    exact h.isNilpotent_exp_sub_one
  · rw [nilExp, dif_neg h]
    exact isUnip_one
theorem nilLog_eq (hg : IsUnip g) :
    nilLog g = NilSeries.logOnePlus (g.val - 1) :=
  (NilSeries.logOnePlus_eq_sum (isNilpotent_iff_pow_card.mp hg)).symm
theorem isNilpotent_nilLog (hg : IsUnip g) : IsNilpotent (nilLog g) := by
  rw [nilLog_eq hg]
  exact NilSeries.isNilpotent_log hg
theorem nilLog_nilExp (hX : IsNilpotent X) : nilLog (nilExp X) = X := by
  rw [nilLog_eq (isUnip_nilExp X), nilExp_val hX]
  exact NilSeries.logOnePlus_exp_sub_one hX
theorem nilExp_nilLog (hg : IsUnip g) : nilExp (nilLog g) = g := by
  apply Units.ext
  rw [nilExp_val (isNilpotent_nilLog hg), nilLog_eq hg,
    NilSeries.exp_logOnePlus hg, sub_add_cancel]
@[simp]
theorem nilExp_zero : nilExp (0 : Matrix n n K) = 1 := by
  apply Units.ext
  rw [nilExp_val IsNilpotent.zero, IsNilpotent.exp_zero]
  rfl
@[simp]
theorem nilLog_one : nilLog (1 : GL n K) = 0 := by
  rw [← nilExp_zero, nilLog_nilExp IsNilpotent.zero]
theorem nilExp_add (hX : IsNilpotent X) (hY : IsNilpotent Y) (h : Commute X Y) :
    nilExp (X + Y) = nilExp X * nilExp Y := by
  apply Units.ext
  rw [nilExp_val (h.isNilpotent_add hX hY), Units.val_mul, nilExp_val hX, nilExp_val hY]
  exact IsNilpotent.exp_add_of_commute h hX hY
theorem nilExp_neg (X : Matrix n n K) :
    nilExp (-X) = (nilExp X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  by_cases h : IsNilpotent X
  · rw [← nilExp_add h.neg h (.neg_left (.refl _)), neg_add_cancel, nilExp_zero]
  · simp [nilExp, h]
theorem nilExp_add_smul (hX : IsNilpotent X) (s t : K) :
    nilExp ((s+t) • X) = nilExp (s • X) * nilExp (t • X) := by
  rw [add_smul]
  exact nilExp_add (hX.smul _) (hX.smul _) (((Commute.refl _).smul_left _).smul_right _)
theorem nilExp_natCast_smul (hX : IsNilpotent X) (m : ℕ) :
    nilExp ((m : K) • X) = nilExp X ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, nilExp_add_smul hX, ih, one_smul, pow_succ]
theorem commute_nilLog (h : Commute X g.val) : Commute X (nilLog g) :=
  Commute.sum_right _ _ _ fun _ _ =>
    ((h.sub_right (.one_right _)).pow_right _).smul_right _
theorem commute_nilExp (h : Commute X Y) : Commute X (nilExp Y).val := by
  by_cases hY : IsNilpotent Y
  · rw [nilExp_val_sum hY]
    exact Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _
  · rw [nilExp, dif_neg hY]
    exact Commute.one_right _
theorem nilLog_mul (hg : IsUnip g) (hh : IsUnip h) (hc : Commute g h) :
    nilLog (g * h) = nilLog g + nilLog h := by
  have he := commute_nilLog (commute_nilLog hc.symm.units_val).symm
  have h₁ := isNilpotent_nilLog hg
  have h₂ := isNilpotent_nilLog hh
  have heq := nilExp_add h₁ h₂ he
  rw [nilExp_nilLog hg, nilExp_nilLog hh] at heq
  rw [← heq]
  exact nilLog_nilExp (he.isNilpotent_add h₁ h₂)
theorem nilLog_inv (hg : IsUnip g) : nilLog g⁻¹ = -nilLog g := by
  have he := nilExp_neg (nilLog g)
  rw [nilExp_nilLog hg] at he
  rw [← he, nilLog_nilExp (isNilpotent_nilLog hg).neg]
section Map
variable (f : Matrix n n K →+* Matrix n n L)
theorem map_nilLog (g : GL n K) :
    f (nilLog g) = nilLog (Units.map f.toMonoidHom g) := by
  simp [nilLog, map_rat_smul]
theorem map_nilExp (hf : Function.Injective f) (X : Matrix n n K) :
    Units.map f.toMonoidHom (nilExp X) = nilExp (f X) := by
  by_cases h : IsNilpotent X
  · apply Units.ext
    change f (nilExp X).val = _
    rw [nilExp_val h, nilExp_val (h.map f)]
    exact h.map_exp f
  · have h' : ¬ IsNilpotent (f X) := by
      rintro ⟨k, hk⟩
      exact h ⟨k, hf (by rw [map_pow, hk, map_zero])⟩
    simp [nilExp, h, h']
end Map
theorem nilLog_map (σ : K →+* L) (g : GL n K) :
    nilLog (GeneralLinearGroup.map σ g) = (nilLog g).map σ :=
  (map_nilLog σ.mapMatrix g).symm
theorem nilExp_map (σ : K →+* L) (X : Matrix n n K) :
    nilExp (X.map σ) = GeneralLinearGroup.map σ (nilExp X) :=
  (map_nilExp σ.mapMatrix (Matrix.map_injective σ.injective) X).symm
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsExp ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Series
variable {α β R S : Type*} {b c : Bound} {m n : ℕ}
variable [CommRing R] [CommRing S]
public def antipode : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => (-1)^l.length * f l.reverse)
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl, mul_add]
  map_smul' _ _ := by apply Series.ext; intro _ hl; simp [hl, mul_left_comm]
@[simp] theorem antipode_apply (f : Series R α b) (l : List α) :
    antipode f l = (-1)^l.length * f l.reverse := by
  by_cases hl : b.Allows l.length
  · exact of_apply (fun l => (-1)^l.length * f l.reverse) hl
  · rw [apply_long _ hl, apply_long _ (by simpa), mul_zero]
@[simp] theorem aug_antipode (f : Series R α b) :
    aug (antipode f) = aug f := by simp [aug_apply]
@[simp] theorem antipode_one : antipode (1 : Series R α b) = 1 := by
  apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem antipode_const (r : R) :
    antipode (const r : Series R α b) = const r := by
  apply Series.ext; intro l _; cases l <;> simp [const_apply]
@[simp] theorem antipode_antipode (f : Series R α b) :
    antipode (antipode f) = f := by
  apply Series.ext; intro _ _; simp [← mul_assoc, ← mul_pow]
@[simp] theorem antipode_W (l : List α) :
    antipode (W l : Series R α b) = ((-1 : R)^l.length) • W l.reverse := by
  classical
  apply Series.ext; intro q hq
  by_cases h : l = q.reverse
  · subst l; simp [hq]
  · have : l.reverse ≠ q := by rintro rfl; simp at h
    simp [h, this]
@[simp] theorem antipode_X (a : α) :
    antipode (X a : Series R α b) = - X a := by simp [X]
omit [CommRing R] in
theorem sum_splits_reverse [AddCommMonoid R] (l : List α)
    (f : List α × List α → R) :
    ∑ p ∈ splits l.reverse, f p = ∑ p ∈ splits l, f (p.2.reverse, p.1.reverse) := by
  symm
  let g : List α × List α → List α × List α := fun p => (p.2.reverse, p.1.reverse)
  refine Finset.sum_nbij' g g ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · simp [g]
  · simp [g]
@[simp] theorem antipode_mul (f g : Series R α b) :
    antipode (f*g) = antipode g * antipode f := by
  apply Series.ext; intro l hl
  have hr : b.Allows l.reverse.length := by simpa
  rw [antipode_apply, mul_apply _ _ hr, mul_apply _ _ hl, sum_splits_reverse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [antipode_apply, antipode_apply, ← split_lengths hp, pow_add]
  dsimp
  ac_rfl
@[simp] theorem antipode_pow (f : Series R α b) (n : ℕ) :
    antipode (f^n) = antipode f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul, ih, pow_succ']
@[simp] theorem trunc_antipode (h : c ≤ b) (f : Series R α b) :
    trunc h (antipode f) = antipode (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]
@[simp] theorem map_antipode (φ : R →+* S) (f : Series R α b) :
    map φ (antipode f) = antipode (map φ f) := by apply Series.ext; intro _ _; simp
public def pos : Series R α b →ₗ[R] Series R α b :=
  LinearMap.id - (Algebra.linearMap R (Series R α b)).comp aug.toLinearMap
theorem pos_eq (f : Series R α b) : pos f = f - const (aug f) := rfl
@[simp] theorem aug_pos (f : Series R α b) : aug (pos f) = 0 := by
  simp [aug_apply, pos_eq]
@[simp] theorem pos_of_aug_zero {f : Series R α b} (hf : aug f = 0) : pos f = f := by
  simp [pos_eq, hf]
theorem pos_of_aug_one {f : Series R α b} (hf : aug f = 1) : pos f = f - 1 := by
  simp [pos_eq, hf]
@[simp] theorem pos_one : pos (1 : Series R α b) = 0 := by simp [pos_eq]
@[simp] theorem trunc_pos (h : c ≤ b) (f : Series R α b) :
    trunc h (pos f) = pos (trunc h f) := by simp [pos_eq]
@[simp] theorem map_pos (φ : R →+* S) (f : Series R α b) :
    map φ (pos f) = pos (map φ f) := by simp [pos_eq]
@[simp] theorem subst_pos [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) :
    subst x hx (pos f) = pos (subst x hx f) := by simp [pos_eq]
@[simp] theorem antipode_pos (f : Series R α b) :
    antipode (pos f) = pos (antipode f) := by simp [pos_eq]
public def univariate (a : ℕ → R) (f : Series R α b) : Series R α b :=
  of (fun l => (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l)
theorem univariate_apply (a : ℕ → R) (f : Series R α b) (l : List α) :
    univariate a f l =
      (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l := by
  by_cases hl : b.Allows l.length
  · rw [univariate, of_apply _ hl]
  · rw [apply_long _ hl, apply_long _ hl]
theorem univariate_fin (a : ℕ → R) (f : TWords R α n) :
    univariate a f = ∑ i ∈ Finset.range (n+1), a i • (pos f)^i := by
  apply Series.ext; intro l hl
  rw [univariate_apply, sum_apply, sum_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun i _ hi => ?_
  exact (orderGE_pow (aug_pos f) i).smul (a i) l (by simpa [Nat.lt_succ_iff] using hi)
@[simp] theorem aug_univariate (a : ℕ → R) (f : Series R α b) :
    aug (univariate a f) = a 0 := by simp [aug_apply, univariate_apply]
@[simp] theorem trunc_univariate (h : c ≤ b) (a : ℕ → R) (f : Series R α b) :
    trunc h (univariate a f) = univariate a (trunc h f) := by
  apply Series.ext; intro l hl
  rw [trunc_apply _ _ hl, univariate_apply, univariate_apply, ← trunc_apply h _ hl]
  simp only [map_sum, map_smul, map_pow, trunc_pos]
theorem map_univariate (φ : R →+* S) (a : ℕ → R) (f : Series R α b) :
    map φ (univariate a f) = univariate (fun i => φ (a i)) (map φ f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin, map_smul_coeff]
@[simp] theorem antipode_univariate (a : ℕ → R) (f : Series R α b) :
    antipode (univariate a f) = univariate a (antipode f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin]
@[simp] theorem subst_univariate [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (a : ℕ → R) (f : Series R α b) :
    subst x hx (univariate a f) = univariate a (subst x hx f) := by
  apply trunc_ext
  intro n h
  simp [trunc_subst, univariate_fin]
theorem commute_univariate {f g : Series R α b} (h : Commute f g) (a : ℕ → R) :
    Commute f (univariate a g) := by
  change f * univariate a g = univariate a g * f
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, univariate_fin]
  have hp : Commute (trunc hn f) (pos (trunc hn g)) :=
    (h.map (trunc hn)).sub_right (Algebra.commutes (aug (trunc hn g)) _).symm
  change Commute (trunc hn f) (∑ i ∈ Finset.range (n+1), a i • (pos (trunc hn g))^i)
  exact Commute.sum_right _ _ _ (fun i _ => (hp.pow_right i).smul_right (a i))
variable [Algebra ℚ R] [Algebra ℚ S]
public def exp (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R (i.factorial : ℚ)⁻¹) f
public def log (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R ((-1 : ℚ)^(i+1) / i)) f
@[simp] theorem aug_exp (f : Series R α b) : aug (exp f) = 1 := by simp [exp]
@[simp] theorem aug_log (f : Series R α b) : aug (log f) = 0 := by simp [log]
@[simp] theorem trunc_exp (h : c ≤ b) (f : Series R α b) :
    trunc h (exp f) = exp (trunc h f) := trunc_univariate ..
@[simp] theorem subst_exp [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (exp f) = exp (subst x hx f) := subst_univariate ..
@[simp] theorem antipode_exp (f : Series R α b) :
    antipode (exp f) = exp (antipode f) := antipode_univariate ..
theorem commute_exp {f g : Series R α b} (h : Commute f g) :
    Commute f (exp g) := commute_univariate h _
@[simp] theorem map_exp (φ : R →+* S) (f : Series R α b) :
    map φ (exp f) = exp (map φ f) := by
  simp [exp, map_univariate, RingHom.map_rat_algebraMap]
@[simp] theorem trunc_log (h : c ≤ b) (f : Series R α b) :
    trunc h (log f) = log (trunc h f) := trunc_univariate ..
@[simp] theorem subst_log [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (log f) = log (subst x hx f) := subst_univariate ..
@[simp] theorem antipode_log (f : Series R α b) :
    antipode (log f) = log (antipode f) := antipode_univariate ..
theorem commute_log {f g : Series R α b} (h : Commute f g) :
    Commute f (log g) := commute_univariate h _
@[simp] theorem map_log (φ : R →+* S) (f : Series R α b) :
    map φ (log f) = log (map φ f) := by
  simp [log, map_univariate, RingHom.map_rat_algebraMap]
theorem exp_fin (f : TWords R α n) :
    exp f = ∑ i ∈ Finset.range (n+1), (i.factorial : ℚ)⁻¹ • (pos f)^i := by
  simp [exp, univariate_fin]
theorem log_fin (f : TWords R α n) :
    log f = ∑ i ∈ Finset.range (n+1), ((-1 : ℚ)^(i+1)/i) • (pos f)^i := by
  simp [log, univariate_fin]
omit [Algebra ℚ R] in
theorem nilpotent_pos (f : TWords R α n) : IsNilpotent (pos f) :=
  ⟨_, pow_eq_zero (aug_pos f)⟩
theorem exp_eq_nilpotent_exp_pos (f : TWords R α n) :
    exp f = IsNilpotent.exp (pos f) := by
  rw [exp_fin, IsNilpotent.exp_eq_sum (pow_eq_zero (aug_pos f))]
theorem exp_eq_nilpotent_exp {f : TWords R α n} (hf : aug f = 0) :
    exp f = IsNilpotent.exp f := by rw [exp_eq_nilpotent_exp_pos, pos_of_aug_zero hf]
open Groups.NilSeries
private theorem log_eq_nil_pos (f : TWords R α n) :
    log f = logOnePlus (pos f) := by
  rw [log_fin, logOnePlus_eq_sum (pow_eq_zero (aug_pos f))]
theorem log_exp_eq (f : Series R α b) : log (exp f) = pos f := by
  refine trunc_ext fun n h => ?_
  rw [trunc_log, trunc_exp, trunc_pos, log_eq_nil_pos, pos_of_aug_one (aug_exp _),
      exp_eq_nilpotent_exp_pos, logOnePlus_exp_sub_one (nilpotent_pos _)]
theorem exp_log_eq (f : Series R α b) : exp (log f) = pos f + 1 := by
  refine trunc_ext fun n h => ?_
  rw [trunc_exp, trunc_log, map_add, trunc_pos, map_one, exp_eq_nilpotent_exp (aug_log _),
      log_eq_nil_pos, exp_logOnePlus (nilpotent_pos _)]
@[simp] theorem log_exp {f : Series R α b} (hf : aug f = 0) :
    log (exp f) = f := (log_exp_eq _).trans (pos_of_aug_zero hf)
@[simp] theorem exp_log {f : Series R α b} (hf : aug f = 1) :
    exp (log f) = f := by rw [exp_log_eq, pos_of_aug_one hf, sub_add_cancel]
@[simp] theorem exp_zero : exp (0 : Series R α b) = 1 := by
  refine trunc_ext fun _ _ => ?_
  rw [trunc_exp, map_zero, map_one, exp_eq_nilpotent_exp (map_zero _), IsNilpotent.exp_zero]
@[simp] theorem log_one : log (1 : Series R α b) = 0 := by
  rw [← exp_zero, log_exp (map_zero _)]
omit [Algebra ℚ R] in
theorem commute_pos {f g : Series R α b} (h : Commute f g) :
    Commute f (pos g) := h.sub_right (Algebra.commutes (aug g) _).symm
theorem exp_add {f g : Series R α b} (h : Commute f g) :
    exp (f+g) = exp f * exp g := by
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, trunc_exp, trunc_exp, trunc_exp, map_add,
      exp_eq_nilpotent_exp_pos, exp_eq_nilpotent_exp_pos,
      exp_eq_nilpotent_exp_pos, map_add]
  exact IsNilpotent.exp_add_of_commute
    (commute_pos (commute_pos (h.symm.map (trunc hn))).symm)
    (nilpotent_pos _) (nilpotent_pos _)
@[simp] theorem inverse_exp (f : Series R α b) :
    Ring.inverse (exp f) = exp (-f) := by
  refine left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ (isUnit_of_aug_one (aug_exp f))) ?_
  rw [← exp_add (Commute.refl f).neg_right, add_neg_cancel, exp_zero]
theorem log_mul {f g : Series R α b} (hf : aug f = 1) (hg : aug g = 1)
    (h : Commute f g) :
    log (f*g) = log f + log g := by
  have hc := commute_log (commute_log h.symm).symm
  have he := exp_add hc
  rw [exp_log hf, exp_log hg] at he
  rw [← he, log_exp (by simp)]
@[simp] theorem log_inverse {f : Series R α b} (hf : aug f = 1) :
    log (Ring.inverse f) = -log f := by
  conv_lhs => rw [← exp_log hf, inverse_exp, log_exp (by simp)]
theorem exp_nsmul (n : ℕ) (f : Series R α b) :
    exp (n • f) = exp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, exp_add ((Commute.refl f).smul_left _), ih, pow_succ]
theorem log_pow {f : Series R α b} (hf : aug f = 1) (n : ℕ) :
    log (f^n) = n • log f := by
  conv_lhs => rw [← exp_log hf, ← exp_nsmul, log_exp (by simp)]
@[simp] theorem exp_apply_singleton (f : Series R α b) (i : α) :
    exp f [i] = f [i] := by
  rw [exp, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]
@[simp] theorem log_apply_singleton (f : Series R α b) (i : α) :
    log f [i] = f [i] := by
  rw [log, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]
omit [Algebra ℚ R] in
theorem X_pow (i : α) (n : ℕ) :
    (X i : Series R α b)^n = W (List.replicate n i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, W_cons]
omit [Algebra ℚ R] in
theorem univariate_smul_X_apply [DecidableEq α]
    (a : ℕ → R) (r : R) (i : α) (l : List α) :
    univariate a (r • X i : Series R α b) l =
      if List.replicate l.length i = l ∧ b.Allows l.length then
        a l.length * r^l.length
      else 0 := by
  rw [univariate_apply, pos_of_aug_zero (by simp), sum_apply,
      Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp [smul_pow, X_pow]
  · intro j _ hj
    have : List.replicate j i ≠ l := by rintro rfl; simp at hj
    simp [smul_pow, X_pow, this]
omit [Algebra ℚ R] in
theorem univariate_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) (a : ℕ → R) :
    u * univariate a f = univariate a g * u := by
  have hp : SemiconjBy u (pos f) (pos g) := by
    rw [pos_eq, pos_eq, ha]
    exact SemiconjBy.sub_right h (Algebra.commutes (aug g) u).symm
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, trunc_univariate,
      univariate_fin, univariate_fin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← trunc_pos, ← trunc_pos,
      ((hp.map (trunc hn)).pow_right i).eq]
theorem exp_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * exp f = exp g * u := univariate_intertwine h ha _
theorem log_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * log f = log g * u := univariate_intertwine h ha _
end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
public def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k
public def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)
public def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m
public def digit (b : Bool) : ℕ := if b then 2 else 3
public def digits (w : List Bool) : List ℕ := w.map digit
public def weight (w : List Bool) : ℕ := (digits w).sum
public def hoffman (w : List Bool) : ℂ := mzv (digits w)
public def Lyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v
public abbrev Multi := {w : List Bool // Lyndon w ∧ 2 ≤ w.count false}
public def genS : ℕ ⊕ Multi → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => hoffman w.1
public def generators : Option (ℕ ⊕ Multi) → ℂ
  | none => (Real.pi : ℂ) ^ 2
  | some j => genS j
public def generatorsWeight : Option (ℕ ⊕ Multi) → ℕ
  | none => 2
  | some (.inl n) => 2 * n + 3
  | some (.inr w) => weight w.1
variable (E : Type*) [Field E] [Algebra E ℂ]
public def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}
public def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}
public def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)
public def FreeGeneratorsOver : Prop :=
  AlgebraicIndependent E generators ∧
  mzvAlgebra E = Algebra.adjoin E (Set.range generators) ∧
  ∀ n, mzvSpace E n =
    Submodule.span E
      ((fun d : Option (ℕ ⊕ Multi) →₀ ℕ => d.prod (fun i k => generators i ^ k)) ''
        {d | d.sum (fun i k => generatorsWeight i * k) = n})
public def PiOddIndependent : Prop :=
  AlgebraicIndependent qbar
    (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))
public def HoffmanBasis : Prop :=
  HoffmanBasisOver ℚ ∧ HoffmanBasisOver qbar
public def FreeGenerators : Prop :=
  FreeGeneratorsOver ℚ ∧ FreeGeneratorsOver qbar
public def MZVTranscendence : Prop :=
  ∀ s, Admissible s → s ≠ [] → Transcendental qbar (mzv s : ℂ)
public def MZVSeries : Prop :=
  (∀ s, Admissible s → Summable (mzvTerm s)) ∧
  mzv [] = 1 ∧
  ∀ n : ℕ, 2 ≤ n → (mzv [n] : ℂ) = riemannZeta n
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZ ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Filter Topology
public def RegAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = z ∧
    Tendsto (fun t => f t - p.eval (Real.log (1 - t) : ℂ)) (𝓝[<] 1) (𝓝 0)
public structure IsKZPath (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) : Prop where
  nil {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : F [] t = 1
  deriv (b : Bool) (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (F (b :: w)) (F w t / (t - (if b then 1 else 0 : ℂ))) t
  at_zero (w : List Bool) (hw : w.getLast? = some true) :
    Tendsto (F w) (𝓝[>] 0) (𝓝 0)
  regularize (w : List Bool) : RegAt (F w) (A w)
public def dual (w : List Bool) : List Bool := w.reverse.map Bool.not
public structure IsKZ (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  duality (w : List Bool) : A w = (-1) ^ w.length * A (dual w)
  path : ∃ F, IsKZPath A F
public def code (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k - 1) false ++ [true])
public def Realization : Prop :=
  ∀ A, IsKZ A → ∀ s, Admissible s →
    A (code s) = (-1) ^ s.length * (mzv s : ℂ)
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Series
public def period : ℂ := 2 * Real.pi * Complex.I
public def tuple (A : Words ℂ Bool) (z : ℂ) : Option (List Bool) → ℂ
  | none => z
  | some w => A w
public structure Actor (A : Words ℂ Bool) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] where
  kz : IsKZ A
  compact : CompactSpace Γ
  ι : (ℤ_[2]) →+* ℂ
  injective : Function.Injective ι
  χ : Γ →* (ℤ_[2])
  c : Γ
  g : Γ
  χ_c : χ c = -1
  χ_g : χ g = 5
  continuous_χ : Continuous χ
  h : Γ → Words (ℤ_[2]) Bool
  φ : Γ → Words (ℤ_[2]) Bool →ₐ[(ℤ_[2])] Words (ℤ_[2]) Bool
  continuous_h (w : List Bool) : Continuous fun s => h s w
  aug_h (s : Γ) : aug (h s) = 1
  h_one : h 1 = 1
  h_mul (s t : Γ) : h (s * t) = h s * φ s (h t)
  h_c : h c = 1
  aug_φ (s : Γ) (a) : aug (φ s a) = aug a
  φ_ker {s : Γ} (hs : χ s = 1) :
    φ s (1 + X false) = 1 + X false ∧
    h s * φ s (1 + X true) = (1 + X true) * h s
  φ_g :
    φ g (1 + X false) = (1 + X false) ^ 5 ∧
    h g * φ g (1 + X true) = (1 + X true) ^ 5 * h g
  φ_c (b : Bool) : (1 + X b) * φ c (1 + X b) = 1
  ψ : Words ℂ Bool →ₐ[ℂ] Words ℂ Bool
  aug_ψ (a) : aug (ψ a) = aug a
  ψ_X : ψ (1 + X false) = exp (period • X false)
  ψ_Y : A * ψ (1 + X true) = exp (period • X true) * A
  transfer (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ) :
    MvPolynomial.aeval (tuple A period) p = 0 →
    MvPolynomial.aeval (tuple (A * ψ (Series.map ι (h s))) (ι (χ s) * period)) p = 0
public def ActorAssembly : Prop :=
  ∃ (A : Words ℂ Bool) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ),
    Nonempty (Actor A Γ)
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

namespace OMA.R_RiemannZetaValues_irrational_nine_R2_H2_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly →
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))

-- Credit: eta9_eq_integral adapted from proofs/RiemannZetaValues.irrational_nine.R2.H1.lean on lefttosolve2/open-math-agents

-- Step RiemannZetaValues.irrational_nine.R2.H1
-- Credit: @benfavre

namespace Eta9Helper

open Filter Topology MeasureTheory Set Finset

private lemma tendsto_pow_mul_neg_log_pow_zero (n j : ℕ) :
    Tendsto (fun u : ℝ => u ^ (n + 1) * (-Real.log u) ^ j) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(n + 1 : ℝ) * t) * t ^ j) atTop (𝓝 0) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.const_mul_atTop hpos)
    have hscaled := hbase.const_mul (((n : ℝ) + 1) ^ j)⁻¹
    rw [mul_zero] at hscaled
    refine hscaled.congr fun t => ?_
    simp only [Function.comp_apply, id_eq, mul_pow]
    have hpow_ne : ((n : ℝ) + 1) ^ j ≠ 0 := pow_ne_zero j hpos.ne'
    have hexp_eq : -(((n : ℝ) + 1) * t) = -(n + 1 : ℝ) * t := by ring
    rw [hexp_eq]
    field_simp [hpow_ne]
  have hlog : Tendsto (fun u : ℝ => -Real.log u) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hcomp := h1.comp hlog
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply]
  have hexp : Real.exp (-(n + 1 : ℝ) * (-Real.log u)) = u ^ (n + 1) := by
    have hmul : -(n + 1 : ℝ) * (-Real.log u) = ((n + 1 : ℕ) : ℝ) * Real.log u := by
      push_cast; ring
    rw [hmul, mul_comm, Real.exp_mul, Real.exp_log hu, Real.rpow_natCast]
  rw [hexp]

private noncomputable def antideriv (n k : ℕ) (u : ℝ) : ℝ :=
  u ^ (n + 1) * ∑ j ∈ range (k + 1),
    ((Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j))) *
      (-Real.log u) ^ j

private lemma hasDerivAt_antideriv (n k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (antideriv n k) (u ^ n * (-Real.log u) ^ k) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  let c : ℕ → ℝ := fun j =>
    (Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j))
  have hterm : ∀ j : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1) * (c j * (-Real.log x) ^ j))
      (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
        (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1))) u := by
    intro j
    have hpow : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * u ^ n) u := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) u
    have hlog : HasDerivAt (fun x : ℝ => -Real.log x) (-(u⁻¹)) u :=
      (Real.hasDerivAt_log hu0).neg
    have hlogpow : HasDerivAt (fun x : ℝ => (-Real.log x) ^ j)
        ((j : ℝ) * (-Real.log u) ^ (j - 1) * -(u⁻¹)) u :=
      hlog.pow j
    have hmul := hpow.mul (hlogpow.const_mul (c j))
    have hval : ((n : ℝ) + 1) * u ^ n * (c j * (-Real.log u) ^ j) +
        u ^ (n + 1) * (c j * ((j : ℝ) * (-Real.log u) ^ (j - 1) * -u⁻¹)) =
        c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
          (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1)) := by
      cases j with
      | zero => simp; ring
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hupow : u ^ (n + 1) * u⁻¹ = u ^ n := by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
        have h1 : u ^ (n + 1) * (c (m + 1) * (((m + 1 : ℕ) : ℝ) * (-Real.log u) ^ m * -u⁻¹)) =
            -(c (m + 1) * ((m + 1 : ℕ) : ℝ) * (u ^ (n + 1) * u⁻¹) * (-Real.log u) ^ m) := by ring
        rw [h1, hupow]
        ring
    rwa [hval] at hmul
  have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ range (k + 1),
      x ^ (n + 1) * (c j * (-Real.log x) ^ j))
      (∑ j ∈ range (k + 1),
        (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
          (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1)))) u :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hfun_eq : (fun x : ℝ => ∑ j ∈ range (k + 1),
      x ^ (n + 1) * (c j * (-Real.log x) ^ j)) = antideriv n k := by
    ext x
    unfold antideriv
    rw [mul_sum]
  rw [hfun_eq] at hsum
  have hrel : ∀ j : ℕ, j < k →
      c (j + 1) * ((j + 1 : ℕ) : ℝ) = c j * ((n : ℝ) + 1) := by
    intro j hjk
    dsimp only [c]
    have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow_eq : ((n : ℝ) + 1) ^ (k + 1 - j) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (k + 1 - (j + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpk : ((n : ℝ) + 1) ^ (k + 1 - (j + 1)) ≠ 0 := pow_ne_zero _ hn1
    rw [hfac, hpow_eq]
    field_simp [hfj, hj1, hn1, hpk]
  have htel : (∑ j ∈ range (k + 1),
      (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
        (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1)))) =
      u ^ n * (-Real.log u) ^ k := by
    let g : ℕ → ℝ := fun j => c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j
    have hstep : ∀ j ∈ range (k + 1),
        (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
          (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1))) =
        g j - (if j = 0 then 0 else g (j - 1)) := by
      intro j hj
      cases j with
      | zero => simp [g]
      | succ m =>
        have hmk : m < k := by
          rw [Finset.mem_range] at hj; omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, g]
        rw [hrel m hmk]
    rw [sum_congr rfl hstep]
    have htele : ∀ m : ℕ, (∑ j ∈ range (m + 1), (g j - (if j = 0 then 0 else g (j - 1)))) = g m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih]
        simp
    rw [htele k]
    dsimp only [g, c]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Nat.add_sub_cancel_left, pow_one]
    field_simp [hfk, hn1]
  rwa [htel] at hsum

private lemma antideriv_one (n k : ℕ) :
    antideriv n k 1 = (Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
  unfold antideriv
  rw [one_pow, one_mul, Real.log_one, neg_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [zero_pow hj0, mul_zero]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos k)) h0

private lemma tendsto_antideriv_zero (n k : ℕ) :
    Tendsto (antideriv n k) (𝓝[>] 0) (𝓝 0) := by
  have h : antideriv n k = fun u => ∑ j ∈ range (k + 1),
      ((Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j))) *
        (u ^ (n + 1) * (-Real.log u) ^ j) := by
    ext u
    unfold antideriv
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [h]
  have hzero : (0 : ℝ) = ∑ _j ∈ range (k + 1), (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum _ fun j _ => ?_
  have ht := (tendsto_pow_mul_neg_log_pow_zero n j).const_mul
    ((Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j)))
  simpa using ht

private lemma integral_Ioc_pow_mul_neg_log_pow (n k : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ u in Ioc a 1, u ^ n * (-Real.log u) ^ k = antideriv n k 1 - antideriv n k a := by
  rw [← intervalIntegral.integral_of_le ha1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro u hu
    rw [Set.uIcc_of_le ha1] at hu
    exact hasDerivAt_antideriv n k (lt_of_lt_of_le ha0 hu.1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha1]
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have hu0 : u ≠ 0 := (lt_of_lt_of_le ha0 hu.1).ne'
    exact ((continuous_pow n).continuousAt).mul ((Real.continuousAt_log hu0).neg.pow k)

private lemma lintegral_pow_mul_neg_log_pow (n k : ℕ) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ n * (-Real.log u) ^ k) =
      ENNReal.ofReal ((Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1)) := by
  let f : ℝ → ℝ := fun u => u ^ n * (-Real.log u) ^ k
  let a : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m => by dsimp [a]; positivity
  have ha_lt1 : ∀ m : ℕ, a m < 1 := fun m => by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have ha_anti : Antitone a := by
    intro i j hij
    dsimp [a]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let seq : ℕ → ℝ → ENNReal := fun m => (Ioc (a m) 1).indicator (fun u => ENNReal.ofReal (f u))
  have hmeas_seq : ∀ m : ℕ, Measurable (seq m) := by
    intro m
    refine Measurable.indicator ?_ measurableSet_Ioc
    exact ENNReal.measurable_ofReal.comp ((measurable_id.pow_const n).mul
      (Real.measurable_log.neg.pow_const k))
  have hmono_seq : Monotone seq := by
    intro i j hij u
    dsimp [seq]
    by_cases hu : u ∈ Ioc (a i) 1
    · have hu' : u ∈ Ioc (a j) 1 := ⟨lt_of_le_of_lt (ha_anti hij) hu.1, hu.2⟩
      simp [hu, hu']
    · simp [hu]
  have hsup_eq : ∀ᵐ u ∂volume, (⨆ m, seq m u) =
      (Ioc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (f u)) u := by
    filter_upwards with u
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / u)
      have hmem_m : u ∈ Ioc (a m) 1 := by
        refine ⟨?_, hu.2⟩
        dsimp [a]
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (m : ℝ) * u := (div_lt_iff₀ hu.1).mp hm
        nlinarith [hu.1]
      apply le_antisymm
      · refine iSup_le fun j => ?_
        dsimp [seq]
        by_cases hj : u ∈ Ioc (a j) 1
        · simp [hj]
        · simp [hj]
      · refine le_iSup_of_le m ?_
        simp [seq, hmem_m]
    · rw [Set.indicator_of_notMem hu]
      have hall : ∀ m : ℕ, seq m u = 0 := by
        intro m
        have hnot : u ∉ Ioc (a m) 1 := fun h => hu ⟨lt_trans (ha_pos m) h.1, h.2⟩
        simp [seq, hnot]
      simp [hall]
  have hIoo_eq : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (f u) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (f u) :=
    setLIntegral_congr Ioo_ae_eq_Ioc
  rw [hIoo_eq, ← lintegral_indicator measurableSet_Ioc, ← lintegral_congr_ae hsup_eq,
    lintegral_iSup hmeas_seq hmono_seq]
  have hval_m : ∀ m : ℕ, ∫⁻ u, seq m u = ENNReal.ofReal (antideriv n k 1 - antideriv n k (a m)) := by
    intro m
    dsimp [seq]
    rw [lintegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn f (Icc (a m) 1) := by
      intro u hu
      refine ContinuousAt.continuousWithinAt ?_
      have hu0 : u ≠ 0 := (lt_of_lt_of_le (ha_pos m) hu.1).ne'
      exact ((continuous_pow n).continuousAt).mul ((Real.continuousAt_log hu0).neg.pow k)
    have hint : IntegrableOn f (Ioc (a m) 1) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hnonneg : ∀ᵐ u ∂(volume.restrict (Ioc (a m) 1)), 0 ≤ f u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hpos : 0 < u := lt_trans (ha_pos m) hu.1
      exact mul_nonneg (pow_nonneg hpos.le n)
        (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hu.2)) k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      integral_Ioc_pow_mul_neg_log_pow n k (ha_pos m) (ha_lt1 m).le]
  simp_rw [hval_m]
  have ha_tendsto : Tendsto a atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ha_pos⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2) |>.congr (fun m => by
      dsimp [a]; push_cast; ring_nf)
  have ht_real : Tendsto (fun m : ℕ => antideriv n k 1 - antideriv n k (a m)) atTop
      (𝓝 ((Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1))) := by
    have hsub := (tendsto_const_nhds (x := antideriv n k 1)).sub ((tendsto_antideriv_zero n k).comp ha_tendsto)
    simpa [antideriv_one] using hsub
  have ht_enn : Tendsto (fun m : ℕ => ENNReal.ofReal (antideriv n k 1 - antideriv n k (a m)))
      atTop (𝓝 (ENNReal.ofReal ((Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_real
  have hmono_val : Monotone (fun m : ℕ => ENNReal.ofReal (antideriv n k 1 - antideriv n k (a m))) := by
    intro i j hij
    dsimp only
    rw [← hval_m i, ← hval_m j]
    exact lintegral_mono (hmono_seq hij)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) ht_enn

private lemma integrableOn_pow_mul_neg_log_pow (n k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * (-Real.log u) ^ k) (Ioo 0 1) volume := by
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_pow n).continuousAt).mul ((Real.continuousAt_log hu.1.ne').neg.pow k)
  · rw [HasFiniteIntegral]
    have hcongr : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖u ^ n * (-Real.log u) ^ k‖ₑ = ENNReal.ofReal (u ^ n * (-Real.log u) ^ k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hnn : 0 ≤ u ^ n * (-Real.log u) ^ k :=
        mul_nonneg (pow_nonneg hu.1.le n)
          (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) k)
      rw [Real.enorm_eq_ofReal hnn]
    rw [lintegral_congr_ae hcongr, lintegral_pow_mul_neg_log_pow n k]
    exact ENNReal.ofReal_lt_top

private lemma integral_pow_mul_neg_log_pow (n k : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ n * (-Real.log u) ^ k =
      (Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
  have hint := integrableOn_pow_mul_neg_log_pow n k
  have hnonneg : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ u ^ n * (-Real.log u) ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (pow_nonneg hu.1.le n)
      (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) k)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [lintegral_pow_mul_neg_log_pow n k] at h1
  have hpos1 : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ n * (-Real.log u) ^ k :=
    setIntegral_nonneg measurableSet_Ioo fun u hu =>
      mul_nonneg (pow_nonneg hu.1.le n)
        (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) k)
  have hpos2 : 0 ≤ (Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hpos1 hpos2).mp h1

end Eta9Helper

private lemma eta9_eq_integral : (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) = (1 / 40320 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u) := by
    open MeasureTheory Set Filter Topology in
  let g : ℕ → ℝ → ℝ := fun n u => (-1 : ℝ) ^ n * (u ^ n * (-Real.log u) ^ 8)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul (((continuous_pow n).continuousAt).mul
      ((Real.continuousAt_log hu.1.ne').neg.pow 8))
  have hnorm_int : ∀ n : ℕ,
      ∫⁻ u in Ioo (0 : ℝ) 1, ‖g n u‖ₑ =
        ENNReal.ofReal ((Nat.factorial 8 : ℝ) / ((n : ℝ) + 1) ^ 9) := by
    intro n
    have hint := Eta9Helper.integrableOn_pow_mul_neg_log_pow n 8
    have hval := Eta9Helper.integral_pow_mul_neg_log_pow n 8
    have hnonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ u ^ n * (-Real.log u) ^ 8 := fun u hu =>
      mul_nonneg (pow_nonneg hu.1.le n)
        (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) 8)
    have hcongr : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖g n u‖ₑ = ENNReal.ofReal (u ^ n * (-Real.log u) ^ 8) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hn0 : 0 ≤ u ^ n * (-Real.log u) ^ 8 := hnonneg u hu
      rw [Real.enorm_eq_ofReal_abs]
      congr 1
      simp only [g, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hn0]
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hnonneg u hu)]
    simpa using congrArg ENNReal.ofReal hval
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ u in Ioo (0 : ℝ) 1, ‖g n u‖ₑ) ≠ ⊤ := by
    simp_rw [hnorm_int]
    have hsum : Summable (fun n : ℕ => (Nat.factorial 8 : ℝ) / ((n : ℝ) + 1) ^ 9) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 9)⁻¹) :=
        Real.summable_nat_pow_inv.2 (by decide)
      have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 9)⁻¹) :=
        (summable_nat_add_iff 1).2 h0
      refine (h1.mul_left (Nat.factorial 8 : ℝ)).congr fun n => ?_
      simp [div_eq_mul_inv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have htsum_int : ∫ u in Ioo (0 : ℝ) 1, ∑' n : ℕ, g n u =
      ∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, g n u :=
    integral_tsum hmeas htsum_ne_top
  have hpoint : ∀ u ∈ Ioo (0 : ℝ) 1,
      (∑' n : ℕ, g n u) = (-Real.log u) ^ 8 / (1 + u) := by
    intro u hu
    have hgeom : ∑' n : ℕ, (-u) ^ n = (1 - (-u))⁻¹ :=
      tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos hu.1]; exact hu.2)
    have hrewrite : (fun n : ℕ => g n u) = fun n => (-u) ^ n * (-Real.log u) ^ 8 := by
      ext n
      dsimp only [g]
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hrewrite, tsum_mul_right, hgeom]
    have hden : 1 - (-u) = 1 + u := by ring
    rw [hden, div_eq_inv_mul]
  have hint_eq : ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u) =
      ∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, g n u := by
    rw [← htsum_int]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => (hpoint u hu).symm)
  rw [hint_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only [g]
  rw [integral_const_mul,
    Eta9Helper.integral_pow_mul_neg_log_pow n 8]
  have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num
  rw [hfac]
  ring

private lemma eta9_hE :
    (∑' k : ℕ, (((2 * k : ℕ) : ℝ) ^ 9)⁻¹) = (512 : ℝ)⁻¹ * ∑' n : ℕ, ((n : ℝ) ^ 9)⁻¹ := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv]
  norm_num

private lemma eta9_hE2 (hsum_ev : Summable (fun k : ℕ => (((2 * k : ℕ) : ℝ) ^ 9)⁻¹)) :
    (∑' k : ℕ, (((2 * k + 2 : ℕ) : ℝ) ^ 9)⁻¹) = ∑' k : ℕ, (((2 * k : ℕ) : ℝ) ^ 9)⁻¹ := by
  have hstep := hsum_ev.tsum_eq_zero_add
  have h0 : (((2 * 0 : ℕ) : ℝ) ^ 9)⁻¹ = 0 := by norm_num
  rw [h0, zero_add] at hstep
  rw [hstep]
  refine tsum_congr fun k => ?_
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]

private lemma eta9_cast :
    (∑' n : ℕ, 1 / (n : ℂ) ^ (9 : ℂ)) = ((∑' n : ℕ, ((n : ℝ) ^ 9)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [one_div, show (9 : ℂ) = ((9 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma eta9_split
    (hsum_od : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ 9)⁻¹))
    (hsum_ev2 : Summable (fun k : ℕ => (((2 * k + 2 : ℕ) : ℝ) ^ 9)⁻¹)) :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) =
      (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ 9)⁻¹) - (∑' k : ℕ, (((2 * k + 2 : ℕ) : ℝ) ^ 9)⁻¹) := by
  have hev_eq : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 9 =
      (((2 * k + 1 : ℕ) : ℝ) ^ 9)⁻¹ := fun k => by
    rw [pow_mul, neg_one_sq, one_pow, one_div]; push_cast; rfl
  have hod_eq : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9 =
      -((((2 * k + 2 : ℕ) : ℝ) ^ 9)⁻¹) := fun k => by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_div, one_div]
    rw [show ((2 * k + 1 : ℕ) : ℝ) + 1 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring]
  have hts := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9)
    (hsum_od.congr fun k => (hev_eq k).symm)
    (hsum_ev2.neg.congr fun k => (hod_eq k).symm)
  rw [← hts, tsum_congr hev_eq, tsum_congr hod_eq, tsum_neg, ← sub_eq_add_neg]

private lemma eta9_eq_255_256_zeta9 :
    ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9 : ℝ) : ℂ) =
      (255 / 256 : ℂ) * riemannZeta (2 * (3 : ℕ) + 3) := by
  have h9 : (2 * (3 : ℕ) + 3 : ℂ) = 9 := by norm_num
  have hre : (1 : ℝ) < (9 : ℂ).re := by norm_num
  rw [h9, zeta_eq_tsum_one_div_nat_cpow hre, eta9_cast]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ 9)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 9)
  have hsum_ev : Summable (fun k : ℕ => (((2 * k : ℕ) : ℝ) ^ 9)⁻¹) :=
    hsum.comp_injective (fun _ _ h => Nat.mul_left_cancel (by decide) h)
  have hsum_od : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ 9)⁻¹) :=
    hsum.comp_injective (fun _ _ h => Nat.mul_left_cancel (by decide) (Nat.succ.inj h))
  have hsum_ev2 : Summable (fun k : ℕ => (((2 * k + 2 : ℕ) : ℝ) ^ 9)⁻¹) :=
    hsum.comp_injective (fun _ _ h => Nat.mul_left_cancel (by decide) (Nat.succ.inj (Nat.succ.inj h)))
  have hsplit0 : (∑' n : ℕ, ((n : ℝ) ^ 9)⁻¹) =
      (∑' k : ℕ, (((2 * k : ℕ) : ℝ) ^ 9)⁻¹) + (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ 9)⁻¹) :=
    (tsum_even_add_odd (f := fun n : ℕ => ((n : ℝ) ^ 9)⁻¹) hsum_ev hsum_od).symm
  have hsplit := eta9_split hsum_od hsum_ev2
  have hE2 := eta9_hE2 hsum_ev
  have hE := eta9_hE
  have halg : ∀ Z E O : ℝ, Z = E + O → E = (512 : ℝ)⁻¹ * Z → O - E = (255 / 256 : ℝ) * Z :=
    fun _ _ _ h1 h2 => by linarith
  have hreal : (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) =
      (255 / 256 : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ 9)⁻¹ := by
    rw [hsplit, hE2]
    exact halg _ _ _ hsplit0 hE
  rw [hreal]
  norm_num [Complex.ofReal_mul]

private lemma dirichlet_approx {x : ℝ} (hx : Irrational x) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℤ, 0 < |(q : ℝ) * x - (p : ℝ)| ∧ |(q : ℝ) * x - (p : ℝ)| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  let f : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((k.val : ℝ) * x)), by
      have hf := Int.fract_lt_one ((k.val : ℝ) * x)
      have hnn := Int.fract_nonneg ((k.val : ℝ) * x)
      have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
      exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)⟩
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (le_of_not_gt hlt) (fun e => hij (Fin.ext e.symm)))
  have hfl : Nat.floor ((N : ℝ) * Int.fract ((i.val : ℝ) * x)) =
      Nat.floor ((N : ℝ) * Int.fract ((j.val : ℝ) * x)) := congrArg Fin.val hfeq
  have hdiff_lt : |Int.fract ((j.val : ℝ) * x) - Int.fract ((i.val : ℝ) * x)| < 1 / (N : ℝ) := by
    have hi := Nat.floor_le (by have := Int.fract_nonneg ((i.val : ℝ) * x); positivity : 0 ≤ (N : ℝ) * Int.fract ((i.val : ℝ) * x))
    have hi' := Nat.lt_floor_add_one ((N : ℝ) * Int.fract ((i.val : ℝ) * x))
    have hj := Nat.floor_le (by have := Int.fract_nonneg ((j.val : ℝ) * x); positivity : 0 ≤ (N : ℝ) * Int.fract ((j.val : ℝ) * x))
    have hj' := Nat.lt_floor_add_one ((N : ℝ) * Int.fract ((j.val : ℝ) * x))
    rw [hfl] at hi hi'
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
    rw [abs_lt]; constructor <;> [nlinarith [one_div_mul_cancel hN0.ne']; nlinarith [one_div_mul_cancel hN0.ne']]
  let q : ℤ := (j.val : ℤ) - (i.val : ℤ)
  let p : ℤ := ⌊(j.val : ℝ) * x⌋ - ⌊(i.val : ℝ) * x⌋
  have hqne : q ≠ 0 := by omega
  have heq : (q : ℝ) * x - (p : ℝ) = Int.fract ((j.val : ℝ) * x) - Int.fract ((i.val : ℝ) * x) := by
    simp only [q, p, Int.fract, Int.cast_sub, Int.cast_natCast]; ring
  have hpos : 0 < |(q : ℝ) * x - (p : ℝ)| := by
    rw [abs_pos]; intro h0
    apply hx; refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqne
    field_simp; linarith
  have hlt_eps : |(q : ℝ) * x - (p : ℝ)| < ε := by
    rw [heq]; refine lt_trans hdiff_lt ?_
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
    rw [div_lt_iff₀ hN0]; rwa [div_lt_iff₀ hε, mul_comm] at hN
  exact ⟨p, q, hpos, hlt_eps⟩

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_nine_R2.H2 := by
  intro h1 h2 ε hε
  have hind := h2 h1
  have hirr : Irrational ((1 / 40320 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u)) := by
    rw [← eta9_eq_integral]
    rintro ⟨r, hr⟩
    have heq : riemannZeta (2 * (3 : ℂ) + 3) = (((256 / 255 : ℚ) * r : ℚ) : ℂ) := by
      have h1 := eta9_eq_255_256_zeta9
      rw [← hr, show (2 * (3 : ℕ) + 3 : ℂ) = 9 by norm_num] at h1
      rw [show (2 * (3 : ℂ) + 3) = 9 by norm_num]
      push_cast at h1 ⊢
      linear_combination -(256 / 255 : ℂ) * h1
    let P : MvPolynomial (Option ℕ) (algebraicClosure ℚ ℂ) :=
      MvPolynomial.X (some 3) - MvPolynomial.C (algebraMap ℚ (algebraicClosure ℚ ℂ) ((256 / 255 : ℚ) * r))
    have hP0 : P ≠ 0 := by
      intro h0
      have hne : (0 : Option ℕ →₀ ℕ) ≠ Finsupp.single (some 3) 1 := by
        intro h; exact absurd (congrArg (fun f => f (some 3)) h) (by simp)
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (some 3) 1)) h0
      simp [P, MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at hcoeff
    exact hP0 (hind (by simp [P]; push_cast at heq ⊢; exact sub_eq_zero.mpr heq))
  exact dirichlet_approx hirr hε

end OMA.R_RiemannZetaValues_irrational_nine_R2_H2_R1
