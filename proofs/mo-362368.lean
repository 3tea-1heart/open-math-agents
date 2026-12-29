import OMAStatements.S_mo_362368
import Mathlib

open OMA.S_mo_362368
namespace OMA.P_mo_362368
noncomputable section
open Finset

/-
证明分为三个部分。先直接验证商环上的 DG 环公理，再证明一族有限方程组的可解性沿拟同构双向传递，
最后用循环群的周期复形检测方程组的障碍。奇素数部分的思路来自 Horel–Ramzi 的
A multiplicative comparison of MacLane homology and topological Hochschild homology，
Remark A.3。下文在立方体模型上直接计算，不需要预设对偶 Steenrod 代数的结构定理。

一、退化立方体生成的双边理想。任一生成元左右乘立方体后仍然退化。
-/
section
variable {k R : Type} [CommRing k] [CommRing R]
open Cube
abbrev Pre (k R : Type) [CommRing k] [CommRing R] := MonoidAlgebra k (Cube R)
abbrev Q (k R : Type) [CommRing k] [CommRing R] := (MacLane k R).carrier
def πq : Pre k R →+* Q k R := (degenerate k R).mk'
def gen (k : Type) [CommRing k] (f : Cube R) (a : k) : Q k R :=
  πq (MonoidAlgebra.single f a)

omit [CommRing R] in
lemma cext {f g : Cube R} (h : f.dim = g.dim) (e : ∀ v, f.val v = g.val v) : f = g := by
  cases f; cases g; simp only [Cube.mk.injEq]; exact ⟨h, funext e⟩

lemma dm (f g : Cube R) : (f*g).dim = f.dim + g.dim := rfl
lemma vm (f g : Cube R) (v) : (f*g).val v = f.val v * g.val (fun i => v (i+f.dim)) := rfl
lemma allzero {f : Cube R} (e : ∀ v, f.val v = 0) : f.Degenerate := by
  by_cases h : f.dim = 0
  · exact .inl ⟨h,e⟩
  exact .inr (.inl ⟨0, by omega, true, fun v _ => e v⟩)

lemma badmul {f : Cube R} (g : Cube R) (h : f.Degenerate) :
    (f*g).Degenerate ∧ (g*f).Degenerate := by
  rcases h with ⟨_, h⟩ | ⟨i,hi,b,h⟩ | ⟨i,hi,h⟩
  · constructor <;> apply allzero <;> intro v <;> simp [vm,h]
  · constructor
    · exact .inr (.inl ⟨i, by rw [dm]; omega, b, fun v hv => by rw [vm,h v hv,zero_mul]⟩)
    · exact .inr (.inl ⟨i+g.dim, by rw [dm]; omega, b, fun v hv => by
        rw [vm,h (fun j => v (j+g.dim)) hv,mul_zero]⟩)
  · constructor
    · exact .inr (.inr ⟨i, by rw [dm]; omega, fun v hv => by rw [vm,h v hv,zero_mul]⟩)
    · exact .inr (.inr ⟨i+g.dim, by rw [dm]; omega, fun v hv => by
        rw [vm,h (fun j => v (j+g.dim)) (by dsimp; rwa [show i+1+g.dim = i+g.dim+1 by omega]),mul_zero]⟩)

open MonoidAlgebra in
lemma gen_bad {f : Cube R} (a : k) (h : f.Degenerate) : gen k f a = 0 := by
  have e : πq (bas k R f) = 0 := by
    rw [← map_zero (πq (R := R) (k := k))]
    apply (degenerate k R).eq.mpr
    exact TwoSidedIdeal.subset_span (s := bas k R '' {f | f.Degenerate}) ⟨f,h,rfl⟩
  rw [gen, show single f a = single (1 : Cube R) a * bas k R f by simp [bas,single_mul_single], map_mul, e, mul_zero]

lemma gen_mul (f g : Cube R) (a b : k) :
    gen k f a * gen k g b = gen k (f*g) (a*b) := by
  rw [gen, gen, ← map_mul, MonoidAlgebra.single_mul_single]; rfl

lemma gen_one : gen k (1 : Cube R) 1 = 1 := map_one (πq (k := k) (R := R))

lemma gen_mem (f : Cube R) (a : k) : gen k f a ∈ (MacLane k R).deg f.dim := by
  refine ⟨MonoidAlgebra.single f a, ?_, rfl⟩
  have h := Submodule.smul_mem (Submodule.span k (bas k R '' {g | g.dim = f.dim})) a
    (Submodule.subset_span (Set.mem_image_of_mem (bas k R) (show f ∈ {g | g.dim = f.dim} from rfl)))
  simpa [bas, MonoidAlgebra.smul_single] using h

lemma qind {P : Q k R → Prop} (x : Q k R) (z : P 0)
    (ad : ∀ x y, P x → P y → P (x+y)) (g : ∀ f a, P (gen k f a)) : P x := by
  obtain ⟨x,rfl⟩ := (degenerate k R).mk'_surjective x
  change P (πq x)
  induction x using MonoidAlgebra.induction_linear with
  | zero => rwa [map_zero]
  | add _ _ h j => rw [map_add]; exact ad _ _ h j
  | single f a => exact g f a

lemma hind {P : Q k R → Prop} {n : ℕ} {x : Q k R} (hx : x ∈ (MacLane k R).deg n)
    (z : P 0) (ad : ∀ x y, P x → P y → P (x+y))
    (g : ∀ (f : Cube R) (a : k), f.dim = n → P (gen k f a)) : P x := by
  obtain ⟨y,hy,rfl⟩ := hx
  change y ∈ Submodule.span k (bas k R '' {g | g.dim = n}) at hy
  change P (πq y)
  suffices ∀ a : k, P (πq (a • y)) by simpa using this 1
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨f,h,rfl⟩ := h
    intro a
    simpa [bas,MonoidAlgebra.smul_single,gen] using g f a h
  | zero => simp [z]
  | add x y _ _ u v => intro a; rw [smul_add,map_add]; exact ad _ _ (u a) (v a)
  | smul b _ _ u => intro a; rw [smul_smul]; exact u _

variable {M : Type} [AddCommGroup M]
lemma respects (F : Pre k R →+ M)
    (h : ∀ (f : Cube R) (a : k), f.Degenerate → F (MonoidAlgebra.single f a) = 0)
    {x y : Pre k R} (e : πq x = πq y) : F x = F y := by
  have he := (degenerate k R).eq.mp e
  have hm := (TwoSidedIdeal.rel_iff (TwoSidedIdeal.span (bas k R '' {f | f.Degenerate})) x y).mp he
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hm
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine (show _ ≤ F.ker from (AddSubgroup.closure_le _).mpr ?_) hm
  rintro _ ⟨_,⟨a,_,_,⟨f,hf,rfl⟩,rfl⟩,b,_,rfl⟩
  change F (a * bas k R f * b) = 0
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ u v => simp [add_mul,u,v]
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ u v => simp [mul_add,u,v]
    | single j d =>
      rw [bas,MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single]
      exact h _ _ (badmul j (badmul g hf).2).1

def descend (F : Pre k R →+ M)
    (h : ∀ (f : Cube R) (a : k), f.Degenerate → F (MonoidAlgebra.single f a) = 0) :
    Q k R →+ M where
  toFun x := F (Quotient.out (s := (degenerate k R).toSetoid) x)
  map_zero' := by rw [← map_zero F]; apply respects F h; rw [map_zero]; exact Quotient.out_eq _
  map_add' x y := by
    rw [← map_add]; apply respects F h
    rw [map_add]; exact (Quotient.out_eq _).trans (congrArg₂ (·+·) (Quotient.out_eq x).symm (Quotient.out_eq y).symm)

lemma desc_gen (F : Pre k R →+ M) (h) (f : Cube R) (a : k) :
    descend F h (gen k f a) = F (MonoidAlgebra.single f a) :=
  respects F h (Quotient.out_eq (gen k f a))

def extend (F : Cube R → k →+ M) (h : ∀ f a, f.Degenerate → F f a = 0) : Q k R →+ M :=
  descend ((Finsupp.liftAddHom F).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap.toAddMonoidHom)
    (by intro f a hf; exact (Finsupp.liftAddHom_apply_single F f a).trans (h f a hf))

lemma extend_gen (F : Cube R → k →+ M) (h) (f : Cube R) (a : k) :
    extend F h (gen k f a) = F f a := by
  unfold extend; erw [desc_gen]; exact Finsupp.liftAddHom_apply_single F f a

lemma gen_add (f : Cube R) (a b : k) :
    gen k f (a+b) = gen k f a + gen k f b := by
  simp [gen,MonoidAlgebra.single_add]
lemma gen_zero (f : Cube R) : gen k f 0 = 0 := by simp [gen]

open DirectSum in
lemma internalQ : DirectSum.IsInternal (MacLane k R).deg := by
  let A := MacLane k R
  let G (f : Cube R) : k →+ A.deg f.dim :=
    { toFun := fun a => ⟨gen k f a,gen_mem f a⟩
      map_zero' := Subtype.ext (gen_zero f)
      map_add' := fun a b => Subtype.ext (gen_add f a b) }
  let ι := fun (n : ℕ) => DirectSum.of (fun i => ↥(A.deg i)) n
  let F (f : Cube R) := (ι f.dim).comp (G f)
  have bad : ∀ f a, f.Degenerate → F f a = 0 := by
    intro f a hf
    change ι _ (G f a) = 0
    rw [show G f a = 0 from Subtype.ext (gen_bad a hf),map_zero]
  let D := extend F bad
  have inv (n : ℕ) (x : Q k R) (hx : x ∈ A.deg n) : D x = ι n ⟨x,hx⟩ := by
    suffices ∃ h : x ∈ A.deg n, D x = ι n ⟨x,h⟩ from this.choose_spec
    refine hind (P := fun y => ∃ h : y ∈ A.deg n, D y = ι n ⟨y,h⟩) hx ?_ ?_ ?_
    · exact ⟨(A.deg n).zero_mem, (map_zero D).trans (map_zero (ι n)).symm⟩
    · rintro a b ⟨u,ha⟩ ⟨v,hb⟩
      refine ⟨(A.deg n).add_mem u v, ?_⟩
      rw [map_add,ha,hb,← map_add]; rfl
    · intro f a e; subst n; exact ⟨gen_mem f a, extend_gen F bad f a⟩
  constructor
  · have L : Function.LeftInverse D (DirectSum.coeAddMonoidHom A.deg) := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero,map_zero]
      | of i a => rw [DirectSum.coeAddMonoidHom_of]; exact inv i _ a.property
      | add x y h j => rw [map_add,map_add,h,j]
    exact L.injective
  · intro x
    refine ⟨D x, ?_⟩
    refine qind (P := fun y => DirectSum.coeAddMonoidHom A.deg (D y) = y) x (by rw [map_zero,map_zero]) (fun a b ha hb => by rw [map_add,map_add,ha,hb]) ?_
    intro f a
    rw [inv _ _ (gen_mem f a)]
    exact DirectSum.coeAddMonoidHom_of A.deg _ _

def edge (F : Cube R → M) (f : Cube R) (i : ℕ) :=
  F (f.face i false) + F (f.face i true) - F (f.faceAdd i)
def diff (F : Cube R → M) (f : Cube R) :=
  ∑ i ∈ range f.dim, (-1:ℤ)^i • edge F f i

lemma badedge (F : Cube R → M) (h : ∀ f, f.Degenerate → F f = 0)
    (f : Cube R) (j : ℕ) (hj : j < f.dim)
    (i : ℕ) (hi : i < f.dim-1) (b : Bool)
    (e : ∀ v, v i = b → ∀ t, f.val (ins j t v) = 0) : edge F f j = 0 := by
  have hf (t : Bool) : F (f.face j t) = 0 :=
    h _ (.inr (.inl ⟨i,by simpa [face,hj] using hi,b, fun v hv => e v hv t⟩))
  have ha : F (f.faceAdd j) = 0 :=
    h _ (.inr (.inl ⟨i,by simpa [faceAdd,hj] using hi,b, fun v hv => by
      simp [faceAdd,e v hv]⟩))
  simp [edge,hf,ha]

set_option maxHeartbeats 800000 in
lemma baddiff (F : Cube R → M) (h : ∀ f, f.Degenerate → F f = 0)
    (f : Cube R) (hf : f.Degenerate) : diff F f = 0 := by
  rcases hf with ⟨u,_⟩ | ⟨i,hi,b,u⟩ | ⟨i,hi,u⟩
  · simp [diff,u]
  · apply sum_eq_zero
    intro j hj
    replace hj := mem_range.mp hj
    suffices edge F f j = 0 by rw [this,smul_zero]
    rcases lt_trichotomy j i with lt|rfl|gt
    · apply badedge F h f j hj (i-1) (by omega) b
      intro v hv t; apply u; simpa [ins,lt.ne',Nat.not_lt.mpr lt.le] using hv
    · have z (v) : f.val (ins j b v) = 0 := u _ (by simp [ins])
      have z' := h _ (allzero (f := f.face j b) z)
      have t : f.faceAdd j = f.face j (!b) := by
        refine cext ?_ ?_
        · rfl
        intro v
        cases b <;> simp_all only [face,faceAdd,Bool.not_true,Bool.not_false,zero_add,add_zero]
      rw [edge,t]; cases b <;> simp [z']
    · apply badedge F h f j hj i (by omega) b
      intro v hv t; apply u; simpa [ins,gt] using hv
  · have away (j : ℕ) (hj : j < f.dim) (h1 : j ≠ i) (h2 : j ≠ i+1) :
        edge F f j = 0 := by
      let l := if j < i then i-1 else i
      have hl : l+1 < f.dim-1 := by unfold l; split <;> omega
      have z (v : ℕ → Bool) (hv : v l ≠ v (l+1)) (t) : f.val (ins j t v) = 0 := by
        apply u
        by_cases a : j < i
        · simpa [ins,show ¬i < j by omega,show ¬i+1 < j by omega,Ne.symm h1,Ne.symm h2,
            l,a,show i-1+1=i by omega] using hv
        · simpa [ins,show i < j by omega, show i+1 < j by omega,l,a] using hv
      have hf' (t : Bool) : F (f.face j t) = 0 :=
        h _ (.inr (.inr ⟨l,by simpa [face,hj] using hl,fun v hv => z v hv t⟩))
      have ha : F (f.faceAdd j) = 0 :=
        h _ (.inr (.inr ⟨l,by simpa [faceAdd,hj] using hl,fun v hv => by
          simp [faceAdd,z v hv]⟩))
      simp [edge,hf',ha]
    have hi' : i < f.dim := by omega
    have hf' (j) (hj : j = i ∨ j = i+1) (t) (v : ℕ → Bool) (hv : t ≠ v i) :
        f.val (ins j t v) = 0 := by
      apply u
      rcases hj with rfl|rfl
      · simpa [ins]
      · simpa [ins, Nat.lt_succ_self] using Ne.symm hv
    have e (t) : f.face i t = f.face (i+1) t := by
      apply cext (by simp [face,hi,hi'])
      intro v
      by_cases hv : t = v i
      · simp only [face]
        congr 1
        subst t
        funext j
        simp only [ins]; split_ifs <;> first | rfl | omega | (congr 1; omega)
      · exact (hf' i (.inl rfl) t v hv).trans (hf' _ (.inr rfl) t v hv).symm
    have ea : f.faceAdd i = f.faceAdd (i+1) := cext (by simp [faceAdd,hi,hi'])
      (fun v => congrArg₂ (·+·) (congrArg (fun c => c.val v) (e false))
        (congrArg (fun c => c.val v) (e true)))
    unfold diff
    rw [← sum_subset (f := fun j => (-1:ℤ)^j • edge F f j) (show ({i,i+1} : Finset ℕ) ⊆ range f.dim by intro j hj; simp at hj; rw [mem_range]; omega) (by
      intro j hj hne
      simp only [mem_insert,mem_singleton,not_or] at hne
      rw [away j (mem_range.mp hj) hne.1 hne.2,smul_zero])]
    rw [sum_pair (by omega : i ≠ i+1),pow_succ]
    simp [edge,e,ea]

lemma ins2 {i j : ℕ} (h : i ≤ j) (a b v) :
    ins i a (ins j b v) = ins (j+1) b (ins i a v) := by
  funext t; simp only [ins]; split_ifs <;> first | rfl | omega

lemma ecomm (F : Cube R → M) (f : Cube R) (i j : ℕ) (h : i ≤ j) (hj : j < f.dim-1) :
    edge (fun g => edge F g j) f i = edge (fun g => edge F g i) f (j+1) := by
  have a (x y) : (f.face i x).face j y = (f.face (j+1) y).face i x := by
    apply cext <;> simp only [face, ins2 h, implies_true]; split_ifs <;> omega
  have b (x) : (f.face i x).faceAdd j = (f.faceAdd (j+1)).face i x := by
    apply cext <;> simp only [face,faceAdd,ins2 h, implies_true]; split_ifs <;> omega
  have c (y) : (f.faceAdd i).face j y = (f.face (j+1) y).faceAdd i := by
    apply cext <;> simp only [face,faceAdd,ins2 h, implies_true]; split_ifs <;> omega
  have d : (f.faceAdd i).faceAdd j = (f.faceAdd (j+1)).faceAdd i := by
    apply cext
    · simp only [faceAdd]; split_ifs <;> omega
    · intro v; simp only [faceAdd,ins2 h]; abel
  simp only [edge,a,b,c,d]; abel

set_option maxHeartbeats 800000 in
lemma diff2 (F : Cube R → M) (f : Cube R) : diff (diff F) f = 0 := by
  let T (t : ℕ × ℕ) := (-1:ℤ)^t.1 • (-1:ℤ)^t.2 • edge (fun g => edge F g t.2) f t.1
  have cancel (i j : ℕ) (h : i ≤ j) (hj : j < f.dim-1) :
      T (i,j) + T (j+1,i) = 0 := by
    simp only [T, ecomm F f i j h hj, smul_smul,pow_succ]
    rw [show (-1:ℤ)^j * -1 * (-1)^i = -((-1)^i * (-1)^j) by ring,neg_smul,add_neg_cancel]
  let g (t : ℕ × ℕ) := if t.1 ≤ t.2 then (t.2+1,t.1) else (t.2,t.1-1)
  have e : diff (diff F) f = ∑ t ∈ range f.dim ×ˢ range (f.dim-1), T t := by
    rw [sum_product]
    apply sum_congr rfl
    intro i hi
    replace hi := mem_range.mp hi
    have h (b) : (f.face i b).dim = f.dim-1 := if_pos hi
    have h' : (f.faceAdd i).dim = f.dim-1 := if_pos hi
    simp only [T,edge,diff,h,h',smul_sum,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib]
  rw [e]
  apply sum_involution (fun t _ => g t)
  · rintro ⟨i,j⟩ ht
    simp only [mem_product,mem_range] at ht
    simp only [g]
    split
    · exact cancel i j (by omega) ht.2
    · rw [add_comm]; convert cancel j (i-1) (by omega) (by omega) using 2
      rw [Nat.sub_add_cancel (by omega)]
  · rintro ⟨i,j⟩ _ _
    simp only [g]; split <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
  · rintro ⟨i,j⟩ ht
    simp only [mem_product,mem_range,g] at *
    split <;> simp only <;> omega
  · rintro ⟨i,j⟩ _
    by_cases hh : i ≤ j
    · simp [g, hh, show ¬j+1 ≤ i by omega]
    · simp [g, hh, show j ≤ i-1 by omega, show i-1+1=i by omega]

def rawD : Pre k R →+ Q k R :=
  πq.toAddMonoidHom.comp (preD k R).toAddMonoidHom
lemma raw_gen (f : Cube R) (a : k) :
    rawD (MonoidAlgebra.single f a) = diff (fun g => gen k g a) f := by
  change πq (Finsupp.linearCombination k (bd k R) (Finsupp.single f a)) = _
  rw [Finsupp.linearCombination_single,bd,smul_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_comm a ((-1:k)^i),show (-1:k)^i = (((-1:ℤ)^i : ℤ) : k) by simp,
    Int.cast_smul_eq_zsmul k,map_zsmul]
  simp only [edge,smul_sub,smul_add,bas,MonoidAlgebra.smul_single,smul_eq_mul,mul_one,
    map_sub,map_add,gen]

def dQ : Q k R →+ Q k R := descend rawD (by
  intro f a hf; rw [raw_gen]; exact baddiff _ (fun _ h => gen_bad a h) f hf)
lemma dgen (f : Cube R) (a : k) : dQ (gen k f a) = diff (fun g => gen k g a) f := by
  rw [dQ,desc_gen,raw_gen]

lemma map_diff {N : Type} [AddCommGroup N] (L : M →+ N) (F : Cube R → M) (f : Cube R) :
    L (diff F f) = diff (fun g => L (F g)) f := by
  simp only [diff,edge,map_sum,map_zsmul,map_sub,map_add]

lemma ddq (x : Q k R) : dQ (dQ x) = 0 := by
  refine qind (P := fun y => dQ (dQ y) = 0) x (by simp)
    (fun a b ha hb => by simp [ha,hb]) ?_
  intro f a; rw [dgen,map_diff]; simp only [dgen]; exact diff2 _ _

set_option maxHeartbeats 800000 in
lemma diff_mul (f g : Cube R) (a b : k) :
    dQ (gen k f a * gen k g b) = dQ (gen k f a) * gen k g b +
      (-1:Q k R)^f.dim * (gen k f a * dQ (gen k g b)) := by
  rw [gen_mul,dgen,dgen,dgen]
  unfold diff
  rw [dm,sum_range_add,sum_mul,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    replace hi := mem_range.mp hi
    have e (t v) : (f*g).val (ins i t v) = f.val (ins i t v) * g.val (fun l => v (l+(f.dim-1))) := by
      rw [vm]; congr 2; funext j; simp only [ins]; split_ifs <;> first | omega | (congr 1;omega)
    have h (t) : (f*g).face i t = f.face i t * g := by
      apply cext
      · simp only [dm,face]; split_ifs <;> omega
      · intro v; rw [vm]; simp only [face,e,if_pos hi]
    have j : (f*g).faceAdd i = f.faceAdd i * g := by
      apply cext
      · simp only [dm,faceAdd]; split_ifs <;> omega
      · intro v; rw [vm]; simp only [faceAdd,e,if_pos hi,add_mul]
    simp only [edge,h,j,smul_mul_assoc,sub_mul,add_mul,gen_mul]
  · apply sum_congr rfl
    intro i hi
    replace hi := mem_range.mp hi
    have e (t v) : (f*g).val (ins (f.dim+i) t v) =
        f.val v * g.val (ins i t (fun l => v (l+f.dim))) := by
      rw [vm,f.dep (ins (f.dim+i) t v) v (fun l hl => if_pos (by omega : l < f.dim+i))]
      congr 2; funext j; simp only [ins]; split_ifs <;> first | rfl | omega | (congr 1;omega)
    have h (t) : (f*g).face (f.dim+i) t = f * g.face i t := by
      apply cext
      · simp only [dm,face]; split_ifs <;> omega
      · intro v; rw [vm]; simp only [face,e]
    have j : (f*g).faceAdd (f.dim+i) = f * g.faceAdd i := by
      apply cext
      · simp only [dm,faceAdd]; split_ifs <;> omega
      · intro v; rw [vm]; simp only [faceAdd,e,mul_add]
    rw [pow_add,mul_smul,mul_smul_comm, zsmul_eq_mul]
    simp only [edge,h,j,mul_sub,mul_add,gen_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

set_option maxHeartbeats 800000 in
lemma laws (k R : Type) [CommRing k] [CommRing R] : (MacLane k R).IsDGRing := by
  let A := MacLane k R
  refine ⟨internalQ, gen_one (k := k) (R := R) ▸ gen_mem (1 : Cube R) (1:k), ?_,
    map_add dQ, ?_, ?_, ddq, ?_⟩
  · intro m n x hx y hy
    refine hind (P := fun u => u * y ∈ A.deg (m+n)) hx (by simp)
      (fun _ _ u v => by rw [add_mul]; exact add_mem u v) ?_
    intro f a hf
    refine hind (P := fun v => gen k f a * v ∈ A.deg (m+n)) hy (by simp)
      (fun _ _ u v => by rw [mul_add]; exact add_mem u v) ?_
    intro g b hg
    rw [gen_mul,← hf,← hg]
    exact gen_mem (f*g) _
  · intro x hx
    refine hind (P := fun u => dQ u = 0) hx (map_zero _) (fun _ _ h j => by simp [h,j]) ?_
    intro f a h; simp [dgen,diff,h]
  · intro n x hx
    refine hind (P := fun u => dQ u ∈ A.deg n) hx (by simp)
      (fun _ _ h j => by rw [map_add]; exact add_mem h j) ?_
    intro f a h
    rw [dgen,diff]
    apply AddSubgroup.sum_mem
    intro i hi
    replace hi := mem_range.mp hi
    have u (g : Cube R) (hg : g.dim = n) : gen k g a ∈ A.deg n := hg ▸ gen_mem g a
    apply AddSubgroup.zsmul_mem
    exact sub_mem (add_mem (u _ (by simp [face,h]; omega)) (u _ (by simp [face,h]; omega)))
      (u _ (by simp [faceAdd,h]; omega))
  · intro n x hx y
    refine hind (P := fun u => dQ (u*y) = dQ u * y + (-1:Q k R)^n * (u * dQ y)) hx
      (by simp) (fun _ _ h j => by simp only [add_mul,map_add,h,j,mul_add]; abel) ?_
    intro f a hf; subst n
    refine qind (P := fun v => dQ (gen k f a*v) = dQ (gen k f a) * v +
      (-1:Q k R)^f.dim * (gen k f a * dQ v)) y
      (by simp) (fun _ _ h j => by simp only [mul_add,map_add,h,j]; abel) (fun g b => diff_mul f g a b)
end

/-
二、有限阶方程。cv 是卷积，tw 在第 i 项乘以 (-1)^(q*i)，cn 仅在第 s 项取值 p。
要求 q*s = 2，a₀ = 0，aᵢ 的次数为 q*i-1，且 d a = tw(a) * a + cn。
q = 2 时对应 p 的零同伦及其高阶相容性，q = 1 时从一个平方等于 p 的元素出发。
-/
open Finset.HasAntidiagonal
section
variable {S T : Type} [Ring S] [Ring T]
def cv (a b : ℕ → S) (n : ℕ) := ∑ t ∈ antidiagonal n, a t.1 * b t.2

lemma cv_assoc (a b c : ℕ → S) : cv (cv a b) c = cv a (cv b c) := by
  have e (x y : ℕ → S) : PowerSeries.mk (cv x y) = PowerSeries.mk x * PowerSeries.mk y := by
    ext n; simp [PowerSeries.coeff_mul,cv]
  funext n
  have z := congrArg (PowerSeries.coeff (R := S) n)
    (show PowerSeries.mk (cv (cv a b) c) = PowerSeries.mk (cv a (cv b c)) by simp only [e,mul_assoc])
  simpa using z
lemma cv_add (a b c : ℕ → S) : cv a (b+c) = cv a b + cv a c := by
  funext n; simp [cv,mul_add,sum_add_distrib]
lemma add_cv (a b c : ℕ → S) : cv (a+b) c = cv a c + cv b c := by
  funext n; simp [cv,add_mul,sum_add_distrib]
lemma cv_sub (a b c : ℕ → S) : cv a (b-c) = cv a b - cv a c := by
  funext n; simp [cv,mul_sub,sum_sub_distrib]
lemma sub_cv (a b c : ℕ → S) : cv (a-b) c = cv a c - cv b c := by
  funext n; simp [cv,sub_mul,sum_sub_distrib]

def tw (q : ℕ) : (ℕ → S) →+ (ℕ → S) where
  toFun a n := (-1:ℤ)^(q*n) • a n
  map_add' x y := by ext n; simp [smul_add]
  map_zero' := by ext n; simp
lemma tw_app (q : ℕ) (a : ℕ → S) (n : ℕ) : tw q a n = (-1:ℤ)^(q*n) • a n := rfl
lemma tw_cv (q : ℕ) (a b : ℕ → S) : tw q (cv a b) = cv (tw q a) (tw q b) := by
  funext n
  rw [tw_app,cv,smul_sum]
  apply sum_congr rfl
  intro t ht
  rw [tw_app,tw_app,← HasAntidiagonal.mem_antidiagonal.mp ht,Nat.mul_add,pow_add,mul_smul,
    smul_mul_assoc,mul_smul_comm]
lemma tw_tw (q : ℕ) (a : ℕ → S) : tw q (tw q a) = a := by
  funext n; rw [tw_app,tw_app,smul_smul,← mul_pow]; simp

def cn (s p : ℕ) (n : ℕ) : S := if n = s then p else 0
lemma tw_cn {q s : ℕ} (h : q*s=2) (p : ℕ) :
    tw q (cn s p : ℕ → S) = cn s p := by
  funext n; rw [tw_app,cn]; split <;> simp_all
lemma cv_cn (s p : ℕ) (a : ℕ → S) : cv a (cn s p) = cv (cn s p) a := by
  funext n
  unfold cv
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply sum_congr rfl
  intro t _
  simp only [cn,Prod.fst_swap,Prod.snd_swap]; split <;> simp [Nat.cast_comm]
lemma cv_map (f : S →+* T) (x y : ℕ → S) :
    f ∘ cv x y = cv (f ∘ x) (f ∘ y) := by funext n; simp [cv]
lemma tw_map (q : ℕ) (f : S →+* T) (x : ℕ → S) :
    tw q (f ∘ x) = f ∘ tw q x := by funext n; simp [tw_app]
lemma cv_vanish {a b : ℕ → S} {n : ℕ}
    (h : ∀ i < n, a i = 0) (e : b 0 = 0) :
    cv a b n = 0 ∧ cv b a n = 0 := by
  constructor <;> apply sum_eq_zero <;> rintro ⟨i,j⟩ ht <;>
    simp only [HasAntidiagonal.mem_antidiagonal] at ht
  · by_cases hj : j = 0
    · simp [hj,e]
    · simp [h i (by omega)]
  · by_cases hi : i = 0
    · simp [hi,e]
    · simp [h j (by omega)]

lemma cv_congr {a b c d : ℕ → S} {n : ℕ}
    (ha : a 0 = 0) (hd : d 0 = 0)
    (h : ∀ i < n, a i = c i) (e : ∀ i < n, b i = d i) :
    cv a b n = cv c d n := by
  have u := (cv_vanish (a := a-c) (n := n) (fun i hi => sub_eq_zero.mpr (h i hi)) hd).1
  have v := (cv_vanish (a := b-d) (n := n) (fun i hi => sub_eq_zero.mpr (e i hi)) ha).2
  rw [sub_cv,Pi.sub_apply] at u
  rw [cv_sub,Pi.sub_apply] at v
  exact (sub_eq_zero.mp v).trans (sub_eq_zero.mp u)
end

section
variable {A B : DG} {f : A.carrier →+* B.carrier}
def deriv (H : A.IsDGRing) : A.carrier →+ A.carrier where
  toFun := A.d
  map_add' := H.d_add
  map_zero' := H.d_zero _ (A.deg 0).zero_mem

lemma dmem (H : A.IsDGRing) {n : ℕ} {x : A.carrier} (hx : x ∈ A.deg n) :
    A.d x ∈ A.deg (n-1) := by
  cases n with
  | zero => rw [H.d_zero _ hx]; exact zero_mem _
  | succ n => exact H.d_mem _ _ hx

def part (H : A.IsDGRing) (n : ℕ) : A.carrier →+ A.carrier :=
  (A.deg n).subtype.comp ((DFinsupp.evalAddMonoidHom n).comp
    (AddEquiv.ofBijective _ H.internal).symm.toAddMonoidHom)

lemma part_mem (H : A.IsDGRing) (n) (x : A.carrier) : part H n x ∈ A.deg n :=
  Subtype.property _
lemma part_hom (H : A.IsDGRing) (n : ℕ) {m} {x : A.carrier} (hx : x ∈ A.deg m) :
    part H n x = if m = n then x else 0 := by
  let e := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom A.deg) H.internal
  have u : e.symm x = DirectSum.of (fun i => ↥(A.deg i)) m ⟨x,hx⟩ := by
    apply e.injective; rw [AddEquiv.apply_symm_apply]
    exact (DirectSum.coeAddMonoidHom_of A.deg m ⟨x,hx⟩).symm
  change (e.symm x n : A.carrier) = _
  rw [u,DirectSum.coe_of_apply]; split <;> rfl
lemma graded_ext (H : A.IsDGRing) (L K : A.carrier →+ B.carrier)
    (h : ∀ n x, x ∈ A.deg n → L x = K x) (x : A.carrier) : L x = K x := by
  obtain ⟨y,rfl⟩ := H.internal.surjective x
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i a => rw [DirectSum.coeAddMonoidHom_of]; exact h i a a.property
  | add _ _ u v => rw [map_add,map_add,map_add,u,v]
lemma part_d (H : A.IsDGRing) (n) (x : A.carrier) :
    A.d (part H (n+1) x) = part H n (A.d x) := by
  refine graded_ext (B := A) H ((deriv H).comp (part H (n+1))) ((part H n).comp (deriv H)) ?_ x
  intro m y hy
  change A.d (part H _ y) = part H n (A.d y)
  rw [part_hom H _ hy]
  cases m with
  | zero => simp [H.d_zero y hy,H.d_zero 0 (zero_mem _)]
  | succ m =>
    rw [part_hom H _ (H.d_mem m y hy)]
    simp only [Nat.succ.injEq]; split <;> simp [H.d_zero 0 (zero_mem _)]
lemma part_map (H : A.IsDGRing) (K : B.IsDGRing) (hf : DG.IsQuasiIso f) (n) (x) :
    f (part H n x) = part K n (f x) := by
  refine graded_ext H (f.toAddMonoidHom.comp (part H n)) ((part K n).comp f.toAddMonoidHom) ?_ x
  intro m y hy
  change f (part H n y) = part K n (f y)
  rw [part_hom H _ hy,part_hom K _ (hf.map_deg m y hy)]; split <;> simp

lemma lift_step (H : A.IsDGRing) (K : B.IsDGRing) (hf : DG.IsQuasiIso f)
    {m : ℕ} {r : A.carrier} {t : B.carrier} (ht : t ∈ B.deg m)
    (hr : r ∈ A.deg (m-1)) (hr0 : m = 0 → r = 0)
    (dr : A.d r = 0) (dt : B.d t = f r) :
    ∃ x y, x ∈ A.deg m ∧ y ∈ B.deg (m+1) ∧ A.d x = r ∧ t = f x + B.d y := by
  obtain ⟨u,hu⟩ := hf.inj r dr ⟨t,dt⟩
  have dt' : B.d (t-f u) = 0 := by
    change deriv K (t-f u) = 0; rw [map_sub]
    change B.d t - B.d (f u) = 0; rw [dt,← hf.map_d,hu,sub_self]
  obtain ⟨z,y,hz,hy⟩ := hf.surj _ dt'
  have e : t = f (u+z) + B.d y := by
    rw [sub_eq_iff_eq_add.mp hy,map_add]; abel
  refine ⟨part H m (u+z), part K (m+1) y, part_mem .., part_mem .., ?_, ?_⟩
  · cases m with
    | zero => rw [H.d_zero _ (part_mem ..),hr0 rfl]
    | succ m =>
      rw [part_d,H.d_add,hu,hz,add_zero,part_hom H m hr]; simp
  · rw [part_map H K hf,part_d,← map_add,← e,part_hom K _ ht,if_pos rfl]
end

section
variable {A B : DG} {q s p : ℕ}
abbrev SeqA (A : DG) := ℕ → A.carrier
def gr (A : DG) (q r : ℕ) (a : SeqA A) :=
  a 0 = 0 ∧ ∀ i, a i ∈ A.deg (q*i-r)
def ds (H : A.IsDGRing) : SeqA A →+ SeqA A where
  toFun a := A.d ∘ a
  map_zero' := by funext n; exact H.d_zero _ (zero_mem _)
  map_add' a b := by funext i; exact H.d_add _ _
lemma ds_app (H : A.IsDGRing) (a : SeqA A) (n) : ds H a n = A.d (a n) := rfl
lemma ds_tw (H : A.IsDGRing) (a : SeqA A) (q) : ds H (tw q a) = tw q (ds H a) := by
  funext n; rw [tw_app,ds_app,tw_app]; exact map_zsmul (deriv H) _ _
lemma gr_tw {a : SeqA A} {r : ℕ} (ha : gr A q r a) : gr A q r (tw q a) :=
  ⟨by simp [tw_app,ha.1], fun i => (A.deg _).zsmul_mem (ha.2 i) _⟩
lemma gr_map {a : SeqA A} {r : ℕ} (ha : gr A q r a) {f : A.carrier →+* B.carrier}
    (hf : DG.IsQuasiIso f) : gr B q r (f ∘ a) :=
  ⟨by simp [ha.1], fun i => hf.map_deg _ _ (ha.2 i)⟩

lemma ds_cv (H : A.IsDGRing) (hq : 0 < q) {a : SeqA A} (b : SeqA A)
    {r : ℕ} (hr : r ≤ 1) (ha : gr A q r a) :
    ds H (cv a b) = cv (ds H a) b + cv ((-1:ℤ)^r • tw q a) (ds H b) := by
  funext n
  change deriv H (cv a b n) = _
  rw [cv,map_sum,Pi.add_apply,cv,cv,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [Pi.smul_apply,tw_app,ds_app]
  rw [smul_smul,←pow_add,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc]
  change A.d _ = _
  by_cases h : i = 0
  · simp [h,ha.1,H.d_zero 0 (A.deg 0).zero_mem]
  have u := Nat.mul_pos hq (Nat.pos_of_ne_zero h)
  rw [H.leibniz _ _ (ha.2 i),show r+q*i=(q*i-r)+2*r by omega,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

/- cur 是方程的误差。err 测量两组解 u 和 b 之间由 h 给出的同伦。
下面两个恒等式保证在较低阶已经解出时，下一阶的误差给出可用拟同构消去的循环。 -/
def cur (H : A.IsDGRing) (q s p : ℕ) (a : SeqA A) :=
  ds H a - cv (tw q a) a - cn s p
def err (K : B.IsDGRing) (q : ℕ) (u b h : SeqA B) :=
  ds K h - u + b + cv (tw q h) u - cv b h

lemma bianchi (H : A.IsDGRing) (hq : 0 < q) (hs : q*s=2) {a : SeqA A}
    (ha : gr A q 1 a) (p : ℕ) :
    ds H (cur H q s p a) = cv a (cur H q s p a) - cv (tw q (cur H q s p a)) a := by
  have dd : ds H (ds H a) = 0 := by funext i; exact H.d_d _
  have dc : ds H (cn s p) = 0 := by
    funext i; rw [ds_app]; apply H.d_zero
    unfold cn; split
    · simpa using (A.deg 0).nsmul_mem H.one_mem p
    · exact zero_mem _
  simp only [cur,map_sub,dd,dc,ds_cv H hq a le_rfl (gr_tw ha),ds_tw,tw_tw,tw_cv,
    tw_cn hs,pow_one,neg_one_smul,cv_sub,sub_cv,cv_assoc,cv_cn]
  rw [show cv (-a) (ds H a) = -cv a (ds H a) by funext n; simp [cv,sum_neg_distrib]]
  abel

set_option maxHeartbeats 800000 in
lemma bianchi2 (K : B.IsDGRing) (hq : 0 < q) {u b h : SeqA B}
    (hb : gr B q 1 b) (hh : gr B q 0 h) (s p : ℕ) :
    ds K (err K q u b h) =
      -cur K q s p u + cur K q s p b + cv (tw q (err K q u b h)) u +
      cv h (cur K q s p u) - cv (cur K q s p b) h + cv (tw q b) (err K q u b h) := by
  have dd : ds K (ds K h) = 0 := by funext i; exact K.d_d _
  simp only [err,cur,map_sub,map_add,dd,ds_cv K hq u (by decide : 0 ≤ 1) (gr_tw hh),
    ds_cv K hq h le_rfl hb,ds_tw,tw_tw,tw_cv,pow_zero,one_smul,pow_one,neg_one_smul,
    cv_sub,sub_cv,cv_add,add_cv,cv_assoc,cv_cn]
  rw [show cv (-tw q b) (ds K h) = -cv (tw q b) (ds K h) by funext n; simp [cv,sum_neg_distrib]]
  abel

lemma map_cur (H : A.IsDGRing) (K : B.IsDGRing) {f : A.carrier →+* B.carrier}
    (hf : DG.IsQuasiIso f) (q s p) (a : SeqA A) :
    cur K q s p (f ∘ a) = f ∘ cur H q s p a := by
  unfold cur; rw [tw_map,← cv_map]
  funext i; simp only [Pi.sub_apply,ds_app,Function.comp_apply,map_sub,← hf.map_d,cn]
  split <;> simp

lemma gr_cv (H : A.IsDGRing) (hq : 0 < q) {a b : SeqA A}
    {r t : ℕ} (hr : r ≤ 1) (ht : t ≤ 1) (ha : gr A q r a) (hb : gr A q t b) (n) :
    cv a b n ∈ A.deg (q*n-r-t) := by
  apply AddSubgroup.sum_mem
  rintro ⟨i,j⟩ h
  have e : i+j=n := HasAntidiagonal.mem_antidiagonal.mp h
  by_cases hi : i=0
  · simp [hi,ha.1]
  by_cases hj : j=0
  · simp [hj,hb.1]
  have := Nat.mul_pos hq (Nat.pos_of_ne_zero hi)
  have := Nat.mul_pos hq (Nat.pos_of_ne_zero hj)
  rw [show q*n-r-t=q*i-r+(q*j-t) by rw [←e,Nat.mul_add]; omega]
  exact H.mul_mem _ _ _ (ha.2 i) _ (hb.2 j)

lemma gr_cur (H : A.IsDGRing) (hq : 0 < q) (hs : q*s=2) {a : SeqA A}
    (ha : gr A q 1 a) (p n) : cur H q s p a n ∈ A.deg (q*n-1-1) := by
  refine sub_mem (sub_mem (dmem H (ha.2 n)) (gr_cv H hq le_rfl le_rfl (gr_tw ha) ha n)) ?_
  unfold cn; split
  · subst n; rw [hs]; simpa using (A.deg 0).nsmul_mem H.one_mem p
  · exact zero_mem _
lemma gr_err (K : B.IsDGRing) (hq : 0 < q) {u b h : SeqA B}
    (hu : gr B q 1 u) (hb : gr B q 1 b) (hh : gr B q 0 h) (n) :
    err K q u b h n ∈ B.deg (q*n-1) :=
  sub_mem (add_mem (add_mem (sub_mem (dmem K (hh.2 n)) (hu.2 n)) (hb.2 n))
    (gr_cv K hq (by decide) le_rfl (gr_tw hh) hu n))
    (gr_cv K hq le_rfl (by decide) hb hh n)
lemma cur_low (H : A.IsDGRing) (hs : q*s=2) {a : SeqA A}
    (ha : gr A q 1 a) (p n) (hn : q*n=1) : cur H q s p a n = 0 := by
  have hn' : n = 1 := Nat.eq_one_of_dvd_one ⟨q, by rw [Nat.mul_comm,hn]⟩
  subst n
  have hn'' : 1 ≠ s := by intro e; rw [←e] at hs; omega
  have hd := H.d_zero (a 1) (by simpa [hn] using ha.2 1)
  simp [cur,ds_app,hd,cn,hn'',cv,Finset.Nat.sum_antidiagonal_succ,tw_app,ha.1]

def small {S : Type} [Zero S] (n : ℕ) (a : ℕ → S) := ∀ i < n, a i = 0
lemma small.tw' {S : Type} [Ring S] {a : ℕ → S} {n : ℕ} (h : small n a) (q) :
    small n (tw q a) := by intro i hi; simp [tw_app,h i hi]
lemma closed_cur (H : A.IsDGRing) (hq : 0 < q) (hs : q*s=2) {a : SeqA A}
    (ha : gr A q 1 a) {n} (hc : small n (cur H q s p a)) : A.d (cur H q s p a n) = 0 := by
  change ds H (cur H q s p a) n = 0
  rw [bianchi H hq hs ha,Pi.sub_apply,(cv_vanish hc ha.1).2,(cv_vanish (hc.tw' q) ha.1).1,sub_self]
lemma closed_err (K : B.IsDGRing) (hq : 0 < q) {u b h : SeqA B}
    (hu : gr B q 1 u) (hb : gr B q 1 b) (hh : gr B q 0 h) {n}
    (hc : small n (cur K q s p u)) (hd : small (n+1) (cur K q s p b))
    (he : small n (err K q u b h)) :
    B.d (err K q u b h n) = -cur K q s p u n := by
  have hd' : small n (cur K q s p b) := fun i hi => hd i (by omega)
  change ds K (err K q u b h) n = _
  rw [bianchi2 K hq hb hh s p]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,hd n (by omega),
    (cv_vanish (he.tw' q) hu.1).1,(cv_vanish hc hh.1).2,(cv_vanish hd' hh.1).1,
    (cv_vanish he (gr_tw hb).1).2,add_zero,sub_zero]

def patch {S : Type} [Ring S] (n : ℕ) (a : ℕ → S) (v : S) (i : ℕ) :=
  if i = n then a i + v else a i
lemma patch_lt {S : Type} [Ring S] {n i : ℕ} (a : ℕ → S) (v : S) (hi : i < n) :
    patch n a v i = a i := if_neg hi.ne
lemma gr_patch {r n : ℕ} {a : SeqA A} {x : A.carrier} (ha : gr A q r a)
    (hn : 0 < n) (hx : x ∈ A.deg (q*n-r)) : gr A q r (patch n a x) := by
  refine ⟨(patch_lt a x hn).trans ha.1,fun i => ?_⟩
  unfold patch; split
  · subst i; exact add_mem (ha.2 _) hx
  · exact ha.2 _
lemma patch_cur (H : A.IsDGRing) {a : SeqA A} (ha : gr A q 1 a) {n}
    (hn : 0 < n) (x : A.carrier) {i} (hi : i ≤ n) :
    cur H q s p (patch n a x) i = cur H q s p a i + if i=n then A.d x else 0 := by
  have e := cv_congr (n := i) (a := tw q (patch n a x)) (b := patch n a x)
    (c := tw q a) (d := a) (by simp [tw_app,patch_lt a x hn,ha.1]) ha.1
    (by intro j hj; simp [tw_app,patch_lt a x (hj.trans_le hi)]) (fun j hj => patch_lt a x (hj.trans_le hi))
  simp only [cur,Pi.sub_apply,e,ds_app,patch]
  split <;> try rw [H.d_add]
  all_goals abel
lemma patch_err (K : B.IsDGRing) {u b h : SeqA B}
    (hu : gr B q 1 u) (hb : gr B q 1 b) (hh : gr B q 0 h) {n}
    (hn : 0 < n) (x y : B.carrier) {i} (hi : i ≤ n) :
    err K q (patch n u x) b (patch n h y) i =
      err K q u b h i + if i=n then B.d y - x else 0 := by
  have e := cv_congr (n := i) (a := tw q (patch n h y)) (b := patch n u x)
    (c := tw q h) (d := u) (by simp [tw_app,patch_lt h y hn,hh.1]) hu.1
    (by intro j hj; simp [tw_app,patch_lt h y (hj.trans_le hi)]) (fun j hj => patch_lt u x (hj.trans_le hi))
  have z := cv_congr (n := i) (a := b) (b := patch n h y) (c := b)
    hb.1 hh.1 (fun _ _ => rfl) (fun j hj => patch_lt h y (hj.trans_le hi))
  simp only [err,Pi.sub_apply,Pi.add_apply,e,z,ds_app,patch]
  split <;> try rw [K.d_add]
  all_goals abel

def sys (A : DG) (q s p N : ℕ) := ∃ a : SeqA A, gr A q 1 a ∧
  ∀ i < N, A.d (a i) = cv (tw q a) a i + cn s p i

lemma sys_iff (H : A.IsDGRing) (q s p N) : sys A q s p N ↔
    ∃ a, gr A q 1 a ∧ small N (cur H q s p a) := by
  simp only [sys,small,cur,Pi.sub_apply,ds_app,sub_eq_iff_eq_add',zero_add,add_comm]

set_option maxHeartbeats 800000 in
lemma back (H : A.IsDGRing) (K : B.IsDGRing) {f : A.carrier →+* B.carrier}
    (hf : DG.IsQuasiIso f) (hq : 0 < q) (hs : q*s = 2) {N}
    (hB : sys B q s p N) : sys A q s p N := by
  rw [sys_iff K] at hB
  rw [sys_iff H]
  obtain ⟨b,hb,hc⟩ := hB
  have init (C : DG) (r) : gr C q r 0 := ⟨rfl,fun _ => zero_mem _⟩
  have aux (n : ℕ) (hn : n ≤ N) :
      ∃ (a : SeqA A) (h : SeqA B), gr A q 1 a ∧ gr B q 0 h ∧
      small n (cur H q s p a) ∧ small n (err K q (f ∘ a) b h) := by
    induction n with
    | zero => exact ⟨0,0,init ..,init ..,fun i hi => by omega,fun i hi => by omega⟩
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        have hsz : 0 ≠ s := by rintro rfl; simp at hs
        refine ⟨0,0,init ..,init ..,?_,?_⟩ <;> intro i hi <;> have : i = 0 := by omega
        · subst i; simp [cur,cv,cn,hsz]
        · subst i; simp [err,cv,hb.1]
      have nh := Nat.pos_of_ne_zero hn0
      have pos := Nat.mul_pos hq nh
      obtain ⟨a,h,ha,hh,ca,eh⟩ := ih (by omega)
      have cu : small n (cur K q s p (f ∘ a)) := by
        rw [map_cur H K hf]
        intro i hi; simp [ca i hi]
      have dt := closed_err K hq (gr_map ha hf) hb hh cu (fun i hi => hc i (by omega)) eh
      rw [map_cur H K hf,Function.comp_apply,← map_neg] at dt
      obtain ⟨x,y,hx,hy,dx,dy⟩ :=
        lift_step H K hf (gr_err K hq (gr_map ha hf) hb hh n)
          (neg_mem (gr_cur H hq hs ha p n))
          (fun e => by rw [cur_low H hs ha p n (by omega),neg_zero])
          (by change deriv H (-_) = 0; rw [map_neg]; exact (congrArg Neg.neg (closed_cur H hq hs ha ca)).trans neg_zero)
          dt
      have hy' : -y ∈ B.deg (q*n-0) := by
        rw [show q*n-0 = q*n-1+1 by omega]; exact neg_mem hy
      refine ⟨patch n a x,patch n h (-y),gr_patch ha nh hx,gr_patch hh nh hy',?_,?_⟩
      · intro i hi
        rw [patch_cur H ha nh x (Nat.le_of_lt_succ hi)]
        split
        · subst i; rw [dx,add_neg_cancel]
        · rw [ca i (by omega),add_zero]
      · intro i hi
        have em : f ∘ patch n a x = patch n (f ∘ a) (f x) := by
          funext j; simp only [Function.comp_apply,patch]; split <;> simp
        rw [em,patch_err K (gr_map ha hf) hb hh nh _ _ (Nat.le_of_lt_succ hi)]
        split
        · subst i; rw [dy,show B.d (-y) = -B.d y from map_neg (deriv K) y]; abel
        · rw [eh i (by omega),add_zero]
  obtain ⟨a,_,ha,_,h,_⟩ := aux N le_rfl
  exact ⟨a,ha,h⟩

lemma transfer (hq : 0 < q) (hs : q*s=2) (p N : ℕ) (e : A.Equivalent B) :
    sys A q s p N ↔ sys B q s p N := by
  induction e with
  | rel A B h =>
    obtain ⟨H,K,f,hf⟩ := h
    refine ⟨?_,back H K hf hq hs⟩
    rw [sys_iff H,sys_iff K]
    rintro ⟨a,ha,c⟩
    refine ⟨f ∘ a,gr_map ha hf,?_⟩
    rw [map_cur H K hf]
    intro i hi; simp [c i hi]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j
end

/-
三、循环群的周期复形。J 是循环移位减去恒等，normM 是所有移位之和。
每个基点 a 给出由 U、E 组成的收缩同伦，且相邻两个相同的收缩同伦复合为零。
-/
section
variable {p : ℕ} [Fact p.Prime]
abbrev Mat (p : ℕ) := Matrix (ZMod p) (ZMod p) (ZMod p)
def sh (p : ℕ) : Mat p := Matrix.of fun i j => if i+1=j then 1 else 0
def J (p : ℕ) [Fact p.Prime] : Mat p := sh p - 1
def normM (p : ℕ) : Mat p := Matrix.of fun _ _ => 1
def E (a : ZMod p) : Mat p := Matrix.of fun i j => if i=a ∧ j=a then 1 else 0
def U (a : ZMod p) : Mat p := Matrix.of fun i j =>
  if 0 < (i-a).val ∧ (i-a).val ≤ (j-a).val then -1 else 0

lemma shmul (X : Mat p) (i j) : (sh p * X) i j = X (i+1) j := by
  simp [Matrix.mul_apply,sh]
lemma mulsh (X : Mat p) (i j) : (X * sh p) i j = X i (j-1) := by
  simp [Matrix.mul_apply,sh,eq_sub_iff_add_eq.symm]
lemma Jnil (p : ℕ) [Fact p.Prime] : J p ^ p = 0 := by
  have u (n : ℕ) (i j : ZMod p) : (sh p ^ n) i j = if i + n = j then 1 else 0 := by
    induction n generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ n ih => rw [pow_succ',shmul,ih]; simp [add_comm,add_left_comm]
  have e : sh p ^ p = 1 := by ext i j; simp [u,Matrix.one_apply]
  rw [J, sub_pow_char_of_commute p (Commute.one_right (sh p)),one_pow,e,sub_self]

lemma upval (i : ZMod p) : (i+1).val = i.val + 1 ∨
    ((i+1).val = 0 ∧ i.val+1=p) := by
  rw [ZMod.val_add,ZMod.val_one]
  have := i.val_lt
  by_cases h : i.val + 1 < p
  · exact .inl (Nat.mod_eq_of_lt h)
  · right; rw [show i.val+1=p by omega]; simp

set_option maxHeartbeats 800000 in
lemma JU (a : ZMod p) : J p * U a + E a * normM p = 1 := by
  ext i j
  have e : (E a * normM p) i j = if i=a then 1 else 0 := by
    by_cases hi : i=a <;> simp [Matrix.mul_apply,E,normM,hi]
  rw [J,sub_mul,one_mul,Matrix.add_apply,e,Matrix.sub_apply,shmul,Matrix.one_apply]
  simp only [U,Matrix.of_apply,show i+1-a=i-a+1 by abel]
  have u := upval (i-a)
  have v := (j-a).val_lt
  have ei : i=a ↔ (i-a).val=0 := by simp [sub_eq_zero]
  have ej : i=j ↔ (i-a).val=(j-a).val := by rw [(ZMod.val_injective p).eq_iff]; simp
  have hp := (Fact.out : p.Prime).one_lt
  rw [if_congr ei rfl rfl,if_congr ej rfl rfl]
  split_ifs <;> first | omega | simp

set_option maxHeartbeats 800000 in
lemma UJ (a : ZMod p) : normM p * E a + U a * J p = 1 := by
  ext i j
  have e : (normM p * E a) i j = if j=a then 1 else 0 := by
    by_cases hj : j=a <;> simp [Matrix.mul_apply,E,normM,hj]
  rw [J,mul_sub,mul_one,Matrix.add_apply,e,Matrix.sub_apply,mulsh,Matrix.one_apply]
  have u := upval (j-1-a)
  rw [show j-1-a+1=j-a by abel] at u
  have v := (i-a).val_lt
  have ei : j=a ↔ (j-a).val=0 := by simp [sub_eq_zero]
  have ej : i=j ↔ (i-a).val=(j-a).val := by rw [(ZMod.val_injective p).eq_iff]; simp
  rw [if_congr ei rfl rfl,if_congr ej rfl rfl]
  simp only [U,Matrix.of_apply]
  split_ifs <;> first | omega | simp

lemma UE (a : ZMod p) : U a * E a = 0 ∧ E a * U a = 0 := by
  constructor <;> ext i j <;> rw [Matrix.mul_apply, Matrix.zero_apply] <;>
    apply sum_eq_zero <;> intro k _ <;> by_cases h : k=a <;> simp [E,U,h]

abbrev Col (p : ℕ) := ZMod p → Bool
def wt (c : Col p) (i : ZMod p) : ZMod p := if c i then 1 else 0
def mass (c : Col p) : ZMod p := ∑ i, wt c i
def lab (c : Col p) := (∑ i, i * wt c i) / mass c
def rot (p : ℕ) : Equiv.Perm (Col p) := Equiv.arrowCongr (Equiv.subRight 1) (Equiv.refl _)
lemma rot_app (c : Col p) (i) : rot p c i = c (i+1) := rfl
lemma mass_rot (c : Col p) : mass (rot p c) = mass c :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (wt c)
lemma lab_rot (c : Col p) (hc : mass c ≠ 0) : lab (rot p c) = lab c - 1 := by
  have u : ∑ i, i * wt (rot p c) i = ∑ i, (i-1) * wt c i := by
    rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun i => (i-1) * wt c i)]
    apply sum_congr rfl; intro i _
    change i * wt c (i+1) = (i+1-1)*wt c (i+1)
    rw [add_sub_cancel_right]
  rw [lab,lab,u,mass_rot]
  simp only [sub_mul,one_mul,sum_sub_distrib]
  rw [sub_div,show (∑ i, wt c i) / mass c = 1 from div_self hc]

lemma mass_ct (b : Bool) : mass (fun _ : ZMod p => b) = 0 := by
  cases b <;> simp [mass,wt,ZMod.card]
lemma mass_ne (c : Col p) (u : c ≠ fun _ => false) (v : c ≠ fun _ => true) : mass c ≠ 0 := by
  let s := univ.filter (fun i => c i = true)
  have e : mass c = (s.card : ZMod p) := by simp [s,mass,wt]
  have h : 0 < s.card := by
    rw [card_pos]
    by_contra h
    apply u; funext i
    cases he : c i
    · rfl
    · exact (h ⟨i,by simp [s,he]⟩).elim
  have t : s.card < p := by
    suffices s.card < (univ : Finset (ZMod p)).card by simpa [ZMod.card] using this
    apply card_lt_card
    refine ⟨subset_univ _,fun H => v (funext fun i => (mem_filter.mp (H (mem_univ i))).2)⟩
  rw [e,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h t

def Dm (p : ℕ) [Fact p.Prime] (b : Bool) : Mat p := if b then J p else normM p
def hh (b : Bool) (c : Col p) : Mat p :=
  if mass c = 0 then 0 else if b then E (lab c) else U (lab c)
lemma hh_ct (b t : Bool) : hh b (fun _ : ZMod p => t) = 0 := by simp [hh,mass_ct]
lemma hh_sq (b : Bool) (c : Col p) : hh b c * hh (!b) c = 0 := by
  by_cases h : mass c = 0
  · simp [hh,h]
  cases b <;> simp [hh,h,(UE (lab c)).1,(UE (lab c)).2]
lemma hh_id (b : Bool) (c : Col p) :
    Dm p b * hh (!b) c + hh b c * Dm p (!b) = if mass c = 0 then 0 else 1 := by
  by_cases h : mass c = 0
  · simp [hh,h]
  cases b <;> simp [hh,Dm,h,JU,UJ]

def mv (p : ℕ) [Fact p.Prime] : Mat p ≃+* Mat p :=
  (Matrix.reindexRingEquiv _ (Equiv.subRight 1))
lemma mv_app (X : Mat p) (i j) : mv p X i j = X (i+1) (j+1) := rfl
lemma hh_rot (b : Bool) (c : Col p) : hh b (rot p c) = mv p (hh b c) := by
  by_cases h : mass c = 0
  · simp [hh,mass_rot,h]
  ext i j
  rw [mv_app]
  simp only [hh,mass_rot,if_neg h,lab_rot c h]
  cases b
  · simp [U,show i-(lab c-1)=i+1-lab c by abel,show j-(lab c-1)=j+1-lab c by abel]
  · simp [E,eq_sub_iff_add_eq]
end

section
variable {p : ℕ}
abbrev W (p : ℕ) := ℕ → Col p
abbrev Wt (p : ℕ) := W p → ZMod p
def put (i : ℕ) (c : Col p) (w : W p) : W p :=
  fun j => if j < i then w j else if j=i then c else w (j-1)
def hd (c : Col p) (w : W p) := put 0 c w
@[simp] lemma hd0 (c : Col p) (w : W p) : hd c w 0 = c := rfl
@[simp] lemma hd1 (c : Col p) (w : W p) (j : ℕ) : hd c w (j+1) = w j := by simp [hd,put]
def endb (b : Bool) (n : ℕ) : Bool := Nat.rec b (fun _ t => !t) n
@[simp] lemma eb0 (b) : endb b 0 = b := rfl
lemma eb1 (b n) : endb b (n+1) = !endb b n := rfl
lemma ebn (b n) : endb (!b) n = !endb b n := by induction n <;> simp_all [eb1]
lemma eb2 (b n) : endb b (2*n) = b := by induction n <;> simp_all [Nat.mul_succ,eb1]
lemma eb3 (b n) (h : 0 < n) : endb b (2*n-1) = !b := by
  have e := eb2 b n
  rw [show 2*n=2*n-1+1 by omega,eb1] at e
  simpa using congrArg Bool.not e

/- 在 p 个顶点组成的有序组上求和，依次为每一列插入收缩同伦。
常值列贡献零。非恒定列用 lab 选取基点，它随循环移位而平移。 -/
variable [Fact p.Prime]
def ev (p : ℕ) [Fact p.Prime] : ℕ → Bool → Wt p →+ Mat p
  | 0, _ =>
    { toFun := fun F => F (fun _ _ => false) • (1 : Mat p)
      map_zero' := by simp
      map_add' := by intros; simp [add_smul] }
  | n+1,b =>
    { toFun := fun F => ∑ c : Col p, hh b c * ev p n (!b) (F ∘ hd c)
      map_zero' := by simp [Function.comp_def,show (fun _ : W p => (0:ZMod p)) = 0 from rfl]
      map_add' := by
        intro F G
        simp only [show ∀ c : Col p, (F+G) ∘ hd c = F ∘ hd c + G ∘ hd c from fun _ => rfl,
          map_add,mul_add,sum_add_distrib] }
lemma ev0 (F : Wt p) (b) : ev p 0 b F = F (fun _ _ => false) • (1 : Mat p) := rfl
lemma ev1 (F : Wt p) (n b) :
    ev p (n+1) b F = ∑ c : Col p, hh b c * ev p n (!b) (F ∘ hd c) := rfl

lemma ev_scale (n : ℕ) (F : Wt p) (b) (a : ZMod p) :
    ev p n b (a • F) = a • ev p n b F := by
  induction n generalizing F b with
  | zero => simp [ev0,mul_smul]
  | succ n ih =>
    rw [ev1,ev1,smul_sum]
    apply sum_congr rfl
    intro c _
    rw [show (a • F) ∘ hd c = a • (F ∘ hd c) from rfl,ih,mul_smul_comm]
def wdep (n : ℕ) (F : Wt p) := ∀ w v, (∀ i < n, w i = v i) → F w = F v
lemma ev_mul (n m : ℕ) (b) (F G : Wt p) (h : wdep n F) :
    ev p (n+m) b (fun w => F w * G (fun i => w (i+n))) =
      ev p n b F * ev p m (endb b n) G := by
  induction n generalizing F b with
  | zero =>
    have e : (fun w => F w * G (fun i => w (i+0))) =
        F (fun _ _ => false) • G := by
      funext w; rw [h w (fun _ _ => false) (by simp)]; rfl
    rw [e,ev_scale,ev0,eb0,Nat.zero_add,smul_mul_assoc,one_mul]
  | succ n ih =>
    rw [Nat.succ_add,ev1,ev1,sum_mul]
    apply sum_congr rfl
    intro c _
    have t : wdep n (F ∘ hd c) := by
      intro w v hw; apply h; rintro (_|i) hi
      · rfl
      · simp [hw i (by omega)]
    rw [mul_assoc,eb1,← ebn,← ih (!b) _ t]
    simp [Function.comp_def,← Nat.add_assoc]

lemma ev_slab (n : ℕ) (b) (F : Wt p) {i : ℕ} (hi : i < n) (t : Bool)
    (h : ∀ w, w i ≠ (fun _ => t) → F w = 0) : ev p n b F = 0 := by
  induction n generalizing F b i with
  | zero => omega
  | succ n ih =>
    rw [ev1]; apply sum_eq_zero; intro c _
    cases i with
    | zero =>
      by_cases e : c = (fun _ => t)
      · rw [e,hh_ct,zero_mul]
      · rw [show F ∘ hd c = 0 from funext fun w => h _ e,map_zero,mul_zero]
    | succ i =>
      rw [ih (!b) _ (by omega : i < n) (by intro w hw; exact h _ (by simpa using hw)),mul_zero]

lemma ev_diag (n : ℕ) (b) (F : Wt p) {i : ℕ} (hi : i+1 < n)
    (h : ∀ w, w i ≠ w (i+1) → F w = 0) : ev p n b F = 0 := by
  induction n generalizing F b i with
  | zero => omega
  | succ n ih =>
    rw [ev1]; apply sum_eq_zero; intro c _
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [ev1,mul_sum]; apply sum_eq_zero; intro d _
        by_cases e : c=d
        · rw [←e,←mul_assoc,hh_sq,zero_mul]
        · rw [show (F ∘ hd c) ∘ hd d = 0 from funext fun w => h _ (by simpa using e),
            map_zero,mul_zero,mul_zero]
    | succ i =>
      rw [ih (!b) _ (by omega : i+1 < n) (by intro w hw; exact h _ (by simpa using hw)),mul_zero]

def cut (F : Wt p) (i : ℕ) : Wt p :=
  F ∘ put i (fun _ => false) + F ∘ put i (fun _ => true) - ∑ c : Col p, F ∘ put i c
lemma cut_hd (F : Wt p) (i) (c : Col p) :
    cut F (i+1) ∘ hd c = cut (F ∘ hd c) i := by
  have e (w : W p) (d : Col p) : put (i+1) d (hd c w) = hd c (put i d w) := by
    funext j; cases j with
    | zero => rfl
    | succ j =>
      rw [hd1]
      simp only [put,Nat.succ_lt_succ_iff,Nat.succ.injEq,hd1,Nat.add_sub_cancel]
      split_ifs <;> first | rfl | (simp [hd,put,show j ≠ 0 by omega])
  funext w; simp [cut,Function.comp_apply,Finset.sum_apply,e]

def bound (n : ℕ) (b) (F : Wt p) :=
  ∑ i ∈ range n, (-1:ℤ)^i • ev p (n-1) b (cut F i)
lemma bound_succ (n : ℕ) (b) (F : Wt p) :
    bound (n+1) b F = ev p n b (cut F 0) -
      ∑ c : Col p, hh b c * bound n (!b) (F ∘ hd c) := by
  unfold bound
  rw [sum_range_succ',Nat.add_sub_cancel,pow_zero,one_smul,add_comm,sub_eq_add_neg]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [ev1,cut_hd,mul_sum,pow_succ,mul_neg_one,neg_smul,sum_neg_distrib,
      Nat.add_sub_cancel,smul_sum,mul_smul_comm]
    rw [sum_comm]
lemma hh_total (F : Col p → Mat p) (b) :
    ∑ c : Col p, (Dm p b * hh (!b) c + hh b c * Dm p (!b)) * F c =
      (∑ c, F c) - (F (fun _ => false) + F (fun _ => true)) := by
  let u : Col p := fun _ => false
  let v : Col p := fun _ => true
  have huv : u ≠ v := by intro e; exact Bool.false_ne_true (congrFun e 0)
  rw [← (sum_ite_eq' univ u F).trans (if_pos (mem_univ u)),
      ← (sum_ite_eq' univ v F).trans (if_pos (mem_univ v)),← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [hh_id]
  by_cases a : c = u
  · subst c; simp only [if_neg huv]; simp [u,mass_ct]
  by_cases d : c = v
  · subst c; simp only [if_neg huv.symm]; simp [v,mass_ct]
  simp [mass_ne c a d,a,d]
set_option maxHeartbeats 800000 in
lemma bound_eq (n : ℕ) (b) (F : Wt p) :
    bound n b F = -(Dm p b * ev p n (!b) F) +
      (-1:ℤ)^n • (ev p n b F * Dm p (endb b n)) := by
  induction n generalizing b F with
  | zero => simp [bound,ev0]
  | succ n ih =>
    have e := hh_total (fun c => ev p n b (F ∘ hd c)) b
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at e
    have j : ev p n b (cut F 0) =
        -(Dm p b * ∑ c, hh (!b) c * ev p n b (F ∘ hd c)) -
        ∑ c, hh b c * (Dm p (!b) * ev p n b (F ∘ hd c)) := by
      rw [cut,map_sub,map_add,map_sum,show ∀ a b : Mat p, -a - b = -(a+b) from fun a b => by abel,e]
      unfold hd; abel
    rw [bound_succ,j,ev1,ev1,Bool.not_not,eb1,←ebn,pow_succ,mul_neg_one,neg_smul,
      sum_mul,smul_sum]
    simp only [ih,Bool.not_not,mul_add,mul_neg,mul_smul_comm,sum_add_distrib,sum_neg_distrib,mul_assoc]
    abel

lemma ev_rot (F : Wt p) (n b) :
    ev p n b (fun w => F (fun i => rot p (w i))) = (mv p).symm (ev p n b F) := by
  apply (mv p).injective
  rw [RingEquiv.apply_symm_apply]
  induction n generalizing b F with
  | zero =>
    have e : (fun _ : ℕ => rot p (fun _ => false)) = (fun _ _ => false) := rfl
    rw [ev0,ev0,e]
    ext i j; simp [mv_app,Matrix.one_apply]
  | succ n ih =>
    rw [ev1,ev1,map_sum]
    apply Fintype.sum_equiv (rot p)
    intro c
    have e : (fun w => F (fun i => rot p (w i))) ∘ hd c =
        (fun w => (F ∘ hd (rot p c)) (fun i => rot p (w i))) := by
      funext w; simp only [Function.comp_apply]; congr 1
      funext i; cases i <;> simp
    rw [e,map_mul,← hh_rot,ih]
end

section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (ρ : R →+* ZMod p)
def weight (f : Cube R) (w : W p) : ZMod p := ∏ j, ρ (f.val (fun i => w i j))
lemma weight_dep (f : Cube R) : wdep f.dim (weight ρ f) := by
  intro w v h
  apply prod_congr rfl
  intro j _
  rw [f.dep _ (fun i => v i j) (fun i hi => congrFun (h i hi) j)]
lemma weight_mul (f g : Cube R) (w : W p) :
    weight ρ (f*g) w = weight ρ f w * weight ρ g (fun i => w (i+f.dim)) := by
  simp only [weight,vm,map_mul,prod_mul_distrib]
lemma weight_ins (f : Cube R) (i : ℕ) (t) (w : W p) :
    weight ρ (f.face i t) w = weight ρ f (put i (fun _ => t) w) := by
  apply prod_congr rfl
  intro j _
  simp only [Cube.face]
  congr 2; funext l; simp only [Cube.ins,put]; split_ifs <;> rfl
lemma weight_sum (f : Cube R) (i : ℕ) (w : W p) :
    weight ρ (f.faceAdd i) w = ∑ c : Col p, weight ρ f (put i c w) := by
  let G (j : ZMod p) (t : Bool) := ρ (f.val (Cube.ins i t (fun k => w k j)))
  have e : weight ρ (f.faceAdd i) w = ∏ j, ∑ t, G j t := by
    simp [weight,Cube.faceAdd,G,add_comm]
  rw [e,Fintype.prod_sum]
  apply sum_congr rfl
  intro c _
  apply prod_congr rfl
  intro j _
  dsimp [G]
  congr 2; funext l; simp only [Cube.ins,put]; split_ifs <;> rfl
def rep (b : Bool) (f : Cube R) := ev p f.dim b (weight ρ f)
lemma rep_rot (b) (f : Cube R) : mv p (rep ρ b f) = rep ρ b f := by
  have e : (fun w => weight ρ f (fun i => rot p (w i))) = weight ρ f := by
    funext w
    exact Equiv.prod_comp (Equiv.addRight (1:ZMod p)) (fun j => ρ (f.val (fun i => w i j)))
  apply (mv p).symm.injective
  rw [RingEquiv.symm_apply_apply,rep,← ev_rot,e]
lemma rep_bad (b) (f : Cube R) (hf : f.Degenerate) : rep ρ b f = 0 := by
  have z (w : W p) (j : ZMod p) (e : f.val (fun i => w i j) = 0) : weight ρ f w = 0 := by
    apply prod_eq_zero (mem_univ j); rw [e,map_zero]
  rcases hf with ⟨h,e⟩|⟨i,hi,t,h⟩|⟨i,hi,h⟩
  · rw [rep,h,ev0,z _ 0 (e _),zero_smul]
  · apply ev_slab _ _ _ hi (!t)
    intro w hw
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    apply z w j; apply h
    cases t <;> simp_all
  · apply ev_diag _ _ _ hi
    intro w hw
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    exact z w j (h _ hj)
lemma rep_mul (b) (f g : Cube R) :
    rep ρ b (f*g) = rep ρ b f * rep ρ (endb b f.dim) g := by
  unfold rep
  rw [dm,funext (weight_mul ρ f g)]
  exact ev_mul _ _ _ _ _ (weight_dep ρ f)
lemma rep_diff (b) (f : Cube R) :
    diff (rep ρ b) f = -(Dm p b * rep ρ (!b) f) +
      (-1:ℤ)^f.dim • (rep ρ b f * Dm p (endb b f.dim)) := by
  unfold rep; rw [← bound_eq]
  apply sum_congr rfl
  intro i hi; replace hi := mem_range.mp hi
  have h (t) : (f.face i t).dim = f.dim-1 := if_pos hi
  have a : (f.faceAdd i).dim = f.dim-1 := if_pos hi
  have e : weight ρ (f.faceAdd i) = ∑ c : Col p, weight ρ f ∘ put i c := by
    funext w; rw [weight_sum,Finset.sum_apply]; rfl
  have u (t) : weight ρ (f.face i t) = weight ρ f ∘ put i (fun _ => t) := funext (weight_ins ρ f i t)
  rw [edge,h,h,a,e,u,u,cut,map_sub,map_add]

variable {M : Type} [AddCommGroup M]
def exZ (F : Cube R → M) (h : ∀ f, f.Degenerate → F f = 0) : Q ℤ R →+ M :=
  extend (fun f => {toFun := fun a : ℤ => a • F f
                    map_zero' := zero_smul ..
                    map_add' := fun a b => add_smul a b _})
    (by intro f a hf; change a • F f = 0; rw [h f hf,smul_zero])
lemma exZ_gen (F : Cube R → M) (h) (f) (a) : exZ F h (gen ℤ f a) = a • F f := by
  unfold exZ; erw [extend_gen]; rfl

def op (b : Bool) : Q ℤ R →+ Mat p := exZ (rep ρ b) (rep_bad ρ b)
lemma op_gen (b) (f) (a) : op ρ b (gen ℤ f a) = a • rep ρ b f := exZ_gen ..
lemma op_one (b) : op ρ b 1 = 1 := by
  rw [← gen_one,op_gen,one_smul,rep,show (1:Cube R).dim=0 from rfl,ev0]
  have h : weight ρ (1 : Cube R) = fun _ => 1 := by
    funext w; unfold weight; simp [show (1:Cube R).val = fun _ => 1 from rfl]
  rw [h,one_smul]
lemma op_nat (b) (n : ℕ) : op ρ b n = (n : Mat p) := by
  simpa [op_one] using map_nsmul (op ρ b) n (1:Q ℤ R)
lemma op_mul {n} (b) {x : Q ℤ R} (hx : x ∈ (MacLane ℤ R).deg n) (y : Q ℤ R) :
    op ρ b (x*y) = op ρ b x * op ρ (endb b n) y := by
  refine hind (P := fun u => op ρ b (u*y) = op ρ b u * op ρ (endb b n) y) hx
    (by simp) (fun _ _ u v => by simp only [add_mul,map_add,u,v]) ?_
  intro f a hf; subst n
  refine qind (P := fun v => op ρ b (gen ℤ f a*v) = op ρ b (gen ℤ f a) * op ρ (endb b f.dim) v)
    y (by simp) (fun _ _ u v => by simp only [mul_add,map_add,u,v]) ?_
  intro g c
  rw [gen_mul,op_gen,op_gen,op_gen,rep_mul,mul_smul,smul_mul_assoc,mul_smul_comm]

lemma gen_z (f : Cube R) (a : ℤ) : gen ℤ f a = a • gen ℤ f 1 := by
  unfold gen
  rw [← map_zsmul,← Int.cast_smul_eq_zsmul ℤ,MonoidAlgebra.smul_single]
  simp
lemma op_d {n} (b) {x : Q ℤ R} (hx : x ∈ (MacLane ℤ R).deg n) :
    op ρ b ((MacLane ℤ R).d x) = -(Dm p b * op ρ (!b) x) +
       (-1:ℤ)^n • (op ρ b x * Dm p (endb b n)) := by
  refine hind (P := fun u => op ρ b (dQ u) = -(Dm p b * op ρ (!b) u) +
       (-1:ℤ)^n • (op ρ b u * Dm p (endb b n))) hx (by simp)
    (fun _ _ u v => by simp only [map_add,u,v,mul_add,add_mul,smul_add]; abel) ?_
  intro f a hf; subst n
  rw [gen_z,map_zsmul,map_zsmul,map_zsmul,map_zsmul,dgen,map_diff]
  simp only [op_gen,one_smul,rep_diff,smul_add,smul_neg,mul_smul_comm,smul_mul_assoc]
  rw [smul_comm a]

lemma op_J (b) (x : Q ℤ R) : Commute (J p) (op ρ b x) := by
  have e : mv p (op ρ b x) = op ρ b x := by
    refine qind (P := fun y => mv p (op ρ b y) = op ρ b y) x (by simp)
      (fun _ _ u v => by simp [u,v]) ?_
    intro f a; rw [op_gen,map_zsmul,rep_rot]
  have h : Commute (sh p) (op ρ b x) := by
    show sh p * _ = _ * sh p
    ext i j; rw [shmul,mulsh,← show mv p (op ρ b x) i (j-1) = _ from
      congrArg (fun X : Mat p => X i (j-1)) e,mv_app,sub_add_cancel]
  exact h.sub_left (Commute.one_left _)
end

/- 零次系数提升到模 p² 后可以检测一次项。非恒定列按 lab 分为 p 组，
各组权重和相同，故二项式展开中的混合项恰为单组权重和的 p 倍。 -/
section
variable {p : ℕ} [Fact p.Prime]
abbrev ZZ (p : ℕ) := ZMod (p*p)
def V (p : ℕ) : ZMod p →+ ZZ p :=
  ZMod.lift p ⟨{toFun := fun z => (p : ZZ p) * (z : ℤ)
                map_zero' := by simp
                map_add' := by intros; simp [mul_add]},
    by change (p : ZZ p) * ((p:ℤ) : ZZ p) = 0; rw [Int.cast_natCast,←Nat.cast_mul,ZMod.natCast_self]⟩
lemma V_int (a : ℤ) : V p (a : ZMod p) = (p : ZZ p) * (a : ZZ p) := by
  rw [V,ZMod.lift_coe]; rfl
lemma V_one : V p 1 = (p : ZZ p) := by simpa using V_int (p := p) 1
lemma V_inj (p : ℕ) [Fact p.Prime] : Function.Injective (V p) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [V_int,← Int.cast_natCast,← Int.cast_mul, CharP.intCast_eq_zero_iff _ (p*p),Nat.cast_mul] at hx
  rw [CharP.intCast_eq_zero_iff _ p]
  exact (mul_dvd_mul_iff_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ) ≠ 0)).mp hx

lemma pow_lift (p : ℕ) [Fact p.Prime] (a b : ℤ) (h : (a : ZMod p) = (b : ZMod p)) :
    (a : ZZ p)^p = (b : ZZ p)^p := by
  have u : (p:ℤ) ∣ a-b := by rw [← CharP.intCast_eq_zero_iff (ZMod p) p]; simp [h]
  have v : (p:ℤ) ∣ ∑ i ∈ range p, a ^ i * b ^ (p-1-i) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,h,geom_sum₂_self,ZMod.natCast_self,zero_mul]
  apply sub_eq_zero.mp
  rw [← Int.cast_pow,← Int.cast_pow,← Int.cast_sub,CharP.intCast_eq_zero_iff _ (p*p),
    Nat.cast_mul,← geom_sum₂_mul]
  exact mul_dvd_mul v u

def te (x : ZMod p) : ZZ p := (x.val : ZZ p)^p
lemma te_int (z : ℤ) : te (z : ZMod p) = (z : ZZ p)^p := by
  unfold te
  rw [← Int.cast_natCast]
  exact pow_lift p _ _ (by simp)
lemma te_mul (x y : ZMod p) : te (x*y) = te x * te y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [← Int.cast_mul,te_int,te_int,te_int,Int.cast_mul,mul_pow]
lemma te_zero : te (0:ZMod p) = 0 := by simp [te,zero_pow (Fact.out : p.Prime).ne_zero]
lemma te_one : te (1:ZMod p) = 1 := by rw [te,ZMod.val_one,Nat.cast_one,one_pow]

def prodc (a : Bool → ℤ) (c : Col p) := ∏ j, a (c j)
def partc (a : Bool → ℤ) (j : ZMod p) :=
  ∑ c : Col p, if mass c = 0 then 0 else if lab c = j then prodc a c else 0
lemma partc_shift (a : Bool → ℤ) (j : ZMod p) : partc a j = partc a (j+1) := by
  apply Fintype.sum_equiv (rot p).symm
  intro c
  let d := (rot p).symm c
  have e : rot p d = c := Equiv.apply_symm_apply _ _
  have u : prodc a c = prodc a d := by
    rw [←e]; exact Equiv.prod_comp (Equiv.addRight (1:ZMod p)) (fun i => a (d i))
  have v : mass c = mass d := by rw [←e,mass_rot]
  by_cases hd : mass d = 0
  · rw [if_pos (v.trans hd),if_pos hd]
  · have t : lab c = lab d - 1 := by rw [←e,lab_rot d hd]
    rw [if_neg (v ▸ hd),if_neg hd,u,t]; simp only [sub_eq_iff_eq_add,d]
lemma partc_eq (a : Bool → ℤ) (j : ZMod p) : partc a j = partc a (0 : ZMod p) := by
  suffices ∀ n : ℕ, partc a (n:ZMod p) = partc a (0:ZMod p) by simpa using this j.val
  intro n; induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,←partc_shift,ih]

lemma partc_sum (a : Bool → ℤ) :
    (p:ℤ) * partc a (0:ZMod p) = (a false + a true)^p - (a false^p + a true^p) := by
  have e : (∑ j : ZMod p, partc a j) = (p:ℤ) * partc a (0:ZMod p) := by
    simp_rw [partc_eq a]; simp [ZMod.card]
  have z : (∑ c : Col p, prodc a c) = (a false + a true)^p := by
    unfold prodc
    rw [← Fintype.prod_sum (fun (_ : ZMod p) (b : Bool) => a b)]
    simp [ZMod.card,add_comm]
  let u : Col p := fun _ => false
  let v : Col p := fun _ => true
  have huv : u ≠ v := fun h => Bool.false_ne_true (congrFun h 0)
  have t (b : Bool) : (∑ c : Col p, if c = (fun _ => b) then prodc a c else 0) = a b ^ p :=
    by simp [prodc,ZMod.card]
  rw [←e,←z,←t false,←t true,←sum_add_distrib,←sum_sub_distrib]
  unfold partc
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  unfold u v at *
  by_cases h : c=(fun _ => false)
  · subst c; simp only [if_neg huv]; simp [mass_ct]
  by_cases h' : c=(fun _ => true)
  · subst c; simp only [if_neg huv.symm]; simp [mass_ct]
  simp only [if_neg h,if_neg h',if_neg (mass_ne c h h')]; simp
lemma partc_te (x y : ZMod p) :
    te x + te y - te (x+y) = - V p ((partc (fun t => if t then (y.val:ℤ) else x.val)
      (0:ZMod p) : ℤ) : ZMod p) := by
  rw [V_int,←Int.cast_natCast,←Int.cast_mul,partc_sum]
  have e := te_int (p := p) ((x.val:ℤ)+y.val)
  simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] at e
  rw [e]; simp only [Bool.false_eq_true,if_false,if_true,te,Int.cast_sub,Int.cast_pow,Int.cast_add,Int.cast_natCast]
  abel

variable {R : Type} [CommRing R] (ρ : R →+* ZMod p)
def orig : ℕ → Bool := fun _ => false
def val0 (f : Cube R) : ZZ p := if f.dim = 0 then te (ρ (f.val orig)) else 0
def tau : Q ℤ R →+ ZZ p := exZ (val0 ρ) (by
  intro f hf
  unfold val0; split
  · rcases hf with ⟨h,u⟩|⟨i,hi,_⟩|⟨i,hi,_⟩
    · rw [u,map_zero,te_zero]
    · omega
    · omega
  · rfl)

lemma tau_gen (f : Cube R) (a : ℤ) : tau ρ (gen ℤ f a) = a • val0 ρ f := exZ_gen ..
lemma tau_nat (n : ℕ) : tau ρ n = (n : ZZ p) := by
  have h : tau ρ 1 = 1 := by
    rw [← gen_one,tau_gen,one_smul]
    change (if (0:ℕ) = 0 then te (ρ 1) else 0) = _
    rw [if_pos rfl,map_one,te_one]
  simpa [h] using map_nsmul (tau ρ) n (1:Q ℤ R)

lemma tau_mul (x y : Q ℤ R) : tau ρ (x*y) = tau ρ x * tau ρ y := by
  refine qind (P := fun u => tau ρ (u*y) = tau ρ u * tau ρ y) x (by simp)
    (fun _ _ h j => by simp [add_mul,h,j]) ?_
  intro f a
  refine qind (P := fun v => tau ρ (gen ℤ f a*v) = tau ρ (gen ℤ f a) * tau ρ v) y (by simp)
    (fun _ _ h j => by simp [mul_add,h,j]) ?_
  intro g c
  rw [gen_mul,tau_gen,tau_gen,tau_gen,mul_smul,smul_mul_assoc,mul_smul_comm]
  simp only [val0,vm,dm,Nat.add_eq_zero_iff,map_mul,te_mul,orig]
  split_ifs <;> simp_all
  rfl

lemma op_zero_dim (b : Bool) {x : Q ℤ R} (hx : x ∈ (MacLane ℤ R).deg 0) :
    op ρ b x = (ZMod.castHom (dvd_mul_right p p) (ZMod p) (tau ρ x)) • (1 : Mat p) := by
  refine hind (P := fun u => op ρ b u =
    (ZMod.castHom (dvd_mul_right p p) (ZMod p) (tau ρ u)) • (1 : Mat p)) hx (by simp)
    (fun _ _ h j => by simp [add_smul,h,j]) ?_
  intro f a h
  rw [op_gen,rep,h,ev0,tau_gen,map_zsmul,smul_assoc]
  simp only [val0,h,if_true,te,map_pow,map_natCast,ZMod.natCast_zmod_val,weight,prod_const,card_univ,ZMod.card]; rfl

def ends (f : Cube R) (t : Bool) := ρ (f.val (Cube.ins 0 t orig))
def liftEnds (f : Cube R) (t : Bool) : ℤ :=
  if t then (ends ρ f true).val else (ends ρ f false).val
set_option maxHeartbeats 800000 in
lemma rep_dim1 (f : Cube R) (hf : f.dim = 1) :
    rep ρ true f = ((partc (liftEnds ρ f) (0:ZMod p) : ℤ) : ZMod p) • (1 : Mat p) := by
  rw [rep,hf,ev1]
  have u (c : Col p) : (weight ρ f ∘ hd c) (fun _ _ => false) =
      (prodc (liftEnds ρ f) c : ZMod p) := by
    rw [Function.comp_apply,prodc,Int.cast_prod]
    apply prod_congr rfl
    intro j _
    have e : (fun i => hd c (fun _ _ => false) i j) = Cube.ins 0 (c j) orig := by
      funext i; cases i <;> simp [Cube.ins,orig]
    rw [e]
    change ends ρ f (c j) = _
    cases t : c j <;> simp [liftEnds]
  ext i j
  rw [←partc_eq (liftEnds ρ f) i]
  simp only [ev0,u,mul_smul_comm,mul_one,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,partc,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro c _
  simp only [hh,E,if_true]
  by_cases h : mass c = 0
  · simp [h]
  rw [if_neg h,if_neg h,Matrix.of_apply]
  split_ifs <;> simp <;> grind

lemma tau_d_gen (f : Cube R) (h : f.dim = 1) :
    tau ρ (dQ (gen ℤ f 1)) = -V p ((partc (liftEnds ρ f) (0:ZMod p) : ℤ) : ZMod p) := by
  rw [dgen,map_diff,diff,h,sum_range_one,pow_zero,one_smul,edge,tau_gen,tau_gen,tau_gen,
    one_smul,one_smul,one_smul]
  unfold val0
  have e (t) : (f.face 0 t).dim = 0 := by simp [Cube.face,h]
  have u : (f.faceAdd 0).dim = 0 := by simp [Cube.faceAdd,h]
  rw [e,e,u,if_pos rfl,if_pos rfl,if_pos rfl]
  simp only [Cube.faceAdd,Cube.face,map_add]
  exact partc_te (ends ρ f false) (ends ρ f true)

lemma carry1 {x : Q ℤ R} (hx : x ∈ (MacLane ℤ R).deg 1) :
    ∃ t : ZMod p, op ρ true x = t • (1 : Mat p) ∧ tau ρ (dQ x) = -V p t := by
  refine hind (P := fun u => ∃ t : ZMod p, op ρ true u = t • (1 : Mat p) ∧ tau ρ (dQ u) = -V p t)
    hx ⟨0,by simp⟩ ?_ ?_
  · rintro x y ⟨t,a,b⟩ ⟨s,c,d⟩
    exact ⟨t+s,by rw [map_add,a,c,add_smul],by rw [map_add,map_add,b,d,map_add]; abel⟩
  · intro f a h
    refine ⟨a • ((partc (liftEnds ρ f) (0:ZMod p) : ℤ) : ZMod p),?_,?_⟩
    · rw [op_gen,rep_dim1 ρ f h,smul_assoc]
    · rw [gen_z,map_zsmul,map_zsmul,tau_d_gen ρ f h,map_zsmul,smul_neg]

lemma detect {x : Q ℤ R} (hx : x ∈ (MacLane ℤ R).deg 1) (e : tau ρ (dQ x) = (p : ZZ p)) :
    op ρ true x = -1 := by
  obtain ⟨t,ht,hu⟩ := carry1 ρ hx
  have h : t = -1 := V_inj p (by rw [map_neg,V_one,←e,hu,neg_neg])
  rw [ht,h,neg_one_smul]
end

section
variable {p : ℕ} [Fact p.Prime]
lemma jn : J p * normM p = 0 := by
  ext i j; rw [J,sub_mul,one_mul,Matrix.sub_apply,shmul]; simp [normM]

/- 从方程递推得到 J^n Xₙ = normM，而 J^p = 0。只需知道 Y₀ = -1，
并且其余各 Yᵢ 均与 J 交换，无需选定更高阶的零同伦。 -/
lemma obstruction (X Y : ℕ → Mat p) (hX : X 0 = normM p) (hY : Y 0 = -1)
    (hJ : ∀ i, Commute (J p) (Y i))
    (eqn : ∀ n < p, J p * X (n+1) = -cv Y X n) : False := by
  have e (n) (hn : n ≤ p) : J p ^ n * X n = normM p := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [hX]
      | succ n =>
        rw [pow_succ,mul_assoc,eqn n hn,mul_neg,cv,mul_sum,
          sum_eq_single_of_mem (0,n) (by simp)]
        · rw [hY,neg_one_mul,mul_neg,neg_neg]; exact ih n (by omega) (by omega)
        · rintro ⟨i,j⟩ h hne
          have ij : i+j = n := HasAntidiagonal.mem_antidiagonal.mp h
          have hj : j < n := by simp at hne; omega
          have z : J p ^ n * X j = 0 := by
            rw [show n=n-(j+1)+(1+j) by omega,pow_add,pow_add,pow_one,mul_assoc,
              mul_assoc,ih j (by omega) (by omega),jn,mul_zero]
          rw [← mul_assoc,((hJ i).pow_left n).eq,mul_assoc,z,mul_zero]
  have t := e p le_rfl
  rw [Jnil,zero_mul] at t
  exact zero_ne_one (α := ZMod p) (congrArg (fun m : Mat p => m 0 0) t)

variable {R : Type} [CommRing R] (ρ : R →+* ZMod p)
set_option maxHeartbeats 800000 in
lemma no_system (a : ℕ → Q ℤ R) (a0 : a 0 = 0)
    (ag : ∀ i, a i ∈ (MacLane ℤ R).deg (2*i-1))
    (d1 : tau ρ (dQ (a 1)) = (p : ZZ p))
    (eqn : ∀ n < p, op ρ true (dQ (a (n+1))) = op ρ true (cv a a (n+1))) : False := by
  let X (n : ℕ) := if n = 0 then normM p else op ρ false (a n)
  let Y (n : ℕ) := op ρ true (a (n+1))
  refine obstruction X Y (by simp [X]) (detect ρ (ag 1) d1) (fun i => op_J ρ true _) ?_
  intro n hn
  have e := eqn n hn
  change op ρ true ((MacLane ℤ R).d _) = _ at e
  have s : (-1:ℤ)^(2*(n+1)-1) = -1 := by
    rw [show 2*(n+1)-1 = 2*n+1 by omega,pow_succ,pow_mul]; simp
  rw [op_d ρ _ (ag _),eb3 _ _ (by omega),s,neg_one_smul,cv,
    Finset.Nat.sum_antidiagonal_succ,a0,zero_mul,zero_add,map_sum] at e
  have t : cv Y X n = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, op ρ true (a (ij.1+1) * a ij.2)) +
      Y n * normM p := by
    unfold cv
    rw [←(sum_ite_eq' (Finset.HasAntidiagonal.antidiagonal n) (n,0) (fun _ => Y n * normM p)).trans
      (if_pos (by simp : (n,0) ∈ Finset.HasAntidiagonal.antidiagonal n)),←sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ h
    have ij : i+j=n := HasAntidiagonal.mem_antidiagonal.mp h
    rw [op_mul ρ _ (ag _),eb3 _ _ (by omega)]
    by_cases hj : j=0
    · subst j; simp at ij; subst i; simp [X,a0,Y]
    · simp [X,Y,hj]
  rw [t,←e]
  simp only [X,Y,Nat.succ_ne_zero,if_false,Dm,Bool.not_true,if_true,Bool.false_eq_true]
  abel
end

section
variable {R : Type} [CommRing R]
def scalar : R →+* Q R ℤ where
  toFun a := gen R (1:Cube ℤ) a
  map_zero' := gen_zero _
  map_one' := gen_one
  map_add' := gen_add _
  map_mul' x y := by rw [gen_mul,one_mul]
lemma scal_mem (x : R) : scalar x ∈ (MacLane R ℤ).deg 0 := gen_mem (1:Cube ℤ) x
lemma scal_d (x : R) : (MacLane R ℤ).d (scalar x) = 0 := (laws R ℤ).d_zero _ (scal_mem x)

lemma sys_zero (p : ℕ) [Fact p.Prime] : sys (MacLane (ZMod p) ℤ) 2 1 p (p+1) := by
  have h : (p : Q (ZMod p) ℤ) = 0 := by
    rw [←map_natCast (scalar (R := ZMod p)),ZMod.natCast_self,map_zero]
  refine ⟨0,⟨rfl,fun i => zero_mem _⟩,?_⟩
  intro i _
  simp [cv,cn,h,(laws (ZMod p) ℤ).d_zero 0 (zero_mem _)]

set_option maxHeartbeats 800000 in
lemma sys_root (x : R) (hx : x*x = 2) : sys (MacLane R ℤ) 1 2 2 5 := by
  let a (n : ℕ) := if n = 1 then scalar x else 0
  have h : scalar x * scalar x = 2 := by rw [←map_mul,hx,map_ofNat]
  have hz := (laws R ℤ).d_zero 0 (zero_mem _)
  refine ⟨a,⟨rfl,?_⟩,?_⟩
  · intro i; unfold a; split
    · subst i; exact scal_mem x
    · exact zero_mem _
  intro i hi
  interval_cases i <;> norm_num [cv,cn,tw_app,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    a,h,scal_d,hz]

lemma neq_p (p : ℕ) [Fact p.Prime]
    (e : (MacLane ℤ (ZMod p)).Equivalent (MacLane (ZMod p) ℤ)) : False := by
  obtain ⟨a,ha,da⟩ := (transfer (q:=2) (s:=1) (by decide) rfl p (p+1) e).mpr (sys_zero p)
  have u : tw 2 a = a := by funext i; rw [tw_app,pow_mul,neg_one_sq,one_pow,one_smul]
  rw [u] at da
  have hp := (Fact.out : p.Prime).pos
  let ρ := RingHom.id (ZMod p)
  refine no_system ρ a ha.1 ha.2 ?_ ?_
  · have d : dQ (a 1) = (p : Q ℤ (ZMod p)) := by
      change (MacLane ℤ (ZMod p)).d (a 1) = _
      rw [da 1 (by omega)]
      simp [cv,cn,Finset.Nat.sum_antidiagonal_succ,ha.1]
    rw [d,tau_nat]
  · intro n hn
    change op ρ true ((MacLane ℤ (ZMod p)).d _) = _
    rw [da _ (by omega),map_add,cn]
    split
    · rw [op_nat,CharP.cast_eq_zero _ p,add_zero]
    · simp
end

section
variable {R : Type} [CommRing R]
/- 模 2 后，平方根在零次的像为零。模 4 计算说明其平方的提升也为零。
于是只保留原方程的第 2、4 项便得到 p = 2 的矩阵障碍。 -/
set_option maxHeartbeats 800000 in
lemma neq_root (x : R) (hx : x*x=2) (ρ : R →+* ZMod 2)
    (e : (MacLane ℤ R).Equivalent (MacLane R ℤ)) : False := by
  obtain ⟨b,hb,db⟩ := (transfer (q:=1) (s:=2) (by decide) rfl 2 5 e).mpr (sys_root x hx)
  have d2 : dQ (b 2) = -(b 1 * b 1) + 2 := by
    have u := db 2 (by decide)
    norm_num [cn,cv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      tw_app,hb.1] at u
    exact u
  have d4 : dQ (b 4) = -(b 1 * b 3) + b 2 * b 2 - b 3 * b 1 := by
    have u := db 4 (by decide)
    norm_num [cn,cv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      tw_app,hb.1] at u
    change (MacLane ℤ R).d _ = _
    rw [u]; abel
  have m1 : b 1 ∈ (MacLane ℤ R).deg 0 := hb.2 1
  have m2 : b 2 ∈ (MacLane ℤ R).deg 1 := hb.2 2
  have m3 : b 3 ∈ (MacLane ℤ R).deg 2 := hb.2 3
  obtain ⟨t,_,dt⟩ := carry1 ρ m2
  have tt : tau ρ (dQ (b 2)) = -(tau ρ (b 1) * tau ρ (b 1)) + 2 := by
    rw [d2,map_add,map_neg,tau_mul,show (2 : Q ℤ R) = ((2:ℕ):Q ℤ R) by simp,tau_nat]
    simp
  have evenT : ZMod.castHom (dvd_mul_right 2 2) (ZMod 2) (tau ρ (b 1)) = 0 ∧
      tau ρ (b 1) * tau ρ (b 1) = 0 := by
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective t
    rw [V_int] at dt
    exact (show ∀ u v : ZZ 2, -(u*u)+2 = -(2*v) →
      ZMod.castHom (dvd_mul_right 2 2) (ZMod 2) u = 0 ∧ u*u=0 by decide)
        _ z (by simpa using tt.symm.trans dt)
  have z1 (r) : op ρ r (b 1) = 0 := by rw [op_zero_dim ρ r m1,evenT.1,zero_smul]
  have z2 : op ρ true 2 = 0 := by
    simpa using (op_nat ρ true 2).trans (CharP.cast_eq_zero (Mat 2) 2)
  refine no_system ρ (fun n => b (2*n)) hb.1 (fun n => by simpa using hb.2 (2*n)) ?_ ?_
  · simpa [evenT.2] using tt
  intro n hn
  interval_cases n
  · change op ρ true (dQ (b 2)) = _
    rw [d2,map_add,map_neg,op_mul ρ true m1,z1,z2]
    simp [cv,Finset.Nat.sum_antidiagonal_succ,hb.1]
  · change op ρ true (dQ (b 4)) = _
    rw [d4,map_sub,map_add,map_neg,op_mul ρ true m1,op_mul ρ true m3,z1,z1]
    norm_num [cv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,hb.1]
end

open NumberField IsCyclotomicExtension
set_option maxHeartbeats 800000 in
lemma cyclo (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {8} ℚ K] :
    ¬ (MacLane ℤ (𝓞 K)).Equivalent (MacLane (𝓞 K) ℤ) := by
  let h : IsPrimitiveRoot (zeta 8 ℚ K) 8 := zeta_spec 8 ℚ K
  let z := h.toInteger
  have hz : IsPrimitiveRoot z 8 := h.toInteger_isPrimitiveRoot
  have z4 : z^4 = -1 := by
    have u : (z^4)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp u).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have s : (z-z^3)*(z-z^3) = 2 := by
    calc
      _ = z^2 - 2*z^4 + z^2*z^4 := by ring
      _ = 2 := by rw [z4]; ring
  let I := Ideal.span ({z-1} : Set (𝓞 K))
  have hc : Nat.card ((𝓞 K) ⧸ I) = 2 := by
    have hn : Algebra.norm ℤ (z-1) = 2 :=
      IsPrimitiveRoot.norm_toInteger_sub_one_of_eq_two_pow (k := 1) h
    exact h.card_quotient_toInteger_sub_one.trans (by rw [hn]; rfl)
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let iso := ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) Nat.prime_two
    ((Nat.card_eq_fintype_card).symm.trans hc)
  exact neq_root _ s (iso.symm.toRingHom.comp (Ideal.Quotient.mk I))

lemma cycloAux (K : Type) [Field K] [NumberField K] (B : Algebra ℚ K)
    (hu : @IsCyclotomicExtension {8} ℚ K _ _ B) :
    ¬ (MacLane ℤ (𝓞 K)).Equivalent (MacLane (𝓞 K) ℤ) := by
  rw [Subsingleton.elim B (DivisionRing.toRatAlgebra : Algebra ℚ K)] at hu
  exact @cyclo K _ _ hu
end
end OMA.P_mo_362368

open OMA.P_mo_362368
theorem OMA.solution : type_of% @OMA.S_mo_362368.main := by
  constructor
  · intro p hp _
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨laws _ _,laws _ _,neq_p p⟩
  · exact ⟨CyclotomicField 8 ℚ, inferInstance, inferInstance, laws _ _,laws _ _,
      cycloAux _ _ (CyclotomicField.isCyclotomicExtension 8 ℚ)⟩
