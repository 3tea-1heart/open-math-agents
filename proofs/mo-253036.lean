import OMAStatements.S_mo_253036
import Mathlib

/-!
证明对任意有限交换群 A 及有限指标集 I 都成立。相容部分共轭复形的思路来自
McCullough–Miller 和 Chen–Glover–Jensen（arXiv:math/0301071）。
这里直接使用允许重复顶点的有序元组，以保证群在非空元组上自由作用。

证明分为两步。首先从增广链复形的正合性和每维有限多个轨道推出同调有限生成。
接着用约化词给顶点排序，并通过逐个移除顶点证明每个下降链环的增广链复形正合。
-/

noncomputable section
namespace Torelli
open Finsupp hiding some
open scoped Classical

-- 空列表代表增广项。按列表长度分次，put 是在列表前添加锥顶的线性映射。
section Chains
variable {X : Type}
abbrev C (X : Type) := List X →₀ ℤ
def e (l : List X) : C X := single l 1
def put (x : X) : C X →ₗ[ℤ] C X := linearCombination ℤ (fun l => e (x :: l))
@[simp] lemma put_e (x : X) (l) : put x (e l) = e (x :: l) := by
  simp [put, e]

def bd : List X → C X
  | [] => 0
  | x :: l => e l - put x (bd l)
def D : C X →ₗ[ℤ] C X := linearCombination ℤ bd
@[simp] lemma D_e (l : List X) : D (e l) = bd l := by simp [D, e]

lemma on_e {M : Type} [AddCommGroup M] [Module ℤ M] (f g : C X →ₗ[ℤ] M)
    (h : ∀ l, f (e l) = g (e l)) (z) : f z = g z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single i a =>
    rw [show single i a = a • e i by simp [e], map_zsmul, map_zsmul, h]

lemma D_put (x : X) (z) : D (put x z) = z - put x (D z) := by
  exact on_e (D.comp (put x)) (LinearMap.id - (put x).comp D)
    (by intro l; simp [bd]) z

@[simp] lemma DD (z : C X) : D (D z) = 0 := by
  refine on_e (D.comp D) 0 ?_ z
  intro l
  change D (D (e l)) = 0
  simp only [D_e]
  induction l with
  | nil => simp [bd]
  | cons x l ih => simp [bd, D_put, ih]

def verts (l : List X) : Set X := {x | x ∈ l}
@[simp] lemma vc (x : X) (l) : verts (x :: l) = insert x (verts l) := by
  ext; simp [verts]
@[simp] lemma vn : verts ([] : List X) = ∅ := by ext; simp [verts]

abbrev Fam (X : Type) := Set X → Prop
def ch (P : Fam X) (n : ℕ) := supported ℤ ℤ {l : List X | l.length = n ∧ P (verts l)}
def Exact (P : Fam X) := ∀ n, ∀ z ∈ ch P n, D z = 0 → ∃ y ∈ ch P (n+1), D y = z

lemma ch_le {P : Fam X} {n : ℕ} {M : Submodule ℤ (C X)}
    (h : ∀ l : List X, l.length = n → P (verts l) → e l ∈ M) : ch P n ≤ M := by
  rw [ch, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, ⟨hl, hp⟩, rfl⟩
  exact h l hl hp

lemma put_ch {P Q : Fam X} (x : X) (h : ∀ s, P s → Q (insert x s))
    {n : ℕ} {z} (hz : z ∈ ch P n) : put x z ∈ ch Q (n+1) := by
  refine (show ch P n ≤ (ch Q (n+1)).comap (put x) from ch_le ?_) hz
  intro l hl hp
  rw [Submodule.mem_comap, put_e]
  exact single_mem_supported _ _ (show (x :: l).length = n+1 ∧ Q (verts (x :: l)) by
    simp [hl, h _ hp])

lemma bd_ch {P : Fam X} (hp : Antitone P) (l : List X) (hl : P (verts l)) :
    bd l ∈ ch P (l.length - 1) := by
  induction l generalizing P with
  | nil => simp [bd]
  | cons x l ih =>
    rw [vc] at hl
    simp only [bd, List.length_cons, Nat.add_sub_cancel]
    apply Submodule.sub_mem
    · exact single_mem_supported _ _ ⟨rfl, hp (Set.subset_insert _ _) hl⟩
    cases l with
    | nil => simp [bd]
    | cons y l =>
      exact put_ch (P := fun s => P (insert x s)) x (fun _ h => h)
        (ih (fun _ _ h => hp (Set.insert_subset_insert h)) hl)

lemma D_ch {P : Fam X} (hp : Antitone P) {n} {z} (hz : z ∈ ch P n) :
    D z ∈ ch P (n-1) := by
  refine (show ch P n ≤ (ch P (n-1)).comap D from ch_le ?_) hz
  rintro l rfl hl
  rw [Submodule.mem_comap, D_e]
  exact bd_ch hp _ hl

lemma cone {P : Fam X} (x : X) (h : ∀ s, P s → P (insert x s)) : Exact P := by
  intro n z hz hd
  exact ⟨_, put_ch x h hz, by simp [D_put, hd]⟩

lemma glue {P Q : Fam X} (hp : Antitone P) (hq : Antitone Q)
    (a : Exact P) (b : Exact Q) (c : Exact (fun s => P s ∧ Q s)) :
    Exact (fun s => P s ∨ Q s) := by
  intro n z hz hd
  have hs : ch (fun s => P s ∨ Q s) n = ch P n ⊔ ch Q n := by
    unfold ch
    rw [← supported_union]
    congr 1
    ext; simp [and_or_left]
  rw [hs, Submodule.mem_sup] at hz
  obtain ⟨u, hu, v, hv, rfl⟩ := hz
  rw [map_add, add_eq_zero_iff_eq_neg] at hd
  obtain ⟨w, hw, he⟩ : ∃ w ∈ ch P n ⊓ ch Q n, D w = D u := by
    cases n with
    | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      have h : ch P 0 ≤ LinearMap.ker D := by
        apply ch_le
        rintro l hl _
        simp only [List.length_eq_zero_iff] at hl
        simp [hl, bd]
      exact (map_zero D).trans (show D u = 0 from h hu).symm
    | succ m =>
      have hi (i) : ch (fun s => P s ∧ Q s) i = ch P i ⊓ ch Q i := by
        unfold ch
        rw [← supported_inter]
        congr 1
        ext; simp; tauto
      rw [← hi]
      apply c m _ _ (DD _)
      rw [hi]
      exact ⟨D_ch hp hu, hd.symm ▸ (ch Q m).neg_mem (D_ch hq hv)⟩
  obtain ⟨p, p1, p2⟩ := a n (u-w) ((ch P n).sub_mem hu hw.1) (by simp [he])
  obtain ⟨q, q1, q2⟩ := b n (v+w) ((ch Q n).add_mem hv hw.2) (by simp [he, hd])
  refine ⟨p+q, ?_, by rw [map_add, p2, q2]; abel⟩
  exact Submodule.add_mem _ (supported_mono (by rintro l ⟨h,t⟩; exact ⟨h, Or.inl t⟩) p1)
    (supported_mono (by rintro l ⟨h,t⟩; exact ⟨h, Or.inr t⟩) q1)

def sub (P : Fam X) (U : Set X) : Fam X := fun s => s ⊆ U ∧ P s

lemma remove {P : Fam X} (hp : Antitone P) {U : Set X} {x : X} (hx : x ∈ U)
    (rest : Exact (sub P (U \ {x})))
    (link : Exact (sub (fun s => P (insert x s)) (U \ {x}))) : Exact (sub P U) := by
  let Q := sub P (U \ {x})
  let R := sub (fun s => P (insert x s)) U
  have hq : Antitone Q := fun _ _ h p => ⟨h.trans p.1, hp h p.2⟩
  have hr : Antitone R := fun _ _ h p => ⟨h.trans p.1, hp (Set.insert_subset_insert h) p.2⟩
  have hc : Exact R := cone x (by
    intro s h
    exact ⟨Set.insert_subset hx h.1, by simpa using h.2⟩)
  have e1 : sub P U = fun s => Q s ∨ R s := by
    funext s
    apply propext
    constructor
    · intro h
      by_cases t : x ∈ s
      · exact Or.inr ⟨h.1, by change P (insert x s); rw [Set.insert_eq_of_mem t]; exact h.2⟩
      · exact Or.inl ⟨fun i hi => ⟨h.1 hi, fun he => t ((show i = x from he) ▸ hi)⟩, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1.trans Set.sdiff_subset, h.2⟩
      · exact ⟨h.1, hp (Set.subset_insert _ _) h.2⟩
  rw [e1]
  refine glue hq hr rest hc ?_
  have e2 : (fun s => Q s ∧ R s) = sub (fun s => P (insert x s)) (U \ {x}) := by
    funext s
    exact propext ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
      ⟨⟨h.1, hp (Set.subset_insert _ _) h.2⟩, h.1.trans Set.sdiff_subset, h.2⟩⟩
  rwa [e2]

-- 若每个包含 x 的面都能添入 y，则删除 x 时，交集是以 y 为锥顶的锥。
lemma collapse {P : Fam X} (hp : Antitone P) {U B : Set X} (hf : U.Finite) (hb : B ⊆ U)
    (base : Exact (sub P B))
    (step : ∀ S : Set X, B ⊂ S → S ⊆ U →
      ∃ x ∈ S \ B, ∃ y ∈ S \ {x}, ∀ s ⊆ S, x ∈ s → P s → P (insert y s)) :
    Exact (sub P U) := by
  by_cases eq : U ⊆ B
  · rwa [Set.Subset.antisymm eq hb]
  obtain ⟨x, ⟨hx, hn⟩, y, hy, h⟩ := step U ⟨hb, eq⟩ Set.Subset.rfl
  apply remove hp hx
  · apply collapse hp hf.sdiff _ base
    · exact fun S h1 h2 => step S h1 (h2.trans Set.sdiff_subset)
    · exact fun i hi => ⟨hb hi, fun he => hn ((show i = x from he) ▸ hi)⟩
  · refine cone y ?_
    intro s hs
    refine ⟨Set.insert_subset hy hs.1, ?_⟩
    change P (insert x (insert y s))
    rw [Set.insert_comm]
    exact h _ (Set.insert_subset hx (hs.1.trans Set.sdiff_subset)) (Set.mem_insert _ _) hs.2
termination_by U.ncard
decreasing_by
  apply Set.ncard_lt_ncard _ hf
  exact ⟨Set.sdiff_subset, fun h => (h hx).2 rfl⟩

lemma local_exact {P : Fam X} {H : Type} [LinearOrder H] (hp : Antitone P)
    (f : X → H) (hi : Function.Injective f) (hf : ∀ x, {y | f y ≤ f x}.Finite)
    (a : X) (ha : ∀ x, f a ≤ f x) (h0 : P {a})
    (link : ∀ x, x ≠ a → Exact (sub (fun s => P (insert x s)) {y | f y < f x})) :
    Exact P := by
  have aux (U : Set X) (fin : U.Finite) (mem : a ∈ U)
      (lo : ∀ x ∈ U, ∀ y, f y < f x → y ∈ U) : Exact (sub P U) := by
    induction U using WellFounded.induction (measure (fun s : Set X => s.ncard)).wf with
    | h U ih =>
      obtain ⟨x,hx,hm⟩ := Set.exists_max_image _ f fin ⟨_,mem⟩
      by_cases h : x = a
      · subst x
        apply cone a
        intro s hs
        exact ⟨Set.insert_subset mem hs.1, hp (Set.insert_subset (Set.mem_singleton _)
          (fun i t => hi (le_antisymm (hm i (hs.1 t)) (ha _)))) h0⟩
      have eq : U \ {x} = {y | f y < f x} := by
        ext y
        exact ⟨fun t => lt_of_le_of_ne (hm _ t.1) (fun e => t.2 (hi e)),
          fun t => ⟨lo x hx _ t, fun e => (ne_of_lt t) (congrArg f (show y = x from e))⟩⟩
      apply remove hp hx
      · apply ih (U \ {x}) (Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun t => (t hx).2 rfl⟩ fin) fin.sdiff
        · exact ⟨mem, Ne.symm h⟩
        · rw [eq]
          exact fun _ h1 _ h2 => lt_trans h2 h1
      · rw [eq]
        exact link x h
  intro n z hz hd
  let S := insert a (⋃ l ∈ (z.support : Set (List X)), verts l)
  have fs : S.Finite := Set.Finite.insert a ((Finset.finite_toSet _).biUnion
    (fun l _ => List.finite_toSet l))
  obtain ⟨x,_,h⟩ := Set.exists_max_image _ f fs ⟨a, Set.mem_insert _ _⟩
  have ht : z ∈ ch (sub P {y | f y ≤ f x}) n := by
    intro l hl
    exact ⟨(hz hl).1, fun i t => h i (Set.mem_insert_of_mem _
      (Set.mem_biUnion hl t)), (hz hl).2⟩
  obtain ⟨w, hw, he⟩ := aux _ (hf x) (ha x) (fun _ h1 _ h2 => le_trans h2.le h1) n z ht hd
  exact ⟨w, fun l hl => ⟨(hw hl).1, (hw hl).2.2⟩, he⟩
end Chains

open CategoryTheory
-- 每个非空元组的轨道恰有一个首项为 1 的代表，以这些代表为自由基。
section Resolution
variable {G : Type} [Group G]
local instance (priority := 2000) repModule (V : Rep ℤ G) : Module ℤ V := V.hV2
def tr (g : G) : C G →ₗ[ℤ] C G :=
  linearCombination ℤ fun l => e (l.map (g * ·))
@[simp] lemma tr_e (g : G) (l) : tr g (e l) = e (l.map (g * ·)) := by simp [tr, e]
lemma tr_put (g x : G) (z) : tr g (put x z) = put (g*x) (tr g z) :=
  on_e ((tr g).comp (put x)) ((put (g*x)).comp (tr g)) (by intro; simp) z
lemma D_tr (g : G) (z) : D (tr g z) = tr g (D z) := by
  refine on_e (D.comp (tr g)) ((tr g).comp D) ?_ z
  intro l
  simp only [LinearMap.comp_apply, tr_e, D_e]
  induction l with
  | nil => simp [bd]
  | cons x l ih => simp [bd, tr_put, ih]

structure Model (P : Fam G) (n : ℕ) where
  V : Rep ℤ G
  j : V →ₗ[ℤ] C G
  inj : Function.Injective j
  eq : LinearMap.range j = ch P n
  act : ∀ g z, j (V.ρ g z) = tr g (j z)

variable {P : Fam G} {n : ℕ}
lemma Model.mem (A : Model P n) (z : A.V) : A.j z ∈ ch P n := by
  rw [← A.eq]; exact ⟨z,rfl⟩

def diff (hp : Antitone P) (A : Model P (n+1)) (B : Model P n) : A.V ⟶ B.V := by
  let k := LinearEquiv.ofInjective B.j B.inj
  let d := (D.comp A.j).codRestrict (LinearMap.range B.j) (fun z => by
    rw [B.eq]; exact D_ch hp (A.mem z))
  let l := k.symm.toLinearMap.comp d
  have h (z) : B.j (l z) = D (A.j z) := congrArg Subtype.val (k.apply_symm_apply (d z))
  exact Rep.ofHom ⟨l, fun g => by
    ext z
    apply B.inj
    change B.j (l (A.V.ρ g z)) = B.j (B.V.ρ g (l z))
    rw [h, A.act, B.act, h, D_tr]⟩

lemma j_diff (hp : Antitone P) (A : Model P (n+1)) (B : Model P n) (z) :
    B.j ((diff hp A B).hom z) = D (A.j z) := by
  let k := LinearEquiv.ofInjective B.j B.inj
  exact congrArg Subtype.val (k.apply_symm_apply
    ⟨D (A.j z), by rw [B.eq]; exact D_ch hp (A.mem z)⟩)

lemma sq (hp : Antitone P) (A : Model P (n+2)) (B : Model P (n+1)) (E : Model P n) :
    diff hp A B ≫ diff hp B E = 0 := by
  ext z
  apply E.inj
  change E.j ((diff hp B E).hom ((diff hp A B).hom z)) = E.j 0
  rw [j_diff, j_diff, DD, map_zero]

lemma ex (hp : Antitone P) (he : Exact P)
    (A : Model P (n+2)) (B : Model P (n+1)) (E : Model P n) :
    (ShortComplex.mk _ _ (sq hp A B E)).Exact := by
  apply (forget₂ _ (ModuleCat ℤ)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range (diff hp A B).hom.toLinearMap =
    LinearMap.ker (diff hp B E).hom.toLinearMap
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    apply E.inj
    change E.j ((diff hp B E).hom ((diff hp A B).hom x)) = E.j 0
    rw [j_diff, j_diff, DD, map_zero]
  · intro hz
    change (diff hp B E).hom z = 0 at hz
    obtain ⟨u,hu,hd⟩ := he _ _ (B.mem z) (by rw [← j_diff hp B E, hz, map_zero])
    rw [← A.eq] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, B.inj ((j_diff hp A B _).trans hd)⟩

def zeroModel (h : P ∅) : Model P 0 where
  V := Rep.trivial ℤ G ℤ
  j := lsingle []
  inj := single_injective _
  eq := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact single_mem_supported _ _ ⟨rfl, by simpa⟩
    · refine ch_le ?_
      intro l hl _
      rw [List.length_eq_zero_iff.mp hl]
      exact ⟨1, rfl⟩
  act g z := by
    change single [] (z : ℤ) = tr g (single [] z)
    rw [show single ([] : List G) z = z • e [] by simp [e], map_zsmul, tr_e]; rfl

def Atype (P : Fam G) (n : ℕ) := {l : List G // l.length = n ∧ P (insert 1 (verts l))}

def enc (i : Atype P n) (g : G) := g :: i.val.map (g * ·)
def send (P : Fam G) (n : ℕ) :
    (Atype P n →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] C G :=
  lsum ℤ fun i => (linearCombination ℤ (fun g => e (enc i g))).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

lemma send_single (i : Atype P n) (g : G) (a : ℤ) :
    send P n (single i (.single g a)) = a • e (enc i g) := by simp [send]

lemma double_ind {Y : Type} (q : (Y →₀ MonoidAlgebra ℤ G) → Prop)
    (h0 : q 0) (ha : ∀ u v, q u → q v → q (u+v))
    (hs : ∀ i g a, q (single i (.single g a))) (z) : q z := by
  induction z using Finsupp.induction_linear with
  | zero => exact h0
  | add => exact ha _ _ ‹_› ‹_›
  | single i x =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simpa using h0
    | add x y hx hy => rw [single_add]; exact ha _ _ hx hy
    | single => apply hs

lemma send_inj (P : Fam G) (n) : Function.Injective (send P n) := by
  let r : List G → Atype P n →₀ MonoidAlgebra ℤ G := fun l =>
    if h : ∃ p : Atype P n × G, enc p.1 p.2 = l then
      single h.choose.1 (.single h.choose.2 1) else 0
  have hr (i : Atype P n) (g) : r (enc i g) = single i (.single g 1) := by
    have h : ∃ p : Atype P n × G, enc p.1 p.2 = enc i g := ⟨(i,g),rfl⟩
    dsimp only [r]; rw [dif_pos h]
    have t : enc h.choose.1 h.choose.2 = enc i g := h.choose_spec
    generalize h.choose = p at t ⊢
    obtain ⟨j, b⟩ := p
    simp only [enc, List.cons.injEq] at t
    obtain ⟨rfl, hi⟩ := t
    have eq : j = i := Subtype.ext (List.map_injective_iff.mpr (mul_right_injective b) hi)
    rw [eq]
  refine Function.LeftInverse.injective (g := linearCombination ℤ r) ?_
  intro z
  refine double_ind (fun x => linearCombination ℤ r (send P n x) = x)
    (by simp) (by intros; simp_all) ?_ z
  intro i g a
  rw [send_single, map_zsmul, e, linearCombination_single, one_smul, hr]
  simp

def Stable (P : Fam G) := ∀ (g : G) s, P s → P ((g * ·) '' s)
lemma shift (hs : Stable P) (g : G) (l) (h : P (verts l)) : P (verts (l.map (g * ·))) := by
  rw [show verts (l.map (g * ·)) = (g * ·) '' verts l by ext; simp only [verts, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]]
  exact hs g _ h

def freeModel (hs : Stable P) (n : ℕ) : Model P (n+1) where
  V := Rep.free ℤ G (Atype P n)
  j := send P n
  inj := send_inj P n
  eq := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine double_ind (fun z => send P n z ∈ ch P (n+1))
        (by simp) (fun _ _ h k => by rw [map_add]; exact Submodule.add_mem _ h k) ?_ z
      intro i g a
      rw [send_single]
      refine Submodule.smul_mem _ _ (single_mem_supported _ _ ⟨?_,?_⟩)
      · simp [enc, i.property.1]
      · simpa [enc] using shift hs g (1 :: i.val) (by simpa using i.property.2)
    · refine ch_le ?_
      rintro (_|⟨g,l⟩) hl hp
      · simp at hl
      let i : Atype P n := ⟨l.map (g⁻¹ * ·), by simpa using hl,
        by simpa [vc] using shift hs g⁻¹ (g :: l) hp⟩
      exact ⟨single i (.single g 1), by rw [send_single i]; simp [enc, i, List.map_map, Function.comp_def]⟩
  act g z := by
    change send P n (Representation.free ℤ G (Atype P n) g z) = tr g (send P n z)
    refine double_ind (fun z => send P n (Representation.free ℤ G (Atype P n) g z) =
      tr g (send P n z)) (by simp) (fun _ _ h k => by simp only [map_add, h,k]) ?_ z
    intro i b a
    rw [Representation.free_single_single, send_single, send_single, map_zsmul, tr_e]
    simp [enc, List.map_map, Function.comp_def, mul_assoc]

variable (hp : Antitone P) (hs : Stable P) (h1 : P {1})
def cx : ChainComplex (Rep ℤ G) ℕ :=
  ChainComplex.of (fun n => (freeModel hs n).V)
    (fun n => diff hp (freeModel hs (n+1)) (freeModel hs n))
    (fun n => sq hp (freeModel hs (n+2)) (freeModel hs (n+1)) (freeModel hs n))

def aug : cx hp hs ⟶ (ChainComplex.single₀ _).obj (Rep.trivial ℤ G ℤ) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨diff hp (freeModel hs 0) (zeroModel (hp (Set.empty_subset _) h1)),
      by simp only [cx]; exact sq hp (freeModel hs 1) (freeModel hs 0) (zeroModel (hp (Set.empty_subset _) h1))⟩

set_option maxHeartbeats 600000 in
def res (he : Exact P) : ProjectiveResolution (Rep.trivial ℤ G ℤ) where
  complex := cx hp hs
  projective n := (inferInstance : Projective (Rep.free ℤ G (Atype P n)))
  π := aug hp hs h1
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      let Z : Model P 0 := zeroModel (hp (Set.empty_subset _) h1)
      constructor
      · exact ex hp he (freeModel hs 1) (freeModel hs 0) Z
      · rw [Rep.epi_iff_surjective]
        intro z
        change ℤ at z
        obtain ⟨u,hu,h⟩ := he 0 _ (Z.mem z) (by
          change D (single [] (z : ℤ)) = 0
          rw [show single ([] : List G) z = z • e [] by simp [e], map_zsmul, D_e, bd, smul_zero])
        rw [← (freeModel hs 0).eq] at hu
        obtain ⟨x,rfl⟩ := hu
        exact ⟨x, Z.inj ((j_diff hp _ Z x).trans h)⟩
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m+1+1) (m+1) m (by simp) (by simp)]
      simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', cx, ChainComplex.of, ChainComplex.of_d]
      exact ex hp he (freeModel hs (m+2)) (freeModel hs (m+1)) (freeModel hs m)⟩

lemma finiteH (K : ChainComplex (ModuleCat ℤ) ℕ) (n : ℕ)
    [Module.Finite ℤ (K.X n)] : Module.Finite ℤ (K.homology n) := by
  have := Module.Finite.of_injective (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

include hp hs h1 in
lemma finHom (he : Exact P) (hf : {g : G | P {1,g}}.Finite) (n : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) n) := by
  let Y := {g : G // P {1,g}}
  have : Finite Y := hf
  have : Finite (Atype P n) := by
    let f : Atype P n → List.Vector Y n := fun i =>
      ⟨i.val.attach.map fun x => ⟨x.val, hp (Set.insert_subset_insert
        (Set.singleton_subset_iff.mpr (show x.val ∈ verts i.val from x.property))) i.property.2⟩,
        by simp [i.property.1]⟩
    apply Finite.of_injective f
    intro i j h
    have t (x) : (f x).val.map Subtype.val = x.val := by simp [f, List.map_map, Function.comp_def]
    exact Subtype.ext ((t i).symm.trans (by rw [h, t]))
  let A := Rep.trivial ℤ G ℤ
  let B := res hp hs h1 he
  have : Module.Finite ℤ (Atype P n →₀ A) :=
    (inferInstance : Module.Finite ℤ (Atype P n →₀ ℤ))
  have : Module.Finite ℤ ((B.complex.coinvariantsTensorObj A).X n) :=
    Module.Finite.of_surjective (Rep.coinvariantsTensorFreeLEquiv A (Atype P n)).symm.toLinearMap
      (Rep.coinvariantsTensorFreeLEquiv A (Atype P n)).symm.surjective
  have := finiteH (B.complex.coinvariantsTensorObj A) n
  let i := (groupHomologyIso A n B).inv
  exact Module.Finite.of_surjective i.hom ((ModuleCat.epi_iff_surjective i).mp inferInstance)
end Resolution

section Words
open Monoid.CoprodI
abbrev F (I A : Type) [CommGroup A] := Monoid.CoprodI (fun _ : I => A)
variable {I A : Type} [CommGroup A]

abbrev L (i : I) : A →* F I A := of (M := fun _ : I => A) (i := i)
def W (x : F I A) : Word (fun _ : I => A) := Word.equiv x
abbrev hd (x : F I A) := (W x).fstIdx
def len (x : F I A) := (W x).toList.length
def count (i : I) (x : F I A) := ((W x).toList.map Sigma.fst).count i

lemma prodW (x : F I A) : (W x).prod = x := Word.equiv.symm_apply_apply _
@[simp] lemma Wprod (w : Word (fun _ : I => A)) : W w.prod = w := Word.equiv.apply_symm_apply _
@[simp] lemma W1 : W (1 : F I A) = Word.empty := Wprod Word.empty
@[simp] lemma hd1 : hd (1 : F I A) = none := by simp [hd, Word.fstIdx]
@[simp] lemma len1 : len (1 : F I A) = 0 := by simp [len]
@[simp] lemma count1 (i : I) : count i (1 : F I A) = 0 := by simp [count]

variable {x y : F I A} {i j : I} {a b : A}
lemma Wcons (ha : a ≠ 1) (h : hd x ≠ some i) :
    W (L i a * x) = Word.cons a (W x) h ha := by
  rw [← Wprod (Word.cons _ _ h ha), Word.prod_cons, prodW]
@[simp] lemma hd_cons (ha : a ≠ 1) (h : hd x ≠ some i) : hd (L i a * x) = some i := by
  simp [hd, Wcons ha h]
lemma len_cons (ha : a ≠ 1) (h : hd x ≠ some i) : len (L i a * x) = len x + 1 := by
  simp [len, Wcons ha h]
lemma count_cons (ha : a ≠ 1) (h : hd x ≠ some i) (j : I) :
    count j (L i a * x) = count j x + if i = j then 1 else 0 := by
  simp [count, Wcons ha h, List.count_cons]
@[simp] lemma hd_L (i : I) (ha : a ≠ 1) : hd (L i a) = some i := by
  simpa using hd_cons ha (x := 1) (i := i) (by simp)
lemma len_L (i : I) (ha : a ≠ 1) : len (L i a) = 1 := by
  simpa using len_cons ha (x := 1) (i := i) (by simp)
@[simp] lemma hd_L_inv (i : I) (ha : a ≠ 1) : hd (L i a)⁻¹ = some i := by
  rw [← map_inv, hd_L i (inv_ne_one.mpr ha)]

lemma wind {motive : F I A → Prop} (x : F I A) (one : motive 1)
    (step : ∀ i a y, a ≠ 1 → hd y ≠ some i → motive y → motive (L i a * y)) : motive x := by
  rw [← prodW x]
  induction W x using Word.consRecOn with
  | empty => exact one
  | cons i a w h k ih =>
    rw [Word.prod_cons]
    exact step i a _ k (by unfold hd; rwa [Wprod]) ih

lemma decomp (h : x ≠ 1) : ∃ i a y, a ≠ 1 ∧ hd y ≠ some i ∧ x = L i a * y := by
  induction x using wind with
  | one => contradiction
  | step i a y ha k _ => exact ⟨i,a,y,ha,k,rfl⟩

lemma strip (h : hd x = some i) : ∃ a y, a ≠ 1 ∧ hd y ≠ some i ∧ x = L i a * y := by
  obtain ⟨j,a,y,ha,hy,rfl⟩ := decomp (x := x) (by rintro rfl; simp at h)
  rw [hd_cons ha hy] at h
  exact Option.some.inj h ▸ ⟨a,y,ha,hy,rfl⟩

lemma hd_none : hd x = none ↔ x = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hd1⟩
  by_contra k
  obtain ⟨_,_,_,a,b,rfl⟩ := decomp k
  rw [hd_cons a b] at h
  contradiction

lemma len_zero : len x = 0 ↔ x = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; exact len1⟩
  by_contra k
  obtain ⟨_,_,_,a,b,rfl⟩ := decomp k
  rw [len_cons a b] at h
  contradiction


lemma asNe (hx : x ≠ 1) : ∃ i j, ∃ w : NeWord (fun _ : I => A) i j, x = w.prod := by
  obtain ⟨i,j,w,h⟩ := NeWord.of_word (W x) (by
    intro he; apply hx; rw [← prodW x, he]; rfl)
  exact ⟨i,j,w, by rw [NeWord.prod,h,prodW]⟩

lemma hdNe (w : NeWord (fun _ : I => A) i j) : hd w.prod = some i := by
  simp [hd, NeWord.prod, Word.fstIdx, Wprod, NeWord.toWord]
lemma lenNe (w : NeWord (fun _ : I => A) i j) : len w.prod = w.toList.length := by
  rw [len,NeWord.prod,Wprod]; rfl

lemma join (hx : x ≠ 1) (hy : y ≠ 1) (h : hd x⁻¹ ≠ hd y) :
    hd (x*y) = hd x ∧ len (x*y) = len x + len y := by
  obtain ⟨i,j,p,rfl⟩ := asNe hx
  obtain ⟨k,l,q,rfl⟩ := asNe hy
  rw [← NeWord.inv_prod, hdNe, hdNe] at h
  rw [← NeWord.append_prod (hne := fun he => h (congrArg some he))]
  simp only [hdNe,lenNe, NeWord.toList, List.length_append, and_self]

@[simp] lemma len_inv (x : F I A) : len x⁻¹ = len x := by
  by_cases h : x = 1
  · simp [h]
  obtain ⟨i,j,w,rfl⟩ := asNe h
  rw [← NeWord.inv_prod,lenNe,lenNe]
  clear h
  induction w with
  | singleton => rfl
  | append p _ q hp hq => simp [NeWord.inv,hp,hq,add_comm]

lemma hd_left (h : hd x⁻¹ ≠ hd y) (hx : x ≠ 1) : hd (x*y) = hd x := by
  by_cases k : y = 1
  · simp [k]
  exact (join hx k h).1

lemma hd_right (h : hd x⁻¹ ≠ hd y) (hy : y ≠ 1) : hd (x*y)⁻¹ = hd y⁻¹ := by
  rw [mul_inv_rev]
  exact hd_left (by simpa using h.symm) (inv_ne_one.mpr hy)

lemma add_len (h : hd x⁻¹ ≠ hd y) : len (x*y) = len x + len y := by
  by_cases k : y = 1
  · simp [k]
  by_cases t : x = 1
  · simp [t]
  exact (join t k h).2

lemma Lne (i : I) (ha : a ≠ 1) : L i a ≠ 1 :=
  fun h => by simpa [h] using hd_L i ha

lemma mul_len_le (i : I) (a : A) (x : F I A) : len (L i a * x) ≤ len x + 1 := by
  by_cases h : a = 1
  · simp [h]
  by_cases k : hd x = some i
  · obtain ⟨b,y,hb,hy,rfl⟩ := strip k
    rw [← mul_assoc, ← map_mul,len_cons hb hy]
    by_cases t : a*b = 1
    · simp [t]; omega
    rw [len_cons t hy]; omega
  exact (len_cons h k).le

lemma len_le (x y : F I A) : len (x*y) ≤ len x + len y := by
  induction x using wind with
  | one => simp
  | step i a z ha hz ih =>
    rw [mul_assoc, len_cons ha hz]
    have := mul_len_le i a (z*y)
    omega

lemma common (h : len (x⁻¹*y) < len x + len y) : hd x = hd y := by
  by_contra t
  rw [add_len (by simpa using t : hd x⁻¹⁻¹ ≠ hd y), len_inv] at h
  exact (lt_irrefl _ h)

lemma torsion_ends (h : IsOfFinOrder x) : hd x = hd x⁻¹ := by
  by_contra k
  have hx : x ≠ 1 := by rintro rfl; simp at k
  have aux (n : ℕ) : hd (x^(n+1)) = hd x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' _ (n+1)]
      exact hd_left (by rwa [ih,ne_comm]) hx
  obtain ⟨n,hn,hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  cases n with
  | zero => contradiction
  | succ n => exact hx (hd_none.mp ((aux n).symm.trans (by rw [hp,hd1])))

lemma torsion_form (hx : x ≠ 1) (ht : IsOfFinOrder x) :
    ∃ i a, ∃ u : F I A, a ≠ 1 ∧ hd u⁻¹ ≠ some i ∧ x = u * L i a * u⁻¹ := by
  induction x using WellFounded.induction (measure len).wf with
  | h x ih =>
    obtain ⟨i,a,y,ha,hy,rfl⟩ := decomp hx
    by_cases t : y = 1
    · exact ⟨i,a,1,ha,by simp,by simp [t]⟩
    have e1 := torsion_ends ht
    rw [hd_cons ha hy, hd_right (by rw [hd_L_inv _ ha]; exact hy.symm) t] at e1
    obtain ⟨b,z,hb,hz,he⟩ := strip e1.symm
    have ey : y = z⁻¹ * L i b⁻¹ := by rw [← inv_inv y,he,mul_inv_rev,map_inv]
    have hh : y * L i a = (L i a)⁻¹ * (L i a * y) * ((L i a)⁻¹)⁻¹ := by simp
    have lt : len (y * L i a) < len (L i a * y) := by
      rw [len_cons ha hy]
      have p := len_cons hb hz
      rw [← he, len_inv] at p
      conv_lhs => rw [ey, mul_assoc, ← map_mul]
      have q := len_le z⁻¹ (L i (b⁻¹*a))
      have r := mul_len_le i (b⁻¹*a) 1
      simp only [mul_one,len1] at r
      rw [len_inv] at q
      omega
    obtain ⟨j,c,u,hc,hu,hf⟩ := ih (y * L i a) lt
      (by exact fun h => hx (mul_eq_one_comm.mp h)) (by rw [hh]; obtain ⟨n,hn,hp⟩ := ht.exists_pow_eq_one; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [conj_pow, hp]; simp⟩)
    have e : L i a * y = L i a * (u * L j c * u⁻¹) * (L i a)⁻¹ := by rw [← hf]; group
    by_cases r : hd (L i a * u)⁻¹ = some j
    · obtain ⟨d,v,hd',hv,hv'⟩ := strip r
      have f : L i a * u = v⁻¹ * (L j d)⁻¹ := by rw [← mul_inv_rev, ← hv',inv_inv]
      refine ⟨j,c,v⁻¹,hc,by simpa using hv,?_⟩
      rw [e, show L i a * (u * L j c * u⁻¹) * (L i a)⁻¹ =
        L i a * u * L j c * (L i a * u)⁻¹ by group, f]
      simp only [mul_inv_rev,inv_inv, mul_assoc]
      rw [← mul_assoc (L j c), ← map_mul, ← mul_assoc (L j d)⁻¹, ← map_inv, ← map_mul]
      simp [mul_comm c d]
    exact ⟨j,c,L i a*u,hc,r, by rw [e]; group⟩

-- ev 取逆自同构，因此右乘一个生成元等于对当前各个像再施行一次部分共轭。
abbrev K (I A : Type) [CommGroup A] :=
  ↥(Functor.mapAut (GrpCat.of (F I A)) GrpCat.abelianize).ker

def ev (g : K I A) : F I A ≃* F I A := g.val.symm.groupIsoToMulEquiv
@[simp] lemma ev_one (x : F I A) : ev 1 x = x := rfl
lemma ev_mul (g h : K I A) (x) : ev (g*h) x = ev h (ev g x) := rfl
@[simp] lemma ev_cancel (g : K I A) (x) : ev g⁻¹ (ev g x) = x := by
  rw [← ev_mul, mul_inv_cancel,ev_one]

lemma kext {g h : K I A} (t : ∀ i a, ev g (L i a) = ev h (L i a)) : g = h := by
  apply inv_injective
  apply Subtype.ext
  apply Iso.ext
  apply GrpCat.hom_ext
  exact ext_hom _ _ (fun i => MonoidHom.ext (t i))

def proj (i : I) : F I A →* A :=
  lift (M := fun _ : I => A) (fun j => if j = i then MonoidHom.id _ else 1)
lemma proj_L (i j : I) (a : A) : proj i (L j a) = if j = i then a else 1 := by
  by_cases h : j = i <;> simp [proj,L,h]

lemma proj_ev (i : I) (g : K I A) (x) : proj i (ev g x) = proj i x := by
  have h := congrArg (fun e => (e : Aut (GrpCat.abelianize.obj (GrpCat.of (F I A)))).hom)
    (show Functor.mapAut _ GrpCat.abelianize (g⁻¹ : K I A).val = 1 from (g⁻¹ : K I A).property)
  have he : Abelianization.of (ev g x) = Abelianization.of x :=
    DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom h) (Abelianization.of x)
  exact congrArg (Abelianization.lift (proj i)) he

lemma torsion_image [Finite A] (g : K I A) (i : I) (ha : a ≠ 1) :
    ∃ u, hd u⁻¹ ≠ some i ∧ ev g (L i a) = u * L i a * u⁻¹ := by
  have ht : IsOfFinOrder (ev g (L i a)) := by
    obtain ⟨n,hn,hp⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow, ← map_pow,hp,map_one,map_one]⟩
  obtain ⟨j,b,u,_,hu,h⟩ := torsion_form ((map_ne_one_iff (ev g) (ev g).injective).mpr (Lne i ha)) ht
  have t := proj_ev i g (L i a)
  rw [h,map_mul,map_mul,map_inv,proj_L,proj_L,mul_comm (proj i u),mul_assoc,mul_inv_cancel,mul_one,
    if_pos rfl] at t
  split at t
  · subst j
    subst b
    exact ⟨u,hu,h⟩
  · exact (ha t.symm).elim

abbrev Color (I A : Type) := Option I → A
def gap (f : Color I A) (r s : Option I) := (f r)⁻¹ * f s
def twist (i : I) (f : Color I A) : F I A →* F I A :=
  lift (M := fun _ : I => A) fun j =>
    (MulAut.conj (L i (gap f none (some j)))).toMonoidHom.comp (L j)

lemma twL (i j : I) (f : Color I A) (a : A) :
    twist i f (L j a) =
      L i (gap f none (some j)) * L j a * (L i (gap f none (some j)))⁻¹ := by
  rw [twist, L, lift_of]; rfl
@[simp] lemma twSame (i : I) (f : Color I A) (a : A) :
    twist i f (L i a) = L i a := by
  rw [twL, ← map_inv, ← map_mul, ← map_mul, mul_comm _ a, mul_assoc, mul_inv_cancel, mul_one]

lemma twMul (i : I) (f t : Color I A) (x) :
    twist i t (twist i f x) = twist i (f*t) x := by
  suffices (twist i t).comp (twist i f) = twist i (f*t) from DFunLike.congr_fun this _
  apply ext_hom
  intro j
  apply MonoidHom.ext
  intro a
  change twist i t (twist i f (L j a)) = twist i (f*t) (L j a)
  rw [twL, map_mul, map_mul, map_inv, twSame, twL, twL]
  rw [show gap (f*t) none (some j) = gap f none (some j) * gap t none (some j)
    by simp only [gap, Pi.mul_apply, mul_inv_rev]; ac_rfl, map_mul]
  group

@[simp] lemma twOne (i : I) (x : F I A) : twist i 1 x = x := by
  induction x using wind with
  | one => simp
  | step j a y _ _ ih => rw [map_mul,ih,twL]; simp [gap]

def T (i : I) (f : Color I A) : K I A :=
  ⟨⟨GrpCat.ofHom (twist i f⁻¹), GrpCat.ofHom (twist i f),
    GrpCat.hom_ext (MonoidHom.ext (fun x =>
      show twist i f (twist i f⁻¹ x) = x by rw [twMul, inv_mul_cancel, twOne])),
    GrpCat.hom_ext (MonoidHom.ext (fun x =>
      show twist i f⁻¹ (twist i f x) = x by rw [twMul, mul_inv_cancel, twOne]))⟩, by
    apply Iso.ext
    apply CommGrpCat.hom_ext
    apply Abelianization.hom_ext
    apply ext_hom
    intro j
    apply MonoidHom.ext
    intro a
    change Abelianization.of (twist i f⁻¹ (L j a)) = Abelianization.of (L j a)
    rw [twL,map_mul,map_mul,map_inv,mul_comm _ (Abelianization.of (L j a)),mul_assoc,
      mul_inv_cancel,mul_one]⟩

@[simp] lemma ev_T (i : I) (f : Color I A) (x) : ev (T i f) x = twist i f x := rfl
lemma Tmul (i : I) (f t : Color I A) : T i f * T i t = T i (f*t) :=
  kext fun j a => by rw [ev_mul, ev_T, ev_T, ev_T, twMul]
@[simp] lemma Tone (i : I) : T i (1 : Color I A) = 1 := kext fun j a => by rw [ev_T,twOne,ev_one]
@[simp] lemma Tinv (i : I) (f : Color I A) : (T i f)⁻¹ = T i f⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [Tmul,mul_inv_cancel,Tone]

-- 处理一个词段时，记录前一因子的指标 r，以便合并边界处属于 i 的音节。
def seg (i : I) (f : Color I A) (r : Option I) (x : F I A) :=
  (L i (gap f none r))⁻¹ * twist i f x

@[simp] lemma seg_none (i : I) (f : Color I A) (x) : seg i f none x = twist i f x := by
  simp [seg, gap]
@[simp] lemma seg_one (i : I) (r) (x : F I A) : seg i 1 r x = x := by simp [seg,gap]

lemma splitAt (i : I) (x : F I A) : ∃ a y, hd y ≠ some i ∧ x = L i a * y := by
  by_cases h : hd x = some i
  · obtain ⟨a,y,_,hy,t⟩ := strip h
    exact ⟨a,y,hy,t⟩
  exact ⟨1,x,h,by simp⟩

lemma seg_step (i j : I) (a b : A) (z : F I A) (f : Color I A) (r : Option I) :
    seg i f r (L i a * (L j b * z)) =
    L i (a * gap f r (some j)) * (L j b * seg i f (some j) z) := by
  unfold seg
  rw [map_mul, twSame, map_mul, twL]
  have t : L i (a * gap f r (some j)) =
      (L i (gap f none r))⁻¹ * L i a * L i (gap f none (some j)) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    simp only [gap,mul_inv_rev,inv_inv]
    rw [mul_assoc, mul_assoc, mul_left_comm (f none) a, mul_inv_cancel_left, mul_left_comm]
  rw [t]; group

lemma seg_end (i : I) (a : A) (f : Color I A) (r : Option I) :
    seg i f r (L i a) = L i (a * gap f r none) := by
  rw [seg, twSame, ← map_inv, ← map_mul]
  simp [gap, mul_comm a]

lemma seg_head (i : I) (f : Color I A) (j : I) (hj : j ≠ i)
    (x : F I A) (hx : hd x ≠ some j) : hd (seg i f (some j) x) ≠ some j := by
  induction x using WellFounded.induction (measure len).wf generalizing j with
  | h x ih =>
    obtain ⟨a,y,hy,rfl⟩ := splitAt i x
    have aux (z : F I A) (hz : hd z ≠ some i) (b : A) :
        hd (L i b * z) ≠ some j ↔ b ≠ 1 ∨ hd z ≠ some j := by
      by_cases hb : b = 1
      · simp [hb]
      rw [hd_cons hb hz]
      simp [hb,Ne.symm hj]
    rw [aux y hy] at hx
    by_cases he : y = 1
    · subst y
      rw [mul_one,seg_end]
      by_cases t : a * gap f (some j) none = 1
      · simp [t]
      rw [hd_L _ t]; exact fun e => hj (Option.some.inj e.symm)
    obtain ⟨k,b,z,hb,hz,rfl⟩ := decomp he
    rw [hd_cons hb hz] at hy hx
    have hk : k ≠ i := by simpa using hy
    have lt : len z < len (L i a * (L k b * z)) := by
      by_cases h : a = 1
      · simp [h,len_cons hb hz]
      rw [len_cons h (by rwa [hd_cons hb hz]),len_cons hb hz]; omega
    have h := ih z lt k hk hz
    rw [seg_step, aux _ (by rwa [hd_cons hb h]), hd_cons hb h]
    by_cases q : k = j
    · subst k; simpa [gap] using hx
    exact Or.inr (by simpa using q)

lemma len_pre (h : hd x ≠ some i) (a : A) :
    len (L i a * x) = len x + if a = 1 then 0 else 1 := by
  by_cases ha : a = 1
  · simp [ha]
  rw [len_cons ha h, if_neg ha]
lemma count_pre (h : hd x ≠ some i) (a : A) (hj : j ≠ i) :
    count j (L i a * x) = count j x := by
  by_cases ha : a = 1
  · simp [ha]
  rw [count_cons ha h, if_neg hj.symm, add_zero]

lemma other (f : Color I A) (hj : j ≠ i) (x : F I A) (r : Option I) :
    count j (seg i f r x) = count j x := by
  induction x using WellFounded.induction (measure len).wf generalizing r with
  | h x ih =>
    obtain ⟨a,y,hy,rfl⟩ := splitAt i x
    rw [count_pre hy a hj]
    by_cases he : y = 1
    · subst y
      rw [mul_one,seg_end, ← mul_one (L i _),count_pre (by simp) _ hj]
    obtain ⟨k,b,z,hb,hz,rfl⟩ := decomp he
    have hk : k ≠ i := by simpa [hd_cons hb hz] using hy
    have lt : len z < len (L i a * (L k b * z)) := by
      rw [len_pre hy, len_cons hb hz]; omega
    have hm := seg_head i f k hk z hz
    rw [seg_step, count_pre (by rw [hd_cons hb hm]; simpa using hk) _ hj,
      count_cons hb hm, ih z lt, count_cons hb hz]

def cost (a : A) : ℕ := if a = 1 then 0 else 1
def Turn (i : I) (x : F I A) (p : F I A) (a : A) (y : F I A) :=
  hd p ≠ some i ∧ hd y ≠ some i ∧ p*x = L i a * y
def Improves {B : Type} (f : B → A) (t : A) :=
  (∀ b, cost (f b) ≤ cost t) ∧ ((∀ b, cost (f b) = cost t) → ∀ b, f b = t)


-- 每个 i 音节（包括可能插入音节的空隙）都变成 a * gap。
-- 逐段比较长度，并保留同时取等时词本身相等的结论。
lemma compareSeg {B : Type} (i : I) (x : F I A) (f : B → Color I A) (t : Color I A)
    (h : ∀ p a y, Turn i x p a y →
      Improves (fun b => a * gap (f b) (hd p) (hd y)) (a * gap t (hd p) (hd y)))
    (z : F I A) (p : F I A) (hp : hd p ≠ some i) (he : p*x = z) (hr : hd p ≠ hd z ∨ p = 1) :
    (∀ b, len (seg i (f b) (hd p) z) ≤ len (seg i t (hd p) z)) ∧
    ((∀ b, len (seg i (f b) (hd p) z) = len (seg i t (hd p) z)) →
      ∀ b, seg i (f b) (hd p) z = seg i t (hd p) z) := by
  induction z using WellFounded.induction (measure len).wf generalizing p with
  | h z ih =>
    obtain ⟨a,y,hy,rfl⟩ := splitAt i z
    obtain ⟨le,eq⟩ := h p a y ⟨hp,hy,he⟩
    have lenL (c : A) : len (L i c) = cost c := by
      by_cases q : c = 1
      · simp [q,cost]
      simp [cost,q,len_L _ q]
    by_cases h1 : y = 1
    · subst y
      simp only [mul_one,seg_end,lenL,hd1] at le eq ⊢
      exact ⟨le,fun u b => congrArg (L i) (eq u b)⟩
    obtain ⟨j,c,w,hc,hw,rfl⟩ := decomp h1
    have ji : j ≠ i := by simpa [hd_cons hc hw] using hy
    let q := L j c⁻¹ * (L i a⁻¹ * p)
    have hq : hd q = some j := by
      apply hd_cons (inv_ne_one.mpr hc)
      by_cases e : a = 1
      · subst a
        rcases hr with h | h
        · simpa [hd_cons hc hw] using h
        simp [h]
      rw [hd_cons (inv_ne_one.mpr e) hp]
      simpa using ji.symm
    have lt : len w < len (L i a * (L j c * w)) := by
      rw [len_pre hy,len_cons hc hw]; omega
    obtain ⟨le',eq'⟩ := ih w lt q (by simpa [hq] using ji)
      (by dsimp [q]; rw [map_inv,map_inv,mul_assoc,mul_assoc,he]; simp)
      (Or.inl (by rw [hq]; exact hw.symm))
    rw [hq] at le' eq'
    rw [hd_cons hc hw] at le eq
    dsimp only at le eq
    have formula (u : Color I A) :
        len (seg i u (hd p) (L i a * (L j c * w))) =
        len (seg i u (some j) w) + 1 + cost (a * gap u (hd p) (some j)) := by
      have hu := seg_head i u j ji w hw
      rw [seg_step, len_pre (by rw [hd_cons hc hu]; simpa using ji),len_cons hc hu]
      rfl
    simp only [formula]
    constructor
    · intro b
      exact Nat.add_le_add (Nat.add_le_add_right (le' b) _) (le b)
    intro heq b
    have h2 := eq (fun u => by have := le' u; specialize heq u; specialize le u; omega) b
    have h3 := eq' (fun u => by have := le u; specialize heq u; specialize le' u; omega) b
    rw [seg_step,seg_step,h2,h3]

lemma compareTw {B : Type} (i : I) (x : F I A) (f : B → Color I A) (t : Color I A)
    (h : ∀ p a y, Turn i x p a y →
      Improves (fun b => a * gap (f b) (hd p) (hd y)) (a * gap t (hd p) (hd y))) :
    (∀ b, len (twist i (f b) x) ≤ len (twist i t x)) ∧
    ((∀ b, len (twist i (f b) x) = len (twist i t x)) →
      ∀ b, twist i (f b) x = twist i t x) := by
  simpa only [hd1,seg_none] using compareSeg i x f t h x 1 (by simp) (one_mul _) (Or.inr rfl)

section Cut
variable [Fintype I] [Fintype A]

lemma finiteBall (N : ℕ) : {x : F I A | len x ≤ N}.Finite := by
  have h : Function.Injective (fun x : F I A => (W x).toList) := by
    intro a b hab
    exact Word.equiv.injective (Word.ext hab)
  exact (List.finite_length_le (Σ _ : I, A) N).preimage h.injOn

omit [Fintype I] [Fintype A] in
lemma shortId (g : K I A) (h : ∀ i a, len (ev g (L i a)) ≤ len (L i a)) : g = 1 := by
  apply kext
  intro i a
  rw [ev_one]
  by_cases ha : a = 1
  · simp [ha]
  have he := h i a
  rw [len_L _ ha] at he
  have t := proj_ev i g (L i a)
  rw [proj_L, if_pos rfl] at t
  generalize ev g (L i a) = z at he t ⊢
  obtain ⟨j,b,y,hb,hy,rfl⟩ := decomp (x := z) (by rintro rfl; rw [map_one] at t; exact ha t.symm)
  rw [len_cons hb hy] at he
  have ee : y = 1 := len_zero.mp (by omega)
  subst y
  rw [mul_one,proj_L] at t
  split at t
  · subst j; subst b; rw [mul_one]
  · exact (ha t.symm).elim

omit [Fintype A] in
lemma firstId (g : K I A) (h : ∀ x y, hd x = hd y → hd (ev g⁻¹ x) = hd (ev g⁻¹ y))
    (d : A) (hd' : d ≠ 1) : g = 1 := by
  let u : Option I → F I A := fun j => j.elim 1 (fun i => L i d)
  have hu (j) : hd (u j) = j := by cases j <;> simp [u,hd_L _ hd']
  let f := fun j => hd (ev g⁻¹ (u j))
  have hf (x) : f (hd x) = hd (ev g⁻¹ x) := h _ _ (hu _)
  have hi : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    intro j
    exact ⟨hd (ev g (u j)), by rw [hf,ev_cancel,hu]⟩
  have hl (x) : len x ≤ len (ev g⁻¹ x) := by
    induction x using wind with
    | one => simp
    | step i a y ha hy ih =>
      have ne : hd (ev g⁻¹ (L i a))⁻¹ ≠ hd (ev g⁻¹ y) := by
        rw [← map_inv, ← hf, ← hf,hd_L_inv i ha]
        exact fun t => hy (hi t.symm)
      have p : len (ev g⁻¹ (L i a)) ≠ 0 := by
        rw [Ne, len_zero,map_eq_one_iff _ (ev g⁻¹).injective]
        exact Lne _ ha
      rw [map_mul,add_len ne,len_cons ha hy]
      omega
  exact shortId g fun i a => by simpa using hl (ev g (L i a))

-- 用逆像首指标着色。远离单位元时，沿一条边移动不再改变颜色。
def col (g : K I A) (x : F I A) := hd (ev g⁻¹ x)
def Bad (g : K I A) (v : F I A) := v ≠ 1 ∧
  ∃ i a, hd v⁻¹ ≠ some i ∧ col g (v * L i a) ≠ col g v

lemma badFin (g : K I A) : {v | Bad g v}.Finite := by
  let N := ∑ i : I, ∑ a : A, len (ev g⁻¹ (L i a))
  apply ((finiteBall N).preimage (ev g⁻¹).injective.injOn).subset
  rintro v ⟨_,i,a,_,h⟩
  change len (ev g⁻¹ v) ≤ N
  have h1 : len (ev g⁻¹ (L i a)) ≤ N := by
    exact le_trans (Finset.single_le_sum (f := fun a => len (ev g⁻¹ (L i a)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
      (Finset.single_le_sum (f := fun i => ∑ a : A, len (ev g⁻¹ (L i a)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  by_contra! k
  apply h
  symm
  apply common
  rw [map_mul,inv_mul_cancel_left]
  omega

omit [Fintype I] [Fintype A] in
lemma outward (g : K I A) (N : ℕ) (h : ∀ v, Bad g v → len v ≤ N)
    (v : F I A) (hv : N < len v) (z : F I A) (hz : hd v⁻¹ ≠ hd z) :
    col g (v*z) = col g v := by
  induction z using wind generalizing v with
  | one => simp
  | step i a y ha hy ih =>
    rw [hd_cons ha hy] at hz
    have t : col g (v*L i a) = col g v := by
      by_contra k
      exact (not_le_of_gt hv) (h v ⟨by rintro rfl; simp at hv, i,a,hz,k⟩)
    have p : N < len (v * L i a) := by
      rw [add_len (by rwa [hd_L _ ha])]; omega
    rw [← mul_assoc,ih _ p (by rw [hd_right (by rwa [hd_L _ ha]) (Lne _ ha),hd_L_inv i ha]
                               exact hy.symm),t]

omit [Fintype I] [Fintype A] in
lemma colEdge (g : K I A) (v : F I A) (i : I) (a : A)
    (hv : v ≠ 1) (hw : v * ev g (L i a) ≠ 1) :
    col g v = col g (v * ev g (L i a)) := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : len (ev g⁻¹ v) ≠ 0 :=
    fun e => hv ((ev g⁻¹).injective ((len_zero.mp e).trans (map_one _).symm))
  have h2 : len (ev g⁻¹ (v * ev g (L i a))) ≠ 0 :=
    fun e => hw ((ev g⁻¹).injective ((len_zero.mp e).trans (map_one _).symm))
  apply common
  rw [map_mul,ev_cancel,inv_mul_cancel_left,len_L i ha]
  rw [map_mul,ev_cancel] at h2
  omega

omit [Fintype I] in
lemma sector (g : K I A) (v : F I A) (hm : ∀ w, Bad g w → len w ≤ len v)
    (d : A) (hd' : d ≠ 1) :
    ∃ c : Option I → Option I, ∀ z, hd z ≠ hd v⁻¹ ∨ z = 1 → col g (v*z) = c (hd z) := by
  let c : Option I → Option I := fun r => r.elim (col g v) (fun i => col g (v * L i d))
  have grow (i : I) (a : A) (ha : a ≠ 1) (hi : hd v⁻¹ ≠ some i)
      (y : F I A) (hy : hd y ≠ some i) :
      col g (v * L i a * y) = col g (v * L i a) ∧ v * L i a * y ≠ 1 := by
    have t : hd v⁻¹ ≠ hd (L i a) := by rwa [hd_L i ha]
    have hl : len v < len (v * L i a) := by rw [add_len t,len_L i ha]; omega
    have h : hd (v * L i a)⁻¹ ≠ hd y := by rw [hd_right t (Lne _ ha),hd_L_inv i ha]; exact hy.symm
    exact ⟨outward g _ hm _ hl _ h, fun e => by have := add_len h; rw [e,len1] at this; omega⟩
  refine ⟨c, fun z hz => ?_⟩
  by_cases h : z = 1
  · subst z; simp [c]
  obtain ⟨i,a,y,ha,hy,rfl⟩ := decomp h
  have hi := (hz.resolve_right h).symm
  rw [hd_cons ha hy] at hi
  rw [hd_cons ha hy,← mul_assoc,(grow i a ha hi y hy).1]
  change col g (v * L i a) = col g (v * L i d)
  by_cases e : a = d
  · rw [e]
  obtain ⟨u,hu,he⟩ := torsion_image g i (a := a⁻¹*d) (by rw [Ne,inv_mul_eq_one]; exact e)
  have eq : v * L i a * u⁻¹ * ev g (L i (a⁻¹*d)) = v * L i d * u⁻¹ := by
    rw [he,map_mul,map_inv]; group
  have h1 := grow i a ha hi u⁻¹ hu
  have h2 := grow i d hd' hi u⁻¹ hu
  have h3 := colEdge g _ i (a⁻¹*d) h1.2 (by rw [eq]; exact h2.2)
  rwa [eq,h1.1,h2.1] at h3

def Safe (g : K I A) (m : I) (s : Option I → Prop) :=
  ∀ i a p, hd p ≠ some m → hd (p * ev g (L i a)) ≠ some m →
    (s (hd p) ↔ s (hd (p * ev g (L i a))))

-- 取最远的颜色变化点 v。除指向根的方向 m 外，各向外分支都有单一颜色。
-- 不经过 m 的生成元像中的转向都保持颜色，由此得到安全的二分。
lemma cut (g : K I A) (hg : g ≠ 1) :
    ∃ m s, Safe g m s ∧ ¬s none ∧ ∃ j, j ≠ m ∧ s (some j) := by
  obtain ⟨d,hd'⟩ : ∃ d : A, d ≠ 1 := by
    by_contra! h
    exact hg (kext (fun i a => by rw [h a]; simp))
  have hb : {v | Bad g v}.Nonempty := by
    by_contra h
    obtain ⟨c,hc⟩ := sector g 1 (fun v t => (h ⟨v,t⟩).elim) d hd'
    have hh (x) : hd (ev g⁻¹ x) = c (hd x) := by
      simpa only [one_mul,col] using hc x (by simp [hd_none]; tauto)
    exact hg (firstId g (fun x y t => by rw [hh,hh,t]) d hd')
  obtain ⟨v,hv,hm⟩ := Set.exists_max_image _ len (badFin g) hb
  obtain ⟨hv,j,a,hj,he⟩ := hv
  obtain ⟨m,b,u,hb,hu,hu'⟩ := decomp (inv_ne_one.mpr hv)
  have hm' : hd v⁻¹ = some m := by rw [hu',hd_cons hb hu]
  obtain ⟨c,hc⟩ := sector g v hm d hd'
  have h0 : col g v = c none := by simpa using hc 1 (Or.inr rfl)
  have ha : a ≠ 1 := by rintro rfl; simp at he
  have h1 := hc (L j a) (Or.inl (by rw [hd_L _ ha]; exact hj.symm))
  rw [hd_L _ ha] at h1
  rw [h0,h1] at he
  refine ⟨m,fun r => c r ≠ c none,?_,fun h => h rfl,j,
    fun t => hj (by rw [t,hm']),he⟩
  intro i a p hp hq
  have aux (x) (h : hd x ≠ some m) : col g (v*x) = c (hd x) ∧ v*x ≠ 1 := by
    refine ⟨hc x (Or.inl (by rwa [hm'])), ?_⟩
    intro k
    exact h ((congrArg hd (eq_inv_of_mul_eq_one_right k)).trans hm')
  have t := colEdge g (v*p) i a (aux _ hp).2 (by rw [mul_assoc]; exact (aux _ hq).2)
  rw [mul_assoc,(aux _ hp).1,(aux _ hq).1] at t
  dsimp only
  rw [t]
end Cut

-- 先比较生成元像的总长度，再按所有词的像长作字典序比较。
section Height
variable [Fintype I] [Fintype A]

abbrev Height := Lex (ℕ → ℕ)
def tests (I A : Type) [CommGroup A] [Fintype I] [Fintype A] : ℕ → F I A :=
  haveI : Countable (F I A) := Function.Injective.countable
    (f := fun x : F I A => (W x).toList) fun _ _ h => Word.equiv.injective (Word.ext h)
  (exists_surjective_nat (F I A)).choose
lemma tests_onto : Function.Surjective (tests I A) := by
  unfold tests
  exact Classical.choose_spec _

def score (g : K I A) (l : F I A → ℕ) : Height := toLex fun n =>
  match n with
  | 0 => ∑ i : I, ∑ a : A, l (ev g (L i a))
  | n+1 => l (ev g (tests I A n))
def ht (g : K I A) := score g len

lemma lt0 {x y : Height} (h : ofLex x 0 < ofLex y 0) : x < y :=
  ⟨0,by simp,h⟩

omit [Fintype I] [Fintype A] in
lemma rigid (g h : K I A) (u : ∀ x, len (ev g x) ≤ len (ev h x)) : g = h := by
  have he : h⁻¹*g = 1 := shortId _ (by
    intro i a
    rw [ev_mul]
    have hu := u (ev h⁻¹ (L i a))
    rwa [← ev_mul h⁻¹ h,inv_mul_cancel,ev_one] at hu)
  exact (inv_mul_eq_one.mp he).symm

lemma ht_inj : Function.Injective (ht (I := I) (A := A)) := by
  intro g h he
  apply rigid
  intro x
  obtain ⟨n,rfl⟩ := tests_onto x
  exact le_of_eq (congrFun (congrArg ofLex he) (n+1))


lemma dropOrEq {B : Type} (g : B → K I A) (h : K I A)
    (hu : ∀ i a b, len (ev (g b) (L i a)) ≤ len (ev h (L i a)))
    (he : ∀ i a, (∀ b, len (ev (g b) (L i a)) = len (ev h (L i a))) →
      ∀ b, ev (g b) (L i a) = ev h (L i a)) :
    (∃ b, ht (g b) < ht h) ∨ (∀ b, g b = h) := by
  by_cases q : ∃ i a b, len (ev (g b) (L i a)) < len (ev h (L i a))
  · obtain ⟨i,a,b,t⟩ := q
    refine Or.inl ⟨b,lt0 ?_⟩
    change ∑ j : I, ∑ c : A, len (ev (g b) (L j c)) < ∑ j : I, ∑ c : A, len (ev h (L j c))
    exact Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun c _ => hu j c b)
      ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun c _ => hu i c b) ⟨a,Finset.mem_univ _,t⟩⟩
  push Not at q
  exact Or.inr fun b => kext fun i a => he i a (fun u => (hu i a u).antisymm (q i a u)) b

lemma min_ht (g : K I A) : ht (1 : K I A) ≤ ht g := by
  have hu (i : I) (a : A) : len (L i a) ≤ len (ev g (L i a)) := by
    by_cases h : a = 1
    · simp [h]
    rw [len_L _ h]
    have : len (ev g (L i a)) ≠ 0 := by
      rw [Ne,len_zero,map_eq_one_iff _ (ev g).injective]
      exact Lne _ h
    omega
  by_cases k : ∃ i a, len (L i a) < len (ev g (L i a))
  · obtain ⟨i,a,t⟩ := k
    apply le_of_lt
    apply lt0
    change ∑ j : I, ∑ c : A, len (L j c) < ∑ j : I, ∑ c : A, len (ev g (L j c))
    exact Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun c _ => hu j c)
      ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun c _ => hu i c) ⟨a,Finset.mem_univ _,t⟩⟩
  push Not at k
  rw [shortId g k]

lemma htFin (h : K I A) : {g : K I A | ht g ≤ ht h}.Finite := by
  let S := {x : F I A | len x ≤ ofLex (ht h) 0}
  have : Finite S := finiteBall _
  let Z := {g : K I A // ht g ≤ ht h}
  have he (g : Z) (i : I) (a : A) : ev g.val (L i a) ∈ S := by
    have t : ofLex (ht g.val) 0 ≤ ofLex (ht h) 0 :=
      le_of_not_gt (fun he => (not_lt_of_ge g.property) (lt0 he))
    exact le_trans (Finset.single_le_sum (f := fun a => len (ev g.val (L i a)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
      (le_trans (Finset.single_le_sum (f := fun i => ∑ a : A, len (ev g.val (L i a)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) t)
  exact Finite.of_injective (fun (g : Z) i a => (⟨_,he g i a⟩ : S))
    (fun _ _ e => Subtype.ext (kext fun i a => congrArg Subtype.val (congrFun (congrFun e i) a)))

omit [Fintype A] in
lemma lenSum (x : F I A) : len x = ∑ i, count i x := by
  induction x using wind with
  | one => simp
  | step i a y ha hy ih =>
    simp only [len_cons ha hy,count_cons ha hy,Finset.sum_add_distrib,ih]
    simp

lemma scoreSum (g : K I A) : ht g = ∑ i, score g (count i) := by
  apply ofLex.injective
  funext n
  have aux (s : Finset I) :
      ofLex (∑ i ∈ s, score g (count i)) n = ∑ i ∈ s, ofLex (score g (count i)) n := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
      rfl
  rw [aux]
  cases n with
  | zero =>
    simp only [ht,score,ofLex_toLex,lenSum]
    rw [Finset.sum_comm (f := fun i j => ∑ a : A, count i (ev g (L j a)))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  | succ n => exact lenSum _

def Row (i : I) (g h : K I A) := ∀ x, count i (ev g x) = count i (ev h x)

lemma row_score {g h : K I A} (r : Row i g h) (v : K I A) :
    score (v*g) (count i) = score (v*h) (count i) := by
  apply ofLex.injective
  funext n
  cases n <;> simp [score,ev_mul,r _]

omit [Fintype A] in
lemma byRows {g h : K I A} (r : ∀ i, Row i g h) : g = h := by
  apply rigid
  intro x
  rw [lenSum,lenSum]
  exact (Finset.sum_congr rfl fun i _ => r i x).le

omit [Fintype I] [Fintype A] in
lemma otherRow {j i : I} (h : j ≠ i) (f : Color I A) : Row j (T i f) 1 := fun x => by
  simpa using other f h x none

omit [Fintype A] in
lemma oneRow {i : I} {f t : Color I A} (h : Row i (T i f) (T i t)) : T i f = T i t := by
  apply byRows
  intro j
  by_cases k : j = i
  · subst j; exact h
  exact fun x => (otherRow k f x).trans (otherRow k t x).symm
end Height

-- 同一族相容的部分共轭生成一个子群。其陪集中的任何有限元组都给出一个面。
section Frames
def Compat (i : I) (f : Color I A) (j : I) (t : Color I A) : Prop :=
  i ≠ j → ∀ r, r ≠ some i → r ≠ some j → f r = f (some j) ∨ t r = t (some i)
variable {f t : Color I A}

omit [CommGroup A] in
lemma Compat.symm (h : Compat i f j t) : Compat j t i f :=
  fun e r a b => (h e.symm r b a).symm

lemma twist_fixed (a : A) (h : f none = f (some j)) : twist i f (L j a) = L j a := by
  rw [twL]
  simp [gap,h]

lemma commute_part (ne : i ≠ j) (h : Compat i f j t) (hf : f none = f (some j)) :
    T i f * T j t = T j t * T i f := by
  apply kext
  intro k a
  rw [ev_mul,ev_mul,ev_T,ev_T,ev_T,ev_T]
  by_cases he : k = j
  · subst k; rw [twist_fixed _ hf,twSame,twist_fixed _ hf]
  by_cases he' : k = i
  · subst k
    rw [twSame,twL,map_mul,map_mul,map_inv,twist_fixed _ hf,twSame]
  rcases h ne (some k) (by simpa using he') (by simpa using he) with hh|hh
  · have h' := hf.trans hh.symm
    rw [twist_fixed _ h',twL,map_mul,map_mul,map_inv,twist_fixed _ hf,twist_fixed _ h']
  rw [twL,map_mul,map_mul,map_inv,twL,twL,map_mul,map_mul,map_inv,
    twist_fixed _ hf,twL]
  rw [show gap t none (some k) = gap t none (some i) by rw [gap,gap,hh]]
  group

lemma compatComm (h : Compat i f j t) : T i f * T j t = T j t * T i f := by
  by_cases e : i = j
  · subst j; rw [Tmul,Tmul,mul_comm f]
  rcases h e none (by simp) (by simp) with u|u
  · exact commute_part e h u
  exact (commute_part (Ne.symm e) h.symm u).symm

lemma const_of_one (h : T i f = 1) {r} (hr : r ≠ some i) : f none = f r := by
  cases r with
  | none => rfl
  | some j =>
    by_contra e
    let d := gap f none (some j)
    have hd' : d ≠ 1 := mt inv_mul_eq_one.mp e
    have ht : L i d * L j d = L j d * L i d := by
      have he := congrArg (fun g => ev g (L j d)) h
      change twist i f (L j d) = L j d at he
      rw [twL, mul_inv_eq_iff_eq_mul] at he
      exact he
    have k := congrArg hd ht
    rw [hd_cons hd' (by rw [hd_L _ hd']; exact hr),
      hd_cons hd' (by rw [hd_L _ hd']; exact hr.symm)] at k
    exact hr k.symm

lemma color_eq (h : T i f = T i t) {r s} (hr : r ≠ some i) (hs : s ≠ some i)
    (e : t r = t s) : f r = f s := by
  have he : T i (f*t⁻¹) = 1 := by rw [← Tmul,← Tinv,h,mul_inv_cancel]
  have u := (const_of_one he hr).symm.trans (const_of_one he hs)
  simp only [Pi.mul_apply,Pi.inv_apply,e,mul_left_inj] at u
  exact u

structure Frame (I A : Type) [CommGroup A] where
  B : I → Subgroup (Color I A)
  ok : ∀ {i f j t}, f ∈ B i → t ∈ B j → Compat i f j t

def cell (D : Frame I A) : Subgroup (K I A) :=
  Subgroup.closure {x | ∃ i f, f ∈ D.B i ∧ x = T i f}

lemma cell_mem (D : Frame I A) (h : f ∈ D.B i) : T i f ∈ cell D :=
  Subgroup.subset_closure ⟨i,f,h,rfl⟩

lemma extendFrame (C : I → Color I A → Prop)
    (h : ∀ i f j t, C i f → C j t → Compat i f j t) :
    ∃ D : Frame I A, ∀ i f, C i f → f ∈ D.B i := by
  let B : I → Subgroup (Color I A) := fun i =>
    { carrier := {f | ∀ r s, (∀ t, C i t → t r = t s) → f r = f s}
      one_mem' := fun _ _ _ => rfl
      mul_mem' := by
        intro f t p q r s e
        simp only [Pi.mul_apply, p r s e, q r s e]
      inv_mem' := by
        intro f p r s e
        simp only [Pi.inv_apply, p r s e] }
  refine ⟨⟨B, ?_⟩,fun i f hf r s k => k f hf⟩
  intro i f j t hf ht ne r hr hs
  by_cases k : ∀ u, C i u → u r = u (some j)
  · exact Or.inl (hf _ _ k)
  push Not at k
  obtain ⟨u,hu,hn⟩ := k
  exact Or.inr (ht _ _ fun v hv => (h i u j v hu hv ne r hr hs).resolve_left hn)

lemma frameRow (D : Frame I A) {g : K I A} (hg : g ∈ cell D) (j : I) :
    ∃ t ∈ D.B j, Row j g (T j t) := by
  have step (i) (f) (hf : f ∈ D.B i) (x : K I A)
      (hx : ∃ t ∈ D.B j, Row j x (T j t)) :
      ∃ t ∈ D.B j, Row j (T i f * x) (T j t) := by
    obtain ⟨t,ht,hr⟩ := hx
    by_cases e : j = i
    · subst i
      refine ⟨f*t,(D.B j).mul_mem hf ht,?_⟩
      rw [← Tmul]
      intro z
      rw [ev_mul,ev_mul]
      exact hr _
    refine ⟨t,ht,fun z => ?_⟩
    rw [ev_mul,hr,← ev_mul,compatComm (D.ok hf ht),ev_mul,otherRow e f,ev_one]
  unfold cell at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1,(D.B j).one_mem,by rw [Tone]; exact fun x => rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,f,hf,rfl⟩ := hx
    exact step i f hf y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,f,hf,rfl⟩ := hx
    rw [Tinv]
    exact step i _ ((D.B i).inv_mem hf) y ih

variable [Fintype I] [Fintype A]

omit [Fintype A] in
lemma cell_compat {D : Frame I A} (hf : T i f ∈ cell D) (ht : T j t ∈ cell D) :
    Compat i f j t := by
  obtain ⟨u,hu,eu⟩ := frameRow D hf i
  obtain ⟨v,hv,ev'⟩ := frameRow D ht j
  intro ne r hr hs
  exact (D.ok hu hv ne r hr hs).imp
    (color_eq (oneRow eu) hr (by simpa using ne.symm))
    (color_eq (oneRow ev') hs (by simpa using ne))

def Simplex (s : Set (K I A)) :=
  ∃ D : Frame I A, ∀ x ∈ s, ∀ y ∈ s, x⁻¹*y ∈ cell D

omit [Fintype I] [Fintype A] in
lemma down : Antitone (Simplex (I := I) (A := A)) := by
  rintro _ _ h ⟨D,hD⟩
  exact ⟨D, fun x hx y hy => hD x (h hx) y (h hy)⟩

omit [Fintype I] [Fintype A] in
lemma stable : Stable (Simplex (I := I) (A := A)) := by
  rintro g s ⟨D,h⟩
  refine ⟨D,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  simpa using h x hx y hy

omit [Fintype I] [Fintype A] in
lemma atVertex (v : K I A) (s : Set (K I A)) :
    Simplex (insert v s) ↔ ∃ D : Frame I A, ∀ x ∈ s, v⁻¹*x ∈ cell D := by
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨D,fun x hx => hD _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ hx)⟩
  rintro ⟨D,hD⟩
  have h (x) (hx : x ∈ insert v s) : v⁻¹*x ∈ cell D := by
    rcases hx with (rfl|h)
    · simp
    exact hD _ h
  refine ⟨D,fun x hx y hy => ?_⟩
  simpa using (cell D).mul_mem ((cell D).inv_mem (h x hx)) (h y hy)

omit [Fintype A] in
lemma attachMove {v : K I A} {s} (hs : Simplex (insert v s)) (i : I) (f : Color I A)
    (h : ∀ y ∈ s, ∃ j t, y = v*T j t ∧ Compat i f j t) :
    Simplex (insert v (insert (v*T i f) s)) := by
  obtain ⟨D,hD⟩ := (atVertex _ _).mp hs
  let C := fun j t => (j = i ∧ t = f) ∨ (T j t ∈ cell D ∧ Compat i f j t)
  obtain ⟨E,hE⟩ := extendFrame C (by
    rintro j u k w (⟨rfl,rfl⟩|⟨hu,h1⟩) (⟨rfl,rfl⟩|⟨hw,h2⟩)
    · exact fun he => (he rfl).elim
    · exact h2
    · exact h1.symm
    · exact cell_compat hu hw)
  apply (atVertex _ _).mpr
  refine ⟨E,?_⟩
  rintro y (rfl|hy)
  · rw [inv_mul_cancel_left]
    exact cell_mem _ (hE _ _ (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨j,t,rfl,ht⟩ := h y hy
  rw [inv_mul_cancel_left]
  exact cell_mem _ (hE _ _ (Or.inr ⟨by simpa using hD _ hy,ht⟩))

omit [Fintype I] [Fintype A] in
lemma singleS (v : K I A) : Simplex {v} := by
  obtain ⟨D,_⟩ := extendFrame (I := I) (A := A) (fun _ _ => False) (by tauto)
  refine ⟨D,?_⟩
  simp

lemma finiteS : {g : K I A | Simplex {1,g}}.Finite := by
  let Z := {g : K I A // Simplex {1,g}}
  have rows (g : Z) (i : I) : ∃ f, Row i g.val (T i f) := by
    obtain ⟨D,hD⟩ := (atVertex _ _).mp g.property
    obtain ⟨f,_,hf⟩ := frameRow D (g := g.val) (by simpa using hD _ (Set.mem_singleton _)) i
    exact ⟨f,hf⟩
  choose r hr using rows
  apply Finite.of_injective r
  intro g h e
  apply Subtype.ext
  apply byRows
  intro i x
  rw [hr g i x,hr h i x,e]

-- 不同指标的共轭只改变各自指标的音节数。总高度下降时至少有一项下降，
-- 该项由两个端点决定，在所有包含它们的陪集中都能使用。
lemma factorDown {v x : K I A} (hx : ht x < ht v)
    (h : Simplex {v,x}) :
    ∃ i f, ht (v*T i f) < ht v ∧ ∀ D : Frame I A, v⁻¹*x ∈ cell D → T i f ∈ cell D := by
  obtain ⟨D,hD⟩ := (atVertex _ _).mp h
  choose r hr he using frameRow D (hD x (Set.mem_singleton _))
  have h0 (i : I) : score x (count i) = score (v*T i (r i)) (count i) := by
    simpa using row_score (he i) v
  have h1 : ∃ i, score x (count i) < score v (count i) := by
    by_contra! k
    apply (not_le_of_gt hx)
    rw [scoreSum,scoreSum]
    exact Finset.sum_le_sum (fun i _ => le_of_not_gt (k i))
  obtain ⟨i,hi⟩ := h1
  refine ⟨i,r i,?_,?_⟩
  · rw [scoreSum,scoreSum]
    rw [h0 i] at hi
    apply Finset.sum_lt_sum _ ⟨i, Finset.mem_univ _,hi⟩
    intro j _
    by_cases e : j = i
    · subst j; exact hi.le
    exact le_of_eq (by simpa using row_score (otherRow e (r i)) v)
  · intro E hE
    obtain ⟨t,ht',he'⟩ := frameRow E hE i
    rw [oneRow (f := r i) (t := t) (fun z => (he i z).symm.trans (he' z))]
    exact cell_mem _ ht'
end Frames

-- 对分割的另一侧，将共轭参数改成在 m 处的值。安全性保证词长不会增加。
section Push
variable {m : I} {s : Option I → Prop} {g : K I A}
def binary (s : Option I → Prop) (d : A) : Color I A := fun r => if s r then d else 1
def trim (m : I) (s : Option I → Prop) (j : I) (f : Color I A) : Color I A :=
  fun r => if (s r ↔ s (some j)) then f r else f (some m)

lemma sameImproves {B : Type} (f : B → A) (t : A) (h : ∀ b, f b = t) : Improves f t :=
  ⟨fun b => (congrArg cost (h b)).le,fun _ => h⟩

lemma binImproves (hs : Safe g m s) (i : I) (c : A) (p : F I A) (a : A) (y : F I A)
    (h : Turn m (ev g (L i c)) p a y) :
    Improves (fun d : A => a * gap (binary s d) (hd p) (hd y))
      (a * gap 1 (hd p) (hd y)) := by
  by_cases e : s (hd p) ↔ s (hd y)
  · apply sameImproves
    intro b
    by_cases u : s (hd y) <;> simp [gap,binary,e,u]
  have ha : a ≠ 1 := by
    intro t
    have eq := h.2.2
    rw [t,map_one,one_mul] at eq
    exact e (by simpa only [eq] using hs i c p h.1 (by rw [eq]; exact h.2.1))
  have t : cost (a * gap 1 (hd p) (hd y)) = 1 := by simp [gap,cost,ha]
  constructor
  · intro d; rw [t]; unfold cost; split <;> decide
  intro k
  by_cases u : s (hd p)
  · have v : ¬s (hd y) := fun v => e (iff_of_true u v)
    specialize k a
    rw [t] at k
    simp [gap,binary,u,v,cost] at k
  · have v : s (hd y) := by tauto
    specialize k a⁻¹
    rw [t] at k
    simp [gap,binary,u,v,cost] at k

lemma trimImproves (hs : Safe g m s) (f : Color I A) (hj : j ≠ m)
    (i : I) (c : A) (p : F I A) (a : A) (y : F I A)
    (h : Turn j (ev g (L i c)) p a y) :
    Improves (fun _ : Unit => a * gap (trim m s j f) (hd p) (hd y))
      (a * gap f (hd p) (hd y)) := by
  have alt : gap (trim m s j f) (hd p) (hd y) = gap f (hd p) (hd y) ∨
      (a = 1 ∧ gap (trim m s j f) (hd p) (hd y) = 1) := by
    by_cases ha : a = 1
    · have e := h.2.2
      rw [ha,map_one,one_mul] at e
      have hh : hd p = some m ∨ hd y = some m ∨ (s (hd p) ↔ s (hd y)) := by
        by_cases u : hd p = some m
        · exact Or.inl u
        by_cases v : hd y = some m
        · exact Or.inr (Or.inl v)
        exact Or.inr (Or.inr (by simpa only [e] using hs i c p u (by rwa [e])))
      rcases hh with u|u|u <;> simp only [gap,trim,ha,true_and,u] <;> split_ifs <;> simp
    have h1 : trim m s j f (hd p) = f (hd p) := by
      unfold trim
      by_cases u : hd p = some m
      · simp [u]
      have eq : hd (p * ev g (L i c)) = some j := by rw [h.2.2,hd_cons ha h.2.1]
      exact if_pos (by simpa only [eq] using hs i c p u (by rw [eq]; simpa using hj))
    have h2 : trim m s j f (hd y) = f (hd y) := by
      unfold trim
      by_cases u : hd y = some m
      · simp [u]
      have h3 : hd (L j a⁻¹ * p) = some j := hd_cons (inv_ne_one.mpr ha) h.1
      have e : L j a⁻¹ * p * ev g (L i c) = y := by
        rw [mul_assoc,h.2.2,map_inv,inv_mul_cancel_left]
      have q := hs i c (L j a⁻¹ * p) (by rw [h3]; simpa using hj) (by rwa [e])
      rw [h3,e] at q
      exact if_pos q.symm
    exact Or.inl (by rw [gap,gap,h1,h2])
  rcases alt with u | ⟨u,v⟩
  · apply sameImproves
    exact fun _ => congrArg (a * ·) u
  simp [Improves,u,v,cost]
  exact Eq.symm

variable [Fintype I] [Fintype A]

lemma binDrop (hs : Safe g m s) (h0 : ¬s none) (hj : j ≠ m) (h : s (some j)) (d : A)
    (hd' : d ≠ 1) : ∃ b : A, ht (g*T m (binary s b)) < ht g := by
  have q (i : I) (a : A) := compareTw m (ev g (L i a)) (binary s) 1 (binImproves hs i a)
  simp only [twOne] at q
  rcases dropOrEq (fun b => g*T m (binary s b)) g
    (fun i a b => by rw [ev_mul,ev_T]; exact (q i a).1 b)
    (fun i a k b => by
      simp only [ev_mul,ev_T] at k ⊢
      exact (q i a).2 k b) with u|u
  · exact u
  have e := const_of_one (mul_left_cancel (show g*T m (binary s d) = g*1 by rw [u,mul_one]))
    (r := some j) (by simpa using hj)
  simp [binary,h0,h,Ne.symm hd'] at e

lemma trimDrop (hs : Safe g m s) (f : Color I A) (hj : j ≠ m)
    (h : ht (g*T j f) < ht g) : ht (g*T j (trim m s j f)) < ht g := by
  have q (i : I) (a : A) := compareTw j (ev g (L i a))
    (fun _ : Unit => trim m s j f) f (trimImproves hs f hj i a)
  rcases dropOrEq (fun _ : Unit => g*T j (trim m s j f)) (g*T j f)
    (fun i a b => by simp only [ev_mul,ev_T]; exact (q i a).1 b)
    (fun i a k b => by
      simp only [ev_mul,ev_T] at k ⊢
      exact (q i a).2 k b) with ⟨_,u⟩|u
  · exact lt_trans u h
  rwa [u ()]

end Push

def Fits (s : Option I → Prop) (m i : I) (f : Color I A) :=
  i ≠ m → ∀ r, r ≠ some i → f r ≠ f (some m) → (s r ↔ s (some i))
def supp (m i : I) (f : Color I A) :=
  {r : Option I | r ≠ some i ∧ f r ≠ f (some m)}

variable {s : Option I → Prop} {m : I} {f t : Color I A}
omit [CommGroup A] in
lemma fits_trim (s : Option I → Prop) (m i : I) (f : Color I A) :
    Fits s m i (trim m s i f) := by
  intro _ r _ h
  by_contra k
  simp [trim,k] at h

lemma fits_bin (d : A) (h : Fits s m i f) : Compat m (binary s d) i f := by
  intro e r _ hr
  by_cases k : f r = f (some m)
  · exact Or.inr k
  exact Or.inl (by simp [binary, h e.symm r hr k])

omit [CommGroup A] in
lemma trim_conflict (hi : i ≠ m) (h : Compat i f j t)
    (he : ¬Compat i (trim m s i f) j t) :
    ¬Fits s m j t ∧ supp m j t ⊂ supp m i f := by
  unfold Compat at he
  push Not at he
  obtain ⟨ne,r,hr,hr',hf,ht⟩ := he
  have eq := (h ne r hr hr').resolve_right ht
  have e : f (some j) ≠ f (some m) := by
    intro k
    apply hf
    simp [trim,eq,k]
  have hj : j ≠ m := by rintro rfl; exact e rfl
  have hmi : some m ≠ some i := by simpa using hi.symm
  have hmj : some m ≠ some j := by simpa using hj.symm
  have eq' := (h ne (some m) hmi hmj).resolve_left e.symm
  constructor
  · intro a
    have u := a hj r hr' (by rw [eq']; exact ht)
    apply hf
    simp [trim,eq,u]
  · constructor
    · rintro z ⟨hz,hz'⟩
      have hh : t z ≠ t (some i) := by rwa [← eq']
      have zz : z ≠ some i := by rintro rfl; exact hh rfl
      exact ⟨zz, by rw [(h ne z zz hz).resolve_right hh]; exact e⟩
    · intro k
      exact (k (show some j ∈ supp m i f from ⟨by simpa using ne.symm,e⟩)).1 rfl

section Descent
variable [Fintype I] [Fintype A] {g : K I A}

def face (g : K I A) : Fam (K I A) := fun u => Simplex (insert g u)
def lower (g : K I A) := {x : K I A | ht x < ht g}
def moves (g : K I A) := {x ∈ lower g | ∃ i f, x = g*T i f}
def good (g : K I A) (m : I) (s : Option I → Prop) :=
  {x ∈ lower g | ∃ i f, x = g*T i f ∧ Fits s m i f}

omit [Fintype I] [Fintype A] in
lemma face_down (g : K I A) : Antitone (face g) :=
  fun _ _ h => down (Set.insert_subset_insert h)
lemma lowerFin (g : K I A) : (lower g).Finite :=
  (htFin g).subset (fun x h => (show ht x < ht g from h).le)

lemma good_exact (g : K I A) (m : I) (s : Option I → Prop) (d : A)
    (hd : ht (g*T m (binary s d)) < ht g) :
    Exact (sub (face g) (good g m s)) := by
  apply cone (g*T m (binary s d))
  intro u hu
  refine ⟨Set.insert_subset ⟨hd,m,binary s d,rfl,fun h => (h rfl).elim⟩ hu.1,
    attachMove hu.2 m (binary s d) ?_⟩
  intro y hy
  obtain ⟨i,t,he,ht⟩ := (hu.1 hy).2
  exact ⟨i,t,he,fits_bin _ ht⟩

-- 优先处理支撑最小的不相容移动，trim_conflict 保证修剪不会引入新的冲突。
lemma moves_exact (hs : Safe g m s) (d : A) (hd : ht (g*T m (binary s d)) < ht g) :
    Exact (sub (face g) (moves g)) := by
  have hsub : good g m s ⊆ moves g := by
    rintro _ ⟨h,i,t,rfl,_⟩
    exact ⟨h,i,t,rfl⟩
  refine collapse (face_down _) ((lowerFin g).subset (fun _ h => h.1)) hsub
    (good_exact g m s d hd) ?_
  intro S hb hS
  let U : Set (I × Color I A) := {p | g*T p.1 p.2 ∈ S \ good g m s}
  have hn : U.Nonempty := by
    obtain ⟨x,hx,h⟩ := Set.not_subset.mp hb.2
    obtain ⟨i,t,rfl⟩ := (hS hx).2
    exact ⟨(i,t),hx,h⟩
  obtain ⟨⟨i,f⟩,hx,hmin⟩ := Set.exists_min_image U (fun p => (supp m p.1 p.2).ncard)
    (Set.toFinite U) hn
  change g*T i f ∈ S \ good g m s at hx
  have hl := (hS hx.1).1
  have hi : i ≠ m := fun h => hx.2 ⟨hl,i,f,rfl,fun ne => (ne h).elim⟩
  have hy : g*T i (trim m s i f) ∈ good g m s :=
    ⟨trimDrop hs f hi hl,i,_,rfl,fits_trim _ _ _ _⟩
  refine ⟨_,hx,_,⟨hb.1 hy,fun he => hx.2 ((show g*T i (trim m s i f) = g*T i f from he) ▸ hy)⟩,?_⟩
  intro u hu hxu ha
  obtain ⟨D,hD⟩ := (atVertex _ _).mp ha
  have hf : T i f ∈ cell D := by simpa using hD _ hxu
  apply attachMove ha
  intro z hz
  have ht (j) (t : Color I A) (e : z = g*T j t) : Compat i f j t := by
    apply cell_compat hf
    simpa [e] using hD z hz
  by_cases he : z ∈ good g m s
  · obtain ⟨j,t,e,ok⟩ := he.2
    exact ⟨j,t,e,by
      by_contra k
      exact (trim_conflict hi (ht j t e) k).1 ok⟩
  obtain ⟨j,t,e⟩ := (hS (hu hz)).2
  refine ⟨j,t,e,?_⟩
  by_contra k
  have hlt := Set.ncard_lt_ncard (trim_conflict hi (ht j t e) k).2 (Set.toFinite _)
  exact (not_le_of_gt hlt) (hmin (j,t) (show g*T j t ∈ S \ good g m s by rw [← e]; exact ⟨hu hz,he⟩))

lemma link_exact (g : K I A) (hg : g ≠ 1) :
    Exact (sub (face g) (lower g)) := by
  obtain ⟨m,s,hs,h0,j,hj,h⟩ := cut g hg
  obtain ⟨a,ha⟩ : ∃ a : A, a ≠ 1 := by
    by_contra! k
    exact hg (kext (fun i a => by rw [k a]; simp))
  obtain ⟨d,hd⟩ := binDrop hs h0 hj h a ha
  refine collapse (face_down _) (lowerFin _) (fun _ h => h.1) (moves_exact hs d hd) ?_
  intro S hb hS
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hb.2
  have step (y : K I A) (hy : y ∈ moves g) : y ∈ S \ {x} :=
    ⟨hb.1 hy, fun he => hn ((show y = x from he) ▸ hy)⟩
  by_cases h : Simplex {g,x}
  · obtain ⟨i,f,hf,hmem⟩ := factorDown (show ht x < ht g from hS hx) h
    refine ⟨x,⟨hx,hn⟩,_,step _ ⟨hf,i,f,rfl⟩,?_⟩
    intro u _ hxu hu
    obtain ⟨D,hD⟩ := (atVertex _ _).mp hu
    apply (atVertex _ _).mpr
    refine ⟨D,?_⟩
    rintro y (rfl|hy)
    · rw [inv_mul_cancel_left]
      exact hmem D (hD _ hxu)
    exact hD _ hy
  refine ⟨x,⟨hx,hn⟩,_,step _ ⟨hd,m,binary s d,rfl⟩,?_⟩
  intro u _ hxu hu
  exact (h (down (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hxu)) hu)).elim

lemma finite_torelli (I A : Type) [CommGroup A] [Fintype I] [Fintype A] (n : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ (K I A) ℤ) n) :=
  finHom down stable (singleS _) (local_exact down ht ht_inj htFin 1 min_ht
    (singleS _) link_exact) finiteS n
end Descent
end Words
end Torelli

theorem OMA.solution : type_of% @OMA.S_mo_253036.main := by
  intro n k hk d
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact Torelli.finite_torelli (Fin n) (Multiplicative (ZMod k)) d

