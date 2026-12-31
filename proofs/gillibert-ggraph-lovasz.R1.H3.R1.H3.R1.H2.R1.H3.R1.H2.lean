import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
namespace Gillibert.Third
open scoped Classical
noncomputable section

abbrev Color := Fin 3
variable {A : Type} [AddCommGroup A] (d : Color → A)

def total := d 0 + d 1 + d 2
def cost (l : List Color) : A := (l.map d).sum

structure Good (l : List Color) : Prop where
  start : l.head? = some 2
  stop : l.getLast? = some 2
  next : l.IsChain (· ≠ ·)

def Spell (m : ℕ) (u : A) :=
  ∃ l : List Color, Good l ∧ l.length + 1 = m ∧ cost d l = u

theorem extend {m : ℕ} {u : A} (h : Spell d m u) :
    Spell d (m+3) (u + total d) := by
  obtain ⟨l,g,e,rfl⟩ := h
  refine ⟨l ++ [0,1,2], ⟨?_,?_,?_⟩, ?_, ?_⟩
  · rw [List.head?_append,g.start]; rfl
  · rw [List.getLast?_append]; rfl
  · apply g.next.append (by decide)
    simp [g.stop]
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp [cost,total,add_assoc]

theorem two (k : ℕ) : Spell d (3*k+2) (k • total d + d 2) := by
  induction k with
  | zero =>
    exact ⟨[2],⟨rfl,rfl,by decide⟩,rfl,by simp [cost]⟩
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [succ_nsmul]; abel

theorem one (k : ℕ) : Spell d (3*(k+2)+1) ((k+2) • total d) := by
  induction k with
  | zero =>
    refine ⟨[2,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
    simp [cost,two_nsmul,total]
    abel
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [show k.succ+2=k+2+1 by omega,succ_nsmul]

def rules (m : ℕ) := m % 3 = 2 ∨ (m % 3 = 1 ∧ 7 ≤ m)

theorem spelling {m : ℕ} (possible : rules m) (zero : m • total d = 0) :
    ∃ (l : List Color), Good l ∧ l.length+1 = m ∧
      (3 • (cost d l + d 0) = d 2 + d 0 - 2 • d 1 ∨
       3 • (cost d l + d 0) = 2 • d 0 - d 1 - d 2) := by
  rcases possible with h | h
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*k+2 := ⟨m/3,by omega⟩
    obtain ⟨l,g,e,r⟩ := two d k
    refine ⟨l,g,e,.inl ?_⟩
    rw [add_smul,mul_smul] at zero
    rw [r,smul_add,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*(k+2)+1 := ⟨m/3-2,by omega⟩
    obtain ⟨l,g,e,r⟩ := one d k
    refine ⟨l,g,e,.inr ?_⟩
    rw [add_smul,mul_smul,one_smul] at zero
    rw [r,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel

end
end Gillibert.Third
end

section
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

structure Rotates : Prop where
  spans : ∀ H : AddSubgroup A, (∀ i, d i ∈ H) → H = ⊤
  turn : ∃ f : A →+ A, f (d 0) = d 1 ∧ f (d 1) = d 2 ∧ f (d 2) = d 0

def base : AddSubgroup A := AddSubgroup.closure {d 0 - d 1, d 1 - d 2}
def layer := QuotientAddGroup.mk' (base d)
def width := addOrderOf (layer d (d 0))

theorem kill (x : A) : layer d x = 0 ↔ x ∈ base d :=
  QuotientAddGroup.eq_zero_iff _

theorem equal (i : Color) : layer d (d i) = layer d (d 0) := by
  have f : layer d (d 0) = layer d (d 1) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  have g : layer d (d 1) = layer d (d 2) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  fin_cases i
  · rfl
  · exact f.symm
  · exact (f.trans g).symm

theorem period_sum (h : Rotates d) : width d • total d = 0 := by
  obtain ⟨f,r,s,t⟩ := h.turn
  let g : A →+ A := AddMonoidHom.id A + f + f.comp f
  have g0 : g (d 0) = total d := by simp [g,r,s,total]
  have sub : base d ≤ g.ker := by
    rw [base,AddSubgroup.closure_le]
    intro x hx
    change x ∈ g.ker
    rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl <;>
      rw [AddMonoidHom.mem_ker,map_sub] <;> simp [g,r,s,t] <;> abel
  have mem : width d • d 0 ∈ base d := by
    rw [← kill,map_nsmul,width,addOrderOf_nsmul_eq_zero]
  rw [← g0,← map_nsmul]
  exact sub mem

theorem residue_cost (l : List Color) :
    layer d (cost d l) = l.length • layer d (d 0) := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    rw [show cost d (i::l) = d i + cost d l by simp [cost],
      map_add,equal d i,ih,List.length_cons,succ_nsmul,add_comm]

def Moves (u v x y : A) : Prop := y = x + u ∨ y = x + v

theorem march [Finite A] (N : AddSubgroup A) (u v : A) (hu : u ∈ N) (hv : v ∈ N)
    (gen : ∀ H : AddSubgroup A, u ∈ H → v ∈ H → N ≤ H) :
    ∃ r : List A, r.Nodup ∧ r.IsChain (Moves u v) ∧ ∀ x, x ∈ r ↔ x ∈ N := by
  let K := AddSubgroup.toSubgroup N
  let C := ({Multiplicative.ofAdd u, Multiplicative.ofAdd v} : Set (Multiplicative A))
  have sub : C ⊆ K := by
    rintro x (rfl|rfl)
    · exact hu
    · exact hv
  obtain ⟨l,nd,ch,h⟩ := Core.lists_of_chain K C sub (by
    intro L lt
    have le : ∃ c ∈ C, c ∉ L := by
      by_contra! e
      exact lt.not_ge (show N ≤ AddSubgroup.toSubgroup.symm L from
        gen _ (e (Multiplicative.ofAdd u) (by simp [C])) (e (Multiplicative.ofAdd v) (by simp [C])))
    obtain ⟨c,hc,cn⟩ := le
    exact ⟨c,hc,cn,Subgroup.mem_normalizer_iff.mpr (fun z => by
      rw [mul_comm c z,mul_inv_cancel_right])⟩)
  refine ⟨l.map Multiplicative.toAdd,nd.map Multiplicative.toAdd.injective,?_,?_⟩
  · rw [List.isChain_map]
    apply ch.imp
    rintro x y ⟨c,hc,rfl⟩
    rcases (show c = Multiplicative.ofAdd u ∨ c = Multiplicative.ofAdd v by simpa [C] using hc)
      with rfl | rfl
    · exact .inl (add_comm _ _)
    · exact .inr (add_comm _ _)
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (h z).mp hz
    · intro hx
      exact ⟨Multiplicative.ofAdd x,(h _).mpr hx,rfl⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def offsets : List Color → List A
  | [] => [0]
  | i::l => 0 :: (offsets l).map (d i + ·)

theorem progression (l : List Color) :
    (offsets d l).map (layer d) =
      (List.range (l.length+1)).map fun i : ℕ => i • layer d (d 0) := by
  induction l with
  | nil => simp [offsets]
  | cons i l ih =>
    rw [offsets,List.map_cons,List.map_map,map_zero,List.length_cons,
      List.range_succ_eq_map,List.map_cons,List.map_map,zero_smul]
    have e : layer d ∘ (d i + ·) = (layer d (d 0) + ·) ∘ layer d := by
      ext x
      simp only [Function.comp_apply,map_add,equal d i]
    rw [e,← List.map_map,ih,List.map_map]
    congr 2
    ext x
    simp [succ_nsmul,add_comm]

theorem fresh (l : List Color) (len : l.length+1 = width d) :
    ((offsets d l).map (layer d)).Nodup := by
  rw [progression,len]
  apply List.nodup_range.map_on
  intro i hi j hj eq
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  unfold width at a b
  simpa only [nsmul_inj_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using eq

theorem reach [Finite A] (h : Rotates d) (x : A) :
    ∃ k : ℕ, k < width d ∧ k • layer d (d 0) = layer d x := by
  let L := (AddSubgroup.zmultiples (layer d (d 0))).comap (layer d)
  have gen : L = ⊤ := by
    apply h.spans
    intro i
    change layer d (d i) ∈ AddSubgroup.zmultiples (layer d (d 0))
    rw [equal d i]
    exact AddSubgroup.mem_zmultiples _
  have hx : x ∈ L := by rw [gen]; trivial
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (show layer d x ∈ AddSubgroup.zmultiples (layer d (d 0)) from hx)
  have pos : 0 < (width d : ℤ) := by exact_mod_cast addOrderOf_pos (layer d (d 0))
  have low := Int.emod_nonneg i (ne_of_gt pos)
  have high := Int.emod_lt_of_pos i pos
  refine ⟨(i % width d).toNat,by omega,?_⟩
  rw [← hi,← natCast_zsmul,Int.toNat_of_nonneg low]
  have e : (width d : ℤ) • layer d (d 0) = 0 := by
    rw [natCast_zsmul,width,addOrderOf_nsmul_eq_zero]
  symm
  calc
    i • layer d (d 0) =
      (i % width d + (width d : ℤ) * (i / width d)) • layer d (d 0) := by
        rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]

theorem cover [Finite A] (h : Rotates d) (l : List Color) (len : l.length+1 = width d)
    (x : A) : ∃ t ∈ offsets d l, x - t ∈ base d := by
  obtain ⟨k,hk,e⟩ := reach d h x
  have hx : layer d x ∈ (offsets d l).map (layer d) := by
    rw [progression,len]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,e⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
  exact ⟨t,ht,by rw [← kill,map_sub,et,sub_self]⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem gains {z : A} (triple :
    3 • (z + d 0) = d 2 + d 0 - 2 • d 1 ∨
    3 • (z + d 0) = 2 • d 0 - d 1 - d 2)
    (H : AddSubgroup A) (a : z + d 0 ∈ H) (b : z + d 1 ∈ H) :
    base d ≤ H := by
  have diff : d 0 - d 1 ∈ H := by simpa using H.sub_mem a b
  have m := H.nsmul_mem a 3
  have e : d 1 - d 2 ∈ H := by
    rcases triple with t | t
    · convert H.sub_mem diff m using 1
      rw [t]; abel
    · convert H.sub_mem m (H.nsmul_mem diff 2) using 1
      rw [t]; abel
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact diff
  · exact e

def Guide (l : List Color) (r : List A) : Prop :=
  r.Nodup ∧ r.IsChain (Moves (cost d l + d 0) (cost d l + d 1)) ∧ ∀ x, x ∈ r ↔ x ∈ base d

theorem guides [Finite A] (h : Rotates d) (possible : rules (width d)) :
    ∃ (l : List Color) (r : List A), Good l ∧ l.length+1 = width d ∧ Guide d l r := by
  obtain ⟨l,g,e,t⟩ := spelling d possible (period_sum d h)
  have inBase (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,nd,ch,span⟩ := march (base d) _ _ (inBase 0) (inBase 1) (gains d t)
  exact ⟨l,r,g,e,nd,ch,span⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def Link (a b : Color × A) : Prop := a.1 ≠ b.1 ∧ b.2 = a.2 + d b.1

def part : List Color → Color → A → List (Color × A)
  | [], i, x => [(i,x)]
  | j::l, i, x => (i,x) :: part l j (x+d j)

theorem part_first (l : List Color) (i : Color) (x : A) :
    (part d l i x).head? = some (i,x) := by cases l <;> rfl

theorem part_last (l : List Color) (i : Color) (x : A) :
    (part d l i x).getLast? = some ((i::l).getLast (by simp), x + cost d l) := by
  induction l generalizing i x with
  | nil => simp [part,cost]
  | cons j l ih =>
    rw [part,List.getLast?_cons,ih]
    simp [cost,add_assoc]

theorem part_values (l : List Color) (i : Color) (x : A) :
    (part d l i x).map Prod.snd = (offsets d l).map (x + ·) := by
  induction l generalizing i x with
  | nil => simp [part,offsets]
  | cons j l ih =>
    simp [part,offsets,ih,Function.comp_def,add_assoc]

theorem part_chain (l : List Color) (i : Color) (x : A)
    (ch : (i::l).IsChain (· ≠ ·)) : (part d l i x).IsChain (Link d) := by
  induction l generalizing i x with
  | nil => simp [part]
  | cons j l ih =>
    rw [part]
    apply List.isChain_cons.mpr
    refine ⟨?_,ih _ _ ch.of_cons⟩
    intro w hw
    rw [part_first,Option.mem_def,Option.some.injEq] at hw
    subst w
    exact ⟨ch.rel,rfl⟩

theorem Good.prepend {l : List Color} (g : Good l) {i : Color} (n : i ≠ 2) :
    (i::l).IsChain (· ≠ ·) := by
  apply List.isChain_cons.mpr
  simpa [g.start] using And.intro n g.next

theorem stop {l : List Color} (g : Good l) (i : Color) (x : A) :
    (part d l i x).getLast? = some (2, x + cost d l) := by
  rw [part_last]
  suffices (i::l).getLast (by simp) = 2 by simp [this]
  apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast]
  simp [List.getLast?_cons,g.stop]

def values (l : List Color) (r : List A) : List A :=
  r.flatMap fun x => (offsets d l).map (x+·)

theorem visit {l : List Color} (g : Good l)
    (x : A) (r : List A) (ch : (x::r).IsChain (Moves (cost d l + d 0) (cost d l + d 1)))
    (i : Color) (start : i ≠ 2) :
    ∃ w : List (Color × A), w.head? = some (i,x) ∧
      w.IsChain (Link d) ∧ w.map Prod.snd = values d l (x::r) := by
  induction r generalizing i x with
  | nil =>
    exact ⟨part d l i x,part_first _ _ _ _,part_chain _ _ _ _ (g.prepend start),
      by simp [values,part_values]⟩
  | cons y r ih =>
    obtain ⟨j,n,e⟩ : ∃ j : Color, j ≠ 2 ∧ y = x + (cost d l + d j) := by
      rcases (show Moves _ _ _ _ from ch.rel) with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
    obtain ⟨z,head,tail,eq⟩ := ih _ ch.of_cons j n
    refine ⟨part d l i x ++ z,?_,?_,?_⟩
    · rw [List.head?_append,part_first]; rfl
    · apply (part_chain d _ _ _ (g.prepend start)).append tail
      intro a ha b hb
      rw [stop _ g,Option.mem_def,Option.some.injEq] at ha
      rw [head,Option.mem_def,Option.some.injEq] at hb
      subst a b
      exact ⟨Ne.symm n,e.trans (add_assoc _ _ _).symm⟩
    · rw [List.map_append,part_values,eq]
      rfl

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem no_repeat {l : List Color} {r : List A} (len : l.length+1 = width d)
    (m : Guide d l r) : (values d l r).Nodup := by
  obtain ⟨nd,_,mem⟩ := m
  have n := fresh d l len
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (List.Nodup.of_map _ n).map (fun _ _ h => add_left_cancel h),?_⟩
  apply nd.imp_of_mem
  intro x y hx hy ne
  apply List.disjoint_left.mpr
  intro z a b
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp b
  have t := congrArg (layer d) eq
  have kx := (kill d x).mpr ((mem x).mp hx)
  have ky := (kill d y).mpr ((mem y).mp hy)
  simp only [map_add,kx,ky,zero_add] at t
  have e := List.inj_on_of_nodup_map n hv hu t
  subst v
  exact ne (add_right_cancel eq.symm)

def Trace : Prop :=
  ∃ w : List (Color × A), w.IsChain (Link d) ∧ (w.map Prod.snd).Nodup ∧
    ∀ x : A, x ∈ w.map Prod.snd

theorem following [Finite A] (h : Rotates d) {l : List Color} {r : List A} (g : Good l)
    (len : l.length+1 = width d) (m : Guide d l r) : Trace d := by
  have n := no_repeat d len m
  obtain ⟨_,ch,mem⟩ := m
  cases r with
  | nil => exact (List.not_mem_nil ((mem 0).mpr (base d).zero_mem)).elim
  | cons u r =>
    obtain ⟨w,_,step,eq⟩ := visit d g u r ch 0 (by decide)
    refine ⟨w,step,eq.symm ▸ n,?_⟩
    intro x
    obtain ⟨t,ht,inside⟩ := cover d h l len x
    rw [eq,values,List.mem_flatMap]
    exact ⟨x-t,(mem _).mpr inside,List.mem_map.mpr ⟨t,ht,sub_add_cancel _ _⟩⟩

theorem order [Finite A] (h : Rotates d) (possible : rules (width d)) : Trace d := by
  obtain ⟨_,_,g,len,m⟩ := guides d h possible
  exact following d h g len m


end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem signs (k : ℕ) :
    Spell d (3*(k+3)) ((k+3) • total d + (d 0 - d 2) - d 0) ∧
    Spell d (3*(k+3)) ((k+3) • total d - (d 0 - d 2) - d 0) := by
  induction k with
  | zero =>
    constructor
    · refine ⟨[2,0,1,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
    · refine ⟨[2,1,2,1,2,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
  | succ k h =>
    constructor
    · convert extend d h.1 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel
    · convert extend d h.2 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel

theorem basis (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : d 0 - d 2 ∈ H) :
    base d ≤ H := by
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact f
  · exact (show d 1 - d 2 ∈ H by
      convert H.sub_mem g f using 1; abel)

def small : AddSubgroup A := AddSubgroup.closure {d 0 - d 1,3 • (d 0 - d 2)}

theorem small_le (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : 3 • (d 0 - d 2) ∈ H) :
    small d ≤ H := by
  rw [small,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=3 • (d 0 - d 2) by simpa using hx) with rfl|rfl
  · exact f
  · exact g

theorem residues {t : A} (h : t ∈ base d) :
    t ∈ small d ∨ t - (d 0 - d 2) ∈ small d ∨ t + (d 0 - d 2) ∈ small d := by
  let e := d 0 - d 2
  let M := small d
  have g : 3 • e ∈ M := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let H : AddSubgroup A := {
    carrier := {x | x ∈ M ∨ x-e ∈ M ∨ x+e ∈ M}
    zero_mem' := .inl M.zero_mem
    neg_mem' := by
      rintro x (a|a|a)
      · exact .inl (M.neg_mem a)
      · right; right
        convert M.neg_mem a using 1; abel
      · right; left
        convert M.neg_mem a using 1; abel
    add_mem' := by
      rintro x y (a|a|a) (b|b|b)
      · exact .inl (M.add_mem a b)
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem (M.add_mem a b) g using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.sub_mem (M.add_mem a b) g using 1; abel }
  have le : base d ≤ H :=
    basis d H (.inl (AddSubgroup.subset_closure (Set.mem_insert _ _)))
      (.inr (.inl (show e - e ∈ M by rw [sub_self]; exact M.zero_mem)))
  exact le h

def Able (u : A) := ∀ H : AddSubgroup A, u ∈ H → d 0 - d 1 ∈ H → base d ≤ H

theorem viable {t : A} (h : t ∈ base d) (low : 3 • t = 0) :
    Able d (t + (d 0 - d 2)) ∨ Able d (t - (d 0 - d 2)) := by
  let e := d 0 - d 2
  rcases residues d h with z|z|z
  · left
    intro H a f
    have le : small d ≤ H := small_le d H f (by simpa [smul_add,low] using H.nsmul_mem a 3)
    refine basis d H f ?_
    convert H.sub_mem a (le z) using 1; abel
  · left
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_add,low,e] using H.nsmul_mem a 3
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem a (le z)) using 1
    unfold e; abel
  · right
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_sub,low,e] using H.neg_mem (H.nsmul_mem a 3)
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem (le z) a) using 1
    unfold e; abel

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem at_base (k : ℕ) (e : width d = 3*k) : k • total d ∈ base d := by
  rw [← kill,map_nsmul,total,map_add,map_add,equal d 1,equal d 2]
  have z : (3*k) • layer d (d 0) = 0 := by
    rw [← e,width,addOrderOf_nsmul_eq_zero]
  rw [Nat.mul_comm,mul_smul] at z
  convert z using 1
  abel

theorem from_able [Finite A] (h : Rotates d) {u : A}
    (p : Spell d (width d) (u-d 0)) (gen : Able d u) : Trace d := by
  obtain ⟨l,g,e,price⟩ := p
  have inside (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,n,c,m⟩ := march (base d) _ _ (inside 0) (inside 1) (by
    intro H a b
    apply gen
    · simpa only [price,sub_add_cancel] using a
    · simpa using H.sub_mem a b)
  exact following d h g e (r := r) ⟨n,c,m⟩

theorem long_threes [Finite A] (h : Rotates d) (k : ℕ) (e : width d = 3*(k+3)) :
    Trace d := by
  have t := period_sum d h
  rw [e,mul_smul] at t
  obtain ⟨p,q⟩ := signs d k
  rw [← e] at p q
  exact (viable d (at_base d _ e) t).elim (from_able d h p) (from_able d h q)

theorem trace [Finite A] (h : Rotates d) (ok : width d = 2 ∨ width d = 5 ∨ 7 ≤ width d) :
    Trace d := by
  by_cases r : rules (width d)
  · exact order d h r
  unfold rules at r
  exact long_threes d h (width d / 3 - 3) (by omega)


end
end Gillibert.Third
end

section
/-!
Run around a doubled cyclic coset in either direction. Starting at
L z, one exits at R z or R (x⁻¹ z). These are the two incident edges
one may omit from the cycle.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G]

def fiber (x z : G) : Cycles x := Quotient.mk _ z

theorem fiber_eq (x z t : G) :
    fiber x z = fiber x t ↔ t*z⁻¹ ∈ Subgroup.zpowers x := by
  rw [fiber,fiber,Quotient.eq,QuotientGroup.rightRel_apply]

theorem fiber_move {x g h : G} (t : G) (eq : fiber x g = fiber x h) :
    fiber x (g*t) = fiber x (h*t) := by
  rw [fiber_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (fiber_eq _ _ _).mp eq

theorem fiber_cancel {x g h t : G} (eq : fiber x (g*t) = fiber x (h*t)) :
    fiber x g = fiber x h := by
  simpa only [mul_inv_cancel_right] using fiber_move t⁻¹ eq

theorem fiber_step (x z : G) : fiber x (x*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem fiber_power (x z : G) (i : ℕ) : fiber x (x^i*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) i

def Segment (Γ : SimpleGraph V) (x y : V) (P : V → Prop) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ l.head? = some x ∧ l.getLast? = some y ∧
    ∀ v, v ∈ l ↔ P v

private theorem indices_segment (a b : ℕ → V) (n : ℕ) (pos : 0 < n)
    (pairs : ∀ i, i < n → Γ.Adj (a i) (b i))
    (steps : ∀ i, i+1 < n → Γ.Adj (b i) (a (i+1)))
    (ha : Function.Injective (fun i : Fin n => a i))
    (hb : Function.Injective (fun i : Fin n => b i))
    (disj : ∀ i j, a i ≠ b j) :
    Segment Γ (a 0) (b (n-1)) (fun v => ∃ i : Fin n, v = a i ∨ v = b i) := by
  let f := fun i : ℕ => [a i, b i]
  let l := (List.range n).flatMap f
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [f, disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ha' : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (ha (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have hb' : b i ≠ b j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (hb (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    apply List.disjoint_left.mpr
    intro x hx
    change x ∈ [a i,b i] at hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      simp [f, ha', disj]
    · have he := List.mem_singleton.mp hx
      subst x
      simp [f, hb', (disj j i).symm]
  · have aux (w : List ℕ) (inside : ∀ i ∈ w, i < n)
        (ch : w.IsChain (fun i j => Γ.Adj (b i) (a j))) :
        (w.flatMap f).IsChain Γ.Adj := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.flatMap_cons]
        change (a i :: b i :: w.flatMap f).IsChain Γ.Adj
        refine List.isChain_cons_cons.mpr ⟨pairs i (inside i (by simp)),?_⟩
        cases w with
        | nil => simp
        | cons j w =>
          exact List.isChain_cons_cons.mpr ⟨ch.rel,
            ih (fun t ht => inside _ (List.mem_cons_of_mem _ ht)) ch.of_cons⟩
    exact aux _ (fun _ => List.mem_range.mp)
      ((List.isChain_range _ n).mpr fun i hi => steps i (by omega))
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ_eq_map]
    rfl
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    rfl
  · intro v
    constructor
    · intro h
      obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp h
      exact ⟨⟨i,List.mem_range.mp hi⟩,by simpa [f] using t⟩
    · rintro ⟨i,h⟩
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [f] using h⟩

def FiberPair (L R : G → V) (x z : G) (v : V) : Prop :=
  ∃ t, fiber x t = fiber x z ∧ (v = L t ∨ v = R t)

variable [Finite G] {K : Subgroup G} {x z : G}

theorem fiber_surj (x z t : G) (e : fiber x t = fiber x z) :
    ∃ i : Fin (orderOf x), x^i.val*z = t := by
  have m := (fiber_eq _ _ _).mp e.symm
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr m)
  exact ⟨⟨j % orderOf x,Nat.mod_lt _ (orderOf_pos _)⟩,by
    simp only [pow_mod_orderOf x j,hj,inv_mul_cancel_right]⟩

omit [Finite G] in
theorem fiber_inside (hx : x ∈ K) (hz : z ∈ K) {t : G} (e : fiber x t = fiber x z) :
    t ∈ K := by
  have m : t*z⁻¹ ∈ K := Subgroup.zpowers_le.mpr hx ((fiber_eq _ _ _).mp e.symm)
  simpa only [inv_mul_cancel_right] using K.mul_mem m hz

theorem fiber_segment {L R : G → V} (left : Set.InjOn L K) (right : Set.InjOn R K)
    (disj : ∀ u v, L u ≠ R v) (hx : x ∈ K) (hz : z ∈ K)
    (d : G) (hd : d ∈ Subgroup.zpowers x)
    (pairs : ∀ u ∈ K, Γ.Adj (L u) (R (d*u)))
    (steps : ∀ u ∈ K, Γ.Adj (R (d*u)) (L (x*u))) :
    Segment Γ (L z) (R (d*(x⁻¹*z))) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem hx _) hz
  have din : d ∈ K := Subgroup.zpowers_le.mpr hx hd
  have inj : Function.Injective (fun i : Fin (orderOf x) => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have ln : Function.Injective (fun i : Fin (orderOf x) => L (a i)) :=
    fun i j e => inj (left (inside _) (inside _) e)
  have rn : Function.Injective (fun i : Fin (orderOf x) => R (d*a i)) :=
    fun i j e => inj (mul_left_cancel (right (K.mul_mem din (inside _)) (K.mul_mem din (inside _)) e))
  have st (i : ℕ) (_ : i+1 < orderOf x) : Γ.Adj (R (d*a i)) (L (a (i+1))) := by
    simpa only [a,pow_succ',mul_assoc] using steps _ (inside i)
  have eq : x^(orderOf x-1) = x⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]
  have sg := indices_segment (fun i => L (a i)) (fun i => R (d*a i)) _ (orderOf_pos x)
    (fun i _ => pairs _ (inside i)) st ln rn (fun _ _ => disj _ _)
  have az : a 0 = z := by simp [a]
  have ae : a (orderOf x - 1) = x⁻¹*z := by unfold a; rw [eq]
  rw [az,ae] at sg
  obtain ⟨l,nd,ch,h,t,m⟩ := sg
  refine ⟨l,nd,ch,h,t,fun v => (m v).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,e|e⟩
    · exact ⟨a i,fiber_power _ _ _,.inl e⟩
    · have e' : fiber x (a i) = fiber x (d*a i) := by
        rw [fiber_eq,mul_inv_cancel_right];exact hd
      exact ⟨d*a i,e'.symm.trans (fiber_power _ _ _),.inr e⟩
  · rintro ⟨u,eu,e|e⟩
    · obtain ⟨i,hi⟩ := fiber_surj _ _ _ eu
      exact ⟨i,.inl (e.trans (congrArg L hi.symm))⟩
    · have e' : fiber x (d⁻¹*u) = fiber x u := by
        symm; rw [fiber_eq,mul_inv_cancel_right];exact (Subgroup.zpowers x).inv_mem hd
      obtain ⟨i,hi⟩ := fiber_surj _ _ _ (e'.trans eu)
      exact ⟨i,.inr (e.trans (congrArg R (show d*a i = u by unfold a; rw [hi,mul_inv_cancel_left]).symm))⟩

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G] {K : Subgroup G}
    {L R : G → V} {x y z : G}

def Switch (x y z w : G) : Prop := w = y*z ∨ w = y*(x⁻¹*z)

structure DoubleCycle (Γ : SimpleGraph V) (K : Subgroup G) (L R : G → V) (x y : G) : Prop where
  left : Set.InjOn L K
  right : Set.InjOn R K
  disj : ∀ u v, L u ≠ R v
  base : ∀ u ∈ K, Γ.Adj (L u) (R u)
  step : ∀ u ∈ K, Γ.Adj (R u) (L (x*u))
  link : ∀ u ∈ K, Γ.Adj (R u) (L (y*u))
  gen : x ∈ K

theorem DoubleCycle.disjoint (d : DoubleCycle Γ K L R x y) (hz : z ∈ K)
    {w : G} (hw : w ∈ K) {v : V} (a : FiberPair L R x z v) (b : FiberPair L R x w v) :
    fiber x z = fiber x w := by
  obtain ⟨i,hi,e⟩ := a
  obtain ⟨j,hj,f⟩ := b
  have ik := fiber_inside d.gen hz hi
  have jk := fiber_inside d.gen hw hj
  have eq : i = j := by
    rcases e with e|e <;> rcases f with f|f
    · exact d.left ik jk (e.symm.trans f)
    · exact (d.disj _ _ (e.symm.trans f)).elim
    · exact (d.disj _ _ (f.symm.trans e)).elim
    · exact d.right ik jk (e.symm.trans f)
  exact (hi.symm.trans (congrArg (fiber x) eq)).trans hj

variable [Finite G]

theorem DoubleCycle.forward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R (x⁻¹*z)) (FiberPair L R x z) := by
  simpa only [one_mul] using fiber_segment d.left d.right d.disj d.gen hz 1
    ((Subgroup.zpowers x).one_mem) (by simpa using d.base) (by simpa using d.step)

theorem DoubleCycle.backward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R z) (FiberPair L R x z) := by
  have a : ∀ u ∈ K, Γ.Adj (L u) (R (x⁻¹*u)) := by
    intro u hu
    simpa using (d.step _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have b : ∀ u ∈ K, Γ.Adj (R (x⁻¹*u)) (L (x⁻¹*u)) :=
    fun u hu => (d.base _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have h := fiber_segment d.left d.right d.disj (K.inv_mem d.gen) hz x⁻¹
    (Subgroup.mem_zpowers _) a b
  have eq : FiberPair L R x⁻¹ z = FiberPair L R x z := by
    ext v
    simp only [FiberPair,fiber_eq,Subgroup.zpowers_inv]
  simpa only [inv_inv,inv_mul_cancel_left,eq] using h

theorem DoubleCycle.expand (d : DoubleCycle Γ K L R x y) (z : G) (w : List G)
    (inside : ∀ u ∈ z :: w, u ∈ K)
    (nd : ((z :: w).map (fiber x)).Nodup)
    (ch : (z :: w).IsChain (Switch x y)) :
    ∃ a : V, Segment Γ (L z) a (fun v => ∃ u ∈ z :: w, FiberPair L R x u v) := by
  induction w generalizing z with
  | nil =>
    have hz := inside z (by simp)
    exact ⟨_,by simpa using d.forward hz⟩
  | cons u w ih =>
    have hz := inside z (by simp)
    have hw : ∀ t ∈ u :: w, t ∈ K := fun t h => inside t (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨a,r,rn,rc,rh,rt,rm⟩ := ih _ hw nd.2 ch.of_cons
    have link : ∃ b, Γ.Adj b (L u) ∧ Segment Γ (L z) b (FiberPair L R x z) := by
      rcases (show Switch x y z u from ch.rel) with e|e
      · exact ⟨_,e.symm ▸ d.link _ hz,d.backward hz⟩
      · exact ⟨_,e.symm ▸ d.link _ (K.mul_mem (K.inv_mem d.gen) hz),d.forward hz⟩
    obtain ⟨b,e,l,ln,lc,lh,lt,lm⟩ := link
    refine ⟨a,l ++ r,?_,?_,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨ln,rn,?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨t,ht,tf⟩ := (rm i).mp hj
      exact nd.1 (List.mem_map.mpr ⟨t,ht,(d.disjoint hz (hw t ht) ((lm i).mp hi) tf).symm⟩)
    · refine List.isChain_append.mpr ⟨lc,rc,?_⟩
      simpa [lt,rh] using e
    · rw [List.head?_append,lh];rfl
    · rw [List.getLast?_append,rt];rfl
    · intro v
      simp only [List.mem_append,lm,rm,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem DoubleCycle.path [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ v, ∃ t ∈ K, v = L t ∨ v = R t) (w : List G)
    (inside : ∀ u ∈ w, u ∈ K) (nd : (w.map (fiber x)).Nodup)
    (ch : w.IsChain (Switch x y))
    (span : ∀ t ∈ K, fiber x t ∈ w.map (fiber x)) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  cases w with
  | nil => exact (List.not_mem_nil (span 1 K.one_mem)).elim
  | cons z w =>
    obtain ⟨a,l,ld,lc,_,_,lm⟩ := d.expand _ _ inside nd ch
    have all (v : V) : v ∈ l := by
      obtain ⟨t,tk,e⟩ := cover v
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp (span t tk)
      exact (lm v).mpr ⟨u,hu,t,eq.symm,e⟩
    exact path_of_order _ (List.ne_nil_of_mem (all a)) lc ld all


end Gillibert.Two
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

def raw (x y : G) (i : Color) : G := (x^i.val)⁻¹ * (y*x) * x^i.val
def domain (x y : G) : Subgroup G :=
  Subgroup.closure (insert (x^3) (Set.range (raw x y)))
def inner (x y : G) : Subgroup G :=
  Subgroup.closure {x^3, raw x y 0 * (raw x y 1)⁻¹, raw x y 1 * (raw x y 2)⁻¹}

variable (x y : G)

theorem raw_zero : raw x y 0 = y*x := by simp [raw]
theorem cube : x^3 ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert _ _)
theorem inside (i : Color) : raw x y i ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self _))
theorem start : y*x ∈ domain x y := raw_zero x y ▸ inside x y 0

def pivot (i : Color) : domain x y := ⟨_,inside x y i⟩
def root : domain x y := ⟨_,cube x y⟩

theorem domain_sub {H : Subgroup G} (hx : x ∈ H) (hy : y ∈ H) : domain x y ≤ H := by
  rw [domain,Subgroup.closure_le]
  rintro a (rfl|⟨i,rfl⟩)
  · exact H.pow_mem hx 3
  · exact H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hx _)) (H.mul_mem hy hx)) (H.pow_mem hx _)

theorem norm : x⁻¹ ∈ Subgroup.normalizer (domain x y : Set G) := by
  have inv : ∀ a ∈ domain x y, x⁻¹ * a * x ∈ domain x y := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      rcases h with rfl|⟨i,rfl⟩
      · convert cube x y using 1; group
      · fin_cases i
        · convert inside x y 1 using 1; simp [raw,mul_assoc]
        · convert inside x y 2 using 1; simp [raw,pow_two,mul_assoc]
        · have e := (domain x y).mul_mem
            ((domain x y).mul_mem ((domain x y).inv_mem (cube x y)) (start x y)) (cube x y)
          convert e using 1
          simp [raw,pow_succ,mul_assoc]
    | one => simp
    | mul a b _ _ ha hb => simpa [mul_assoc] using (domain x y).mul_mem ha hb
    | inv a _ ha => simpa [mul_assoc] using (domain x y).inv_mem ha
  rw [Subgroup.mem_normalizer_iff,inv_inv]
  intro a
  refine ⟨inv a,fun h => ?_⟩
  have r := inv _ (inv _ h)
  have e := (domain x y).mul_mem ((domain x y).mul_mem (cube x y) r)
    ((domain x y).inv_mem (cube x y))
  convert e using 1
  group

theorem x_norm : x ∈ Subgroup.normalizer (domain x y : Set G) := by
  simpa using (Subgroup.normalizer (domain x y : Set G)).inv_mem (norm x y)

abbrev kernel := (Subgroup.zpowers x).subgroupOf (domain x y)
variable [IsMulCommutative (domain x y)]
abbrev Coord := Additive ((domain x y) ⧸ kernel x y)

def val (z : domain x y) : Coord x y :=
  Additive.ofMul (QuotientGroup.mk' (kernel x y) z)

theorem val_onto : Function.Surjective (val x y) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

theorem val_zero (z : domain x y) : val x y z = 0 ↔ (z:G) ∈ Subgroup.zpowers x :=
  QuotientGroup.eq_one_iff _

theorem val_mul (z t : domain x y) :
    val x y (z*t) = val x y z + val x y t :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' (kernel x y)) z t)

theorem val_inv (z : domain x y) : val x y z⁻¹ = -val x y z :=
  congrArg Additive.ofMul (map_inv (QuotientGroup.mk' (kernel x y)) z)

theorem val_fiber (u v : domain x y) :
    fiber x u.val = fiber x v.val ↔ val x y u = val x y v := by
  rw [fiber_eq]
  change ((v*u⁻¹ : domain x y) : G) ∈ Subgroup.zpowers x ↔ _
  rw [← val_zero x y (v*u⁻¹),val_mul,val_inv,← sub_eq_add_neg,sub_eq_zero,eq_comm]

def dir (i : Color) : Coord x y := val x y (pivot x y i)
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_cube : val x y (root x y) = 0 :=
  (val_zero x y _).mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) 3)

theorem spans (H : AddSubgroup (Coord x y)) (sub : ∀ i, dir x y i ∈ H) : H = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨⟨z,hz⟩,rfl⟩ := val_onto x y t
  have aux (a : G) (ha : a ∈ domain x y) : ∀ k : a ∈ domain x y, val x y ⟨a,k⟩ ∈ H := by
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      intro k
      rcases h with rfl|⟨i,rfl⟩
      · change val x y (root x y) ∈ H
        rw [val_cube]; exact H.zero_mem
      · exact sub i
    | one =>
      intro k
      exact (val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _) |>.symm ▸ H.zero_mem
    | mul a b ha hb ia ib =>
      intro k
      change val x y (⟨a,ha⟩ * ⟨b,hb⟩) ∈ H
      rw [val_mul]; exact H.add_mem (ia ha) (ib hb)
    | inv a ha ia =>
      intro k
      change val x y (⟨a,ha⟩⁻¹) ∈ H
      rw [val_inv]; exact H.neg_mem (ia ha)
  exact aux z hz hz

def rotation : domain x y →* domain x y :=
  ((domain x y).normalizerMonoidHom ⟨x⁻¹,norm x y⟩).toMonoidHom

omit [IsMulCommutative (domain x y)] in
theorem rotated (v : domain x y) :
    (rotation x y v : G) = x⁻¹ * v * x := by
  change x⁻¹ * v.val * (x⁻¹)⁻¹ = _
  rw [inv_inv]

theorem rotation_ok : kernel x y ≤ (kernel x y).comap (rotation x y) := by
  intro v hv
  change (rotation x y v : G) ∈ Subgroup.zpowers x
  rw [rotated]
  exact (Subgroup.zpowers x).mul_mem
    ((Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _)) hv)
    (Subgroup.mem_zpowers _)

def turn : Coord x y →+ Coord x y :=
  MonoidHom.toAdditive (QuotientGroup.map _ _ _ (rotation_ok x y))

theorem turn_val (u : domain x y) :
    turn x y (val x y u) = val x y (rotation x y u) := rfl

theorem turns : turn x y (dir x y 0) = dir x y 1 ∧ turn x y (dir x y 1) = dir x y 2 ∧
    turn x y (dir x y 2) = dir x y 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,mul_assoc]
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,pow_two,mul_assoc]
  · have eq : rotation x y (pivot x y 2) = (root x y)⁻¹ * (pivot x y 0) * root x y := by
      apply Subtype.ext
      rw [rotated]
      simp [pivot,root,raw,pow_succ,mul_assoc]
    rw [dir,turn_val,eq,mul_comm _ (pivot _ _ _),mul_assoc,inv_mul_cancel, mul_one]
    rfl

theorem rotates : Rotates (dir x y) :=
  ⟨spans x y,turn x y,turns x y⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem choices (i j : Color) (ne : i ≠ j) :
    ∃ h : domain x y, (h = 1 ∨ h = (root x y)⁻¹) ∧
      (x^i.val = x * x^j.val * (h : G) ∨ x⁻¹ * x^i.val = x * x^j.val * (h : G)) := by
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inr rfl,.inl (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp)⟩
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inr (by simp; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp [pow_two])⟩
  · exact (ne rfl).elim

variable [IsMulCommutative (domain x y)]

def Place (a : Color × Coord x y) (z : G) : Prop :=
  ∃ u : domain x y, val x y u = a.2 ∧ z = x^a.1.val * (u:G)

theorem occurs (a : Color × Coord x y) : ∃ z, Place x y a z := by
  obtain ⟨w,h⟩ := val_onto x y a.2
  exact ⟨_,w,h,rfl⟩

theorem jump {a b : Color × Coord x y} (step : Link (dir x y) a b)
    {z : G} (p : Place x y a z) : ∃ w, Switch x y z w ∧ Place x y b w := by
  obtain ⟨u,vu,rfl⟩ := p
  obtain ⟨h,kh,e⟩ := choices x y _ _ step.1
  have zero : val x y h = 0 := by
    rcases kh with rfl|rfl
    · exact (val_zero _ _ _).mpr (Subgroup.one_mem _)
    · rw [val_inv,val_cube,neg_zero]
  let v := pivot x y b.1 * h * u
  have hv : val x y v = b.2 := by
    rw [step.2,dir]
    simp only [v,val_mul,zero,add_zero,vu]
    rw [add_comm]
  refine ⟨x^b.1.val * (v:G),?_,v,hv,rfl⟩
  have eq : x^b.1.val * (v:G) = y * ((x * x^b.1.val * (h:G)) * (u:G)) := by
    simp [v,pivot,raw,mul_assoc]
  rw [eq]
  rcases e with e|e
  · exact .inl (by rw [e])
  · exact .inr (by rw [← mul_assoc x⁻¹,e])

theorem same {a b : Color × Coord x y} {z w : G}
    (az : Place x y a z) (bw : Place x y b w) :
    fiber x z = fiber x w ↔ a.2 = b.2 := by
  obtain ⟨u,vu,rfl⟩ := az
  obtain ⟨v,vv,rfl⟩ := bw
  rw [fiber_power,fiber_power,val_fiber,vu,vv]

end
end Gillibert.Third
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_pt _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := pt_covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open scoped Classical IsMulCommutative Pointwise
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem factors {z : G} (hz : z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    ∃ u : domain x y, fiber x u.val = fiber x z := by
  let X := Subgroup.zpowers x
  let D := domain x y
  have xn : X ≤ Subgroup.normalizer (D : Set G) := Subgroup.zpowers_le.mpr (x_norm _ _)
  let H : Subgroup G := {
    carrier := (X : Set G) * (D : Set G)
    one_mem' := ⟨1,X.one_mem,1,D.one_mem,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn (X.inv_mem hc)) b).mp hb
      rw [inv_inv] at m
      exact ⟨a*c,X.mul_mem ha hc,_,D.mul_mem m hd,by group⟩
    inv_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn ha) _).mp (D.inv_mem hb)
      exact ⟨_,X.inv_mem ha,_,m,by group⟩ }
  have top : X ⊔ Subgroup.zpowers y ≤ H := by
    refine sup_le (fun z hz => ⟨z,hz,1,D.one_mem,mul_one _⟩) (Subgroup.zpowers_le.mpr ?_)
    have m := (Subgroup.mem_normalizer_iff.mp (xn (Subgroup.mem_zpowers x)) _).mp
      (start x y)
    exact ⟨_,X.inv_mem (Subgroup.mem_zpowers x),_,m,by group⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := top hz
  exact ⟨⟨b,hb⟩,(fiber_eq _ _ _).mpr (by simpa using ha)⟩

variable [IsMulCommutative (domain x y)]
abbrev Site := Color × Coord x y

theorem lift_chain (w : List (Site x y)) {a : Site x y} {z : G} (az : Place x y a z)
    (ch : (a::w).IsChain (Link (dir x y))) (nd : ((a::w).map Prod.snd).Nodup) :
    ∃ r : List G, (z::r).IsChain (Switch x y) ∧ ((z::r).map (fiber x)).Nodup ∧
      (∀ u ∈ z::r, ∃ b ∈ a::w, Place x y b u) ∧
      (∀ b ∈ a::w, ∃ u ∈ z::r, Place x y b u) := by
  induction w generalizing a z with
  | nil => exact ⟨[],by simp,by simp,by simpa using az,by simpa using az⟩
  | cons b w ih =>
    obtain ⟨v,e,q⟩ := jump x y ch.rel az
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨r,st,n,belongs,covered⟩ := ih q ch.of_cons nd.2
    refine ⟨v::r,List.isChain_cons_cons.mpr ⟨e,st⟩,?_,?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,n⟩
      intro m
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp m
      obtain ⟨c,hc,cq⟩ := belongs _ hu
      exact nd.1 (List.mem_map.mpr ⟨c,hc,(same x y cq az).mp eq⟩)
    · intro u h
      rcases List.mem_cons.mp h with rfl|hu
      · exact ⟨a,List.mem_cons_self,az⟩
      obtain ⟨c,hc,t⟩ := belongs _ hu
      exact ⟨c,List.mem_cons_of_mem _ hc,t⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|hc
      · exact ⟨z,List.mem_cons_self,az⟩
      obtain ⟨u,hu,t⟩ := covered _ hc
      exact ⟨u,List.mem_cons_of_mem _ hu,t⟩

theorem route_of_trace (t : Trace (dir x y)) :
    ∃ w : List G, (∀ a ∈ w, a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) ∧
      (w.map (fiber x)).Nodup ∧ w.IsChain (Switch x y) ∧
      ∀ a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, fiber x a ∈ w.map (fiber x) := by
  obtain ⟨w,step,n,span⟩ := t
  cases w with
  | nil => exact (List.not_mem_nil (span 0)).elim
  | cons a w =>
    obtain ⟨z,az⟩ := occurs x y a
    obtain ⟨r,ch,nd,bel,all⟩ := lift_chain x y w az step n
    refine ⟨z::r,?_,nd,ch,?_⟩
    · intro u hu
      obtain ⟨b,_,v,_,rfl⟩ := bel _ hu
      let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
      have h : x ∈ K := (Subgroup.zpowers_le.mp le_sup_left)
      exact K.mul_mem (K.pow_mem h _) (domain_sub x y h (Subgroup.zpowers_le.mp le_sup_right) v.2)
    · intro u hu
      obtain ⟨v,hv⟩ := factors x y hu
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp (span (val x y v))
      obtain ⟨r,hr,l,le,rfl⟩ := all _ hb
      exact List.mem_map.mpr ⟨_,hr,by
        rw [fiber_power,← hv,val_fiber,le,eq]⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem core (out : x ∉ domain x y) (u : domain x y)
    (h : (u:G) ∈ Subgroup.zpowers x) : (u:G) ∈ inner x y := by
  obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = (u:G) := by
    rw [← e,← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ domain x y := (domain x y).zpow_mem (cube x y) _
  have j : x ^ (k % 3) ∈ domain x y :=
    ((domain x y).mul_mem_cancel_right i).mp (E.symm ▸ u.2)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := (domain x y).mul_mem (cube x y) ((domain x y).inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  rw [← E]
  exact (inner x y).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _

variable [IsMulCommutative (domain x y)]

theorem in_base (a : domain x y) (h : (a:G) ∈ inner x y) :
    val x y a ∈ base (dir x y) := by
  have aux (b : G) (hb : b ∈ inner x y) :
      ∀ k : b ∈ domain x y, val x y ⟨b,k⟩ ∈ base (dir x y) := by
    induction hb using Subgroup.closure_induction with
    | mem b m =>
      intro k
      rcases (show b = x^3 ∨ b = raw x y 0 * (raw x y 1)⁻¹ ∨
          b = raw x y 1 * (raw x y 2)⁻¹ from m) with rfl|rfl|rfl
      · change val x y (root x y) ∈ _
        rw [val_cube]; exact AddSubgroup.zero_mem _
      · change val x y (pivot x y 0 * (pivot x y 1)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert _ _)
      · change val x y (pivot x y 1 * (pivot x y 2)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    | one =>
      intro k
      rw [(val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _)]
      exact AddSubgroup.zero_mem _
    | mul a b ha hb ia ib =>
      intro k
      have sub : inner x y ≤ domain x y := by
        rw [inner,Subgroup.closure_le]
        rintro t (rfl|rfl|rfl)
        · exact cube x y
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
      change val x y (⟨a,sub ha⟩ * ⟨b,sub hb⟩) ∈ _
      rw [val_mul]
      exact AddSubgroup.add_mem _ (ia _) (ib _)
    | inv a _ ia =>
      intro k
      have ka := (domain x y).inv_mem_iff.mp k
      change val x y (⟨a,ka⟩⁻¹) ∈ _
      rw [val_inv]
      exact AddSubgroup.neg_mem _ (ia _)
  exact aux a h a.2

theorem from_base (out : x ∉ domain x y) (a : domain x y)
    (m : val x y a ∈ base (dir x y)) : (a:G) ∈ inner x y := by
  let L : AddSubgroup (Coord x y) := {
    carrier := {t | ∃ b : domain x y, (b:G) ∈ inner x y ∧ val x y b = t}
    zero_mem' := ⟨1,(inner x y).one_mem,(val_zero x y _).mpr (Subgroup.one_mem _)⟩
    add_mem' := by
      rintro _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
      exact ⟨b*c,(inner x y).mul_mem hb hc,val_mul _ _ _ _⟩
    neg_mem' := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨b⁻¹,(inner x y).inv_mem hb,val_inv _ _ _⟩ }
  have le : base (dir x y) ≤ L := by
    rw [base,AddSubgroup.closure_le]
    intro t h
    rcases (show t = dir x y 0 - dir x y 1 ∨ t = dir x y 1 - dir x y 2 from h) with rfl|rfl
    · exact ⟨pivot x y 0 * (pivot x y 1)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
    · exact ⟨pivot x y 1 * (pivot x y 2)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
  obtain ⟨b,hb,e⟩ := le m
  have inside := core x y out (a*b⁻¹) ((val_zero x y _).mp (by rw [val_mul,val_inv,e,add_neg_cancel]))
  simpa using (inner x y).mul_mem inside hb

theorem measure (out : x ∉ domain x y) (k : ℕ) :
    width (dir x y) ∣ k ↔ (y*x)^k ∈ inner x y := by
  have e : val x y (pivot x y 0 ^ k) = k • dir x y 0 := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]; rfl
  rw [width,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,kill,← e]
  have eq : ((pivot x y 0 ^ k : domain x y) : G) = (y*x)^k := by
    rw [Subgroup.coe_pow]; simp [pivot,raw_zero]
  rw [← eq]
  exact ⟨from_base x y out _,in_base x y _⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G]

def Wide (x y : G) : Prop :=
  y*x ∉ inner x y ∧
  ((y*x)^2 ∈ inner x y ∨ ((y*x)^4 ∉ inner x y ∧ (y*x)^6 ∉ inner x y))

theorem enough (x y : G) [IsMulCommutative (domain x y)] (out : x ∉ domain x y)
    (wide : Wide x y) : Trace (dir x y) := by
  apply trace _ (rotates x y)
  have f := measure x y out
  have pos : 0 < width (dir x y) := addOrderOf_pos _
  have bad : ¬ width (dir x y) ∣ 1 := fun h =>
    wide.1 (by simpa only [pow_one] using (f 1).mp h)
  rcases wide.2 with m|⟨m,n⟩
  · have le := Nat.le_of_dvd (by decide : 0 < 2) ((f 2).mpr m)
    have ne : width (dir x y) ≠ 1 := fun e => bad (e.symm ▸ dvd_refl _)
    omega
  · have a : width (dir x y) ≠ 1 := fun e => bad (by rw [e])
    have b : width (dir x y) ≠ 3 := fun e => n ((f 6).mp (by rw [e];decide))
    have c : width (dir x y) ≠ 4 := fun e => m ((f 4).mp (by rw [e]))
    have d : width (dir x y) ≠ 6 := fun e => n ((f 6).mp (by rw [e]))
    omega

variable {S : Set G} {s t : S} {a b : G}

omit [Finite G] in
theorem present (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b) :
    DoubleCycle (gGraph G S) (kernelPair a b) (point s) (point t) (a*b⁻¹) (a⁻¹*b) ∧
    ∀ v, ∃ z ∈ kernelPair a b, v = point s z ∨ v = point t z := by
  let K := kernelPair a b
  have tr := p.transversal hc out
  have d : DoubleCycle (gGraph G S) K (point s) (point t) (a*b⁻¹) (a⁻¹*b) := by
    refine ⟨fun _ hi _ hj => tr.unique s hi hj,fun _ hi _ hj => tr.unique t hi hj,
      fun _ _ e => p.ne (congrArg Sigma.fst e),fun z _ => adj_pt _ _ _ p.ne,
      ?_,?_,left_step⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
  refine ⟨d,?_⟩
  intro v
  obtain ⟨z,hz⟩ := pt_covers v
  obtain ⟨k,hk,e⟩ := tr.cover v.1 z
  have ev := hz.symm.trans e.symm
  refine ⟨k,hk,?_⟩
  rcases p.all v.1 with h|h
  · exact .inl (h ▸ ev)
  · exact .inr (h ▸ ev)

/-- A Hamilton path from a large cyclic quotient of the abelian part of the transversal. -/
theorem path (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (ab : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)))
    (proper : a*b⁻¹ ∉ domain (a*b⁻¹) (a⁻¹*b))
    (wide : Wide (a*b⁻¹) (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ (enough _ _ proper wide)
  exact d.path all w inside nd ch span


end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G V : Type} [Group G] {K : Subgroup G} {Γ : SimpleGraph V} {x y : G}
    {L R : G → V}

structure Row (Γ : SimpleGraph V) (l r : List V) (s t u v : V) (P : V → Prop) : Prop where
  left : l.IsChain Γ.Adj
  right : r.IsChain Γ.Adj
  both : (l ++ r).Nodup
  start : l.head? = some s
  last : l.getLast? = some t
  start' : r.head? = some u
  last' : r.getLast? = some v
  span : ∀ a, a ∈ l ++ r ↔ P a

variable [Finite G] (D : DoubleCycle Γ K L R x y)
include D

theorem single_row {u z : G} (hz : z ∈ K) (same : fiber x u = fiber x z) :
    ∃ l r, Row Γ l r (L z) (L u) (R (x⁻¹*z)) (R u) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  let n := orderOf x
  have pos := orderOf_pos x
  let p := fun i : ℕ => [L (a i),R (a i)]
  let w := List.range n
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem D.gen _) hz
  have inj : Function.Injective (fun i : Fin n => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have nd : (w.flatMap p).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [p,D.disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ne : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (inj (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have l : L (a i) ≠ L (a j) := fun h => ne (D.left (inside _) (inside _) h)
    have r : R (a i) ≠ R (a j) := fun h => ne (D.right (inside _) (inside _) h)
    apply List.disjoint_left.mpr
    intro b hb he
    rcases (show b = L (a i) ∨ b = R (a i) by simpa [p] using hb) with rfl|rfl
    · simp [p,l,D.disj] at he
    · simp [p,r,Ne.symm (D.disj _ _)] at he
  have aux (q : List ℕ) (ch : q.IsChain (fun i j => Γ.Adj (R (a i)) (L (a j)))) :
      (q.flatMap p).IsChain Γ.Adj := by
    induction q with
    | nil => simp
    | cons i q ih =>
      rw [List.flatMap_cons]
      change (L (a i) :: R (a i) :: q.flatMap p).IsChain Γ.Adj
      refine List.isChain_cons_cons.mpr ⟨D.base _ (inside _),?_⟩
      cases q with
      | nil => simp
      | cons j q => exact List.isChain_cons_cons.mpr ⟨ch.rel,ih ch.of_cons⟩
  have ch : (w.flatMap p).IsChain Γ.Adj := by
    apply aux
    apply (List.isChain_range _ n).mpr
    intro i _
    simpa only [a,pow_succ',mul_assoc] using D.step _ (inside i)
  have span (b : V) : b ∈ w.flatMap p ↔ FiberPair L R x z b := by
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp h
      exact ⟨a i,fiber_power _ _ _,by simpa [p] using e⟩
    · rintro ⟨v,hv,e⟩
      obtain ⟨i,rfl⟩ := fiber_surj _ _ _ hv
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [p,a] using e⟩
  have start : (w.flatMap p).head? = some (L z) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold w n
    rw [hm,List.range_succ_eq_map]
    simp [p,a]
  have stop : (w.flatMap p).getLast? = some (R (x⁻¹*z)) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have em : x^m = x⁻¹ := by
      apply (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← pow_succ',← Nat.succ_eq_add_one,← hm,pow_orderOf_eq_one]
    unfold w n
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    simp [p,a,em]
  obtain ⟨i,hi⟩ := fiber_surj _ _ _ same
  obtain ⟨l,r,hr⟩ := List.append_of_mem (show i.val ∈ w from List.mem_range.mpr i.isLt)
  let A := l.flatMap p ++ [L u]
  let B := R u :: r.flatMap p
  have eq : w.flatMap p = A ++ B := by
    have e : p i.val = [L u,R u] := by simp [p,a,hi]
    rw [hr,List.flatMap_append,List.flatMap_cons,e]
    simp [A,B]
  rw [eq] at nd ch start stop
  have nh : A.head? ≠ none := by simp [A]
  have nt : B.getLast? ≠ none := by simp [B]
  have hh : ∀ a b : Option V, a ≠ none → a.or b = a := by
    rintro (_|a) b h
    · exact (h rfl).elim
    · rfl
  rw [List.head?_append,hh _ _ nh] at start
  rw [List.getLast?_append,hh _ _ nt] at stop
  have link := List.isChain_append.mp ch
  refine ⟨A,B.reverse,link.1,?_,?_,start,?_,?_,?_,?_⟩
  · rw [List.isChain_reverse]
    exact link.2.1.imp (fun _ _ h => h.symm)
  · simpa only [List.nodup_append,List.nodup_reverse,List.mem_reverse] using nd
  · simp [A,List.getLast?_append]
  · simpa using stop
  · simp [B]
  · intro b
    simpa [eq] using span b

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] [Finite A] {g : A}

def Fills (g : A) := ∀ w : A, ∃ i : ℕ, i • g = w

namespace Fills
variable (h : Fills g)
include h

theorem bounded (w : A) : ∃ i : ℕ, i < addOrderOf g ∧ i • g = w := by
  obtain ⟨i,rfl⟩ := h w
  exact ⟨i % addOrderOf g,Nat.mod_lt _ (addOrderOf_pos _),by simp⟩

def index (w : A) : ℕ := (h.bounded w).choose

theorem pos (w : A) : h.index w < addOrderOf g := (h.bounded w).choose_spec.1
theorem hit (w : A) : h.index w • g = w := (h.bounded w).choose_spec.2

theorem step (w : A) (nz : w+g ≠ 0) : h.index (w+g) = h.index w + 1 := by
  have eq : h.index (w+g) • g = (h.index w + 1) • g := by rw [succ_nsmul,h.hit,h.hit]
  have lt : h.index w + 1 < addOrderOf g := by
    have le := h.pos w
    have e : h.index w + 1 ≠ addOrderOf g := fun e => nz (by
      rw [← h.hit (w+g),eq,e,addOrderOf_nsmul_eq_zero])
    omega
  rwa [nsmul_inj_mod,Nat.mod_eq_of_lt (h.pos _),Nat.mod_eq_of_lt lt] at eq

theorem tour : ∃ r : List A, r.Nodup ∧ (∀ w, w ∈ r) ∧
    r.IsChain (fun w z => z = w + g ∧ z ≠ 0) := by
  refine ⟨(List.range (addOrderOf g)).map (fun i => i • g),?_,?_,?_⟩
  · apply List.nodup_range.map_on
    intro i hi j hj eq
    rwa [nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.mod_eq_of_lt (List.mem_range.mp hj)] at eq
  · exact fun w => List.mem_map.mpr ⟨h.index w,List.mem_range.mpr (h.pos w),h.hit w⟩
  · rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i hi
    refine ⟨succ_nsmul _ _,?_⟩
    intro n
    have := Nat.le_of_dvd (Nat.succ_pos _) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr n)
    omega

end Fills

variable {V : Type} {Γ : SimpleGraph V} {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
include rows sep
omit [AddCommGroup A] [Finite A] in
theorem different {a b : A} {z : V} (ha : z ∈ l a) (hb : z ∈ r b) : False := by
  have e := sep a b z ((rows a).span z |>.mp (List.mem_append_left _ ha))
    ((rows b).span z |>.mp (List.mem_append_right _ hb))
  subst b
  exact (List.nodup_append.mp (rows a).both).2.2 z ha z hb rfl

omit [AddCommGroup A] [Finite A] in
theorem pieces_unique (p : A → A) (inj : Function.Injective p)
    (w : List A) (nd : w.Nodup) :
    (w.flatMap (fun a => l a ++ r (p a))).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp (rows a).both).1,
      (List.nodup_append.mp (rows (p a)).both).2.1,fun z hz c hc e =>
        different rows sep hz (e.symm ▸ hc)⟩
  · apply nd.imp_of_mem
    intro a b _ _ ne
    apply List.disjoint_left.mpr
    intro z h k
    rcases List.mem_append.mp h with ha|ha <;> rcases List.mem_append.mp k with hb|hb
    · exact ne (sep a b z (((rows a).span z).mp (List.mem_append_left _ ha))
        (((rows b).span z).mp (List.mem_append_left _ hb)))
    · exact different rows sep ha hb
    · exact different rows sep hb ha
    · exact ne (inj (sep _ _ z (((rows (p a)).span z).mp (List.mem_append_right _ ha))
        (((rows (p b)).span z).mp (List.mem_append_right _ hb))))

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A V : Type} {Γ : SimpleGraph V} {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem order_parts {w : List A} {rel : A → A → Prop} (order : w.IsChain rel)
    (lists : A → List V) (chains : ∀ a, (lists a).IsChain Γ.Adj)
    (start stop : A → V) (first : ∀ a, (lists a).head? = some (start a))
    (last : ∀ a, (lists a).getLast? = some (stop a))
    (connect : ∀ a b, rel a b → Γ.Adj (stop a) (start b)) :
    (w.flatMap lists).IsChain Γ.Adj := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons]
    apply (chains a).append (ih order.of_cons)
    intro x hx y hy
    rw [last,Option.mem_def,Option.some.injEq] at hx
    subst x
    cases w with
    | nil => simp at hy
    | cons b w =>
      rw [List.flatMap_cons,List.head?_append,first] at hy
      have e : start b = y := Option.some.inj hy
      exact e ▸ connect a b order.rel

variable [AddCommGroup A] [Finite A] [DecidableEq V]
theorem connect {g : A} (gen : Fills g)
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b) (cover : ∀ z, ∃ a, P a z)
    (p : A ≃ A) (first : ∀ a, Γ.Adj (t a) (u (p a)))
    (second : ∀ a, a+g ≠ 0 → Γ.Adj (v (p a)) (s (a+g))) :
    ∃ (x y : V) (q : Γ.Walk x y), q.IsHamiltonian := by
  obtain ⟨w,nd,all,ch⟩ := gen.tour
  let lists := fun a => l a ++ r (p a)
  have chains (a) : (lists a).IsChain Γ.Adj := by
    apply (rows a).left.append (rows (p a)).right
    simpa [(rows a).last,(rows (p a)).start'] using first a
  have line : (w.flatMap lists).IsChain Γ.Adj := by
    apply order_parts ch lists chains s (fun a => v (p a))
    · intro a
      rw [show lists a = _ from rfl, List.head?_append,(rows a).start]
      rfl
    · intro a
      dsimp only [lists]
      rw [List.getLast?_append,(rows (p a)).last']
      rfl
    · rintro a b ⟨rfl,z⟩
      exact second _ z
  have span (z : V) : z ∈ w.flatMap lists := by
    obtain ⟨a,ha⟩ := cover z
    rcases List.mem_append.mp (((rows a).span z).mpr ha) with z|z
    · exact List.mem_flatMap.mpr ⟨a,all _,List.mem_append_left _ z⟩
    · exact List.mem_flatMap.mpr ⟨p.symm a,all _,List.mem_append_right _ (by simpa using z)⟩
  exact path_of_order _ (List.ne_nil_of_mem (span (s 0))) line
    (pieces_unique rows sep p p.injective w nd) span

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
namespace Cuts
variable {G : Type} [Group G] (x y : G)

def delta : domain x y := pivot x y 2 * (root x y)⁻¹ * pivot x y 0

theorem delta_mul : x^2 * (delta x y : G) = y * (y*x) := by
  simp [delta,root,pivot,raw]
  group

variable [IsMulCommutative (domain x y)]

theorem delta_value : val x y (delta x y) = dir x y 2 + dir x y 0 := by
  rw [delta,val_mul,val_mul,val_inv,val_cube,neg_zero,add_zero]; rfl

variable [Finite G] (h : Fills (dir x y 2 + dir x y 0))

def v (w : Coord x y) : domain x y := (delta x y) ^ (h.index w)
def u (w : Coord x y) : domain x y := pivot x y 0 * v x y h (w - dir x y 0)
def z (w : Coord x y) : G := x^2 * (v x y h w : G)

theorem v_val (w : Coord x y) : val x y (v x y h w) = w := by
  have n (k : ℕ) : val x y (delta x y ^ k) = k • (dir x y 2 + dir x y 0) := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,delta_value,succ_nsmul]
  exact (n _).trans (h.hit w)

theorem u_val (w : Coord x y) : val x y (u x y h w) = w := by
  rw [u,val_mul,v_val]
  change dir x y 0 + (w - dir x y 0) = w
  abel

theorem together (w : Coord x y) : fiber x (u x y h w) = fiber x (z x y h w) := by
  rw [z,fiber_power,val_fiber,u_val,v_val]

theorem initial (w : Coord x y) :
    (u x y h w : G) = y * (x⁻¹ * z x y h (w - dir x y 0)) := by
  simp [u,pivot,raw_zero,z]
  group

theorem final (w : Coord x y) (nz : w + dir x y 2 ≠ 0) :
    z x y h (w + dir x y 2) = y * (u x y h w : G) := by
  have e : w + dir x y 2 = (w - dir x y 0) + (dir x y 2 + dir x y 0) := by abel
  have f : v x y h (w + dir x y 2) = delta x y * v x y h (w - dir x y 0) := by
    unfold v
    rw [e,h.step _ (e ▸ nz),pow_succ']
  rw [z,f,Subgroup.coe_mul,← mul_assoc,delta_mul]
  simp [u,pivot,raw_zero,mul_assoc]

end Cuts
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third.Cuts
open Gillibert.Two
noncomputable section
variable {G V : Type} [Group G] [Finite G] {Γ : SimpleGraph V} [DecidableEq V]
    {x y : G} [IsMulCommutative (domain x y)] {L R : G → V}

theorem path
    (D : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (all : ∀ a, ∃ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L t ∨ a = R t)
    (h : Fills (dir x y 2 + dir x y 0)) (gen : Fills (dir x y 2 - dir x y 0)) :
    ∃ (s t : V) (q : Γ.Walk s t), q.IsHamiltonian := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have sub : domain x y ≤ K :=
    domain_sub _ _ D.gen (Subgroup.zpowers_le.mp le_sup_right)
  have inz (w) : z x y h w ∈ K := K.mul_mem (K.pow_mem D.gen 2) (sub (v x y h w).2)
  choose l r rows using fun w => single_row D (inz w) (together x y h w)
  let p : Coord x y ≃ Coord x y := Equiv.subRight (dir x y 0)
  apply connect gen rows _ _ p
  · intro w
    change Γ.Adj (L (u x y h w)) (R (x⁻¹ * z x y h (w - dir x y 0)))
    rw [initial]
    exact (D.link _ (K.mul_mem (K.inv_mem D.gen) (inz _))).symm
  · intro w nz
    change Γ.Adj (R (u x y h (w - dir x y 0))) (L (z x y h (w + (dir x y 2 - dir x y 0))))
    have e : w + (dir x y 2 - dir x y 0) = w - dir x y 0 + dir x y 2 := by abel
    rw [e,final x y h _ (e ▸ nz)]
    exact D.link _ (sub (u x y h _).2)
  · intro a b q qa qb
    have e := D.disjoint (inz a) (inz b) qa qb
    rw [z,z,fiber_power,fiber_power,val_fiber,v_val,v_val] at e
    exact e
  · intro a
    obtain ⟨t,kt,pair⟩ := all a
    obtain ⟨b,hb⟩ := factors x y kt
    refine ⟨val x y b,t,?_,pair⟩
    rw [z,fiber_power,← hb,val_fiber,v_val]


end
end Gillibert.Third.Cuts
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
noncomputable section
variable {A : Type} [AddCommGroup A] [Finite A] (d : Color → A)

omit [Finite A] in
theorem carries (cy : IsAddCyclic A) (f : A →+ A) (H : AddSubgroup A) {x : A}
    (m : x ∈ H) : f x ∈ H := by
  obtain ⟨z,hz⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cy
  have step (x : A) : ∃ k : ℤ, k • z = x :=
    AddSubgroup.mem_zmultiples_iff.mp (by rw [hz];trivial)
  obtain ⟨k,rfl⟩ := step x
  obtain ⟨i,e⟩ := step (f z)
  rw [map_zsmul,← e,smul_comm]
  exact H.zsmul_mem m _

theorem sufficient (g : A) (top : ∀ H : AddSubgroup A, g ∈ H → H = ⊤) : Fills g := by
  intro w
  rw [← AddSubmonoid.mem_multiples_iff,mem_multiples_iff_mem_zmultiples,
    top (AddSubgroup.zmultiples g) (AddSubgroup.mem_zmultiples _)]
  trivial

omit [Finite A] in
theorem base_full (h : Rotates d) (thin : width d = 1) : base d = ⊤ := by
  apply h.spans
  intro i
  rw [← kill,equal d i]
  have e : width d • layer d (d 0) = 0 := addOrderOf_nsmul_eq_zero _
  rwa [thin,one_smul] at e

theorem first_fill (h : Rotates d) (thin : width d = 1) (cy : IsAddCyclic A) :
    Fills (d 2 + d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  have e := period_sum d h
  rw [thin,one_smul,total] at e
  apply sufficient
  intro H m
  have y : d 1 ∈ H := by
    have e' : d 1 + (d 2 + d 0) = 0 := by
      convert e using 1; abel
    rw [eq_neg_of_add_eq_zero_left e']; exact H.neg_mem m
  have z : d 2 ∈ H := t ▸ carries cy f H y
  have x : d 0 ∈ H := u ▸ carries cy f H z
  apply h.spans
  intro i
  fin_cases i
  · exact x
  · exact y
  · exact z

theorem second_fill (h : Rotates d) (thin : width d = 1) (cy : IsAddCyclic A) :
    Fills (d 2 - d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  apply sufficient
  intro H m
  have r := carries cy f H m
  rw [map_sub,u,s] at r
  have le := basis d H r (by simpa using H.neg_mem m)
  exact top_unique ((base_full d h thin) ▸ le)

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] {S : Set G} {s t : S} {a b : G}
variable (p : Pair s t a b)

theorem ab_eq (z : G) : z ∈ commutator G ↔ Abelianization.of z = 1 := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]

include p in
theorem derived_below (hc : (gGraph G S).Connected) : commutator G ≤ kernelPair a b := by
  let K := kernelPair a b
  have n : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ab : q a = q b := by
    have e : q (a*b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr left_step
    rwa [map_mul,map_inv,mul_inv_eq_one] at e
  have all := p.ambient hc ((Subgroup.zpowers (q a)).comap q)
    (Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _))
    (Subgroup.mem_comap.mpr (by rw [ab]; exact Subgroup.mem_zpowers _))
  have cy : IsCyclic (G ⧸ K) := by
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q a,top_unique ?_⟩
    intro w _
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective K w
    exact (show u ∈ (Subgroup.zpowers (q a)).comap q by rw [all]; trivial)
  let _ := IsCyclic.commGroup (α := G ⧸ K)
  exact (Abelianization.commutator_subset_ker q).trans (QuotientGroup.ker_mk' K).le

theorem raw_derived (a b : G) (i : Color) : raw (a*b⁻¹) (a⁻¹*b) i ∈ commutator G := by
  have e : Abelianization.of (a⁻¹*b) = (Abelianization.of (a*b⁻¹))⁻¹ := by simp [mul_comm]
  rw [ab_eq,raw,map_mul,map_mul,map_inv,map_mul (Abelianization.of) (a⁻¹*b),e,inv_mul_cancel,
    mul_one,inv_mul_cancel]

include p in
theorem cube_derived : (a*b⁻¹)^3 ∈ commutator G := by
  rw [ab_eq,map_pow,map_mul,map_inv,mul_pow,inv_pow,← map_pow,← map_pow,p.acube,p.bcube]
  simp

include p in
theorem domain_le : domain (a*b⁻¹) (a⁻¹*b) ≤ commutator G := by
  rw [domain,Subgroup.closure_le]
  rintro _ (rfl|⟨i,rfl⟩)
  · exact cube_derived p
  · exact raw_derived _ _ _

theorem cubes_only {D : Subgroup G} {x z : G} (cube : x^3 ∈ D)
    (out : x ∉ D) (hz : z ∈ D) (h : z ∈ Subgroup.zpowers x) :
    z ∈ Subgroup.zpowers (x^3) := by
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = x ^ k := by
    rw [← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ D := D.zpow_mem cube _
  have j : x ^ (k % 3) ∈ D := (D.mul_mem_cancel_right i).mp (E.symm ▸ hz)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := D.mul_mem cube (D.inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  exact Subgroup.mem_zpowers_iff.mpr ⟨_,E⟩

include p in
theorem domain_exact (hc : (gGraph G S).Connected) (out : a*b⁻¹ ∉ commutator G) :
    domain (a*b⁻¹) (a⁻¹*b) = commutator G := by
  apply le_antisymm (domain_le p)
  intro z hz
  obtain ⟨u,hu⟩ := factors (a*b⁻¹) (a⁻¹*b) (derived_below p hc hz)
  have m := cubes_only (cube_derived p) out
    ((commutator G).mul_mem hz ((commutator G).inv_mem (domain_le p u.2))) ((fiber_eq _ _ _).mp hu)
  exact ((domain _ _).mul_mem_cancel_right ((domain _ _).inv_mem u.2)).mp
    (Subgroup.zpowers_le.mpr (cube _ _) m)

include p in
theorem ab_orbit (hz : a ∈ kernelPair a b) :
    a ∈ commutator G ∨ b ∈ commutator G ∨ a*b ∈ commutator G := by
  let q := Abelianization.of (G := G)
  have m : kernelPair a b ≤ (Subgroup.zpowers (q (a*b⁻¹))).comap q := by
    refine sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _))
      (Subgroup.zpowers_le.mpr ?_)
    change q (a⁻¹*b) ∈ Subgroup.zpowers (q (a*b⁻¹))
    have inv : q (a⁻¹*b) = (q (a*b⁻¹))⁻¹ := by simp [mul_comm]
    rw [inv]
    exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  have c : q (a*b⁻¹)^3 = 1 := (ab_eq _).mp (cube_derived p)
  rcases mem_three c (show q a ∈ Subgroup.zpowers _ from m hz) with h|h|h
  · exact .inl ((ab_eq _).mpr h)
  · right; left
    rw [ab_eq]
    rw [map_mul,map_inv] at h
    exact inv_eq_one.mp ((mul_left_cancel (a := q a) (by rwa [mul_one]) : 1 = (q b)⁻¹).symm)
  · right; right
    rw [map_mul,map_inv,mul_inv_rev,inv_inv] at h
    have r : q b = q a * q a := (mul_inv_eq_iff_eq_mul.mp h.symm)
    rw [ab_eq,map_mul]
    change q a * q b = 1
    rw [r,← mul_assoc,← pow_two,← pow_succ,← map_pow,p.acube,map_one]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

def act (g : G) : commutator G →* commutator G :=
  (MulAut.conjNormal (H := commutator G) g⁻¹).toMonoidHom

omit [IsMulCommutative (commutator G)] in
theorem act_coe (g : G) (z : commutator G) :
    (act g z : G) = g⁻¹ * (z:G) * g := by
  change g⁻¹ * z.val * (g⁻¹)⁻¹ = _
  rw [inv_inv]

omit [IsMulCommutative (commutator G)] in
theorem act_mul (g h : G) (z : commutator G) :
    act (g*h) z = act h (act g z) := by
  apply Subtype.ext
  rw [act_coe,act_coe,act_coe]
  group

theorem act_eq {g h : G} (e : Abelianization.of g = Abelianization.of h) (z : commutator G) :
    act g z = act h z := by
  have m : g*h⁻¹ ∈ commutator G := by rw [ab_eq,map_mul,map_inv,e,mul_inv_cancel]
  have c := setLike_mul_comm m z.2
  apply Subtype.ext
  rw [act_coe,act_coe]
  calc
    _ = g⁻¹ * ((z:G) * (g*h⁻¹)) * h := by group
    _ = _ := by rw [← c]; group

theorem act_comm (g h : G) (z : commutator G) :
    act h (act g z) = act g (act h z) := by
  rw [← act_mul,← act_mul]
  apply act_eq
  simp [mul_comm]

def elem (a b : G) : commutator G :=
  ⟨a⁻¹ * b⁻¹ * (a*b),by
    simp only [ab_eq,map_mul,map_inv]
    rw [mul_comm _ ((Abelianization.of b)⁻¹),← mul_inv_rev,inv_mul_cancel]⟩

omit [IsMulCommutative (commutator G)] in
theorem normA {a : G} (b : G) (ha : a^3 = 1) :
    act (a*a) (elem a b) * act a (elem a b) * elem a b = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_one,act_coe,elem]
  calc
    _ = (a^3)⁻¹ * b⁻¹ * a^3 * b := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by simp [ha]

omit [IsMulCommutative (commutator G)] in
theorem normB {b : G} (a : G) (hb : b^3 = 1) :
    elem a b * act b (elem a b) * act (b*b) (elem a b) = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_one,act_coe,elem]
  calc
    _ = a⁻¹ * (b^3)⁻¹ * a * b^3 := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by simp [hb]

theorem fixed {a b : G} (ha : a^3 = 1) (hb : b^3 = 1) :
    act (a*b⁻¹) (elem a b * (act (a*b) (elem a b))⁻¹) =
      elem a b * (act (a*b) (elem a b))⁻¹ := by
  let d := elem a b
  let x := a*b⁻¹
  let z := a*b
  have xz : act x (act z d) = act (a*a) d := by
    rw [← act_mul]
    apply act_eq
    simp [x,z,mul_comm,mul_left_comm,mul_assoc]
  have l : d * act (a*a) d * act a d = 1 := by
    rw [mul_comm d,mul_right_comm]
    exact normA b ha
  have r : act z d * act x d * act a d = 1 := by
    have e := congrArg (act a) (normB a hb)
    rw [map_mul,map_mul,map_one,cube_mul hb,act_comm b a,act_comm b⁻¹ a] at e
    rw [mul_comm _ (act a d),← mul_assoc,show z = a*b from rfl,show x = a*b⁻¹ from rfl,act_mul,act_mul a b⁻¹]
    exact e
  change act x (d * (act z d)⁻¹) = d * (act z d)⁻¹
  rw [map_mul,map_inv,xz,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff_mul_eq_mul]
  rw [mul_comm (act x d)]
  exact mul_right_cancel (r.trans l.symm)

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

theorem fixed_raw [IsMulCommutative (commutator G)] {a b : G}
    (ha : a^3 = 1) (hb : b^3 = 1) :
    let x := a*b⁻¹
    let d := raw (a*b) (a⁻¹*b⁻¹)
    x⁻¹ * (d 0 * (d 1)⁻¹) * x = d 0 * (d 1)⁻¹ ∧
    x⁻¹ * (d 1 * (d 2)⁻¹) * x = d 1 * (d 2)⁻¹ := by
  let z := a*b
  let x := a*b⁻¹
  let d := raw z (a⁻¹*b⁻¹)
  have f := fixed ha hb
  let m := elem a b * (act z (elem a b))⁻¹
  have g : act x (act z m) = act z m := by rw [act_comm z x]; exact congrArg (act z) f
  have p : (m:G) = d 0 * (d 1)⁻¹ := by
    rw [show m = _ from rfl,Subgroup.coe_mul,Subgroup.coe_inv,act_coe]
    simp [elem,d,z,raw]
  have q : (act z m : G) = d 1 * (d 2)⁻¹ := by
    rw [act_coe,p]
    simp [d,raw,pow_two,mul_assoc]
  constructor
  · have e := congrArg Subtype.val (show act x m = m from f)
    rw [act_coe,p] at e
    exact e
  · have e := congrArg Subtype.val g
    rw [act_coe,q] at e
    exact e

variable (x y : G) [IsMulCommutative (domain x y)]

theorem full_range (thin : width (dir x y) = 1) :
    Function.Surjective (AddMonoidHom.id (Coord x y) - turn x y) := by
  let d := dir x y
  let g := AddMonoidHom.id (Coord x y) - turn x y
  apply AddMonoidHom.range_eq_top.mp
  apply top_unique
  rw [← base_full _ (rotates x y) thin,base,AddSubgroup.closure_le]
  intro z hz
  obtain ⟨f,s,_⟩ := turns x y
  rcases (show z = d 0 - d 1 ∨ z = d 1 - d 2 by simpa [d] using hz) with rfl|rfl
  · exact ⟨d 0,show d 0 - turn x y (d 0) = d 0 - d 1 from congrArg (d 0 - ·) f⟩
  · exact ⟨d 1,show d 1 - turn x y (d 1) = d 1 - d 2 from congrArg (d 1 - ·) s⟩

theorem fixed_zero [Finite G] (thin : width (dir x y) = 1)
    (u : domain x y) (f : x⁻¹ * (u:G) * x = (u:G)) :
    val x y u = 0 := by
  have j := Finite.injective_iff_surjective.mpr (full_range x y thin)
  apply j
  rw [map_zero,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,turn_val]
  have r : rotation x y u = u := Subtype.ext ((rotated x y u).trans f)
  rw [r,sub_self]

theorem full_inner (out : x ∉ domain x y) (thin : width (dir x y) = 1) :
    domain x y ≤ inner x y := by
  intro u hu
  exact from_base x y out ⟨u,hu⟩ (by rw [base_full _ (rotates x y) thin]; trivial)

theorem image_of_fixed (f : Coord x y →+ Coord x y)
    (kills : ∀ u : domain x y, x⁻¹ * (u:G) * x = (u:G) → f (val x y u) = 0)
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹) :
    ∃ t, ∀ u, f u ∈ AddSubgroup.zmultiples (f t) := by
  let c : domain x y := ⟨z^3,eq ▸ cube z w⟩
  let T := AddSubgroup.zmultiples (f (val x y c))
  let H : Subgroup G := {
    carrier := {t | ∃ u : domain x y, (u:G) = t ∧ f (val x y u) ∈ T}
    one_mem' := ⟨1,rfl,by rw [(val_zero x y _).mpr (Subgroup.one_mem _),map_zero]; exact T.zero_mem⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      exact ⟨u*v,rfl,by rw [val_mul,map_add]; exact T.add_mem hu hv⟩
    inv_mem' := by
      rintro _ ⟨u,rfl,hu⟩
      exact ⟨u⁻¹,rfl,by rw [val_inv,map_neg]; exact T.neg_mem hu⟩ }
  have m (i j : Color) (e : x⁻¹ * (raw z w i * (raw z w j)⁻¹) * x =
      raw z w i * (raw z w j)⁻¹) : raw z w i * (raw z w j)⁻¹ ∈ H := by
    have mem : raw z w i * (raw z w j)⁻¹ ∈ domain x y :=
      eq ▸ (domain z w).mul_mem (inside z w i) ((domain z w).inv_mem (inside z w j))
    exact ⟨⟨_,mem⟩,rfl,by rw [kills _ e]; exact T.zero_mem⟩
  have le : inner z w ≤ H := by
    rw [inner,Subgroup.closure_le]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨c,rfl,AddSubgroup.mem_zmultiples _⟩
    · exact m _ _ fix.1
    · exact m _ _ fix.2
  refine ⟨val x y c,?_⟩
  intro u
  obtain ⟨v,rfl⟩ := val_onto x y u
  obtain ⟨s,e,h⟩ := le (span (show (v:G) ∈ domain z w by rw [eq]; exact v.2))
  rwa [← show s = v from Subtype.ext e]

theorem cyclic_of_fixed [Finite G] (thin : width (dir x y) = 1)
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹) :
    IsAddCyclic (Coord x y) := by
  obtain ⟨t,h⟩ := image_of_fixed x y (AddMonoidHom.id _) (fixed_zero x y thin) z w eq span fix
  exact isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨t,top_unique (fun z _ => h z)⟩

theorem able_of_fixed
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹)
    (u : Coord x y) : Able (dir x y) u := by
  let d := dir x y
  let f := turn x y
  let g := AddMonoidHom.id (Coord x y) - f
  have kills (t : domain x y) (h : x⁻¹ * (t:G) * x = (t:G)) : g (val x y t) = 0 := by
    have e : rotation x y t = t := Subtype.ext ((rotated x y t).trans h)
    change val x y t - turn x y (val x y t) = 0
    rw [turn_val,e,sub_self]
  obtain ⟨t,h⟩ := image_of_fixed x y g kills z w eq span fix
  obtain ⟨i,p⟩ := AddSubgroup.mem_zmultiples_iff.mp (h (d 0))
  obtain ⟨j,q⟩ := AddSubgroup.mem_zmultiples_iff.mp (h (f t))
  have ft : f (g t) = g (f t) := map_sub f _ _
  have s : j • g (d 0) = g (d 1) := by
    calc
      _ = i • (j • g t) := by rw [← p,smul_comm]
      _ = f (g (d 0)) := by rw [q,← ft,← map_zsmul,p]
      _ = g (d 1) := by
        have h : f (g (d 0)) = g (f (d 0)) := map_sub f _ _
        rw [h,show f (d 0) = d 1 from (turns x y).1]
  obtain ⟨a,b,_⟩ := turns x y
  change j • (d 0 - turn x y (d 0)) = d 1 - turn x y (d 1) at s
  rw [show turn x y (d 0) = d 1 from a,show turn x y (d 1) = d 2 from b] at s
  intro H _ m
  rw [base,AddSubgroup.closure_le]
  rintro v (rfl|rfl)
  · exact m
  · exact s ▸ H.zsmul_mem m j

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_pow (u : domain x y) (k : ℕ) :
    val x y (u^k) = k • val x y u := by
  induction k with
  | zero =>
    rw [pow_zero,zero_smul]
    exact (val_zero x y _).mpr (Subgroup.one_mem _)
  | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]

theorem layer_turn (w : Coord x y) :
    layer (dir x y) (turn x y w) = layer (dir x y) w := by
  let d := dir x y
  let f := (layer d).comp (turn x y) - layer d
  have t : f.ker = ⊤ := by
    apply spans x y
    intro i
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,sub_eq_zero]
    obtain ⟨a,b,c⟩ := turns x y
    fin_cases i
    · exact (congrArg (layer d) a).trans (equal d 1)
    · exact (congrArg (layer d) b).trans ((equal d 2).trans (equal d 1).symm)
    · exact (congrArg (layer d) c).trans (equal d 2).symm
  exact sub_eq_zero.mp (show f w = 0 by rw [← AddMonoidHom.mem_ker,t];trivial)

abbrev Zone := Coord x y ⧸ base (dir x y)

variable (e : domain x y = commutator G)
def scale (u : commutator G) : Zone x y :=
  layer (dir x y) (val x y ⟨u,e.symm ▸ u.2⟩)

theorem scale_mul (u v : commutator G) :
    scale x y e (u*v) = scale x y e u + scale x y e v := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  let q : domain x y := ⟨v,e.symm ▸ v.2⟩
  change layer (dir x y) (val x y (p*q)) = _
  rw [val_mul,map_add]
  rfl

theorem scale_inv (u : commutator G) :
    scale x y e (u⁻¹) = -scale x y e u := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  change layer (dir x y) (val x y p⁻¹) = _
  rw [val_inv,map_neg]
  rfl

theorem scale_one : scale x y e 1 = 0 := by
  have v := scale_mul x y e 1 1
  simpa using v

theorem scale_act (u : commutator G) :
    scale x y e (act x u) = scale x y e u := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  have s : (⟨act x u,e.symm ▸ (act x u).2⟩ : domain x y) = rotation x y p :=
    Subtype.ext ((act_coe _ _).trans (rotated x y p).symm)
  unfold scale
  rw [s,← turn_val,layer_turn]

theorem scale_pow (u : commutator G) (k : ℕ) :
    scale x y e (u^k) = k • scale x y e u := by
  induction k with
  | zero => rw [pow_zero,scale_one,zero_smul]
  | succ k ih => rw [pow_succ,scale_mul,ih,succ_nsmul]

theorem scale_order (u : commutator G) (h : (u:G) = y*x) :
    addOrderOf (scale x y e u) = width (dir x y) := by
  have eq : (⟨u,e.symm ▸ u.2⟩ : domain x y) = pivot x y 0 :=
    Subtype.ext (h.trans (raw_zero _ _).symm)
  unfold scale
  rw [eq]
  rfl

theorem fixed_raw_power (u : commutator G) (h : (u:G) = y*x)
    (k : ℕ) (n : k • (dir x y 0 - dir x y 1) = 0) :
    act x ((u * (act x u)⁻¹)^k) = (u * (act x u)⁻¹)^k := by
  have m : (pivot x y 0 : G) = (u:G) := (raw_zero _ _).trans h.symm
  have l : (pivot x y 1 : G) = (act x u : G) := by
    rw [act_coe,h]
    simp [pivot,raw]
  have z : (((u * (act x u)⁻¹)^k : commutator G) : G) ∈ Subgroup.zpowers x := by
    have r := (val_zero x y ((pivot x y 0 * (pivot x y 1)⁻¹)^k)).mp (by
      rw [val_pow,val_mul,val_inv,← sub_eq_add_neg]
      exact n)
    rw [Subgroup.coe_pow,Subgroup.coe_mul,Subgroup.coe_inv,m,l] at r
    exact r
  apply Subtype.ext
  rw [act_coe]
  have c := setLike_mul_comm z (Subgroup.mem_zpowers x)
  rw [mul_assoc,c,inv_mul_cancel_left]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

theorem act_x {a b : G} (hb : b^3=1) (u : commutator G) :
    act (a*b⁻¹) u = act (a*b) (act b u) := by
  rw [← cube_mul hb,← mul_assoc,act_mul (a*b) b,act_comm]

theorem scale_x {a b w : G} [IsMulCommutative (domain (a*b) w)]
    (e : domain (a*b) w = commutator G) (hb : b^3=1) (u : commutator G) :
    scale _ _ e (act (a*b⁻¹) u) = scale _ _ e (act b u) := by
  rw [act_x hb,scale_act]

theorem turn_elt {a b w : G} [IsMulCommutative (domain (a*b) w)]
    (e : domain (a*b) w = commutator G) (hb : b^3=1)
    (u : commutator G) (hu : act b u = (elem a b)⁻¹) :
    let f := scale _ _ e
    let x := a*b⁻¹
    f u + f (act x u) + f (act x (act x u)) = 0 := by
  let f := scale _ _ e
  have n := congrArg f (normB a hb)
  dsimp only [f] at n
  rw [scale_one,scale_mul,scale_mul] at n
  have q : u = (act (b*b) (elem a b))⁻¹ := by
    have r := congrArg (act (b*b)) hu
    rw [← act_mul,← mul_assoc,← pow_two,← pow_succ,hb,map_inv] at r
    have k : act (1:G) u = u := by apply Subtype.ext; simp [act_coe]
    rw [pow_two] at r
    exact k.symm.trans r
  dsimp only
  rw [scale_x e hb,scale_x e hb,act_comm (a*b⁻¹) b,scale_x e hb,hu,map_inv,scale_inv,scale_inv,q,scale_inv]
  convert congrArg Neg.neg n using 1 <;> abel

theorem locked {a b : G} (hb : b^3 = 1)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*b) (a⁻¹*b⁻¹))]
    (e : domain (a*b) (a⁻¹*b⁻¹) = commutator G)
    (n : width (dir (a*b) (a⁻¹*b⁻¹)) = 4) :
    4 ∣ addOrderOf (dir (a*b⁻¹) (a⁻¹*b) 0 - dir (a*b⁻¹) (a⁻¹*b) 1) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let u := elem a b⁻¹
  have co : (u:G) = y*x := by simp [u,elem,y,x]
  have hu : act b u = (elem a b)⁻¹ := by
    apply Subtype.ext
    rw [act_coe,co,Subgroup.coe_inv]
    simp [elem,x,y,mul_assoc]
  let k := addOrderOf (dir x y 0 - dir x y 1)
  have r := congrArg (scale _ _ e) (fixed_raw_power x y u co k (addOrderOf_nsmul_eq_zero _))
  rw [map_pow,map_mul,map_inv,scale_pow,scale_mul,scale_inv,scale_pow,scale_mul,scale_inv] at r
  have s := turn_elt e hb u hu
  dsimp only at s
  change _ + scale _ _ e (act x u) + scale _ _ e (act x (act x u)) = 0 at s
  have w : (3*k) • scale _ _ e (act x u) = 0 := by
    rw [mul_smul]
    have t := congrArg (k • ·) s
    simp only [smul_add,smul_neg,smul_zero] at t r
    calc
      _ = k • scale _ _ e u + k • scale _ _ e (act x u) + k • scale _ _ e (act x (act x u)) +
          (k • scale _ _ e (act x u) + -(k • scale _ _ e (act x (act x u))) -
          (k • scale _ _ e u + -(k • scale _ _ e (act x u)))) := by abel
      _ = _ := by rw [t,r];abel
  rw [show x = _ from rfl,scale_x e hb,hu,scale_inv,smul_neg,neg_eq_zero] at w
  have m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr w
  rw [scale_order _ _ e _ rfl,n] at m
  change 4 ∣ k
  omega

end
end Gillibert.Third
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] (d : Color → A)

def teeth (i j : Color) (g x : A) (k : ℕ) : List (Color × A) :=
  [(if k=0 then 2 else j, x+k • g),(i,x+k • g + d i)]

def band (i j : Color) (g x : A) : List (Color × A) :=
  (List.range (addOrderOf g)).flatMap (teeth d i j g x)

theorem teeth_links {i j : Color} (p : i ≠ 2) (q : i ≠ j) {g : A} (e : g=d i+d j)
    (x : A) (w : List ℕ) (ch : w.IsChain (fun k l => l=k+1)) :
    (w.flatMap (teeth d i j g x)).IsChain (Link d) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ch.of_cons) ?_
    · apply List.isChain_cons_cons.mpr
      refine ⟨⟨?_,rfl⟩,by simp⟩
      change (if k=0 then 2 else j) ≠ i
      split
      · exact p.symm
      · exact q.symm
    intro a ha b hb
    cases w with
    | nil => simp at hb
    | cons l w =>
      have t : l=k+1 := ch.rel
      subst l
      simp [teeth] at ha hb
      subst a b
      exact ⟨q,by simp [succ_nsmul,e,add_assoc]; abel⟩

theorem band_values [Finite A] (i j : Color) (g x : A) (y : A) :
    y ∈ (band d i j g x).map Prod.snd ↔
      y-x ∈ AddSubgroup.zmultiples g ∨ y-(x+d i) ∈ AddSubgroup.zmultiples g := by
  have move (t : A) : t ∈ AddSubgroup.zmultiples g ↔
      ∃ k ∈ List.range (addOrderOf g), t=k • g := by
    rw [← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
    refine ⟨?_,?_⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k % addOrderOf g,List.mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos _)),by simp⟩
    · rintro ⟨k,_,rfl⟩
      exact ⟨k,rfl⟩
  rw [move,move]
  simp only [band,List.map_flatMap,teeth,List.map_cons,List.map_nil,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨k,h,rfl|rfl⟩
    · exact .inl ⟨k,h,by abel⟩
    · exact .inr ⟨k,h,by abel⟩
  · rintro (⟨k,h,e⟩|⟨k,h,e⟩)
    · exact ⟨k,h,.inl (by rw [← e];abel)⟩
    · exact ⟨k,h,.inr (by rw [← e];abel)⟩

theorem band_unique (i j : Color) (g x : A) (n : d i ∉ AddSubgroup.zmultiples g) :
    ((band d i j g x).map Prod.snd).Nodup := by
  have diff (k l : ℕ) : x+k • g ≠ x+l • g+d i := by
    intro e
    have r : d i = k • g-l • g := by
      calc
        _ = (x+k • g)-(x+l • g) := by rw [e]; abel
        _ = _ := by abel
    exact n (r ▸ (AddSubgroup.zmultiples g).sub_mem
      ((AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples _) _)
      ((AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples _) _))
  rw [band,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun k _ => ?_,List.nodup_range.imp_of_mem ?_⟩
  · simp only [teeth,List.map_cons,List.map_nil,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_false_eq_true,and_true]
    exact diff _ _
  · intro k l hk hl ne
    have notEq : x+k • g ≠ x+l • g := by
      intro e
      have t := add_left_cancel e
      rw [nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hk),
        Nat.mod_eq_of_lt (List.mem_range.mp hl)] at t
      exact ne t
    apply List.disjoint_left.mpr
    intro t ht hm
    simp only [teeth,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at ht hm
    rcases ht with rfl|rfl
    · exact hm.elim notEq (diff _ _)
    · exact hm.elim (diff _ _).symm (fun s => notEq (add_right_cancel s))

theorem band_ends [Finite A] (i j : Color) (g x : A) :
    (band d i j g x).head? = some (2,x) ∧
    ∃ k : ℕ, (band d i j g x).getLast? = some (i,x+k • g + d i) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos g).ne'
  constructor
  · simp [band,e,List.range_succ_eq_map,teeth]
  · exact ⟨k,by simp [band,e,List.range_succ,teeth]⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q]

def pair (e : Color → Q) (t : Color × Q) : List Q := [t.2,t.2+e t.1]
def Join (e : Color → Q) (t s : Color × Q) : Prop := s.2 = t.2 + e t.1 + e 2
def Plan (e : Color → Q) :=
  ∃ w : List (Color × Q), (∀ t ∈ w, t.1 ≠ 2) ∧ w.IsChain (Join e) ∧
    (w.flatMap (pair e)).Nodup ∧ ∀ z, z ∈ w.flatMap (pair e)

variable [Finite A] (d : Color → A) (f : A →+ Q)
    (ker : ∀ u, f u = 0 ↔ u ∈ AddSubgroup.zmultiples (d 0 + d 1))
include ker

theorem single (x : A) (i : Color) (ne : i ≠ 2) (p : f x ≠ f x + f (d i)) :
    ∃ (l : List (Color × A)) (z : A),
      l.IsChain (Link d) ∧ (l.map Prod.snd).Nodup ∧
      l.head? = some (2,x) ∧ l.getLast? = some (i,z) ∧ f z = f x + f (d i) ∧
      ∀ y, y ∈ l.map Prod.snd ↔ f y ∈ pair (f ∘ d) (i,f x) := by
  let g := d 0 + d 1
  obtain ⟨j,q,e⟩ : ∃ j, i ≠ j ∧ g = d i + d j := by
    fin_cases i
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨0,by decide,add_comm _ _⟩
    · exact (ne rfl).elim
  have n : d i ∉ AddSubgroup.zmultiples g := fun m => p (by rw [(ker _).mpr m,add_zero])
  obtain ⟨h,k,last⟩ := band_ends d i j g x
  refine ⟨band d i j g x,_,teeth_links d ne q e x _ ((List.isChain_range _ _).mpr
    (fun _ _ => rfl)),band_unique d _ _ _ _ n,h,last,?_,?_⟩
  · have z : f g = 0 := (ker _).mpr (AddSubgroup.mem_zmultiples _)
    rw [map_add,map_add,map_nsmul,z,smul_zero,add_zero]
  · intro y
    rw [band_values,show g = _ from rfl,← ker,← ker,map_sub,map_sub,map_add,
      sub_eq_zero,sub_eq_zero]
    simp [pair]

theorem inflate (t : Color × Q) (w : List (Color × Q)) (x : A) (e : f x = t.2)
    (ok : ∀ r ∈ t::w, r.1 ≠ 2)
    (ch : (t::w).IsChain (Join (f ∘ d))) (nd : ((t::w).flatMap (pair (f ∘ d))).Nodup) :
    ∃ l : List (Color × A), l.head? = some (2,x) ∧ l.IsChain (Link d) ∧
      (l.map Prod.snd).Nodup ∧ ∀ z, z ∈ l.map Prod.snd ↔ f z ∈ (t::w).flatMap (pair (f ∘ d)) := by
  induction w generalizing t x
  all_goals
    rw [List.flatMap_cons] at nd
    obtain ⟨n,m,dis⟩ := List.nodup_append.mp nd
    have p : f x ≠ f x + f (d t.1) := by simpa [pair,e] using n
    obtain ⟨l,z,c,a,h,g,b,span⟩ := single d f ker x t.1 (ok _ List.mem_cons_self) p
    have lmem (y) : y ∈ l.map Prod.snd ↔ f y ∈ pair (f ∘ d) t := by
      rw [span,e]
  case nil => exact ⟨l,h,c,a,by simpa using lmem⟩
  case cons u w ih =>
      have eq : f (z + d 2) = u.2 := by rw [map_add,b,e]; exact Eq.symm ch.rel
      obtain ⟨r,rh,rc,rn,rs⟩ := ih u _ eq (fun v hv => ok _ (List.mem_cons_of_mem _ hv)) ch.of_cons m
      refine ⟨l ++ r,by rw [List.head?_append,h];rfl,c.append rc ?_,?_,?_⟩
      · simpa [g,rh] using (show Link d (t.1,z) (2,z + d 2) from ⟨ok _ List.mem_cons_self,rfl⟩)
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨a,rn,?_⟩
        exact fun y hy y' hy' n => dis _ ((lmem _).mp hy) _ ((rs _).mp hy') (congrArg f n)
      · intro y
        simp only [List.map_append,List.mem_append,lmem,rs,List.flatMap_cons]

theorem lift (onto : Function.Surjective f) (p : Plan (f ∘ d)) : Trace d := by
  obtain ⟨w,ok,ch,nd,cover⟩ := p
  cases w with
  | nil => exact (List.not_mem_nil (cover 0)).elim
  | cons t w =>
    obtain ⟨x,e⟩ := onto t.2
    obtain ⟨l,_,s,n,m⟩ := inflate d f ker t w x e ok ch nd
    exact ⟨l,s,n,fun z => (m z).mpr (cover _)⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A]

def form (r s k : ℤ) := r*r + s*s + k*k - r*s - s*k - k*r

theorem parity {r s k : ℤ} (e : 2 ∣ r+s+k) (f : 2 ∣ form r s k) :
    2 ∣ r ∧ 2 ∣ s ∧ 2 ∣ k := by
  have t : ∀ a b c : ZMod 2, a+b+c = 0 →
      a*a+b*b+c*c-a*b-b*c-c*a = 0 → a=0 ∧ b=0 ∧ c=0 := by decide
  have u := t (r:ZMod 2) s k
  have p (x : ℤ) : (x : ZMod 2) = 0 ↔ 2 ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  rw [← p] at e f
  simp only [form,Int.cast_add,Int.cast_sub,Int.cast_mul] at e f
  rw [← p,← p,← p]
  exact u e f

theorem eliminate {a b c : A} {r s k : ℤ}
    (e : r • a + s • b + k • c = 0) (f : r • b + s • c + k • a = 0)
    (g : r • c + s • a + k • b = 0) : form r s k • (a-b) = 0 := by
  calc
    _ = (r - s) • (r • a + s • b + k • c) + (k-r) • (r • b + s • c + k • a) +
        (s-k) • (r • c + s • a + k • b) := by unfold form; module
    _ = 0 := by simp [e,f,g]

theorem force {a b c : A} {r s k : ℤ}
    (e : r • a + s • b + k • c = 0) (f : r • b + s • c + k • a = 0)
    (g : r • c + s • a + k • b = 0)
    (sum : 4 ∣ r+s+k) (order : 4 ∣ addOrderOf (a-b)) : 4 ∣ r ∧ 4 ∣ s ∧ 4 ∣ k := by
  have d : ∀ n : ℤ, n • (a-b) = 0 → 4 ∣ n := fun n h =>
    dvd_trans (show (4:ℤ) ∣ (addOrderOf (a-b) : ℤ) by exact_mod_cast order)
      (addOrderOf_dvd_iff_zsmul_eq_zero.mpr h)
  have w := d _ (eliminate e f g)
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,⟨k,rfl⟩⟩ := parity (show 2 ∣ r+s+k by omega)
    (show 2 ∣ form r s k by omega)
  have v := eliminate (a := (2:ℤ) • a) (b := (2:ℤ) • b) (c := (2:ℤ) • c)
    (r := r) (s := s) (k := k) (by convert e using 1;module)
    (by convert f using 1;module) (by convert g using 1;module)
  rw [← smul_sub,← mul_smul] at v
  have low := d _ v
  obtain ⟨o,p,q⟩ := parity (show 2 ∣ r+s+k by omega) (show 2 ∣ form r s k by omega)
  omega

variable (d : Color → A)

theorem independent (h : Rotates d) (m : width d = 4) (order : 4 ∣ addOrderOf (d 0 - d 1))
    (r s k : ℤ) (e : r • d 0 + s • d 1 + k • d 2 = 0) : 4 ∣ r ∧ 4 ∣ s ∧ 4 ∣ k := by
  have sum : 4 ∣ r+s+k := by
    have z := congrArg (layer d) e
    simp only [map_zero,map_add,map_zsmul,equal d 1,equal d 2,← add_smul] at z
    have t := addOrderOf_dvd_iff_zsmul_eq_zero.mpr z
    change (↑(width d) : ℤ) ∣ _ at t
    rw [m] at t
    exact t
  obtain ⟨f,x,y,z⟩ := h.turn
  have u := congrArg f e
  simp only [map_zero,map_add,map_zsmul,x,y,z] at u
  have v := congrArg f u
  simp only [map_zero,map_add,map_zsmul,x,y,z] at v
  exact force e u v sum order

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

def coords : List (ℤ × ℤ) := [(0,0),(1,0),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3)]
def vec (u v : P) (i : ℤ × ℤ) : P := i.1 • u + i.2 • v

structure Grid (u v : P) : Prop where
  two : (2:ℤ) • u = 0
  four : (4:ℤ) • v = 0
  uniq : ∀ i j : ℤ, i • u + j • v = 0 → 2 ∣ i ∧ 4 ∣ j
  full : ∀ t : P, ∃ i j : ℤ, i • u + j • v = t

theorem Grid.distinct {u v : P} (g : Grid u v) : (coords.map (vec u v)).Nodup := by
  apply (show coords.Nodup by decide).map_on
  have sm : ∀ q ∈ coords, 0 ≤ q.1 ∧ q.1 < 2 ∧ 0 ≤ q.2 ∧ q.2 < 4 := by decide
  rintro ⟨i,j⟩ h ⟨k,l⟩ m eq
  have x := sm _ h
  have y := sm _ m
  have z := g.uniq (i-k) (j-l) (by
    change i • u + j • v = k • u + l • v at eq
    convert sub_eq_zero.mpr eq using 1
    rw [sub_smul,sub_smul];abel)
  exact Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)

theorem Grid.cover {u v : P} (g : Grid u v) (t : P) : t ∈ coords.map (vec u v) := by
  obtain ⟨i,j,rfl⟩ := g.full t
  have mod (x m : ℤ) (w : P) (e : m • w = 0) : (x%m) • w = x • w := by
    conv => rhs; rw [← Int.emod_add_mul_ediv x m]
    rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]
  refine List.mem_map.mpr ⟨(i%2,j%4),?_,?_⟩
  · have a : i%2 = 0 ∨ i%2 = 1 := by omega
    have b : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
    rcases a with h|h <;> rcases b with k|k|k|k <;> rw [h,k] <;> decide
  · exact congrArg₂ (· + ·) (mod i 2 u g.two) (mod j 4 v g.four)

def block (e : Color → Q) (x : Q) : List (Color × Q) :=
  let t := e 0 + e 2
  [(0,x),(0,x+t),(0,x+2 • t),(1,x+3 • t)]

theorem locations (e : Color → Q) (p : Q →+ P) (n : e 1 = -e 0)
    (g : Grid (p (e 0)) (p (e 0 + e 2))) :
    (((block e 0).flatMap (pair e)).map p) = coords.map (vec (p (e 0)) (p (e 0 + e 2))) := by
  have h : -(p (e 0)) = p (e 0) := (neg_eq_iff_add_eq_zero.mpr (by
    simpa [two_smul] using g.two))
  simp [block,pair,n,coords,vec,h,add_comm]
  abel_nf
  simp

theorem position (e : Color → Q) (x : Q) :
    (block e x).flatMap (pair e) = ((block e 0).flatMap (pair e)).map (x+·) := by
  simp [block,pair,add_assoc]

theorem chain (e : Color → Q) (n : e 1 = -e 0) (t : 4 • e 2 = 0)
    (r : List Q) (ch : r.IsChain (fun x y => y = x + 2 • e 0)) :
    (r.flatMap (block e)).IsChain (Join e) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ch.of_cons) ?_
    · simp [block,List.isChain_cons_cons,Join]
      constructor <;> abel_nf
      simp
    intro a ha b hb
    cases r with
    | nil => simp at hb
    | cons y r =>
      have k : y=x + 2 • e 0 := ch.rel
      simp [block] at ha hb
      subst a b y
      simp only [Join,n]
      calc
        _ = x + 2 • e 0 + 4 • e 2 := by rw [t,add_zero]
        _ = _ := by abel

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

theorem plan [Finite Q] (e : Color → Q) (p : Q →+ P)
    (ker : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • e 0))
    (n : e 1 = -e 0) (t : 4 • e 2 = 0)
    (g : Grid (p (e 0)) (p (e 0 + e 2))) : Plan e := by
  let H := AddSubgroup.zmultiples (2 • e 0)
  have m : 2 • e 0 ∈ H := AddSubgroup.mem_zmultiples _
  obtain ⟨r,nd,ch,span⟩ := march H _ _ m m (fun L l _ => AddSubgroup.zmultiples_le.mpr l)
  have line := chain e n t r (ch.imp (fun {_ _} h => h.elim id id))
  let v := (block e 0).flatMap (pair e)
  have loc : v.map p = _ := locations e p n g
  have vn : (v.map p).Nodup := loc.symm ▸ g.distinct
  have order : ((r.flatMap (block e)).flatMap (pair e)) =
      r.flatMap (fun x => v.map (x+·)) := by
    rw [List.flatMap_assoc]
    exact congrArg (fun f => r.flatMap f) (funext (position e))
  refine ⟨r.flatMap (block e),?_,line,?_,?_⟩
  · intro s hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hs
    simp [block] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> dsimp <;> decide
  · rw [order]
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (List.Nodup.of_map _ vn).map (fun _ _ h => add_left_cancel h),?_⟩
    apply nd.imp_of_mem
    intro x y hx hy ne
    apply List.disjoint_left.mpr
    intro z a b
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    obtain ⟨v',hv,eq⟩ := List.mem_map.mp b
    have q := congrArg p eq
    rw [map_add,map_add,(ker x).mpr ((span _).mp hx),(ker y).mpr ((span _).mp hy),
      zero_add,zero_add] at q
    have em := List.inj_on_of_nodup_map vn hv hu q
    subst v'
    exact ne (add_right_cancel eq.symm)
  · intro z
    have w : p z ∈ v.map p := by rw [loc]; exact g.cover _
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp w
    rw [order,List.mem_flatMap]
    exact ⟨z-y,(span _).mpr ((ker _).mp (by rw [map_sub,eq,sub_self])),
      List.mem_map.mpr ⟨y,hy,sub_add_cancel _ _⟩⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

theorem spanning (d : Color → A) (h : Rotates d) (q : A →+ P) (sur : Function.Surjective q)
    (n : q (d 1) = -q (d 0)) (t : P) :
    ∃ i j : ℤ, i • q (d 0) + j • (q (d 0) + q (d 2)) = t := by
  let u := q (d 0)
  let v := q (d 0) + q (d 2)
  let H : AddSubgroup P := {
    carrier := {t | ∃ i j : ℤ, i • u + j • v = t}
    zero_mem' := ⟨0,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
      exact ⟨i+k,j+l,by rw [add_smul,add_smul];abel⟩
    neg_mem' := by
      rintro _ ⟨i,j,rfl⟩
      exact ⟨-i,-j,by simp [add_comm]⟩ }
  have le : H.comap q = ⊤ := by
    apply h.spans
    intro i
    fin_cases i
    · exact ⟨1,0,by simp [u]⟩
    · exact ⟨-1,0,by simp [u,n]⟩
    · exact ⟨-1,1,by simp [u,v]⟩
  obtain ⟨z,rfl⟩ := sur t
  exact (show z ∈ H.comap q by rw [le];trivial)

theorem grid_of_order (d : Color → A) (h : Rotates d) (m : width d = 4)
    (ord : 4 ∣ addOrderOf (d 0 - d 1))
    (f : A →+ Q) (p : Q →+ P)
    (k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1))
    (l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)))
    (sur : Function.Surjective (p.comp f)) (n : f (d 1) = -f (d 0))
    (z : 4 • f (d 2) = 0) :
    Grid (p (f (d 0))) (p (f (d 0) + f (d 2))) := by
  have two : (2:ℤ) • p (f (d 0)) = 0 := by
    simpa [two_smul] using (l _).mpr (AddSubgroup.mem_zmultiples (2 • f (d 0)))
  refine ⟨two,?_,?_,?_⟩
  · have a : (4:ℤ) • p (f (d 0)) = 0 := by
      rw [show (4:ℤ) = 2*2 by decide,mul_smul,two,smul_zero]
    have b : (4:ℤ) • p (f (d 2)) = 0 := by
      rw [show (4:ℤ) = ↑(4:ℕ) from rfl,natCast_zsmul]; simpa using congrArg p z
    rw [map_add,smul_add,a,b,add_zero]
  · intro i j rel
    rw [← map_zsmul p,← map_zsmul p,← map_add p,l] at rel
    obtain ⟨r,e⟩ := AddSubgroup.mem_zmultiples_iff.mp rel
    have mem : i • d 0 + j • (d 0 + d 2) - r • (2 • d 0) ∈ AddSubgroup.zmultiples (d 0+d 1) := by
      rw [← k,map_sub,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_nsmul,e,sub_self]
    obtain ⟨s,w⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    have u := independent d h m ord (i+j-2*r-s) (-s) j (by
      convert sub_eq_zero.mpr w.symm using 1
      module)
    omega
  · intro t
    rw [map_add]
    exact spanning d h _ sur (by simp [n]) t

theorem four [Finite A] (d : Color → A) (h : Rotates d) (m : width d = 4)
    (ord : 4 ∣ addOrderOf (d 0 - d 1)) : Trace d := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (d 0+d 1))
  let p := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 • f (d 0)))
  have k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have n : f (d 1) = -f (d 0) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← map_add]
    exact (k _).mpr (AddSubgroup.mem_zmultiples _)
  have z : 4 • f (d 2) = 0 := by
    have s := period_sum d h
    rw [m,total] at s
    have v := congrArg f s
    rwa [map_nsmul,map_add,map_add,n,add_neg_cancel,zero_add,map_zero] at v
  have sur : Function.Surjective (p.comp f) :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  apply lift d f k (QuotientAddGroup.mk'_surjective _)
  exact plan _ p l n z (grid_of_order d h m ord f p k l sur n z)


end
end Gillibert.Third.Domino
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem path_of_trace (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (q : Trace (dir (a*b⁻¹) (a⁻¹*b))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ q
  exact d.path all w inside nd ch span

theorem thin_or_trace (p : Pair s t a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (out : a*b⁻¹ ∉ commutator G)
    (two : ¬2 ∣ Nat.card (commutator G)) (three : ¬3 ∣ Nat.card (commutator G)) :
    width (dir (a*b⁻¹) (a⁻¹*b)) = 1 ∨ Trace (dir (a*b⁻¹) (a⁻¹*b)) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let d := dir x y
  have pos : 0 < width d := addOrderOf_pos _
  have divides : width d ∣ Nat.card (commutator G) := by
    refine dvd_trans ((measure x y (fun h => out (domain_le p h)) (orderOf (y*x))).mpr ?_)
      ((commutator G).orderOf_dvd_natCard (domain_le p (start x y)))
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _
  have t : ¬2 ∣ width d := fun v => two (dvd_trans v divides)
  have f : ¬3 ∣ width d := fun v => three (dvd_trans v divides)
  by_cases e : width d = 1
  · exact .inl e
  exact .inr (trace d (rotates x y) (by omega))

variable [IsMulCommutative (commutator G)]

theorem path_small (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (m : a*b⁻¹ ∈ commutator G) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have n : a⁻¹*b ∈ commutator G := by
    rw [ab_eq,map_mul,map_inv,mul_inv_eq_one] at m
    rw [ab_eq,map_mul,map_inv,m,inv_mul_cancel]
  exact p.trace_short hc vt (.inl (setLike_mul_comm n m))

theorem both_thin (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹))]
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 1)
    (n : width (dir (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have q := domain_exact p.right_inv hc z
  have e := q.trans (domain_exact p hc xx).symm
  have k := full_inner _ _ (fun h => z (domain_le p.right_inv h)) n
  have cy := cyclic_of_fixed _ _ m _ _ e k (by rw [inv_inv]; exact fixed_raw p.acube p.bcube)
  have r := rotates (a*b⁻¹) (a⁻¹*b)
  obtain ⟨u,v⟩ := present p hc out
  exact Cuts.path u v (first_fill _ r m cy) (second_fill _ r m cy)

/-- Two cyclic subgroups of order three with abelian derived group of order prime to six. -/
theorem prime_six (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ha : orderOf a = 3) (hb : orderOf b = 3)
    (two : ¬2 ∣ Nat.card (commutator G)) (three : ¬3 ∣ Nat.card (commutator G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have oa : a ∉ commutator G := fun h =>
    three (ha ▸ (commutator G).orderOf_dvd_natCard h)
  have ob : b ∉ commutator G := fun h =>
    three (hb ▸ (commutator G).orderOf_dvd_natCard h)
  by_cases xx : a*b⁻¹ ∈ commutator G
  · exact path_small p hc vt xx
  by_cases z : a*(b⁻¹)⁻¹ ∈ commutator G
  · exact path_small p.right_inv hc vt z
  have zz : a*b ∉ commutator G := by simpa using z
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  rcases thin_or_trace p xx two three with h|h
  · rcases thin_or_trace p.right_inv z two three with k|k
    · exact both_thin p hc out xx zz h k
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem narrow_or_trace (p : Pair s t a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (out : a*b⁻¹ ∉ commutator G) (three : ¬3 ∣ Nat.card (commutator G)) :
    width (dir (a*b⁻¹) (a⁻¹*b)) = 1 ∨ width (dir (a*b⁻¹) (a⁻¹*b)) = 4 ∨
    Trace (dir (a*b⁻¹) (a⁻¹*b)) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let d := dir x y
  have pos : 0 < width d := addOrderOf_pos _
  have divides : width d ∣ Nat.card (commutator G) := by
    refine dvd_trans ((measure x y (fun h => out (domain_le p h)) (orderOf (y*x))).mpr ?_)
      ((commutator G).orderOf_dvd_natCard (domain_le p (start x y)))
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _
  have f : ¬3 ∣ width d := fun v => three (dvd_trans v divides)
  by_cases e : width d = 1
  · exact .inl e
  by_cases q : width d = 4
  · exact .inr (.inl q)
  exact .inr (.inr (trace d (rotates x y) (by omega)))

variable [IsMulCommutative (commutator G)]

theorem help_thin {c : G} (p : Pair s t a b) (hc' : c = b⁻¹) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*c⁻¹) (a⁻¹*c))]
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 4)
    (n : width (dir (a*c⁻¹) (a⁻¹*c)) = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  subst c
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have q := domain_exact p.right_inv hc z
  have e := q.trans (domain_exact p hc xx).symm
  have k := full_inner _ _ (fun h => z (domain_le p.right_inv h)) n
  let d := dir (a*b⁻¹) (a⁻¹*b)
  let u := cost d [2,0,2] + d 0
  have ok := able_of_fixed _ _ _ _ e k (by rw [inv_inv]; exact fixed_raw p.acube p.bcube) u
  have l : Spell d (width d) (u-d 0) := by
    refine ⟨[2,0,2],⟨rfl,rfl,by decide⟩,m.symm,?_⟩
    rw [show u = _ from rfl,add_sub_cancel_right]
  exact path_of_trace p hc out (from_able _ (rotates _ _) l ok)

omit [Finite G] in
theorem pin {v : G} (hv : v = a*b) (hb : b^3=1)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain v (a⁻¹*b⁻¹))]
    (e : domain v (a⁻¹*b⁻¹) = commutator G)
    (n : width (dir v (a⁻¹*b⁻¹)) = 4) :
    4 ∣ addOrderOf (dir (a*b⁻¹) (a⁻¹*b) 0 - dir (a*b⁻¹) (a⁻¹*b) 1) := by
  subst v
  exact locked hb e n

/-- Two cyclic subgroups of order three with abelian derived group of order prime to three. -/
theorem metabelian (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ha : orderOf a = 3) (hb : orderOf b = 3)
    (three : ¬3 ∣ Nat.card (commutator G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have oa : a ∉ commutator G := fun h =>
    three (ha ▸ (commutator G).orderOf_dvd_natCard h)
  have ob : b ∉ commutator G := fun h =>
    three (hb ▸ (commutator G).orderOf_dvd_natCard h)
  by_cases xx : a*b⁻¹ ∈ commutator G
  · exact path_small p hc vt xx
  by_cases z : a*(b⁻¹)⁻¹ ∈ commutator G
  · exact path_small p.right_inv hc vt z
  have zz : a*b ∉ commutator G := by simpa using z
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  rcases narrow_or_trace p xx three with h|h|h
  · rcases narrow_or_trace p.right_inv z three with k|k|k
    · exact both_thin p hc out xx zz h k
    · exact help_thin p.right_inv (inv_inv b).symm hc other z xx k h
    · exact path_of_trace p.right_inv hc other k
  · rcases narrow_or_trace p.right_inv z three with k|k|k
    · exact help_thin p rfl hc out xx zz h k
    · have r := pin (show a*(b⁻¹)⁻¹ = a*b by rw [inv_inv]) p.bcube
        (domain_exact p.right_inv hc z) k
      exact path_of_trace p hc out (Domino.four _ (rotates _ _) h r)
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Third
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G} {s t : S}

def HasPath (S : Set G) : Prop :=
  ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian

private theorem rotate_eq {x y : G} (h : x*y=1) : y*x=1 := by
  rw [← inv_eq_of_mul_eq_one_right h, inv_mul_cancel]

theorem Pair.hex_normal (p : Pair s t a b)
    (h : a*b*a*b*a*b=1) :
    (a⁻¹*b)*(a*b⁻¹) = (a*b⁻¹)*(a⁻¹*b) := by
  have ba : (b*a) ^ 3 = 1 := by
    calc
      _ = b * (a*b*a*b*a*b) * b⁻¹ := by rw [pow_succ,pow_two];group
      _ = 1 := by rw [h]; simp
  have inv : ((b*a)⁻¹)^3 = 1 := by rw [inv_pow,ba,inv_one]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := b)
  calc
    _ = b*a := by group
    _ = ((b*a)⁻¹)*((b*a)⁻¹) := by rw [cube_mul inv,inv_inv]
    _ = _ := by
      rw [mul_inv_rev]
      conv_lhs =>
        lhs
        lhs
        rw [← cube_mul p.acube]
      conv_lhs =>
        rhs
        rhs
        rw [← cube_mul p.bcube]
      group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_hex (p : Pair s t a b) (h : a*b*a*b*a*b = 1) : HasPath S :=
  p.trace_short hc vt (Or.inl (p.hex_normal h))

theorem Pair.trace_4 (p : Pair s t a b) (h : a*b*a*b=1) : HasPath S := by
  have hx : b*a*b = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  apply p.right_inv.trace_hex hc vt
  calc
    _ = a*b*(b*a*b)*(b*a*b)*b := by
      rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = a*b*a*b := by rw [hx,mul_assoc (a*b),cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]
    _ = 1 := h

theorem Pair.trace_4a (p : Pair s t a b) (h : a*b*a*b⁻¹=1) : HasPath S := by
  have e : b*a*b⁻¹ = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  have e' : b*a⁻¹*b⁻¹ = a := by
    calc
      _ = (b*a*b⁻¹)⁻¹ := by group
      _ = a := by rw [e,inv_inv]
  have e'' : a = a⁻¹ := by
    calc
      _ = b^3*a*(b^3)⁻¹ := by rw [p.bcube];simp
      _ = b*(b*(b*a*b⁻¹)*b⁻¹)*b⁻¹ := by rw [pow_succ,pow_two];group
      _ = a⁻¹ := by rw [e,e',e]
  apply p.trace_comm hc vt
  calc
    _ = (b*a*b⁻¹)*b := by rw [e,← e'']
    _ = _ := by group

theorem Pair.trace_4b (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.trace_comm hc vt
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev, ← mul_assoc, h]

theorem Pair.trace_mixed (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c : Commute (a*b) b := by
    have d := (Commute.refl (a*b)).pow_right 3
    rw [rel] at d
    simpa only [inv_inv] using d.inv_right
  apply p.trace_comm hc vt
  exact mul_right_cancel (b := b) (by rw [c.eq, ← mul_assoc])

theorem Pair.trace_conj (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b⁻¹ = 1) : HasPath S := by
  have rel : (a*b)^2 = b*a := by
    apply mul_inv_eq_one.mp
    rw [mul_inv_rev]; simpa only [pow_two,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv, show a⁻¹*b⁻¹=(b*a)⁻¹ by group, ← rel]
  exact ((Commute.refl (a*b)).pow_left 2).inv_left

theorem Pair.trace_braid (p : Pair s t a b) (h : a*b*a = b*a*b) : HasPath S := by
  apply p.trace_short hc vt
  right
  calc
    _ = a⁻¹*(b*a*b)*b := by rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = b*a*b := by rw [← h];group;exact h.symm
    _ = _ := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc (b*a⁻¹),mul_assoc b a⁻¹,
        cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]

theorem Pair.trace_opposite (p : Pair s t a b) (h : a*b*a⁻¹*b*a*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_braid hc vt
  apply mul_inv_eq_one.mp
  calc
    _ = (a*b⁻¹) * (a*b*a⁻¹*b*a*b⁻¹) * (a*b⁻¹)⁻¹ := by group
    _ = _ := by rw [h];simp

end
section
variable [Finite G] (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include conn vt

theorem Pair.trace_word4 (p : Pair s t a b) (c d : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (rel : a*b*c*d = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rw [hc,hd] at rel
  · apply p.trace_4 conn vt
    exact rel
  · apply p.trace_4a conn vt
    exact rel
  · apply p.flip.trace_4a conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_4b conn vt
    exact rel

theorem Pair.trace_word6 (p : Pair s t a b) (c d e f : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (rel : a*b*c*d*e*f = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rw [hc,hd,he,hf] at rel
  · apply p.trace_hex conn vt
    exact rel
  · apply p.trace_mixed conn vt
    exact rel
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    exact rel
  · apply p.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_opposite conn vt
    exact rel
  · apply p.flip.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.left_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)



end
end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b x y : G}

theorem conjugate_normal [Finite G] (e : y*x*y⁻¹ ∈ Subgroup.zpowers x) :
    y ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers,Subgroup.zpowers_le]
    exact e
  · exact (Subgroup.card_map_of_injective (MulAut.conj y).injective).symm.le

theorem Pair.squares (p : Pair s t a b) (h : (a*b⁻¹)^2*(a⁻¹*b)^2=1) :
    (a⁻¹*b)*(a*b⁻¹)⁻¹*(a⁻¹*b)⁻¹ = (a*b⁻¹)^5 := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let c := MulAut.conj a
  have cx : c x = y*x⁻¹ := p.left_conj
  have cy : c y = x⁻¹ := p.right_conj
  change x^2*y^2 = 1 at h
  have e := congrArg c h
  rw [map_mul,map_one,map_pow,map_pow,cx,cy,inv_pow,mul_inv_eq_one] at e
  change y*x⁻¹*y⁻¹ = x^5
  calc
    _ = (y*x⁻¹)^2*x*(y^2)⁻¹ := by rw [pow_two,pow_two];group
    _ = _ := by rw [e,← eq_inv_of_mul_eq_one_left h];group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_squares (p : Pair s t a b) (h : (a*b⁻¹)^2*(a⁻¹*b)^2=1) : HasPath S := by
  apply p.trace_normal hc vt
  apply conjugate_normal
  have e := congrArg Inv.inv (p.squares h)
  simp only [mul_inv_rev,inv_inv,mul_assoc] at e
  simp only [mul_inv_rev,inv_inv,mul_assoc,e]
  exact (Subgroup.zpowers _).inv_mem ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _)

theorem Pair.trace_72 (p : Pair s t a b)
    (h : a*b*a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_squares hc vt
  simpa only [inv_inv,pow_two,mul_assoc] using h

theorem Pair.trace_sqcomm (p : Pair s t a b) (h : Commute ((a*b)^2) a) : HasPath S := by
  apply p.right_inv.trace_squares hc vt
  rw [inv_inv, show a⁻¹*b⁻¹ = a⁻¹*(a*b)⁻¹*a by group]
  have e : (a⁻¹*(a*b)⁻¹*a)^2 = ((a*b)^2)⁻¹ := by
    calc
      _ = a⁻¹*((a*b)^2)⁻¹*a := by rw [pow_two,pow_two];group
      _ = _ := by rw [mul_assoc,h.inv_left.eq,inv_mul_cancel_left]
  rw [e,mul_inv_cancel]

theorem Pair.trace_a (p : Pair s t a b) (h : a*b*a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^4 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c := (Commute.refl (a*b)).pow_right 4
  rw [rel] at c
  apply p.trace_comm hc vt
  have e := c.inv_right.eq
  rw [inv_inv] at e
  exact mul_right_cancel (b := b) (by rw [e,← mul_assoc])

theorem Pair.trace_b (p : Pair s t a b) (h : a*b*a*b*a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b*a := by
    apply mul_inv_eq_one.mp
    simpa only [pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv,show a⁻¹*b⁻¹=(b*a)⁻¹ by group,← rel]
  exact ((Commute.refl _).pow_left 3).inv_left.eq

theorem Pair.trace_c (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹*a*b⁻¹=1) : HasPath S := by
  have eq : (a*b)^2 = ((a*b⁻¹)^2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [pow_two,mul_assoc] using h)
  have c : Commute ((a*b)^2) (a*b⁻¹) := by rw [eq]; exact ((Commute.refl _).pow_left 2).inv_left
  have d := (Commute.refl (a*b)).pow_left 2
  have cb : Commute ((a*b)^2) b := by
    have e := d.inv_right.mul_right c
    have id : (a*b)⁻¹*(a*b⁻¹) = b := by
      calc
        _ = b⁻¹*b⁻¹ := by group
        _ = _ := by simpa using cube_mul (show (b⁻¹)^3=1 by rw [inv_pow,p.bcube,inv_one])
    rwa [id] at e
  apply p.trace_sqcomm hc vt
  simpa using d.mul_right cb.inv_right

theorem Pair.trace_81 (p : Pair s t a b)
    (h : a*b*a*b⁻¹*a⁻¹*b*a⁻¹*b⁻¹=1) : HasPath S := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  have rel : y⁻¹*x⁻¹*y*x⁻¹*x⁻¹ = 1 := by
    calc
      _ = b⁻¹*a*b*(a⁻¹*a⁻¹)*(b*b)*a⁻¹*b*a⁻¹ := by unfold x y; group
      _ = b⁻¹*(a*b*a*b⁻¹*a⁻¹*b*a⁻¹*b⁻¹)*b := by
        have i : a⁻¹*a⁻¹=a := by simpa using
          (cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]))
        rw [i,cube_mul p.bcube];group
      _ = 1 := by rw [h];group
  have eq : y⁻¹*x*y=(x^2)⁻¹ := by
    have t : y⁻¹*x⁻¹*y=x^2 := by
      apply mul_inv_eq_one.mp
      rw [pow_two,mul_inv_rev x x,← mul_assoc]
      exact rel
    rw [← t];group
  apply p.trace_normal hc vt
  apply (Subgroup.normalizer _).inv_mem_iff.mp
  apply conjugate_normal
  change y⁻¹*x*(y⁻¹)⁻¹ ∈ Subgroup.zpowers x
  rw [inv_inv,eq]
  exact (Subgroup.zpowers x).inv_mem ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _)

end
end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical IsMulCommutative

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro G grp fin S hc vt s t ne all _ hs ht h
  have P : Two.Pair s t (s:G) (t:G) :=
    ⟨ne,all,rfl,rfl,by rw [← hs,pow_orderOf_eq_one],by rw [← ht,pow_orderOf_eq_one]⟩
  obtain ⟨ab,h⟩ := h
  have inside {i j : S} {a b : G} (p : Two.Pair i j a b) (ha : a ∈ commutator G) :
      Two.HasPath S := by
    have q : b*a*b⁻¹ ∈ commutator G := (inferInstance : (commutator G).Normal).conj_mem _ ha b
    have r := setLike_mul_comm ha q
    apply p.trace_81 hc vt
    calc
      _ = a * (b*a*b⁻¹) * a⁻¹ * (b*a*b⁻¹)⁻¹ := by group
      _ = 1 := by rw [r,mul_inv_cancel_right,mul_inv_cancel]
  rcases h with three|m|m|m|m
  · exact Third.metabelian P hc vt hs ht three
  · exact inside P m
  · exact inside P.flip m
  · exact Third.path_small P hc vt m
  · exact Third.path_small P.right_inv hc vt (by simpa using m)
end
