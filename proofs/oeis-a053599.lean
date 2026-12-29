import OMAStatements.S_oeis_a053599
import Mathlib.Data.Finset.Prod

open Finset OMA.S_oeis_a053599
open scoped Classical

-- Encode both sets by their maximum v (one less for the raised set),
-- a choice m in [1,v], and the whole upper half U including v.
abbrev Data := ℕ × ℕ × Finset ℕ
def allowed (v m x : ℕ) := m ≤ x ∧ v < m+x ∧ x ≤ v

def valid (N : ℕ) : Data → Prop
  | (v,m,U) => v≤N ∧ 0<m ∧ v∈U ∧ ∀ x∈U, allowed v m x

noncomputable def packets (N) := (((range (N+1)) ×ˢ (range (N+1)) ×ˢ (range (N+1)).powerset)).filter (valid N)

theorem packet {N v m U} : (v,m,U) ∈ packets N ↔ valid N (v,m,U) := by
  rw [packets,mem_filter,and_iff_right_iff_imp]
  rintro ⟨l,p,t,h⟩
  have := (h v t).1
  simp only [mem_product,mem_range,mem_powerset]
  exact ⟨by omega,by omega,fun x hx => mem_range.mpr (by have := (h x hx).2.2; omega)⟩

def B : Data → Finset ℕ
  | (_,m,U) => insert m (U.image Nat.succ)

theorem bCount (N) : (packets N).card = b (N+1) := by
  apply card_bij (fun t _ => B t)
  · rintro ⟨v,m,U⟩ g
    obtain ⟨l,p,t,h⟩ := packet.mp g
    have q := (h v t).1
    have e (x) (u : x ∈ B (v,m,U)) : m≤x ∧ x≤v+1 ∧ (m≠x → v+1<m+x) := by
      simp only [B,mem_insert,mem_image] at u
      rcases u with rfl|⟨y,w,rfl⟩
      · omega
      obtain ⟨_,_,_⟩ := h y w
      omega
    exact mem_filter.mpr ⟨mem_powerset.mpr fun x u => mem_Icc.mpr (by have := e x u; omega),
      m,mem_insert_self _ _,v+1,mem_insert_of_mem (mem_image_of_mem _ t),by omega,e⟩
  · rintro ⟨v,m,U⟩ g ⟨w,k,V⟩ f e
    obtain ⟨_,_,t,h⟩ := packet.mp g
    obtain ⟨_,_,s,r⟩ := packet.mp f
    have a : m=k := by
      have u : m∈B (w,k,V) := e ▸ (show m∈B (v,m,U) from mem_insert_self _ _)
      have z : k∈B (v,m,U) := e.symm ▸ (show k∈B (w,k,V) from mem_insert_self _ _)
      simp only [B,mem_insert,mem_image] at u z
      rcases u with u|⟨x,y,q⟩
      · exact u
      rcases z with z|⟨i,j,b⟩
      · exact z.symm
      have := (h i j).1
      have := (r x y).1
      omega
    subst k
    have z : U=V := by
      ext x
      have q := Finset.ext_iff.mp e (x+1)
      simp [B] at q
      by_cases b : x+1=m
      · exact iff_of_false (fun g => by have := (h x g).1; omega) (fun f => by have := (r x f).1; omega)
      simpa [b] using q
    subst V
    have := (h w s).2.2
    have := (r v t).2.2
    congr 1
    omega
  · intro S g
    obtain ⟨r,m,p,L,t,l,h⟩ := mem_filter.mp g
    have q := mem_Icc.mp (mem_powerset.mp r p)
    have d := mem_Icc.mp (mem_powerset.mp r t)
    obtain _|v := L
    · omega
    let U := (range (v+1)).filter fun i => i+1 ∈ S ∧ m<i+1
    have u (i) : i∈U ↔ i≤v ∧ i+1∈S ∧ m<i+1 := by simp [U,Nat.lt_succ_iff]
    refine ⟨(v,m,U),packet.mpr ⟨by omega,by omega,(u v).mpr ⟨le_rfl,t,l⟩,?_⟩,?_⟩
    · intro i a
      obtain ⟨_,b,c⟩ := (u i).mp a
      have := (h _ b).2.2 c.ne
      unfold allowed; omega
    ext x
    simp only [B,mem_insert,mem_image,u]
    constructor
    · rintro (rfl|⟨i,⟨_,b,_⟩,rfl⟩)
      · exact p
      exact b
    intro y
    obtain ⟨_,_,_⟩ := h x y
    exact or_iff_not_imp_left.mpr fun z => ⟨x-1,⟨by omega,by rwa [Nat.sub_add_cancel (by omega)],by omega⟩,by omega⟩

-- The parity of the endpoint sum records which side m is on.
def axis (v m : ℕ) := if 2*m ≤ v+1 then 2*(v+1-m) else 2*m-1
def index (v d : ℕ) := if d%2=0 then v+1-d/2 else (d+1)/2

theorem axis_ok {v m : ℕ} (p : 0<m) (l : m≤v) :
    v<axis v m ∧ axis v m≤2*v ∧ index v (axis v m)=m ∧
      ∀ x, allowed v m x ↔ axis v m ≤ 2*x ∧ x≤v := by
  unfold index axis allowed
  split <;> split <;> refine ⟨by omega,by omega,by omega,fun x => by omega⟩

def A : Data → Finset ℕ
  | (v,m,U) => U ∪ U.image (axis v m - ·)

theorem endpoints {v m U N} (h : valid N (v,m,U)) :
    v ∈ A (v,m,U) ∧ axis v m - v ∈ A (v,m,U) ∧
      ∀ x∈A (v,m,U), axis v m-v ≤ x ∧ x≤v ∧ axis v m-x ∈ A (v,m,U) ∧
        (axis v m≤2*x → x∈U) := by
  obtain ⟨_,p,t,r⟩ := h
  obtain ⟨l,b,_,q⟩ := axis_ok p (r v t).1
  refine ⟨mem_union_left _ t,mem_union_right _ (mem_image_of_mem _ t),fun x u => ?_⟩
  rcases mem_union.mp u with u|u
  · obtain ⟨_,_⟩ := (q x).mp (r x u)
    exact ⟨by omega,by omega,mem_union_right _ (mem_image_of_mem _ u),fun _ => u⟩
  obtain ⟨y,w,rfl⟩ := mem_image.mp u
  obtain ⟨_,_⟩ := (q y).mp (r y w)
  exact ⟨by omega,by omega,mem_union_left _ (by rwa [Nat.sub_sub_self (by omega)]),
    fun t => by rwa [show axis v m-y=y by omega]⟩

theorem aCount (N) : (packets N).card = a N := by
  apply card_bij (fun t _ => A t)
  · rintro ⟨v,m,U⟩ h
    obtain ⟨z,f,r⟩ := endpoints (packet.mp h)
    obtain ⟨l,p,t,q⟩ := packet.mp h
    have := (axis_ok p (q v t).1).1
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,axis v m-v,f,v,z,fun x u => ?_⟩
    · intro x u
      obtain ⟨_,_,_⟩ := r x u
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨i,j,s,_⟩ := r x u
    exact ⟨i,j,by rwa [Nat.sub_add_cancel (by omega)]⟩
  · rintro ⟨v,m,U⟩ h ⟨w,k,V⟩ g e
    have b := endpoints (packet.mp h)
    obtain ⟨l,p,t,q⟩ := packet.mp h
    obtain ⟨z,f,r⟩ := endpoints (packet.mp g)
    obtain ⟨_,j,x,y⟩ := packet.mp g
    rw [e] at b
    have lt := axis_ok p (q v t).1
    have gt := axis_ok j (y w x).1
    have v₁ := (b.2.2 _ z).2.1
    have v₂ := (r _ b.1).2.1
    have m₁ := (b.2.2 _ f).1
    have m₂ := (r _ b.2.1).1
    have d := lt.1
    have a := gt.1
    have vw : w=v := by omega
    subst w
    have c : axis v m=axis v k := by omega
    have u : m=k := by rw [← lt.2.2.1,← gt.2.2.1,c]
    subst k
    suffices U=V by rw [this]
    ext i
    exact ⟨fun s => (r _ (e ▸ (show i∈A (v,m,U) from mem_union_left _ s))).2.2.2
      ((lt.2.2.2 i).mp (q i s)).1,fun s => (b.2.2 _ (mem_union_left _ s)).2.2.2
      ((gt.2.2.2 i).mp (y i s)).1⟩
  · intro S h
    obtain ⟨r,u,p,v,t,q⟩ := mem_filter.mp h
    have l := (mem_Icc.mp (mem_powerset.mp r p)).1
    have b := (mem_Icc.mp (mem_powerset.mp r t)).2
    have a := (q v t).1
    let m := index v (u+v)
    have g : 0<m ∧ m≤v ∧ axis v m=u+v := by
      unfold m axis index
      split_ifs <;> omega
    have d := (axis_ok g.1 g.2.1).2.2.2
    rw [g.2.2] at d
    let U := S.filter fun i => u+v≤2*i
    refine ⟨(v,m,U),packet.mpr ⟨b,g.1,mem_filter.mpr ⟨t,by omega⟩,?_⟩,?_⟩
    · intro i e
      obtain ⟨y,w⟩ := mem_filter.mp e
      exact (d i).mpr ⟨w,(q i y).2.1⟩
    ext i
    simp only [A,U,mem_union,mem_image,mem_filter,g.2.2]
    constructor
    · rintro (⟨s,_⟩|⟨y,⟨s,_⟩,rfl⟩)
      · exact s
      exact (q y s).2.2
    intro s
    obtain ⟨_,_,e⟩ := q i s
    by_cases z : u+v≤2*i
    · exact .inl ⟨s,z⟩
    exact .inr ⟨_,⟨e,by omega⟩,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a053599.main := by
  have z (n) (l : n≤1) : b n = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    rintro S h ⟨x,p,y,t,q,_⟩
    have := mem_Icc.mp (mem_powerset.mp h p)
    have := mem_Icc.mp (mem_powerset.mp h t)
    omega
  exact ⟨z 0 (by decide),z 1 le_rfl,fun n => (bCount (n+1)).symm.trans (aCount _)⟩
