import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1
open Finset OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical

def H1 : Prop :=
  ∀ (V:Type)[Fintype V][LinearOrder V](G:SimpleGraph V)[DecidableRel G.Adj]
 (A:Finset V)(t:ℕ),
 let d:=fun (S:Finset V) x=>∑ y∈S,if G.Adj x y then 1 else 0
 let e:=fun S=>∑ x∈S,d S x
 let a:=A.card
 (∀ x,d univ x=8) → Fintype.card V+1=2*a → 11≤a → a≤29 → t≤1 →
 e A+10+2*t=6*a → (∀ k≤3,∀ S:Finset V,S.card=a+k → e S≤e A+10*k) →
 (∃ c,IsInternal G c) ∨
 (∀ S:Finset V,a≤S.card+5→S.card<a→e S+12+2*t≤6*S.card) ∧
 (∀ B:Finset V,B.card=a+3→e B=e A+30→
  let l:=fun x=>x∈B ∧ d B x=6
  ∀ i j x y,l i→l j→l x→l y→G.Adj i j→G.Adj i x→G.Adj i y→G.Adj j x→G.Adj j y→x=y)

def H2 : Prop :=
  ∀ (V:Type)[Fintype V][LinearOrder V](G:SimpleGraph V)[DecidableRel G.Adj]
 (A:Finset V)(t:ℕ),
 let d:=fun (S:Finset V) x=>∑ y∈S,if G.Adj x y then 1 else 0
 let e:=fun S=>∑ x∈S,d S x
 let a:=A.card
 let ok:=fun (j:ℕ)(H:Finset V)(f:ℕ→V)=>
  let b:=(0x516a53dd45a8cf750aa33bd42a1cef4528b9d850a0e76056839f91986b5c182939f05492a7c4562a97000a0c66016831f905a387e1924a9f905aa87e4692ae711593a7c06646df11993b7c8691ee7004a0c760928b1f850a0cf646626d710a9a5de42a4e77860a4f5c1924a77851a1e76416a31f86593a7e1928b9f8a0a4f7c4561397009a0d7e1c2939f9159aa7c416931f8a49aa7e4268b5f90a9a9de4664bf5915a8e7e426a65f861a1d7e816ab1f864a2dde8662ed7115a2ef645687bd8a496b7c1966e1f90a98dde342a3f5909a8d7e426aa5f870a4d7e456a3bd91598fc634666df074969de3526adf01982b5c4660ed7090a8ed60564ab586492b5e18656d70a49ab5e28656df091a1fd60664af586492b9e06649d786191b5e18283d7894aaed61964ed7864a2f5e1d25ad791993bd64568ebd91593ad64666af581492a564269a5f909a397e1964ee7919937d62926ae78a199b5e291a9d79199a7d62526ab586496b9c14687b58a0a8f5e >>> (30*j))*32+31
  H.card=a+3 ∧ e H=e A+30 ∧ Set.InjOn f ↑(range 7) ∧
  ∀ x<7,f x∈H ∧ d H (f x)=5+(b >>> (21+2*x))%4 ∧
  ∀ y<x,b.testBit (x*(x-1)/2+y)=true ↔ G.Adj (f x) (f y)
 (∀ x,d univ x=8) → Fintype.card V+1=2*a → 11≤a → a≤29 → t≤1 →
 e A+10+2*t=6*a → (∀ k≤3,∀ S:Finset V,S.card=a+k → e S≤e A+10*k) →
 (∀ S:Finset V,a≤S.card+5→S.card<a→e S+12+2*t≤6*S.card) →
 (∀ B:Finset V,B.card=a+3→e B=e A+30→
  let l:=fun x=>x∈B ∧ d B x=6
  ∀ i j x y,l i→l j→l x→l y→G.Adj i j→G.Adj i x→G.Adj i y→G.Adj j x→G.Adj j y→x=y) →
 let c:=fun (S:Finset V)=>∑ x∈S,d Sᶜ x
 let r:=fun (S:Finset V)=>∃ T⊆S,T.Nonempty ∧ ∀ x∈T,4≤d T x
 let p:=fun (S:Finset V) x=>x∈S ∧ r S ∧ r (S.erase x)ᶜ
 let h:=fun S x=>p S x ∧ ∀ T y,p T y→c S≤c T
 (∃ X x,(h X x ∧ ∀ T y,h T y→X.card≤T.card) ∧ X.card=a ∧ c X=c A) →
 (∃ c,IsInternal G c) ∨ ∃ j<98,∃ H f,ok j H f

def H3 : Prop :=
  ∀ (V:Type)[Fintype V][LinearOrder V](G:SimpleGraph V)[DecidableRel G.Adj]
 (A:Finset V)(t:ℕ),
 let d:=fun (S:Finset V) x=>∑ y∈S,if G.Adj x y then 1 else 0
 let e:=fun S=>∑ x∈S,d S x
 let a:=A.card
 let ok:=fun (j:ℕ)(H:Finset V)(f:ℕ→V)=>
  let b:=(0x516a53dd45a8cf750aa33bd42a1cef4528b9d850a0e76056839f91986b5c182939f05492a7c4562a97000a0c66016831f905a387e1924a9f905aa87e4692ae711593a7c06646df11993b7c8691ee7004a0c760928b1f850a0cf646626d710a9a5de42a4e77860a4f5c1924a77851a1e76416a31f86593a7e1928b9f8a0a4f7c4561397009a0d7e1c2939f9159aa7c416931f8a49aa7e4268b5f90a9a9de4664bf5915a8e7e426a65f861a1d7e816ab1f864a2dde8662ed7115a2ef645687bd8a496b7c1966e1f90a98dde342a3f5909a8d7e426aa5f870a4d7e456a3bd91598fc634666df074969de3526adf01982b5c4660ed7090a8ed60564ab586492b5e18656d70a49ab5e28656df091a1fd60664af586492b9e06649d786191b5e18283d7894aaed61964ed7864a2f5e1d25ad791993bd64568ebd91593ad64666af581492a564269a5f909a397e1964ee7919937d62926ae78a199b5e291a9d79199a7d62526ab586496b9c14687b58a0a8f5e >>> (30*j))*32+31
  H.card=a+3 ∧ e H=e A+30 ∧ Set.InjOn f ↑(range 7) ∧
  ∀ x<7,f x∈H ∧ d H (f x)=5+(b >>> (21+2*x))%4 ∧
  ∀ y<x,b.testBit (x*(x-1)/2+y)=true ↔ G.Adj (f x) (f y)
 (∀ x,d univ x=8) → Fintype.card V+1=2*a → 11≤a → a≤29 → t≤1 →
 e A+10+2*t=6*a → (∀ k≤3,∀ S:Finset V,S.card=a+k → e S≤e A+10*k) →
 (∀ S:Finset V,a≤S.card+5→S.card<a→e S+12+2*t≤6*S.card) →
 (∀ B:Finset V,B.card=a+3→e B=e A+30→
  let l:=fun x=>x∈B ∧ d B x=6
  ∀ i j x y,l i→l j→l x→l y→G.Adj i j→G.Adj i x→G.Adj i y→G.Adj j x→G.Adj j y→x=y) →
 ∀ j<98,∀ H f,ok j H f→(∀ i<min j 94,∀ K g,¬ok i K g)→
 Set.InjOn f ↑(range 9)→
 let R:=fun i=>H \ (range i).image f
 let l:=fun i x=>∑ h∈range i,if G.Adj (f h) x then 2^h else 0
 let q:=fun i x=>if d (R i) x≤3 then l i x else 2^i
 let k:=fun i=>l i (f i)+2^i*d (R i) (f i)
 (∀ i,7 ≤ i → i < 9 → f i∈R i ∧ ∀ y∈R i,q i (f i)≤q i y)→
 let v:=(j*16384+k 7)*16384+k 8
 0≤v→v<26306674688→∃ c,IsInternal G c

lemma extend_two {V : Type} [Fintype V] [LinearOrder V] (H : Finset V) (f : ℕ → V)
    (size : 9 ≤ H.card) (inj : Set.InjOn f ↑(range 7))
    (q : ℕ → (ℕ → V) → V → ℕ)
    (respects : ∀ i g g', (∀ j < i, g j=g' j) → ∀ x, q i g x=q i g' x) :
    ∃ g : ℕ → V, Set.InjOn g ↑(range 9) ∧ (∀ i<7,g i=f i) ∧
    ∀ i,7 ≤ i → i < 9 → g i ∈ H \ (range i).image g ∧
      ∀ y∈H \ (range i).image g,q i g (g i)≤q i g y := by
  suffices h : ∀ k : ℕ, k ≤ 2 →
      ∃ g : ℕ → V, Set.InjOn g ↑(range (7+k)) ∧ (∀ i<7,g i=f i) ∧
      ∀ i,7 ≤ i → i < 7+k → g i ∈ H \ (range i).image g ∧
        ∀ y∈H \ (range i).image g,q i g (g i)≤q i g y from h 2 le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨f,inj,fun _ _ => rfl,fun _ _ _ => by omega⟩
  | succ k ih =>
    intro lim
    obtain ⟨g,u,a,b⟩ := ih (by omega)
    let n := 7+k
    have z : ((range n).image g).card=n := by rw [card_image_of_injOn u,card_range]
    have y : (H \ (range n).image g).Nonempty := by
      apply sdiff_nonempty.mpr
      intro v
      have := card_le_card v
      omega
    obtain ⟨x,m,d⟩ := exists_min_image _ (q n g) y
    let r := fun i => if i=n then x else g i
    have eq (i) (h : i<n) : r i = g i := if_neg h.ne
    have ee : r n = x := if_pos rfl
    have ne (i) (h : i<n) : g i ≠ x := fun w =>
      (mem_sdiff.mp m).2 (mem_image.mpr ⟨i,mem_range.mpr h,w⟩)
    refine ⟨r,?_,fun i hi => (eq i (by omega)).trans (a i hi),?_⟩
    · intro i h j l e
      have ii := mem_range.mp h
      have jj := mem_range.mp l
      by_cases c : i=n
      · subst i
        by_contra w
        rw [ee,eq j (by omega)] at e
        exact ne j (by omega) e.symm
      by_cases t : j=n
      · subst j
        rw [ee,eq i (by omega)] at e
        exact (ne i (by omega) e).elim
      rw [eq i (by omega),eq j (by omega)] at e
      exact u (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
    intro i hi hj
    have same (j) (hj' : j < i) := eq j (by omega)
    have img : (range i).image r = (range i).image g :=
      image_congr fun j w => same j (mem_range.mp w)
    rw [img]
    simp only [respects i r g same]
    by_cases v : i=n
    · subst i
      rw [ee]
      exact ⟨m,d⟩
    rw [eq i (by omega)]
    exact b i hi (by omega)

lemma value_limit (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (∑ i ∈ range n,if P i then 2^i else 0) < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    split <;> omega

theorem main : H1 → H2 → H3 → OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1.H4 := by
  intro u v w V _ _ G _ 
  dsimp only
  intro card reg A witness
  obtain ⟨ord,bound,num,first,_⟩ := witness
  let d:=fun (S:Finset V) x=>∑ y∈S,if G.Adj x y then 1 else 0
  let e:=fun S=>∑ x∈S,d S x
  let a:=A.card
  let ok:=fun (j:ℕ)(H:Finset V)(f:ℕ→V)=>
  let b:=(0x516a53dd45a8cf750aa33bd42a1cef4528b9d850a0e76056839f91986b5c182939f05492a7c4562a97000a0c66016831f905a387e1924a9f905aa87e4692ae711593a7c06646df11993b7c8691ee7004a0c760928b1f850a0cf646626d710a9a5de42a4e77860a4f5c1924a77851a1e76416a31f86593a7e1928b9f8a0a4f7c4561397009a0d7e1c2939f9159aa7c416931f8a49aa7e4268b5f90a9a9de4664bf5915a8e7e426a65f861a1d7e816ab1f864a2dde8662ed7115a2ef645687bd8a496b7c1966e1f90a98dde342a3f5909a8d7e426aa5f870a4d7e456a3bd91598fc634666df074969de3526adf01982b5c4660ed7090a8ed60564ab586492b5e18656d70a49ab5e28656df091a1fd60664af586492b9e06649d786191b5e18283d7894aaed61964ed7864a2f5e1d25ad791993bd64568ebd91593ad64666af581492a564269a5f909a397e1964ee7919937d62926ae78a199b5e291a9d79199a7d62526ab586496b9c14687b58a0a8f5e >>> (30*j))*32+31
  H.card=a+3 ∧ e H=e A+30 ∧ Set.InjOn f ↑(range 7) ∧
  ∀ x<7,f x∈H ∧ d H (f x)=5+(b >>> (21+2*x))%4 ∧
  ∀ y<x,b.testBit (x*(x-1)/2+y)=true ↔ G.Adj (f x) (f y)

  have deg : ∀ x,d univ x=8 := by
    intro x
    have h := card x
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    simpa [d,sum_boole] using h
  have sized : Fintype.card V + 1=2*a := by omega
  have aa : 11≤a := by omega
  have top : a≤29 := by omega
  obtain ⟨t,t1,b⟩ : ∃ t:ℕ,t≤1 ∧ e A+10+2*t=6*a := by
    rcases num with z|⟨_,z⟩
    · exact ⟨1,le_rfl,by change e A+12=6*a at z;omega⟩
    · exact ⟨0,by decide,z⟩
  rcases u V G A t deg sized aa top t1 b bound with c|⟨strict,twin⟩
  · exact c
  rcases v V G A t deg sized aa top t1 b bound strict twin first with c|p
  · exact c
  have found : ∃ j:ℕ,j<98 ∧ ∃ H f,ok j H f := p
  let j := Nat.find found
  obtain ⟨small,H,f,h⟩ : j<98 ∧ ∃ H f,ok j H f := Nat.find_spec found
  have prior : ∀ i<min j 94,∀ K g,¬ok i K g := by
    intro i hi K g fg
    exact Nat.find_min found (show i<j by omega) ⟨by omega,K,g,fg⟩
  let R := fun i (g : ℕ → V) => H \ (range i).image g
  let l := fun i (g : ℕ → V) (x:V) => ∑ k∈range i,if G.Adj (g k) x then 2^k else 0
  let q := fun i (g : ℕ → V) (x:V) => if d (R i g) x≤3 then l i g x else 2^i
  have eq : ∀ i g g', (∀ k < i,g k=g' k) → ∀ x,q i g x=q i g' x := by
    intro i g g' r x
    have im : (range i).image g = (range i).image g' :=
      image_congr fun k h => r k (mem_range.mp h)
    have lt : l i g x = l i g' x := by
      apply sum_congr rfl
      intro k hk
      rw [r k (mem_range.mp hk)]
    simp only [q,lt,R,im]
  obtain ⟨g,inj,same,valid⟩ := extend_two H f (by have := h.1; omega) h.2.2.1 q eq
  have good : ok j H g := by
    refine ⟨h.1,h.2.1,inj.mono ?_,?_⟩
    · intro i hi
      exact mem_range.mpr ((mem_range.mp hi).trans (by decide : 7<9))
    intro x hx
    rw [same x hx]
    obtain ⟨m,s,adj⟩ := h.2.2.2 x hx
    exact ⟨m,s,fun y hy => by rw [same y (hy.trans hx)];exact adj y hy⟩
  have cap (x : V) (S : Finset V) : d S x ≤ 8 := by
    rw [← deg x]
    exact sum_le_sum_of_subset (subset_univ S)
  have z7 := value_limit (fun i => G.Adj (g i) (g 7)) 7
  have z8 := value_limit (fun i => G.Adj (g i) (g 8)) 8
  exact w V G A t deg sized aa top t1 b bound strict twin j small H g good prior inj valid
    (Nat.zero_le _) (by
      have a7 := cap (g 7) (H \ (range 7).image g)
      have a8 := cap (g 8) (H \ (range 8).image g)
      dsimp only [d] at a7 a8 ⊢
      omega)
end OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1
