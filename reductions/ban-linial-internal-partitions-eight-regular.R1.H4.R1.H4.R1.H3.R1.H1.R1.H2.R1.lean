import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
open Finset OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical

def H1 : Prop :=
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
 13421772800≤v→v<14227079168→∃ c,IsInternal G c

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
 ∀ j<98,∀ H f,ok j H f→(∀ i<min j 94,∀ K g,¬ok i K g)→
 Set.InjOn f ↑(range 9)→
 let R:=fun i=>H \ (range i).image f
 let l:=fun i x=>∑ h∈range i,if G.Adj (f h) x then 2^h else 0
 let q:=fun i x=>if d (R i) x≤3 then l i x else 2^i
 let k:=fun i=>l i (f i)+2^i*d (R i) (f i)
 (∀ i,7 ≤ i → i < 9 → f i∈R i ∧ ∀ y∈R i,q i (f i)≤q i y)→
 let v:=(j*16384+k 7)*16384+k 8
 14227079168≤v→v<14763950080→∃ c,IsInternal G c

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
 14763950080≤v→v<15032385536→∃ c,IsInternal G c

def H4 : Prop :=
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
 15032385536≤v→v<15569256448→∃ c,IsInternal G c

lemma split_here (v : ℕ) (lo : 13421772800≤v) (hi : v<15569256448) :
    (13421772800≤v ∧ v<14227079168) ∨ (14227079168≤v ∧ v<14763950080) ∨ (14763950080≤v ∧ v<15032385536) ∨ (15032385536≤v ∧ v<15569256448) := by omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro f1 f2 f3 f4 V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev inj pref lb ub
  rcases split_here _ lb ub with q|q|q|q
  · exact f1 V G A t h ord low high small count cap strict twin j jk H f ok prev inj pref q.1 q.2
  · exact f2 V G A t h ord low high small count cap strict twin j jk H f ok prev inj pref q.1 q.2
  · exact f3 V G A t h ord low high small count cap strict twin j jk H f ok prev inj pref q.1 q.2
  · exact f4 V G A t h ord low high small count cap strict twin j jk H f ok prev inj pref q.1 q.2
end OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
