import OMAStatements.S_mo_424343
-- Earlier partial proof by: gemini-4-neon-xhigh
open OMA.S_mo_424343
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal
namespace Mirror
abbrev I := Fin 240
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  deriving DecidableEq

def dot (r s : Row) :=
  r.a*s.a + r.b*s.b + r.c*s.c + r.d*s.d + r.e*s.e + r.f*s.f + r.g*s.g + r.h*s.h

def raw (i : I) : Row :=
  ⟨(((1575900646600567799636779487837403941602318031167174957970648398918913967835279178606181888958343232533817323158427075502948807852617807552530918241380788614581419875783022050857300340052319583802827134217701880084187 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((1575900646600567799636779487837403941602318031167174956973965958281651999951520451412949164077535332295616967094037725666434354637972686177533293189729593716311482005540357016519642980087342653688467490633084371318491 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((1575900646600567799636779487837403940453221412092438447379279431149392847053441120416886576471941830984501040223290510714604296989299126860906911303841525982366123340657080528816665328464974780451345989877458646447835 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((1575900646600567799636456045893311587742683903799461010619840333771629046419413132316925614966676419327686043255441197949839778533259581431708061006534371313407695956910037387358351621742929115596271215462278811727579 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((1575900646578341038484601727123566913512217090676478324206333128907425011972487088247400355560401444057175679264535843876204721275653023561316726712165906737528341061644581944489643802969732834764039423909792443569883 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((1575527743449958638109162732177360648573574140628769857475256657851894795879396763111089190954598459647659926771619503176415659415545423800173519046475348983668358447710280111674776103063890599835817275285851429253723 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((48862080797857636243866386330266136312851680945464992199615692015455485087076435717764287921665648982729716624640714263343431090650424353419648251504580249311321919001625948425824837395975448212021025044837379650251 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ),
  (((350200216728626208395641938141442921621806065094876763015456712343615126728263227011163500874162083574874773248791305671182370297278324127554254699568042055832584266573806551600596689172309114234373883521569613780555 : ℕ) >>> (3*i.val)) % 8 : ℕ) - (2:ℤ)⟩
def col (i : I) := ((8445938809879981793554952338426345802229109015358490731131267532356650230278550030930746905390342617595573618625067526580296284608061655452035057211819886738511553033747018435451908776718981905995892221827007898077439253605903038329388552237779672108547259418189914856929586074402724617682 : ℕ) >>> (4*i.val)) % 16
def pair (i j : I) : ℤ := dot (raw i) (raw j)
def edge (i j : I) : Prop := pair i j = 4
instance edge_dec (i j : I) : Decidable (edge i j) := Int.decEq _ 4


def total (r : Row) := r.a+r.b+r.c+r.d+r.e+r.f+r.g+r.h

def dbl (r : Row) (k : ℤ) : Row := ⟨2*r.a+k,2*r.b+k,2*r.c+k,2*r.d+k,2*r.e+k,2*r.f+k,2*r.g+k,2*r.h+k⟩

def half (r : Row) : Row := ⟨r.a/2,r.b/2,r.c/2,r.d/2,r.e/2,r.f/2,r.g/2,r.h/2⟩

def index (r : Row) : ℕ :=
  if r.a.natAbs=1 then
    (64 * (if r.a < 0 then 1 else 0))+(32 * (if r.b < 0 then 1 else 0))+(16 * (if r.c < 0 then 1 else 0))+(8 * (if r.d < 0 then 1 else 0))+(4 * (if r.e < 0 then 1 else 0))+(2 * (if r.f < 0 then 1 else 0))+(1 * (if r.g < 0 then 1 else 0))
  else
    128+
    (if 0 ≠ r.a ∧ 0 ≠ r.b then 0+(if r.a<0 then 2 else 0)+(if r.b<0 then 1 else 0) else 0)+
    (if 0 ≠ r.a ∧ 0 ≠ r.c then 4+(if r.a<0 then 2 else 0)+(if r.c<0 then 1 else 0) else 0)+
    (if 0 ≠ r.a ∧ 0 ≠ r.d then 8+(if r.a<0 then 2 else 0)+(if r.d<0 then 1 else 0) else 0)+
    (if 0 ≠ r.a ∧ 0 ≠ r.e then 12+(if r.a<0 then 2 else 0)+(if r.e<0 then 1 else 0) else 0)+
    (if 0 ≠ r.a ∧ 0 ≠ r.f then 16+(if r.a<0 then 2 else 0)+(if r.f<0 then 1 else 0) else 0)+
    (if 0 ≠ r.a ∧ 0 ≠ r.g then 20+(if r.a<0 then 2 else 0)+(if r.g<0 then 1 else 0) else 0)+
    (if 0 ≠ r.a ∧ 0 ≠ r.h then 24+(if r.a<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)+
    (if 0 ≠ r.b ∧ 0 ≠ r.c then 28+(if r.b<0 then 2 else 0)+(if r.c<0 then 1 else 0) else 0)+
    (if 0 ≠ r.b ∧ 0 ≠ r.d then 32+(if r.b<0 then 2 else 0)+(if r.d<0 then 1 else 0) else 0)+
    (if 0 ≠ r.b ∧ 0 ≠ r.e then 36+(if r.b<0 then 2 else 0)+(if r.e<0 then 1 else 0) else 0)+
    (if 0 ≠ r.b ∧ 0 ≠ r.f then 40+(if r.b<0 then 2 else 0)+(if r.f<0 then 1 else 0) else 0)+
    (if 0 ≠ r.b ∧ 0 ≠ r.g then 44+(if r.b<0 then 2 else 0)+(if r.g<0 then 1 else 0) else 0)+
    (if 0 ≠ r.b ∧ 0 ≠ r.h then 48+(if r.b<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)+
    (if 0 ≠ r.c ∧ 0 ≠ r.d then 52+(if r.c<0 then 2 else 0)+(if r.d<0 then 1 else 0) else 0)+
    (if 0 ≠ r.c ∧ 0 ≠ r.e then 56+(if r.c<0 then 2 else 0)+(if r.e<0 then 1 else 0) else 0)+
    (if 0 ≠ r.c ∧ 0 ≠ r.f then 60+(if r.c<0 then 2 else 0)+(if r.f<0 then 1 else 0) else 0)+
    (if 0 ≠ r.c ∧ 0 ≠ r.g then 64+(if r.c<0 then 2 else 0)+(if r.g<0 then 1 else 0) else 0)+
    (if 0 ≠ r.c ∧ 0 ≠ r.h then 68+(if r.c<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)+
    (if 0 ≠ r.d ∧ 0 ≠ r.e then 72+(if r.d<0 then 2 else 0)+(if r.e<0 then 1 else 0) else 0)+
    (if 0 ≠ r.d ∧ 0 ≠ r.f then 76+(if r.d<0 then 2 else 0)+(if r.f<0 then 1 else 0) else 0)+
    (if 0 ≠ r.d ∧ 0 ≠ r.g then 80+(if r.d<0 then 2 else 0)+(if r.g<0 then 1 else 0) else 0)+
    (if 0 ≠ r.d ∧ 0 ≠ r.h then 84+(if r.d<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)+
    (if 0 ≠ r.e ∧ 0 ≠ r.f then 88+(if r.e<0 then 2 else 0)+(if r.f<0 then 1 else 0) else 0)+
    (if 0 ≠ r.e ∧ 0 ≠ r.g then 92+(if r.e<0 then 2 else 0)+(if r.g<0 then 1 else 0) else 0)+
    (if 0 ≠ r.e ∧ 0 ≠ r.h then 96+(if r.e<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)+
    (if 0 ≠ r.f ∧ 0 ≠ r.g then 100+(if r.f<0 then 2 else 0)+(if r.g<0 then 1 else 0) else 0)+
    (if 0 ≠ r.f ∧ 0 ≠ r.h then 104+(if r.f<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)+
    (if 0 ≠ r.g ∧ 0 ≠ r.h then 108+(if r.g<0 then 2 else 0)+(if r.h<0 then 1 else 0) else 0)

def basics (i : I) : Prop := pair i i = 8 ∧ index (raw i) = i.val ∧
    raw i = dbl (half (raw i)) ((raw i).a%2) ∧
    total (half (raw i)) = 2*(total (half (raw i))/2)
instance b_dec (i : I) : Decidable (basics i) := by unfold basics; infer_instance

theorem small240 (P : I → Prop) [DecidablePred P]
    (h : (List.range 240).all (fun n => decide (P ⟨n%240,Nat.mod_lt _ (by decide)⟩)) = true) :
    ∀ i, P i := by
  intro i
  have k := of_decide_eq_true ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt))
  simpa [Nat.mod_eq_of_lt i.isLt] using k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def basic : ∀ i, basics i := small240 basics (by decide +kernel)

theorem pair_integral (i j : I) : ∃ z : ℤ, pair i j = 4*z := by
  let x := half (raw i)
  let y := half (raw j)
  let k := (raw i).a%2
  let l := (raw j).a%2
  have hx : raw i = dbl x k := (basic i).2.2.1
  have hy : raw j = dbl y l := (basic j).2.2.1
  have ha : total x = 2*(total x/2) := (basic i).2.2.2
  have hb : total y = 2*(total y/2) := (basic j).2.2.2
  refine ⟨dot x y + l*(total x/2) + k*(total y/2) + 2*k*l,?_⟩
  unfold pair
  rw [hx,hy]
  unfold total at *
  simp only [dot, dbl]
  linear_combination 2*l*ha + 2*k*hb

noncomputable section

def vector (r : Row) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![r.a/2,r.b/2,r.c/2,r.d/2,r.e/2,r.f/2,r.g/2,r.h/2]

def root (i : I) := vector (raw i)

theorem vec_inner (r s : Row) : ⟪vector r,vector s⟫ = (dot r s : ℤ) / (4:ℝ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ,vector,dot]
  ring

theorem root_norm (i : I) : ‖root i‖^2 = 2 := by
  rw [← real_inner_self_eq_norm_sq,root,vec_inner,← pair,(basic i).1]
  norm_num

theorem root_inj : Function.Injective root := by
  intro i j he
  have h : raw i = raw j := by
    have he0 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 0) he
    have he1 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 1) he
    have he2 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 2) he
    have he3 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 3) he
    have he4 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 4) he
    have he5 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 5) he
    have he6 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 6) he
    have he7 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 7) he
    simp [root, vector] at he0 he1 he2 he3 he4 he5 he6 he7
    generalize raw i = u at *
    generalize raw j = v at *
    cases u; cases v
    simp_all
  exact Fin.ext ((basic i).2.1.symm.trans (h ▸ (basic j).2.1))

theorem root_alt {i j : I} (hne : i ≠ j) : edge i j ∨ ⟪root i,root j⟫ ≤ 0 := by
  obtain ⟨k,hk⟩ := pair_integral i j
  have h : ⟪root i,root j⟫ = k := by
    rw [root, root, vec_inner,← pair,hk]; push_cast; ring
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (root_inj.ne hne))
  have hs := sq_pos_of_pos hp
  rw [norm_sub_sq_real,root_norm,root_norm,h] at hs
  have hlt : k < 2 := by exact_mod_cast (show (k:ℝ) < 2 by linarith)
  by_cases h1 : k=1
  · left; unfold edge; omega
  · right; rw [h]; exact_mod_cast (show k ≤ 0 by omega)
end

def nodes : ℕ → List I
  | 0 => [14, 15, 70, 89, 123, 138, 170, 181, 211]
  | 1 => [44, 45, 71, 108, 113, 130, 134, 185, 207, 214]
  | 2 => [0, 19, 34, 35, 133, 187, 194, 225]
  | 3 => [5, 64, 65, 72, 74, 104, 157, 162, 193, 202, 217, 224]
  | 4 => [9, 17, 66, 96, 107, 112, 164, 188, 189, 191, 212]
  | 5 => [61, 125, 143, 148, 153, 203, 227]
  | 6 => [105]
  | 7 => [147]
  | 8 => [161]
  | 9 => [3]
  | 10 => [73]
  | 11 => [90]
  | 12 => [75]
  | _ => []

def ban : ℕ → List ℕ
  | 2 => [0,1]
  | 5 => [3,4]
  | 6 | 7 | 8 => [2,6,7,8]
  | 9 | 10 | 11 => [5,9,10,11]
  | 12 => [2,5]
  | _ => []

def hub (k : ℕ) : I := (nodes k).headD 0
def triple (i : I) : ℕ × I × I × I :=
  ⟨((2963224489602337448701448661112132392487283891314039860167353772312674264272577857899909669455877036463620868985930002643486351952754520275025980 : ℕ) >>> (2*i.val)) % 4,
  (⟨(((71606666488202648178474873684633650921415603379170695195853992124652715911669306841058865721951226663283174590446821128159608467019510795017795096661392771710139117727545964356875217279320998724675318917776544734828519692934740801171244711826943875417555525167064142569810353275693952256522661661970372125602027659996754361636706920882235735150079353411235097537018849816021536826097371595143555878347138905759982064737482669008894330535523174606731580103541523390552574102715486404100193552847857680079631063255291499638253404724678912572845631923115951750316833728267508778240 : ℕ) >>> (8*i.val)) % 256)%240, Nat.mod_lt _ (by decide)⟩ : I),
  (⟨(((39708263688373910914130436573497574443831099447559813098364317686788157775776824954150730356120764891075258873668689684945153568356143785132564737017650090980080233609346654939940078828838064426814636420182439241960187799021429450251228795445869421307237795393921707293490905029692395517526925262456764913223607136946509612612193537186787674878931343961543426209680722460360929088284458612131413000516651573972010023507605984588179901123223919569782070160524457978500468307628643708740915073809991872487054608959851354209015905077292160383925854297139336205255694790604869470464 : ℕ) >>> (8*i.val)) % 256)%240, Nat.mod_lt _ (by decide)⟩ : I),
  (⟨(((22812087725730827405103426451277928753702464162373757983865147057964590978391381707960644905109543250250667029997610100334018277268084012679425065292024055766232855326108020651212775514616736190906812692390891309217364468466097181935300955772953613784039071546757138424712990622451292537686179963232846481686456031353495749246837901762002024999832271762236265577044100038863167618544903915063953482530636406259940449960677229513119069048036918127810481309263043797336648842754580278866173321964491802347700949150888783866580810206005472293071329142269828838213201818112195074304 : ℕ) >>> (8*i.val)) % 256)%240, Nat.mod_lt _ (by decide)⟩ : I)⟩
def sees (i j : I) (k : ℕ) : Prop := col j = k ∧ edge i j
instance sees_dec (i j : I) (k : ℕ) : Decidable (sees i j k) := by unfold sees; infer_instance

def witness (i : I) : Prop :=
  let t := triple i
  (t.1=0 ∨ t.1=3) ∧ (6≤col i → col i<9 → t.1=3) ∧
  (9≤col i → col i<12 → t.1=0) ∧
  sees i t.2.1 t.1 ∧ sees i t.2.2.1 (t.1+1) ∧ sees i t.2.2.2 (t.1+2)
instance witness_dec (i : I) : Decidable (witness i) := by unfold witness; dsimp only; infer_instance

def grid (i : I) : Prop :=
  col i ≤ 13 ∧ (col i<13 → i ∈ nodes (col i)) ∧
  (∀ k ∈ ban (col i), ∀ j ∈ nodes k, ¬edge i j) ∧
  (6≤col i → col i≠12 → witness i) ∧
  (6≤col i → col i<12 → edge 75 i)
instance grid_dec (i : I) : Decidable (grid i) := by unfold grid; infer_instance

set_option maxHeartbeats 1500000 in
theorem blocks (P : I → Prop)
    (h0 : ∀ j : Fin 20, P ⟨0+j.val,by omega⟩)
    (h20 : ∀ j : Fin 20, P ⟨20+j.val,by omega⟩)
    (h40 : ∀ j : Fin 20, P ⟨40+j.val,by omega⟩)
    (h60 : ∀ j : Fin 20, P ⟨60+j.val,by omega⟩)
    (h80 : ∀ j : Fin 20, P ⟨80+j.val,by omega⟩)
    (h100 : ∀ j : Fin 20, P ⟨100+j.val,by omega⟩)
    (h120 : ∀ j : Fin 20, P ⟨120+j.val,by omega⟩)
    (h140 : ∀ j : Fin 20, P ⟨140+j.val,by omega⟩)
    (h160 : ∀ j : Fin 20, P ⟨160+j.val,by omega⟩)
    (h180 : ∀ j : Fin 20, P ⟨180+j.val,by omega⟩)
    (h200 : ∀ j : Fin 20, P ⟨200+j.val,by omega⟩)
    (h220 : ∀ j : Fin 20, P ⟨220+j.val,by omega⟩)
    : ∀ i, P i := by
  intro i
  by_cases t0 : i.val < 20
  · have he : i = (⟨0+ (i.val-0),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h0 ⟨i.val-0,by omega⟩)
  by_cases t20 : i.val < 40
  · have he : i = (⟨20+ (i.val-20),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h20 ⟨i.val-20,by omega⟩)
  by_cases t40 : i.val < 60
  · have he : i = (⟨40+ (i.val-40),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h40 ⟨i.val-40,by omega⟩)
  by_cases t60 : i.val < 80
  · have he : i = (⟨60+ (i.val-60),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h60 ⟨i.val-60,by omega⟩)
  by_cases t80 : i.val < 100
  · have he : i = (⟨80+ (i.val-80),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h80 ⟨i.val-80,by omega⟩)
  by_cases t100 : i.val < 120
  · have he : i = (⟨100+ (i.val-100),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h100 ⟨i.val-100,by omega⟩)
  by_cases t120 : i.val < 140
  · have he : i = (⟨120+ (i.val-120),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h120 ⟨i.val-120,by omega⟩)
  by_cases t140 : i.val < 160
  · have he : i = (⟨140+ (i.val-140),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h140 ⟨i.val-140,by omega⟩)
  by_cases t160 : i.val < 180
  · have he : i = (⟨160+ (i.val-160),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h160 ⟨i.val-160,by omega⟩)
  by_cases t180 : i.val < 200
  · have he : i = (⟨180+ (i.val-180),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h180 ⟨i.val-180,by omega⟩)
  by_cases t200 : i.val < 220
  · have he : i = (⟨200+ (i.val-200),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h200 ⟨i.val-200,by omega⟩)
  by_cases t220 : i.val < 240
  · have he : i = (⟨220+ (i.val-220),by omega⟩ : I) := Fin.ext (by dsimp; omega)
    rw [he]; exact (h220 ⟨i.val-220,by omega⟩)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def grid_ok : ∀ i : I, grid i := by
  apply blocks
  all_goals decide +kernel

theorem edge_allowed {i j : I} (he : edge i j) (hj : col j < 13) :
    col j ∉ ban (col i) := fun hb => (grid_ok i).2.2.1 _ hb j ((grid_ok j).2.1 hj) he

theorem hub_col : ∀ k : Fin 13, col (hub k) = k.val := by decide +kernel

def go (i : I) (k : ℕ) : I × ℕ :=
  ⟨(⟨(((1259323751893259066956957369330833216466206600499050735561220112955304948428527991680082520037438008815527711371695807555489851190955112225706884104330898787303100266872578358242607758241702296168060388172037892904754081926396899128148465974671978841304292090499816093018723575323205161504776092942744393102270097478285368933449232118624322697153322671823832102355736859020947507414240508874935357321931215508237748981881768634588147968287404350679492082842821341322060829584648708289167247480259075721235274530522998991551580997614299551088111499102176820232126858820655446502409681442065968014809646240382008118916427051782504669521864304682444546657299905780480498250161630965090673404036714774807724774637101807898347243983336008271497839162842378702066712913837203289759304784309188218381958609160368026969826902284992479653755126833437775550193145512922602853054122631576173731948517607209169525170534708507895573015155590361200088112811587024782899315358250411551423625807612267373856647867446741930455407769935134428579288403217325008632093361555833259133298992706606142415840662896290591288221911049420586475623595758753052411174588465356463659771426952892119179103341827172304485227816382267750696861332675362595558403536851544018559228917302166183024521043396377614095036378685057965982348522697171470318857066759380711623626950812847690183175496372608931801937525470142644471885476642420650303490510699223663212348559628529357507479424058049840750316931377837189690074008817415804321773853709428904966940988660048268629819643034342256794759709878183553127959055213999644960642923351522175285613804483641404285816552505965363290521468928 : ℕ) >>> (8*(i.val*3+k%3))) % 256)%240, Nat.mod_lt _ (by decide)⟩ : I),
  ((13141598237476321787001689511895083544390753587432011039702610753366972903694740293671003124029217972788179361130494338784636236605730089130166558095702083146642087145194350731141109081626882208326316133558943845279684000474122988051682568995029768152830361063782560989801193696364384318310859059638955598075087738468830843743592374530918674641904421134918211353925120736658464454112282621357518633352962720076574111830666187228260591809981136430778121487006645751601337074953651472689244879620954206290836440689831090219377402807079721149721320507742345162817117331562436790821205913608678480169092451831532347015895776343354422661061240333994461878720891915657870435183485171197160608354013341098145420451749210331914215108044019469807206238054524359283716829162802389663440277779152744661495829985441698389022046957862912 : ℕ) >>> (4*(i.val*3+k%3))) % 16⟩
def side (k : ℕ) := if k < 3 then 3 else 0
def first (i : I) (k : ℕ) := hub (if col i < 3 then col i else k)
def climb (i : I) (k : ℕ) : Prop :=
  i = first i k ∨ (sees i (go i k).1 k ∧ (go (go i k).1 (col i)).2 < (go i k).2)

instance climb_dec (i : I) (k : ℕ) : Decidable (climb i k) := by unfold climb; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def climbs : ∀ i : I, col i < 6 → ∀ j : Fin 3, climb i (side (col i)+j.val) := by
  apply blocks
  all_goals decide +kernel

def adjust (r s : Row) (k : ℤ) : Row :=
  ⟨r.a-k*s.a,r.b-k*s.b,r.c-k*s.c,r.d-k*s.d,r.e-k*s.e,r.f-k*s.f,r.g-k*s.g,r.h-k*s.h⟩
def simpIdx : Fin 8 → I := ![63,128,130,158,182,202,218,230]
def high : I := 236

def packet : Fin 8 → ℕ := ![
  88759018178287571785755093363374421238112465050384570017979089051708447436799651778051408337589411063598454025477131326019101973187369416146944221863435036698377991771270939419402227941065894663776260193543668566500313659527128295411590294172330562387027131563608596559979021897543622161968717771515431298829731700643243791624356795872165176263854646990753169386498061326250480169110222188682315119711543066494841177597716743670872951969517909897706609687755693191793326350326984060563666640738190050984408240294095805567177533906688481009415874595334628664953232799721726252440,
  89010710832726081258207695087766453073629556791391768623964036641463781225319539999760816729146042662139856895288843475399930256946480439637739063061006094341978254167237961971569841528281181252026029349773020233434964426284795781878661250398821913249760514597115631718859643562910211823754141049794053126584341331204540884641275111440847643374675546262784127907618779564065083514251986903463865169876635393406697738345457442305920449581877982773859910601702693636943619813433659366970000384247124365675859298921092576105817936473722288403453482230466678165765997465612058780000,
  89010710832726081258207695087766453073629556791391768623964036641463781225319539999760816729146042662139856895288843475399930256946480439637739063299606027542391854075725737640255673386166009134816543682293081954297018880242996823490211058934104482582969646893874554347718758617765306414514705213051610796747818651059110214048864120756940307174019978530323195187700192801393220511733379238961904514507875006474721964459963147005592640923552674855104401669817878843612264720552000061625445259738837347710920259077467133489760133458146356413635717398944660607309044185403870019840,
  89010710832726081258207695087766453073629556791391768623964036641463781225319539999760816729146039174891505750657892885845885902643396845972287138555482437084003103279220796990445941445430422718891036012707093322189987468502385966410339369106547478730975613294253778760779618428124784844964593309331993814971610704990644573582840724539460074073095140076642230026719294920664055245192605124282152243123654916564419721327413813724190051768533013231380847848366815500247679312005309221909635204285707103489141909598671467279496408962654453595274063565398589722951961621951615729920,
  89010710832726081258207695087766453073629556791391768623963087322165406317346514587281485010432931835856132255671765608499491139843114814262926459957051936803962892151623511211809863058472463705029712837663115796766908641187721645424737498235880404592654603760462517882159245869699337090828262102256941247843713958157732777507790812469413828087512585450970597745125783500563705397362818111891182316211094841595887382390151632085399155591150116922585853639468390045991982300280966938438105940581334266648904349633389487379184354913074556165177583654655359170440711237782116368640,
  89010710832726081258207695087710043455892375837067651901939796541741666205248462907161557156195351320554466176841695920818791749581578059134415541512856958608666804408329648143832565976718704412642393312795299471373294881467343095164501625073239037262235809861106077731253174212754014193219296339567249548777376554317674692351789461422246396990792656851480986440863782087833830387495737557935841723497961315851545875182149277474763550026726120010425583967527910345919649463727190301649491060959973293215458728418578122761312284236388974722277074257896338695830610045434134135040,
  89010710832032365403745319103621503982337660327172011476464047388892179583712982821104709583833305656813218016515876999339312866413353472715853518066814768629565370025691311680581512299001348300532672410758700945336106459281166354158621164578914297433300983865482896498327127623421522993371215082814451504456417454747487177003258555036491852895972814783450579453992797393576799637624261595479667136133695234938893915081787184596267642477302340585315934092245683423958262513100106568567437190740647997274467732601004347105799393573277938121576330714120715228202945865931943051520,
  87520967379603496855248529921862029397274094909694954513223591917711044309237853330217864990580116700337327066240964281994139888171087788730707725822985143436156188177161773936619484601111578631339241791250266623996848873526656119744790680115786239712758050321191252925278222602428391422503934791290626981057466998587158522308487783983985230133902385124385633037522395808086661500682908808440027330378943700018629576368399553988988832038149766886017377091764654563300660919936442743830100422982996129487878244789164619847448586716747871604718337694988708995684950021598842257920]
def reflected (i : I) (j : Fin 8) : I :=
  ⟨((packet j >>> (8*i.val)) % 256)%240, Nat.mod_lt _ (by decide)⟩
def permOK (i : I) (j : Fin 8) :=
  pair i (simpIdx j) ≤ 0 ∨ raw (reflected i j) = adjust (raw i) (raw (simpIdx j)) (pair i (simpIdx j) / 4)
instance permOK_dec (i : I) (j : Fin 8) : Decidable (permOK i j) := by unfold permOK; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
def perm_ok : ∀ i : I, ∀ j : Fin 8, permOK i j := by
  apply blocks
  all_goals decide +kernel

noncomputable section
abbrev D := EuclideanSpace ℝ (Fin 8)
def weight : Fin 8 → Row := ![
  ⟨0,0,0,0,0,0,0,4⟩,⟨1,1,1,1,1,1,1,5⟩,⟨-1,1,1,1,1,1,1,7⟩,
  ⟨0,0,2,2,2,2,2,10⟩,⟨0,0,0,2,2,2,2,8⟩,⟨0,0,0,0,2,2,2,6⟩,
  ⟨0,0,0,0,0,2,2,4⟩,⟨0,0,0,0,0,0,2,2⟩]
def dual (j : Fin 8) := vector (weight j)

theorem dualPair (i j : Fin 8) :
    ⟪root (simpIdx i),dual j⟫ = if i=j then (1:ℝ) else 0 := by
  have he : ∀ i j : Fin 8, dot (raw (simpIdx i)) (weight j) = if i=j then 4 else 0 := by
    decide +kernel
  rw [root,dual,vec_inner,he]
  split <;> norm_num

theorem dualBound (i : Fin 8) : ‖dual i‖ ≤ ⟪root high,dual i⟫ := by
  have he : ∀ j : Fin 8, 0 ≤ dot (raw high) (weight j) ∧
    4 * dot (weight j) (weight j) ≤ dot (raw high) (weight j)^2 := by decide +kernel
  rw [dual,root,vec_inner]
  have h0 : (0:ℝ) ≤ (dot (raw high) (weight i) : ℝ) := by exact_mod_cast (he i).1
  have h1 : 4*(dot (weight i) (weight i):ℝ) ≤ (dot (raw high) (weight i):ℝ)^2 :=
    by exact_mod_cast (he i).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,vec_inner]
  linarith

theorem decomp (x : D) : ∑ i, ⟪root (simpIdx i),x⟫ • dual i = x := by
  have hi : LinearIndependent ℝ dual := by
    rw [Fintype.linearIndependent_iff]
    intro g h j
    have he := congrArg (fun z : D => ⟪root (simpIdx j),z⟫) h
    simpa [inner_sum,real_inner_smul_right,dualPair] using he
  let b := basisOfLinearIndependentOfCardEqFinrank hi
    (by simp)
  have he : ∑ i, b.repr x i • dual i = x := by
    simpa [b] using b.sum_repr x
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  have heq := congrArg (fun z : D => ⟪root (simpIdx i),z⟫) he
  simp [inner_sum,real_inner_smul_right,dualPair] at heq
  rw [heq]

def wallPoly := {x : D | ∀ i, ⟪root i,x⟫ ≤ 1}
theorem wall_closed : IsClosed wallPoly := by
  rw [show wallPoly = ⋂ i, {x | ⟪root i,x⟫ ≤ 1} by ext; simp [wallPoly]]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem reflect_vec (r s : Row) (k : ℤ) :
    vector (adjust r s k) = vector r - (k:ℝ) • vector s := by
  ext i
  fin_cases i <;> simp [vector,adjust] <;> ring

theorem reflect_root (i : I) (j : Fin 8)
    (hp : raw (reflected i j) = adjust (raw i) (raw (simpIdx j)) (pair i (simpIdx j) / 4)) :
    root (reflected i j) =
      root i - ⟪root i,root (simpIdx j)⟫ • root (simpIdx j) := by
  change vector (raw (reflected i j)) = _
  rw [hp,reflect_vec,root,root,vec_inner,← pair]
  obtain ⟨k,hk⟩ := pair_integral i (simpIdx j)
  rw [hk,Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
  push_cast
  ring_nf

theorem wall_norm (hp : ∀ i j, permOK i j) (x : D) (hx : x ∈ wallPoly) : ‖x‖ ≤ 1 := by
  let v := ∑ i, dual i
  have hc : IsCompact (wallPoly ∩ sphere 0 ‖x‖) :=
    (isCompact_sphere _ _).inter_left wall_closed
  obtain ⟨y,⟨hy,he⟩,hm⟩ := hc.exists_isMaxOn
    ⟨x,hx,by simp⟩ (show Continuous (fun z : D => ⟪v,z⟫) by fun_prop).continuousOn
  have hn : ‖y‖ = ‖x‖ := by simpa [mem_sphere] using he
  have hf (j : Fin 8) : 0 ≤ ⟪root (simpIdx j),y⟫ := by
    by_contra hlt
    let a := root (simpIdx j)
    let w := y - ⟪a,y⟫ • a
    have hw : w ∈ wallPoly ∩ sphere 0 ‖x‖ := by
      constructor
      · intro i
        unfold w a
        rw [inner_sub_right,real_inner_smul_right,mul_comm]
        rcases hp i j with hneg|hpos
        · have hn : ⟪root i,root (simpIdx j)⟫ ≤ 0 := by
            rw [root,root,vec_inner,← pair]
            exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (by norm_num)
          exact (sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos hn
            (show ⟪root (simpIdx j),y⟫ ≤ 0 from (lt_of_not_ge hlt).le))).trans (hy i)
        · have hl := hy (reflected i j)
          rw [reflect_root i j hpos,inner_sub_left,real_inner_smul_left] at hl
          exact hl
      · rw [mem_sphere,dist_zero_right,← hn]
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        unfold w
        rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
          real_inner_smul_right,real_inner_comm y a,show ‖a‖^2 = 2 from root_norm _]
        ring
    have ht : ⟪v,w⟫ ≤ ⟪v,y⟫ := hm hw
    have ha : ⟪v,a⟫ = 1 := by
      rw [real_inner_comm]
      simp [v,a,inner_sum,dualPair]
    unfold w at ht
    rw [inner_sub_right,real_inner_smul_right,ha] at ht
    change ¬0 ≤ ⟪a,y⟫ at hlt
    linarith
  rw [← hn, ← decomp y]
  refine (norm_sum_le _ _).trans ?_
  have hy' := hy high
  calc
    _ ≤ ∑ i, ⟪root high,⟪root (simpIdx i),y⟫ • dual i⟫ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf i),real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (dualBound i) (hf i)
    _ ≤ 1 := by rw [← inner_sum,decomp]; exact hy'

theorem taper (hp : ∀ i j, permOK i j) (c : D) (hc : c ∈ wallPoly) :
    ∃ r > (0:ℝ), ∀ x ∈ wallPoly, dist x c < r → r * dist x c ≤ 1-‖x‖^2 := by
  have hn : ∀ᶠ z in 𝓝 c, ∀ i, ⟪root i,c⟫ < 1 → ⟪root i,z⟫ ≤ 1 := by
    rw [eventually_all]
    intro i
    by_cases hi : ⟪root i,c⟫ < 1
    · have ht : Continuous (fun z : D => ⟪root i,z⟫) := by fun_prop
      filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hi)] with z hz _
      exact le_of_lt hz
    · exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨r/2,by positivity,?_⟩
  intro x hx hdist
  have hx' := wall_norm hp x hx
  have hc' := wall_norm hp c hc
  by_cases hxc : x=c
  · rw [hxc,dist_self]; nlinarith [norm_nonneg c]
  have hd := dist_pos.mpr hxc
  let t := r / dist x c
  let z := c + t • (x-c)
  have ht : 2 < t := (lt_div_iff₀ hd).mpr (by linarith)
  have htp : 0 < t := by linarith
  have hz : dist z c = r := by
    rw [dist_eq_norm,show z-c=t • (x-c) by unfold z; abel,norm_smul,Real.norm_eq_abs,
      abs_of_pos htp,← dist_eq_norm]
    exact div_mul_cancel₀ _ hd.ne'
  have hz' : z ∈ wallPoly := by
    intro i
    rcases (hc i).eq_or_lt with hi|hi
    · unfold z
      rw [inner_add_right,real_inner_smul_right,inner_sub_right,hi]
      linarith [mul_nonpos_of_nonneg_of_nonpos htp.le (sub_nonpos.mpr (hx i))]
    · exact he (show z ∈ closedBall c r by rw [mem_closedBall,hz]) i hi
  have hbound : ‖z‖^2 ≤ 1 := by nlinarith [wall_norm hp z hz',norm_nonneg z]
  have hsq : ‖z‖^2 = (1-t)*‖c‖^2 + t*‖x‖^2 + t*(t-1)*(dist x c)^2 := by
    unfold z
    rw [norm_add_sq_real, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
      inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm x c,dist_eq_norm,norm_sub_sq_real]
    ring
  have hstep : ‖x‖^2 + (t-1)*(dist x c)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ htp
    nlinarith only [hsq,hbound,mul_nonneg (sub_nonneg.mpr (by linarith : 1 ≤ t))
      (show 0 ≤ 1-‖c‖^2 by nlinarith [norm_nonneg c])]
  have hr' : t * dist x c = r := div_mul_cancel₀ _ hd.ne'
  nlinarith [congrArg (fun u : ℝ => u * dist x c) hr']

theorem taper_finite (hp : ∀ i j, permOK i j) :
    ∃ (S : Finset D) (C : ℝ), 1 ≤ C ∧ (∀ c ∈ S, ‖c‖ ≤ 1) ∧
      ∀ x ∈ wallPoly, ∃ c ∈ S, dist x c ≤ C * (1-‖x‖^2) := by
  classical
  have hc : IsCompact wallPoly := (isCompact_closedBall (0:D) 1).of_isClosed_subset
    wall_closed fun x hx => by rw [mem_closedBall,dist_zero_right]; exact wall_norm hp x hx
  choose r hr he using fun c : wallPoly => taper hp c c.property
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun c : wallPoly => ball c.val (r c))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr _)⟩
  obtain ⟨C,hC⟩ := (s.finite_toSet.image fun c => 1/r c).bddAbove
  refine ⟨s.image Subtype.val,max C 1,le_max_right _ _,?_,?_⟩
  · intro c h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact wall_norm hp _ z.property
  · intro x hx
    obtain ⟨c,hc',hxc⟩ := mem_iUnion₂.mp (hs hx)
    refine ⟨c,Finset.mem_image_of_mem _ hc',?_⟩
    have h1 := he c x hx hxc
    have h2 := (show 1/r c ≤ C from hC ⟨c,hc',rfl⟩).trans (le_max_left C 1)
    have h3 : 0 ≤ 1-‖x‖^2 := le_trans (mul_nonneg (hr c).le dist_nonneg) h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h3)
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (hr c)]
    linarith
end
end Mirror
open OMA.S_mo_424343
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section
namespace Mirror
def kernel (a h : ℝ) := 1 / (h-a)^7
def radial (a h d t : ℝ) : ℝ :=
  let u := h-a+t*h
  let v := t*(2+t)*d^2
  (u^7+21*u^5*v+35*u^3*v^2+7*u*v^3) / (u^2-v)^7

theorem radial_pair (a h d t : ℝ) (ht : 0 ≤ t) (hp : a < (1+t)*h + Real.sqrt (t*(2+t))*d) (hm : a < (1+t)*h - Real.sqrt (t*(2+t))*d) :
    2 * radial a h d t = kernel a ((1+t)*h + Real.sqrt (t*(2+t))*d)
      + kernel a ((1+t)*h - Real.sqrt (t*(2+t))*d) := by
  let u := h-a+t*h
  let v := Real.sqrt (t*(2+t))*d
  have hv : v^2 = t*(2+t)*d^2 := by
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have eq : (1+t)*h = u+a := by dsimp [u]; ring
  change 2 * ((u^7+21*u^5*(t*(2+t)*d^2)+35*u^3*(t*(2+t)*d^2)^2+
    7*u*(t*(2+t)*d^2)^3)/(u^2-t*(2+t)*d^2)^7) =
    1/((1+t)*h+v-a)^7+1/((1+t)*h-v-a)^7
  rw [← hv, eq, show u+a+v-a=u+v by ring, show u+a-v-a=u-v by ring]
  have h₁ : 0 < u+v := by change a < (1+t)*h+v at hp; linarith
  have h₂ : 0 < u-v := by change a < (1+t)*h-v at hm; linarith
  rw [sq_sub_sq]
  field_simp
  ring

theorem radial_zero (a h d : ℝ) : radial a h d 0 = kernel a h := by
  simp only [radial, kernel, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  field_simp

theorem radial_deriv (a h d : ℝ) (hh : a < h) :
    HasDerivAt (radial a h d)
      ((56*d^2 - 7*h*(h-a))/(h-a)^9) 0 := by
  have hu : HasDerivAt (fun t : ℝ => h-a+t*h) h 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const h).const_add (h-a))
  have hv : HasDerivAt (fun t : ℝ => t*(2+t)*d^2) (2*d^2) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' 0).const_add 2)).mul_const (d^2))
  have hn := (((hu.pow 7).add (((hu.pow 5).const_mul 21).mul hv)).add
    (((hu.pow 3).const_mul 35).mul (hv.pow 2))).add ((hu.const_mul 7).mul (hv.pow 3))
  have hd := ((hu.pow 2).sub hv).pow 7
  have h0 : h-a ≠ 0 := by linarith
  convert hn.div hd (by simp [h0]) using 1
  all_goals try rfl
  norm_num
  field_simp
  ring

structure Model (Y : Type) [TopologicalSpace Y] where
  H : Y → Y → ℝ
  one : ∀ x z, 1 ≤ H x z
  symm : ∀ x z, H x z = H z x
  self : ∀ x, H x x = 1
  triangle : ∀ x y z, H x z ≤ 2 * H x y * H y z
  local_bound : ∀ x y z (r : ℝ), 0 < r → r ≤ (1:ℝ) →
    H x y ≤ 1 + r^2/4 → H y z ≤ (1+2*r) * H x z
  cont : ∀ y, Continuous (fun x => H x y)
  compact : ∀ y r, IsCompact {x | H x y ≤ r}
  frame : Y → Fin 8 → Y → ℝ
  frame_sq : ∀ y z, ∑ i, (frame y i z)^2 = (H y z)^2 - 1
  move : Y → Fin 8 → ℝ → Y
  frame_eq : ∀ y i t z, H (move y i t) z =
    Real.sqrt (1+t^2) * H y z + t * frame y i z

variable {Y : Type} [TopologicalSpace Y] (m : Model Y)

def test (y : Y) (f : Y → ℝ) (r : ℝ) : Prop :=
  ∃ A : ℝ → ℝ, A 0 = 8 * f y ∧ HasDerivAt A r 0 ∧ ∀ t : ℝ, 0 ≤ t →
    2 * A t = ∑ i, (f (m.move y i (Real.sqrt (t*(2+t)))) +
                      f (m.move y i (-(Real.sqrt (t*(2+t))))))

theorem test_max {y : Y} {f : Y → ℝ} {r : ℝ} (h : test m y f r)
    (hf : ∀ z, f z ≤ f y) : r ≤ 0 := by
  obtain ⟨A, h0, hA, hsum⟩ := h
  have hmax : IsLocalMaxOn A (Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hle : 2*A t ≤ ∑ _i : Fin 8, (f y + f y) := by
      rw [hsum t ht]; exact Finset.sum_le_sum fun _ _ => add_le_add (hf _) (hf _)
    simp at hle
    change A t ≤ A 0
    linarith
  have hmem : (1:ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    exact convex_Ici (0:ℝ) |>.segment_subset (by simp) (by simp)
  have e := hmax.hasFDerivWithinAt_nonpos hA.hasFDerivAt.hasFDerivWithinAt hmem
  simpa using e

def traceVal (a h : ℝ) := 56 * (a*h-1)/(h-a)^9

theorem test_kernel (y z : Y) (a : ℝ) (ha : a < 1) :
    test m y (fun x => kernel a (m.H x z)) (traceVal a (m.H y z)) := by
  let h := m.H y z
  have hh : a < h := ha.trans_le (m.one y z)
  refine ⟨fun t => ∑ i, radial a h (m.frame y i z) t, ?_, ?_, ?_⟩
  · simp [radial_zero, h]
  · have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 8)))
      (fun i _ => radial_deriv a h (m.frame y i z) hh)
    convert hd using 1
    all_goals try rfl
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, m.frame_sq]
    simp only [traceVal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
    push_cast
    ring
  · intro t ht
    have hs : Real.sqrt (1+(Real.sqrt (t*(2+t)))^2) = 1+t := by
      rw [Real.sq_sqrt (by positivity), show (1:ℝ)+t*(2+t)=(1+t)^2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := ha.trans_le (m.one (m.move y i (Real.sqrt (t*(2+t)))) z)
    have hm := ha.trans_le (m.one (m.move y i (-Real.sqrt (t*(2+t)))) z)
    rw [m.frame_eq, hs] at hp
    rw [m.frame_eq, neg_sq, hs, neg_mul, ← sub_eq_add_neg] at hm
    dsimp only
    rw [m.frame_eq, m.frame_eq, neg_sq, hs, neg_mul, ← sub_eq_add_neg]
    exact radial_pair a h (m.frame y i z) t ht hp hm

theorem test_const (y : Y) (b : ℝ) : test m y (fun _ => b) 0 := by
  refine ⟨fun _ => 8*b, rfl, hasDerivAt_const _ _, ?_⟩
  intro t ht
  simp
  ring

theorem test_add {y : Y} {f g : Y → ℝ} {b c : ℝ}
    (hf : test m y f b) (hg : test m y g c) :
    test m y (fun x => f x + g x) (b+c) := by
  obtain ⟨F,hF,F',vF⟩ := hf
  obtain ⟨G,hG,G',vG⟩ := hg
  refine ⟨fun t => F t+G t, by dsimp only; rw [hF,hG,mul_add], F'.add G', ?_⟩
  intro t ht
  rw [mul_add, vF t ht, vG t ht, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem test_mul {y : Y} {f : Y → ℝ} {b : ℝ} (hf : test m y f b) (c : ℝ) :
    test m y (fun x => c * f x) (c*b) := by
  obtain ⟨F,hF,F',vF⟩ := hf
  refine ⟨fun t => c * F t, by dsimp only; rw [hF]; ring, F'.const_mul c, ?_⟩
  intro t ht
  rw [mul_left_comm, vF t ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem test_sum {ι : Type} (y : Y) (s : Finset ι) (p : ι → Y) (b : ℝ) :
    test m y (fun x => ∑ i ∈ s, (kernel (1/2) (m.H x (p i))-b))
      (∑ i ∈ s, traceVal (1/2) (m.H y (p i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using test_const m y 0
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    apply test_add m _ ih
    simpa [sub_eq_add_neg] using
      test_add m (test_kernel m y (p i) (1/2) (by norm_num)) (test_const m y (-b))

theorem kernel_pos {a h : ℝ} (hh : a < h) : 0 < kernel a h := by
  have := sub_pos.mpr hh
  unfold kernel
  positivity

theorem kernel_le {a h k : ℝ} (hh : a < h) (hk : h ≤ k) : kernel a k ≤ kernel a h := by
  exact one_div_le_one_div_of_le (pow_pos (sub_pos.mpr hh) 7)
    (pow_le_pow_left₀ (sub_pos.mpr hh).le (sub_le_sub_right hk a) _)

theorem kernel_lt {a h k : ℝ} (hh : a < h) (hk : h < k) : kernel a k < kernel a h := by
  exact one_div_lt_one_div_of_lt (pow_pos (sub_pos.mpr hh) 7)
    (pow_lt_pow_left₀ (sub_lt_sub_right hk a) (sub_pos.mpr hh).le (by decide))

theorem kernel_cont (z : Y) {a : ℝ} (ha : a < 1) :
    Continuous fun y => kernel a (m.H y z) := by
  refine continuous_const.div (((m.cont z).sub continuous_const).pow 7) ?_
  intro x
  exact pow_ne_zero _ (sub_ne_zero.mpr (ha.trans_le (m.one x z)).ne')

variable {G X : Type} [Group G] [MulAction G Y] [DecidableEq X]

structure Marking (m : Model Y) (G X : Type) [Group G] [MulAction G Y] [DecidableEq X] where
  o : Y
  iso : ∀ (g : G) (y z : Y), m.H (g • y) (g • z) = m.H y z
  finite : ∀ r, {g : G | m.H o (g • o) ≤ r}.Finite
  mark : G → X → X
  cov : ∀ (g : G) (x : X), ∃ z : X, ∃ e : Equiv.Perm X,
    ∀ k : G, mark (g*k) z = e (mark k x)
  mover : Finset G
  gap : ∀ B : Finset X, ∃ g ∈ mover, ∃ e : Equiv.Perm X,
    (∀ (k : G) (x : X), mark (g*k) x = e (mark k x)) ∧
    4 * (B ∩ B.image e).card ≤ 3 * B.card

variable {m} (s : Marking m G X)
def lump (F : Finset G) (b : ℝ) (x : Y) :=
  ∑ g ∈ F, (kernel (1/2) (m.H x (g • s.o))-b)

def labels (F : Finset G) (z : X) := F.image (fun g => s.mark g z)

def shift (g : G) (F : Finset G) := F.map (Equiv.mulLeft g).toEmbedding

theorem shift_lump (g : G) (F : Finset G) (b : ℝ) (x : Y) :
    lump s (shift g F) b (g • x) = lump s F b x := by
  unfold lump shift
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro k _
  change kernel _ (m.H _ ((g*k) • _)) - _ = _
  rw [mul_smul, s.iso]

theorem shift_labels (g : G) (F : Finset G) (z : X) (w : X) (e : Equiv.Perm X)
    (he : ∀ k : G, s.mark (g*k) w = e (s.mark k z)) :
    labels s (shift g F) w = (labels s F z).image e := by
  ext x
  simp [labels, shift]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨g⁻¹*k,hk,by rw [← he, mul_inv_cancel_left]⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨g*k,by simpa using hk,he k⟩

theorem shifted (g : G) (F : Finset G) (z : X) :
    ∃ w : X, (labels s (shift g F) w).card = (labels s F z).card := by
  obtain ⟨w,e,he⟩ := s.cov g z
  exact ⟨w, by rw [shift_labels s g F z w e he, Finset.card_image_of_injective _ e.injective]⟩

theorem local_count (x : Y) (u : ℝ) (hu : 1 ≤ u) (F : Finset G)
    (hf : ∀ g ∈ F, m.H x (g • s.o) ≤ u) :
    F.card ≤ (s.finite (2*u*u)).toFinset.card := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨g,hg⟩ := h
    have hsub : shift g⁻¹ F ⊆ (s.finite (2*u*u)).toFinset := by
      intro k hk
      obtain ⟨k,hk2,rfl⟩ := Finset.mem_map.mp hk
      rw [Set.Finite.mem_toFinset]
      change m.H s.o ((g⁻¹*k) • s.o) ≤ _
      rw [← s.iso g, ← mul_smul, mul_inv_cancel_left]
      refine (m.triangle _ x _).trans ?_
      rw [m.symm (g • s.o)]
      exact mul_le_mul (by linarith [hf g hg]) (hf k hk2)
        (by linarith [m.one x (k • s.o)]) (by linarith)
    simpa [shift] using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem lump_cont (F : Finset G) (b : ℝ) : Continuous (lump s F b) :=
  continuous_finsetSum _ fun _ _ => (kernel_cont m _ (by norm_num : (1:ℝ)/2 < 1)).sub
    continuous_const

theorem lump_test (y : Y) (F : Finset G) (b : ℝ) :
    test m y (lump s F b) (∑ g ∈ F, traceVal (1/2) (m.H y (g • s.o))) :=
  test_sum m y F (fun g => g • s.o) b

theorem trace_lower (F : Finset G) (x : Y) :
    -(56 * 2^9 * ((s.finite (2*2*2)).toFinset.card : ℝ)) ≤
      ∑ g ∈ F, traceVal (1/2) (m.H x (g • s.o)) := by
  classical
  let K := F.filter (fun g => m.H x (g • s.o) ≤ 2)
  have hc := local_count s x 2 (by norm_num) K fun _ h => (Finset.mem_filter.mp h).2
  have hd : ∀ g ∈ F, g ∉ K → 0 ≤ traceVal (1/2) (m.H x (g • s.o)) := by
    intro g hg h
    have hg' : 2 < m.H x (g • s.o) :=
      lt_of_not_ge fun h₂ => h (Finset.mem_filter.mpr ⟨hg,h₂⟩)
    exact div_nonneg (by linarith) (pow_nonneg (by linarith) _)
  calc
    _ ≤ ∑ _g ∈ K, -(56 * 2^9 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc' : (K.card : ℝ) ≤ ((s.finite (2*2*2)).toFinset.card : ℝ) := by exact_mod_cast hc
      linarith
    _ ≤ ∑ g ∈ K, traceVal (1/2) (m.H x (g • s.o)) := by
      refine Finset.sum_le_sum fun g _ => ?_
      have h := m.one x (g • s.o)
      apply (le_div_iff₀ (pow_pos (by linarith : 0 < m.H x (g • s.o)-1/2) 9)).mpr
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
        (by linarith : (1:ℝ)/2 ≤ m.H x (g • s.o)-1/2) 9
      linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) hd

theorem lump_near {F : Finset G} {b : ℝ} {y : Y} (hF : F.Nonempty)
    (hmax : ∀ x, lump s F b x ≤ lump s F b y) :
    ∃ g ∈ F, m.H y (g • s.o) ≤ 2 := by
  by_contra! h
  apply (test_max m (lump_test s y F b) hmax).not_gt
  exact Finset.sum_pos (fun g hg => by
    have := h g hg
    exact div_pos (by linarith) (pow_pos (by linarith) _)) hF

def normValue (F : Finset G) (b : ℝ) (y : Y) (z : X) :=
  lump s F b y / Real.sqrt (labels s F z).card

theorem normValue_pos {F : Finset G} (hn : F.Nonempty) {b : ℝ} {y : Y} (z : X)
    (hp : 0 < lump s F b y) : 0 < normValue s F b y z :=
  div_pos hp (Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr (hn.image _)))

theorem reduce_set {R : ℝ} (hR : 1 < R) {F : Finset G} {y : Y} {z : X}
    (hp : 0 < normValue s F (kernel (1/2) R) y z) :
    ∃ (T : Finset G) (x : Y) (w : X),
      T ⊆ (s.finite (2*R*R)).toFinset ∧ m.H x s.o ≤ R ∧
      normValue s F (kernel (1/2) R) y z ≤ normValue s T (kernel (1/2) R) x w := by
  classical
  let b := kernel (1/2) R
  let K := F.filter (fun g => m.H y (g • s.o) ≤ R)
  have hle : lump s F b y ≤ lump s K b y := by
    unfold lump
    rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro g hg hng
    have hh := lt_of_not_ge fun he => hng (Finset.mem_filter.mpr ⟨hg,he⟩)
    exact neg_nonneg.mpr (sub_nonpos.mpr (kernel_le (by linarith) hh.le))
  have hp' : 0 < lump s F b y := by
    by_contra! hc
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg _))
  have hn : K.Nonempty := by
    by_contra! he
    rw [he, show lump s ∅ b y = 0 by simp [lump]] at hle
    exact hp'.not_ge hle
  obtain ⟨g,hg⟩ := hn
  obtain ⟨w,hw⟩ := shifted s g⁻¹ K z
  refine ⟨shift g⁻¹ K,g⁻¹ • y,w,?_,?_,?_⟩
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    rw [Set.Finite.mem_toFinset]
    change m.H s.o ((g⁻¹*k) • s.o) ≤ _
    rw [← s.iso g, ← mul_smul, mul_inv_cancel_left]
    refine (m.triangle _ y _).trans ?_
    rw [m.symm (g • s.o)]
    exact mul_le_mul (by linarith [(Finset.mem_filter.mp hg).2]) (Finset.mem_filter.mp hk).2
      (by linarith [m.one y (k • s.o)]) (by linarith)
  · rw [← s.iso g, smul_inv_smul]
    exact (Finset.mem_filter.mp hg).2
  · unfold normValue
    rw [shift_lump, hw]
    have hz : (labels s K z).card ≤ (labels s F z).card :=
      Finset.card_le_card (Finset.image_mono _ (Finset.filter_subset _ _))
    refine div_le_div₀ (hp'.trans_le hle).le hle ?_ ?_
    · exact Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ((show K.Nonempty from ⟨g,hg⟩).image _))
    · exact Real.sqrt_le_sqrt (by exact_mod_cast hz)

theorem compact_range (a : Y) (R b : ℝ) (P : Finset (Finset G)) :
    IsCompact {r : ℝ | ∃ F ∈ P, ∃ x : Y, m.H x a ≤ R ∧ ∃ z : X, normValue s F b x z = r} := by
  classical
  let A (F : Finset G) := Set.range (fun z => (labels s F z).card)
  have hA (F : Finset G) : (A F).Finite := by
    refine (finite_Iic F.card).subset ?_
    rintro _ ⟨z,rfl⟩
    exact Finset.card_image_le
  have he : {r : ℝ | ∃ F ∈ P, ∃ x : Y, m.H x a ≤ R ∧ ∃ z : X, normValue s F b x z = r}
      = ⋃ F ∈ (P : Set (Finset G)), ⋃ k ∈ A F,
        (fun x => lump s F b x / Real.sqrt k) '' {x | m.H x a ≤ R} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨F,hF,x,hx,z,rfl⟩
      exact ⟨F,hF,_,⟨z,rfl⟩,x,hx,rfl⟩
    · rintro ⟨F,hF,_,⟨z,rfl⟩,x,hx,rfl⟩
      exact ⟨F,hF,x,hx,z,rfl⟩
  rw [he]
  refine (Finset.finite_toSet P).isCompact_biUnion fun F _ => (hA F).isCompact_biUnion fun k _ => ?_
  exact (m.compact a R).image ((lump_cont s F b).div_const _)

theorem get_max [Nonempty X] {R : ℝ} (hR : 1 < R) :
    ∃ F : Finset G, ∃ y : Y, ∃ z : X, 0 < normValue s F (kernel (1/2) R) y z ∧
      ∀ (T : Finset G) (x : Y) (w : X),
        normValue s T (kernel (1/2) R) x w ≤ normValue s F (kernel (1/2) R) y z := by
  classical
  let b := kernel (1/2) R
  let P := (s.finite (2*R*R)).toFinset.powerset
  obtain ⟨v⟩ := ‹Nonempty X›
  have hp : 0 < normValue s {1} b s.o v := by
    apply normValue_pos _ (Finset.singleton_nonempty _) v
    simpa only [lump, Finset.sum_singleton, one_smul, m.self, sub_pos] using
      kernel_lt (by norm_num : (1:ℝ)/2 < 1) hR
  obtain ⟨T,x,w,hT,hx,hp'⟩ := reduce_set s hR hp
  have hc := compact_range s s.o R b P
  obtain ⟨r,⟨F,hF,y,hy,z,hz⟩,hr⟩ :=
    hc.exists_isMaxOn ⟨_, T, Finset.mem_powerset.mpr hT, x,hx,w,rfl⟩ continuousOn_id
  have hbound : normValue s T b x w ≤ r := hr (a := normValue s T b x w)
    ⟨T,Finset.mem_powerset.mpr hT,x,hx,w,rfl⟩
  subst r
  have hpositive := hp.trans_le (hp'.trans hbound)
  refine ⟨F,y,z,hpositive,fun T' x' w' => ?_⟩
  by_cases h : 0 < normValue s T' b x' w'
  · obtain ⟨U,p,q,hU,hp'',hle⟩ := reduce_set s hR h
    exact hle.trans (hr (a := normValue s U b p q) ⟨U,Finset.mem_powerset.mpr hU,p,hp'',q,rfl⟩)
  · exact (not_lt.mp h).trans hpositive.le

def Peak (F : Finset G) (b : ℝ) (y : Y) (z : X) (M : ℝ) : Prop :=
  0 < M ∧ lump s F b y = M * Real.sqrt (labels s F z).card ∧
  0 < lump s F b y ∧ ∀ (T : Finset G) (x : Y) (w : X),
    lump s T b x ≤ M * Real.sqrt (labels s T w).card

theorem peak_exists [Nonempty X] {R : ℝ} (hR : 1 < R) :
    ∃ (F : Finset G) (y : Y) (z : X) (M : ℝ),
      Peak s F (kernel (1/2) R) y z M ∧ m.H y s.o ≤ 2 := by
  classical
  let b := kernel (1/2) R
  obtain ⟨F,y,z,hp,hm⟩ := get_max s hR
  let M := normValue s F b y z
  have hbound (T : Finset G) (x : Y) (w : X) :
      lump s T b x ≤ M * Real.sqrt (labels s T w).card := by
    by_cases ht : T.Nonempty
    · exact (div_le_iff₀ (Real.sqrt_pos.mpr
        (by exact_mod_cast (Finset.card_pos.mpr (ht.image (fun g => s.mark g w))) :
          (0 : ℝ) < (labels s T w).card))).mp (hm T x w)
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht, labels, lump]
  have hf : F.Nonempty := by
    by_contra! e
    simp [e,normValue,lump] at hp
  have hpos : 0 < Real.sqrt (labels s F z).card :=
    Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr (hf.image _))
  have he : lump s F b y = M * Real.sqrt (labels s F z).card :=
    (div_eq_iff hpos.ne').mp rfl
  obtain ⟨g,hg,hd⟩ := lump_near s (b := b) (y := y) hf (fun x => (hbound F x z).trans_eq he.symm)
  obtain ⟨w,hw⟩ := shifted s g⁻¹ F z
  refine ⟨shift g⁻¹ F,g⁻¹ • y,w,M,⟨hp,?_,?_,hbound⟩,?_⟩
  · rw [shift_lump,hw]; exact he
  · rw [shift_lump]; exact he.symm ▸ mul_pos hp hpos
  · rw [← s.iso g, smul_inv_smul]; exact hd

theorem peak_inside {F : Finset G} {R : ℝ} (hR : 1 < R) {y : Y} {z : X} {M : ℝ}
    (p : Peak s F (kernel (1/2) R) y z M) :
    ∀ g ∈ F, m.H y (g • s.o) ≤ R := by
  classical
  intro g hg
  by_contra! h
  have e := p.2.2.2 (F.erase g) y z
  have he : (labels s (F.erase g) z).card ≤ (labels s F z).card :=
    Finset.card_le_card (Finset.image_mono _ (Finset.erase_subset _ _))
  have hl := (e.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (by exact_mod_cast he)) p.1.le)).trans_eq p.2.1.symm
  unfold lump at hl
  rw [← Finset.add_sum_erase _ _ hg] at hl
  linarith [kernel_lt (show (1:ℝ)/2 < R by linarith) h]

def neighbor (m : Model Y) (y : Y) (i : Fin 8 × Bool) :=
  m.move y i.1 (if i.2 then 1/4 else -1/4)

theorem closer (m : Model Y) (y z : Y) {R : ℝ} (hR : 4 ≤ R)
    (h : m.H y z ≤ R) :
    ∃ i, m.H (neighbor m y i) z ≤ 31/32 * R := by
  have hs : Real.sqrt (1+((1:ℝ)/4)^2) ≤ 33/32 := by
    rw [Real.sqrt_le_iff]; norm_num
  have he (i : Fin 8) : ∃ k, m.H (neighbor m y k) z ≤ 33/32*m.H y z - |m.frame y i z|/4 := by
    have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ m.H y z by linarith [m.one y z])
    rcases le_total (m.frame y i z) 0 with hi|hi
    · refine ⟨(i,true),?_⟩
      simp only [neighbor, if_true, m.frame_eq, abs_of_nonpos hi]
      linarith
    · refine ⟨(i,false),?_⟩
      simp only [neighbor, Bool.false_eq_true, if_false, m.frame_eq, abs_of_nonneg hi]
      rw [show (-1:ℝ)/4 = -(1/4) by ring, neg_sq]
      linarith
  by_cases h2 : m.H y z < 2
  · obtain ⟨k,hk⟩ := he 0
    exact ⟨k, by linarith [abs_nonneg (m.frame y 0 z)]⟩
  have hx : ∃ i, m.H y z / 4 ≤ |m.frame y i z| := by
    by_contra! hc
    have hl : ∑ i, (m.frame y i z)^2 ≤ ∑ _i : Fin 8, (m.H y z / 4)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i).le _
    rw [m.frame_sq,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    norm_num at hl
    nlinarith
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := he i
  exact ⟨k, by linarith⟩

theorem kernel_fac {k h a c : ℝ} (hk : a < k) (hc : 0 < c) (hle : k-a ≤ c*(h-a)) :
    kernel a h ≤ c^7 * kernel a k := by
  have hh : a < h := by
    by_contra! he
    nlinarith
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hk.le) hle 7
  rw [mul_pow] at hpow
  unfold kernel
  rw [← mul_div_assoc, mul_one]
  exact (div_le_div_iff₀ (pow_pos (sub_pos.mpr hh) 7) (pow_pos (sub_pos.mpr hk) 7)).mpr
    (by simpa using hpow)

theorem peak_cost {F : Finset G} {R : ℝ} (hR : 4 ≤ R) {y : Y} {z : X} {M : ℝ}
    (p : Peak s F (kernel (1/2) R) y z M) :
    (F.card : ℝ) * kernel (1/2) R ≤ 160 * lump s F (kernel (1/2) R) y := by
  classical
  let b := kernel (1/2) R
  let r (i : Fin 8 × Bool) (g : G) :=
    kernel (1/2) (m.H (neighbor m y i) (g • s.o)) - b
  let K (i : Fin 8 × Bool) := F.filter fun g => 0 ≤ r i g
  have h1 (g : G) (hg : g ∈ F) : b / 10 ≤ ∑ i, if g ∈ K i then r i g else 0 := by
    obtain ⟨i,hi⟩ := closer m y (g • s.o) hR (peak_inside s (by linarith) p g hg)
    have hfac := kernel_fac (h := R) (a := 1/2) (c := 31/32)
      (by linarith [m.one (neighbor m y i) (g • s.o)] :
        (1:ℝ)/2 < m.H (neighbor m y i) (g • s.o)) (by norm_num) (by linarith)
    have hb : 0 < b := kernel_pos (by linarith)
    have hl : b/10 ≤ r i g := by
      unfold r b
      unfold b at hb
      linarith
    have hik : g ∈ K i := Finset.mem_filter.mpr ⟨hg,by linarith⟩
    refine le_trans (b := if g ∈ K i then r i g else 0) (by simpa [hik] using hl)
      (Finset.single_le_sum (f := fun j => if g ∈ K j then r j g else 0) ?_ (Finset.mem_univ i))
    intro j _
    split
    · next h => exact (Finset.mem_filter.mp h).2
    · exact le_rfl
  have h2 (i : Fin 8 × Bool) : (∑ g ∈ F, if g ∈ K i then r i g else 0) ≤ lump s F b y := by
    rw [← Finset.sum_filter, show F.filter (fun g => g ∈ K i) = K i from
      Finset.filter_mem_eq_inter |>.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))]
    have hc : (labels s (K i) z).card ≤ (labels s F z).card :=
      Finset.card_le_card (Finset.image_mono _ (Finset.filter_subset _ _))
    exact ((p.2.2.2 (K i) (neighbor m y i) z).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hc)) p.1.le)).trans_eq p.2.1.symm
  have h3 := Finset.sum_le_sum h1
  rw [Finset.sum_comm] at h3
  have h4 := h3.trans (Finset.sum_le_sum fun i _ => h2 i)
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h4
  change (F.card : ℝ) * b ≤ 160 * lump s F b y
  push_cast at h4
  linarith

theorem cardinal_gap (B D : Finset X) (he : D.card = B.card)
    (hg : 4 * (B ∩ D).card ≤ 3 * B.card) :
    Real.sqrt (B ∪ D).card + Real.sqrt (B ∩ D).card ≤
      1999/1000 * Real.sqrt B.card := by
  have hf := Finset.card_union_add_card_inter B D
  rw [he] at hf
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (B ∪ D).card)
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (B ∩ D).card)
  have h₃ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) B.card)
  have h₄ : 4 * ((B ∩ D).card : ℝ) ≤ 3 * B.card := by exact_mod_cast hg
  have h₅ : ((B ∪ D).card : ℝ) + (B ∩ D).card = (B.card : ℝ) + B.card := by exact_mod_cast hf
  have h₆ : Real.sqrt (B ∩ D).card ≤ 7/8 * Real.sqrt B.card := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have h₇ : Real.sqrt B.card ≤ Real.sqrt (B ∪ D).card :=
    Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_card (Finset.subset_union_left (s₁ := B) (s₂ := D)))
  have h₈ := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt B.card / 8)
    (show Real.sqrt B.card / 8 ≤ Real.sqrt (B ∪ D).card - Real.sqrt (B ∩ D).card by linarith) 2
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

theorem peak_gap {F : Finset G} {b : ℝ} {y : Y} {z : X} {M : ℝ}
    (p : Peak s F b y z M) :
    ∃ g ∈ s.mover, lump s F b (g⁻¹ • y) ≤ 999/1000 * lump s F b y := by
  classical
  obtain ⟨g,hg,e,he,hd⟩ := s.gap (labels s F z)
  let T := shift g F
  have h₁ : labels s T z = (labels s F z).image e := shift_labels s g F z z e (fun k => he k z)
  have h₂ := cardinal_gap _ _ (Finset.card_image_of_injective _ e.injective) hd
  rw [← h₁] at h₂
  have hi : labels s (F ∩ T) z ⊆ labels s F z ∩ labels s T z := by
    exact Finset.subset_inter (Finset.image_mono _ Finset.inter_subset_left)
      (Finset.image_mono _ Finset.inter_subset_right)
  have hu : labels s (F ∪ T) z = labels s F z ∪ labels s T z := Finset.image_union _ _
  have h₃ : lump s (F ∪ T) b y + lump s (F ∩ T) b y = lump s F b y + lump s T b y :=
    Finset.sum_union_inter
  have h₄ := p.2.2.2 (F ∪ T) y z
  rw [hu] at h₄
  have h₅ := (p.2.2.2 (F ∩ T) y z).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card hi))) p.1.le)
  have h₆ : lump s T b y = lump s F b (g⁻¹ • y) := by
    simpa [T] using shift_lump s g F b (g⁻¹ • y)
  refine ⟨g,hg,?_⟩
  linarith [mul_le_mul_of_nonneg_left h₂ p.1.le, p.2.1]

def delta : ℝ := 1/100000000
def eta : ℝ := delta^2/4
def aa : ℝ := 1-eta/2

theorem peak_drops {F : Finset G} {R : ℝ} (hR : 4 ≤ R) {y : Y} {z : X} {M : ℝ}
    (p : Peak s F (kernel (1/2) R) y z M)
    (w : Y) (hw : lump s F (kernel (1/2) R) w ≤ 999/1000 * lump s F (kernel (1/2) R) y)
    {x : Y} (hx : m.H x w ≤ 1 + eta) :
    lump s F (kernel (1/2) R) x ≤ 1999/2000 * lump s F (kernel (1/2) R) y := by
  have hm : ∀ g : G, kernel (1/2) (m.H x (g • s.o)) ≤
      (1+4*delta)^7 * kernel (1/2) (m.H w (g • s.o)) := by
    intro g
    have hl := m.local_bound x w (g • s.o) delta (by norm_num [delta]) (by norm_num [delta]) hx
    apply kernel_fac (by linarith [m.one w (g • s.o)]) (by norm_num [delta])
    unfold delta at *
    linarith [m.one x (g • s.o)]
  have h₁ := Finset.sum_le_sum (s := F) fun g _ => hm g
  rw [← Finset.mul_sum] at h₁
  have h₂ := peak_cost s hR p
  have hp := p.2.2.1
  unfold lump at h₂ hp hw ⊢
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h₂ hp hw ⊢
  unfold delta at h₁
  linarith

theorem aa_lt : aa < 1 := by norm_num [aa,eta,delta]

theorem peak_refine {F : Finset G} {R : ℝ} (hR : 4 ≤ R) {y : Y} {z : X} {M : ℝ}
    (p : Peak s F (kernel (1/2) R) y z M) (w : Y)
    (hw : lump s F (kernel (1/2) R) w ≤ 999/1000 * lump s F (kernel (1/2) R) y) :
    ∃ x : Y, 1+eta < m.H x w ∧ m.H x w ≤ m.H y w ∧
      lump s F (kernel (1/2) R) y / (4000 * kernel aa 1) * traceVal aa (m.H x w) ≤
        56 * 2^9 * ((s.finite (2*2*2)).toFinset.card : ℝ) := by
  let b := kernel (1/2) R
  let L := lump s F b
  let c := L y / (4000 * kernel aa 1)
  have hL (v : Y) : L v ≤ L y := (p.2.2.2 F v z).trans_eq p.2.1.symm
  have hpos : 0 < L y := p.2.2.1
  have hk := kernel_pos aa_lt
  have hc : 0 < c := by unfold c; positivity
  have hcont : Continuous fun v => L v + c * kernel aa (m.H v w) :=
    (lump_cont s F b).add (continuous_const.mul (kernel_cont m w aa_lt))
  obtain ⟨x,hx,hxmax⟩ := (m.compact w (m.H y w)).exists_isMaxOn
    ⟨y,by exact le_refl (m.H y w)⟩ hcont.continuousOn
  change m.H x w ≤ m.H y w at hx
  have hm (v : Y) : L v + c * kernel aa (m.H v w) ≤ L x + c * kernel aa (m.H x w) := by
    by_cases hv : m.H v w ≤ m.H y w
    · exact hxmax (a := v) hv
    · exact (add_le_add (hL v) (mul_le_mul_of_nonneg_left (kernel_le
        (aa_lt.trans_le (m.one y w)) (le_of_not_ge hv)) hc.le)).trans (hxmax (a := y) (by exact le_refl (m.H y w)))
  refine ⟨x,?_,hx,?_⟩
  · by_contra! he
    have hdrop : L x ≤ 1999/2000 * L y := peak_drops s hR p w hw he
    have hkx := mul_le_mul_of_nonneg_left (kernel_le aa_lt (m.one x w)) hc.le
    have hky := mul_pos hc (kernel_pos (aa_lt.trans_le (m.one y w)))
    have heq : c * kernel aa 1 = L y / 4000 := by
      unfold c; field_simp
    linarith [hm y]
  · have ht := test_max m (test_add m (lump_test s x F b)
      (test_mul m (test_kernel m x w aa aa_lt) c)) hm
    change c * _ ≤ _
    have hlow := trace_lower s F x
    linear_combination ht + hlow

theorem uniform_peak :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset G) (R : ℝ), 4 ≤ R → ∀ (y : Y) (z : X) (M : ℝ),
      Peak s F (kernel (1/2) R) y z M → m.H y s.o ≤ 2 → M ≤ C := by
  classical
  obtain ⟨D,hD⟩ := (s.mover.finite_toSet.image
    (fun g : G => 16 * m.H s.o (g⁻¹ • s.o))).bddAbove
  let T := max D 2
  let l := 56 * (aa*(1+eta)-1)/(T-aa)^9
  have ht : 1 < T := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_right _ _)
  have hl : 0 < l := div_pos (by norm_num [aa,eta,delta])
    (pow_pos (sub_pos.mpr (aa_lt.trans ht)) 9)
  let N := 56 * 2^9 * ((s.finite (2*2*2)).toFinset.card : ℝ)
  have hn : 0 ≤ N := by unfold N; positivity
  have hk := kernel_pos aa_lt
  refine ⟨(N/l+1)*(4000 * kernel aa 1),by positivity,?_⟩
  intro F R hR y z M p hy
  obtain ⟨g,hg,hw⟩ := peak_gap s p
  obtain ⟨x,hx,hxy,he⟩ := peak_refine s hR p (g⁻¹ • y) hw
  have h1 : m.H x (g⁻¹ • y) ≤ T := by
    have hj : 16 * m.H s.o (g⁻¹ • s.o) ≤ D := hD ⟨g,hg,rfl⟩
    have h2 := m.triangle s.o (g⁻¹ • s.o) (g⁻¹ • y)
    rw [s.iso,m.symm s.o y] at h2
    have h3 := m.triangle y s.o (g⁻¹ • y)
    have h4 := m.one s.o (g⁻¹ • s.o)
    have h5 := m.one s.o (g⁻¹ • y)
    apply hxy.trans
    apply le_trans _ (le_max_left _ _)
    nlinarith
  have hlow : l ≤ traceVal aa (m.H x (g⁻¹ • y)) := by
    apply div_le_div₀
    · linarith [mul_le_mul_of_nonneg_left hx.le (show 0 ≤ aa by norm_num [aa,eta,delta]),
        show 1 ≤ aa*(1+eta) by norm_num [aa,eta,delta]]
    · linarith [mul_le_mul_of_nonneg_left hx.le (show 0 ≤ aa by norm_num [aa,eta,delta])]
    · exact pow_pos (sub_pos.mpr (aa_lt.trans_le (m.one _ _))) _
    · exact pow_le_pow_left₀ (sub_nonneg.mpr (aa_lt.le.trans (m.one _ _))) (sub_le_sub_right h1 _) _
  have hb := (mul_le_mul_of_nonneg_left hlow (div_nonneg p.2.2.1.le
    (show 0 ≤ 4000 * kernel aa 1 by positivity))).trans he
  have hM : M ≤ lump s F (kernel (1/2) R) y := by
    have hne : F.Nonempty := by
      by_contra! e
      have hp := p.2.2.1
      simp [e,lump] at hp
    rw [p.2.1]
    exact le_mul_of_one_le_right p.1.le (Real.one_le_sqrt.mpr
      (by exact_mod_cast Finset.card_pos.mpr (hne.image _)))
  refine hM.trans ((div_le_iff₀ (show 0 < 4000 * kernel aa 1 by positivity)).mp ?_)
  exact ((le_div_iff₀ hl).mpr hb).trans (le_add_of_nonneg_right zero_le_one)

theorem uniform_marked_sum [Nonempty X] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Y) (z w : X) (T : Finset G),
      (∀ g ∈ T, s.mark g z = w) →
        (∑ g ∈ T, 1 / (m.H x (g • s.o))^7) ≤ C := by
  classical
  obtain ⟨C,hC,hmax⟩ := uniform_peak s
  refine ⟨2*C,by positivity,fun x z w T hm => ?_⟩
  obtain ⟨r,hr⟩ := (T.finite_toSet.image fun g => 2*m.H x (g • s.o)).bddAbove
  let R := max r 4
  have hR : 4 ≤ R := le_max_right _ _
  let b := kernel (1/2) R
  obtain ⟨F,y,v,M,p,hy⟩ := peak_exists s (by linarith : 1 < R)
  have hb := hmax F R hR y v M p hy
  have hc : (labels s T z).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a d ha hd
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    exact (hm g hg).trans (hm k hk).symm
  have ht : lump s T b x ≤ C := by
    refine (p.2.2.2 T x z).trans ((mul_le_of_le_one_right p.1.le ?_).trans hb)
    exact Real.sqrt_le_one.mpr (by exact_mod_cast hc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [lump, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  have hp : 1 ≤ m.H x (g • s.o) := m.one _ _
  have he : 2 * m.H x (g • s.o) ≤ R := le_trans (hr ⟨g,hg,rfl⟩) (le_max_left _ _)
  have hq := kernel_fac (a := 1/2) (k := m.H x (g • s.o)) (h := R) (c := 1/2)
    (by linarith) (by norm_num) (by linarith)
  have hl : 1 / m.H x (g • s.o)^7 ≤ kernel (1/2) (m.H x (g • s.o)) :=
    one_div_le_one_div_of_le (pow_pos (by linarith : 0 < m.H x (g • s.o)-1/2) 7)
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
  unfold b
  linarith [kernel_pos (by linarith : (1:ℝ)/2 < R)]

end Mirror
end
open OMA.S_mo_424343
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section
namespace Mirror

def T (x : D) := Real.sqrt (1 + ‖x‖^2)
def hyp (x y : D) := T x * T y - ⟪x, y⟫
def boost (x y : D) := y + (T y + ⟪x,y⟫ / (1+T x)) • x

theorem T_sq (x : D) : (T x)^2 = 1 + ‖x‖^2 := Real.sq_sqrt (by positivity)
theorem T_one (x : D) : 1 ≤ T x := Real.one_le_sqrt.mpr (by simp)
theorem T_gt (x : D) : ‖x‖ < T x :=
  (Real.lt_sqrt (norm_nonneg _)).mpr (by linarith)
theorem T_pos (x : D) : 0 < T x := (norm_nonneg _).trans_lt (T_gt x)
theorem T_neg (x : D) : T (-x) = T x := by simp [T]
theorem T_zero : T 0 = 1 := by simp [T]

theorem hyp_symm (x y : D) : hyp x y = hyp y x := by
  rw [hyp,hyp,real_inner_comm,mul_comm]
theorem hyp_self (x : D) : hyp x x = 1 := by
  rw [hyp,← pow_two,T_sq,real_inner_self_eq_norm_sq]; ring
theorem hyp_zero (x : D) : hyp 0 x = T x := by simp [hyp,T_zero]
theorem hyp_pos (x y : D) : 0 < hyp x y := by
  exact sub_pos.mpr ((real_inner_le_norm x y).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (T_gt x).le (T_gt y) (norm_nonneg y) (T_pos x)))

theorem T_boost (x y : D) : T (boost x y) = T x * T y + ⟪x,y⟫ := by
  have hp := hyp_pos (-x) y
  rw [hyp,T_neg,inner_neg_left,sub_neg_eq_add] at hp
  apply (sq_eq_sq₀ (T_pos _).le hp.le).mp
  rw [T_sq,boost,norm_add_sq_real,real_inner_smul_right,real_inner_comm y x,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : 0 < 1 + T x := by linarith [T_pos x]
  rw [show ‖x‖^2 = T x^2 - 1 by linarith [T_sq x], show ‖y‖^2 = T y^2 - 1 by linarith [T_sq y]]
  field_simp
  ring

theorem hyp_boost (x v z : D) : hyp (boost x v) z = T v * hyp x z - ⟪v,boost (-x) z⟫ := by
  rw [hyp,T_boost,boost,boost,hyp,inner_add_left,real_inner_smul_left,inner_add_right,
    real_inner_smul_right,inner_neg_left,inner_neg_right,T_neg,real_inner_comm v x]
  ring

theorem boost_cancel (x y : D) : boost x (boost (-x) y) = y := by
  rw [boost,T_boost,T_neg,inner_neg_left,boost,inner_neg_left,T_neg,inner_add_right,
    real_inner_smul_right,inner_neg_right,real_inner_self_eq_norm_sq,smul_neg]
  rw [add_assoc,← neg_smul,← add_smul]
  have he : -(T y + -⟪x,y⟫/(1+T x)) + (T x*T y + -⟪x,y⟫ +
      (⟪x,y⟫ + (T y + -⟪x,y⟫/(1+T x)) * -‖x‖^2)/(1+T x)) = 0 := by
    have h1 : 0 < 1 + T x := by linarith [T_pos x]
    rw [show ‖x‖^2 = T x^2 - 1 by linarith [T_sq x]]
    field_simp; ring
  rw [he,zero_smul,add_zero]

theorem T_back (x y : D) : T (boost (-x) y) = hyp x y := by
  rw [T_boost,T_neg,inner_neg_left,← sub_eq_add_neg,hyp]

theorem hyp_one (x y : D) : 1 ≤ hyp x y := T_back x y ▸ T_one (boost (-x) y)

theorem hyp_relative (x y z : D) :
    hyp x z = hyp y x * hyp y z - ⟪boost (-y) x,boost (-y) z⟫ := by
  simpa only [boost_cancel,T_back] using hyp_boost y (boost (-y) x) z

theorem norm_boost_sq (x y : D) : ‖boost (-x) y‖^2 = hyp x y ^ 2 - 1 := by
  rw [← T_back]; linarith [T_sq (boost (-x) y)]
theorem norm_boost_le (x y : D) : ‖boost (-x) y‖ ≤ hyp x y :=
  T_back x y ▸ (T_gt (boost (-x) y)).le

theorem hyp_bound (x y z : D) :
    hyp y z ≤ hyp x y * hyp x z + ‖boost (-x) y‖ * hyp x z := by
  rw [hyp_relative y x z]
  have hh := abs_real_inner_le_norm (boost (-x) y) (boost (-x) z)
  linarith [mul_le_mul_of_nonneg_left (norm_boost_le x z) (norm_nonneg (boost (-x) y)),
    neg_le_abs ⟪boost (-x) y,boost (-x) z⟫]

theorem hyp_triangle (x y z : D) : hyp x z ≤ 2 * hyp x y * hyp y z := by
  have hs := mul_le_mul_of_nonneg_right (norm_boost_le y x) (hyp_pos y z).le
  rw [hyp_symm x y]
  linarith [hyp_bound y x z]

theorem hyp_local (x y z : D) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hh : hyp x y ≤ 1+r^2/4) : hyp y z ≤ (1+2*r) * hyp x z := by
  have hl : ‖boost (-x) y‖ ≤ r := by
    apply le_of_sq_le_sq _ hr.le
    rw [norm_boost_sq]
    nlinarith [pow_le_pow_left₀ (hyp_pos x y).le hh 2,
      pow_le_pow_left₀ hr.le hr' 2, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.le hr' 2) (sq_nonneg r)]
  refine (hyp_bound x y z).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (hyp_pos x z).le

theorem hyp_cont (z : D) : Continuous (fun x => hyp x z) := by
  unfold hyp T
  fun_prop

theorem hyp_compact (z : D) (r : ℝ) : IsCompact {x | hyp x z ≤ r} := by
  refine (isCompact_closedBall (0:D) (2*T z*r)).of_isClosed_subset
    (isClosed_le (hyp_cont z) continuous_const) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  have hh := hyp_triangle 0 z x
  rw [hyp_zero,hyp_zero,hyp_symm z x] at hh
  exact (T_gt x).le.trans (hh.trans (mul_le_mul_of_nonneg_left hx
    (by linarith [T_pos z])))

def ballModel : Model D where
  H := hyp
  one := hyp_one
  symm := hyp_symm
  self := hyp_self
  triangle := hyp_triangle
  local_bound := hyp_local
  cont := hyp_cont
  compact := hyp_compact
  frame := fun y i z => -(boost (-y) z) i
  frame_sq := by
    intro y z
    simp only [neg_sq]
    rw [← norm_boost_sq,EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  move := fun y i t => boost y (EuclideanSpace.single i t)
  frame_eq := by
    intro y i t z
    rw [hyp_boost]
    simp [T,EuclideanSpace.inner_single_left, Real.norm_eq_abs, sub_eq_add_neg]

theorem hyp_dist (x y : D) : ‖x-y‖^2 = 2*(hyp x y-1)+(T x-T y)^2 := by
  rw [norm_sub_sq_real,hyp]
  nlinarith [T_sq x,T_sq y]

theorem hyp_eq_one {x y : D} (he : hyp x y = 1) : x = y := by
  have h₁ := norm_boost_sq x y
  rw [he] at h₁
  have h₂ : boost (-x) y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (boost (-x) y)])
  have h₃ := boost_cancel x y
  rw [h₂] at h₃
  simpa [boost,T_zero] using h₃
open Submodule
open scoped InnerProductSpace
abbrev tangent (e : D) : Submodule ℝ (D) := (ℝ ∙ e)ᗮ

theorem project_le (e x y : D) :
    dist ((tangent e).orthogonalProjectionOnto x) ((tangent e).orthogonalProjectionOnto y)
      ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using
    (tangent e).lipschitzWith_orthogonalProjectionOnto.dist_le_mul x y

theorem cap_project {e x y : D} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxe : dist x e ≤ 1 / 2) (hye : dist y e ≤ 1 / 2) :
    dist x y ≤ 2 * dist ((tangent e).orthogonalProjectionOnto x)
      ((tangent e).orthogonalProjectionOnto y) := by
  have h (u v : D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hv' : dist v e ≤ 1 / 2) :
      ⟪e, u - v⟫ ≤ ‖u - v‖ / 2 := by
    have h1 := real_inner_le_norm (e - v) (u - v)
    have h2 := real_inner_le_norm v u
    have h3 : ‖e - v‖ ≤ 1 / 2 := by rwa [← dist_eq_norm, dist_comm]
    rw [inner_sub_left, inner_sub_right v, real_inner_self_eq_norm_sq, hv] at h1
    rw [hv, hu] at h2
    linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (u-v))]
  have hab : |⟪e, x - y⟫| ≤ ‖x - y‖ / 2 := by
    refine abs_le.mpr ⟨?_, h x y hx hy hye⟩
    have ha := h y x hy hx hxe
    rw [norm_sub_rev, inner_sub_right] at ha
    rw [inner_sub_right]
    linarith
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖x - y‖ ≤ 2 * ‖(tangent e).starProjection (x - y)‖
  unfold tangent
  rw [starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, starProjection_unit_singleton ℝ he]
  have htri := norm_sub_norm_le (x - y) (⟪e,x-y⟫ • e)
  rw [norm_smul, he, Real.norm_eq_abs, mul_one] at htri
  linarith


theorem tdim {e : D} (he : ‖e‖ = 1) : Module.finrank ℝ (tangent e) = 7 := by
  have ht := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he]; norm_num)),
    finrank_euclideanSpace_fin] at ht
  change 1 + Module.finrank ℝ (tangent e) = 8 at ht
  omega

def surf : Measure D := μH[7]
def planeCost (e : D) : ℝ≥0∞ :=
  (2:ℝ≥0∞) ^ ((Module.finrank ℝ (tangent e)):ℝ) *
    μH[Module.finrank ℝ (tangent e)] (ball (0:tangent e) 1)

theorem cap_cost {e : D} (he : ‖e‖=1) (s : Set D) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ x ∈ s, ‖x‖ = 1 ∧ dist x e ≤ 1/2)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r) :
    surf s ≤ planeCost e * ENNReal.ofReal (r^7) := by
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let P := (tangent e).orthogonalProjectionOnto
  let f : s → tangent e := fun y => P y
  have hanti : AntilipschitzWith 2 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    obtain ⟨hu,hu'⟩ := hs u u.property
    obtain ⟨hv,hv'⟩ := hs v v.property
    rw [NNReal.coe_ofNat]
    exact cap_project he hu hv hu' hv'
  have hi : f '' univ ⊆ closedBall (P x) r := by
    rintro _ ⟨y,_,rfl⟩
    exact (project_le e y x).trans (hd y y.property _ hx)
  let d := Module.finrank ℝ (tangent e)
  have hsub := (isometry_subtype_coe (s := s)).hausdorffMeasure_image
    (d := (d : ℝ)) (Or.inl (by positivity)) univ
  rw [image_univ,Subtype.range_coe] at hsub
  have hs' : surf s = μH[d] s := by simp [surf,d,tdim he]
  rw [hs',hsub]
  refine (hanti.le_hausdorffMeasure_image (by positivity) univ).trans ?_
  refine (mul_le_mul_right (measure_mono (μ := μH[d]) hi) _).trans ?_
  rw [Measure.addHaar_closedBall μH[d] _ hr]
  simp [planeCost,d,tdim he,mul_left_comm,mul_comm]

theorem surf_cost : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : Set D, ∀ r ≥ (0:ℝ),
    (∀ x ∈ s, ‖x‖=1) → (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r) →
    surf s ≤ C * ENNReal.ofReal (r^7) := by
  classical
  obtain ⟨t, ht, hfin, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : D) 1) (show (0 : ℝ) < 1 / 2 by norm_num)
  let F := hfin.toFinset
  refine ⟨∑ e ∈ F, planeCost e, (ENNReal.sum_lt_top.mpr ?_).ne,?_⟩
  · intro i _
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num))
      measure_ball_lt_top
  intro s r hr hs hd
  have hsub : s ⊆ ⋃ e ∈ F, s ∩ ball e (1/2) := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp (hcov (show x ∈ sphere (0:D) 1 by
      rw [mem_sphere,dist_zero_right]; exact hs _ hx))
    exact mem_iUnion₂.mpr ⟨e,by simpa [F] using he,hx,hxe⟩
  rw [Finset.sum_mul]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le F _).trans ?_)
  apply Finset.sum_le_sum
  intro i hi
  have hei : ‖i‖=1 := by simpa using ht (show i ∈ t by simpa [F] using hi)
  exact cap_cost hei _ _ hr (fun x h => ⟨hs x h.1,(mem_ball.mp h.2).le⟩)
    (fun _ h _ k => hd _ h.1 _ k.1)

theorem surf_ne : surf (sphere 0 1) ≠ 0 := by
  let e : D := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let P := (tangent e).orthogonalProjectionOnto
  have hsub : ball (0:tangent e) 1 ⊆ P '' sphere (0:D) 1 := by
    intro y hy
    have hy' : ‖(y:D)‖ < 1 := by simpa [mem_ball] using hy
    let t := Real.sqrt (1-‖(y:D)‖^2)
    have ht : t^2 = 1 - ‖(y:D)‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg (y:D)])
    have hy0 : ⟪e,(y:D)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    refine ⟨(y:D)+t • e,?_,?_⟩
    · rw [mem_sphere,dist_zero_right]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_add_sq_real,norm_smul,he,real_inner_smul_right,real_inner_comm e (y:D),
        hy0,mul_one,Real.norm_eq_abs,sq_abs,ht]
      ring
    · apply Subtype.ext
      change (tangent e).starProjection _ = _
      unfold tangent
      rw [starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,
        starProjection_unit_singleton ℝ he,inner_add_right,hy0,real_inner_smul_right,
        real_inner_self_eq_norm_sq,he]
      simp
  intro h
  have hz := ((tangent e).lipschitzWith_orthogonalProjectionOnto.hausdorffMeasure_image_le
    (d := (7:ℝ)) (by norm_num) (sphere (0:D) 1))
  change μH[7] (sphere (0:D) 1) = 0 at h
  rw [h,mul_zero] at hz
  have hpos := measure_ball_pos (μH[Module.finrank ℝ (tangent e)]) (0:tangent e)
    (by norm_num : (0:ℝ) < 1)
  rw [tdim he] at hpos
  norm_num at hpos
  exact hpos.not_ge ((measure_mono hsub).trans hz)

def foot (x : D) := (T x)⁻¹ • x
def ray (u : D) (r : ℝ) := r • u

theorem foot_mul (x : D) : T x • foot x = x := by
  rw [foot,smul_smul,mul_inv_cancel₀ (T_pos x).ne',one_smul]

theorem foot_norm (x : D) : 1 - ‖foot x‖^2 = 1 / (T x)^2 := by
  have hx := T_pos x
  rw [foot,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp
  nlinarith [T_sq x]

theorem foot_lt (x : D) : ‖foot x‖ < 1 := by
  have := foot_norm x
  have := T_pos x
  nlinarith [show 0 < 1/(T x)^2 by positivity]

theorem proj_bound (x y : D) : (dist (foot x) (foot y))^2 * (T x * T y) ≤ 2*hyp x y := by
  have hx := T_pos x
  have hy := T_pos y
  have hlu : ‖foot x‖^2 ≤ 1 := by nlinarith [foot_lt x,norm_nonneg (foot x)]
  have hlv : ‖foot y‖^2 ≤ 1 := by nlinarith [foot_lt y,norm_nonneg (foot y)]
  rw [dist_eq_norm,norm_sub_sq_real]
  have hi : ⟪x,y⟫ = T x * T y * ⟪foot x,foot y⟫ := by
    calc
      _ = ⟪T x • foot x,T y • foot y⟫ := by rw [foot_mul,foot_mul]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]; ring
  rw [hyp,hi]
  linarith [mul_le_mul_of_nonneg_right (add_le_add hlu hlv) (mul_pos hx hy).le]

theorem dist_angular {u v : D} (hu : ‖u‖=1) (hv : ‖v‖=1) {r t : ℝ}
    (_hr : 1 ≤ r) (_ht : 1 ≤ t) :
    (dist u v)^2 * (r*t) ≤ 2*(hyp (ray u r) (ray v t)-1) := by
  have h₁ : T (ray u r)^2 = 1 + r^2 := by
    rw [T_sq,ray,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  have h₂ : T (ray v t)^2 = 1 + t^2 := by
    rw [T_sq,ray,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
  have hj : 1 + r*t ≤ T (ray u r) * T (ray v t) := by
    apply le_of_sq_le_sq _ (mul_pos (T_pos _) (T_pos _)).le
    rw [mul_pow,h₁,h₂]
    nlinarith [sq_nonneg (r-t)]
  have he : ⟪ray u r,ray v t⟫ = r*t*⟪u,v⟫ := by
    rw [ray,ray,real_inner_smul_left,real_inner_smul_right]; ring
  rw [dist_eq_norm,norm_sub_sq_real,hu,hv,hyp,he]
  linarith

def patch (c : D) (k : ℕ) := Real.sqrt ((k:ℝ)+1) • c
def rad (C : ℝ) (k : ℕ) := (C+1) / Real.sqrt ((k:ℝ)+1)

theorem patch_cover (x c : D) (hc : ‖c‖ ≤ 1) (C : ℝ) (hC : 1 ≤ C)
    (hx : dist (foot x) c ≤ C*(1-‖foot x‖^2)) :
    ∃ k : ℕ, dist x (patch c k) ≤ rad C k := by
  let k := ⌊‖x‖^2⌋₊
  let a := Real.sqrt ((k:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hsq : a^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hl : a ≤ T x := by
    apply le_of_sq_le_sq _ (T_pos x).le
    rw [hsq,T_sq]
    linarith [show (k:ℝ) ≤ ‖x‖^2 from Nat.floor_le (sq_nonneg _)]
  have hh : (T x)^2 < a^2+1 := by
    rw [hsq,T_sq]
    linarith [show ‖x‖^2 < (k:ℝ)+1 from Nat.lt_floor_add_one _]
  have he : T x - a ≤ 1/a := (le_div_iff₀ ha).mpr (by nlinarith [sq_nonneg (T x-a)])
  have ht := T_pos x
  refine ⟨k,(dist_triangle _ (T x • c) _).trans ?_⟩
  have h1 : dist x (T x • c) ≤ C/a := by
    have h := mul_le_mul_of_nonneg_left hx ht.le
    rw [foot_norm] at h
    have hd : dist x (T x • c) = T x * dist (foot x) c := by
      calc
        _ = dist (T x • foot x) (T x • c) := by rw [foot_mul]
        _ = _ := by rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
    rw [hd]
    refine h.trans ?_
    field_simp
    nlinarith
  have h2 : dist (T x • c) (patch c k) ≤ 1/a := by
    change dist (T x • c) (a • c) ≤ _
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hl) hc).trans he
  change _ ≤ (C+1)/a
  rw [add_div]
  exact add_le_add h1 h2

variable {ι : Type}
def cone (f : D → D) (S : Set D) :=
  {u : D | ‖u‖=1 ∧ ∃ r : ℝ, 1 ≤ r ∧ f (ray u r) ∈ S}

def distort (C : ℝ) := 4*(1+(C+1)^2)

theorem rad_nonneg {C : ℝ} (hC : 1 ≤ C) (k : ℕ) : 0 ≤ rad C k :=
  div_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem proj_enlarge {C : ℝ} (hC : 1 ≤ C) (k : ℕ) (p : D) (f : D → D)
    (hf : ∀ x y, hyp (f x) (f y) = hyp x y)
    (u : D) (hu : ‖u‖=1) (r : ℝ) (hr : 1 ≤ r)
    (h : dist (f (ray u r)) p ≤ rad C k) :
    hyp p (f 0) ≤ distort C * r := by
  have hb : dist (f (ray u r)) p ≤ C+1 := h.trans (div_le_self (by linarith)
    (Real.one_le_sqrt.mpr (by simp)))
  have hi := hyp_dist (f (ray u r)) p
  rw [← dist_eq_norm] at hi
  have hj : hyp p (f (ray u r)) ≤ 1+(C+1)^2 := by
    rw [hyp_symm]
    nlinarith [pow_le_pow_left₀ dist_nonneg hb 2,
      sq_nonneg (T (f (ray u r))-T p),sq_nonneg (C+1)]
  have hk : T (ray u r) ≤ 2*r := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [T_sq,ray,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith
  refine (hyp_triangle p (f (ray u r)) (f 0)).trans ?_
  rw [hf,hyp_symm (ray u r),hyp_zero]
  unfold distort
  linarith [mul_le_mul hj hk (T_pos _).le (by positivity)]

theorem patch_angular {C : ℝ} (hC : 1 ≤ C) (k : ℕ) (p : D) (f : D → D)
    (hf : ∀ x y, hyp (f x) (f y) = hyp x y) {u v : D}
    (hu : u ∈ cone f (closedBall p (rad C k))) (hv : v ∈ cone f (closedBall p (rad C k))) :
    dist u v ≤ (2*distort C*rad C k) / hyp p (f 0) := by
  obtain ⟨hu,r,hr,hru⟩ := hu
  obtain ⟨hv,t,ht,htv⟩ := hv
  rw [mem_closedBall] at hru htv
  have hx := proj_enlarge hC k p f hf u hu r hr hru
  have hy := proj_enlarge hC k p f hf v hv t ht htv
  have hh := hyp_pos p (f 0)
  have he := dist_angular hu hv hr ht
  have hs : dist (f (ray u r)) (f (ray v t)) ≤ 2*rad C k := by
    linarith [dist_triangle_right (f (ray u r)) (f (ray v t)) p]
  have hw := hyp_dist (f (ray u r)) (f (ray v t))
  rw [← dist_eq_norm,hf] at hw
  have hb : (dist u v)^2 * (r*t) ≤ (2*rad C k)^2 := by
    linarith [pow_le_pow_left₀ dist_nonneg hs 2,sq_nonneg (T (f (ray u r))-T (f (ray v t)))]
  have hm := mul_le_mul hx hy hh.le (hh.le.trans hx)
  apply (le_div_iff₀ hh).mpr
  have hd : 0 ≤ distort C := by unfold distort; positivity
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (rad_nonneg hC _))
  calc
    _ = dist u v ^ 2 * (hyp p (f 0) * hyp p (f 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = (dist u v ^ 2 * (r*t)) * (distort C)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by ring

theorem rad_summable (C : ℝ) (hC : 1 ≤ C) :
    Summable fun k => (2*distort C * rad C k)^7 := by
  have hp : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
  have hd : 0 < 2*distort C := by unfold distort; positivity
  refine Summable.of_nonneg_of_le (fun k => pow_nonneg (mul_nonneg hd.le
    (rad_nonneg hC _)) _) ?_ (hp.mul_left ((2*distort C*(C+1))^7))
  intro k
  change (2*distort C*((C+1)/Real.sqrt ((k:ℝ)+1)))^7 ≤ _
  rw [← mul_div_assoc,div_pow,one_div,← div_eq_mul_inv]
  have hk : 1 ≤ Real.sqrt ((k:ℝ)+1) := Real.one_le_sqrt.mpr (by simp)
  apply div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hd.le (by linarith)) _)
    (by positivity)
  calc
    _ = Real.sqrt ((k:ℝ)+1)^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
    _ ≤ _ := pow_le_pow_right₀ hk (by decide)

theorem cone_bound [Countable ι] (f : ι → D → D)
    (hf : ∀ i x y, hyp (f i x) (f i y) = hyp x y)
    (hw : ∃ B : ℝ, ∀ p : D, ∀ J : Finset ι, ∑ i ∈ J, 1/(hyp p (f i 0))^7 ≤ B)
    {S : Set D} (hc : ∃ (F : Finset D) (C : ℝ), 1 ≤ C ∧
      ∀ x ∈ S, ∃ c ∈ F, ∃ k, dist x (patch c k) ≤ rad C k) :
    (∑' i, surf (cone (f i) S)) ≠ ∞ := by
  classical
  obtain ⟨B,hB⟩ := hw
  obtain ⟨F,C,hC,hcov⟩ := hc
  obtain ⟨A,hA,hpatch⟩ := surf_cost
  let W (p : D) (i : ι) := 1 / hyp p (f i 0)^7
  have hw' (p : D) : ∑' i, ENNReal.ofReal (W p i) ≤ ENNReal.ofReal B := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => one_div_nonneg.mpr
      (pow_nonneg (hyp_pos p (f i 0)).le 7))]
    exact ENNReal.ofReal_le_ofReal (hB p s)
  let T (k : ℕ) := (2*distort C * rad C k)^7
  have hb (i : ι) : surf (cone (f i) S) ≤
      ∑ c ∈ F, ∑' k, A * ENNReal.ofReal (T k) * ENNReal.ofReal (W (patch c k) i) := by
    have hsub : cone (f i) S ⊆ ⋃ c ∈ F, ⋃ k, cone (f i) (closedBall (patch c k) (rad C k)) := by
      rintro u ⟨hu,t,ht,h⟩
      obtain ⟨c,hc,k,hk⟩ := hcov _ h
      exact mem_iUnion₂.mpr ⟨c,hc,mem_iUnion.mpr ⟨k,hu,t,ht,hk⟩⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le F _).trans ?_)
    refine Finset.sum_le_sum fun c _ => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => ?_)
    have hd : 0 ≤ 2 * distort C * rad C k :=
      mul_nonneg (by unfold distort; positivity) (rad_nonneg hC _)
    rw [mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hd 7)]
    unfold W
    rw [mul_one_div, ← div_pow]
    exact hpatch _ _ (div_nonneg hd (hyp_pos _ _).le) (fun _ h => h.1)
      fun _ h _ j => patch_angular hC k _ _ (hf i) h j
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.sum_lt_top.mpr fun c _ => ?_
  rw [ENNReal.tsum_comm]
  have hh : (∑' k, ENNReal.ofReal (T k)) ≠ ∞ :=
    ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg
      (mul_nonneg (by unfold distort; positivity) (rad_nonneg hC k)) _) (rad_summable C hC)
      |>.symm ▸ ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt (b := ∑' k, A * ENNReal.ofReal (T k) * ENNReal.ofReal B) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun k => ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hw' _) _
  · rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hA)
      (lt_top_iff_ne_top.mpr hh)) ENNReal.ofReal_lt_top

theorem rare_ae [Countable ι] {f : ι → Set D}
    (hh : (∑' i, surf (f i)) ≠ ∞) : surf {x | {i | x ∈ f i}.Infinite} = 0 := by
  classical
  apply le_antisymm _ bot_le
  refine ge_of_tendsto (ENNReal.tendsto_tsum_compl_atTop_zero hh) ?_
  apply Eventually.of_forall
  intro F
  have he : {x | {i | x ∈ f i}.Infinite} ⊆ ⋃ j : {i // i ∉ F}, f j.val := by
    intro x hx
    obtain ⟨i,hi,hf⟩ := Set.Infinite.exists_notMem_finset hx F
    exact mem_iUnion.mpr ⟨⟨i,hf⟩,hi⟩
  exact (measure_mono he).trans (measure_iUnion_le _)
end Mirror
end
open Set
namespace Mirror.Tree

def l (n : ℕ) := 2*n
def r (n : ℕ) := 2*n+1

theorem bits (x : ℕ) : (∃ n, x = l n) ∨ ∃ n, x = r n := by
  unfold l r
  by_cases h : x%2=0
  · exact Or.inl ⟨x/2,by omega⟩
  · exact Or.inr ⟨x/2,by omega⟩

def split (a b : ℕ → ℕ) (x : ℕ) :=
  if x%2=0 then a (x/2) else b (x/2)
theorem spl (a b : ℕ → ℕ) (n : ℕ) : split a b (l n) = a n := by simp [split,l]
theorem spr (a b : ℕ → ℕ) (n : ℕ) : split a b (r n) = b n := by
  unfold split r
  rw [if_neg (by omega),show (2*n+1)/2=n by omega]

abbrev Perm := Equiv.Perm ℕ
def flip : Perm where
  toFun := split r l
  invFun := split r l
  left_inv n := by rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp [spl,spr]
  right_inv n := by rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp [spl,spr]

def stretch : Perm where
  toFun := split (fun n => l (l n)) (split (fun n => l (r n)) r)
  invFun := split (split l (fun n => r (l n))) (fun n => r (r n))
  left_inv n := by
    rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩
    · simp only [spl]
    rcases bits k with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp only [spl,spr]
  right_inv n := by
    rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩
    · rcases bits k with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp only [spl,spr]
    simp only [spr]

def part (f : Perm) : Perm where
  toFun := split l (fun n => r (f n))
  invFun := split l (fun n => r (f.symm n))
  left_inv n := by rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp [spl,spr]
  right_inv n := by rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp [spl,spr]

def rest := part stretch
def other := flip * stretch⁻¹ * flip
def inside := stretch⁻¹ * rest * stretch

theorem fl (n) : flip (l n) = r n := spl _ _ _
theorem fr (n) : flip (r n) = l n := spr _ _ _
theorem al (n) : stretch (l n) = l (l n) := by
  change split (fun n => l (l n)) (split (fun n => l (r n)) r) ((l n)) = _
  simp only [spl]
theorem arl (n) : stretch (r (l n)) = l (r n) := by
  change split (fun n => l (l n)) (split (fun n => l (r n)) r) ((r (l n))) = _
  simp only [spl,spr]
theorem arr (n) : stretch (r (r n)) = r n := by
  change split (fun n => l (l n)) (split (fun n => l (r n)) r) ((r (r n))) = _
  simp only [spr]
theorem ai1 (n) : stretch⁻¹ (l (l n)) = l n := by
  change split (split l (fun n => r (l n))) (fun n => r (r n)) ((l (l n))) = _
  simp only [spl]
theorem ai2 (n) : stretch⁻¹ (l (r n)) = r (l n) := by
  change split (split l (fun n => r (l n))) (fun n => r (r n)) ((l (r n))) = _
  simp only [spl,spr]
theorem ai3 (n) : stretch⁻¹ (r n) = r (r n) := by
  change split (split l (fun n => r (l n))) (fun n => r (r n)) ((r n)) = _
  simp only [spr]
theorem hl (n) : rest (l n) = l n := by
  change split l (fun n => r (stretch n)) ((l n)) = _
  simp only [spl]
theorem hr (n) : rest (r n) = r (stretch n) := by
  change split l (fun n => r (stretch n)) ((r n)) = _
  simp only [spr]
theorem hi1 (n) : rest⁻¹ (l n) = l n := by
  change split l (fun n => r (stretch⁻¹ n)) ((l n)) = _
  simp only [spl]
theorem hi2 (n) : rest⁻¹ (r n) = r (stretch⁻¹ n) := by
  change split l (fun n => r (stretch⁻¹ n)) ((r n)) = _
  simp only [spr]
theorem bl (n) : other (l n) = l (r n) := by simp only [other,Equiv.Perm.mul_apply,fl,fr,ai3]

variable {Q : Type} [Group Q]
def rightGen (a d : Q) := d * a⁻¹ * d
def branchGen (a h : Q) := a⁻¹ * h * a
def rels (a d h : Q) : Fin 8 → Q :=
  let b := rightGen a d
  let g := branchGen a h
  ![d*d, a*d*a*b⁻¹,
    a⁻¹*g*a*(h⁻¹*g*h)⁻¹,
    b⁻¹*h*b*(h*h*g⁻¹*h⁻¹)⁻¹,
    b⁻¹*g*b*(h*g*g*h⁻¹*g⁻¹*h*g⁻¹*h⁻¹)⁻¹,
    h*d*a*(d*a*a*h⁻¹)⁻¹,
    h*d*b*a*(d*a*b*h)⁻¹,
    h*d*b*b*(d*b*h⁻¹)⁻¹]

theorem prove0 : flip * flip = 1 := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, fl, fr]
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, fl, fr]

theorem prove1 : stretch * flip * stretch = (flip * stretch⁻¹ * flip) := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, ai3]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · simp only [Equiv.Perm.mul_apply, fl, fr, arl, arr, ai1]
    · simp only [Equiv.Perm.mul_apply, fr, al, arr, ai2]

theorem prove2 : stretch⁻¹ * (stretch⁻¹ * rest * stretch) * stretch = rest⁻¹ * (stretch⁻¹ * rest * stretch) * rest := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, al, ai1, hl, hi1]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · simp only [Equiv.Perm.mul_apply, al, arl, ai1, ai2, hl, hr, hi2]
    · rcases bits n2 with ⟨n3,rfl⟩|⟨n3,rfl⟩
      · simp only [Equiv.Perm.mul_apply, arl, arr, ai2, ai3, hl, hr, hi2]
      · rcases bits n3 with ⟨n4,rfl⟩|⟨n4,rfl⟩
        · simp only [Equiv.Perm.mul_apply, al, arr, ai3, hr, hi2]
        · rcases bits n4 with ⟨n5,rfl⟩|⟨n5,rfl⟩
          · simp only [Equiv.Perm.mul_apply, arl, arr, ai3, hr, hi2]
          · simp only [Equiv.Perm.mul_apply, arr, ai3, hr, hi2]

theorem prove3 : (flip * stretch * flip) * rest * (flip * stretch⁻¹ * flip) = rest * rest * (stretch⁻¹ * rest⁻¹ * stretch) * rest⁻¹ := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, fl, fr, al, arr, ai1, ai3, hl, hi1]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · rcases bits n2 with ⟨n3,rfl⟩|⟨n3,rfl⟩
      · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, ai1, ai2, hr, hi1, hi2]
      · rcases bits n3 with ⟨n4,rfl⟩|⟨n4,rfl⟩
        · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai2, ai3, hr, hi2]
        · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai2, ai3, hr, hi2]
    · simp only [Equiv.Perm.mul_apply, fl, fr, arl, arr, ai2, ai3, hl, hr, hi2]

theorem prove4 : (flip * stretch * flip) * (stretch⁻¹ * rest * stretch) * (flip * stretch⁻¹ * flip) = rest * (stretch⁻¹ * rest * stretch) * (stretch⁻¹ * rest * stretch) * rest⁻¹ * (stretch⁻¹ * rest⁻¹ * stretch) * rest * (stretch⁻¹ * rest⁻¹ * stretch) * rest⁻¹ := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, fl, fr, al, arr, ai1, ai3, hl, hi1]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · rcases bits n2 with ⟨n3,rfl⟩|⟨n3,rfl⟩
      · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, ai1, ai2, hl, hr, hi1, hi2]
      · rcases bits n3 with ⟨n4,rfl⟩|⟨n4,rfl⟩
        · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai2, ai3, hr, hi1, hi2]
        · rcases bits n4 with ⟨n5,rfl⟩|⟨n5,rfl⟩
          · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai2, ai3, hr, hi2]
          · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai2, ai3, hr, hi2]
    · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai2, ai3, hl, hr, hi2]

theorem prove5 : rest * flip * stretch = flip * stretch * stretch * rest⁻¹ := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, fl, al, hr, hi1]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · rcases bits n2 with ⟨n3,rfl⟩|⟨n3,rfl⟩
      · simp only [Equiv.Perm.mul_apply, fl, al, arl, ai1, hr, hi2]
      · simp only [Equiv.Perm.mul_apply, fl, arl, arr, ai2, hr, hi2]
    · simp only [Equiv.Perm.mul_apply, fr, arr, ai3, hl, hi2]

theorem prove6 : rest * flip * (flip * stretch⁻¹ * flip) * stretch = flip * stretch * (flip * stretch⁻¹ * flip) * rest := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, ai3, hl, hr]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · simp only [Equiv.Perm.mul_apply, fl, fr, al, arl, arr, ai1, ai3, hr]
    · rcases bits n2 with ⟨n3,rfl⟩|⟨n3,rfl⟩
      · simp only [Equiv.Perm.mul_apply, fl, fr, arl, arr, ai1, hl, hr]
      · simp only [Equiv.Perm.mul_apply, fl, fr, al, arr, ai2, hr]

theorem prove7 : rest * flip * (flip * stretch⁻¹ * flip) * (flip * stretch⁻¹ * flip) = flip * (flip * stretch⁻¹ * flip) * rest⁻¹ := by
  ext n0
  rcases bits n0 with ⟨n1,rfl⟩|⟨n1,rfl⟩
  · simp only [Equiv.Perm.mul_apply, fl, fr, arr, ai3, hr, hi1]
  · rcases bits n1 with ⟨n2,rfl⟩|⟨n2,rfl⟩
    · rcases bits n2 with ⟨n3,rfl⟩|⟨n3,rfl⟩
      · simp only [Equiv.Perm.mul_apply, fl, fr, ai1, hl, hi2]
      · simp only [Equiv.Perm.mul_apply, fl, fr, al, ai1, ai2, hr, hi2]
    · simp only [Equiv.Perm.mul_apply, fl, fr, arl, ai2, ai3, hr, hi2]

theorem maps_rels {S : Type} [Group S] (f : Q →* S) (a d h : Q) (i : Fin 8) :
    f (rels a d h i) = rels (f a) (f d) (f h) i := by
  fin_cases i <;> simp [rels,rightGen,branchGen]

def relations : Set (FreeGroup (Fin 3)) :=
  range (rels (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 2))

abbrev Q0 := PresentedGroup relations
def a : Q0 := PresentedGroup.of 0
def d : Q0 := PresentedGroup.of 1
def h : Q0 := PresentedGroup.of 2
def b := rightGen a d
def g := branchGen a h
def sym : Fin 3 → Perm := ![stretch,flip,rest]

set_option maxHeartbeats 900000 in
theorem satisfies : ∀ x ∈ relations, FreeGroup.lift sym x = 1 := by
  rintro _ ⟨i,rfl⟩
  rw [maps_rels]
  simp only [FreeGroup.lift_apply_of,show sym 0=stretch from rfl,show sym 1=flip from rfl,show sym 2=rest from rfl]
  have hf : flip⁻¹ = flip := inv_eq_of_mul_eq_one_right prove0
  have hb : (flip * stretch⁻¹ * flip)⁻¹ = flip * stretch * flip := by
    rw [mul_inv_rev,mul_inv_rev,hf,inv_inv,mul_assoc]
  have hg : (stretch⁻¹ * rest * stretch)⁻¹ = stretch⁻¹ * rest⁻¹ * stretch := by
    rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  fin_cases i
  · exact prove0
  · exact mul_inv_eq_one.mpr prove1
  · exact mul_inv_eq_one.mpr prove2
  · have h := prove3
    rw [← hb,← hg] at h
    exact mul_inv_eq_one.mpr h
  · have h := prove4
    rw [← hb,← hg] at h
    exact mul_inv_eq_one.mpr h
  · exact mul_inv_eq_one.mpr prove5
  · exact mul_inv_eq_one.mpr prove6
  · exact mul_inv_eq_one.mpr prove7

def piQ : Q0 →* Perm := PresentedGroup.toGroup satisfies
theorem pi_a : piQ a = stretch := PresentedGroup.toGroup.of satisfies
theorem pi_d : piQ d = flip := PresentedGroup.toGroup.of satisfies
theorem pi_h : piQ h = rest := PresentedGroup.toGroup.of satisfies
theorem pi_b : piQ b = other := by simp [b,rightGen,pi_d,pi_a,other]
theorem pi_g : piQ g = inside := by simp [g,branchGen,pi_h,pi_a,inside]

theorem law (i : Fin 8) : rels a d h i = 1 := by
  have he := PresentedGroup.one_of_mem (rels := relations)
    (show rels (FreeGroup.of (0:Fin 3)) (FreeGroup.of 1) (FreeGroup.of 2) i ∈ relations from
      ⟨i,rfl⟩)
  rw [maps_rels] at he
  exact he

theorem dd : d*d = 1 := law 0
theorem ada : a*d*a = b := mul_inv_eq_one.mp (law 1)
theorem adb : a*d*b = d := by
  unfold b rightGen
  rw [← mul_assoc,← mul_assoc,mul_assoc a d d,dd]; group
theorem hda : h*d*a = d*a*a*h⁻¹ := mul_inv_eq_one.mp (law 5)
theorem hdba : h*d*b*a = d*a*b*h := mul_inv_eq_one.mp (law 6)
theorem hdbb : h*d*b*b = d*b*h⁻¹ := mul_inv_eq_one.mp (law 7)

variable {Y : Type} [MulAction Q0 Y]

def stalk (y : Y) : ℕ → Y
  | 0 => y
  | n+1 => (if (n+1)%2=0 then a else b) • stalk y ((n+1)/2)
termination_by n => n

theorem sl {y : Y} (hy : a • y=y) (n : ℕ) : stalk y (l n) = a • stalk y n := by
  cases n with
  | zero => simp [l,stalk,hy]
  | succ n =>
    have ht : l (n+1)=2*n+1+1 := by unfold l; omega
    rw [ht,stalk,if_pos (by omega),show (2*n+1+1)/2=n+1 by omega]

theorem sr (y : Y) (n : ℕ) : stalk y (r n) = b • stalk y n := by
  rw [r,stalk,if_neg (by omega),show (2*n+1)/2=n by omega]

theorem fixes_both {x : Y} (hx : h • x=x) (gx : g • x=x) :
    (h • (a • x) = a • x ∧ g • (a • x) = a • x) ∧
    (h • (b • x) = b • x ∧ g • (b • x) = b • x) := by
  have hi : h⁻¹ • x = x := inv_smul_eq_iff.mpr hx.symm
  have gi : g⁻¹ • x = x := inv_smul_eq_iff.mpr gx.symm
  have h₁ : h*a=a*g := by unfold g branchGen; group
  have h₂ : g*a=a*(h⁻¹*g*h) := by
    have e : a⁻¹*g*a=h⁻¹*g*h := mul_inv_eq_one.mp (law 2)
    rw [← e]; group
  have h₃ : h*b=b*(h*h*g⁻¹*h⁻¹) := by
    have e : b⁻¹*h*b=h*h*g⁻¹*h⁻¹ := mul_inv_eq_one.mp (law 3)
    rw [← e]; group
  have h₄ : g*b=b*(h*g*g*h⁻¹*g⁻¹*h*g⁻¹*h⁻¹) := by
    have e : b⁻¹*g*b=h*g*g*h⁻¹*g⁻¹*h*g⁻¹*h⁻¹ := mul_inv_eq_one.mp (law 4)
    rw [← e]; group
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [← mul_smul,h₁,mul_smul,gx]
  · rw [← mul_smul,h₂];simp only [mul_smul,hx,gx,hi]
  · rw [← mul_smul,h₃];simp only [mul_smul,hx,gi,hi]
  · rw [← mul_smul,h₄];simp only [mul_smul,hx,gx,hi,gi]

theorem stalk_fixed {y : Y} (ha : a • y=y) (hh : h • y=y) (n : ℕ) :
    h • stalk y n=stalk y n ∧ g • stalk y n=stalk y n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [stalk]
      exact ⟨hh,by rw [g,branchGen,mul_smul,ha,mul_smul,hh,inv_smul_eq_iff,ha]⟩
    | succ n =>
      obtain ⟨h₁,h₂⟩ := ih ((n+1)/2) (by omega)
      obtain ⟨p,q⟩ := fixes_both h₁ h₂
      rw [stalk]
      split
      · exact p
      · exact q

def place (y : Y) := splitY (stalk y) (fun n => d • stalk y n)
  where splitY (j k : ℕ → Y) (x : ℕ) := if x%2=0 then j (x/2) else k (x/2)

theorem pl (y : Y) (n : ℕ) : place y (l n) = stalk y n := by simp [place,place.splitY,l]
theorem pr (y : Y) (n : ℕ) : place y (r n) = d • stalk y n := by
  unfold place place.splitY r
  rw [if_neg (by omega),show (2*n+1)/2=n by omega]

theorem act_a {y : Y} (hy : a • y=y) (n : ℕ) :
    a • place y n = place y (piQ a n) := by
  rw [pi_a]
  rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [al,pl,pl,sl hy]
  rcases bits k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [arl,pr,pl,sl hy,sr,← mul_smul,← mul_smul,ada]
  · rw [arr,pr,pr,sr,← mul_smul,← mul_smul,adb]

theorem act_d (y : Y) (n : ℕ) : d • place y n = place y (piQ d n) := by
  rw [pi_d]
  rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [fl,pl,pr]
  · rw [fr,pr,pl,← mul_smul,dd,one_smul]

theorem act_h {y : Y} (hy : a • y=y) (hh : h • y=y) (n : ℕ) :
    h • place y n = place y (piQ h n) := by
  rw [pi_h]
  have eh (j) := (stalk_fixed hy hh j).1
  have ei (j) : h⁻¹ • stalk y j = stalk y j := inv_smul_eq_iff.mpr (eh j).symm
  rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [hl,pl,eh]
  rw [hr,pr,pr]
  rcases bits k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [al,sl hy,sl hy,sl hy,← mul_smul,← mul_smul,hda]
    simp only [mul_smul,ei]
  rcases bits j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [arl,sr,sl hy,sl hy,sr,← mul_smul,← mul_smul,← mul_smul,hdba]
    simp only [mul_smul,eh]
  · rw [arr,sr,sr,← mul_smul,← mul_smul,← mul_smul,hdbb]
    simp only [mul_smul,ei]

theorem equivariant {y : Y} (hy : a • y=y) (hh : h • y=y) (u : Q0) (n : ℕ) :
    u • place y n = place y (piQ u n) := by
  let S : Subgroup Q0 :=
    { carrier := {z | ∀ j, z • place y j = place y (piQ z j)}
      mul_mem' := by
        intro x z hx hz i
        rw [mul_smul, hz, hx, map_mul,Equiv.Perm.mul_apply]
      one_mem' := by intro j; simp
      inv_mem' := by
        intro z hz j
        rw [inv_smul_eq_iff,hz,map_inv]
        exact congrArg (place y) ((piQ z).apply_symm_apply j).symm }
  have hg : ∀ i : Fin 3, (PresentedGroup.of i : Q0) ∈ S := by
    intro i
    fin_cases i
    · exact act_a hy
    · exact act_d y
    · exact act_h hy hh
  exact PresentedGroup.generated_by relations S hg u n

def L := Subgroup.closure ({a,h} : Set Q0)
theorem am : a ∈ L := Subgroup.subset_closure (by simp)
theorem hm : h ∈ L := Subgroup.subset_closure (by simp)

theorem fixed_iff (u : Q0) : u ∈ L ↔ piQ u 0=0 := by
  constructor
  · intro hu
    have ha : piQ a 0=0 := by rw [pi_a]; exact al 0
    have hh : piQ h 0=0 := by rw [pi_h]; exact hl 0
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rcases (show x=a ∨ x=h by simpa using hx) with rfl|rfl <;> assumption
    | one => simp
    | mul x z _ _ hx hz => rw [map_mul,Equiv.Perm.mul_apply,hz,hx]
    | inv x _ hx => rw [map_inv]; exact (piQ x).symm_apply_eq.mpr hx.symm
  · intro hu
    let y := ((1:Q0) : Q0 ⧸ L)
    have hf (q : Q0) : q • y = y ↔ q ∈ L := by
      change (((q * 1 : Q0) : Q0 ⧸ L) = ((1 : Q0) : Q0 ⧸ L)) ↔ _
      rw [QuotientGroup.eq]
      simp
    have he := equivariant ((hf a).mpr am) ((hf h).mpr hm) u 0
    rw [hu,show place y 0 = y by exact (pl y 0).trans (by rw [stalk])] at he
    exact (hf u).mp he

theorem transitive (n : ℕ) (hn : n ≠ 0) : ∃ u ∈ L, piQ u n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have descend (z : Q0) (hz : z ∈ L) (hlt : piQ z n < n) : ∃ u ∈ L, piQ u n = 1 := by
      have hne : piQ z n ≠ 0 := fun he => hn ((piQ z).injective (he.trans ((fixed_iff z).mp hz).symm))
      obtain ⟨v,hv,he⟩ := ih _ hlt hne
      exact ⟨v*z,L.mul_mem hv hz,by rw [map_mul,Equiv.Perm.mul_apply,he]⟩
    rcases bits n with ⟨k,rfl⟩|⟨k,rfl⟩
    · apply descend a⁻¹ (L.inv_mem am)
      rw [map_inv,pi_a]
      rcases bits k with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [ai1]; unfold l at *; omega
      · rw [ai2]; unfold l r at *; omega
    · rcases bits k with ⟨j,rfl⟩|⟨j,rfl⟩
      · rcases bits j with ⟨i,rfl⟩|⟨i,rfl⟩
        · by_cases hi : i=0
          · exact ⟨1,L.one_mem,by simp [r,l,hi]⟩
          apply descend h⁻¹ (L.inv_mem hm)
          rw [map_inv,pi_h,hi2,ai1]; unfold l r; omega
        · apply descend (a*h⁻¹) (L.mul_mem am (L.inv_mem hm))
          rw [map_mul,map_inv,pi_a,pi_h,Equiv.Perm.mul_apply,hi2,ai2,arr]; unfold l r; omega
      · apply descend a am
        rw [pi_a,arr]; unfold r; omega

theorem double (u : Q0) (hu : u ∉ L) : ∃ x ∈ L, ∃ y ∈ L, u = x*d*y := by
  obtain ⟨z,hz,he⟩ := transitive (piQ u 0) (mt (fixed_iff u).mpr hu)
  have hf : flip 1=0 := fr 0
  refine ⟨z⁻¹,L.inv_mem hz,d*(z*u),?_,?_⟩
  · rw [fixed_iff,map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,pi_d,hf]
  · rw [← mul_assoc, mul_assoc z⁻¹ d d, dd]; group

def spread : Fin 4 → Q0 := ![a,b,d*a*d,d*b*d]
def doubleL := split (fun n => l (l n)) (fun n => r (l n))
def doubleR := split (fun n => l (r n)) (fun n => r (r n))

theorem doubleL_inj : Function.Injective doubleL := by
  intro m n he
  rcases bits m with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases bits n with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [doubleL,spl,spr] at he <;> simp only [l,r] at * <;> omega

theorem doubleR_inj : Function.Injective doubleR := by
  intro m n he
  rcases bits m with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases bits n with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [doubleR,spl,spr] at he <;> simp only [l,r] at * <;> omega

theorem double_sep (m n : ℕ) : doubleL m ≠ doubleR n := by
  rcases bits m with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases bits n with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [doubleL,doubleR,spl,spr] <;> unfold l r <;> omega

theorem spread_gap (B : Finset ℕ) :
    ∃ i : Fin 4, 4*(B ∩ B.image (piQ (spread i))).card ≤ 3*B.card := by
  classical
  let E (i : Fin 4) := B.image (piQ (spread i))
  have hsub : (B.image doubleL ∪ B.image doubleR) ⊆
      B ∪ (E 0 \ B) ∪ (E 1 \ B) ∪ (E 2 \ B) ∪ (E 3 \ B) := by
    intro v hv
    by_cases hh : v ∈ B
    · simp [hh]
    have hx : v ∈ E 0 ∨ v ∈ E 1 ∨ v ∈ E 2 ∨ v ∈ E 3 := by
      rcases Finset.mem_union.mp hv with h1|h2
      · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h1
        rcases bits m with ⟨i,rfl⟩|⟨i,rfl⟩
        · exact Or.inl (Finset.mem_image.mpr ⟨l i,hm,by rw [show spread 0 = a from rfl,pi_a,al]; simp only [doubleL,spl]⟩)
        · refine Or.inr (Or.inr (Or.inl (Finset.mem_image.mpr ⟨r i,hm,?_⟩)))
          rw [show spread 2 = d*a*d from rfl,map_mul,map_mul,pi_d,pi_a,Equiv.Perm.mul_apply,
            Equiv.Perm.mul_apply,fr,al,fl]
          simp only [doubleL,spr]
      · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h2
        rcases bits m with ⟨i,rfl⟩|⟨i,rfl⟩
        · refine Or.inr (Or.inl (Finset.mem_image.mpr ⟨l i,hm,?_⟩))
          rw [show spread 1 = b from rfl,pi_b,bl];simp only [doubleR,spl]
        · refine Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨r i,hm,?_⟩)))
          rw [show spread 3 = d*b*d from rfl,map_mul,map_mul,pi_d,pi_b,Equiv.Perm.mul_apply,
            Equiv.Perm.mul_apply,fr,bl,fl]
          simp only [doubleR,spr]
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd : Disjoint (B.image doubleL) (B.image doubleR) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp hy
    exact double_sep m n he.symm
  have hb := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective B doubleL_inj,
    Finset.card_image_of_injective B doubleR_inj] at hb
  by_contra! hc
  have hsmall (i : Fin 4) : 4*(E i \ B).card < B.card := by
    have hi : (E i).card = B.card := Finset.card_image_of_injective B (piQ (spread i)).injective
    have he := Finset.card_sdiff_add_card_inter (E i) B
    rw [Finset.inter_comm,hi] at he
    have hx : 3*B.card < 4*(B ∩ E i).card := hc i
    omega
  have h1 := Finset.card_union_le B (E 0 \ B)
  have h2 := Finset.card_union_le (B ∪ (E 0 \ B)) (E 1 \ B)
  have h3 := Finset.card_union_le (B ∪ (E 0 \ B) ∪ (E 1 \ B)) (E 2 \ B)
  have h4 := Finset.card_union_le (B ∪ (E 0 \ B) ∪ (E 1 \ B) ∪ (E 2 \ B)) (E 3 \ B)
  linarith [hsmall 0,hsmall 1,hsmall 2,hsmall 3]

end Mirror.Tree

noncomputable section
namespace Mirror
open Set Mirror.Tree
abbrev Port := Bool × Bool × Bool
abbrev State := Port × Port × Q0
def basePort : Port := (false,false,false)
def base : State := (basePort,basePort,1)
def bar (p : Port) := (p.1,p.2.1,!p.2.2)
def portQ (p : Port) := if p.1 then (if p.2.1 then h else a) else (if p.2.1 then d else 1)
def key (p : Port) (u : Q0) := if p.2.2 then u⁻¹ else u

def toggle (k : ℕ) (p : Port) : Port :=
  match k with
  | 0 => (!p.1,p.2)
  | 1 => (p.1,!p.2.1,p.2.2)
  | _ => bar p
def gear (k : ℕ) (p : Port) : Q0 :=
  match k with
  | 0 | 1 => 1
  | 2 => key p (portQ p)
  | 3 => 1
  | 4 => key p a
  | _ => key p h

def left (k : ℕ) (z : State) : State :=
  (toggle k z.1,z.2.1,gear k z.1*z.2.2)
def right (k : ℕ) (z : State) : State :=
  (z.1,toggle k z.2.1,z.2.2*(gear k z.2.1)⁻¹)
def step (k : ℕ) (z : State) : State :=
  if k < 3 then left k z else if k < 6 then right (k-3) z else
  if k < 9 then left (k-3) z else if k < 12 then right (k-6) z else z

theorem toggle_twice (k : ℕ) (p : Port) : toggle k (toggle k p) = p := by
  match k with
  | 0 | 1 | n+2 => simp [toggle,bar]

theorem invgear (k : ℕ) (p : Port) : gear k (toggle k p) = (gear k p)⁻¹ := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | n+5 =>
    cases hp : p.2.2 <;> simp [gear,toggle,bar,key,portQ,hp]

theorem left_twice (k : ℕ) (z : State) : left k (left k z) = z := by
  simp [left,invgear,toggle_twice]
theorem right_twice (k : ℕ) (z : State) : right k (right k z) = z := by
  simp [right,invgear,toggle_twice]
theorem step_twice (k : ℕ) (z : State) : step k (step k z) = z := by
  unfold step
  split_ifs <;> simp [left_twice,right_twice]

theorem lr (i j : ℕ) (z : State) : left i (right j z) = right j (left i z) := by
  simp [left,right,mul_assoc]

def swap (z : State) : State := (z.2.1,z.1,z.2.2⁻¹)
theorem swap_swap (z : State) : swap (swap z) = z := by simp [swap]
theorem swap_left (k : ℕ) (z : State) : swap (left k z) = right k (swap z) := by
  simp [swap,left,right]
theorem swap_right (k : ℕ) (z : State) : swap (right k z) = left k (swap z) := by
  simp [swap,left,right]

theorem left_comm (i j : ℕ) (hi : i < 2) (hj : j ≠ 2) (z : State) :
    left i (left j z) = left j (left i z) := by
  interval_cases i <;> match j with
  | 0 | 1 | 2 | 3 | 4 | n+5 => simp_all [left,toggle,gear,key,bar]

theorem right_comm (i j : ℕ) (hi : i < 2) (hj : j ≠ 2) (z : State) :
    right i (right j z) = right j (right i z) := by
  simpa only [swap_left,swap_swap] using congrArg swap (left_comm i j hi hj (swap z))

def legal (k : ℕ) (z : State) : Prop := k ≠ 12 ∨ z.2.2 ∉ L

def full (q : Q0) (p p' : Port) : State := (p,p',q)
def adjustState (z : State) (q : Q0) : State := (z.1,z.2.1,q)

theorem step_cocycle (k : ℕ) (p t : Port) :
    ∃ p' t' u v, ∀ q, step k (p,t,q) = (p',t',u*q*v⁻¹) := by
  unfold step
  split_ifs
  · refine ⟨toggle k p,t,gear k p,1,by simp [left]⟩
  · refine ⟨p,toggle (k-3) t,1,gear (k-3) t,by simp [right]⟩
  · refine ⟨toggle (k-3) p,t,gear (k-3) p,1,by simp [left]⟩
  · refine ⟨p,toggle (k-6) t,1,gear (k-6) t,by simp [right]⟩
  · exact ⟨p,t,1,1,by simp⟩

def leftKind (k : ℕ) := k < 3 ∨ 6 ≤ k ∧ k < 9
def north (k : ℕ) := if k<6 then k%3 else k%3+3

theorem mapped (k : ℕ) (hk : k < 12) (z : State) :
    step k z = if k<3 ∨ 6≤k ∧ k<9 then left (north k) z else right (north k) z := by
  unfold north step
  split_ifs <;> first | rfl | omega | (congr 1; omega)

variable {W : Type} [Group W] [MulAction W State]
def carries (H : Subgroup W) (f : State → State) (p : Port) (u : Q0) (t : Port) : Prop :=
  ∃ x ∈ H, ∀ (j : Port) (q : Q0), x • f (p,j,q) = f (t,j,u*q)
def offers (H : Subgroup W) (f : State → State) (k : ℕ) : Prop :=
  ∃ x ∈ H, ∀ z, x • f z = f (left k z)

variable {H : Subgroup W} {f : State → State} {p p' p'' : Port} {u v : Q0}

theorem car_one : carries H f p 1 p :=
  ⟨1,H.one_mem,by simp⟩
theorem car_mul (hx : carries H f p' u p'') (hy : carries H f p v p') :
    carries H f p (u*v) p'' := by
  obtain ⟨x,hx,ex⟩ := hx
  obtain ⟨y,hy,ey⟩ := hy
  exact ⟨x*y,H.mul_mem hx hy,fun j q => by rw [mul_smul,ey,ex,mul_assoc]⟩
theorem car_inv (hx : carries H f p u p') : carries H f p' u⁻¹ p := by
  obtain ⟨x,hx,ex⟩ := hx
  exact ⟨x⁻¹,H.inv_mem hx,fun j q => by rw [inv_smul_eq_iff,ex,mul_inv_cancel_left]⟩

theorem car_slide (hx : carries H f p' 1 p'') (hy : carries H f p u p') :
    carries H f p u p'' := one_mul u ▸ car_mul hx hy
theorem car_slide' (hx : carries H f p' u p'') (hy : carries H f p 1 p') :
    carries H f p u p'' := mul_one u ▸ car_mul hx hy
def loops (H : Subgroup W) (f : State → State) (p : Port) : Subgroup Q0 where
  carrier := {u | carries H f p u p}
  one_mem' := car_one
  mul_mem' := car_mul
  inv_mem' := car_inv

theorem carried {i : ℕ} (hi : offers H f i) (p : Port) :
    carries H f p (gear i p) (toggle i p) := by
  obtain ⟨x,hx,he⟩ := hi
  exact ⟨x,hx,fun j q => he _⟩

theorem across (hs : ∀ i : ℕ, i < 3 → offers H f i) (x y z : Bool) :
    carries H f (false,false,z) 1 (x,y,z) := by
  have s0 : carries H f (false,false,z) 1 (true,false,z) :=
    carried (hs 0 (by decide)) _
  have s1 : ∀ b, carries H f (b,false,z) 1 (b,true,z) :=
    fun b => carried (hs 1 (by decide)) _
  cases x <;> cases y
  · exact car_one
  · exact s1 _
  · exact s0
  · exact car_slide (s1 _) s0

theorem reach_port (hs : ∀ i : ℕ, i < 3 → offers H f i) (p : Port) :
    carries H f basePort 1 p := by
  obtain ⟨x,y,z⟩ := p
  cases z
  · exact across hs x y false
  · exact car_slide (across hs x y true) (show carries H f basePort 1 (false,false,true) by
      simpa [basePort,gear,key,portQ,toggle,bar] using carried (hs 2 (by decide)) basePort)

theorem port_loop (hs : ∀ i : ℕ, i < 3 → offers H f i) (x y : Bool) :
    portQ (x,y,false) ∈ loops H f basePort := by
  have h₁ := reach_port hs (x,y,false)
  have h₂ := car_inv (reach_port hs (x,y,true))
  rw [inv_one] at h₂
  exact car_slide h₂ (car_slide' (carried (hs 2 (by decide)) (x,y,false)) h₁)

theorem travel (hs : ∀ i : ℕ, i < 3 → offers H f i) (p t : Port) (u : Q0) :
    carries H f p u t := by
  have hl : u ∈ loops H f basePort := by
    apply PresentedGroup.generated_by
    intro i
    fin_cases i
    · exact port_loop hs true false
    · exact port_loop hs false true
    · exact port_loop hs true true
  have h₁ := car_inv (reach_port hs p)
  rw [inv_one] at h₁
  exact car_slide (reach_port hs t) (car_slide' hl h₁)

theorem around (hs : ∀ i : ℕ, 3 ≤ i → i < 6 → offers H f i)
    (p : Port) (u : Q0) (hu : u ∈ L) : carries H f p u p := by
  have k (t : Bool × Bool) (w : Bool) (i : ℕ) (hi : 4 ≤ i) (hi' : i < 6) :
      key (t.1,t.2,w) (if i=4 then a else h) ∈ loops H f (t.1,t.2,w) := by
    have h₃ : carries H f (t.1,t.2,!w) 1 (t.1,t.2,w) := by
      simpa [gear,toggle,bar] using carried (hs 3 (by decide) (by decide)) (t.1,t.2,!w)
    exact car_slide h₃ (by interval_cases i <;> first | exact carried (hs 4 (by decide) (by decide)) _ | exact carried (hs 5 (by decide) (by decide)) _)
  have hv : a ∈ loops H f p ∧ h ∈ loops H f p := by
    obtain ⟨x,y,w⟩ := p
    have ha := k (x,y) w 4 (by decide) (by decide)
    have hh := k (x,y) w 5 (by decide) (by decide)
    cases w <;> simp_all only [key, if_true, Bool.false_eq_true, if_false,
      Subgroup.inv_mem_iff, show (5:ℕ) ≠ 4 by decide, and_self]
  have hh : L ≤ loops H f p := by
    rw [L, Subgroup.closure_le]
    simpa [Set.insert_subset_iff,Set.singleton_subset_iff] using hv
  exact hh hu

theorem reach_left (hs : ∀ i : ℕ, i < 3 → offers H id i) (p p' j : Port) (q q' : Q0) :
    ∃ x ∈ H, x • (show State from (p,j,q)) = (p',j,q') := by
  obtain ⟨x,hx,he⟩ := travel hs p p' (q'*q⁻¹)
  exact ⟨x,hx,by simpa using he j q⟩

theorem reach_right (hs : ∀ i : ℕ, i < 3 → offers H swap i) (p p' j : Port) (q q' : Q0) :
    ∃ x ∈ H, x • (show State from (j,p,q)) = (j,p',q') := by
  obtain ⟨x,hx,he⟩ := travel hs p p' (q'⁻¹*q)
  exact ⟨x,hx,by simpa [swap] using he j q⁻¹⟩

theorem reach_both (hl : ∀ i : ℕ, i < 3 → offers H id i)
    (hr : ∀ i : ℕ, i < 3 → offers H swap i) (z : State) :
    ∃ x ∈ H, x • base = z := by
  obtain ⟨j,k,q⟩ := z
  obtain ⟨x,hx,he⟩ := reach_left hl basePort j basePort 1 q
  obtain ⟨y,hy,hf⟩ := reach_right hr basePort k j q q
  exact ⟨y*x,H.mul_mem hy hx,by rw [mul_smul,base,he,hf]⟩

end Mirror
end

noncomputable section
namespace Mirror
open Set Mirror.Tree
variable {W : Type} [Group W]

theorem kernel_control [Group.FG W] (f : W →* Q0) (hs : Function.Surjective f) :
    ∃ B : Set W, B.Finite ∧ B ⊆ f.ker ∧
      ∀ N : Subgroup W, N.Normal → B ⊆ N → f.ker ≤ N := by
  classical
  let t (i : Fin 3) := (hs (PresentedGroup.of i)).choose
  let u := FreeGroup.lift t
  have hu : f.comp u = PresentedGroup.mk relations := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show u (FreeGroup.of i)=t i from FreeGroup.lift_apply_of]
    exact (hs _).choose_spec
  have he (w : FreeGroup (Fin 3)) : f (u w) = PresentedGroup.mk relations w :=
    DFunLike.congr_fun hu w
  obtain ⟨S, hgen, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG W)
  let R := PresentedGroup.mk_surjective relations
  let v (x : W) := (R (f x)).choose
  have hv (x : W) : f (u (v x)) = f x := (he _).trans (R _).choose_spec
  let B := (u '' relations) ∪ ((fun x => (u (v x))⁻¹*x) '' S)
  have hrel : relations.Finite := finite_range _
  refine ⟨B,(hrel.image _).union (hfin.image _),?_,?_⟩
  · rintro _ (⟨x,hx,rfl⟩|⟨x,_,rfl⟩)
    · exact (he x).trans (PresentedGroup.one_of_mem hx)
    · change f ((u (v x))⁻¹*x) = 1; rw [map_mul,map_inv,hv,inv_mul_cancel]
  intro N hN hBN
  let q := QuotientGroup.mk' N
  have hm : ∀ w ∈ relations, FreeGroup.lift (fun i => q (t i)) w = 1 := by
    have hq : FreeGroup.lift (fun i => q (t i)) = q.comp u := by
      apply FreeGroup.ext_hom
      intro i
      simp [u]
    intro w hw
    rw [hq,MonoidHom.comp_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (hBN (Or.inl ⟨w,hw,rfl⟩))
  let j := PresentedGroup.toGroup hm
  have hj : j.comp (PresentedGroup.mk relations) = q.comp u := by
    apply FreeGroup.ext_hom
    intro i
    change j (PresentedGroup.of i) = q (u (FreeGroup.of i))
    simp [j,u]
  have hid : j.comp f = q := by
    apply MonoidHom.ext
    intro x
    have heq : x ∈ Subgroup.closure S := by simp [hgen]
    induction heq using Subgroup.closure_induction with
    | mem x hx =>
      have hc : q ((u (v x))⁻¹*x) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hBN (Or.inr ⟨x,hx,rfl⟩))
      rw [map_mul,map_inv] at hc
      rw [MonoidHom.comp_apply,← hv x,he]
      exact (DFunLike.congr_fun hj (v x)).trans (eq_of_inv_mul_eq_one hc)
    | one => simp
    | mul _ _ _ _ h1 h2 => rw [map_mul,map_mul,h1,h2]
    | inv _ _ h => rw [map_inv,map_inv,h]
  intro x hx
  apply (QuotientGroup.eq_one_iff _).mp
  change q x = 1
  rw [← hid,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]

def spanBy {ι : Type} (a : ι → W) (P : ι → Prop) := Subgroup.closure (a '' {i | P i})

theorem indInv {ι : Type} {a : ι → W} {P : ι → Prop} (h : ∀ i, a i * a i = 1)
    (C : W → Prop) (e : C 1) (hstep : ∀ i, P i → ∀ x, x ∈ spanBy a P → C x → C (a i * x))
    {w : W} (hw : w ∈ spanBy a P) : C w := by
  let K : W → Prop := fun u => ∀ x, x ∈ spanBy a P → C x → C (u*x) ∧ C (u⁻¹*x)
  have hk : K w := by
    induction hw using Subgroup.closure_induction with
    | mem v hv =>
      obtain ⟨i,hi,rfl⟩ := hv
      intro x hx he
      rw [inv_eq_of_mul_eq_one_right (h i)]
      exact ⟨hstep i hi x hx he,hstep i hi x hx he⟩
    | one => intro x hx he; simpa using he
    | mul x y mx my hx hy =>
      intro u mu hu
      rw [mul_inv_rev,mul_assoc,mul_assoc]
      exact ⟨(hx _ ((spanBy a P).mul_mem my mu) (hy u mu hu).1).1,
        (hy _ ((spanBy a P).mul_mem ((spanBy a P).inv_mem mx) mu) (hx u mu hu).2).2⟩
    | inv x _ hx =>
      intro u mu hu
      rw [inv_inv]
      exact (hx _ mu hu).symm
  simpa using (hk 1 (spanBy a P).one_mem e).1

variable {ι : Type}
structure Duo (ι W : Type) [Group W] where
  gen : ι → W
  col : ι → ℕ
  sq : ∀ i, gen i * gen i = 1
  pick : ℕ → ι
  cp : ∀ k, k < 6 → col (pick k) = k
  join : ∀ i j, col i < 3 → 3 ≤ col j → col j < 6 → ∀ (A : Type) (t : ι → A),
    (∀ u v, col u = col i → col v = col j → gen u * gen v = gen v * gen u → t u = t v) →
    t i = t j

namespace Duo
variable (D : Duo ι W)
def LL (i : ι) := D.col i < 3
def RR (i : ι) := 3 ≤ D.col i ∧ D.col i < 6
def AA (i : ι) := D.col i < 6
def leftG := spanBy D.gen D.LL
def rightG := spanBy D.gen D.RR
def active := spanBy D.gen D.AA

theorem l_sub : D.leftG ≤ D.active :=
  Subgroup.closure_mono (Set.image_mono fun _ hi => lt_trans hi (by decide : 3 < 6))
theorem r_sub : D.rightG ≤ D.active :=
  Subgroup.closure_mono (Set.image_mono fun _ hi => hi.2)

theorem memL {i : ι} (hi : D.LL i) : D.gen i ∈ D.leftG := Subgroup.subset_closure ⟨i,hi,rfl⟩
theorem memR {i : ι} (hi : D.RR i) : D.gen i ∈ D.rightG := Subgroup.subset_closure ⟨i,hi,rfl⟩

variable {Y : Type} [MulAction W Y]
def good (x : Y) : Prop :=
  ∀ i j, D.AA i → D.col i = D.col j → D.gen i • x = D.gen j • x

theorem square {x : Y} (hx : D.good x) {i j : ι} (hi : D.LL i) (hj : D.RR j) :
    D.gen i • D.gen j • x = D.gen j • D.gen i • x := by
  let t := fun k => D.gen k • (if D.col k < 3 then D.gen j else D.gen i) • x
  have he := D.join i j hi hj.1 hj.2 Y t (by
    intro u v hu hv hc
    have h₁ := hx i u (lt_trans hi (by decide)) hu.symm
    have h₂ := hx j v hj.2 hv.symm
    dsimp [t]
    rw [hu,hv,if_pos (show D.col i < 3 from hi),if_neg (not_lt.mpr hj.1),h₁,h₂,← mul_smul,hc,mul_smul])
  simpa only [t, if_pos (show D.col i < 3 from hi),if_neg (not_lt.mpr hj.1)] using he

def level (y : Y) : ℕ → Set Y
  | 0 => {y}
  | n+1 => {x | ∃ i, D.AA i ∧ ∃ z ∈ level y n, x=D.gen i • z}

theorem levels (y : Y) (hy : D.good y)
    (hd : ∀ i, D.AA i → ∃ j, (D.LL i ∧ D.RR j ∨ D.RR i ∧ D.LL j) ∧
      D.gen i • y = D.gen j • y) (n : ℕ) :
    (∀ x ∈ D.level y n, D.good x) ∧
    (∀ x ∈ D.level y (n+1), (∃ i, D.LL i ∧ ∃ z ∈ D.level y n, x=D.gen i • z) ∧
      (∃ i, D.RR i ∧ ∃ z ∈ D.level y n, x=D.gen i • z)) := by
  induction n with
  | zero =>
    refine ⟨by simpa [level],?_⟩
    intro x hx
    rw [level,level] at hx
    obtain ⟨i,hi,z,hz,rfl⟩ := hx
    change z = y at hz
    subst z
    obtain ⟨j,(⟨hl,hr⟩|⟨hr,hl⟩),he⟩ := hd i hi
    · exact ⟨⟨i,hl,y,rfl,rfl⟩,⟨j,hr,y,rfl,he⟩⟩
    · exact ⟨⟨j,hl,y,rfl,he⟩,⟨i,hr,y,rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨hg,hs⟩ := ih
    constructor
    · intro x hx i j hi he
      obtain ⟨⟨u,hu,z,hz,h₁⟩,⟨v,hv,t,ht,h₂⟩⟩ := hs x hx
      by_cases h : D.col i < 3
      · rw [h₂,D.square (hg t ht) h hv,D.square (hg t ht) (i:=j)
          (by unfold LL; rwa [← he]) hv, hg t ht i j hi he]
      · have hr : D.RR i := ⟨le_of_not_gt h,hi⟩
        have hr' : D.RR j := by unfold RR; rw [← he]; exact hr
        rw [h₁,← D.square (hg z hz) hu hr,← D.square (hg z hz) hu hr',hg z hz i j hi he]
    · rintro x ⟨i,hi,z,hz,hx⟩
      obtain ⟨⟨u,hu,k,hk,h₁⟩,⟨v,hv,t,ht,h₂⟩⟩ := hs z hz
      by_cases h : D.col i < 3
      · exact ⟨⟨i,h,z,hz,hx⟩,⟨v,hv,_,⟨i,hi,t,ht,rfl⟩,by rw [hx,h₂,D.square (hg t ht) h hv]⟩⟩
      · have hr : D.RR i := ⟨le_of_not_gt h,hi⟩
        exact ⟨⟨u,hu,_,⟨i,hi,k,hk,rfl⟩,by rw [hx,h₁,← D.square (hg k hk) hu hr]⟩,⟨i,hr,z,hz,hx⟩⟩

def alike (p q : ι) : Prop :=
  D.AA p ∧ D.AA q ∧ D.col p % 3 = D.col q % 3

def pairs : Subgroup W := Subgroup.closure
  ((fun u : ι × ι => (D.gen u.1)⁻¹ * D.gen u.2) '' {u | D.alike u.1 u.2})

theorem pair_mem {p q : ι} (h : D.alike p q) : (D.gen p)⁻¹ * D.gen q ∈ D.pairs :=
  Subgroup.subset_closure ⟨(p,q),h,rfl⟩

abbrev Z := W ⧸ D.pairs
def seed : D.Z := ((1:W) : W ⧸ D.pairs)
theorem seed_eq (x z : W) : x • D.seed = z • D.seed ↔ x⁻¹*z ∈ D.pairs := by
  change ((x*1:W) : W ⧸ D.pairs) = ((z*1:W) : W ⧸ D.pairs) ↔ _
  rw [QuotientGroup.eq,mul_one,mul_one]

theorem seed_mem (x : W) : x • D.seed = D.seed ↔ x ∈ D.pairs := by
  simpa using D.seed_eq x 1

theorem seeds (n : ℕ) :
    (∀ x ∈ D.level D.seed n, D.good x) ∧
    (∀ x ∈ D.level D.seed (n+1), (∃ i, D.LL i ∧ ∃ z ∈ D.level D.seed n, x=D.gen i • z) ∧
      (∃ i, D.RR i ∧ ∃ z ∈ D.level D.seed n, x=D.gen i • z)) := by
  refine D.levels _ ?_ ?_ _
  · intro i j hi he
    exact (D.seed_eq _ _).mpr (D.pair_mem ⟨hi,by unfold AA at *; rwa [← he],by rw [he]⟩)
  · intro i hi
    unfold AA at hi
    by_cases h3 : D.col i < 3
    · let j := D.pick (D.col i+3)
      have hj : D.col j = D.col i+3 := D.cp _ (by omega)
      exact ⟨j,Or.inl ⟨h3,by unfold RR; omega⟩,(D.seed_eq _ _).mpr
        (D.pair_mem ⟨hi,by unfold AA; omega,by omega⟩)⟩
    · let j := D.pick (D.col i-3)
      have hj : D.col j = D.col i-3 := D.cp _ (by omega)
      exact ⟨j,Or.inr ⟨⟨by omega,hi⟩,by unfold LL; omega⟩,(D.seed_eq _ _).mpr
        (D.pair_mem ⟨hi,by unfold AA; omega,by omega⟩)⟩

theorem active_level {x : W} (hx : x ∈ D.active) :
    ∃ n, x • D.seed ∈ D.level D.seed n := by
  refine indInv D.sq (fun w => ∃ n, w • D.seed ∈ D.level D.seed n) ?_ ?_ hx
  · exact ⟨0,by simp [level]⟩
  · rintro i hi w _ ⟨n,hn⟩
    exact ⟨n+1,i,hi,_,hn,mul_smul _ _ _⟩

theorem both_sides {x : W} (hx : x ∈ D.active) :
    (∃ l ∈ D.leftG, x • D.seed = l • D.seed) ∧ (∃ r ∈ D.rightG, x • D.seed = r • D.seed) := by
  obtain ⟨n,hn⟩ := D.active_level hx
  suffices ∀ y ∈ D.level D.seed n, (∃ l ∈ D.leftG, y=l • D.seed) ∧
      (∃ r ∈ D.rightG, y=r • D.seed) from this _ hn
  clear hn
  induction n with
  | zero => simp only [level,mem_singleton_iff]; rintro y rfl
            exact ⟨⟨1,D.leftG.one_mem,(one_smul _ _).symm⟩,⟨1,D.rightG.one_mem,(one_smul _ _).symm⟩⟩
  | succ n ih =>
    intro y hy
    obtain ⟨⟨i,hi,z,hz,he⟩,⟨j,hj,t,ht,hf⟩⟩ := (D.seeds n).2 y hy
    obtain ⟨l,hl,hL⟩ := (ih z hz).1
    obtain ⟨r,hr,hR⟩ := (ih t ht).2
    exact ⟨⟨_,D.leftG.mul_mem (D.memL hi) hl,by rw [he,hL,mul_smul]⟩,
      ⟨_,D.rightG.mul_mem (D.memR hj) hr,by rw [hf,hR,mul_smul]⟩⟩

theorem exchange {l r : W} (hl : l ∈ D.leftG) (hr : r ∈ D.rightG) :
    ∀ x ∈ D.active, l • r • x • D.seed = r • l • x • D.seed := by
  refine indInv D.sq (fun l => ∀ x ∈ D.active, l • r • x • D.seed = r • l • x • D.seed)
    (by simp) ?_ hl
  intro i hi w hw ih x hx
  rw [mul_smul,mul_smul,ih _ hx,← mul_smul w]
  have hx' := D.active.mul_mem (D.l_sub (show w ∈ D.leftG by assumption)) hx
  generalize w*x = v at *
  refine indInv D.sq (fun r => ∀ v ∈ D.active, D.gen i • r • v • D.seed =
    r • D.gen i • v • D.seed) (by simp) ?_ hr v hx'
  intro j hj b hbb hrec u hu
  rw [mul_smul,mul_smul,← mul_smul b]
  obtain ⟨n,hn⟩ := D.active_level (D.active.mul_mem (D.r_sub (show b ∈ D.rightG by assumption)) hu)
  rw [D.square ((D.seeds n).1 _ hn) hi hj,mul_smul,hrec u hu]

theorem exchange0 {l r : W} (hl : l ∈ D.leftG) (hr : r ∈ D.rightG) :
    l • r • D.seed = r • l • D.seed := by
  simpa using D.exchange hl hr 1 D.active.one_mem

variable {P S : Subgroup W}

theorem normal_step (hP : P ≤ D.leftG) 
    (hr : ∀ p ∈ P, ∃ r ∈ D.rightG, r⁻¹*p ∈ D.pairs ⊓ S)
    (hs : ∀ p ∈ P, ∀ v ∈ P, v ∈ S → p * v * p⁻¹ ∈ S)
    {K : Subgroup W} (hK : D.pairs ⊓ S ≤ K)
    (p : W) (hp : p ∈ P) (v : W) (hv : v ∈ P) (hs' : v ∈ S) (hk : v ∈ K) :
    p * v * p⁻¹ ∈ K := by
  obtain ⟨r,hR,he⟩ := hr p hp
  let k := r⁻¹*p
  have hke : k • D.seed = D.seed := (D.seed_mem _).mpr he.1
  have hpR : p • D.seed = r • D.seed := ((D.seed_eq _ _).mpr he.1).symm
  have hi : p⁻¹ • D.seed = r⁻¹ • D.seed := by
    rw [inv_smul_eq_iff, D.exchange0 (hP hp) (D.rightG.inv_mem hR),hpR,inv_smul_smul]
  have hf : (k*v*k⁻¹) • D.seed = (p*v*p⁻¹) • D.seed := by
    rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr hke.symm,mul_smul (p*v),mul_smul p v,hi,
      D.exchange0 (hP hv) (D.rightG.inv_mem hR),D.exchange (hP hp) (D.rightG.inv_mem hR)
        v (D.l_sub (hP hv))]
    rw [show k=r⁻¹*p from rfl,mul_smul]
  have h₁ : k*v*k⁻¹ ∈ S := S.mul_mem (S.mul_mem he.2 hs') (S.inv_mem he.2)
  have h₂ : k*v*k⁻¹ ∈ K := K.mul_mem (K.mul_mem (hK he) hk) (K.inv_mem (hK he))
  have hj := hK (show (k*v*k⁻¹)⁻¹*(p*v*p⁻¹) ∈ D.pairs ⊓ S from
    ⟨(D.seed_eq _ _).mp hf,S.mul_mem (S.inv_mem h₁) (hs p hp v hv hs')⟩)
  simpa only [mul_inv_cancel_left] using K.mul_mem h₂ hj

theorem fibre_fg [Group.FG P] (f : P →* Q0) (hf : Function.Surjective f)
    (he : ∀ x : P, f x = 1 ↔ (x:W) ∈ S)
    (hp : P ≤ D.leftG)
    (hr : ∀ p ∈ P, ∃ r ∈ D.rightG, r⁻¹*p ∈ D.pairs ⊓ S)
    (hx : ∀ x ∈ D.active ⊓ S, ∃ p ∈ P, p ∈ S ∧ p⁻¹*x ∈ D.pairs ⊓ S)
    (hD : (D.pairs ⊓ S).FG) (hd : D.pairs ≤ D.active) :
    (D.active ⊓ S).FG := by
  classical
  obtain ⟨B,hB,hsub,hgen⟩ := kernel_control f hf
  let K := D.pairs ⊓ S ⊔ Subgroup.closure (P.subtype '' B)
  have hk : D.pairs ⊓ S ≤ K := le_sup_left
  have hs : ∀ p ∈ P, ∀ v ∈ P, v ∈ S → p*v*p⁻¹ ∈ S := by
    intro p a v b c
    apply (he (⟨p,a⟩*⟨v,b⟩*(⟨p,a⟩:P)⁻¹)).mp
    rw [map_mul,map_mul,map_inv,(he ⟨v,b⟩).mpr c,mul_one,mul_inv_cancel]
  let N := f.ker ⊓ K.comap P.subtype
  have hn : N.Normal := by
    constructor
    rintro ⟨v,hv⟩ ⟨h₁,h₂⟩ ⟨p,hp'⟩
    have hv' := (he _).mp h₁
    exact ⟨(he _).mpr (hs p hp' v hv hv'),D.normal_step hp
      hr hs hk p hp' v hv hv' h₂⟩
  have hle : f.ker ≤ N := hgen N hn (fun u hu => ⟨hsub hu,(show Subgroup.closure (P.subtype '' B) ≤ K from le_sup_right)
    (show P.subtype u ∈ Subgroup.closure (P.subtype '' B) from
      Subgroup.subset_closure ⟨u,hu,rfl⟩)⟩)
  have heq : D.active ⊓ S = K := by
    apply le_antisymm
    · intro x h
      obtain ⟨p,a,b,c⟩ := hx x h
      have h₁ : p ∈ K := (hle (show (⟨p,a⟩:P) ∈ f.ker from (he _).mpr b)).2
      simpa using K.mul_mem h₁ (hk c)
    · refine sup_le (inf_le_inf_right _ hd) ?_
      rw [Subgroup.closure_le]
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨D.l_sub (hp u.property),(he u).mp (hsub hu)⟩
  rw [heq]
  exact hD.sup ((Subgroup.fg_iff _).mpr ⟨_,rfl,hB.image _⟩)
end Duo

theorem small_index {X : Type} [Finite X] (K : Subgroup W) (p : W → X)
    (he : ∀ u v, p u=p v → u⁻¹*v ∈ K) : K.FiniteIndex := by
  classical
  let q : W → W ⧸ K := fun x => x
  have hsur : Function.Surjective q := QuotientGroup.mk_surjective
  let t (x : W ⧸ K) := (hsur x).choose
  have ht : Function.Injective (fun x => p (t x)) := by
    intro x y h
    exact (hsur x).choose_spec.symm.trans
      ((QuotientGroup.eq.mpr (he _ _ h)).trans (hsur y).choose_spec)
  let := Finite.of_injective _ ht
  exact Subgroup.finiteIndex_of_finite_quotient

theorem fg_sub {X : Type} [Finite X] {K S : Subgroup W} (hK : K.FG) (h : S ≤ K)
    (p : W → X) (he : ∀ u ∈ K, ∀ v ∈ K, p u=p v → u⁻¹*v ∈ S) : S.FG := by
  let := (Group.fg_iff_subgroup_fg K).mpr hK
  let : (S.subgroupOf K).FiniteIndex := small_index _ (fun x : K => p x)
    fun u v => he _ u.property _ v.property
  have hf := (Group.fg_iff_subgroup_fg (S.subgroupOf K)).mp inferInstance
  obtain ⟨T,hT,ht⟩ := (Subgroup.fg_iff _).mp hf
  exact (Subgroup.fg_iff _).mpr ⟨K.subtype '' T,by rw [← MonoidHom.map_closure,hT,Subgroup.map_subgroupOf_eq_of_le h], ht.image _⟩

namespace Duo
variable [MulAction W State] (D : Duo ι W)
def compatible : Prop := ∀ i z, D.gen i • z = step (D.col i) z

theorem l_act (hD : D.compatible) {i : ι} (hi : D.LL i) (z : State) :
    D.gen i • z = left (D.col i) z := by
  rw [hD i z,step,if_pos (show D.col i < 3 from hi)]

theorem r_act (hD : D.compatible) {i : ι} (hi : D.RR i) (z : State) :
    D.gen i • z = right (D.col i-3) z := by
  rw [hD i z,step,if_neg (not_lt.mpr hi.1),if_pos hi.2]

theorem offersL (hD : D.compatible) : ∀ i : ℕ, i<3 → offers D.leftG id i := by
  intro i hi
  have h₁ := D.cp i (by omega)
  have he : D.LL (D.pick i) := by unfold LL; omega
  exact ⟨_,D.memL he,fun z => by rw [id_eq,id_eq,D.l_act hD he,h₁]⟩

theorem offersR (hD : D.compatible) : ∀ i : ℕ, i<3 → offers D.rightG swap i := by
  intro i hi
  have h₁ := D.cp (i+3) (by omega)
  have he : D.RR (D.pick (i+3)) := by unfold RR; omega
  exact ⟨_,D.memR he,fun z => by rw [D.r_act hD he,h₁,Nat.add_sub_cancel,swap_left]⟩

theorem reaches (hD : D.compatible) (z : State) : ∃ x ∈ D.active, x • base=z := by
  obtain ⟨x,hx,ex⟩ := reach_left (D.offersL hD) basePort z.1 basePort 1 z.2.2
  obtain ⟨y,hy,ey⟩ := reach_right (D.offersR hD) basePort z.2.1 z.1 z.2.2 z.2.2
  exact ⟨y*x,D.active.mul_mem (D.r_sub hy) (D.l_sub hx),by rw [mul_smul,base,ex,ey]⟩

theorem left_form (hD : D.compatible) {x : W} (hx : x ∈ D.leftG) (p : Port) :
    ∃ j u, ∀ (k : Port) (q : Q0), x • (show State from (p,k,q)) = (j,k,u*q) := by
  refine indInv D.sq (fun v => ∃ j u, ∀ (k : Port) (q : Q0),
    v • (show State from (p,k,q)) = (j,k,u*q)) ?_ ?_ hx
  · exact ⟨p,1,by simp⟩
  · rintro i hi v _ ⟨j,u,he⟩
    exact ⟨toggle (D.col i) j,gear (D.col i) j*u,fun k q => by
      rw [mul_smul,he,D.l_act hD hi];simp [left,mul_assoc]⟩

theorem right_form (hD : D.compatible) {x : W} (hx : x ∈ D.rightG) (p : Port) :
    ∃ j u, ∀ (k : Port) (q : Q0), x • (show State from (k,p,q)) = (k,j,q*u⁻¹) := by
  refine indInv D.sq (fun v => ∃ j u, ∀ (k : Port) (q : Q0),
    v • (show State from (k,p,q)) = (k,j,q*u⁻¹)) ?_ ?_ hx
  · exact ⟨p,1,by simp⟩
  · rintro i hi v _ ⟨j,u,he⟩
    exact ⟨toggle (D.col i-3) j,gear (D.col i-3) j*u,fun k q => by
      rw [mul_smul,he,D.r_act hD hi];simp [right,mul_assoc]⟩

def diag (p : Port) : State := (p,p,1)

theorem pair_diag (hD : D.compatible) {x : W} (hx : x ∈ D.pairs) (p : Port) :
    ∃ q, x • diag p = diag q := by
  have aux (i j : ι) (hij : D.alike i j) (p : Port) :
      ∃ q, ((D.gen i)⁻¹*D.gen j) • diag p = diag q := by
    obtain ⟨hi,hj,he⟩ := hij
    unfold AA at hi hj
    have k (n : ℕ) (hn : n<6) : step n =
        if n<3 then left (n%3) else right (n%3) := by
      funext z
      rw [step]
      split_ifs <;> first | omega | (congr 1;omega)
    rw [inv_eq_of_mul_eq_one_right (D.sq _),mul_smul,hD,hD,k _ hi,k _ hj,he]
    split_ifs
    · rw [left_twice];exact ⟨p,rfl⟩
    · exact ⟨toggle (D.col j%3) p,by simp [diag,left,right]⟩
    · exact ⟨toggle (D.col j%3) p,by simp [diag,left,right]⟩
    · rw [right_twice];exact ⟨p,rfl⟩
  let C : W → Prop := fun v => ∀ p : Port, ∃ q, v • diag p = diag q
  have he : C x ∧ C x⁻¹ := by
    induction hx using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨⟨i,j⟩,hi,rfl⟩ := hw
      change D.alike i j at hi
      refine ⟨aux i j hi,?_⟩
      dsimp only
      rw [mul_inv_rev,inv_inv]
      exact aux j i ⟨hi.2.1,hi.1,hi.2.2.symm⟩
    | one => simp [C]
    | inv x _ hx => rw [inv_inv]; exact hx.symm
    | mul u v _ _ hu hv =>
      have comp {a b} (ha : C a) (hb : C b) : C (a*b) := by
        intro p
        obtain ⟨t,ht⟩ := hb p
        obtain ⟨q,hq⟩ := ha t
        exact ⟨q,by rw [mul_smul,ht,hq]⟩
      rw [mul_inv_rev]
      exact ⟨comp hu.1 hv.1,comp hv.2 hu.2⟩
  exact he.1 p

def still : Subgroup W where
  carrier := {x | ∃ u, ∀ (k : Port) (q : Q0), x • (show State from (basePort,k,q)) =
      (basePort,k,u*q)}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,fun k q => by rw [mul_smul,hv,hu,mul_assoc]⟩
  inv_mem' := by
    rintro x ⟨u,hu⟩
    exact ⟨u⁻¹,fun k q => by rw [inv_smul_eq_iff,hu,mul_inv_cancel_left]⟩

def held := D.leftG ⊓ (still : Subgroup W)

theorem held_iff (hD : D.compatible) {x : W} (hx : x ∈ D.leftG) :
    x ∈ D.held ↔ (x • base).1 = basePort := by
  constructor
  · rintro ⟨_,u,he⟩
    rw [base,he]
  · intro h
    obtain ⟨j,u,he⟩ := D.left_form hD hx basePort
    rw [base,he] at h
    change j=basePort at h
    subst j
    exact ⟨hx,u,he⟩

theorem held_form {x : W} (hx : x ∈ D.held) (p : Port) (q : Q0) :
    x • (show State from (basePort,p,q)) = (basePort,p,(x • base).2.2*q) := by
  obtain ⟨_,u,h⟩ := hx
  rw [base,h,h];simp

def readQ : D.held →* Q0 where
  toFun x := (x.val • base).2.2
  map_one' := by simp [base]
  map_mul' := by
    intro x y
    rw [Subgroup.coe_mul,mul_smul,base,D.held_form y.property,D.held_form x.property]
    simp [base]

theorem read_surj (hD : D.compatible) : Function.Surjective D.readQ := by
  intro q
  obtain ⟨x,hx,he⟩ := travel (D.offersL hD) basePort basePort q
  refine ⟨⟨x,hx,q,he⟩,?_⟩
  change (x • base).2.2 = q
  have ht : x • base = (basePort,basePort,q*1) := he _ _
  rw [ht,mul_one]

theorem read_ker (x : D.held) :
    D.readQ x = 1 ↔ (x:W) ∈ MulAction.stabilizer W base := by
  change (x.val • base).2.2 = 1 ↔ x.val • base = base
  constructor
  · intro h
    have he := D.held_form x.property basePort 1
    rw [h,mul_one] at he
    exact he
  · intro h; rw [h];rfl

omit [MulAction W State] in
theorem pairs_active : D.pairs ≤ D.active := by
  unfold pairs
  rw [Subgroup.closure_le]
  rintro _ ⟨⟨i,j⟩,h,rfl⟩
  change D.alike i j at h
  exact D.active.mul_mem (D.active.inv_mem (Subgroup.subset_closure ⟨i,h.1,rfl⟩))
    (Subgroup.subset_closure ⟨j,h.2.1,rfl⟩)

theorem active_fg [Finite ι] (hD : D.compatible) :
    (D.active ⊓ MulAction.stabilizer W base).FG := by
  classical
  let S := MulAction.stabilizer W base
  have hps : (D.pairs ⊓ S).FG := by
    refine fg_sub (K := D.pairs) ((Subgroup.fg_iff _).mpr ⟨_,rfl,(Set.toFinite _).image _⟩)
      inf_le_left (fun u : W => (u • base).1) ?_
    intro u hu v hv h
    obtain ⟨p,hp⟩ := D.pair_diag hD hu basePort
    obtain ⟨q,hq⟩ := D.pair_diag hD hv basePort
    change u • base = _ at hp
    change v • base = _ at hq
    rw [hp,hq] at h
    change p=q at h
    exact ⟨D.pairs.mul_mem (D.pairs.inv_mem hu) hv,show (u⁻¹*v) • base = base by
      rw [mul_smul,inv_smul_eq_iff,hp,hq,h]⟩
  have hfg : D.held.FG := by
    refine fg_sub (K := D.leftG) ((Subgroup.fg_iff _).mpr ⟨_,rfl,(Set.toFinite _).image _⟩)
      inf_le_left (fun u : W => (u • base).1) ?_
    intro u hu v hv h
    obtain ⟨p,x,hx⟩ := D.left_form hD hu basePort
    obtain ⟨q,y,hy⟩ := D.left_form hD hv basePort
    rw [base,hx,hy] at h
    change p=q at h
    subst q
    refine ⟨D.leftG.mul_mem (D.leftG.inv_mem hu) hv,x⁻¹*y,fun k z => ?_⟩
    rw [mul_smul,inv_smul_eq_iff,hx,hy,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  let := (Group.fg_iff_subgroup_fg D.held).mpr hfg
  refine D.fibre_fg D.readQ (D.read_surj hD) D.read_ker (show D.held ≤ D.leftG from inf_le_left)
    ?_ ?_ hps D.pairs_active
  · intro p hp
    obtain ⟨r,hr,he⟩ := (D.both_sides (D.l_sub hp.1)).2
    have hpr := (D.seed_eq _ _).mp he.symm
    obtain ⟨k,hk⟩ := D.pair_diag hD hpr basePort
    change (r⁻¹*p) • base = diag k at hk
    refine ⟨r,hr,hpr,?_⟩
    obtain ⟨t,v,hv⟩ := D.right_form hD (D.rightG.inv_mem hr) basePort
    have hg : basePort=k := by
      rw [mul_smul,base,D.held_form hp,hv] at hk
      exact congrArg Prod.fst hk
    change (r⁻¹*p) • base = base
    rw [hk,← hg]; rfl
  · rintro x ⟨hx,he⟩
    obtain ⟨l,hl,hxl⟩ := (D.both_sides hx).1
    have hlx := (D.seed_eq _ _).mp hxl.symm
    obtain ⟨k,hk⟩ := D.pair_diag hD hlx basePort
    change (l⁻¹*x) • base = diag k at hk
    change x • base = base at he
    obtain ⟨t,v,hv⟩ := D.left_form hD (D.leftG.inv_mem hl) basePort
    rw [mul_smul,he] at hk
    have hk' : basePort=k := by
      rw [base,hv] at hk
      exact congrArg (fun z : State => z.2.1) hk
    rw [← hk'] at hk
    have hlb : l • base = base := (inv_smul_eq_iff.mp hk).symm
    exact ⟨l,(D.held_iff hD hl).mpr (by rw [hlb];rfl),hlb,hlx,
      show (l⁻¹*x) • base = base by rw [mul_smul,he,hk];rfl⟩

def sec (hD : D.compatible) (z : State) := (D.reaches hD z).choose
theorem sec_mem (hD : D.compatible) (z : State) : D.sec hD z ∈ D.active :=
  (D.reaches hD z).choose_spec.1
theorem sec_apply (hD : D.compatible) (z : State) : D.sec hD z • base = z :=
  (D.reaches hD z).choose_spec.2

def move (hD : D.compatible) (u : W) (z : State) :=
  (D.sec hD (u • z))⁻¹ * u * D.sec hD z

theorem move_mul (hD : D.compatible) (u v : W) (z : State) :
    D.move hD (u*v) z = D.move hD u (v • z) * D.move hD v z := by
  unfold move
  rw [mul_smul]
  group

theorem move_active (hD : D.compatible) {u : W} (hu : u ∈ D.active) (z : State) :
    D.move hD u z ∈ D.active ⊓ MulAction.stabilizer W base :=
  ⟨D.active.mul_mem (D.active.mul_mem (D.active.inv_mem (D.sec_mem hD _)) hu)
    (D.sec_mem hD _),show _ • base = base by
      rw [move,mul_smul,mul_smul,D.sec_apply,inv_smul_eq_iff,D.sec_apply]⟩

def moves (hD : D.compatible) (K : Subgroup W) : Subgroup W where
  carrier := {u | ∀ z, D.move hD u z ∈ K}
  one_mem' := by intro z; simp [move]
  mul_mem' := by
    intro x y hx hy z
    rw [D.move_mul]
    exact K.mul_mem (hx _) (hy _)
  inv_mem' := by
    intro x hx z
    have he : D.move hD x⁻¹ z = (D.move hD x (x⁻¹ • z))⁻¹ := by
      unfold move;rw [smul_inv_smul];group
    rw [he]; exact K.inv_mem (hx _)

theorem move_transport (hD : D.compatible) {K : Subgroup W}
    {u v : W} (hv : v ∈ D.moves hD K) (hc : u*v=v*u)
    {z : State} (h : D.move hD u z ∈ K) : D.move hD u (v • z) ∈ K := by
  have he := D.move_mul hD u v z
  rw [hc,D.move_mul] at he
  have hm := K.mul_mem (hv (u • z)) h
  rw [he] at hm
  simpa using K.mul_mem hm (K.inv_mem (hv z))

def covers (i : ι) (k : ℕ) := ∃ j, D.col j = k ∧ D.gen i * D.gen j = D.gen j * D.gen i

def ready : Prop :=
  (∀ i, 6 ≤ D.col i → D.col i ≠ 12 →
    (∀ k : ℕ, k<3 → D.covers i k) ∨ (∀ k : ℕ, k<3 → D.covers i (k+3))) ∧
  (∀ i, D.col i = 12 → ∀ k : ℕ, 6≤k → k<12 → D.covers i k)

def finiteEdges (hD : D.compatible) :=
  (fun e : ι × Port × Port × Q0 => D.move hD (D.gen e.1) e.2) ''
  {e | (e.2.2.2 = 1 ∨ e.2.2.2 = d) ∧ legal (D.col e.1) e.2}

def core (hD : D.compatible) :=
  D.active ⊓ MulAction.stabilizer W base ⊔ Subgroup.closure (D.finiteEdges hD)

theorem core_fg [Finite ι] (hD : D.compatible) : (D.core hD).FG := by
  have ht : ({e : ι × Port × Port × Q0 |
      (e.2.2.2=1 ∨ e.2.2.2=d) ∧ legal (D.col e.1) e.2}).Finite := by
    have hf : (Set.univ : Set ι).Finite := finite_univ
    have hp : (Set.univ : Set Port).Finite := finite_univ
    refine (hf.prod (hp.prod (hp.prod (show ({1,d} : Set Q0).Finite from by simp)))).subset ?_
    exact fun e he => ⟨mem_univ _,mem_univ _,mem_univ _,he.1⟩
  exact (D.active_fg hD).sup ((Subgroup.fg_iff _).mpr ⟨_,rfl,ht.image _⟩)

theorem ac_core (hD : D.compatible) :
    D.active ⊓ MulAction.stabilizer W base ≤ D.core hD := le_sup_left

theorem tiny (hD : D.compatible) (i : ι) (p t : Port) (u : Q0)
    (hu : u=1 ∨ u=d) (h : legal (D.col i) (p,t,u)) :
    D.move hD (D.gen i) (p,t,u) ∈ D.core hD :=
  (show Subgroup.closure (D.finiteEdges hD) ≤ D.core hD from le_sup_right)
    (Subgroup.subset_closure ⟨(i,p,t,u),⟨hu,h⟩,rfl⟩)

def mobile (hD : D.compatible) (i : ι) :=
  D.moves hD (D.core hD) ⊓ Subgroup.centralizer {D.gen i}

theorem mobile_in (hD : D.compatible) (i : ι) {z : State}
    (h : D.move hD (D.gen i) z ∈ D.core hD) {w : W} (hw : w ∈ D.mobile hD i) :
    D.move hD (D.gen i) (w • z) ∈ D.core hD :=
  D.move_transport hD hw.1 (hw.2 _ (Set.mem_singleton _)) h

theorem regular (hD : D.compatible) (hc : D.ready) (i : ι) (hi : D.col i ≠ 12) :
    D.gen i ∈ D.moves hD (D.core hD) := by
  have ha (j : ι) (hj : D.col j < 6) : D.gen j ∈ D.moves hD (D.core hD) :=
    fun z => D.ac_core hD (D.move_active hD (Subgroup.subset_closure ⟨j,hj,rfl⟩) z)
  by_cases ht : D.col i < 6
  · exact ha i ht
  have hs (j : ι) (hj : D.col j < 6) (he : D.gen i * D.gen j = D.gen j * D.gen i) :
      D.gen j ∈ D.mobile hD i :=
    ⟨ha j hj,by intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact he⟩
  rintro ⟨p,t,q⟩
  have hk := D.tiny hD i p t 1 (Or.inl rfl) (Or.inl hi)
  rcases hc.1 i (le_of_not_gt ht) hi with h|h
  · have hl : ∀ k : ℕ, k < 3 → offers (D.mobile hD i) id k := by
      intro k h3
      obtain ⟨j,hj,he⟩ := h k h3
      exact ⟨_,hs j (by omega) he,fun z => by rw [id_eq,id_eq,hD,step,hj,if_pos h3]⟩
    obtain ⟨w,hw,hq⟩ := reach_left hl p p t 1 q
    rw [← hq]
    exact D.mobile_in hD i hk hw
  · have hr : ∀ k : ℕ, k < 3 → offers (D.mobile hD i) swap k := by
      intro k h3
      obtain ⟨j,hj,he⟩ := h k h3
      refine ⟨_,hs j (by omega) he,fun z => ?_⟩
      rw [hD,step,hj,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,swap_left]
    obtain ⟨w,hw,hq⟩ := reach_right hr t t p 1 q
    rw [← hq]
    exact D.mobile_in hD i hk hw

theorem all_moves (hD : D.compatible) (hc : D.ready)
    (ht : ∀ u : Q0, u ∉ L → ∃ x ∈ L, ∃ y ∈ L, u = x*d*y)
    (i : ι) (z : State) (he : legal (D.col i) z) :
    D.move hD (D.gen i) z ∈ D.core hD := by
  by_cases hi : D.col i = 12
  · have hp (j : ι) (hj : D.col j < 12) (h : D.gen i*D.gen j=D.gen j*D.gen i) :
        D.gen j ∈ D.mobile hD i :=
      ⟨D.regular hD hc _ hj.ne,by intro w hw;rw [Set.mem_singleton_iff.mp hw];exact h⟩
    have hl : ∀ k : ℕ, 3 ≤ k → k < 6 → offers (D.mobile hD i) id k := by
      intro k h3 h6
      obtain ⟨j,hj,hr⟩ := hc.2 i hi (k+3) (by omega) (by omega)
      refine ⟨_,hp j (by omega) hr,fun t => ?_⟩
      rw [id_eq,id_eq,hD,step,hj,if_neg (by omega),if_neg (by omega),if_pos (by omega),
        Nat.add_sub_cancel]
    have hr : ∀ k : ℕ, 3 ≤ k → k < 6 → offers (D.mobile hD i) swap k := by
      intro k h3 h6
      obtain ⟨j,hj,hv⟩ := hc.2 i hi (k+6) (by omega) (by omega)
      refine ⟨_,hp j (by omega) hv,fun t => ?_⟩
      rw [hD,step,hj,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        Nat.add_sub_cancel,swap_left]
    obtain ⟨p,t,q⟩ := z
    have hq : q ∉ L := he.resolve_left (not_not.mpr hi)
    obtain ⟨x,hx,y,hy,rfl⟩ := ht q hq
    have hd : d ∉ L := fun h => hq (L.mul_mem (L.mul_mem hx h) hy)
    have hk := D.tiny hD i p t d (Or.inr rfl) (Or.inr hd)
    obtain ⟨u,hu,eu⟩ := around hl p x hx
    obtain ⟨v,hv,ev⟩ := around hr t y⁻¹ (L.inv_mem hy)
    have e₁ : u • (show State from (p,t,d)) = (p,t,x*d) := eu _ _
    have e₂ : v • (show State from (p,t,x*d)) = (p,t,x*d*y) := by
      simpa [swap] using ev p (x*d)⁻¹
    rw [← e₂,← e₁]
    exact D.mobile_in hD i (D.mobile_in hD i hk hu) hv
  · exact D.regular hD hc _ hi _

inductive Pass : State → W → Prop
  | one (z) : Pass z 1
  | push (i : ι) (z : State) (w : W) (hi : legal (D.col i) z)
      (hw : Pass (D.gen i • z) w) : Pass z (w * D.gen i)

theorem pass_one {i : ι} {z : State} (hi : legal (D.col i) z) :
    D.Pass z (D.gen i) := by
  simpa only [one_mul] using Pass.push (D := D) i z 1 hi (.one _)

theorem pass_mul {z : State} {v w : W} (hv : D.Pass z v) (hw : D.Pass (v • z) w) :
    D.Pass z (w*v) := by
  induction hv with
  | one z => simpa using hw
  | push i z v hi hv ih =>
    rw [mul_smul] at hw
    rw [← mul_assoc]
    exact .push i z _ hi (ih hw)

theorem pass_active {w : W} (hw : w ∈ D.active) (z : State) : D.Pass z w := by
  refine indInv D.sq (fun u => D.Pass z u) (.one _) ?_ hw
  intro i hi v _ he
  exact D.pass_mul he (D.pass_one (Or.inl (by unfold AA at hi;omega)))

theorem pass_inv (hD : D.compatible) {w : W} {z : State} (hw : D.Pass z w) :
    D.Pass (w • z) w⁻¹ := by
  induction hw with
  | one z => rw [inv_one];exact .one _
  | push i z w hi hw ih =>
    rw [mul_inv_rev,mul_smul]
    apply D.pass_mul ih
    rw [inv_smul_smul,inv_eq_of_mul_eq_one_right (D.sq i)]
    apply D.pass_one
    by_cases e : D.col i = 12
    · rwa [show D.gen i • z = z by rw [hD,e];rfl]
    · exact Or.inl e

def walks (hD : D.compatible) : Subgroup W where
  carrier := {w | w • base = base ∧ D.Pass base w}
  one_mem' := ⟨one_smul _ _,.one _⟩
  mul_mem' := by
    rintro u v ⟨hu,pu⟩ ⟨hv,pv⟩
    exact ⟨by rw [mul_smul,hv,hu],D.pass_mul pv (by rwa [hv])⟩
  inv_mem' := by
    rintro u ⟨hu,pu⟩
    exact ⟨inv_smul_eq_iff.mpr hu.symm,hu ▸ D.pass_inv hD pu⟩

theorem core_pass (hD : D.compatible) : D.core hD ≤ D.walks hD := by
  refine sup_le (fun u h => ⟨h.2,D.pass_active h.1 _⟩) ?_
  rw [Subgroup.closure_le]
  rintro _ ⟨⟨i,z⟩,⟨_,hi⟩,rfl⟩
  change legal (D.col i) z at hi
  let v := D.gen i • z
  have he : D.Pass base (D.gen i * D.sec hD z) :=
    D.pass_mul (D.pass_active (D.sec_mem hD z) _) (by rw [D.sec_apply]; exact D.pass_one hi)
  have hv : (D.gen i * D.sec hD z) • base = v := by rw [mul_smul,D.sec_apply]
  change (D.move hD (D.gen i) z) • base = base ∧ D.Pass base (D.move hD (D.gen i) z)
  rw [move,mul_assoc]
  refine ⟨by rw [mul_smul,hv,inv_smul_eq_iff,D.sec_apply],D.pass_mul he ?_⟩
  exact D.pass_active (D.active.inv_mem (D.sec_mem hD _)) _

theorem core_reach (hD : D.compatible) (hc : D.ready)
    (ht : ∀ u : Q0, u ∉ L → ∃ x ∈ L, ∃ y ∈ L, u = x*d*y)
    {w : W} {z : State} (hw : D.Pass z w) : D.move hD w z ∈ D.core hD := by
  induction hw with
  | one z => simp [move]
  | push i z w hi hw ih =>
    rw [D.move_mul]
    exact (D.core hD).mul_mem ih (D.all_moves hD hc ht i z hi)

end Duo

theorem key_mem (p : Port) (u : Q0) (hu : u ∈ L) : key p u ∈ L := by
  unfold key; split <;> simp [hu]

theorem avoid (z : State) (hz : z.2.2 ∉ L) {k : ℕ} (h1 : k≠2) (h2 : k≠5) :
    (step k z).2.2 ∉ L := by
  have hk (i : ℕ) (hi : i≠2) (p : Port) : gear i p ∈ L := by
    match i with
    | 0 | 1 | 3 => exact L.one_mem
    | 2 => contradiction
    | 4 => exact key_mem _ _ am
    | n+5 => exact key_mem _ _ hm
  have hL (i : ℕ) (hi : i≠2) : (left i z).2.2 ∉ L := by
    intro h
    exact hz (by simpa [left] using L.mul_mem (L.inv_mem (hk i hi z.1)) h)
  have hR (i : ℕ) (hi : i≠2) : (right i z).2.2 ∉ L := by
    intro h
    exact hz (by simpa [right] using L.mul_mem h (hk i hi z.2.1))
  unfold step
  split_ifs
  · exact hL _ h1
  · exact hR _ (by omega)
  · exact hL _ (by omega)
  · exact hR _ (by omega)
  · exact hz

end Mirror
end
noncomputable section
namespace Ahlfors
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V (n : ℕ) := LorentzIndex n → ℝ
abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (LorentzIndex n) ℝ

def time (x : V n) : ℝ := x (.inr ())
def space (x : V n) : E n := WithLp.toLp 2 fun i => x (.inl i)
def lift (x : E n) : V n := Sum.elim (fun i => x i) (fun _ => 1)
def pt (x : V n) : E n := (time x)⁻¹ • space x
def B (x y : V n) : ℝ := time x * time y - ⟪space x, space y⟫
def act (g : G n) (x : V n) : V n := g.val.mulVec x
def height (g : G n) : ℝ := time (act g (lift 0))

theorem lift_space (x : E n) : space (lift x) = x := by
  ext i
  rfl

theorem lift_time (x : E n) : time (lift x) = 1 := rfl

theorem B_lift (x y : E n) : B (lift x) (lift y) = 1 - ⟪x, y⟫ := by
  simp [B, lift_space, lift_time]

theorem B_self (x : V n) : B x x = -lorentzSq x := by
  rw [B, PiLp.inner_apply]
  simp [lorentzSq, space, time, pow_two, sub_eq_add_neg, add_comm]

theorem act_mul (g h : G n) (x : V n) : act (g * h) x = act g (act h x) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_one (x : V n) : act 1 x = x := by simp [act]

theorem act_origin (g : G n) : act g (lift 0) = fun i => g.val i (.inr ()) := by
  have h : lift (0 : E n) = Pi.single (Sum.inr ()) (1 : ℝ) := by
    funext i
    cases i with
    | inl i => simp [lift]
    | inr i => cases i; simp [lift]
  rw [h]
  simp [act, Matrix.mulVec_single]
  rfl

theorem pt_origin (g : G n) : pt (act g (lift 0)) = orbitPoint g.val := by
  rw [act_origin]
  ext i
  simp [pt, time, space, orbitPoint, div_eq_mul_inv, mul_comm]

end Ahlfors
namespace Mirror
open Ahlfors

 
theorem edge_inner {i j : I} (he : edge i j) : ⟪root i,root j⟫ = 1 := by
  rw [root,root,vec_inner,← pair,show pair i j=4 from he]
  norm_num

theorem edge_rev {i j : I} (he : edge i j) : edge j i := by
  have h := edge_inner he
  rw [real_inner_comm,root,root,vec_inner,← pair] at h
  have hj : (pair j i : ℝ) = 4 := by linarith
  unfold edge
  exact_mod_cast (show (pair j i : ℝ) = 4 from hj)

def loc (i : I) (v : V 8) := ⟪root i,space v⟫-time v

theorem space_add (v w : V 8) : space (v+w)=space v + space w := by ext; rfl
theorem space_smul (c : ℝ) (v : V 8) : space (c • v)=c • space v := by ext; rfl
theorem time_add (v w : V 8) : time (v+w)=time v + time w := rfl
theorem time_smul (c : ℝ) (v : V 8) : time (c • v)=c*time v := rfl

def reflL (i : I) : V 8 →ₗ[ℝ] V 8 where
  toFun v := v + (-(2*loc i v)) • lift (root i)
  map_add' v w := by
    have ha : -(2*loc i (v+w)) = -(2*loc i v) + -(2*loc i w) := by
      simp only [loc,space_add,time_add,inner_add_right];ring
    rw [ha,add_smul]; abel
  map_smul' c v := by
    have ha : -(2*loc i (c • v)) = c * -(2*loc i v) := by
      rw [loc,loc,space_smul,time_smul,real_inner_smul_right];ring
    rw [ha,RingHom.id_apply,smul_add,smul_smul]

theorem refl_def (i : I) (v : V 8) :
    reflL i v = v + (-(2*loc i v)) • lift (root i) := rfl

theorem loc_ref (j i : I) (v : V 8) :
    loc j (reflL i v) = loc j v + 2*(1-⟪root j,root i⟫)*loc i v := by
  rw [loc,refl_def,space_add,space_smul,time_add,time_smul,lift_space,lift_time,
    inner_add_right,real_inner_smul_right]
  unfold loc;ring

theorem refl_sq (i : I) : (reflL i).toMatrix' * (reflL i).toMatrix' = 1 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  apply LinearMap.ext
  intro v
  change reflL i (reflL i v) = v
  rw [refl_def,loc_ref,real_inner_self_eq_norm_sq,root_norm,refl_def,add_assoc,← add_smul,
    show -(2*loc i v) + -(2*(loc i v+2*(1-2)*loc i v)) = 0 by ring,zero_smul,add_zero]

def reflG (i : I) : G 8 :=
  ⟨(reflL i).toMatrix',(reflL i).toMatrix',refl_sq i,refl_sq i⟩

theorem refl_act (i : I) (v : V 8) : act (reflG i) v = reflL i v :=
  LinearMap.toMatrix'_mulVec _ _

theorem refl_comm {i j : I} (he : edge i j) : reflG i * reflG j = reflG j * reflG i := by
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change act (reflG i * reflG j) v = act (reflG j * reflG i) v
  simp only [act_mul,refl_act]
  rw [refl_def i (reflL j v),refl_def j (reflL i v),loc_ref,loc_ref,
    edge_inner he,edge_inner (edge_rev he),refl_def,refl_def]
  simp only [sub_self,mul_zero,zero_mul,add_zero]
  abel

theorem refl_B (i : I) (v w : V 8) : B (reflL i v) (reflL i w)=B v w := by
  simp only [B,refl_def,time_add,time_smul,lift_time,space_add,space_smul,lift_space,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,root_norm]
  first | rw [real_inner_comm (space v) (root i)] | rw [real_inner_comm (root i) (space v)]
  unfold loc;ring

def hv (x : D) : V 8 := Sum.elim (fun i => x i) (fun _ => T x)
theorem hv_time (x : D) : time (hv x) = T x := rfl
theorem hv_space (x : D) : space (hv x) = x := by ext; rfl
theorem hv_zero : hv 0 = lift 0 := by
  funext i; cases i <;> simp [hv,lift,T_zero]
theorem hv_B (x y : D) : B (hv x) (hv y) = hyp x y := by rw [B,hv_time,hv_time,hv_space,hv_space,hyp]

def wall (i : I) (x : D) := ⟪root i,x⟫-T x
def flipD (i : I) (x : D) := x + (-(2*wall i x)) • root i
theorem loc_hv (i : I) (x : D) : loc i (hv x)=wall i x := by rw [loc,hv_space,hv_time,wall]

theorem refl_space (i : I) (x : D) : space (reflL i (hv x)) = flipD i x := by
  rw [refl_def,space_add,space_smul,lift_space,hv_space,loc_hv,flipD]

theorem refl_time (i : I) (x : D) : time (reflL i (hv x)) = T x - 2*wall i x := by
  rw [refl_def,time_add,time_smul,lift_time,hv_time,loc_hv];ring

theorem T_flip (i : I) (x : D) : T (flipD i x) = T x - 2*wall i x := by
  have hp : 0 < T x - 2*wall i x := by
    have hn : ‖root i‖ ≤ 3/2 := by nlinarith [root_norm i]
    unfold wall
    nlinarith [real_inner_le_norm (root i) x,T_gt x,norm_nonneg x]
  have he := refl_B i (hv x) (hv x)
  rw [hv_B,hyp_self,B,refl_space,refl_time,real_inner_self_eq_norm_sq] at he
  apply (sq_eq_sq₀ (T_pos _).le hp.le).mp
  rw [T_sq];nlinarith

theorem refl_hv (i : I) (x : D) : reflL i (hv x) = hv (flipD i x) := by
  funext j
  cases j with
  | inl j => exact congrArg (fun y : D => y j) (refl_space i x)
  | inr j => cases j;exact (refl_time i x).trans (T_flip i x).symm

theorem wall_flip (j i : I) (x : D) : wall j (flipD i x) =
    wall j x + 2*(1-⟪root j,root i⟫)*wall i x := by
  simpa only [refl_hv,loc_hv] using loc_ref j i (hv x)
end Mirror
end
noncomputable section
namespace Mirror
open Ahlfors Mirror.Tree

def permStep (i : I) : Equiv.Perm State :=
  ⟨step (col i),step (col i),step_twice _,step_twice _⟩

def letter (i : I) : G 8 × Equiv.Perm State := (reflG i,permStep i)
def world := Subgroup.closure (range letter)
abbrev W := ↥world
def gen (i : I) : W := ⟨letter i,Subgroup.subset_closure (mem_range_self i)⟩
def mat : W →* G 8 := (MonoidHom.fst _ _).comp world.subtype
theorem mat_gen (i : I) : mat (gen i)=reflG i := rfl

instance stateAction : MulAction W State :=
  MulAction.compHom State ((MonoidHom.snd (G 8) (Equiv.Perm State)).comp world.subtype)
theorem gen_step (i : I) (z : State) : gen i • z = step (col i) z := rfl

theorem gen_sq (i : I) : gen i * gen i = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext (refl_sq i)
  · exact Equiv.ext (step_twice (col i))

theorem gen_inv (i : I) : (gen i)⁻¹ = gen i := inv_eq_of_mul_eq_one_right (gen_sq i)

theorem whole (x : W) : x ∈ spanBy gen (fun _ => True) := by
  let H := spanBy gen (fun _ => True)
  have h : world ≤ H.map world.subtype := by
    change Subgroup.closure (range letter) ≤ H.map world.subtype
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨gen i,Subgroup.subset_closure ⟨i,trivial,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := h x.property
  exact (show y=x from Subtype.ext he) ▸ hy

theorem word_ind (P : W → Prop) (e : P 1) (h : ∀ i g, P g → P (gen i*g)) (g : W) : P g :=
  indInv gen_sq P e (fun i _ v _ => h i v) (whole g)

instance countW : Countable W := by
  let f := fun l : List I => (l.map gen).prod
  refine Function.Surjective.countable (f := f) ?_
  intro w
  refine word_ind (fun g => ∃ l, f l=g) ⟨[],rfl⟩ ?_ w
  rintro i g ⟨l,rfl⟩
  exact ⟨i::l,rfl⟩

theorem mat_B (g : W) (v w : V 8) : B (act (mat g) v) (act (mat g) w) = B v w := by
  refine word_ind (fun u => B (act (mat u) v) (act (mat u) w) = B v w) ?_ ?_ g
  · rw [map_one,act_one,act_one]
  intro i u hu
  rw [map_mul,mat_gen,act_mul,act_mul,refl_act,refl_act,refl_B,hu]

theorem mat_hv (g : W) (x : D) :
    act (mat g) (hv x) = hv (space (act (mat g) (hv x))) := by
  refine word_ind (fun u => act (mat u) (hv x) = hv (space (act (mat u) (hv x)))) ?_ ?_ g
  · rw [map_one,act_one,hv_space]
  intro i u hu
  rw [map_mul,mat_gen,act_mul,hu,refl_act,refl_hv,hv_space]

instance spatialAction : MulAction W D where
  smul g x := space (act (mat g) (hv x))
  one_smul x := by change space (act (mat 1) (hv x)) = x; rw [map_one,act_one,hv_space]
  mul_smul g h x := by
    change space (act (mat (g*h)) (hv x)) = space (act (mat g) (hv (space (act (mat h) (hv x)))))
    rw [map_mul,act_mul,← mat_hv]

theorem hv_smul (g : W) (x : D) : act (mat g) (hv x) = hv (g • x) := mat_hv g x
theorem gen_flip (i : I) (x : D) : gen i • x = flipD i x := by
  change space (act (mat (gen i)) (hv x)) = _
  rw [mat_gen,refl_act,refl_space]
theorem iso (g : W) (x y : D) : hyp (g • x) (g • y) = hyp x y := by
  rw [← hv_B,← hv_smul,← hv_smul,mat_B,hv_B]
theorem mat_orbit (g : W) : orbitPoint (mat g).val = foot (g • (0:D)) := by
  rw [← pt_origin,← hv_zero,hv_smul,pt,hv_time,hv_space,foot]
theorem mat_height (g : W) : (mat g).val (.inr ()) (.inr ()) = T (g • (0:D)) := by
  rw [← hv_time,← hv_smul,hv_zero,act_origin]
  rfl
theorem T_inv (g : W) : T (g⁻¹ • (0:D)) = T (g • (0:D)) := by
  rw [← hyp_zero,← iso g,smul_inv_smul,hyp_symm,hyp_zero]
theorem T_smul (g : W) (x : D) : T (g • x) = hyp (g⁻¹ • (0:D)) x := by
  rw [← hyp_zero,← iso g (g⁻¹ • (0:D)),smul_inv_smul]
end Mirror
end

noncomputable section
namespace Mirror
open Mirror.Tree
theorem palette : ∀ i j : Fin 12, j.val ∉ ban i.val → i.val ∉ ban j.val →
    (i.val < 3 ∨ 6 ≤ i.val ∧ i.val < 9 ↔ j.val < 3 ∨ 6 ≤ j.val ∧ j.val < 9) →
    i = j ∨ (north i < 2 ∧ north j ≠ 2) ∨ (north j < 2 ∧ north i ≠ 2) := by decide +kernel

theorem static {k : ℕ} (hk : 12 ≤ k) (z : State) : step k z = z := by
  unfold step
  split_ifs <;> first | omega | rfl

theorem perm_comm {i j : I} (he : edge i j) (z : State) :
    step (col i) (step (col j) z) = step (col j) (step (col i) z) := by
  by_cases hi : col i < 12
  · by_cases hj : col j < 12
    · have hp := palette ⟨col i,hi⟩ ⟨col j,hj⟩ (edge_allowed he (by omega))
        (edge_allowed (edge_rev he) (by omega))
      simp only [Fin.mk.injEq] at hp
      simp only [mapped _ hi,mapped _ hj]
      split_ifs with h k k
      · rcases hp (iff_of_true h k) with h|h|h
        · rw [h]
        · exact left_comm _ _ h.1 h.2 z
        · exact (left_comm _ _ h.1 h.2 z).symm
      · exact lr _ _ _
      · exact (lr _ _ _).symm
      · rcases hp (iff_of_false h k) with h|h|h
        · rw [h]
        · exact right_comm _ _ h.1 h.2 z
        · exact (right_comm _ _ h.1 h.2 z).symm
    · rw [static (le_of_not_gt hj),static (le_of_not_gt hj)]
  · rw [static (le_of_not_gt hi),static (le_of_not_gt hi)]

theorem comm_edge {i j : I} (he : edge i j) : gen i * gen j = gen j * gen i := by
  apply Subtype.ext
  apply Prod.ext
  · exact refl_comm he
  · exact Equiv.ext (perm_comm he)

theorem compatible_edge {i j : I} (he : edge i j) {z : State} (hz : legal (col i) z) :
    legal (col i) (gen j • z) := by
  by_cases hi : col i = 12
  · have hj : col j ≠ 2 ∧ col j ≠ 5 := by
      by_cases h : col j < 13
      · have k := edge_allowed he h
        rw [hi] at k
        simpa [ban] using k
      · omega
    rw [gen_step]
    exact Or.inr (avoid z (hz.resolve_left (not_not.mpr hi)) hj.1 hj.2)
  · exact Or.inl hi

theorem joined (i j : I) (hi : col i < 3) (hj : 3 ≤ col j) (hk : col j < 6)
    (A : Type) (t : I → A)
    (hs : ∀ u v, col u = col i → col v = col j → gen u * gen v = gen v * gen u → t u = t v) :
    t i = t j := by
  let K := fun u => if col u < 3 then col j else col i
  let R := fun u => (go u (K u)).2
  have hc (u : I) (hu : col u = col i ∨ col u = col j) : t u = t (hub (col i)) := by
    induction u using WellFounded.induction (measure R).wf with
    | h u ih =>
      have he : climb u (K u) := by
        have hlt : K u < 6 := by unfold K;split <;> omega
        have hc := climbs u (by omega) ⟨K u % 3,by omega⟩
        have hside : side (col u) + K u % 3 = K u := by
          unfold side K;split_ifs <;> omega
        rwa [hside] at hc
      rcases he with e|e
      · have he' : first u (K u) = hub (col i) := by
          unfold first K
          split_ifs <;> first | rfl | (congr 1;omega)
        rw [e.trans he']
      · let v := (go u (K u)).1
        have hv : col v = K u := e.1.1
        have hv' : col v = col i ∨ col v = col j := by unfold K at hv;split at hv <;> omega
        have hK : K v = col u := by unfold K at *;split at hv <;> split <;> omega
        have hR : R v < R u := by unfold R;rw [hK];exact e.2
        refine Eq.trans ?_ (ih v hR hv')
        have hc : gen u * gen v = gen v * gen u := comm_edge e.1.2
        unfold K at hv
        split at hv
        · exact hs _ _ (by omega) hv hc
        · exact (hs _ _ hv (by omega) hc.symm).symm
  exact (hc i (.inl rfl)).trans (hc j (.inr rfl)).symm

def duo : Duo I W :=
  ⟨gen,col,gen_sq,hub,fun k hk => hub_col ⟨k,by omega⟩,joined⟩
theorem compatible : duo.compatible := gen_step

theorem ready : duo.ready := by
  constructor
  · intro i hi he
    obtain ⟨hor,_,_,ha,hb,hc⟩ := (grid_ok i).2.2.2.1 hi he
    have hs (k : ℕ) (hk : k<3) : duo.covers i ((triple i).1+k) := by
      interval_cases k
      · exact ⟨_,ha.1,comm_edge ha.2⟩
      · exact ⟨_,hb.1,comm_edge hb.2⟩
      · exact ⟨_,hc.1,comm_edge hc.2⟩
    rcases hor with h|h
    · left;simpa only [h,zero_add] using hs
    · right;simpa only [h,add_comm 3] using hs
  · intro i hi k hl hu
    change col i = 12 at hi
    have hm := (grid_ok i).2.1 (by omega)
    rw [hi] at hm
    have he : i=75 := by simpa [nodes] using hm
    subst i
    have hc : col (hub k)=k := hub_col ⟨k,by omega⟩
    exact ⟨hub k,hc,comm_edge ((grid_ok _).2.2.2.2 (by omega) (by omega))⟩

end Mirror
end

noncomputable section
namespace Mirror
open Mirror.Tree
def Tile := {x : D | ∀ i, wall i x ≤ 0}

theorem tile_zero : (0:D) ∈ Tile := by intro i;simp [wall,T_zero]
theorem wall_zero (i : I) : wall i 0 = -1 := by simp [wall,T_zero]

theorem wall_rev (i : I) (x : D) : wall i (gen i • x) = -wall i x := by
  rw [gen_flip,wall_flip,real_inner_self_eq_norm_sq,root_norm];ring
theorem wall_keep {i j : I} (he : edge i j) (x : D) : wall j (gen i • x) = wall j x := by
  rw [gen_flip,wall_flip,edge_inner (edge_rev he)];ring

theorem wall_opp {i j : I} (hne : i≠j) (he : ¬edge i j) (x : D) :
    wall i x + wall j x < 0 := by
  have h : ‖root i + root j‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [norm_add_sq_real,root_norm,root_norm]
    linarith [(root_alt hne).resolve_left he]
  have hk := real_inner_le_norm (root i + root j) x
  rw [inner_add_left] at hk
  unfold wall
  nlinarith [norm_nonneg x,T_gt x]

theorem wall_out {i j : I} (hne : i≠j) (he : ¬edge i j) {x : D} (hx : wall i x ≤ 0) :
    wall j (gen i • x) < 0 := by
  have h := wall_opp hne he (gen i • x)
  rw [wall_rev] at h
  linarith

def allowed (b : Bool) (i : I) (z : State) := b=true → legal (col i) z

inductive Straight (b : Bool) : State → W → Prop
  | one (z) : Straight b z 1
  | push (i : I) (z : State) (w : W) (hi : allowed b i z)
      (hw : Straight b (gen i • z) w) (ho : wall i (w • (0:D)) < 0) :
      Straight b z (gen i * w)

variable {b : Bool} {z : State} {w : W}

theorem nz (hw : Straight b z w) (j : I) : wall j (w • (0:D)) ≠ 0 := by
  induction hw with
  | one z => rw [one_smul,wall_zero];norm_num
  | push i z w hi hw ho ih =>
    rw [mul_smul]
    by_cases h : i=j
    · subst j;rw [wall_rev];exact neg_ne_zero.mpr ho.ne
    by_cases he : edge i j
    · rw [wall_keep he];exact ih
    · exact (wall_out h he ho.le).ne

theorem twice (i : I) (x : State) : gen i • gen i • x=x := by rw [← mul_smul,gen_sq,one_smul]

theorem peel (hw : Straight b z w) (j : I) (hj : 0 < wall j (w • (0:D))) :
    allowed b j z ∧ Straight b (gen j • z) (gen j*w) := by
  induction hw with
  | one z => rw [one_smul,wall_zero] at hj;linarith
  | push i z w hi hw ho ih =>
    rw [mul_smul] at hj
    by_cases h : i=j
    · subst j;rw [← mul_assoc,gen_sq,one_mul];exact ⟨hi,hw⟩
    have he : edge i j := by
      by_contra hm
      exact hj.not_ge (wall_out h hm ho.le).le
    rw [wall_keep he] at hj
    obtain ⟨ha,hb⟩ := ih hj
    refine ⟨fun ht => ?_,?_⟩
    · simpa only [twice] using compatible_edge (edge_rev he) (ha ht)
    rw [← mul_assoc,← comm_edge he,mul_assoc]
    refine .push i _ _ (fun ht => compatible_edge he (hi ht)) ?_ ?_
    · rw [← mul_smul,comm_edge he,mul_smul];exact hb
    · rw [mul_smul,wall_keep (edge_rev he)];exact ho

theorem straighten (i : I) (hi : allowed b i z) (hw : Straight b (gen i • z) w) :
    Straight b z (gen i*w) := by
  rcases (nz hw i).lt_or_gt with h|h
  · exact .push i _ _ hi hw h
  · simpa only [twice] using (peel hw i h).2

theorem straight_all (w : W) : ∀ z, Straight false z w := by
  refine word_ind (fun v => ∀ z, Straight false z v) Straight.one ?_ w
  intro i g hg z
  exact straighten i (by intro h;contradiction) (hg _)

theorem straight_pass (hw : duo.Pass z w) : Straight true z w⁻¹ := by
  induction hw with
  | one z => rw [inv_one];exact .one _
  | push i z w hi hw ih =>
    change Straight true z (w*gen i)⁻¹
    rw [mul_inv_rev,gen_inv]
    exact straighten i (fun _ => hi) ih

def heart := duo.core compatible
theorem heart_fg : heart.FG := duo.core_fg compatible

theorem missing (g : W) (hg : g ∈ heart) : wall 75 (g • (0:D)) ≤ 0 := by
  have hw := straight_pass ((duo.core_pass compatible (heart.inv_mem hg)).2)
  rw [inv_inv] at hw
  by_contra! ht
  have h := (peel hw 75 ht).1 rfl
  exact (h.resolve_left (by decide +kernel)) L.one_mem

theorem follows {p : D} (hp : p ∈ Tile) (hw : Straight b z w) (j : I)
    (hj : wall j (w • (0:D)) < 0) : wall j (w • p) ≤ 0 := by
  induction hw generalizing j with
  | one z => rw [one_smul]; exact hp j
  | push i z w hi hw ho ih =>
    rw [mul_smul] at hj ⊢
    by_cases h : i=j
    · subst j;rw [wall_rev] at hj;linarith
    by_cases he : edge i j
    · rw [wall_keep he] at hj ⊢;exact ih j hj
    · exact (wall_out h he (by
        exact ih i ho)).le

theorem T_ref (i : I) (x : D) : T (gen i • x) = T x - 2*wall i x := by
  rw [gen_flip,T_flip]

theorem nearest {p : D} (hp : p ∈ Tile) (w : W) : T p ≤ T (w • p) := by
  have hh := straight_all w base
  generalize base = z at hh
  induction hh with
  | one z => rw [one_smul]
  | push i z w hi hw ho ih =>
    rw [mul_smul,T_ref]
    linarith [follows hp hw _ ho]

theorem separated (w : W) : w=1 ∨ 3 ≤ T (w • (0:D)) := by
  have hh := straight_all w base
  generalize base = z at hh
  induction hh with
  | one z => exact .inl rfl
  | push i z w hi hw ho ih =>
    right
    rw [mul_smul,T_ref]
    rcases ih with h|h
    · rw [h,one_smul,T_zero,wall_zero];norm_num
    · linarith

theorem agree {p y : D} (hp : p ∈ Tile) (g : W) (hg : g • y = p)
    (hh : ∀ v : W, v • y ∈ Tile → (v • base).2.2 ∉ L)
    (hw : Straight b z w) (he : T (w • p) ≤ T p) :
    w • p = p ∧ duo.Pass (g • base) w := by
  induction hw with
  | one z => exact ⟨one_smul _ _,.one _⟩
  | push i z w hi hw ho ih =>
    rw [mul_smul,T_ref] at he
    have hi := follows hp hw i ho
    obtain ⟨hwp,hwg⟩ := ih (by linarith)
    have hx : wall i (w • p) = 0 := by linarith [nearest hp w]
    have hv : (w*g) • y ∈ Tile := by rw [mul_smul,hg,hwp];exact hp
    constructor
    · rw [mul_smul,gen_flip,flipD,hx,mul_zero,neg_zero,zero_smul,add_zero,hwp]
    · refine duo.pass_mul hwg (duo.pass_one (i := i) (Or.inr ?_))
      rw [← mul_smul];exact hh _ hv

theorem bridge {y : D} (hh : ∀ v : W, v • y ∈ Tile → (v • base).2.2 ∉ L)
    {g k : W} (hg : g • y ∈ Tile) (hk : k • y ∈ Tile) :
    duo.Pass (g • base) (k*g⁻¹) := by
  refine (agree hg g rfl hh (straight_all (k*g⁻¹) base) ?_).2
  rw [mul_smul,inv_smul_smul]
  simpa only [mul_smul,inv_smul_smul] using nearest hk (g*k⁻¹)

theorem hyp_far {u v : W} (h : u ≠ v) :
    3 ≤ hyp (u • (0:D)) (v • (0:D)) := by
  rw [← iso u⁻¹,inv_smul_smul,hyp_zero,← mul_smul]
  exact (separated _).resolve_left (mt inv_mul_eq_one.mp h)

theorem heights_finite (r : ℝ) : {g : W | T (g • (0:D)) ≤ r}.Finite := by
  classical
  let S := {g : W | T (g • (0:D)) ≤ r}
  obtain ⟨t,_,ht,he⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:D) r)
    (show (0:ℝ) < 1 by norm_num)
  have hf (p : D) : {g : W | g • (0:D) ∈ ball p 1}.Subsingleton := by
    intro u hu v hv
    by_contra hne
    have hh := hyp_far hne
    have h1 := dist_triangle (u • (0:D)) p (v • (0:D))
    rw [dist_comm p] at h1
    have hl : dist (u • (0:D)) (v • (0:D)) < 2 := by
      linarith [mem_ball.mp hu,mem_ball.mp hv]
    rw [dist_eq_norm] at hl
    have hn := hyp_dist (u • (0:D)) (v • (0:D))
    nlinarith [norm_nonneg (u • (0:D)-v • (0:D)),sq_nonneg (T (u • (0:D))-T (v • (0:D)))]
  refine (ht.biUnion (fun p _ => (hf p).finite)).subset ?_
  intro g hg
  have hx : g • (0:D) ∈ closedBall (0:D) r := by
    rw [mem_closedBall,dist_zero_right];exact (T_gt _).le.trans hg
  obtain ⟨p,hp,hb⟩ := mem_iUnion₂.mp (he hx)
  exact mem_iUnion₂.mpr ⟨p,hp,hb⟩

theorem chamber_bound (g : W) (x : D) : T (g • (0:D)) ≤ 2*T (g • x)*T x := by
  have hh := hyp_triangle 0 (g • x) (g • (0:D))
  rw [hyp_zero,hyp_zero,iso,hyp_symm x,hyp_zero] at hh
  exact hh

theorem tile_near {g : W} {x : D} (hx : g • x ∈ Tile) : T (g • x) ≤ T x := by
  simpa only [inv_smul_smul] using nearest hx g⁻¹

theorem tile_bound {g : W} {x : D} (hx : g • x ∈ Tile) :
    T (g • (0:D)) ≤ 2*(1+‖x‖^2) := by
  rw [← T_sq, pow_two,← mul_assoc]
  exact (chamber_bound g x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tile_near hx) (by norm_num)) (T_pos x).le)

theorem cover (x : D) : ∃ g : W, g • x ∈ Tile := by
  classical
  let S := {g : W | T (g • x) ≤ T x}
  have hf : S.Finite := by
    refine (heights_finite (2*T x*T x)).subset fun g hg => ?_
    exact (chamber_bound g x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ)≤2)) (T_pos x).le)
  obtain ⟨g,hg,hmin⟩ := hf.toFinset.exists_min_image (fun g => T (g • x)) ⟨1,by simp [S]⟩
  refine ⟨g,fun i => ?_⟩
  by_contra! hi
  have he : T ((gen i*g) • x) < T (g • x) := by rw [mul_smul,T_ref];linarith
  have hh : T (g • x) ≤ T x := hf.mem_toFinset.mp hg
  exact he.not_ge (hmin _ (hf.mem_toFinset.mpr (he.le.trans hh)))

theorem chamber_closed (u : D) (g : W) : IsClosed {r : ℝ | g • ray u r ∈ Tile} := by
  have hc (k : W) : Continuous fun r => T (k • ray u r) := by
    simp only [T_smul]
    unfold hyp ray T
    fun_prop
  have he : {r : ℝ | g • ray u r ∈ Tile} =
      ⋂ i : I, {r : ℝ | T (g • ray u r) ≤ T ((gen i*g) • ray u r)} := by
    ext r
    simp only [Tile,mem_ofPred_eq,mem_iInter,mul_smul,T_ref]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  rw [he]; exact isClosed_iInter fun i => isClosed_le (hc _) (hc _)

def link (g k : W) := duo.Pass (g • base) (k*g⁻¹)
theorem link_id (g : W) : link g g := by rw [link,mul_inv_cancel];exact .one _
theorem link_trans {g k j : W} (h : link g k) (h' : link k j) : link g j := by
  have he : (k*g⁻¹) • (g • base) = k • base := by rw [mul_smul,inv_smul_smul]
  have hp := duo.pass_mul (show duo.Pass _ _ from h)
    (show duo.Pass ((k*g⁻¹) • (g • base)) (j*k⁻¹) by rw [he];exact h')
  rwa [← mul_assoc,inv_mul_cancel_right] at hp

theorem tail_link (u : D) (hu : ‖u‖ = 1) {l r : ℝ} (hl : 1 ≤ l) (hr : l ≤ r)
    (hh : ∀ s ≥ l, ∀ v : W, v • ray u s ∈ Tile → (v • base).2.2 ∉ L)
    {g k : W} (hg : g • ray u l ∈ Tile) (hk : k • ray u r ∈ Tile) :
    link g k := by
  let F := {v : W | T (v • (0:D)) ≤ 2*(1+r^2)}
  have hf : F.Finite := heights_finite _
  have hm {s : ℝ} (hs : s ∈ Icc l r) {v : W} (hv : v • ray u s ∈ Tile) : v ∈ F := by
    have hb := tile_bound hv
    rw [ray,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs] at hb
    exact hb.trans (by have hl' := hs.1;have hr' := hs.2;gcongr;linarith)
  let U := fun P : W → Prop => ⋃ v ∈ {v ∈ F | P v}, {s : ℝ | v • ray u s ∈ Tile}
  have hc (P : W → Prop) : IsClosed (U P) :=
    (hf.sep _).isClosed_biUnion fun v _ => chamber_closed u v
  let P := link g
  let Q := fun v => ¬ P v
  have hsub : Icc l r ⊆ U P ∪ U Q := by
    intro s hs
    obtain ⟨v,hv⟩ := cover (ray u s)
    by_cases h : P v
    · exact Or.inl (mem_iUnion₂.mpr ⟨v,⟨hm hs hv,h⟩,hv⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v,⟨hm hs hv,h⟩,hv⟩)
  by_contra hn
  have h1 : l ∈ Icc l r := left_mem_Icc.mpr hr
  have h2 : r ∈ Icc l r := right_mem_Icc.mpr hr
  obtain ⟨s,hs,hp,hq⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _ (hc P) (hc Q) hsub
    ⟨l,h1,mem_iUnion₂.mpr ⟨g,⟨hm h1 hg,link_id _⟩,hg⟩⟩
    ⟨r,h2,mem_iUnion₂.mpr ⟨k,⟨hm h2 hk,hn⟩,hk⟩⟩
  obtain ⟨v,hv,hs1⟩ := mem_iUnion₂.mp hp
  obtain ⟨w,hw,hs2⟩ := mem_iUnion₂.mp hq
  exact hw.2 (link_trans hv.2 (bridge (hh s hs.1) hs1 hs2))

def sheet (q : Q0) : State := (basePort,basePort,q)

theorem state_form (w : W) (p t : Port) :
    ∃ p' t' u v, ∀ q : Q0, w • (show State from (p,t,q)) = (p',t',u*q*v⁻¹) := by
  refine word_ind (fun g => ∃ p' t' u v, ∀ q : Q0, g • (show State from (p,t,q)) =
    (p',t',u*q*v⁻¹)) ⟨p,t,1,1,by simp⟩ ?_ w
  rintro i g ⟨p',t',u,v,he⟩
  obtain ⟨s,l,a,b,ha⟩ := step_cocycle (col i) p' t'
  refine ⟨s,l,a*u,b*v,fun q => ?_⟩
  rw [mul_smul,he,gen_step,ha,mul_inv_rev]
  simp only [mul_assoc]

def K : Subgroup W where
  carrier := {g | ∃ u v : Q0, ∀ q, g • sheet q = sheet (u*q*v⁻¹)}
  one_mem' := ⟨1,1,by simp⟩
  mul_mem' := by
    rintro x y ⟨u,v,he⟩ ⟨a,b,ha⟩
    refine ⟨u*a,v*b,fun q => ?_⟩
    rw [mul_smul,ha,he,mul_inv_rev]
    simp only [mul_assoc]
  inv_mem' := by
    rintro x ⟨u,v,he⟩
    refine ⟨u⁻¹,v⁻¹,fun q => ?_⟩
    rw [inv_smul_eq_iff,he]
    congr 1
    group

def label (k : K) := (k.val • base).2.2
theorem label_eq (k : K) : k.val • base = sheet (label k) := by
  obtain ⟨u,v,he⟩ := k.property
  unfold label
  change k.val • sheet 1 = sheet ((k.val • sheet 1).2.2)
  rw [he];rfl

theorem pure_exists (u : Q0) : ∃ g : K, ∀ q, g.val • sheet q = sheet (u*q) := by
  obtain ⟨x,_,he⟩ := travel (duo.offersL compatible) basePort basePort u
  have ht : ∀ q, x • sheet q = sheet (u*q) := he basePort
  exact ⟨⟨x,u,1,by simp [ht]⟩,ht⟩

def pureK (u : Q0) := (pure_exists u).choose

theorem label_pure (u : Q0) (k : K) : label (pureK u * k) = u * label k := by
  change (((pureK u).val * k.val) • base).2.2 = _
  rw [mul_smul]
  rw [label_eq,(show ∀ q, (pureK u).val • sheet q = sheet (u*q) from (pure_exists u).choose_spec)]
  rfl

theorem label_cov (g : K) (x : ℕ) :
    ∃ z : ℕ, ∃ e : Equiv.Perm ℕ, ∀ k : K, piQ (label (g*k)) z = e (piQ (label k) x) := by
  obtain ⟨u,v,he⟩ := g.property
  refine ⟨piQ v x,piQ u,fun k => ?_⟩
  have hh : label (g*k) = u*label k*v⁻¹ := by
    change ((g.val*k.val) • base).2.2 = _
    rw [mul_smul,label_eq,he];rfl
  rw [hh,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    show (piQ v)⁻¹ (piQ v x) = x from (piQ v).symm_apply_apply x]

open scoped Classical in
def marking : Marking ballModel K ℕ where
  o := 0
  iso := fun g => iso g.val
  finite := by
    intro r
    have he := (heights_finite r).preimage (f := fun g : K => g.val) Subtype.val_injective.injOn
    change {g : K | hyp 0 (g.val • (0:D)) ≤ r}.Finite
    simp only [hyp_zero]
    exact he
  mark := fun k => piQ (label k)
  cov := label_cov
  mover := Finset.univ.image fun i : Fin 4 => pureK (spread i)
  gap := by
    intro B
    obtain ⟨i,hi⟩ := spread_gap B
    refine ⟨pureK (spread i),Finset.mem_image_of_mem _ (Finset.mem_univ i),
      piQ (spread i),fun k x => ?_,hi⟩
    rw [label_pure,map_mul,Equiv.Perm.mul_apply]

theorem rep_exists (p t : Port) :
    ∃ w : W, ∀ q : Q0, w • sheet q = (p,t,q) := by
  obtain ⟨x,_,hx⟩ := travel (duo.offersL compatible) basePort p 1
  obtain ⟨y,_,hy⟩ := travel (duo.offersR compatible) basePort t 1
  refine ⟨y*x,fun q => ?_⟩
  have he : x • sheet q = (p,basePort,q) := by simpa [sheet] using hx basePort q
  rw [mul_smul,he]
  simpa [swap] using hy p q⁻¹

def rep (p : Port × Port) := (rep_exists p.1 p.2).choose
abbrev Marked := {g : K // label g ∈ L}
def placement (p : Port × Port) (k : Marked) : W := rep p * k.val.val

theorem place_marked (w : W) (hw : (w • base).2.2 ∈ L) :
    ∃ p : Port × Port, ∃ k : Marked, w=placement p k := by
  obtain ⟨p,t,u,v,h⟩ := state_form w basePort basePort
  let a := rep (p,t)
  have he (q : Q0) : (a⁻¹*w) • sheet q = sheet (u*q*v⁻¹) := by
    rw [mul_smul,inv_smul_eq_iff]
    exact (h _).trans ((rep_exists p t).choose_spec _).symm
  let k : K := ⟨a⁻¹*w,u,v,he⟩
  have hq : label k = (w • base).2.2 := by
    change ((a⁻¹*w) • sheet 1).2.2 = (w • (show State from (basePort,basePort,1))).2.2
    rw [he,h];rfl
  refine ⟨(p,t),⟨k,hq ▸ hw⟩,?_⟩
  change w = a * (a⁻¹*w)
  rw [mul_inv_cancel_left]

theorem marked_bound (p : Port × Port) :
    ∃ B : ℝ, ∀ x : D, ∀ J : Finset Marked,
      ∑ k ∈ J, 1 / hyp x (placement p k • (0:D))^7 ≤ B := by
  classical
  obtain ⟨C,_,hC⟩ := uniform_marked_sum marking
  refine ⟨C,fun x J => ?_⟩
  let e : Marked ↪ K := ⟨Subtype.val,Subtype.val_injective⟩
  have h := hC ((rep p)⁻¹ • x) 0 0 (J.map e) (by
    rintro k hk
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hk
    exact (fixed_iff _).mp v.property)
  rw [Finset.sum_map] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro k _
  change 1/hyp x ((rep p*k.val.val) • (0:D))^7 =
    1/hyp ((rep p)⁻¹ • x) (k.val.val • (0:D))^7
  rw [mul_smul,← iso (rep p) ((rep p)⁻¹ • x),smul_inv_smul]

theorem tile_poly {x : D} (hx : x ∈ Tile) : foot x ∈ wallPoly := by
  intro i
  rw [foot,real_inner_smul_right,← div_eq_inv_mul,div_le_iff₀ (T_pos x),one_mul]
  exact sub_nonpos.mp (hx i)

theorem tile_patches :
    ∃ (F : Finset D) (C : ℝ), 1 ≤ C ∧
      ∀ x ∈ Tile, ∃ c ∈ F, ∃ k, dist x (patch c k) ≤ rad C k := by
  obtain ⟨F,C,hC,hF,hc⟩ := taper_finite perm_ok
  refine ⟨F,C,hC,fun x hx => ?_⟩
  obtain ⟨c,hm,hd⟩ := hc _ (tile_poly hx)
  exact ⟨c,hm,patch_cover x c (hF c hm) C hC hd⟩

def hit (p : Port × Port) (k : Marked) := cone (fun x => placement p k • x) Tile

theorem marked_rare (p : Port × Port) : surf {u | {k | u ∈ hit p k}.Infinite}=0 :=
  rare_ae (cone_bound (fun k x => placement p k • x) (fun _ => iso _) (marked_bound p) tile_patches)

def frequent := ⋃ p : Port × Port, {u | {k | u ∈ hit p k}.Infinite}

theorem frequent_null : surf frequent = 0 := measure_iUnion_null marked_rare

theorem bad_finite {u : D} (hu : ‖u‖=1) (hf : u ∉ frequent) :
    {g : W | (g • base).2.2 ∈ L ∧ ∃ r : ℝ, 1 ≤ r ∧ g • ray u r ∈ Tile}.Finite := by
  have h (p : Port × Port) : {k | u ∈ hit p k}.Finite :=
    not_not.mp (fun hi => hf (mem_iUnion.mpr ⟨p,hi⟩))
  refine (Set.finite_iUnion (fun p => (h p).image (placement p))).subset ?_
  rintro w ⟨hw,he⟩
  obtain ⟨p,k,rfl⟩ := place_marked _ hw
  exact mem_iUnion.mpr ⟨p,k,⟨hu,he⟩,rfl⟩

end Mirror
namespace Ahlfors
variable {n : ℕ}
def Preserves (A : Matrix (LorentzIndex n) (LorentzIndex n) ℝ) : Prop :=
  0 < A (.inr ()) (.inr ()) ∧ ∀ x, lorentzSq (A.mulVec x) = lorentzSq x

theorem B_add (x y : V n) :
    B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
  have hs : space (x + y) = space x + space y := by ext; rfl
  have ht : time (x + y) = time x + time y := rfl
  simp only [B, hs, ht, inner_add_left, inner_add_right, real_inner_comm (space y) (space x)]
  ring

theorem B_act {g : G n} (hg : Preserves g.val) (x y : V n) :
    B (act g x) (act g y) = B x y := by
  have h (v : V n) : B (act g v) (act g v) = B v v := by
    rw [B_self, B_self, act, hg.2]
  have hxy := h (x + y)
  have ha : act g (x + y) = act g x + act g y := Matrix.mulVec_add _ _ _
  rw [ha, B_add, B_add, h x, h y] at hxy
  linarith

theorem B_shift {g : G n} (hg : Preserves g.val) (x y : V n) :
    B (act g x) y = B x (act g⁻¹ y) := by
  have h := B_act hg x (act g⁻¹ y)
  rwa [← act_mul, mul_inv_cancel, act_one] at h

theorem B_zero (x : V n) : B x (lift 0) = time x := by simp [B, lift_space, lift_time]

theorem B_zero' (x : V n) : B (lift 0) x = time x := by simp [B, lift_space, lift_time]

theorem height_inv {g : G n} (hg : Preserves g.val) :
    height g⁻¹ = height g := by
  rw [height, height, ← B_zero', ← B_shift hg, B_zero]

theorem height_pos {g : G n} (hg : Preserves g.val) : 0 < height g := by
  rw [height, act_origin]
  exact hg.1

theorem B_pt {x y : V n} (hx : 0 < time x) (hy : 0 < time y) :
    B x y = time x * time y * (1 - ⟪pt x, pt y⟫) := by
  simp only [B, pt, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem B_exact {x : V n} (hx : 0 < time x) :
    B x x = time x ^ 2 * (1 - ‖pt x‖ ^ 2) := by
  rw [B_pt hx hx, real_inner_self_eq_norm_sq, sq (time x)]

theorem height_eq {g : G n} (hg : Preserves g.val) :
    height g ^ 2 * (1 - ‖orbitPoint g.val‖ ^ 2) = 1 := by
  rw [← pt_origin, height, ← B_exact (height_pos hg), B_act hg, B_lift]
  simp

theorem norm_orbit_lt {g : G n} (hg : Preserves g.val) :
    ‖orbitPoint g.val‖ < 1 := by
  have h := height_eq hg
  by_contra! hn
  have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (height g))
    (show 1 - ‖orbitPoint g.val‖ ^ 2 ≤ 0 by nlinarith)
  linarith

theorem height_ge_one {g : G n} (hg : Preserves g.val) : 1 ≤ height g := by
  nlinarith [height_pos hg, height_eq hg, sq_nonneg (height g * ‖orbitPoint g.val‖)]

theorem pt_lift (x : E n) : pt (lift x) = x := by simp [pt, lift_time, lift_space]

theorem time_lift {g : G n} (hg : Preserves g.val) (w : E n) :
    time (act g (lift w)) = height g * (1 - ⟪w, orbitPoint (g⁻¹).val⟫) := by
  have hgi : 0 < time (act g⁻¹ (lift 0)) := by
    change 0 < height g⁻¹
    rw [height_inv hg]
    exact height_pos hg
  rw [← B_zero, B_shift hg, B_pt (by rw [lift_time]; norm_num) hgi, lift_time, pt_lift,
    pt_origin, one_mul]
  rw [show time (act g⁻¹ (lift 0)) = height g from height_inv hg]

theorem cosine_upper {x y : E n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    1 - ⟪x, y⟫ ≤ 2 := by
  have h : |⟪x, y⟫| ≤ 1 :=
    (abs_real_inner_le_norm x y).trans (mul_le_one₀ hx (norm_nonneg _) hy)
  linarith [(abs_le.mp h).1]

theorem boundary_unit {g : G n} (hg : Preserves g.val)
    {w : E n} (hw : ‖w‖ = 1) (ht : 0 < time (act g (lift w))) :
    ‖pt (act g (lift w))‖ = 1 := by
  have h := B_exact ht
  rw [B_act hg, B_lift, real_inner_self_eq_norm_sq, hw] at h
  have h₀ : 1 - ‖pt (act g (lift w))‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (show time (act g (lift w)) ^ 2 *
      (1 - ‖pt (act g (lift w))‖ ^ 2) = 0 by linarith)).resolve_left (by positivity)
  nlinarith [norm_nonneg (pt (act g (lift w)))]

def boundary (g : G n) (w : E n) : E n := pt (act g (lift w))

theorem B_unit_pt {x y : V n} (hx : 0 < time x) (hy : 0 < time y)
    (h₁ : ‖pt x‖ = 1) (h₂ : ‖pt y‖ = 1) :
    2 * B x y = time x * time y * dist (pt x) (pt y) ^ 2 := by
  rw [B_pt hx hy, dist_eq_norm, norm_sub_sq_real, h₁, h₂]
  ring

theorem isHyperbolicIsometry_inv {g : G n} (hg : Preserves g.val) :
    Preserves (g⁻¹).val := by
  refine ⟨?_, ?_⟩
  · have he : (g⁻¹).val (.inr ()) (.inr ()) = height g⁻¹ := by
      rw [height, act_origin]
      rfl
    rw [he, height_inv hg]
    exact height_pos hg
  · intro x
    have h1 := hg.2 ((g⁻¹).val.mulVec x)
    rw [Matrix.mulVec_mulVec] at h1
    change lorentzSq ((g * g⁻¹).val.mulVec x) = lorentzSq ((g⁻¹).val.mulVec x) at h1
    rw [mul_inv_cancel] at h1
    simpa using h1.symm

theorem time_lift_bounds {g : G n} (hg : Preserves g.val)
    {x : E n} (hx : ‖x‖ ≤ 1) :
    (2 * height g)⁻¹ ≤ time (act g (lift x)) ∧ time (act g (lift x)) ≤ 2 * height g := by
  have hgi := isHyperbolicIsometry_inv hg
  have ht : 0 < height g := height_pos hg
  have hti : height g⁻¹ = height g := height_inv hg
  have hp : ‖orbitPoint (g⁻¹).val‖ < 1 := norm_orbit_lt hgi
  have hinner : ⟪x, orbitPoint (g⁻¹).val⟫ ≤ ‖orbitPoint (g⁻¹).val‖ :=
    (real_inner_le_norm x _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
  have hsq : height g ^ 2 * (1 - ‖orbitPoint (g⁻¹).val‖ ^ 2) = 1 := by
    rw [← hti]
    exact height_eq hgi
  have hlo1 : (2 * height g ^ 2)⁻¹ ≤ 1 - ‖orbitPoint (g⁻¹).val‖ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : 1 + ‖orbitPoint (g⁻¹).val‖ ≤ 2 := by linarith
    have h2 : 0 ≤ 1 - ‖orbitPoint (g⁻¹).val‖ := by linarith
    calc
      1 = height g ^ 2 * (1 - ‖orbitPoint (g⁻¹).val‖ ^ 2) := hsq.symm
      _ = height g ^ 2 * (1 + ‖orbitPoint (g⁻¹).val‖) * (1 - ‖orbitPoint (g⁻¹).val‖) := by ring
      _ ≤ height g ^ 2 * 2 * (1 - ‖orbitPoint (g⁻¹).val‖) := by gcongr
      _ = (1 - ‖orbitPoint (g⁻¹).val‖) * (2 * height g ^ 2) := by ring
  rw [time_lift hg]
  constructor
  · calc
      (2 * height g)⁻¹ = height g * (2 * height g ^ 2)⁻¹ := by
        field_simp [ht.ne']
      _ ≤ height g * (1 - ‖orbitPoint (g⁻¹).val‖) := mul_le_mul_of_nonneg_left hlo1 ht.le
      _ ≤ height g * (1 - ⟪x, orbitPoint (g⁻¹).val⟫) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (cosine_upper hx hp.le) ht.le

theorem time_lift_pos {g : G n} (hg : Preserves g.val)
    {x : E n} (hx : ‖x‖ ≤ 1) : 0 < time (act g (lift x)) :=
  lt_of_lt_of_le (inv_pos.mpr (mul_pos (by norm_num) (height_pos hg))) (time_lift_bounds hg hx).1

theorem lift_pt {v : V n} (hv : 0 < time v) : time v • lift (pt v) = v := by
  funext i
  cases i with
  | inl i =>
    simp [lift, pt, space, hv.ne']
  | inr i =>
    cases i
    simp [lift, time]

theorem act_smul (g : G n) (c : ℝ) (v : V n) : act g (c • v) = c • act g v :=
  Matrix.mulVec_smul _ _ _

theorem boundary_mul {g h : G n} (hh : Preserves h.val)
    {x : E n} (hx : ‖x‖ ≤ 1) :
    boundary (g * h) x = boundary g (boundary h x) := by
  have hth := time_lift_pos hh hx
  have h1 : act (g * h) (lift x) = time (act h (lift x)) • act g (lift (boundary h x)) := by
    rw [act_mul, ← act_smul, boundary, lift_pt hth]
  change pt (act (g * h) (lift x)) = pt (act g (lift (boundary h x)))
  rw [h1]
  ext i
  simp only [pt, time, space, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  have hth' : act h (lift x) (Sum.inr ()) ≠ 0 := hth.ne'
  rw [mul_inv_rev, mul_assoc, ← mul_assoc (act h (lift x) (Sum.inr ()))⁻¹,
    inv_mul_cancel₀ hth', one_mul]

theorem boundary_one (x : E n) : boundary (1 : G n) x = x := by
  simp [boundary, act_one, pt_lift]

theorem boundary_inv_left {g : G n} (hg : Preserves g.val)
    {x : E n} (hx : ‖x‖ ≤ 1) :
    boundary g⁻¹ (boundary g x) = x := by
  rw [← boundary_mul hg hx, inv_mul_cancel, boundary_one]

theorem continuousOn_boundary {g : G n} (hg : Preserves g.val) :
    ContinuousOn (boundary g) (closedBall 0 1) := by
  have hlin : Continuous (fun x : E n => act g (lift x)) := by
    apply continuous_pi
    intro i
    change Continuous fun x : E n => ∑ j : LorentzIndex n, g.val i j * lift x j
    apply continuous_finsetSum
    intro j _
    refine continuous_const.mul ?_
    cases j with
    | inl j => exact PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j
    | inr j => exact continuous_const
  have htime : Continuous fun x : E n => time (act g (lift x)) :=
    show Continuous ((fun v : V n => v (.inr ())) ∘ fun x => act g (lift x)) from
      (continuous_apply (.inr ())).comp hlin
  have hspace : Continuous fun x : E n => space (act g (lift x)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (continuous_pi fun i =>
        show Continuous ((fun v : V n => v (.inl i)) ∘ fun x => act g (lift x)) from
          (continuous_apply (.inl i)).comp hlin)
  have hne : ∀ x ∈ closedBall (0 : E n) 1, time (act g (lift x)) ≠ 0 := fun x hx =>
    (time_lift_pos hg (by simpa [mem_closedBall, dist_zero_right] using hx)).ne'
  exact (htime.continuousOn.inv₀ hne).smul hspace.continuousOn

theorem boundary_dist_sq {g : G n} (hg : Preserves g.val)
    {x y : E n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    time (act g (lift x)) * time (act g (lift y)) * dist (boundary g x) (boundary g y) ^ 2 =
      dist x y ^ 2 := by
  have htx := time_lift_pos hg hx.le
  have hty := time_lift_pos hg hy.le
  have hbx := boundary_unit hg hx htx
  have hby := boundary_unit hg hy hty
  unfold boundary
  rw [← B_unit_pt htx hty hbx hby, B_act hg,
    B_unit_pt (by rw [lift_time]; norm_num) (by rw [lift_time]; norm_num)
      (by rw [pt_lift, hx]) (by rw [pt_lift, hy]), lift_time, lift_time,
    pt_lift, pt_lift, one_mul, one_mul]

theorem boundary_dist_le {g : G n} (hg : Preserves g.val)
    {x y : E n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (boundary g x) (boundary g y) ≤ 2 * height g * dist x y := by
  have ht := height_pos hg
  have hlo_x := (time_lift_bounds hg hx.le).1
  have hlo_y := (time_lift_bounds hg hy.le).1
  have hsq : dist (boundary g x) (boundary g y) ^ 2 ≤ (2 * height g * dist x y) ^ 2 := by
    have hmul : (2 * height g)⁻¹ * (2 * height g)⁻¹ * dist (boundary g x) (boundary g y) ^ 2 ≤
        dist x y ^ 2 := by
      rw [← boundary_dist_sq hg hx hy]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hlo_x hlo_y (inv_pos.mpr (by positivity)).le (time_lift_pos hg hx.le).le)
        (sq_nonneg _)
    have hpos : (0 : ℝ) < (2 * height g) ^ 2 := by positivity
    have hmul' := mul_le_mul_of_nonneg_left hmul hpos.le
    have hlhs : (2 * height g) ^ 2 * ((2 * height g)⁻¹ * (2 * height g)⁻¹ *
        dist (boundary g x) (boundary g y) ^ 2) = dist (boundary g x) (boundary g y) ^ 2 := by
      field_simp [ht.ne']
    nlinarith [hlhs]
  exact le_of_sq_le_sq hsq (by positivity)

theorem boundary_null_image {g : G n} (hg : Preserves g.val)
    {d : ℝ} (hd : 0 ≤ d) {s : Set (E n)} (hs : ∀ x ∈ s, ‖x‖ = 1)
    (hz : μH[d] s = 0) :
    μH[d] (boundary g '' s) = 0 := by
  let K : ℝ≥0 := ⟨2 * height g, mul_nonneg (by norm_num) (height_pos hg).le⟩
  let f : s → E n := fun x => boundary g x.val
  have hlip : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact boundary_dist_le hg (hs x.val x.property) (hs y.val y.property)
  have hle := hlip.hausdorffMeasure_image_le hd univ
  have him : f '' univ = boundary g '' s := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  have hsub : μH[d] (univ : Set s) = μH[d] s := by
    have h := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (d := d) (Or.inl hd) univ
    rw [image_univ, Subtype.range_coe] at h
    exact h.symm
  rw [him, hsub, hz, mul_zero] at hle
  exact le_antisymm hle bot_le

end Ahlfors
namespace Mirror
open Ahlfors Mirror.Tree

theorem mat_preserves (g : W) : Preserves (mat g).val := by
  refine ⟨by rw [mat_height];exact T_pos _,fun x => ?_⟩
  have h := mat_B g x x
  rw [B_self,B_self] at h
  exact neg_injective h

def sky (g : W) := boundary (mat g)

theorem sky_inv (g : W) {x : D} (hx : ‖x‖ ≤ 1) : sky g⁻¹ (sky g x) = x := by
  rw [sky,sky,map_inv,boundary_inv_left (mat_preserves g) hx]

theorem sky_cont (g : W) : ContinuousOn (sky g) (closedBall 0 1) :=
  continuousOn_boundary (mat_preserves g)
theorem sky_unit (g : W) {x : D} (hx : ‖x‖=1) : ‖sky g x‖=1 :=
  boundary_unit (mat_preserves g) hx (time_lift_pos (mat_preserves g) hx.le)
theorem sky_foot (g : W) (x : D) : sky g (foot x) = foot (g • x) := by
  have he (y : D) : pt (hv y) = foot y := by rw [pt,hv_time,hv_space,foot]
  have hv' : 0 < time (hv x) := T_pos x
  have h1 : act (mat g) (hv x) = time (hv x) • act (mat g) (lift (foot x)) := by
    rw [← act_smul,← he,lift_pt hv']
  rw [sky,boundary,← he (g • x),← hv_smul,h1,pt,pt,space_smul,time_smul,
    smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hv'.ne',mul_one]

def corners := wallPoly ∩ sphere (0:D) 1
theorem corners_finite : corners.Finite := by
  obtain ⟨F,C,_,_,hc⟩ := taper_finite perm_ok
  refine F.finite_toSet.subset ?_
  rintro x ⟨hx,hu⟩
  obtain ⟨v,hv,hd⟩ := hc x hx
  rw [mem_sphere,dist_zero_right] at hu
  rw [hu,one_pow,sub_self,mul_zero] at hd
  exact (dist_le_zero.mp hd) ▸ hv

def cusps := ⋃ g : W, sky g '' corners

theorem corner_null : surf corners = 0 := by
  obtain ⟨C,_,h⟩ := surf_cost
  have he (x : D) (hx : x ∈ corners) : surf {x}=0 := by
    have hu : ‖x‖ = 1 := by simpa [mem_sphere] using hx.2
    have h1 := h {x} 0 le_rfl (by simp [hu]) (by simp)
    simpa using h1
  simpa using measure_biUnion_null_iff (μ := surf) corners_finite.countable
    (s := fun x => ({x} : Set D)) |>.mpr he

theorem cusps_null : surf cusps = 0 := by
  refine measure_iUnion_null fun g => ?_
  exact boundary_null_image (mat_preserves g) (by norm_num : (0:ℝ) ≤ 7)
    (fun x hx => by simpa [mem_sphere] using hx.2) corner_null

theorem ray_limit {u : D} (hu : ‖u‖=1) :
    Tendsto (fun r => foot (ray u r)) atTop (𝓝 u) := by
  have hlim : Tendsto (fun r : ℝ => r / T (ray u r)) atTop (𝓝 1) := by
    have ha : Tendsto (fun r : ℝ => 1-1/r) atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      have ht := T_pos (ray u r)
      have hh : T (ray u r)^2 = 1+r^2 := by
        rw [T_sq,ray,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
      have hs : r ≤ T (ray u r) := by nlinarith
      have hl : T (ray u r) ≤ r+1 := by nlinarith
      field_simp
      nlinarith
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      have ht := T_gt (ray u r)
      rw [show ‖ray u r‖=r by rw [ray,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hr]] at ht
      exact (div_le_iff₀ (T_pos _)).mpr (by simpa using ht.le)
  have he : (fun r => foot (ray u r)) = fun r => (r / T (ray u r)) • u := by
    funext r;rw [foot,ray,smul_smul,div_eq_inv_mul]
  rw [he]
  simpa using hlim.smul (tendsto_const_nhds (x := u))

theorem sky_limit {α : Type} {l : Filter α} {x : α → D} {u : D} (g : W)
    (hu : ‖u‖=1) (hh : Tendsto (fun i => foot (x i)) l (𝓝 u)) :
    Tendsto (fun i => foot (g • x i)) l (𝓝 (sky g u)) := by
  have ht := (sky_cont g) u (by simp [hu])
  have he := ht.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall
    fun i => mem_closedBall.mpr (by rw [dist_zero_right];exact (foot_lt _).le)⟩)
  simpa only [Function.comp_def,sky_foot] using he

theorem leaves {u : D} (hu : ‖u‖=1) (hc : u ∉ cusps) (g : W) :
    ∀ᶠ r : ℝ in atTop, g • ray u r ∉ Tile := by
  by_contra hn
  have h : ∃ᶠ r : ℝ in atTop, g • ray u r ∈ Tile := hn
  have he : sky g u ∈ wallPoly :=
    wall_closed.mem_of_frequently_of_tendsto (h.mono fun _ hx => tile_poly hx)
      (sky_limit g hu (ray_limit hu))
  exact hc (mem_iUnion.mpr ⟨g⁻¹,sky g u,⟨he,by simp [sky_unit g hu]⟩,sky_inv g hu.le⟩)

theorem eventual_clean {u : D} (hu : ‖u‖=1) (hc : u ∉ cusps) (hf : u ∉ frequent) :
    ∃ l : ℝ, 1 ≤ l ∧ ∀ r ≥ l, ∀ g : W, g • ray u r ∈ Tile → (g • base).2.2 ∉ L := by
  have he := ((bad_finite hu hf).eventually_all (p := fun g r => g • ray u r ∉ Tile)).mpr
    fun g _ => leaves hu hc g
  obtain ⟨l,hl⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and he)
  exact ⟨l,(hl l le_rfl).1,fun r hr g hg hL =>
    (hl r hr).2 g ⟨hL,r,(hl r hr).1,hg⟩ hg⟩

theorem far_centers {u : D} (hu : ‖u‖=1) (hc : u ∉ cusps) (A : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ g : W, g • ray u r ∈ Tile → A < T (g • (0:D)) := by
  have he := ((heights_finite A).eventually_all (p := fun g r => g • ray u r ∉ Tile)).mpr
    fun g _ => leaves hu hc g
  exact he.mono fun r hr g hg => lt_of_not_ge fun h => hr g h hg

def sg (w : W) := (mat w).val.det
theorem sg_one : sg 1 = 1 := by rw [sg,map_one];exact Matrix.det_one
theorem sg_mul (x y : W) : sg (x*y) = sg x*sg y := by
  rw [sg,map_mul]
  exact Matrix.det_mul _ _
theorem sg_sq (w : W) : sg w * sg w = 1 := by
  refine word_ind (fun u => sg u * sg u = 1) (by rw [sg_one,one_mul]) ?_ w
  intro i u hu
  have hh : sg (gen i) * sg (gen i)=1 := by rw [← sg_mul,gen_sq,sg_one]
  rw [sg_mul,mul_mul_mul_comm,hu,hh,one_mul]
theorem sg_inv (w : W) : sg w⁻¹ = sg w := by
  calc
    _ = sg w⁻¹ * (sg w * sg w) := by rw [sg_sq,mul_one]
    _ = _ := by rw [← mul_assoc,← sg_mul,inv_mul_cancel,sg_one,one_mul]

theorem sg_neg {w : W} (h : sg w ≠ 1) : sg w = -1 := by
  have h₁ : (sg w-1)*(sg w+1)=0 := by nlinarith [sg_sq w]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr h))

def evenH : Subgroup W where
  carrier := {w | w ∈ heart ∧ sg w=1}
  one_mem' := ⟨heart.one_mem,sg_one⟩
  mul_mem' := fun {x y} hx hy => ⟨heart.mul_mem hx.1 hy.1,by rw [sg_mul,hx.2,hy.2,one_mul]⟩
  inv_mem' := fun {x} hx => ⟨heart.inv_mem hx.1,by rw [sg_inv,hx.2]⟩

theorem even_fg : evenH.FG := by
  classical
  refine fg_sub heart_fg (fun _ h => h.1) (fun w => decide (sg w=1)) ?_
  intro u hu v hv he
  have hsg : sg u=sg v := by
    by_cases ha : sg u=1
    · have hb : sg v = 1 := by simpa [ha] using he.symm
      exact ha.trans hb.symm
    · have hb : sg v ≠ 1 := by simpa [ha] using he.symm
      rw [sg_neg ha,sg_neg hb]
  exact ⟨heart.mul_mem (heart.inv_mem hu) hv,by rw [sg_mul,sg_inv,hsg,sg_sq]⟩

theorem repair : ∃ C : ℝ, 1 ≤ C ∧ ∀ w ∈ heart,
    ∃ b : W, T (b • (0:D)) ≤ C ∧ w*b ∈ evenH := by
  by_cases h : ∃ g ∈ heart, sg g ≠ 1
  · obtain ⟨g,hg,hs⟩ := h
    refine ⟨T (g • (0:D)),T_one _,fun w hw => ?_⟩
    by_cases he : sg w=1
    · exact ⟨1,by rw [one_smul,T_zero];exact T_one _,by rw [mul_one];exact ⟨hw,he⟩⟩
    · exact ⟨g,le_rfl,heart.mul_mem hw hg,by rw [sg_mul,sg_neg hs,sg_neg he];norm_num⟩
  · push Not at h
    exact ⟨1,le_rfl,fun w hw => ⟨1,by rw [one_smul,T_zero],by rw [mul_one];exact ⟨hw,h w hw⟩⟩⟩

def Gamma := evenH.map mat
theorem Gamma_fg : Gamma.FG := by
  obtain ⟨S,hs,hf⟩ := (Subgroup.fg_iff _).mp even_fg
  exact (Subgroup.fg_iff _).mpr ⟨mat '' S,by rw [← MonoidHom.map_closure,hs];rfl,hf.image _⟩

theorem Gamma_iso (g : Gamma) : IsHyperbolicIsometry g.val.val := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨v,hv,rfl⟩ := hg
  exact ⟨hv.2,mat_preserves v⟩

theorem Gamma_disc : IsDiscrete (range fun g : Gamma => g.val.val) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hg
  let f := fun A : Matrix (LorentzIndex 8) (LorentzIndex 8) ℝ =>
    ((mat x⁻¹).val * A) (.inr ()) (.inr ())
  have hf : Continuous f := by
    unfold f
    simp only [Matrix.mul_apply]
    fun_prop
  have he (k : W) : f (mat k).val = T ((x⁻¹*k) • (0:D)) := by
    rw [← mat_height,map_mul];rfl
  refine ⟨{A | f A < 2},isOpen_lt hf continuous_const,?_⟩
  ext A
  constructor
  · rintro ⟨h,⟨⟨g,hg⟩,rfl⟩⟩
    obtain ⟨y,hy,rfl⟩ := hg
    change f (mat y).val < 2 at h
    rw [he] at h
    have e := (separated (x⁻¹*y)).resolve_right (by linarith)
    have hxy : x=y := inv_mul_eq_one.mp e
    subst y
    exact mem_singleton _
  · rintro (rfl : A = _)
    refine ⟨?_,⟨⟨mat x,⟨x,hx,rfl⟩⟩,rfl⟩⟩
    change f (mat x).val < 2
    rw [he,inv_mul_cancel,one_smul,T_zero];norm_num

theorem orbit_behind (g : Gamma) : ⟪root 75,orbitPoint g.val.val⟫ ≤ 1 := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨w,hw,rfl⟩ := hg
  change ⟪root 75,orbitPoint (mat w).val⟫ ≤ 1
  rw [mat_orbit,foot,real_inner_smul_right,← div_eq_inv_mul,div_le_iff₀ (T_pos _),one_mul]
  exact sub_nonpos.mp (missing w hw.1)

theorem Gamma_proper : limitSet Gamma ≠ sphere 0 1 := by
  let v := root 75
  have hs : ‖v‖^2 = 2 := root_norm _
  have hp : 1 < ‖v‖ := by nlinarith [norm_nonneg v]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0:D) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ (by linarith)]
  intro h
  have hlim : u ∈ limitSet Gamma := h.symm ▸ hu
  have hsub : (range fun g : Gamma => orbitPoint g.val.val) ⊆ {x : D | ⟪v,x⟫ ≤ 1} := by
    rintro _ ⟨g,rfl⟩
    exact orbit_behind g
  have he : ⟪v,u⟫ ≤ 1 := closure_minimal hsub (isClosed_le (by fun_prop) continuous_const) hlim.2
  rw [show u=‖v‖⁻¹ • v from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
    pow_two,inv_mul_cancel_left₀ (by linarith)] at he
  exact hp.not_ge he

theorem opposite : root 131 = -root 128 := by
  have h1 : raw 131 = ⟨-2,-2,0,0,0,0,0,0⟩ := by decide +kernel
  have h2 : raw 128 = ⟨2,2,0,0,0,0,0,0⟩ := by decide +kernel
  rw [root,root,h1,h2]
  ext i
  fin_cases i <;> norm_num [vector]

theorem still (x : D) : ∃ i : I, col i=13 ∧ wall i x ≤ -T x := by
  by_cases h : ⟪root 128,x⟫ ≤ 0
  · exact ⟨128,by decide +kernel,by unfold wall;linarith⟩
  · refine ⟨131,by decide +kernel,?_⟩
    rw [wall,opposite,inner_neg_left];linarith

def mirrorAt (x : D) := (still x).choose
def turn (g : W) := g⁻¹ * gen (mirrorAt (g • (0:D))) * g
def center (g : W) := g⁻¹ • (0:D)
def anchor (g : W) := (duo.sec compatible (g • base))⁻¹*g

theorem turn_loop {g k : W} (h : link g k) :
    anchor g * turn k * (anchor g)⁻¹ ∈ heart := by
  let i := mirrorAt (k • (0:D))
  let w := k*g⁻¹
  let z := g • base
  have hc : col i = 13 := (still _).choose_spec.1
  have hi : gen i • (w • z) = w • z := by rw [gen_step,hc];rfl
  have hp : duo.Pass z w := h
  have ht : duo.Pass (w • z) (gen i) :=
    duo.pass_one (i := i) (Or.inl (show col i≠12 by omega))
  have hr := duo.pass_mul (duo.pass_mul hp ht)
    (show duo.Pass ((gen i*w) • z) w⁻¹ by rw [mul_smul,hi];exact duo.pass_inv compatible hp)
  have he := duo.core_reach compatible ready Mirror.Tree.double hr
  have ha : (w⁻¹*(gen i*w)) • z = z := by rw [mul_smul,mul_smul,hi,inv_smul_smul]
  rw [Duo.move,ha] at he
  unfold heart
  convert he using 1
  unfold anchor turn w z i
  group

theorem mirror_dist (i : I) (x : D) : hyp x (gen i • x) = 1+2*wall i x ^ 2 := by
  rw [hyp,T_ref,gen_flip,flipD,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (root i) x]
  unfold wall
  nlinarith [T_sq x]

theorem mirror_height (i : I) (x : D) : T (gen i • x) ≤ 6*T x := by
  have h := hyp_triangle 0 (gen i • (0:D)) (gen i • x)
  rw [iso,hyp_zero,hyp_zero,hyp_zero,T_ref i 0,T_zero,wall_zero] at h
  linarith

theorem turn_big (g : W) : T (g • (0:D)) ≤ T (turn g • (0:D)) := by
  let x := g • (0:D)
  have hw : wall (mirrorAt x) x ≤ -T x := (still x).choose_spec.2
  rw [turn,mul_smul,mul_smul,T_smul g⁻¹,inv_inv,mirror_dist]
  change T x ≤ 1+2*wall (mirrorAt x) x ^ 2
  nlinarith [T_one x]

theorem turn_near (g : W) : hyp (turn g • (0:D)) (center g) ≤ 6*T (center g) := by
  rw [turn,mul_smul,mul_smul,center,iso,hyp_symm,hyp_zero,T_inv]
  exact mirror_height _ _

theorem foot_close {f x : ℝ → D} (ht : Tendsto (fun r => T (f r)) atTop atTop)
    (C : ℝ) (hb : ∀ᶠ r in atTop, hyp (f r) (x r) ≤ C*T (x r)) :
    Tendsto (fun r => dist (foot (f r)) (foot (x r))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := sq_pos_of_pos hε
  filter_upwards [hb,ht.eventually (eventually_gt_atTop (2*C/ε^2))] with r hr hh
  change 2*C/ε^2 < T (f r) at hh
  rw [div_lt_iff₀ he] at hh
  have hl := proj_bound (f r) (x r)
  have h1 := mul_lt_mul_of_pos_right hh (T_pos (x r))
  have h2 : dist (foot (f r)) (foot (x r)) ^ 2 < ε^2 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (T_pos (f r)) (T_pos (x r))).le
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  nlinarith [dist_nonneg (x := foot (f r)) (y := foot (x r))]

theorem center_limit {u : D} (hu : ‖u‖=1)
    (g : ℝ → W) (hg : ∀ r, g r • ray u r ∈ Tile)
    (ht : Tendsto (fun r => T (g r • (0:D))) atTop atTop) :
    Tendsto (fun r => foot (center (g r))) atTop (𝓝 u) := by
  apply (tendsto_iff_of_dist (f₂ := fun r => foot (ray u r)) ?_).mpr (ray_limit hu)
  apply foot_close (f := fun r => center (g r)) (x := fun r => ray u r) _ 1
  · apply Eventually.of_forall
    intro r
    rw [center,← T_smul,one_mul]
    exact tile_near (hg r)
  · simpa only [center,T_inv] using ht

theorem turn_limit {u : D} (hu : ‖u‖=1)
    (g : ℝ → W) (hg : ∀ r, g r • ray u r ∈ Tile)
    (ht : Tendsto (fun r => T (g r • (0:D))) atTop atTop) :
    Tendsto (fun r => foot (turn (g r) • (0:D))) atTop (𝓝 u) := by
  have hbig : Tendsto (fun r => T (turn (g r) • (0:D))) atTop atTop :=
    tendsto_atTop_mono (fun _ => turn_big _) ht
  exact (tendsto_iff_of_dist (foot_close (f := fun r => turn (g r) • (0:D))
    (x := fun r => center (g r)) hbig 6 (Eventually.of_forall fun _ => turn_near _))).mpr
      (center_limit hu g hg ht)

theorem in_orbit_limit {u : D} (hu : ‖u‖=1)
    (x : ℝ → W) (hx : ∀ᶠ r in atTop, x r ∈ evenH)
    (ht : Tendsto (fun r => foot (x r • (0:D))) atTop (𝓝 u)) :
    u ∈ limitSet Gamma := by
  refine ⟨by simpa [mem_sphere] using hu,?_⟩
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [hx] with r hr
  exact subset_closure ⟨⟨mat (x r),⟨x r,hr,rfl⟩⟩,mat_orbit _⟩

theorem anchored_limit {u : D} (hu : ‖u‖=1) (a : W) (v : ℝ → W)
    (hv : ∀ᶠ r in atTop, a * v r * a⁻¹ ∈ heart)
    (hh : Tendsto (fun r => T (v r • (0:D))) atTop atTop)
    (ht : Tendsto (fun r => foot (v r • (0:D))) atTop (𝓝 u)) :
    sky a u ∈ limitSet Gamma := by
  classical
  obtain ⟨C,hC,hb⟩ := repair
  have hex (w : W) : ∃ b : W, T (b • (0:D)) ≤ C ∧ (w ∈ heart → w*b ∈ evenH) := by
    by_cases h : w ∈ heart
    · obtain ⟨b,he,hk⟩ := hb _ h
      exact ⟨b,he,fun _ => hk⟩
    · exact ⟨1,by rw [one_smul,T_zero];exact hC,fun hn => (h hn).elim⟩
  choose b hB hL using hex
  let k := fun r => b (a*v r*a⁻¹)
  let y := fun r => (v r * a⁻¹ * k r) • (0:D)
  have he : Tendsto (fun r => foot (y r)) atTop (𝓝 u) := by
    apply ht.congr_dist
    refine foot_close (f := fun r => v r • (0:D)) (x := y) hh (2*T (a • (0:D))*C) ?_
    apply Eventually.of_forall
    intro r
    have hm : hyp (v r • (0:D)) (y r) ≤ 2*T (a • (0:D))*C := by
      unfold y
      rw [mul_smul,mul_smul,iso,hyp_zero,T_smul,inv_inv]
      have h := hyp_triangle (a • (0:D)) 0 (k r • (0:D))
      rw [hyp_symm _ 0,hyp_zero,hyp_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hB _) (by linarith [T_pos (a • (0:D))]))
    exact hm.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) (T_pos _).le) (by linarith))
      (T_one _))
  refine in_orbit_limit (sky_unit a hu) (fun r => a * (v r * a⁻¹ * k r)) ?_ ?_
  · filter_upwards [hv] with r hr
    rw [← mul_assoc,← mul_assoc]; exact hL _ hr
  · simp only [mul_smul]
    simpa only [y,mul_smul] using sky_limit a hu he

theorem generic_ray {u : D} (hu : ‖u‖ = 1) (hc : u ∉ cusps) (hf : u ∉ frequent) :
    ∃ a : W, sky a u ∈ limitSet Gamma := by
  obtain ⟨l,hl,ht⟩ := eventual_clean hu hc hf
  choose g hg using fun r => cover (ray u r)
  have hh : Tendsto (fun r => T (g r • (0:D))) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [far_centers hu hc A] with r hr
    exact (hr _ (hg r)).le
  refine ⟨anchor (g l),anchored_limit hu _ (fun r => turn (g r)) ?_
    (tendsto_atTop_mono (fun _ => turn_big _) hh) (turn_limit hu g hg hh)⟩
  filter_upwards [eventually_ge_atTop l] with r hr
  exact turn_loop (tail_link u hu hl hr ht (hg l) (hg r))

theorem Gamma_positive : surf (limitSet Gamma) ≠ 0 := by
  intro hn
  let A := ⋃ g : W, sky g '' limitSet Gamma
  have ha : surf A = 0 := by
    refine measure_iUnion_null fun g => ?_
    exact boundary_null_image (mat_preserves g) (by norm_num : (0:ℝ) ≤ 7)
      (fun x hx => by simpa [mem_sphere] using hx.1) hn
  have hs : sphere (0:D) 1 ⊆ (cusps ∪ frequent) ∪ A := by
    intro u hu
    by_cases h : u ∈ cusps ∪ frequent
    · exact Or.inl h
    replace hu : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    obtain ⟨a,he⟩ := generic_ray hu (fun hc => h (Or.inl hc)) (fun hf => h (Or.inr hf))
    exact Or.inr (mem_iUnion.mpr ⟨a⁻¹,sky a u,he,sky_inv a hu.le⟩)
  exact surf_ne (measure_mono_null hs (measure_union_null (measure_union_null cusps_null frequent_null) ha))

end Mirror
end

open OMA.S_mo_424343 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424343.main) := by
  intro h
  rcases h 8 (by decide) Mirror.Gamma Mirror.Gamma_fg Mirror.Gamma_iso Mirror.Gamma_disc with he|he
  · exact Mirror.Gamma_proper he
  · apply Mirror.Gamma_positive
    norm_num [Mirror.surf] at he ⊢
    exact he
