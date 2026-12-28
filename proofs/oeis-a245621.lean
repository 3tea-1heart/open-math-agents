import OMAStatements.S_oeis_a245621
-- 三次序中的降阶改编自 @damred 的 oeis-a245621.R1.H2.R1.H1 和 H2。
namespace Tri229
structure E where
 x:ℤ
 y:ℤ
 z:ℤ
def mul (u v:E):E:=
 ⟨u.x*v.x+u.z*v.y+(u.y+u.z)*v.z,
  u.y*v.x+(u.x+u.z)*v.y+(u.y+2*u.z)*v.z,
  u.z*v.x+(u.y+u.z)*v.y+(u.x+u.y+2*u.z)*v.z⟩
def e:E:=⟨1,0,0⟩
def t:E:=⟨0,1,0⟩
def cube (u:E):E:=mul (mul u u) u
def sc (a:ℤ) (u:E):E:=⟨a*u.x,a*u.y,a*u.z⟩
def sub (u v:E):E:=⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def adj (u:E):E:=
 ⟨u.x^2+u.x*u.y+3*u.x*u.z-u.y^2-2*u.y*u.z,
  -u.x*u.y-u.y^2-u.y*u.z+2*u.z^2,
  -u.x*u.z+u.y^2+u.y*u.z-u.z^2⟩
def N (u:E):ℤ:=u.x^3+u.x^2*u.y+3*u.x^2*u.z-u.x*u.y^2-4*u.x*u.y*u.z-
  u.x*u.z^2+u.y^3+u.y^2*u.z-u.y*u.z^2+u.z^3
def L (r:ℝ) (u:E):ℝ:=u.x+u.y*r+u.z*r^2
def ev (a:ℤ) (u:E):ℤ:=u.x+u.y*a+u.z*a^2
lemma ext {u v:E} (hx:u.x=v.x) (hy:u.y=v.y) (hz:u.z=v.z):u=v:=by
 cases u;cases v;simp_all
lemma assoc (u v w:E):mul (mul u v) w=mul u (mul v w):=by
 apply ext <;> simp only [mul] <;> ring
lemma comm (u v:E):mul u v=mul v u:=by
 apply ext <;> simp only [mul] <;> ring
lemma mul_e (u:E):mul u e=u:=by
 apply ext <;> simp [mul,e]
lemma mul_adj (u:E):mul u (adj u)=sc (N u) e:=by
 apply ext <;> simp only [mul,adj,sc,N,e] <;> ring
lemma mul_cube (u v:E):cube (mul u v)=mul (cube u) (cube v):=by
 simp only [cube]
 grind [assoc,comm]
lemma N_sc (a:ℤ) (u:E):N (sc a u)=a^3*N u:=by
 simp only [N,sc];ring
set_option maxHeartbeats 1000000 in
lemma N_mul (u v:E):N (mul u v)=N u*N v:=by
 simp only [N,mul];ring
lemma N_cube (u:E):N (cube u)=(N u)^3:=by
 rw [cube,N_mul,N_mul];ring
lemma L_mul {r:ℝ} (hr:r^3-r^2-r-1=0) (u v:E):
  L r (mul u v)=L r u*L r v:=by
 simp only [L,mul];push_cast
 linear_combination -(u.z*v.y+u.y*v.z+u.z*v.z*(r+1))*hr
lemma ev_mul (a:ℤ) (u v:E):
  ev a (mul u v)=ev a u*ev a v -
   (u.z*v.y+u.y*v.z+u.z*v.z*(a+1))*(a^3-a^2-a-1):=by
 simp only [ev,mul];ring
lemma N_zero (u:E) (h:N u=0):u=sc 0 e:=by
 have key:∀ x y z:ZMod 3,
   x^3+x^2*y+3*x^2*z-x*y^2-4*x*y*z-x*z^2+y^3+y^2*z-y*z^2+z^3=0→
   x=0∧y=0∧z=0:=by decide
 have hm:=congrArg (Int.cast:ℤ→ZMod 3) h
 simp only [N] at hm
 push_cast at hm
 obtain ⟨hx,hy,hz⟩:=key _ _ _ hm
 rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz
 obtain ⟨a,ha⟩:=hx
 obtain ⟨b,hb⟩:=hy
 obtain ⟨c,hc⟩:=hz
 norm_num at ha hb hc
 by_cases hu:u=sc 0 e
 ·exact hu
 let v:E:=⟨a,b,c⟩
 have hsc:u=sc 3 v:=ext ha hb hc
 rw [hsc,N_sc] at h
 have hv:=N_zero v (by omega)
 rw [hsc,hv]
 rfl
termination_by u.x.natAbs+u.y.natAbs+u.z.natAbs
decreasing_by
 have hne:¬(u.x=0∧u.y=0∧u.z=0):=fun h => hu (ext h.1 h.2.1 h.2.2)
 omega
def F (x y z:ℝ):ℝ:=
 x^3+2*x^2*z+2*x*z^2+2*z^3+(x^2-2*x*z)*y-(x+2*z)*y^2+y^3
private lemma halfBox {x y z:ℝ} (hx:|x|≤1) (hy:|y|≤1)
  (hz:0≤ z) (hz':z≤1):|F x y z| < 8:=by
 obtain ⟨hl,hu⟩:=abs_le.mp hx
 obtain ⟨yl,yu⟩:=abs_le.mp hy
 have x2:x^2≤1:=by nlinarith
 have y2:y^2≤1:=by nlinarith
 have z2:z^2≤1:=by nlinarith
 have z3:z^3≤1:=by nlinarith [mul_le_mul_of_nonneg_right z2 hz]
 have y3:y^3≤1:=by nlinarith [mul_le_mul_of_nonneg_right yu (sq_nonneg y)]
 have ly3:-1≤ y^3:=by nlinarith [mul_le_mul_of_nonneg_right yl (sq_nonneg y)]
 let b:=x^3+2*x^2*z+2*x*z^2+2*z^3
 change |b+(x^2-2*x*z)*y-(x+2*z)*y^2+y^3| < 8
 by_cases hp:0≤ x
 ·have hb:0≤ b:=by dsimp [b];positivity
  have ub:b≤7:=by
   dsimp [b]
   nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    mul_le_mul_of_nonneg_right hz' (sq_nonneg x),
    mul_le_mul_of_nonneg_right hu (sq_nonneg z)]
  have d:|x^2 - 2*x*z|≤1:=by
   rw [abs_le]
   constructor <;> nlinarith [sq_nonneg (x-z)]
  have dy:|(x^2-2*x*z)*y|≤1:=by
   rw [abs_mul]
   exact mul_le_one₀ d (abs_nonneg _) hy
  obtain ⟨ly,uy⟩:=abs_le.mp dy
  have q:0≤(x+2*z)*y^2:=by positivity
  apply abs_lt.mpr
  constructor
  ·have hq:(x+2*z)*y^2≤3:=by
    nlinarith [mul_le_mul_of_nonneg_right (show x+2*z≤3 by linarith) (sq_nonneg y)]
   linarith
  rcases lt_or_ge y 0 with hn|hn
  ·have:y^3 < 0:=by nlinarith [mul_neg_of_neg_of_pos hn (sq_pos_of_neg hn)]
   linarith
  by_cases hz2:2*z≤1
  ·have:b≤5:=by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg x),
     mul_le_mul_of_nonneg_right hz2 (sq_nonneg x),
     mul_le_mul_of_nonneg_right hu (sq_nonneg z),
     mul_le_mul_of_nonneg_right hz2 (sq_nonneg z)]
   linarith
  have hxy:(x^2-2*x*z)*y≤0:=mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hn
  nlinarith [mul_le_mul_of_nonneg_right (show y≤ x+2*z by linarith) (sq_nonneg y)]
 have hd:0≤ x^2-2*x*z:=by nlinarith
 have hd':x^2-2*x*z≤3:=by nlinarith
 have hq:=mul_le_mul_of_nonneg_right (show x+2*z≤2 by linarith) (sq_nonneg y)
 have hq':=mul_le_mul_of_nonneg_right (show -1≤ x+2*z by linarith) (sq_nonneg y)
 have haux:0≤ x^2+x*z+z^2:=by nlinarith [sq_nonneg (x+z)]
 have haux':x^2+x*z+z^2≤1:=by
  rcases le_total (-x) z with h|h <;> nlinarith
 have hid:b=z^3+(z+x)*(x^2+x*z+z^2):=by dsimp [b];ring
 have hb:-1≤ b:=by
  nlinarith [mul_le_mul_of_nonneg_right (show -1≤ z+x by linarith) haux,
   show 0≤ z^3 by positivity]
 have ub:b≤2:=by
  nlinarith [mul_le_mul_of_nonneg_right (show z+x≤1 by linarith) haux]
 rw [abs_lt]
 constructor <;> nlinarith [mul_le_mul_of_nonneg_left yl hd,mul_le_mul_of_nonneg_left yu hd]
lemma box {x y z:ℝ} (hx:|x|≤1) (hy:|y|≤1) (hz:|z|≤1):
  |F x y z| < 8:=by
 rcases le_total 0 z with h|h
 ·exact halfBox hx hy h (abs_le.mp hz).2
 rw [show F x y z=-F (-x) (-y) (-z) by unfold F;ring,abs_neg]
 exact halfBox (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  (by linarith [(abs_le.mp hz).1])
lemma scaled_box (w:E) (m:ℤ) (hm:0 < m) (hx:|2*w.x|≤ m)
  (hy:|2*(w.y+w.z)|≤ m) (hz:|2*w.z|≤ m):|N w| < m^3:=by
 have hr:0 < (m:ℝ):=by exact_mod_cast hm
 have bd (a:ℤ) (ha:|2*a|≤ m):|2*(a:ℝ)/m|≤1:=by
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
  exact_mod_cast ha
 have h:=box (bd _ hx) (bd _ hy) (bd _ hz)
 rw [show F (2*(w.x:ℝ)/m) (2*((w.y+w.z:ℤ):ℝ)/m) (2*(w.z:ℝ)/m) =
   8*(N w:ℝ)/(m:ℝ)^3 by
    unfold F N;push_cast;field_simp;ring,
  abs_div,abs_of_pos (pow_pos hr 3),abs_mul,abs_of_pos (show (0:ℝ) < 8 by norm_num),
  div_lt_iff₀ (pow_pos hr 3)] at h
 have:|(N w:ℝ)| < (m:ℝ)^3:=by linarith
 exact_mod_cast this
lemma roundInt (a m:ℤ) (hm:0 < m):∃ q:ℤ,|2*(a-m*q)|≤ m:=by
 refine ⟨(a+m/2)/m,?_⟩
 have h:=Int.emod_add_mul_ediv (a+m/2) m
 have h':=Int.emod_lt_of_pos (a+m/2) hm
 have h'':=Int.emod_nonneg (a+m/2) (ne_of_gt hm)
 rw [abs_le]
 omega
lemma roundE (u:E) (m:ℤ) (hm:0 < m):∃ q:E,|N (sub u (sc m q))| < m^3:=by
 obtain ⟨a,ha⟩:=roundInt u.x m hm
 obtain ⟨b,hb⟩:=roundInt (u.y+u.z) m hm
 obtain ⟨c,hc⟩:=roundInt u.z m hm
 refine ⟨⟨a,b-c,c⟩,scaled_box _ m hm ha ?_ hc⟩
 simp only [sub,sc]
 convert hb using 2
 ring
lemma euclid (u d:E) (hd:0 < N d):
  ∃ q:E,|N (sub u (mul d q))| < N d:=by
 obtain ⟨q,hq⟩:=roundE (mul u (adj d)) (N d) hd
 refine ⟨q,?_⟩
 have he:mul (sub u (mul d q)) (adj d)=sub (mul u (adj d)) (sc (N d) q):=by
  have ha:mul (mul d q) (adj d)=sc (N d) q:=by
   rw [comm d q,assoc,mul_adj]
   apply ext <;> simp only [mul,sc,e] <;> ring
  rw [←ha]
  generalize mul d q=v
  apply ext <;> simp only [mul,sub] <;> ring
 have hadj:N (adj d)=(N d)^2:=by
  apply mul_left_cancel₀ (ne_of_gt hd)
  rw [←N_mul,mul_adj,N_sc,show N e=1 by rfl]
  ring
 rw [←he,N_mul,hadj,abs_mul,abs_of_pos (pow_pos hd 2),
  show (N d)^3=N d*(N d)^2 by ring] at hq
 exact lt_of_mul_lt_mul_right hq (sq_nonneg _)
lemma evN {k a:ℤ} (ha:k∣a^3-a^2-a-1) (u:E) (hu:k∣ev a u):
  k∣N u:=by
 have h:k∣ev a (mul u (adj u)):=by
  rw [ev_mul]
  exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right ha _)
 rw [mul_adj] at h
 simpa [ev,sc,e] using h
lemma generator {k a:ℤ} (ha:k∣a^3-a^2-a-1) (d:E) (hd:0 < N d)
  (hev:k∣ev a d) (hmin:∀ r:E,k∣ev a r→0 < N r→N d≤N r)
  (u:E) (hu:k∣ev a u):∃ q:E,u=mul d q:=by
 obtain ⟨q,hq⟩:=euclid u d hd
 let r:=sub u (mul d q)
 have he:k∣ev a r:=by
  rw [show ev a r=ev a u - ev a (mul d q) by dsimp [r,ev,sub];ring,ev_mul]
  exact dvd_sub hu (dvd_sub (dvd_mul_of_dvd_left hev _) (dvd_mul_of_dvd_right ha _))
 have hz:N r=0:=by
  change |N r| < N d at hq
  rcases lt_trichotomy 0 (N r) with h|h|h
  ·exact False.elim (by linarith [hmin r he h,le_abs_self (N r)])
  ·exact h.symm
  have hs:k∣ev a (sc (-1) r):=by
   rw [show ev a (sc (-1) r)=-ev a r by simp only [ev,sc];ring]
   exact dvd_neg.mpr he
  have hn:N (sc (-1) r)=-N r:=by rw [N_sc];ring
  have:=hmin _ hs (by linarith)
  linarith [neg_le_abs (N r)]
 have heq:=N_zero r hz
 change sub u (mul d q)=sc 0 e at heq
 exact ⟨q,ext (sub_eq_zero.mp (congrArg E.x heq))
  (sub_eq_zero.mp (congrArg E.y heq)) (sub_eq_zero.mp (congrArg E.z heq))⟩
def det (u v w:E):ℤ:=
 u.x*(v.y*w.z-v.z*w.y) - u.y*(v.x*w.z-v.z*w.x)+u.z*(v.x*w.y-v.y*w.x)
set_option maxHeartbeats 1500000 in
lemma det_mul (d u v w:E):
  det (mul d u) (mul d v) (mul d w)=N d*det u v w:=by
 simp only [det,N,mul];ring
lemma normGenerator {k a:ℤ} (hk:0 < k) (ha:k∣a^3-a^2-a-1):
  ∃ d:E,k∣ev a d∧N d=k:=by
 classical
 have ex:∃ n:ℕ,∃ d:E,k∣ev a d∧0 < N d∧(n:ℤ)=N d:=by
  refine ⟨(k^3).toNat,sc k e,?_,?_,?_⟩
  ·simp [ev,sc,e]
  ·rw [N_sc,show N e=1 by rfl];positivity
  ·rw [N_sc,show N e=1 by rfl,mul_one,Int.toNat_of_nonneg (by positivity)]
 obtain ⟨d,hd,hpos,hval⟩:=Nat.find_spec ex
 have hmin (r:E) (he:k∣ev a r) (hr:0 < N r):N d≤N r:=by
  have:=Nat.find_min' ex (m:=(N r).toNat)
   ⟨r,he,hr,(Int.toNat_of_nonneg (le_of_lt hr))⟩
  omega
 have hg:=generator ha d hpos hd hmin
 obtain ⟨u,hu⟩:=hg ⟨k,0,0⟩ (by simp [ev])
 obtain ⟨v,hv⟩:=hg ⟨-a,1,0⟩ (by simp [ev])
 obtain ⟨w,hw⟩:=hg ⟨-(a^2),0,1⟩ (by simp [ev])
 have hdvd:N d∣k:=by
  refine ⟨det u v w,?_⟩
  rw [←det_mul,←hu,←hv,←hw];simp [det]
 exact ⟨d,hd,le_antisymm (Int.le_of_dvd hk hdvd)
  (Int.le_of_dvd hpos (evN ha d hd))⟩
def beta (j:ℤ):E:=⟨j+1,2*j+1,0⟩
lemma extract (j k:ℤ) (hk:0 < k) (h:7*j^3+12*j^2+8*j+2=k^3):
  ∃ d u:E,N u=1∧cube d=mul (beta j) u:=by
 let a:=(28*j^2+34*j+15)*(j+1)
 have ha:k^3∣a^3-a^2-a-1:=by
  refine ⟨3136*j^6+15456*j^5+32512*j^4+37592*j^3+25344*j^2+9510*j+1567,?_⟩
  rw [←h];dsimp [a];ring
 have he:k^3∣ev a (beta j):=by
  refine ⟨8*(j+1),?_⟩
  rw [←h];dsimp [a,ev,beta];ring
 have hn:N (beta j)=k^3:=by rw [←h];dsimp [N,beta];ring
 obtain ⟨d,hd,hnd⟩:=normGenerator hk (dvd_trans (dvd_pow_self k (by decide:3≠0)) ha)
 have hc:k^3∣ev a (cube d):=by
  rw [cube,ev_mul,ev_mul,sub_mul,←pow_two,←pow_succ]
  exact dvd_sub (dvd_sub (pow_dvd_pow_of_dvd hd 3)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)) (dvd_mul_of_dvd_right ha _)
 obtain ⟨u,hu⟩:=generator ha (beta j) (by rw [hn];positivity) he
  (fun r hr hp => hn▸Int.le_of_dvd hp (evN ha r hr)) (cube d) hc
 refine ⟨d,u,?_,hu⟩
 have hnu:=congrArg N hu
 rw [N_cube,hnd,N_mul,hn] at hnu
 apply mul_left_cancel₀ (show k^3≠0 by positivity)
 rw [mul_one]
 exact hnu.symm
lemma root:∃ r:ℝ,9/5≤ r∧r≤19/10∧r^3-r^2-r-1=0:=by
 let f:ℝ→ℝ:=fun x => x^3-x^2-x-1
 obtain ⟨r,⟨hl,hu⟩,hr⟩:=intermediate_value_Icc (show (9:ℝ)/5≤19/10 by norm_num)
  (show ContinuousOn f _ by unfold f;fun_prop)
  (show (0:ℝ)∈Set.Icc (f (9/5)) (f (19/10)) by norm_num [Set.mem_Icc,f])
 exact ⟨r,hl,hu,hr⟩
lemma L_unit_pos {r:ℝ} (hl:9/5≤ r) (hr:r^3-r^2-r-1=0)
  (u:E) (hn:N u=1):0 < L r u:=by
 have hp:L r u*L r (adj u)=1:=by
  rw [←L_mul hr,mul_adj,hn];norm_num [L,sc,e]
 have hid:4*L r (adj u) =
   (2*u.x+(1-r)*u.y+(3-r^2)*u.z)^2+
   (3*r^2-2*r-5)*(u.y+(1-r)*u.z)^2:=by
  simp only [L,adj];push_cast
  linear_combination (-4*r*u.z^2+4*u.y*u.z+4*u.z^2)*hr
 have hq:0≤L r (adj u):=by
  have hc:0≤3*r^2-2*r-5:=by nlinarith
  have hnon:=mul_nonneg hc (sq_nonneg ((u.y:ℝ)+(1-r)*u.z))
  linarith [sq_nonneg (2*(u.x:ℝ)+(1-r)*u.y+(3-r^2)*u.z)]
 exact pos_of_mul_pos_left (by rw [hp];norm_num) hq
lemma energy {r:ℝ} (hl:9/5≤ r) (hu:r≤19/10) (hr:r^3-r^2-r-1=0)
  (u:E):
  ((u.x:ℝ)+u.z)^2+2*((u.y:ℝ)+u.z)^2+2*(u.z:ℝ)^2≤(L r u)^2+2*L r (adj u):=by
 let x:ℝ:=u.x+u.z
 let y:ℝ:=u.y+u.z
 let z:ℝ:=u.z
 have hid:(L r u)^2+2*L r (adj u)=3*x^2+2*x*y-2*x*z+
   (3*r^2-2*r-2)*y^2+(4*r-2*r^2)*y*z+(4*r-r^2)*z^2:=by
  dsimp [L,adj,x,y,z];push_cast
  linear_combination (r*u.z^2+2*u.y*u.z+u.z^2)*hr
 have h1:7/2≤3*r^2-2*r-2:=by nlinarith
 have h2:7/2≤4*r-r^2:=by nlinarith
 have hb:0≤4*r-2*r^2:=by nlinarith
 have hb':4*r-2*r^2≤1:=by nlinarith
 rw [hid]
 change x^2+2*y^2+2*z^2≤_
 nlinarith only [sq_nonneg (x+y),sq_nonneg (x-z),
  mul_nonneg hb (sq_nonneg (y+z)),
  mul_le_mul_of_nonneg_right hb' (sq_nonneg y),
  mul_le_mul_of_nonneg_right hb' (sq_nonneg z),
  mul_le_mul_of_nonneg_right h1 (sq_nonneg y),
  mul_le_mul_of_nonneg_right h2 (sq_nonneg z)]
set_option maxHeartbeats 800000 in
private lemma small {r:ℝ} (hl:9/5≤ r) (hu:r≤19/10) (a b c:ℤ)
  (hs:a^2+2*b^2+2*c^2 < 6)
  (hn:N ⟨a-c,b-c,c⟩=1)
  (hlo:1≤L r ⟨a-c,b-c,c⟩) (hhi:L r ⟨a-c,b-c,c⟩ < r):
  (⟨a-c,b-c,c⟩:E)=e:=by
 have al:-2≤ a:=by nlinarith [sq_nonneg b,sq_nonneg c]
 have au:a≤2:=by nlinarith [sq_nonneg b,sq_nonneg c]
 have bl:-1≤ b:=by nlinarith [sq_nonneg a,sq_nonneg c]
 have bu:b≤1:=by nlinarith [sq_nonneg a,sq_nonneg c]
 have cl:-1≤ c:=by nlinarith [sq_nonneg a,sq_nonneg b]
 have cu:c≤1:=by nlinarith [sq_nonneg a,sq_nonneg b]
 interval_cases a <;> interval_cases b <;> interval_cases c <;>
  norm_num at hs <;> norm_num [N] at hn <;> norm_num [L,e] at hlo <;>
  norm_num [L,e] at hhi <;> norm_num [e] <;> nlinarith
lemma small_unit {r:ℝ} (hl:9/5≤ r) (hu:r≤19/10) (hr:r^3-r^2-r-1=0)
  (u:E) (hn:N u=1) (hlo:1≤L r u) (hhi:L r u < r):u=e:=by
 have hp:L r u*L r (adj u)=1:=by
  rw [←L_mul hr,mul_adj,hn];norm_num [L,sc,e]
 have hq:L r (adj u)≤1:=by nlinarith
 have he:=energy hl hu hr u
 have hs:((u.x:ℝ)+u.z)^2+2*((u.y:ℝ)+u.z)^2+2*(u.z:ℝ)^2 < 6:=by nlinarith
 have his:(u.x+u.z)^2+2*(u.y+u.z)^2+2*u.z^2 < 6:=by exact_mod_cast hs
 have heq:(⟨u.x+u.z-u.z,u.y+u.z-u.z,u.z⟩:E)=u:=by simp
 simpa only [heq] using small hl hu _ _ _ his (by rwa [heq]) (by rwa [heq]) (by rwa [heq])
lemma tpowers {r:ℝ} (hl:9/5≤ r) (hr:r^3-r^2-r-1=0) (m:ℤ):
  ∃ v:E,N v=1∧L r v=r^m:=by
 have hp:0 < r:=by linarith
 induction m using Int.induction_on with
 | zero => exact ⟨e,by rfl,by norm_num [L,e]⟩
 | succ i ih =>
  obtain ⟨v,hv,he⟩:=ih
  refine ⟨mul v t,?_,?_⟩
  ·rw [N_mul,hv,show N t=1 by rfl,one_mul]
  rw [L_mul hr,he,zpow_add₀ (ne_of_gt hp)]
  simp [L,t]
 | pred i ih =>
  obtain ⟨v,hv,he⟩:=ih
  refine ⟨mul v (adj t),?_,?_⟩
  ·rw [N_mul,hv,show N (adj t)=1 by rfl,one_mul]
  have hi:L r (adj t)=r⁻¹:=by
   apply mul_left_cancel₀ (ne_of_gt hp)
   rw [mul_inv_cancel₀ (ne_of_gt hp)]
   simp [L,t,adj]
   nlinarith
  rw [L_mul hr,he,hi,zpow_sub₀ (ne_of_gt hp),zpow_one,div_eq_mul_inv]
lemma absorb_unit (u:E) (hn:N u=1):
  ∃ v w:E,(w=e∨w=t∨w=mul t t)∧mul u (mul (cube v) w)=e:=by
 obtain ⟨r,hl,hu,hr⟩:=root
 have hp:0 < r:=by linarith
 have hu':=L_unit_pos hl hr u hn
 obtain ⟨n,hlo,hhi⟩:=exists_mem_Ico_zpow hu' (show 1 < r by linarith)
 obtain ⟨v,hv,he⟩:=tpowers hl hr ((-n)/3)
 have hew:∃ w:E,(w=e∨w=t∨w=mul t t)∧N w=1∧L r w=r^((-n)%3):=by
  have h:(-n)%3=0∨(-n)%3=1∨(-n)%3=2:=by omega
  rcases h with h|h|h
  ·exact ⟨e,.inl rfl,rfl,by rw [h];norm_num [L,e]⟩
  ·exact ⟨t,.inr (.inl rfl),rfl,by rw [h];simp [L,t]⟩
  ·exact ⟨mul t t,.inr (.inr rfl),rfl,by rw [h];norm_num [L,t,mul]⟩
 obtain ⟨w,hw,hnw,hew⟩:=hew
 have hzw:L r (mul (cube v) w)=(r^n)⁻¹:=by
  rw [L_mul hr,hew,cube,L_mul hr,L_mul hr,he,←zpow_add₀ (ne_of_gt hp),
←zpow_add₀ (ne_of_gt hp),←zpow_add₀ (ne_of_gt hp),
   show (-n/3+-n/3+-n/3+-n%3)=-n by omega,zpow_neg]
 refine ⟨v,w,hw,small_unit hl hu hr _ ?_ ?_ ?_⟩
 ·rw [N_mul,N_mul,N_cube,hv,hnw,hn];norm_num
 ·rw [L_mul hr,hzw,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact hlo
 rw [L_mul hr,hzw,←div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm]
 rwa [zpow_add₀ (ne_of_gt hp),zpow_one] at hhi
def X3 {R:Type} [CommRing R] (x y z:R):R:=
 x^3+6*x*y*z+3*x*z^2+y^3+3*y^2*z+6*y*z^2+4*z^3
def Y3 {R:Type} [CommRing R] (x y z:R):R:=
 3*x^2*y+6*x*y*z+6*x*z^2+y^3+6*y^2*z+9*y*z^2+6*z^3
def Z3 {R:Type} [CommRing R] (x y z:R):R:=
 3*x^2*z+3*x*y^2+6*x*y*z+6*x*z^2+y^3+6*y^2*z+12*y*z^2+7*z^3
lemma cube_coords (v:E):
  cube v=⟨X3 v.x v.y v.z,Y3 v.x v.y v.z,Z3 v.x v.y v.z⟩:=by
 apply ext <;> simp only [cube,mul,X3,Y3,Z3] <;> ring
end Tri229
namespace Sieve229
local instance:Fact (Nat.Prime 229):=⟨by norm_num⟩
abbrev K:=ZMod 229
def F {R:Type} [CommRing R] (x u z:R):R:=
 3*u*x^2+3*x*(u+z)^2+2*u^3+6*u^2*z+3*u*z^2+2*z^3
def X {R:Type} [CommRing R] (x u z:R):R:=9*x*u+9*z^2+12*u*z+6*u^2
def Y {R:Type} [CommRing R] (x u z:R):R:=
 (3*X x u z+6*u^2)*z+(X x u z-15*u^2)*u
def D {R:Type} [CommRing R] (x u z:R):R:=
 3*x^2*z+3*x*(u-z)^2+6*x*(u-z)*z+6*x*z^2+(u-z)^3+6*(u-z)^2*z+12*(u-z)*z^2+7*z^3-
 (x^3+6*x*(u-z)*z+3*x*z^2+(u-z)^3+3*(u-z)^2*z+6*(u-z)*z^2+4*z^3)
def pw (x:K) (n:ℕ):K:=(x.val^n:ℕ)
lemma pw_eq (x:K) (n:ℕ):pw x n=x^n:=by simp [pw]
def elim (s:K):K:=s*(s-11)*(s-46)*(s-85)*(s-125)
def sVal (a b:K):K:=
 let m:=(b+9)*pw (a+6) 227
 m*(m^2+12-a)-9
def passes (a b:K):Prop:=
 a≠-6∧a≠57∧(pw (a-57) 114=1∨elim (sVal a b^2)≠0)
instance (a b:K):Decidable (passes a b):=by unfold passes;infer_instance
def g (z:K):K:=9*z^4+12*z^3+18*z^2-36*z-15
def xt (h z:K):K:=(h-3*(1+z)^2)*191
def go (z h:K):Prop:=
 h^2=g z→ pw (D (xt h z) 1 z) 76=1→ passes (X (xt h z) 1 z) (Y (xt h z) 1 z)
instance (z h:K):Decidable (go z h):=by unfold go;infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma tSmall:∀ z:K,go z (pw (g z) 29)∧go z (-(pw (g z) 29))∧
  go z (107*pw (g z) 29)∧go z (-(107*pw (g z) 29)):=by decide +kernel
lemma roots:∀ a:K,a=pw (a^2) 29∨a=-(pw (a^2) 29)∨
  a=107*pw (a^2) 29∨a=-(107*pw (a^2) 29):=by decide +kernel
lemma table (x z:K) (h:F x 1 z=0):D x 1 z^76=1→ passes (X x 1 z) (Y x 1 z):=by
 let a:=6*x+3*(1+z)^2
 have ha:a^2=g z:=by
  unfold F at h;dsimp [a,g]
  linear_combination 12*h
 have hb:xt a z=x:=by
  dsimp [xt,a]
  have hr:(6:K)*191=1:=by decide
  linear_combination x*hr
 have hc:go z a:=by
  have hr:=roots a
  rw [ha] at hr
  rcases tSmall z with ⟨h₁,h₂,h₃,h₄⟩
  rcases hr with h'|h'|h'|h' <;> rw [h'] <;> assumption
 simpa only [hb,pw_eq] using hc ha
def qVal (d:K):K:=
 let u:=(1+44*d^3)*pw (3*d) 227
 (u^3-11)*((u^3+88)*pw (u^3) 227)^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma dTable:∀ d:K,pw (qVal d) 114=1∨qVal d=0→ elim (qVal d)=0:=by
 decide +kernel
lemma passExc:passes (-2) 17:=by decide +kernel
lemma clearRat (u v:ℚ) (k:ℤ) (he:v^2=u^3+k):
  ∃ a b c:ℤ,0 < b∧IsCoprime a b∧IsCoprime c b∧
   u=a/(b:ℚ)^2∧v=c/(b:ℚ)^3∧c^2=a^3+k*b^6:=by
 have hd:v.den^2=u.den^3:=by
  simpa only [Rat.den_pow,Rat.add_intCast_den] using congrArg Rat.den he
 have hu:=u.den_pos
 have hv:=v.den_pos
 have hdiv:u.den∣v.den:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=2) (by decide)).mp
  rw [hd];exact pow_dvd_pow _ (by decide:2≤3)
 obtain ⟨b,hb⟩:=hdiv
 have h2:u.den=b^2:=by
  rw [hb,mul_pow,show u.den^3=u.den^2*u.den by ring] at hd
  exact (mul_left_cancel₀ (by positivity:u.den^2≠0) hd).symm
 have h3:v.den=b^3:=by rw [hb,h2];ring
 have bp:0 < b:=Nat.pos_of_ne_zero (by intro h;rw [h] at h2;omega)
 have au:u=(u.num:ℚ)/(b:ℚ)^2:=by simpa [h2] using (Rat.num_div_den u).symm
 have av:v=(v.num:ℚ)/(b:ℚ)^3:=by simpa [h3] using (Rat.num_div_den v).symm
 refine ⟨u.num,b,v.num,by positivity,?_,?_,by simpa using au,by simpa using av,?_⟩
 ·have hc:IsCoprime u.num (u.den:ℤ):=by
   rw [Int.isCoprime_iff_gcd_eq_one]
   simpa [Int.gcd] using u.reduced
  rw [h2,Nat.cast_pow] at hc
  exact (IsCoprime.pow_right_iff (m:=2) (by decide)).mp hc
 ·have hc:IsCoprime v.num (v.den:ℤ):=by
   rw [Int.isCoprime_iff_gcd_eq_one]
   simpa [Int.gcd] using v.reduced
  rw [h3,Nat.cast_pow] at hc
  exact (IsCoprime.pow_right_iff (m:=3) (by decide)).mp hc
 ·rw [au,av] at he
  have hb':(b:ℚ)≠0:=by positivity
  field_simp at he
  rw [mul_comm (k:ℤ)]
  exact_mod_cast he
local instance:Fact (Nat.Prime 17):=⟨by norm_num⟩
open NumberTheorySymbols
lemma nz_coprime {a b:ℤ} (hc:IsCoprime a b) {p:ℕ} [Fact p.Prime]
  (hb:(b:ZMod p)=0):(a:ZMod p)≠0:=by
 obtain ⟨s,t,hs⟩:=hc
 intro ha
 have he:=congrArg (Int.cast:ℤ→ZMod p) hs
 simp [ha,hb] at he
lemma sq_at_factor {a b c:ℤ} (hc:IsCoprime a b)
  (he:c^2=a^3+297*b^6) {p:ℕ} [Fact p.Prime] (hp:(p:ℤ)∣34*a+123*b^2):
  IsSquare (7786:ZMod p):=by
 have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
 push_cast at h
 by_cases hx:(34:ZMod p)=0
 ·exact ⟨0,by linear_combination 229*hx⟩
 have hb:(b:ZMod p)≠0:=by
  intro hz
  rw [hz] at h
  simp [hx,nz_coprime hc hz] at h
 by_cases ht:(207:ZMod p)=0
 ·exact ⟨37,by linear_combination 31*ht⟩
 have ht':(207:ZMod p)*b^3≠0:=by exact mul_ne_zero ht (pow_ne_zero _ hb)
 have he':=congrArg (Int.cast:ℤ→ZMod p) he
 push_cast at he'
 have hu:(34:ZMod p)*a= -123*b^2:=by linear_combination h
 have hv:=congrArg (fun x:ZMod p => x^3) hu
 refine ⟨(34:ZMod p)^2*c/(207*b^3),?_⟩
 field_simp
 linear_combination -(34^4)*he' - 34*hv
lemma cast_abs_pow (k:ℤ) (p d:ℕ):
  ((k.natAbs:ℤ):ZMod p)^(2*d)=(k:ZMod p)^(2*d):=by
 rw [Int.natCast_natAbs,pow_mul,pow_mul,←Int.cast_pow,sq_abs,Int.cast_pow]
lemma odd8 (n:ℤ) (hn:n%8=7):Odd n.natAbs∧J(2 | n.natAbs)=1:=by
 have h:Odd n.natAbs:=Nat.odd_iff.mpr (by omega)
 refine ⟨h,?_⟩
 rw [jacobiSym.at_two h,ZMod.χ₈_nat_eq_if_mod_eight]
 split_ifs <;> omega
lemma cong17 {x y:ℤ} (h:x=17*y) (hx:x%8=7):y%8=7:=by omega
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1700000 in
lemma jacobi_obstruction {a b c:ℤ} (hc:IsCoprime a b)
  (he:c^2=a^3+297*b^6) (h8:(34*a+123*b^2)%8=7):
  ((a:K)-57*b^2)^114≠1:=by
 intro hk
 let L:=34*a+123*b^2
 have hl:(L:K)^114=-1:=by
  have hl':(L:K)=34*((a:K)-57*b^2):=by
   dsimp [L];push_cast
   have hh:(2061:K)=0:=by decide
   linear_combination (b:K)^2*hh
  rw [hl',mul_pow,hk,mul_one]
  rw [←pw_eq]
  decide +kernel
 obtain ⟨k,hd,hm,hu,hv⟩:∃ k:ℤ,k∣L∧k%8=7∧(k:ZMod 17)^8=1∧(k:K)^114=-1:=by
  by_cases hz:(b:ZMod 17)=0
  ·have hbc:(17:ℤ)∣b:=by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b 17).mp hz
   obtain ⟨t,ht⟩:=hbc
   let k:=2*a+123*17*t^2
   have hd:L=17*k:=by dsimp [L,k];rw [ht];ring
   refine ⟨k,⟨17,by rw [hd,mul_comm]⟩,?_,?_,?_⟩
   ·exact cong17 hd h8
   ·have hac:=nz_coprime hc hz
    have hca:=congrArg (Int.cast:ℤ→ZMod 17) he
    push_cast at hca
    rw [hz,zero_pow (by decide:6≠0),mul_zero,add_zero] at hca
    have zz:∀ a c:ZMod 17,a≠0→ c^2=a^3→(2*a)^8=1:=by decide +kernel
    dsimp [k];push_cast
    rw [show (2091:ZMod 17)=0 by decide,zero_mul,add_zero]
    exact zz _ _ hac hca
   ·rw [hd,Int.cast_mul,Int.cast_ofNat,mul_pow,show (17:K)^114=1 by decide +kernel,one_mul] at hl
    exact hl
  refine ⟨L,dvd_refl _,h8,?_,hl⟩
  dsimp [L];push_cast
  rw [show (34:ZMod 17)=0 by decide,zero_mul,zero_add,mul_pow,←pow_mul,
   show (123:ZMod 17)^8=1 by decide,one_mul]
  exact ZMod.pow_card_sub_one_eq_one hz
 obtain ⟨ho,hj₂⟩:=odd8 k hm
 have hj₁:J(17 | k.natAbs)=1:=by
  rw [show (17:ℤ)=(↑(17:ℕ)) by decide,jacobiSym.quadratic_reciprocity_one_mod_four (by decide) ho]
  have hl':=legendreSym.eq_pow 17 (k.natAbs:ℤ)
  have h':((k.natAbs:ℤ):ZMod 17)^8=1:=
   (cast_abs_pow k 17 4).trans hu
  rw [show 17/2=8 by decide,h',jacobiSym.legendreSym.to_jacobiSym] at hl'
  rcases jacobiSym.trichotomy (k.natAbs:ℤ) 17 with ht|ht|ht <;> rw [ht] at hl' ⊢ <;> revert hl' <;> decide
 have hj₃:J(229 | k.natAbs)= -1:=by
  rw [show (229:ℤ)=(↑(229:ℕ)) by decide,jacobiSym.quadratic_reciprocity_one_mod_four (by decide) ho]
  have hl':=legendreSym.eq_pow 229 (k.natAbs:ℤ)
  have h':((k.natAbs:ℤ):K)^114=-1:=
   (cast_abs_pow k 229 57).trans hv
  rw [show 229/2=114 by decide,h',jacobiSym.legendreSym.to_jacobiSym] at hl'
  rcases jacobiSym.trichotomy (k.natAbs:ℤ) 229 with ht|ht|ht <;> rw [ht] at hl' ⊢ <;> revert hl' <;> decide
 have hj:J(7786 | k.natAbs)=-1:=by
  rw [show (7786:ℤ)=2*17*229 by decide,jacobiSym.mul_left,jacobiSym.mul_left,hj₂,hj₁,hj₃]
  decide
 obtain ⟨p,hp,hpk,hj'⟩:=jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
 let _:Fact p.Prime:=⟨hp⟩
 have hpk':(p:ℤ)∣k:=Int.natAbs_dvd_natAbs.mp (by simpa using hpk)
 apply (ZMod.nonsquare_of_jacobiSym_eq_neg_one hj')
 push_cast
 exact sq_at_factor hc he (hpk'.trans hd)
namespace Quad
structure Q where
 x:ℤ
 y:ℤ
def mul (h:ℤ) (u v:Q):Q:=⟨u.x*v.x+h*u.y*v.y,u.x*v.y+u.y*v.x+u.y*v.y⟩
def cb (h:ℤ) (u:Q):Q:=mul h (mul h u u) u
def conj (u:Q):Q:=⟨u.x+u.y,-u.y⟩
def nor (h:ℤ) (u:Q):ℤ:=u.x^2+u.x*u.y-h*u.y^2
def ev (t:ℤ) (u:Q):ℤ:=u.x+u.y*t
lemma ext {u v:Q} (hx:u.x=v.x) (hy:u.y=v.y):u=v:=by cases u;cases v;simp_all
lemma nmul (h:ℤ) (u v:Q):nor h (mul h u v)=nor h u*nor h v:=by
 dsimp [nor,mul];ring
lemma mcb (h:ℤ) (u v:Q):cb h (mul h u v)=mul h (cb h u) (cb h v):=by
 apply ext <;> dsimp [cb,mul] <;> ring
lemma assoc (h:ℤ) (u v w:Q):mul h (mul h u v) w=mul h u (mul h v w):=by
 apply ext <;> dsimp [mul] <;> ring
lemma ncb (h:ℤ) (u:Q):nor h (cb h u)=(nor h u)^3:=by
 simp only [cb,nmul];ring
lemma from_ev {m t h:ℤ} (u:Q) (ha:m∣t^2-t-h) (he:m∣ev t u):
  m∣nor h u:=by
 rw [show nor h u=ev t u*ev t (conj u)+(t^2-t-h)*u.y^2 by
  dsimp [nor,ev,conj];ring]
 exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left ha _)
lemma rect (m t:ℤ) (hm:0 < m):
  ∃ u:Q,m∣ev t u∧(u.x≠0∨u.y≠0)∧
    (2*u.x+u.y)^2 < 12*m∧3*u.y^2≤ m:=by
 let k:=m.toNat
 have hk:(k:ℤ)=m:=Int.toNat_of_nonneg hm.le
 let u:=(12*k-1).sqrt+1
 let v:=(k/3).sqrt+1
 have hu:12*k≤ u^2:=by
  have:=Nat.lt_succ_sqrt (12*k-1)
  change 12*k-1 < u*u at this
  rw [sq];omega
 have hv:k < 3*v^2:=by
  have:=Nat.lt_succ_sqrt (k/3)
  change k/3 < v*v at this
  rw [sq];omega
 have hcard:2*k < u*v:=by
  by_contra! hle
  have hp:(u*v)^2≤(2*k)^2:=Nat.pow_le_pow_left hle 2
  have hk':0 < k:=by omega
  rw [mul_pow] at hp
  nlinarith [Nat.mul_le_mul_right (v^2) hu,Nat.mul_lt_mul_of_pos_left hv hk']
 let f (z:Fin u × Fin v):Fin (2*k):=
  ⟨(((z.1.val:ℤ)+(2*t-1)*z.2.val)%(2*m)).toNat,by
   have:=Int.emod_lt_of_pos ((z.1.val:ℤ)+(2*t-1)*z.2.val) (by omega:0 < 2*m)
   omega⟩
 obtain ⟨a,b,hab,he⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hcard)
 let r:=(a.1.val:ℤ)-b.1.val
 let s:=(a.2.val:ℤ)-b.2.val
 have he':((b.1.val:ℤ)+(2*t-1)*b.2.val) ≡ ((a.1.val:ℤ)+(2*t-1)*a.2.val) [ZMOD 2*m]:=by
  have hk':=congrArg Fin.val he
  dsimp [f] at hk'
  have h1:=Int.emod_nonneg ((a.1.val:ℤ)+(2*t-1)*a.2.val) (by omega:2*m≠0)
  have h2:=Int.emod_nonneg ((b.1.val:ℤ)+(2*t-1)*b.2.val) (by omega:2*m≠0)
  unfold Int.ModEq;omega
 obtain ⟨q,hq⟩:=he'.dvd
 let x:=m*q-t*s
 have hx:2*x+s=r:=by dsimp [x,s,r];linear_combination -hq
 refine ⟨⟨x,s⟩,⟨q,by dsimp [ev,x];ring⟩,?_,?_,?_⟩
 ·change x≠0∨s≠0
  by_contra! h
  apply hab
  dsimp [r,s] at hx h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
 ·change (2*x+s)^2 < 12*m
  rw [hx,←hk]
  have hr:r.natAbs < u:=by dsimp [r];omega
  have hr':r.natAbs^2≤12*k-1:=Nat.le_sqrt'.mp (by exact Nat.le_of_lt_succ hr)
  have hr'':r.natAbs^2 < 12*k:=by omega
  rw [←sq_abs,←Int.natCast_natAbs]
  exact_mod_cast hr''
 ·change 3*s^2≤ m
  rw [←hk]
  have hs:s.natAbs < v:=by dsimp [s];omega
  have hs':s.natAbs^2≤ k/3:=Nat.le_sqrt'.mp (by exact Nat.le_of_lt_succ hs)
  have hs'':3*s.natAbs^2≤ k:=by omega
  rw [←sq_abs s,←Int.natCast_natAbs]
  exact_mod_cast hs''
lemma nz33 (u:Q) (hu:u.x≠0∨u.y≠0):nor 8 u≠0:=by
 intro he
 have h:(2*u.x+u.y)^2=33*u.y^2:=by dsimp [nor] at he;linear_combination 4*he
 have hy:u.y≠0:=by
  intro hz;rw [hz] at h;simp at h;exact hu.elim (fun h' => h' h) (fun h' => h' hz)
 have hi:Irrational (Real.sqrt 33):=by
  norm_cast
  have hh:¬IsSquare (33:ℕ):=by
   rintro ⟨k,hk⟩
   rcases le_or_gt k 5 with hk'|hk' <;> nlinarith
  simpa using irrational_sqrt_natCast_iff.mpr hh
 apply hi.ne_rational |2*u.x+u.y| |u.y|
 rw [Int.cast_abs,Int.cast_abs]
 have hy':(u.y:ℝ)≠0:=by exact_mod_cast hy
 rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity),div_pow,sq_abs,sq_abs,
  eq_div_iff (pow_ne_zero _ hy')]
 exact_mod_cast h.symm
lemma nm_three (u:Q):nor 8 u % 3≠2:=by
 have h:∀ x y:ZMod 3,x^2+x*y-8*y^2≠2:=by decide
 intro he
 apply h u.x u.y
 have he':(nor 8 u:ZMod 3)=2:=by
  rw [←ZMod.intCast_mod (nor 8 u) 3]
  change ((nor 8 u%3:ℤ):ZMod 3)=2
  rw [he];norm_num
 simpa [nor] using he'
lemma halve (u:Q) (he:2∣nor 8 u):
  ∃ v w:Q,nor 8 w=-2∧mul 8 u w=⟨2*v.x,2*v.y⟩:=by
 have hx:2∣u.x∨2∣u.x+u.y:=by
  have:2∣u.x*(u.x+u.y):=by
   rw [show u.x*(u.x+u.y)=nor 8 u+2*(4*u.y^2) by dsimp [nor];ring]
   exact dvd_add he (dvd_mul_right _ _)
  exact (by norm_num:Prime (2:ℤ)).dvd_or_dvd this
 rcases hx with ⟨a,ha⟩|⟨a,ha⟩
 ·refine ⟨⟨3*a-4*u.y,u.y-a⟩,⟨3,-1⟩,by decide,?_⟩
  apply ext <;> dsimp [mul] <;> omega
 ·refine ⟨⟨u.x+4*u.y,a+u.y⟩,⟨2,1⟩,by decide,?_⟩
  apply ext <;> dsimp [mul] <;> omega
lemma generator33 {m t:ℤ} (hm:m%3=1) (hm':m%2=1)
  (ht:m∣t^2-t-8):∃ v:Q,m∣ev t v∧nor 8 v=m:=by
 obtain ⟨u,hev,hu,hx,hy⟩:=rect |m| t (abs_pos.mpr (by omega))
 rw [abs_dvd] at hev
 have hn:=from_ev u ht hev
 have hlo:-3*|m| < nor 8 u:=by
  dsimp [nor];nlinarith [sq_nonneg (2*u.x+u.y)]
 have hhi:nor 8 u < 3*|m|:=by
  dsimp [nor];nlinarith [sq_nonneg u.y]
 have hcase:nor 8 u=m∨nor 8 u=-2*m:=by
  obtain ⟨q,hq⟩:=hn
  have hq':|q| < 3:=by
   apply lt_of_mul_lt_mul_left _ (abs_nonneg m)
   rw [←abs_mul,←hq]
   exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have:=nm_three u
  have:=nz33 u hu
  rw [abs_lt] at hq'
  rcases (show q=-2∨q=-1∨q=0∨q=1∨q=2 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
 rcases hcase with h|h
 ·exact ⟨u,hev,h⟩
 obtain ⟨v,w,hw,hvw⟩:=halve u (by rw [h];omega)
 have hv:2∣m-1:=by omega
 obtain ⟨k,hk⟩:=hv
 have h2:m∣2*ev t v:=by
  rw [show 2*ev t v=ev t (mul 8 u w) by rw [hvw];dsimp [ev];ring]
  rw [show ev t (mul 8 u w)=ev t u*ev t w - (t^2-t-8)*(u.y*w.y) by dsimp [ev,mul];ring]
  exact dvd_sub (dvd_mul_of_dvd_left hev _) (dvd_mul_of_dvd_left ht _)
 have he:m∣ev t v:=by
  rw [show ev t v=m*ev t v - 2*ev t v*k by linear_combination -(ev t v)*hk]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left h2 _)
 refine ⟨v,he,?_⟩
 have h4:4*nor 8 v=(-2*m)*(-2):=by
  rw [←h,←hw,←nmul,hvw]
  dsimp [nor];ring
 omega
lemma avoidTwo (u:Q) (h:2∣nor (-3) u):4∣nor (-3) u:=by
 have hp:(nor (-3) u:ZMod 2)=0:=by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
 have aux:∀ x y:ZMod 2,x^2+x*y-(-3)*y^2=0→ x=0∧y=0:=by decide
 dsimp [nor] at hp;push_cast at hp
 obtain ⟨hx,hy⟩:=aux u.x u.y hp
 obtain ⟨a,ha⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
 obtain ⟨b,hb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
 exact ⟨a^2+a*b+3*b^2,by dsimp [nor];rw [ha,hb];push_cast;ring⟩
lemma cancelThree {m a b:ℤ} (ha:m∣3*a) (hb:m∣b*a)
  (hc:¬ 3∣b):m∣a:=by
 rcases (show 3∣b-1∨3∣b+1 from by omega) with ⟨t,ht⟩|⟨t,ht⟩
 ·rw [show a=b*a-3*a*t by linear_combination -a*ht]
  exact dvd_sub hb (dvd_mul_of_dvd_left ha _)
 ·rw [show a=3*a*t-b*a by linear_combination a*ht]
  exact dvd_sub (dvd_mul_of_dvd_left ha _) hb
lemma reduceThree {m t:ℤ} (ht:m∣t^2-t-(-3)) (u:Q) (hu:m∣ev t u)
  (hn:nor (-3) u=3*m):∃ v:Q,m∣ev t v∧nor (-3) v=m:=by
 have hz:3∣u.x∨3∣u.x+u.y:=by
  apply (show Prime (3:ℤ) by norm_num).dvd_or_dvd
  exact ⟨m-u.y^2,by dsimp [nor] at hn;linear_combination hn⟩
 have pick:(3∣u.x∧(¬ 3∣t∨¬ 3∣u.x+u.y))∨
   (3∣u.x+u.y∧(¬ 3∣1-t∨¬ 3∣u.x)):=by omega
 obtain ⟨v,w,he,hnw,hok⟩:∃ v w:Q,mul (-3) v w=u∧nor (-3) w=3∧
   (¬ 3∣ev t w∨¬ 3∣ev t (conj v)):=by
  rcases pick with ⟨⟨k,hk⟩,hp⟩|⟨⟨k,hk⟩,hp⟩
  ·refine ⟨⟨k+u.y,-k⟩,⟨0,1⟩,?_,by decide,?_⟩
   ·apply ext <;> dsimp [mul] <;> omega
   ·dsimp [ev,conj]
    rcases hp with h|h
    ·exact Or.inl (by simpa)
    by_cases ht':3∣t
    ·right;rintro ⟨n,h'⟩
     apply h
     obtain ⟨s,hs⟩:=ht'
     refine ⟨k+n-k*s,?_⟩
     linear_combination hk+h'-k*hs
    exact Or.inl (by simpa)
  ·refine ⟨⟨-u.y,k⟩,⟨1,-1⟩,?_,by decide,?_⟩
   ·apply ext <;> dsimp [mul] <;> omega
   ·dsimp [ev,conj]
    by_cases ht':3∣1-t
    ·right;rintro ⟨n,h'⟩
     have h:¬ 3∣u.x:=hp.resolve_left (by omega)
     apply h
     obtain ⟨s,hs⟩:=ht'
     refine ⟨k+n-k*s,?_⟩
     linear_combination hk+h'-k*hs
    exact Or.inl (by simpa [sub_eq_add_neg] using ht')
 have hv:nor (-3) v=m:=by rw [←he,nmul,hnw] at hn;omega
 have hw:m∣ev t w*ev t v:=by
  rw [show ev t w*ev t v=ev t (mul (-3) v w)+(t^2-t-(-3))*(v.y*w.y) by dsimp [ev,mul];ring,he]
  exact dvd_add hu (dvd_mul_of_dvd_left ht _)
 have hc (z:Q):m∣(nor (-3) z-ev t (conj z)*ev t z):=by
  rw [show nor (-3) z-ev t (conj z)*ev t z=(t^2-t-(-3))*z.y^2 by dsimp [nor,ev,conj];ring]
  exact dvd_mul_of_dvd_left ht _
 have h3:m∣3*ev t v:=by
  rw [←hnw,show nor (-3) w*ev t v =
   (nor (-3) w-ev t (conj w)*ev t w)*ev t v+ev t (conj w)*(ev t w*ev t v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (hc w) _) (dvd_mul_of_dvd_right hw _)
 refine ⟨v,?_,hv⟩
 rcases hok with ho|ho
 ·exact cancelThree h3 hw ho
 have h':=hc v
 rw [hv] at h'
 exact cancelThree h3 ((dvd_sub_right (dvd_refl m)).mp h') ho
lemma generator11 {m t:ℤ} (hm:0 < m) (hm':m%2=1)
  (ht:m∣t^2-t-(-3)):∃ v:Q,m∣ev t v∧nor (-3) v=m:=by
 obtain ⟨u,hev,hu,hx,hy⟩:=rect m t hm
 have hn:=from_ev u ht hev
 have hlo:0 < nor (-3) u:=by
  dsimp [nor]
  rcases hu with hu|hu
  ·nlinarith [sq_pos_of_ne_zero hu,sq_nonneg (u.x+u.y),sq_nonneg u.y]
  ·nlinarith [sq_pos_of_ne_zero hu,sq_nonneg (u.x+u.y),sq_nonneg u.x]
 have hhi:nor (-3) u < 4*m:=by dsimp [nor];nlinarith
 obtain ⟨q,hq⟩:=hn
 have hq':0 < q∧q < 4:=by
  rw [hq] at hlo hhi
  exact ⟨pos_of_mul_pos_right hlo hm.le,lt_of_mul_lt_mul_left (by linarith:m*q < m*4) hm.le⟩
 rcases (show q=1∨q=2∨q=3 by omega) with rfl|rfl|rfl
 ·exact ⟨u,hev,by omega⟩
 ·have:=avoidTwo u (by omega)
  omega
 exact reduceThree ht u hev (by omega)
lemma extract {h m:ℤ} {u:Q} (hm:m≠0) (hn:nor h u=m^3)
  (hc:IsCoprime u.y m)
  (gen:∀ t:ℤ,m∣t^2-t-h→∃ d:Q,m∣ev t d∧nor h d=m):
  ∃ d v:Q,nor h v=1∧u=mul h (cb h d) v:=by
 have hc':IsCoprime (m^3) (u.y^2):=hc.symm.pow
 obtain ⟨r,s,hs⟩:=(show IsCoprime u.y (m^3) from hc.pow_right)
 let t:=-(u.x*r)
 have he:m^3∣ev t u:=by
  exact ⟨s*u.x,by dsimp [ev,t];linear_combination -u.x*hs⟩
 have ht:m^3∣t^2-t-h:=by
  apply hc'.dvd_of_dvd_mul_right
  rw [show (t^2-t-h)*u.y^2=nor h u - ev t u*ev t (conj u) by
   dsimp [nor,ev,conj];ring,hn]
  exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left he _)
 obtain ⟨d,hd,hnd⟩:=gen t ((dvd_pow_self _ (by decide:3≠0)).trans ht)
 let w:=cb h d
 have hnw:nor h w=m^3:=by rw [show w=cb h d by rfl,ncb,hnd]
 have hw:m^3∣ev t w:=by
  have eq (a b:Q):ev t (mul h a b)=ev t a*ev t b - (t^2-t-h)*(a.y*b.y):=by
   dsimp [ev,mul];ring
  unfold w cb
  rw [eq,eq,sub_mul,←pow_two,←pow_succ]
  exact dvd_sub (dvd_sub (pow_dvd_pow_of_dvd hd _) (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left ht _) _)) (dvd_mul_of_dvd_left ht _)
 have hx:m^3∣(mul h (conj w) u).x:=by
  rw [show (mul h (conj w) u).x =
     ev t w*u.x+((1-t)*w.y)*ev t u+(t^2-t-h)*(w.y*u.y) by dsimp [ev,mul,conj];ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_right he _))
   (dvd_mul_of_dvd_left ht _)
 have hy:m^3∣(mul h (conj w) u).y:=by
  rw [show (mul h (conj w) u).y =
     ev t w*u.y - w.y*ev t u by dsimp [ev,mul,conj];ring]
  exact dvd_sub (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_right he _)
 obtain ⟨a,ha⟩:=hx
 obtain ⟨b,hb⟩:=hy
 have hv:mul h (conj w) u=⟨m^3*a,m^3*b⟩:=ext ha hb
 have h3:=pow_ne_zero 3 hm
 have heq:u=mul h w ⟨a,b⟩:=by
  have ht':=congrArg (mul h w) hv
  rw [←assoc,show mul h w (conj w)=⟨nor h w,0⟩ by
   apply ext <;> dsimp [mul,conj,nor] <;> ring,hnw] at ht'
  apply ext
  ·apply mul_left_cancel₀ h3
   convert congrArg Q.x ht' using 1 <;> dsimp [mul] <;> ring
  ·apply mul_left_cancel₀ h3
   convert congrArg Q.y ht' using 1 <;> dsimp [mul] <;> ring
 refine ⟨d,⟨a,b⟩,?_,heq⟩
 rw [heq,nmul,hnw] at hn
 exact mul_left_cancel₀ h3 (by simpa using hn)
def up:Q:=⟨19,8⟩
def dn:Q:=⟨27,-8⟩
lemma shape33 (v:Q) (hn:nor 8 v=1):
  ∃ z:Q,v=cb 8 z∨mul 8 v up=cb 8 z∨mul 8 v dn=cb 8 z:=by
 by_cases hv:v.y=0
 ·have hx:v.x^2=1:=by simpa [nor,hv] using hn
  refine ⟨v,Or.inl ?_⟩
  apply ext <;> dsimp [cb,mul] <;> rw [hv] <;> simp [←sq,hx]
 let r:=2*v.x+v.y
 have hr:r^2=33*v.y^2+4:=by dsimp [nor] at hn;dsimp [r];linear_combination 4*hn
 have hy:2≤|v.y|:=by
  by_contra! h
  rw [abs_lt] at h
  have hu:v.y=1∨v.y=-1:=by omega
  rcases hu with hu|hu <;> rw [hu] at hr <;> norm_num at hr <;>
   rcases (show r≤-7∨-6≤ r∧r≤6∨7≤ r by omega) with hh|hh|hh <;> nlinarith
 have lo:22*|v.y| < 4*|r|:=by
  nlinarith [sq_abs v.y,sq_abs r,abs_nonneg r,abs_nonneg v.y]
 have hi:4*|r| < 24*|v.y|:=by
  nlinarith [sq_abs v.y,sq_abs r,abs_nonneg r,abs_nonneg v.y]
 have choice:(mul 8 v up).y.natAbs < v.y.natAbs∨(mul 8 v dn).y.natAbs < v.y.natAbs:=by
  simp only [←Int.natCast_natAbs] at lo hi
  dsimp [up,dn,mul,r] at *
  omega
 rcases choice with h|h
 ·obtain ⟨z,hz|hz|hz⟩:=shape33 (mul 8 v up) (by rw [nmul,hn];decide)
  ·exact ⟨z,Or.inr (Or.inl hz)⟩
  ·refine ⟨mul 8 z dn,Or.inr (Or.inr ?_)⟩
   rw [mcb,←hz]
   apply ext <;> dsimp [cb,mul,up,dn] <;> ring
  ·refine ⟨z,Or.inl ?_⟩
   rw [←hz]
   apply ext <;> dsimp [mul,up,dn] <;> ring
 ·obtain ⟨z,hz|hz|hz⟩:=shape33 (mul 8 v dn) (by rw [nmul,hn];decide)
  ·exact ⟨z,Or.inr (Or.inr hz)⟩
  ·refine ⟨z,Or.inl ?_⟩
   rw [←hz]
   apply ext <;> dsimp [mul,up,dn] <;> ring
  ·refine ⟨mul 8 z up,Or.inr (Or.inl ?_)⟩
   rw [mcb,←hz]
   apply ext <;> dsimp [cb,mul,up,dn] <;> ring
termination_by v.y.natAbs
lemma three_cb (z:Q):3∣(cb 8 z).y:=by
 exact ⟨z.x^2*z.y+z.x*z.y^2+3*z.y^3,by dsimp [cb,mul];ring⟩
lemma cube33 (v:Q) (hn:nor 8 v=1) (hy:3∣v.y):
  ∃ z:Q,v=cb 8 z:=by
 have hx:¬3∣v.x:=by
  rintro ⟨a,ha⟩
  obtain ⟨b,hb⟩:=hy
  have:(3:ℤ)∣1:=⟨3*(a^2+a*b-8*b^2),by rw [←hn];dsimp [nor];rw [ha,hb];ring⟩
  omega
 obtain ⟨z,hz|hz|hz⟩:=shape33 v hn
 ·exact ⟨z,hz⟩
 ·have h:=three_cb z
  rw [←hz] at h;dsimp [up,mul] at h;omega
 ·have h:=three_cb z
  rw [←hz] at h;dsimp [dn,mul] at h;omega
lemma take33 (u:Q) (m:ℤ) (hm:m%3=1) (hm':m%2=1) (hu:3∣u.y)
  (hn:nor 8 u=m^3) (hc:IsCoprime u.y m):
  ∃ z:Q,u=cb 8 z∧nor 8 z=m:=by
 obtain ⟨d,v,hv,he⟩:=extract (by omega:m≠0) hn hc (fun _ => generator33 hm hm')
 have hy:3∣v.y:=by
  have hh:=three_cb d
  have hn':3∣(cb 8 d).x*v.y:=by
   rw [he] at hu
   dsimp [mul] at hu
   have hh':=dvd_sub hu (dvd_mul_of_dvd_left hh (v.x+v.y))
   obtain ⟨k,hk⟩:=hh'
   exact ⟨k,by linear_combination hk⟩
  rcases (show Prime (3:ℤ) by norm_num).dvd_or_dvd hn' with h|h
  ·have h3:3∣nor 8 u:=by
    rw [he,nmul]
    apply dvd_mul_of_dvd_left
    dsimp [nor]
    exact dvd_sub (dvd_add (dvd_pow h (by decide)) (dvd_mul_of_dvd_left h _))
     (dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _)
   rw [hn] at h3
   have:=(show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow h3
   omega
  exact h
 obtain ⟨w,hw⟩:=cube33 v hv hy
 rw [hw,←mcb] at he
 refine ⟨mul 8 d w,he,?_⟩
 rw [he,ncb] at hn
 exact (show Odd 3 by decide).pow_injective hn
lemma take11 (u:Q) (m:ℤ) (hm:0 < m) (hm':m%2=1)
  (hn:nor (-3) u=m^3) (hc:IsCoprime u.y m):
  ∃ z:Q,u=cb (-3) z∧nor (-3) z=m:=by
 obtain ⟨d,v,hv,he⟩:=extract hm.ne' hn hc (fun _ => generator11 hm hm')
 have hy:v.y=0:=by
  by_contra h
  dsimp [nor] at hv
  nlinarith [sq_nonneg (2*v.x+v.y),show 1≤ v.y^2 by
   rcases lt_or_gt_of_ne h with h|h <;> nlinarith]
 have hx:v.x^2=1:=by simpa [nor,hy] using hv
 have hw:v=cb (-3) v:=by
  apply ext <;> dsimp [cb,mul] <;> rw [hy] <;> simp [←sq,hx]
 have he':u=cb (-3) (mul (-3) d v):=by
  rw [mcb,←hw];exact he
 refine ⟨_,he',?_⟩
 rw [he',ncb] at hn
 exact (show Odd 3 by decide).pow_injective hn
end Quad
def cr (a b:ℚ):ℚ:=a^3+99*a*b^2
def ci (a b:ℚ):ℚ:=3*a^2*b+33*b^3
lemma first (a b c:ℤ) (hb:b≠0) (hc:IsCoprime c b)
  (he:c^2=a^3+297*b^6) (ha:a%4=2) (ha':a%9=3)
  (hcc:108∣c-9*b^3):
  ∃ p q:ℚ,p^2-33*q^2≠0∧cr p q+3*ci p q=1∧
   (c:ℚ)/b^3=9*cr p q+99*ci p q:=by
 obtain ⟨t,ht⟩:=hcc
 obtain ⟨m,hm⟩:∃ m:ℤ,a=-6*m:=⟨-(a/6),by omega⟩
 have hm':m%3=1:=by omega
 have hm'':m%2=1:=by omega
 let u:Quad.Q:=⟨b^3-6*t,3*t⟩
 have hct:c=9*b^3+108*t:=by linear_combination ht
 have hn:Quad.nor 8 u=m^3:=by
  rw [hm,hct] at he
  dsimp [u,Quad.nor]
  apply mul_left_cancel₀ (by decide:(216:ℤ)≠0)
  linear_combination -he
 have hu:IsCoprime u.y m:=by
  have hc':IsCoprime (3*t) b:=by
   obtain ⟨r,s,hr⟩:=hc
   exact ⟨36*r,s+9*r*b^2,by linear_combination hr-r*ht⟩
  obtain ⟨r,s,hr⟩:=(show IsCoprime (3*t) (b^6) from hc'.pow_right)
  apply (IsCoprime.pow_right_iff (m:=3) (by decide)).mp
  rw [←hn]
  refine ⟨r+s*(3*b^3+18*t),s,?_⟩
  dsimp [u,Quad.nor];linear_combination hr
 obtain ⟨z,hz,hz'⟩:=Quad.take33 u m hm' hm'' ⟨t,rfl⟩ hn hu
 have hz₁:=congrArg Quad.Q.x hz
 have hz₂:=congrArg Quad.Q.y hz
 dsimp [u,Quad.cb,Quad.mul] at hz₁ hz₂
 let p:=(2*(z.x:ℚ)+z.y)/(2*b)
 let q:=(z.y:ℚ)/(2*b)
 have hn':p^2-33*q^2=(m:ℚ)/b^2:=by
  dsimp [p,q];rw [←hz'];unfold Quad.nor;push_cast;field_simp;ring
 have hb':(b:ℚ)≠0:=by exact_mod_cast hb
 have h₁:=congrArg (Int.cast:ℤ→ℚ) hz₁
 have h₂:=congrArg (Int.cast:ℤ→ℚ) hz₂
 push_cast at h₁ h₂
 have hr:cr p q=((b:ℚ)^3-6*t+3*t/2)/b^3:=by
  dsimp [cr,p,q];field_simp
  linear_combination -8*h₁-4*h₂
 have hi:ci p q=(3*(t:ℚ)/2)/b^3:=by
  dsimp [ci,p,q];field_simp
  linear_combination -4*h₂
 refine ⟨p,q,?_,?_,?_⟩
 ·rw [hn']
  exact div_ne_zero (by exact_mod_cast (show m≠0 by clear*- hm';omega)) (pow_ne_zero _ hb')
 ·rw [hr,hi];field_simp;ring
 ·rw [hr,hi,hct];push_cast;field_simp;ring
lemma secant (U V p q:ℚ) (he:V^2=U^3+297) (hu:U+6≠0)
  (hn:p^2-33*q^2≠0) (hp:cr p q+3*ci p q=1)
  (hv:V=9*cr p q+99*ci p q):
  let m:=(V+9)/(U+6)
  let S:=m*(m^2+12-U)-9
  ∃ a b:ℚ,S=cr a b∧ci a b=3:=by
 intro m S
 let c:=6*m-9
 let P:=cr p q
 let Q:=ci p q
 change P+3*Q=1 at hp
 change V=9*P+99*Q at hv
 have hm:V=m*(U+6)-9:=by dsimp [m];field_simp;ring
 have hF:m^2*(U+6)-18*m-U^2+6*U-36=0:=by
  apply mul_left_cancel₀ hu
  rw [hm] at he
  linear_combination he
 have hl:216*P= -9*V+297:=by linear_combination 297*hp+9*hv
 have hr:216*Q=3*V-27:=by linear_combination -27*hp-3*hv
 have h₁:216*(P*S+99*Q)=cr c 3:=by
  rw [mul_add,←mul_assoc 216 P S,hl,show 216*(99*Q)=99*(216*Q) by ring,hr,hm]
  dsimp [S,c,cr];linear_combination -9*m^2*hF
 have h₂:216*(3*P+Q*S)=ci c 3:=by
  rw [mul_add,show 216*(3*P)=3*(216*P) by ring,hl,←mul_assoc 216 Q S,hr,hm]
  dsimp [S,c,ci];linear_combination 3*m^2*hF
 let a:=(p*c-99*q)/(6*(p^2-33*q^2))
 let b:=(3*p-c*q)/(6*(p^2-33*q^2))
 have hd:6*(p^2-33*q^2)≠0:=mul_ne_zero (by norm_num) hn
 have hac:(6*(p^2-33*q^2))*a=p*c-99*q:=mul_div_cancel₀ _ hd
 have hbc:(6*(p^2-33*q^2))*b=3*p-c*q:=mul_div_cancel₀ _ hd
 have ha:6*(p*a+33*q*b)=c:=by
  apply mul_left_cancel₀ hn;linear_combination p*hac+33*q*hbc
 have hb:6*(p*b+q*a)=3:=by
  apply mul_left_cancel₀ hn;linear_combination q*hac+p*hbc
 have h₃:216*(P*cr a b+33*Q*ci a b)=cr c 3:=by
  conv_rhs => rw [←ha,←hb]
  dsimp [P,Q,cr,ci];ring
 have h₄:216*(P*ci a b+Q*cr a b)=ci c 3:=by
  conv_rhs => rw [←ha,←hb]
  dsimp [P,Q,cr,ci];ring
 have hn':216*(P^2-33*Q^2)≠0:=by
  rw [show P^2-33*Q^2=(p^2-33*q^2)^3 by dsimp [P,Q,cr,ci];ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
 refine ⟨a,b,?_,?_⟩
 ·apply mul_left_cancel₀ hn'
  linear_combination P*h₁-33*Q*h₂-P*h₃+33*Q*h₄
 ·apply mul_left_cancel₀ hn'
  linear_combination Q*h₁-P*h₂-Q*h₃+P*h₄
lemma second {a b c:ℤ} (hb:0 < b) (ha:IsCoprime a b)
  (he:c^2=a^3+(-11)*b^6):∃ w:ℤ,3*a*w=2*b^3+11*w^3:=by
 have ha':0 < a:=by
  by_contra! h
  have:=mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg a)
  nlinarith [show 0 < b^6 by positivity]
 have ho:a%2=1:=by
  by_contra h
  have hc:∀ x y z:ZMod 8,z^2=x^3+(-11)*y^6→4*x=0→4*y=0:=by decide +kernel
  have he':=congrArg (Int.cast:ℤ→ZMod 8) he
  push_cast at he'
  have hxa:(4:ZMod 8)*a=0:=by
   rw [←Int.cast_ofNat (R:=ZMod 8) (n:=4),←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
   norm_num
   omega
  have hxb:=hc a b c he' hxa
  have ha₂:(a:ZMod 2)=0:=by
   rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
   norm_num
   omega
  have hb₂:(b:ZMod 2)=0:=by
   have hh:(8:ℤ)∣4*b:=by
    have hcast:((4*b:ℤ):ZMod 8)=0:=by simpa using hxb
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
   rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
   norm_num
   omega
  exact nz_coprime ha hb₂ ha₂
 let u:Quad.Q:=⟨c-b^3,2*b^3⟩
 have hn:Quad.nor (-3) u=a^3:=by dsimp [Quad.nor,u];linear_combination he
 have h2:IsCoprime 2 a:=⟨-(a/2),1,by omega⟩
 have hu:IsCoprime u.y a:=h2.mul_left ha.symm.pow_left
 obtain ⟨z,hz,hz'⟩:=Quad.take11 u a ha' ho hn hu
 have hy:=congrArg Quad.Q.y hz
 dsimp [u,Quad.cb,Quad.mul] at hy
 exact ⟨z.y,by rw [←hz'];dsimp [Quad.nor];linear_combination -hy⟩
lemma to_other {a b:ℚ} (hi:ci a b=3):
  ∃ r t w:ℤ,0 < t∧IsCoprime r t∧r≠0∧
    (∃ z:ℤ,3*r*z=2*t^3+11*z^3)∧w^2=r^3+(-11)*t^6∧
    cr a b*((t:ℚ)^3*r^3)=w*(r^3+88*(t:ℚ)^6):=by
 unfold ci at hi
 have h:a^2*b+11*b^3=1:=by linear_combination hi/3
 have hb:b≠0:=by intro hz;rw [hz] at hi;norm_num at hi
 have h':(a/b)^2=(1/b)^3+((-11:ℤ):ℚ):=by push_cast;field_simp;linear_combination h
 obtain ⟨r,t,w,ht,hr,_,h₁,h₂,he⟩:=clearRat _ _ (-11) h'
 have ht':(t:ℚ)≠0:=by exact_mod_cast ht.ne'
 have hr':r≠0:=by intro h0;rw [h0] at h₁;simp [hb] at h₁
 refine ⟨r,t,w,ht,hr,hr',second ht hr he,he,?_⟩
 have hm:cr a b=(a/b)*((1/b)^3+88)/((1/b)^3):=by
  dsimp [cr];field_simp
  linear_combination a*h
 rw [h₁,h₂] at hm
 have hr'':(r:ℚ)≠0:=by exact_mod_cast hr'
 rw [hm];field_simp
def M {R:Type} [CommRing R] (a b:R):=b*(a+6*b^2)
def NN {R:Type} [CommRing R] (a b c:R):=
 (c+9*b^3)*((c+9*b^3)^2*b^2+(12*b^2-a)*(M a b)^2) - 9*((M a b)^3*b^2)
def DD {R:Type} [CommRing R] (a b:R):=(M a b)^3*b^2
def sec {R:Type} [Field R] (u v:R):=
 let m:=(v+9)/(u+6)
 m*(m^2+12-u)-9
lemma slope_clear {R:Type} [Field R] (a b c:R) (hb:b≠0) (hu:a/b^2+6≠0):
  sec (a/b^2) (c/b^3)*DD a b=NN a b c:=by
 let m:=(c/b^3+9)/(a/b^2+6)
 have he:m*M a b=c+9*b^3:=by
  have hu':m*(a/b^2+6)=c/b^3+9:=div_mul_cancel₀ _ hu
  rw [show M a b=(a/b^2+6)*b^3 by dsimp [M];field_simp,←mul_assoc,hu']
  field_simp
 have ha:a/b^2*b^2=a:=div_mul_cancel₀ _ (pow_ne_zero _ hb)
 change (m*(m^2+12-a/b^2)-9)*_=_
 unfold NN DD
 rw [←he]
 linear_combination -m*(M a b)^3*ha
lemma pw_inv {x:K} (hx:x≠0):pw x 227=x⁻¹:=by
 rw [pw_eq]
 apply mul_right_cancel₀ hx
 rw [←pow_succ,inv_mul_cancel₀ hx]
 exact ZMod.pow_card_sub_one_eq_one hx
lemma d_elim (r t z S:K) (hr:r≠0) (ht:t≠0)
  (hz:3*r*z=2*t^3+11*z^3)
  (hS:S^2=((r/t^2)^3-11)*(((r/t^2)^3+88)/((r/t^2)^3))^2):
  elim (S^2)=0:=by
 let d:=z/(2*t)
 have he:(r/t^2)*(3*d)=1+44*d^3:=by
  dsimp [d]
  have h2:(2:K)≠0:=by decide
  field_simp
  linear_combination 4*hz
 have hd:3*d≠0:=by
  intro h
  have hz':d=0:=(mul_eq_zero.mp h).resolve_left (by decide)
  rw [hz'] at he
  simp at he
 have hq:S^2=qVal d:=by
  have hu:1+44*d^3=(r/t^2)*(3*d):=he.symm
  dsimp [qVal]
  rw [hu,pw_inv hd,mul_inv_cancel_right₀ hd,
   pw_inv (pow_ne_zero 3 (div_ne_zero hr (pow_ne_zero 2 ht)))]
  simpa [div_eq_mul_inv] using hS
 rw [hq]
 apply dTable
 rw [←hq]
 rcases eq_or_ne S 0 with h|h
 ·right;simp [h]
 left;rw [pw_eq,←pow_mul]
 exact ZMod.pow_card_sub_one_eq_one h
lemma mod_lift (a b c r t z w:K) (hb:b≠0)
  (ha:a/b^2+6≠0) (hp:t=0→ r≠0)
  (hz:3*r*z=2*t^3+11*z^3) (he:w^2=r^3+(-11)*t^6)
  (hN:NN a b c*(t^3*r^3)=w*(r^3+88*t^6)*DD a b):
  elim (sVal (a/b^2) (c/b^3)^2)=0:=by
 have h6:a+6*b^2≠0:=by
  intro h
  apply ha
  field_simp
  linear_combination h
 have hD:DD a b≠0:=by
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hb h6)) (pow_ne_zero _ hb)
 let S:=sVal (a/b^2) (c/b^3)
 have hs:S*DD a b=NN a b c:=by
  dsimp [S,sVal]
  rw [pw_inv ha,←div_eq_mul_inv]
  exact slope_clear a b c hb ha
 have hN':S*(t^3*r^3)=w*(r^3+88*t^6):=by
  apply mul_right_cancel₀ hD
  rw [mul_right_comm,hs]
  exact hN
 have ht:t≠0:=by
  intro h
  have hr:=hp h
  have hw:w≠0:=by intro h';rw [h,h'] at he;simp at he;exact pow_ne_zero 3 hr he.symm
  rw [h] at hN';simp [hr,hw] at hN'
 have hr:r≠0:=by
  intro h
  have hw:w≠0:=by intro h';rw [h,h'] at he;simp [ht,show (11:K)≠0 by decide] at he
  rw [h] at hN';simp [ht,hw,show (88:K)≠0 by decide] at hN'
 refine d_elim r t z S hr ht hz ?_
 have h':=congrArg (fun x:K => x^2) hN'
 rw [mul_pow w,he] at h'
 field_simp
 convert h' using 1 <;> ring
lemma point_obstruction {a b c:ℤ} (hb:0 < b) (ha:IsCoprime a b) (hc:IsCoprime c b)
  (he:c^2=a^3+297*b^6) (ha₂:a%4=2) (ha₃:a%9=3)
  (hcc:108∣c-9*b^3) (h8:(34*a+123*b^2)%8=7)
  (hpass:(b:K)≠0→ passes ((a:K)/b^2) ((c:K)/b^3)):False:=by
 have hj:=jacobi_obstruction ha he h8
 have hb':(b:K)≠0:=by
  intro hz
  have h:=nz_coprime ha hz
  have e:=congrArg (Int.cast:ℤ→K) he
  push_cast at e
  rw [hz,zero_pow (by decide:6≠0),mul_zero,add_zero] at e
  have hn:=nz_coprime hc hz
  apply hj
  rw [hz,zero_pow (by decide:2≠0),mul_zero,sub_zero]
  have h':=congrArg (fun x:K => x^114) e
  change ((c:K)^2)^114=((a:K)^3)^114 at h'
  rw [←pow_mul,←pow_mul,show 3*114=228+114 by decide,pow_add,
   show (a:K)^228=1 from ZMod.pow_card_sub_one_eq_one h,one_mul] at h'
  exact h'.symm.trans (ZMod.pow_card_sub_one_eq_one hn)
 obtain ⟨hu,_,ht⟩:=hpass hb'
 have hu':=sub_ne_zero.mpr hu
 rw [sub_neg_eq_add] at hu'
 have hm:(a:ℚ)/b^2+6≠0:=by
  intro hz
  field_simp at hz
  rw [mul_zero] at hz
  have h0:a+b^2*6=0:=by exact_mod_cast hz
  have h0':=congrArg (Int.cast:ℤ→K) h0
  push_cast at h0'
  apply hu'
  field_simp
  linear_combination h0'
 have he':((c:ℚ)/b^3)^2=((a:ℚ)/b^2)^3+297:=by
  have e:=congrArg (Int.cast:ℤ→ℚ) he;push_cast at e
  field_simp
  linear_combination e
 obtain ⟨p,q,hpq,hp,hq⟩:=first a b c hb.ne' hc he ha₂ ha₃ hcc
 obtain ⟨x,y,hx,hy⟩:=secant _ _ p q he' hm hpq hp hq
 obtain ⟨r,t,w,_,hr,_,⟨z,hz⟩,hw,hs⟩:=to_other hy
 have hN:NN a b c*(t^3*r^3)=w*(r^3+88*t^6)*DD a b:=by
  have h₁:=slope_clear (a:ℚ) b c (by positivity) hm
  change sec ((a:ℚ)/b^2) ((c:ℚ)/b^3)=cr x y at hx
  rw [hx] at h₁
  have h₂:NN (a:ℚ) b c*(t^3*(r:ℚ)^3)=w*(r^3+88*(t:ℚ)^6)*DD (a:ℚ) b:=by
   rw [←h₁,mul_right_comm,hs]
  unfold NN DD M at h₂ ⊢
  exact_mod_cast h₂
 have hNk:NN (a:K) b c*((t:K)^3*r^3)=w*((r:K)^3+88*t^6)*DD (a:K) b:=by
  have h':=congrArg (Int.cast:ℤ→K) hN
  unfold NN DD M at h' ⊢
  push_cast at h'
  exact h'
 have hz':=congrArg (Int.cast:ℤ→K) hz
 have hw':=congrArg (Int.cast:ℤ→K) hw
 push_cast at hz' hw'
 have hh:=mod_lift _ _ _ _ _ _ _ hb' hu' (nz_coprime hr) hz' hw' hNk
 have hh':=ht.resolve_right (not_not.mpr hh)
 rw [pw_eq,show (a:K)/b^2-57=((a:K)-57*b^2)/b^2 by field_simp,
  div_pow,←pow_mul,show (b:K)^(2*114)=1 from ZMod.pow_card_sub_one_eq_one hb',div_one] at hh'
 exact hj hh'
def X' {R:Type} [CommRing R] (x u z:R):R:=
 6*u^2-45*u*x-18*u*z-18*x^2-126*x*z-75*z^2
def Y' {R:Type} [CommRing R] (x u z:R):R:=
 630*u^2*x+414*u^2*z+783*u*x^2+2349*u*x*z+1206*u*z^2+
 459*x^3+810*x^2*z+675*x*z^2+225*z^3
lemma charts (x u z:ℤ) (hf:F x u z=0) (hu:u≠0):
  ∃ a b c:ℤ,0<b∧IsCoprime a b∧IsCoprime c b∧c^2=a^3+297*b^6∧
   a*u^2=X x u z*b^2∧c*u^3=Y x u z*b^3∧
   a*(3*x+2*z)^2=X' x u z*b^2∧c*(3*x+2*z)^3=Y' x u z*b^3:=by
 have he:Y x u z ^2=X x u z ^3+297*u^6:=by
  unfold Y X;unfold F at hf
  linear_combination -27*u*(8*u^2+9*u*x+12*u*z+9*z^2)*hf
 have hX:X x u z*(3*x+2*z)^2=X' x u z*u^2:=by
  unfold X X';unfold F at hf
  linear_combination 3*(-u+9*x+6*z)*hf
 have hY:Y x u z*(3*x+2*z)^3=Y' x u z*u^3:=by
  unfold Y X Y';unfold F at hf
  linear_combination 9*(-35*u^2*x-23*u^2*z+9*u*x^2+9*u*x*z+
   2*u*z^2+27*x^2*z+36*x*z^2+12*z^3)*hf
 have hu':(u:ℚ)≠0:=by exact_mod_cast hu
 have he':(((Y x u z:ℤ):ℚ)/u^3)^2=(((X x u z:ℤ):ℚ)/u^2)^3+((297:ℤ):ℚ):=by
  field_simp
  have e:=congrArg (Int.cast:ℤ→ℚ) he;push_cast at e
  linear_combination e
 obtain ⟨a,b,c,hb,ha,hc,huv,hvv,hec⟩:=clearRat _ _ (297:ℤ) he'
 have hb':(b:ℚ)≠0:=by positivity
 have hAu:a*u^2=X x u z*b^2:=by
  have:=(div_eq_div_iff (pow_ne_zero _ hu') (pow_ne_zero _ hb')).mp huv
  exact_mod_cast this.symm
 have hCu:c*u^3=Y x u z*b^3:=by
  have:=(div_eq_div_iff (pow_ne_zero _ hu') (pow_ne_zero _ hb')).mp hvv
  exact_mod_cast this.symm
 refine ⟨a,b,c,hb,ha,hc,hec,hAu,hCu,?_,?_⟩
 ·apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  linear_combination (3*x+2*z)^2*hAu+b^2*hX
 ·apply mul_right_cancel₀ (pow_ne_zero 3 hu)
  linear_combination (3*x+2*z)^3*hCu+b^3*hY
lemma pass_chart (x u z a b c:K) (hb:b≠0)
  (hD:D x u z=1) (hX:a*u^2=X x u z*b^2) (hY:c*u^3=Y x u z*b^3)
  (hX':a*(3*x+2*z)^2=X' x u z*b^2) (hY':c*(3*x+2*z)^3=Y' x u z*b^3)
  (hF:F x u z=0):passes (a/b^2) (c/b^3):=by
 rcases eq_or_ne u 0 with hu|hu
 ·subst u
  have hz:z=0:=by
   have hh:9*z^2*b^2=0:=by simpa [X,eq_comm] using hX
   by_contra hn
   exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hn)) (pow_ne_zero _ hb) hh
  subst z
  have hx:x≠0:=by intro hx;subst x;simp [D] at hD
  have h₁:a/b^2=-2:=by
   apply (div_eq_iff (pow_ne_zero _ hb)).mpr
   apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (show (3:K)≠0 by decide) hx))
   dsimp [X'] at hX'
   linear_combination hX'
  have h₂:c/b^3=17:=by
   apply (div_eq_iff (pow_ne_zero _ hb)).mpr
   apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero (show (3:K)≠0 by decide) hx))
   dsimp [Y'] at hY'
   linear_combination hY'
  rw [h₁,h₂];exact passExc
 have h₁:a/b^2=X (x/u) 1 (z/u):=by
  dsimp [X] at hX ⊢
  field_simp;linear_combination hX
 have h₂:c/b^3=Y (x/u) 1 (z/u):=by
  dsimp [Y,X] at hY ⊢
  field_simp;linear_combination hY
 have h₃:F (x/u) 1 (z/u)=0:=by
  dsimp [F] at hF ⊢
  field_simp;linear_combination hF
 have h₄:D (x/u) 1 (z/u)=1/u^3:=by
  dsimp [D] at hD ⊢
  field_simp;linear_combination hD
 rw [h₁,h₂]
 apply table _ _ h₃
 rw [h₄,div_pow,one_pow,←pow_mul,show u^(3*76)=1 from ZMod.pow_card_sub_one_eq_one hu,div_one]
lemma three_chart (x u z:ℤ) (hx:x%3=2) (hu:u%3=2) (hz:z%3=1):
  X x u z % 9=3∧27∣Y x u z - 9*u^3:=by
 obtain ⟨i,hi⟩:∃ i:ℤ,x=2+3*i:=⟨x/3,by omega⟩
 obtain ⟨j,hj⟩:∃ j:ℤ,u=2+3*j:=⟨u/3,by omega⟩
 obtain ⟨k,hk⟩:∃ k:ℤ,z=1+3*k:=⟨z/3,by omega⟩
 subst x u z
 dsimp [Y,X]
 ring_nf
 constructor <;> omega
lemma two_chart (x u z:ℤ) (hf:F x u z=0)
  (hx:x%2=1) (hu:u%2=0) (hz:z%2=0):
  X' x u z % 4=2∧4∣Y' x u z - (3*x+2*z)^3:=by
 obtain ⟨i,hi⟩:∃ i:ℤ,x=1+2*i:=⟨x/2,by omega⟩
 obtain ⟨j,hj⟩:∃ j:ℤ,u=2*j:=⟨u/2,by omega⟩
 obtain ⟨k,hk⟩:∃ k:ℤ,z=2*k:=⟨z/2,by omega⟩
 subst x u z
 dsimp [F] at hf
 dsimp [X',Y']
 ring_nf at hf ⊢
 constructor <;> omega
lemma scaled_integers {a b d t:ℤ} (ha:IsCoprime a b) (h:a*d^2=t*b^2):
  b∣d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=2) (by decide)).mp
 apply ha.symm.pow_left.dvd_of_dvd_mul_left
 rw [h];exact dvd_mul_left _ _
lemma cube_mod {c b y u h n:ℤ} (h1:c*u^3=y*b^3)
  (ho:IsCoprime n u) (hy:n∣y-h*u^3):
  n∣c-h*b^3:=by
 apply (show IsCoprime n (u^3) from ho.pow_right).dvd_of_dvd_mul_right
 rw [show (c-h*b^3)*u^3=(y-h*u^3)*b^3 by linear_combination h1]
 exact dvd_mul_of_dvd_left hy _
lemma mod_p_sq (b:ℤ) (h:¬3∣b):3∣b^2-1:=by
 have he:3∣b-1∨3∣b+1:=by omega
 rw [show b^2-1=(b-1)*(b+1) by ring]
 exact he.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
lemma residue3 (x u z a b c:ℤ) (ha:IsCoprime a b)
  (hx:x%3=2) (hu:u%3=2) (hz:z%3=1)
  (hX:a*u^2=X x u z*b^2) (hY:c*u^3=Y x u z*b^3):
  a%9=3∧27∣c-9*b^3:=by
 have hc:IsCoprime 3 u:=⟨(u+1)/3,-1,by omega⟩
 have ho:IsCoprime 9 (u^2):=by
  rw [show (9:ℤ)=3^2 by decide];exact hc.pow
 obtain ⟨h₁,h₂⟩:=three_chart x u z hx hu hz
 refine ⟨?_,cube_mod hY (by rw [show (27:ℤ)=3^3 by decide];exact hc.pow_left) h₂⟩
 have hb:¬3∣b:=fun h => (show ¬3∣u by omega) (h.trans (scaled_integers ha hX))
 obtain ⟨s,hs⟩:=mod_p_sq u (by omega)
 obtain ⟨t,ht⟩:=mod_p_sq b hb
 obtain ⟨v,hv⟩:(9:ℤ)∣X x u z-3:=by omega
 have hd:9∣a-3:=by
  apply ho.dvd_of_dvd_mul_right
  refine ⟨v*b^2+t-s,?_⟩
  linear_combination hX+b^2*hv+3*ht-3*hs
 omega
lemma residue2 (x u z a b c:ℤ) (ha:IsCoprime a b)
  (hf:F x u z=0) (hx:x%2=1) (hu:u%2=0) (hz:z%2=0)
  (hX:a*(3*x+2*z)^2=X' x u z*b^2) (hY:c*(3*x+2*z)^3=Y' x u z*b^3):
  a%4=2∧4∣c-9*b^3∧(34*a+123*b^2)%8=7:=by
 let d:=3*x+2*z
 have hd:d%2=1:=by dsimp [d];omega
 have hb:¬2∣b:=fun h => (show ¬2∣d by omega) (h.trans (scaled_integers ha hX))
 have hc:IsCoprime 2 d:=⟨(d+1)/2,-1,by omega⟩
 have ho:IsCoprime 4 (d^2):=by
  rw [show (4:ℤ)=2^2 by decide];exact hc.pow
 obtain ⟨h₁,h₂⟩:=two_chart x u z hf hx hu hz
 have h₃:4∣c-1*b^3:=by
  exact cube_mod hY (by rw [show (4:ℤ)=2^2 by decide];exact hc.pow_left) (by simpa using h₂)
 have he:∀ n:ℤ,¬ 2∣n→8∣n^2-1:=by
  intro n hn
  obtain ⟨k,hk⟩:∃ k:ℤ,n=2*k+1:=⟨n/2,by omega⟩
  have hh:2∣k*(k+1):=by
   rcases (show 2∣k∨2∣k+1 by omega) with h|h
   ·exact dvd_mul_of_dvd_left h _
   exact dvd_mul_of_dvd_right h _
  obtain ⟨l,hl⟩:=hh
  subst n
  exact ⟨l,by linear_combination 4*hl⟩
 obtain ⟨s,hs⟩:=he d (by omega)
 obtain ⟨t,ht⟩:=he b hb
 obtain ⟨v,hv⟩:(4:ℤ)∣X' x u z-2:=by omega
 have h₄:4∣a-2:=by
  apply ho.dvd_of_dvd_mul_right
  refine ⟨v*b^2+4*t-4*s,?_⟩
  change a*d^2=_ at hX
  linear_combination hX+b^2*hv+2*ht-2*hs
 omega
theorem obstruction (x u z:ℤ)
  (hf:F x u z=0) (hd:D x u z=1)
  (hx:x%2=1) (hu:u%2=0) (hz:z%2=0)
  (hx':x%3=2) (hu':u%3=2) (hz':z%3=1):False:=by
 obtain ⟨a,b,c,hb,ha,hc,he,hX,hY,hX',hY'⟩:=charts x u z hf (by omega)
 obtain ⟨ha₂,hc₂,h8⟩:=residue2 x u z a b c ha hf hx hu hz hX' hY'
 obtain ⟨ha₃,hc₃⟩:=residue3 x u z a b c ha hx' hu' hz' hX hY
 have hc':108∣c-9*b^3:=by omega
 apply point_obstruction hb ha hc he ha₂ ha₃ hc' h8
 intro hk
 apply pass_chart (x:K) u z a b c hk
 ·have h:=congrArg (Int.cast:ℤ→K) hd;simpa [D] using h
 ·have h:=congrArg (Int.cast:ℤ→K) hX;simpa [X] using h
 ·have h:=congrArg (Int.cast:ℤ→K) hY;simpa [X,Y] using h
 ·have h:=congrArg (Int.cast:ℤ→K) hX';simpa [X'] using h
 ·have h:=congrArg (Int.cast:ℤ→K) hY';simpa [Y'] using h
 ·have h:=congrArg (Int.cast:ℤ→K) hf;simpa [F] using h
end Sieve229
namespace Tri229
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma unit_classes:∀ x y z:ZMod 9,
  ¬ (X3 x y z=5∧Y3 x y z=0∧Z3 x y z=0)∧
  ¬ (Y3 x y z+Z3 x y z=5∧Y3 x y z+2*Z3 x y z=0∧X3 x y z+Y3 x y z+2*Z3 x y z=0)∧
  (Z3 x y z=5→X3 x y z+Z3 x y z=0→Y3 x y z+Z3 x y z=0→
   3*x=6∧3*y=3∧3*z=3):=by
 decide +kernel
lemma parity:∀ x y z:ZMod 2,Z3 x y z-X3 x y z=1→Y3 x y z+Z3 x y z=0→
  x=1∧y=0∧z=0:=by decide
lemma castnine (v:E):
  ¬ (((cube v).x:ZMod 9)=5∧((cube v).y:ZMod 9)=0∧((cube v).z:ZMod 9)=0)∧
  ¬ (((cube v).y:ZMod 9)+(cube v).z=5∧((cube v).y:ZMod 9)+2*(cube v).z=0∧
   ((cube v).x:ZMod 9)+(cube v).y+2*(cube v).z=0)∧
  (((cube v).z:ZMod 9)=5→((cube v).x:ZMod 9)+(cube v).z=0→
   ((cube v).y:ZMod 9)+(cube v).z=0→
   3*(v.x:ZMod 9)=6∧3*(v.y:ZMod 9)=3∧3*(v.z:ZMod 9)=3):=by
 rw [cube_coords]
 simpa [X3,Y3,Z3] using unit_classes v.x v.y v.z
lemma casttwo (v:E) (hd:(cube v).z-(cube v).x=1) (hf:(cube v).y+(cube v).z=0):
  v.x%2=1∧v.y%2=0∧v.z%2=0:=by
 have h:(v.x:ZMod 2)=1∧(v.y:ZMod 2)=0∧(v.z:ZMod 2)=0:=by
  apply parity
  ·have h:=congrArg (Int.cast:ℤ→ZMod 2) hd
   rw [cube_coords] at h;simpa [X3,Z3] using h
  ·have h:=congrArg (Int.cast:ℤ→ZMod 2) hf
   rw [cube_coords] at h;simpa [Y3,Z3] using h
 obtain ⟨h₁,h₂,h₃⟩:=h
 have x:=(ZMod.intCast_zmod_eq_zero_iff_dvd (v.x-1) 2).mp (by simp [h₁])
 have y:=(ZMod.intCast_zmod_eq_zero_iff_dvd v.y 2).mp h₂
 have z:=(ZMod.intCast_zmod_eq_zero_iff_dvd v.z 2).mp h₃
 omega
lemma incompatible {j:ℕ} (hj:j%9=4) (v w:E)
  (hw:w=e∨w=t∨w=mul t t) (h:mul (cube v) w=beta j):False:=by
 have hj':(j:ZMod 9)=4:=by
  apply (ZMod.val_injective 9)
  rw [ZMod.val_natCast,hj];rfl
 have hn:=castnine v
 rcases hw with rfl|rfl|rfl
 ·rw [mul_e] at h
  apply hn.1
  rw [h];norm_num [beta,hj'];decide
 ·have hx:(cube v).z=(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.x h
  have hy:(cube v).x+(cube v).z=2*(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.y h
  have hz:(cube v).y+(cube v).z=0:=by simpa [mul,t,beta] using congrArg E.z h
  have hd:(cube v).z-(cube v).x=1:=by omega
  obtain ⟨hx₂,hy₂,hz₂⟩:=casttwo v hd hz
  obtain ⟨h₁,h₂,h₃⟩:=hn.2.2 (by rw [hx];norm_num [hj'])
   (by rw [←Int.cast_add,hy];norm_num [hj'];decide)
   (by rw [←Int.cast_add,hz,Int.cast_zero])
  have h₁':=(ZMod.intCast_zmod_eq_zero_iff_dvd (3*v.x-6) 9).mp (by push_cast;rw [h₁,sub_self])
  have h₂':=(ZMod.intCast_zmod_eq_zero_iff_dvd (3*v.y-3) 9).mp (by push_cast;rw [h₂,sub_self])
  have h₃':=(ZMod.intCast_zmod_eq_zero_iff_dvd (3*v.z-3) 9).mp (by push_cast;rw [h₃,sub_self])
  apply Sieve229.obstruction v.x (v.y+v.z) v.z
  ·rw [cube_coords] at hz
   dsimp [Y3,Z3] at hz
   dsimp [Sieve229.F];linear_combination hz
  ·rw [cube_coords] at hd
   simpa [X3,Z3,Sieve229.D] using hd
  all_goals omega
 ·have hx:(cube v).y+(cube v).z=(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.x h
  have hy:(cube v).y+2*(cube v).z=2*(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.y h
  have hz:(cube v).x+(cube v).y+2*(cube v).z=0:=by simpa [mul,t,beta] using congrArg E.z h
  apply hn.2.1
  refine ⟨?_,?_,?_⟩
  ·rw [←Int.cast_add,hx];norm_num [hj']
  ·have he:=congrArg (Int.cast:ℤ→ZMod 9) hy
   norm_num [hj'] at he
   simpa only [show (9:ZMod 9)=0 by decide] using he
  ·exact_mod_cast congrArg (Int.cast:ℤ→ZMod 9) hz
theorem no_cube (j k:ℕ) (h:7*j^3+12*j^2+8*j+2=k^3) (hj:j%9=4):False:=by
 have hk:0 < k:=by
  by_contra! hle
  have hk0:k=0:=by omega
  rw [hk0] at h
  norm_num at h
 obtain ⟨d,u,hn,hdu⟩:=extract j k (by exact_mod_cast hk) (by exact_mod_cast h)
 obtain ⟨v,w,hw,hvw⟩:=absorb_unit u hn
 apply incompatible hj (mul d v) w hw
 rw [mul_cube,hdu,assoc,assoc,hvw,mul_e]
end Tri229
namespace Tri229
set_option maxHeartbeats 1500000 in
lemma mod9:∀ x y z:ZMod 9,
  ¬ ((X3 x y z=4∧Y3 x y z=7∧Z3 x y z=0)∨
    (Z3 x y z=4∧X3 x y z+Z3 x y z=7∧Y3 x y z+Z3 x y z=0)):=by
 decide
set_option maxHeartbeats 1500000 in
lemma mod7:∀ x y z:ZMod 7,
  ¬ (Y3 x y z=1∧X3 x y z+Y3 x y z+2*Z3 x y z=0):=by
 decide
lemma cast9 (v:E):
  (((cube v).x:ZMod 9)=4∧((cube v).y:ZMod 9)=7∧((cube v).z:ZMod 9)=0)∨
  (((cube v).z:ZMod 9)=4∧((cube v).x:ZMod 9)+(cube v).z=7∧
    ((cube v).y:ZMod 9)+(cube v).z=0)→False:=by
 rw [cube_coords]
 simpa [X3,Y3,Z3] using mod9 v.x v.y v.z
lemma cast7 (v:E):
  (((cube v).y:ZMod 7)=1∧((cube v).x:ZMod 7)+(cube v).y+2*(cube v).z=0)→
   False:=by
 rw [cube_coords]
 simpa [X3,Y3,Z3] using mod7 v.x v.y v.z
lemma incompatibleThree {j:ℕ} (hj:j%9=3) (v w:E)
  (hw:w=e∨w=t∨w=mul t t) (h:mul (cube v) w=beta j):False:=by
 have hj':(j:ZMod 9)=3:=by
  apply (ZMod.val_injective 9)
  rw [ZMod.val_natCast,hj];rfl
 rcases hw with rfl|rfl|rfl
 ·rw [mul_e] at h
  apply cast9 v
  left
  rw [h]
  norm_num [beta,hj']
 ·have hx:(cube v).z=(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.x h
  have hy:(cube v).x+(cube v).z=2*(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.y h
  have hz:(cube v).y+(cube v).z=0:=by simpa [mul,t,beta] using congrArg E.z h
  apply cast9 v
  right
  rw [←Int.cast_add,←Int.cast_add,hz,hy,hx]
  norm_num [hj']
 have hx:(cube v).y+(cube v).z=(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.x h
 have hy:(cube v).y+2*(cube v).z=2*(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.y h
 have hz:(cube v).x+(cube v).y+2*(cube v).z=0:=by simpa [mul,t,beta] using congrArg E.z h
 apply cast7 v
 constructor
 ·rw [show (cube v).y=1 by omega,Int.cast_one]
 ·exact_mod_cast congrArg (Int.cast:ℤ→ZMod 7) hz
theorem no_cube_three (j k:ℕ) (h:7*j^3+12*j^2+8*j+2=k^3) (hj:j%9=3):False:=by
 have hk:0 < k:=by
  by_contra! hle
  have hk0:k=0:=by omega
  rw [hk0] at h
  norm_num at h
 obtain ⟨d,u,hn,hdu⟩:=extract j k (by exact_mod_cast hk) (by exact_mod_cast h)
 obtain ⟨v,w,hw,hvw⟩:=absorb_unit u hn
 apply incompatibleThree hj (mul d v) w hw
 rw [mul_cube,hdu,assoc,assoc,hvw,mul_e]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma extract_zero (j k:ℕ) (h:7*j^3+12*j^2+8*j+2=k^3) (hj:j%9=8):
  ∃ v:E,(cube v).x=j∧(cube v).y=-(j:ℤ)-1∧(cube v).z=(j:ℤ)+1:=by
 have hk:0 < k:=by
  by_contra! hle
  have hk0:k=0:=by omega
  rw [hk0] at h
  norm_num at h
 obtain ⟨d,u,hn,hdu⟩:=extract j k (by exact_mod_cast hk) (by exact_mod_cast h)
 obtain ⟨v,w,hw,hvw⟩:=absorb_unit u hn
 let q:=mul d v
 have eq:mul (cube q) w=beta j:=by
  dsimp [q]
  rw [mul_cube,hdu,assoc,assoc,hvw,mul_e]
 have hj':(j:ZMod 9)=8:=by
  apply ZMod.val_injective
  rw [ZMod.val_natCast,hj];rfl
 have tab:∀ x y z:ZMod 9,
   ¬ (X3 x y z=0∧Y3 x y z=8∧Z3 x y z=0)∧
   ¬ (Y3 x y z+Z3 x y z=0∧Y3 x y z+2*Z3 x y z=8∧
    X3 x y z+Y3 x y z+2*Z3 x y z=0):=by decide +kernel
 rcases hw with rfl|rfl|rfl
 ·rw [mul_e,cube_coords] at eq
  have hq:=congrArg (fun v:E => ((v.x:ZMod 9),(v.y:ZMod 9),(v.z:ZMod 9))) eq
  simp [beta,hj',X3,Y3,Z3] at hq
  apply False.elim
  apply (tab q.x q.y q.z).1
  simpa [X3,Y3,Z3,show (8+1:ZMod 9)=0 by decide,show (2*8+1:ZMod 9)=8 by decide] using hq
 ·refine ⟨q,?_⟩
  have hx:(cube q).z=(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.x eq
  have hy:(cube q).x+(cube q).z=2*(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.y eq
  have hz:(cube q).y+(cube q).z=0:=by simpa [mul,t,beta] using congrArg E.z eq
  omega
 ·have hx:(cube q).y+(cube q).z=(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.x eq
  have hy:(cube q).y+2*(cube q).z=2*(j:ℤ)+1:=by simpa [mul,t,beta] using congrArg E.y eq
  have hz:(cube q).x+(cube q).y+2*(cube q).z=0:=by simpa [mul,t,beta] using congrArg E.z eq
  have t':¬ (((cube q).y:ZMod 9)+(cube q).z=0∧((cube q).y:ZMod 9)+2*(cube q).z=8∧
    ((cube q).x:ZMod 9)+(cube q).y+2*(cube q).z=0):=by
   rw [cube_coords]
   simpa [X3,Y3,Z3] using (tab q.x q.y q.z).2
  apply False.elim
  apply t'
  rw [←Int.cast_add,hx,←Int.cast_ofNat (n:=2),←Int.cast_mul,←Int.cast_add,hy,
←Int.cast_add,←Int.cast_add,hz]
  norm_num [hj']
  decide
-- 模 9 分类来自 @loopstudioapp 的 R1.H2.R1。
lemma c9 (j k:ℕ) (h:7*j^3+12*j^2+8*j+2=k^3):j % 9=3∨j % 9=4∨j % 9=8:=by
 have h':7*(j:ZMod 9)^3+12*(j:ZMod 9)^2+8*(j:ZMod 9)+2=(k:ZMod 9)^3:=by
  exact_mod_cast congrArg (Nat.cast:ℕ→ZMod 9) h
 have key:∀ a b:ZMod 9,7*a^3+12*a^2+8*a+2=b^3→ a.val=3∨a.val=4∨a.val=8:=by decide
 have:=key _ _ h'
 simpa only [ZMod.val_natCast] using this
end Tri229
-- 贪心序列的归纳改编自 @Mapika 的 R1。
namespace GreedyCube
open OMA.S_oeis_a245621
private def evenValue (j:ℕ):ℕ:=7*j^3+12*j^2+8*j+2
theorem increasing {i j:ℕ} (h:i<j):evenValue i < evenValue j:=by
 obtain ⟨d,rfl⟩:∃ d,j=i+1+d:=⟨j-(i+1),by omega⟩
 unfold evenValue
 ring_nf
 omega
theorem length_history (n:ℕ):(history n).length=n:=by
 induction n with
 | zero => rfl
 | succ n ih => simp [history,ih]
theorem least {l:List ℕ} {v:ℕ} (hu:v∉l)
  (hv:∃ k,l.sum+v=(l.length+1)*k^3)
  (hm:∀ w k:ℕ,w∉l→ l.sum+w=(l.length+1)*k^3→ v≤ w):
  nextTerm l=v:=by
 let S:Set ℕ:={w | w∉l∧∃ k:ℕ,l.sum+w=(l.length+1)*k^3}
 have mem:v∈S:=⟨hu,hv⟩
 have hmemb:=Nat.sInf_mem (s:=S) ⟨v,mem⟩
 obtain ⟨hw,k,hk⟩:=hmemb
 exact le_antisymm (Nat.sInf_le mem) (hm _ _ hw hk)
theorem too_small {k r:ℕ} (h:k<r):(2*r+2)*k^3<(2*r+1)*r^3:=by
 obtain ⟨d,rfl⟩:∃ d,r=k+1+d:=⟨r-(k+1),by omega⟩
 ring_nf
 omega
theorem pair_steps (r:ℕ) (l:List ℕ) (hl:l.length=2*r+1)
  (hs:l.sum=(2*r+1)*r^3) (hlast:r^3∈l)
  (hm:∀ v∈l,(∃ j≤ r,v=j^3)∨(∃ j<r,v=evenValue j))
  (nc:∀ j k:ℕ,evenValue j≠k^3):
  nextTerm l=evenValue r∧nextTerm (evenValue r::l)=(r+1)^3:=by
 have used:evenValue r∉l:=by
  intro hv
  rcases hm _ hv with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
  ·exact (nc _ _) he
  ·have:=increasing hj;omega
 have sumEven:l.sum+evenValue r=(2*r+2)*(r+1)^3:=by rw [hs];unfold evenValue;ring
 have ev:nextTerm l=evenValue r:=by
  apply least used ⟨r+1,by simpa [hl] using sumEven⟩
  intro w k hw he
  rw [hl] at he
  change l.sum+w=(2*r+2)*k^3 at he
  by_cases hk:r<k
  ·have hle:=Nat.mul_le_mul_left (2*r+2) (Nat.pow_le_pow_left (show r+1≤ k from hk) 3)
   omega
  ·by_cases heq:k=r
   ·subst k
    have hprod:(2*r+2)*r^3=(2*r+1)*r^3+r^3:=by ring
    have:w=r^3:=by omega
    exact False.elim (hw (this▸hlast))
   ·have hless:=too_small (k:=k) (r:=r) (by omega)
    omega
 refine ⟨ev,?_⟩
 have newCube:(r+1)^3∉evenValue r::l:=by
  intro h
  rcases List.mem_cons.mp h with h | h
  ·exact nc _ _ h.symm
  rcases hm _ h with ⟨j,hj,he⟩ | ⟨j,_,he⟩
  ·have:=Nat.pow_lt_pow_left (show j<r+1 by omega) (by decide:(3:ℕ)≠0)
   omega
  ·exact nc _ _ he.symm
 have sumNext:(evenValue r::l).sum=(2*r+2)*(r+1)^3:=by
  simpa [List.sum_cons,Nat.add_comm] using sumEven
 have lenNext:(evenValue r::l).length=2*r+2:=by simp [hl]
 apply least newCube ⟨r+1,by rw [sumNext,lenNext];ring⟩
 intro w k _ he
 rw [lenNext,sumNext] at he
 by_cases hk:r<k
 ·have hle:=Nat.mul_le_mul_left (2*r+2+1) (Nat.pow_le_pow_left (show r+1≤ k from hk) 3)
  have eq:(2*r+2+1)*(r+1)^3=(2*r+2)*(r+1)^3+(r+1)^3:=by ring
  omega
 ·have hle:=Nat.mul_le_mul_left (2*r+2+1) (Nat.pow_le_pow_left (show k≤ r by omega) 3)
  have hlt:(2*r+2+1)*r^3 < (2*r+2)*(r+1)^3:=by ring_nf;omega
  omega
theorem history_pairs (nc:∀ j k:ℕ,evenValue j≠k^3) (r:ℕ):
  (history (2*r+1)).sum=(2*r+1)*r^3∧
  a (2*r+1)=r^3∧r^3∈history (2*r+1)∧
  (∀ v∈history (2*r+1),(∃ j≤ r,v=j^3)∨(∃ j<r,v=evenValue j)):=by
 induction r with
 | zero =>
  have hz:nextTerm []=0:=least (by simp) ⟨0,by decide⟩ (by intros;omega)
  simp [history,a,hz]
 | succ r ih =>
  obtain ⟨hs,_,hm,hc⟩:=ih
  have ⟨h1,h2⟩:=pair_steps r _ (length_history _) hs hm hc nc
  have hhist:history (2*(r+1)+1)=(r+1)^3::evenValue r::history (2*r+1):=by
   rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega,history,history,h1,h2]
  refine ⟨?_,?_,?_,?_⟩
  ·rw [hhist,List.sum_cons,List.sum_cons,hs]
   unfold evenValue
   ring
  ·change (history (2*(r+1)+1)).headD 0=(r+1)^3
   rw [hhist];rfl
  ·rw [hhist];exact List.mem_cons_self
  ·intro v hv
   rw [hhist] at hv
   rcases List.mem_cons.mp hv with he | hv
   ·exact Or.inl ⟨r+1,by omega,he⟩
   rcases List.mem_cons.mp hv with he | hv
   ·exact Or.inr ⟨r,by omega,he⟩
   rcases hc _ hv with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
   ·exact Or.inl ⟨j,by omega,he⟩
   ·exact Or.inr ⟨j,by omega,he⟩
theorem even_formula (nc:∀ j k:ℕ,evenValue j≠k^3) (r:ℕ):
  a (2*(r+1))=evenValue r:=by
 obtain ⟨hs,_,hm,hc⟩:=history_pairs nc r
 have h:=(pair_steps r _ (length_history _) hs hm hc nc).1
 change (history (2*(r+1))).headD 0=evenValue r
 rw [show 2*(r+1)=(2*r+1)+1 by omega,history]
 exact h
end GreedyCube
namespace GreedyCube
open OMA.S_oeis_a245621
theorem all_of_last (last:∀ j k:ℕ,7*j^3+12*j^2+8*j+2=k^3→ j%9=8→False):
  type_of% @OMA.S_oeis_a245621.main:=by
 have hn:∀ j k:ℕ,evenValue j≠k^3:=by
  intro j k eq
  rcases Tri229.c9 j k eq with h|h|h
  ·exact Tri229.no_cube_three j k eq h
  ·exact Tri229.no_cube j k eq h
  ·exact last j k eq h
 have odd (j:ℕ):=(history_pairs hn j).2.1
 have even (j:ℕ):=even_formula hn j
 refine ⟨odd,?_,?_⟩
 ·intro j hj
  obtain ⟨r,rfl⟩:∃ r,j=r+1:=⟨j-1,by omega⟩
  rw [even]
  unfold evenValue
  push_cast
  ring
 ·intro n hn'
  have halves:(∃ j,n=2*(j+4)+1)∨(∃ j,n=2*((j+4)+1)):=by
   by_cases h:n%2=1
   ·exact Or.inl ⟨n/2-4,by omega⟩
   ·exact Or.inr ⟨n/2-5,by omega⟩
  rcases halves with ⟨j,rfl⟩ | ⟨j,rfl⟩
  ·rw [odd]
   rw [show (2*(j+4)+1)-2=2*(j+3)+1 by omega,odd]
   rw [show (2*(j+4)+1)-4=2*(j+2)+1 by omega,odd]
   rw [show (2*(j+4)+1)-6=2*(j+1)+1 by omega,odd]
   rw [show (2*(j+4)+1)-8=2*j+1 by omega,odd]
   push_cast
   ring
  ·rw [even]
   rw [show (2*((j+4)+1))-2=2*((j+3)+1) by omega,even]
   rw [show (2*((j+4)+1))-4=2*((j+2)+1) by omega,even]
   rw [show (2*((j+4)+1))-6=2*((j+1)+1) by omega,even]
   rw [show (2*((j+4)+1))-8=2*(j+1) by omega,even]
   unfold evenValue
   push_cast
   ring
end GreedyCube

-- 余下只需排除 9 ∣ n 时 7n³−9n²+5n−1 为立方。
namespace C3D
open WithZero
variable {F:Type} [Field F]
namespace Lc
abbrev Pl (F:Type) [Field F]:=Valuation F ℤᵐ⁰
def At (v:Pl F) (x:F) (n:ℤ):Prop:=v x=exp (-n)
def Hi (v:Pl F) (x:F) (n:ℤ):Prop:=v x≤ exp (-n)
def Cl (v:Pl F) (x y:F) (n:ℤ):Prop:=Hi v (x-y) n
variable {v:Pl F} {x y z:F} {i j k:ℤ}
lemma exactOrZero (v:Pl F) (hx:x≠0):∃ i,At v x i:=
 ⟨-log (v x),by simp [At,hx]⟩
lemma At.nz (h:At v x i):x≠0:=by
 intro e;subst x;unfold At at h;rw [map_zero] at h;exact exp_ne_zero h.symm
lemma At.ge (h:At v x i):Hi v x i:=le_of_eq h
lemma At.eq (h:At v x i) (h':At v x j):i=j:=by
 simpa using Eq.trans (show v x=_ from h).symm h'
lemma At.mul (h:At v x i) (g:At v y j):At v (x*y) (i+j):=by
 unfold At at *;rw [map_mul,h,g,neg_add,exp_add]
lemma At.div (h:At v x i) (g:At v y j):At v (x/y) (i-j):=by
 unfold At at *;rw [map_div₀,h,g,←exp_sub];congr 1;ring
lemma At.pow (h:At v x i) (n:ℕ):At v (x^n) (n*i):=by
 unfold At at *;rw [map_pow,h,←exp_nsmul,nsmul_eq_mul,mul_neg]
lemma At.neg (h:At v x i):At v (-x) i:=by simpa [At] using h
lemma At.one (v:Pl F):At v 1 0:=by simp [At]
lemma At.change (h:At v x i) (e:i=j):At v x j:=e▸h
lemma At.bound (h:At v x i) (g:Hi v x j):j≤ i:=by
 unfold Hi at g;unfold At at h;rw [h,exp_le_exp] at g;omega
lemma Hi.zero (v:Pl F) (i:ℤ):Hi v 0 i:=by simp [Hi]
lemma Hi.nat (v:Pl F) (m:ℕ):Hi v (m:F) 0:=by
 induction m with
 | zero => simp [Hi]
 | succ n ih =>
  rw [Nat.cast_succ]
  exact (v.map_add _ _).trans (max_le ih (At.one v).ge)
lemma Hi.int (v:Pl F) (m:ℤ):Hi v (m:F) 0:=by
 cases m with
 | ofNat n => simpa using Hi.nat v n
 | negSucc n => rw [Int.cast_negSucc,Hi,v.map_neg];exact Hi.nat v (n+1)
lemma Hi.mono (h:Hi v x i) (e:j≤ i):Hi v x j:=
 le_trans h (exp_le_exp.mpr (neg_le_neg e))
lemma Hi.mul (h:Hi v x i) (g:Hi v y j):Hi v (x*y) (i+j):=by
 unfold Hi at *;rw [map_mul,neg_add,exp_add];exact mul_le_mul' h g
lemma Hi.div (h:Hi v x i) (g:At v y j):Hi v (x/y) (i-j):=by
 unfold Hi at h ⊢;unfold At at g
 rw [map_div₀,g,show -(i-j)=-i - -j by ring,exp_sub,div_eq_mul_inv,div_eq_mul_inv]
 exact mul_le_mul' h le_rfl
lemma Hi.pow (h:Hi v x i) (n:ℕ):Hi v (x^n) (n*i):=by
 unfold Hi at *;rw [map_pow,←mul_neg,←nsmul_eq_mul,exp_nsmul]
 exact pow_le_pow_left' h n
lemma Hi.add (h:Hi v x i) (g:Hi v y i):Hi v (x+y) i:=
 (v.map_add _ _).trans (max_le h g)
lemma Hi.neg (h:Hi v x i):Hi v (-x) i:=by simpa [Hi] using h
lemma Hi.sub (h:Hi v x i) (g:Hi v y i):Hi v (x-y) i:=by
 rw [sub_eq_add_neg];exact h.add g.neg
lemma At.add (h:At v x i) (g:Hi v y j) (e:i < j):At v (x+y) i:=by
 have lt:v y < v x:=lt_of_le_of_lt g (by unfold At at h;rw [h,exp_lt_exp];omega)
 unfold At;rw [v.map_add_eq_of_lt_left lt];exact h
lemma At.sub (h:At v x i) (g:Hi v y j) (e:i < j):At v (x-y) i:=by
 rw [sub_eq_add_neg];exact h.add g.neg e
lemma Cl.symm (h:Cl v x y i):Cl v y x i:=by
 unfold Cl at *;simpa only [neg_sub] using h.neg
lemma Cl.refl (v:Pl F) (x:F) (i:ℤ):Cl v x x i:=by
 rw [Cl,sub_self];exact Hi.zero _ _
lemma Cl.trans (h:Cl v x y i) (g:Cl v y z i):Cl v x z i:=by
 unfold Cl at *;simpa using h.add g
lemma Cl.mono (h:Cl v x y i) (e:j≤ i):Cl v x y j:=Hi.mono h e
lemma Cl.atVal (h:Cl v x y j) (g:At v y i) (e:i < j):At v x i:=by
 simpa using g.add (show Hi v (x-y) j from h) e
lemma Cl.right (h:Cl v x y i) (g:Hi v z j):Cl v (x*z) (y*z) (i+j):=by
 unfold Cl at *;rw [←sub_mul];exact h.mul g
lemma Cl.left (h:Cl v x y i) (g:Hi v z j):Cl v (z*x) (z*y) (j+i):=by
 unfold Cl at *;rw [←mul_sub];exact g.mul h
lemma Hi.of_mul (h:Hi v (x*y) i) (g:At v y j):Hi v x (i-j):=by
 simpa [g.nz] using h.div g
lemma At.of_mul (h:At v (x*y) i) (g:At v y j):At v x (i-j):=by
 simpa [g.nz] using h.div g
lemma Hi.of_pow {n:ℕ} (h:Hi v (x^n) i) (e:∀ t:ℤ,i≤ n*t→ j≤ t):Hi v x j:=by
 by_cases hx:x=0
 ·rw [hx];apply Hi.zero
 obtain ⟨k,hk⟩:=exactOrZero v hx
 exact hk.ge.mono (e _ ((hk.pow n).bound h))
def LC (v:Pl F) (x:F):Prop:=∃ (a:F) (n:ℤ),At v a n∧Cl v x (a^3) (3*n+1)
lemma LC.ord (h:LC v x) (hx:At v x i):3∣i:=by
 obtain ⟨a,n,hn,he⟩:=h
 exact ⟨n,hx.eq ((he.atVal (hn.pow 3) (by norm_num)).change (by norm_num))⟩
lemma LC.of_close (h:LC v y) (h':At v y i) (e:Cl v x y (i+1)):LC v x:=by
 obtain ⟨a,n,hn,he⟩:=h
 have:i=3*n:=h'.eq ((he.atVal (hn.pow 3) (by norm_num)).change (by norm_num))
 subst i;exact ⟨a,n,hn,e.trans he⟩
lemma LC.other (h:LC v x) (he:x*y=z^3) (hz:z≠0):LC v y:=by
 obtain ⟨a,n,hn,ha⟩:=h
 have hx:At v x (3*n):=(ha.atVal (hn.pow 3) (by norm_num)).change (by norm_num)
 obtain ⟨k,hk⟩:=exactOrZero v hz
 refine ⟨z/a,k-n,hk.div hn,?_⟩
 have e:y-(z/a)^3=(-(x-a^3))*y/(a^3):=by
  rw [div_pow,←he];field_simp [hn.nz];ring
 unfold Cl;rw [e]
 have hy:=(hk.pow 3)
 rw [←he,mul_comm] at hy
 unfold Cl at ha
 apply ((ha.neg.mul (hy.of_mul hx).ge).div (hn.pow 3)).mono
 norm_num;omega
lemma lcLeading (ha:At v x i) (he:Cl v x (y^3) (i+1)):LC v x:=by
 have h:=he.symm.atVal ha (by omega)
 obtain ⟨m,hm⟩:=exactOrZero v (show y≠0 from fun e => h.nz (by simp [e]))
 have e:i=3*m:=h.eq ((hm.pow 3).change (by norm_num))
 exact ⟨y,m,hm,by rwa [←e]⟩
lemma high_three (v:Pl F):Hi v (3:F) 0:=by simpa using Hi.nat v 3
lemma high_cube {S P:F} (hp:At v P k)
  (ht:Hi v (S^3-3*P*S) i) (hk:2*i≤3*k):
  Hi v (S^3) i∧Hi v (P*S) i:=by
 by_cases hs:S=0
 ·subst S;simp [Hi]
 obtain ⟨m,hm⟩:=exactOrZero v hs
 have h:i≤3*m:=by
  by_contra! h
  have hm':=(hm.pow 3).sub (((high_three v).mul hp.ge).mul hm.ge) (by norm_num;omega)
  have:=hm'.bound ht
  norm_num at this;omega
 exact ⟨(hm.pow 3).ge.mono (by norm_num;omega),(hp.mul hm).ge.mono (by omega)⟩
set_option maxHeartbeats 600000 in
lemma leading_aux {A B S P:F} (ha:At v A i) (hb:At v B j)
  (hp:At v P k) (prod:A*B=P^3) (hij:i≤ j)
  (h:Cl v (A+B) (S^3-3*P*S) (i+1)):LC v A:=by
 have hk:i+j=3*k:=by
  have e:=ha.mul hb
  rw [prod] at e
  exact e.eq ((hp.pow 3).change (by norm_num))
 have hab:=ha.ge.add (hb.ge.mono hij)
 have ht:Hi v (S^3-3*P*S) i:=by
  unfold Cl at h
  simpa using hab.sub (h.mono (show i≤ i+1 by omega))
 obtain ⟨hs,hps⟩:=high_cube hp ht (by omega)
 rcases hij.eq_or_lt with e|e
 ·subst j
  have hs2:Hi v (S^2) k:=by
   refine Hi.of_pow (n:=3) (i:=2*i) ?_ (by norm_num;omega)
   rw [←pow_mul,show 2*3=3*2 by decide,pow_mul]
   simpa using hs.pow 2
  have hc:=hs2.sub hp.ge
  have hf:Hi v ((A+P*S)^3-A*(S^2-P)^3) (3*i+1):=by
   have h₁:(A+P*S)^3-A*(S^2-P)^3 =
     (A+S^3)*A*((A+B)-(S^3-3*P*S)):=by linear_combination -(A+S^3)*prod
   rw [h₁]
   exact (((ha.ge.add hs).mul ha.ge).mul h).mono (by omega)
  by_cases he:At v (S^2-P) k
  ·have hna:=ha.mul (he.pow 3)
   have hnb:Cl v (A*(S^2-P)^3) ((A+P*S)^3) (i+↑(3:ℕ)*k+1):=
    Cl.symm (Hi.mono hf (by norm_num;omega))
   obtain ⟨a,l,hl,he'⟩:=lcLeading hna hnb
   refine ⟨a/(S^2-P),_,hl.div he,?_⟩
   unfold Cl at *
   rw [div_pow,←mul_div_cancel_right₀ A (pow_ne_zero 3 he.nz),←sub_div]
   apply (he'.div (he.pow 3)).mono
   norm_num;omega
  ·have he':Hi v (S^2-P) (k+1):=by
    by_cases ez:S^2-P=0
    ·rw [ez];apply Hi.zero
    obtain ⟨l,hl⟩:=exactOrZero v ez
    exact hl.ge.mono (by have:=hl.bound hc;have:l≠k:=fun e => he (hl.change e);omega)
   have he'':Hi v (A+P*S) (i+1):=by
    refine Hi.of_pow (n:=3) (i:=3*i+1) ?_ (by norm_num)
    have h₁:Hi v (A*(S^2-P)^3) (3*i+1):=
     (ha.ge.mul (he'.pow 3)).mono (by norm_num;omega)
    simpa using hf.add h₁
   apply lcLeading (y:=-S) ha
   have he₃:=(he'.mul (show Hi v S (i-k) from
    Hi.of_pow hs (by norm_num;omega))).mono (show i+1≤ k+1+(i-k) by omega)
   unfold Cl
   rw [show A-(-S)^3=(A+P*S)+(S^2-P)*S by ring]
   exact he''.add he₃
 ·have hs':Hi v S (i-k+1):=Hi.of_pow hs (by norm_num;omega)
  have hn:Hi v (3*P*S) (i+1):=
   (((high_three v).mul hp.ge).mul hs').mono (by omega)
  apply lcLeading (y:=S) ha
  unfold Cl at *
  rw [show A-S^3=(A+B-(S^3-3*P*S))-B-3*P*S by ring]
  exact (h.sub (hb.ge.mono (by omega))).sub hn
lemma leading {A B S P:F} (ha:At v A i) (hb:At v B j) (hp:P≠0)
  (prod:A*B=P^3)
  (h:Cl v (A+B) (S^3-3*P*S) (min i j+1)):LC v A:=by
 obtain ⟨l,hl⟩:=exactOrZero v hp
 rcases le_total i j with e|e
 ·rw [min_eq_left e] at h;exact leading_aux ha hb hl prod e h
 ·rw [min_eq_right e,add_comm A] at h
  rw [mul_comm] at prod
  exact (leading_aux hb ha hl prod e h).other prod hp
lemma Hi.split (h:Hi v x i):At v x i∨Hi v x (i+1):=by
 by_cases hx:x=0
 ·right;rw [hx];apply Hi.zero
 obtain ⟨j,hj⟩:=exactOrZero v hx
 rcases (hj.bound h).eq_or_lt with e|e
 ·exact .inl (hj.change e.symm)
 ·exact .inr (hj.ge.mono (by omega))
variable {r s δ X Y Z S P:F} {w:ℤ}
structure Aff (δ r X Y Z S P:F):Prop where
 nx:X≠0
 ny:Y≠0
 nz:Z≠0
 np:P≠0
 prod:Y*Z=X*P^3
 diff:Y-Z=δ*(X-1)
 cheb:X*(S^3-3*P*S)=X*Z+Y+r*(X-1)^2
lemma Aff.flip (h:Aff δ r X Y Z S P):Aff δ r X⁻¹ (Z/X) (Y/X) S P:=by
 refine ⟨inv_ne_zero h.nx,div_ne_zero h.nz h.nx,div_ne_zero h.ny h.nx,h.np,?_,?_,?_⟩
 ·field_simp [h.nx]
  linear_combination h.prod
 ·field_simp [h.nx]
  linear_combination -h.diff
 ·field_simp [h.nx]
  linear_combination h.cheb
lemma Aff.divp (h:Aff δ r X Y Z S P):Z*(Y/X)=P^3:=by
 rw [←mul_div_assoc,mul_comm Z,h.prod];field_simp [h.nx]
lemma Aff.small (h:Aff δ r X Y Z S P) (hx:At v X i) (hy:At v Y j) (hz:At v Z k)
  (he:Hi v (r*(X-1)^2) (min (k+i) j+1)):LC v Z:=by
 refine leading (S:=S) hz (hy.div hx) h.np h.divp ?_
 unfold Cl
 have ea:Z+Y/X-(S^3-3*P*S)=-(r*(X-1)^2)/X:=by
  field_simp [h.nx]
  linear_combination -h.cheb
 rw [ea]
 exact (he.neg.div hx).mono (by omega)
lemma At.sub_lt (h:At v x i) (g:At v y j) (hd:Hi v (x-y) k):
  i=j∨k≤ min i j:=by
 rcases lt_trichotomy i j with e|e|e
 ·have:=(h.sub g.ge e).bound hd;omega
 ·exact .inl e
 ·have h':Hi v (y-x) k:=by simpa using hd.neg
  have:=(g.sub h.ge e).bound h';omega
lemma Aff.ram_pos (h:Aff δ r X Y Z S P)
  (hr:Hi v r 1) (hd:At v δ 0)
  (hx:At v X i) (hi:0≤ i) (hy:At v Y j) (hz:At v Z k):
  LC v Z∨Cl v Z δ 1:=by
 have hh:=(hx.ge.mono hi).sub (At.one v).ge
 by_cases e:X=1
 ·left;apply h.small hx hy hz
  simp [e,Hi]
 obtain ⟨d,hd'⟩:=exactOrZero v (sub_ne_zero.mpr e)
 have hnn:=hd'.bound hh
 have hj:=hd.mul hd'
 rw [←h.diff] at hj
 have hmn:=hj.bound ((hy.ge.mono (min_le_left _ k)).sub (hz.ge.mono (min_le_right j _)))
 have hcond:=hy.sub_lt hz hj.ge
 by_cases h0:min (k+i) j≤2*d
 ·left
  exact h.small hx hy hz ((hr.mul (hd'.pow 2).ge).mono (by norm_num;omega))
 right
 have hk:k=0:=by
  have e':=(At.one v).sub hx.ge (by omega)
  have he':=(e'.neg.change (j:=0) rfl)
  rw [neg_sub] at he'
  have:=hd'.eq he'
  omega
 unfold Cl
 rw [show Z-δ=Y-δ*X by linear_combination -h.diff]
 exact (hy.ge.mono (by omega)).sub ((hd.mul hx).ge.mono (by omega))
lemma Aff.ram (h:Aff δ r X Y Z S P) (hr:Hi v r 1) (hd:At v δ 0)
  (hz:At v Z k):3∣k∧(LC v δ→LC v Z):=by
 have aux {U V W:F} (h':Aff δ r U V W S P) (h₁:Hi v U 0)
   {n:ℤ} (h₂:At v W n):3∣n∧(LC v δ→LC v W):=by
  obtain ⟨l,hl⟩:=exactOrZero v h'.nx
  obtain ⟨m,hm⟩:=exactOrZero v h'.ny
  rcases h'.ram_pos hr hd hl (hl.bound h₁) hm h₂ with e|e
  ·exact ⟨e.ord h₂,fun _ => e⟩
  ·have h0:=h₂.eq (e.atVal hd (by omega))
   exact ⟨by rw [h0];simp,fun hc => hc.of_close hd e⟩
 obtain ⟨x,hx⟩:=exactOrZero v h.nx
 rcases le_total 0 x with e|e
 ·exact aux h (hx.ge.mono e) hz
 have hx':=(At.one v).div hx
 rw [one_div] at hx'
 obtain ⟨y,hy⟩:=exactOrZero v h.ny
 have ⟨hdiv,hc⟩:=aux h.flip (hx'.ge.mono (by omega)) (hy.div hx)
 obtain ⟨z,hp⟩:=exactOrZero v h.np
 have he:=hz.mul (hy.div hx)
 rw [h.divp] at he
 have eq:=he.eq (hp.pow 3)
 norm_num at eq
 exact ⟨by omega,fun hh => (hc hh).other (by rw [mul_comm];exact h.divp) h.np⟩
lemma Aff.at_two (h:Aff δ r X Y Z S P) (hr:Hi v r 1) (hd:At v δ 1)
  (hx:Cl v X 1 1) (hy:At v Y j) (hz:At v Z k):3∣j-k:=by
 by_cases hj:j=k
 ·simp [hj]
 have hu:=hx.atVal (At.one v) (by decide)
 have he:Hi v (r*(X-1)^2) (min (k+0) j+1):=by
  by_cases e:X=1
  ·simp [e,Hi]
  obtain ⟨d,hd'⟩:=exactOrZero v (sub_ne_zero.mpr e)
  have:=hd'.bound hx
  have hh:=hd.mul hd'
  rw [←h.diff] at hh
  have hmin:=hh.bound ((hy.ge.mono (min_le_left _ k)).sub (hz.ge.mono (min_le_right j _)))
  exact (hr.mul (hd'.pow 2).ge).mono (by norm_num;omega)
 have hk:=(h.small hu hy hz he).ord hz
 obtain ⟨l,hl⟩:=exactOrZero v h.np
 have h':=hy.mul hz
 rw [h.prod] at h'
 have eq:=h'.eq (hu.mul (hl.pow 3))
 norm_num at eq;omega
lemma val_sum {x y:F} (hu:Hi v x i) (hy:At v y j) (e:j < i):At v (x+y) j:=by
 rw [add_comm];exact hy.add hu e
lemma val_three {S P:F} (hp:At v P k)
  (ht:At v (S^3-3*P*S) i) (hk:2*i < 3*k):3∣i:=by
 have hs:=(high_cube hp ht.ge hk.le).1
 have hs':Hi v S (i-k+1):=Hi.of_pow hs (by norm_num;omega)
 have hn:=((high_three v).mul hp.ge).mul hs'
 have he:=ht.add hn (by omega)
 rw [sub_add_cancel] at he
 obtain ⟨n,h⟩:=exactOrZero v (show S≠0 from fun e => he.nz (by simp [e]))
 exact ⟨n,he.eq ((h.pow 3).change (by norm_num))⟩
set_option maxHeartbeats 700000 in
lemma Aff.good_aux (h:Aff δ r X Y Z S P)
  (hr:At v r 0) (hs:At v (r-δ) 0)
  (hx:At v X i) (hi:0≤ i) (hy:At v Y j) (hz:At v Z k):
  3∣i∧(At v δ 0→3∣j-k):=by
 have hd:Hi v δ 0:=by simpa using hr.ge.sub hs.ge
 obtain ⟨p,hp⟩:=exactOrZero v h.np
 have eq:=hy.mul hz
 rw [h.prod] at eq
 have e:=eq.eq (hx.mul (hp.pow 3))
 norm_num at e
 have he:=(hx.ge.mono hi).sub (At.one v).ge
 have hh:=hd.mul he
 rw [←h.diff] at hh
 have hmin:=hy.sub_lt hz hh
 by_cases hm:min j k < 0
 ·have hk:=(h.small hx hy hz ((hr.ge.mul (he.pow 2)).mono (by omega))).ord hz
  exact ⟨by omega,fun _ => by omega⟩
 rcases hi.eq_or_lt with h0|h0
 ·subst i
  refine ⟨by simp,fun hv => ?_⟩
  by_cases hmn:0 < min j k
  ·have ha:Hi v (X-1) (min j k):=by
    have ha:=(hy.ge.mono (min_le_left _ k)).sub (hz.ge.mono (min_le_right j _))
    rw [h.diff,mul_comm] at ha
    simpa using ha.of_mul hv
   have:=(h.small hx hy hz ((hr.ge.mul (ha.pow 2)).mono (by norm_num;omega))).ord hz
   omega
  omega
 have hn:=((At.one v).sub hx.ge h0).neg
 rw [neg_sub] at hn
 have ha:At v ((X-1)^2) 0:=(hn.pow 2).change (by norm_num)
 by_cases h0':j=0∧k=0
 ·exact ⟨by omega,fun _ => by omega⟩
 have ht:At v (X*(S^3-3*P*S)) 0:=by
  by_cases hj:0 < j
  ·rw [h.cheb]
   exact val_sum (((hx.mul hz).ge.mono (show 1≤ i+k by omega)).add (hy.ge.mono (by omega)))
    ((hr.mul ha).change (by norm_num)) (by omega)
  have hb:X*(S^3-3*P*S)=X*Y+Z+(r-δ)*(X-1)^2:=by
   linear_combination h.cheb - (X-1)*h.diff
  rw [hb]
  exact val_sum (((hx.mul hy).ge.mono (show 1≤ i+j by omega)).add (hz.ge.mono (by omega)))
   ((hs.mul ha).change (by norm_num)) (by omega)
 rw [mul_comm] at ht
 have hdv:=val_three hp (ht.of_mul hx) (by omega)
 refine ⟨by omega,?_⟩
 intro hδ
 have hb:=hδ.mul hn
 rw [←h.diff] at hb
 have:=hb.bound ((hy.ge.mono (min_le_left _ k)).sub (hz.ge.mono (min_le_right j _)))
 omega
lemma Aff.good (h:Aff δ r X Y Z S P) (hr:At v r 0) (hs:At v (r-δ) 0)
  (hx:At v X i) (hy:At v Y j) (hz:At v Z k):
  3∣i∧(At v δ 0→3∣j-k):=by
 rcases le_total 0 i with e|e
 ·exact h.good_aux hr hs hx e hy hz
 have hx':=(At.one v).div hx
 rw [one_div] at hx'
 have a:=h.flip.good_aux hr hs hx' (by omega) (hz.div hx) (hy.div hx)
 exact ⟨by omega,fun hδ => by have:=a.2 hδ;omega⟩
end Lc
end C3D
namespace C3D.Lc
variable {F:Type} [Field F] {v:Pl F} {x y z w t:F} {i j k:ℤ}
lemma Hi.of_eq (h:Hi v x i) (e:y=x):Hi v y i:=e.symm▸h
lemma At.of_eq (h:At v x i) (e:y=x):At v y i:=e.symm▸h
lemma Hi.plus (h:Hi v x i) (g:Hi v y j) (e:k≤ i) (f:k≤ j):
  Hi v (x+y) k:=(h.mono e).add (g.mono f)
lemma Hi.minus (h:Hi v x i) (g:Hi v y j) (e:k≤ i) (f:k≤ j):
  Hi v (x-y) k:=(h.mono e).sub (g.mono f)
lemma Hi.of_factor (h:Hi v x i) (e:y*z=x) (g:At v z j) (hij:k≤ i-j):
  Hi v y k:=((h.of_eq e).of_mul g).mono hij
lemma At.of_factor (h:At v x i) (e:y*z=x) (g:At v z j) (hij:i-j=k):
  At v y k:=((h.of_eq e).of_mul g).change hij
lemma Hi.approx (h:Hi v x i) (e:y-z=x):Cl v y z i:=h.of_eq e
lemma Cl.high (h:Cl v x y i):Hi v (x-y) i:=h
lemma Cl.add (h:Cl v x y i) (g:Cl v z w i):Cl v (x+z) (y+w) i:=
 (h.high.add g.high).approx (by ring)
lemma Cl.sub (h:Cl v x y i) (g:Cl v z w i):Cl v (x-z) (y-w) i:=
 (h.high.sub g.high).approx (by ring)
lemma Cl.neg (h:Cl v x y i):Cl v (-x) (-y) i:=
 h.high.neg.approx (by ring)
lemma Cl.mul (h:Cl v x y i) (g:Cl v z w i) (h₁:Hi v x 0)
  (h₂:Hi v w 0):Cl v (x*z) (y*w) i:=
 ((g.left h₁).mono (by omega:i≤0+i)).trans ((h.right h₂).mono (by omega))
lemma Cl.prod (h:Cl v x y i) (g:Cl v z w j) (h₁:At v y (i-1))
  (h₂:At v w (j-1)):Cl v (x*z) (y*w) (i+j-1):=by
 have hx:=h.atVal h₁ (by omega)
 exact ((g.left hx.ge).mono (by omega:i+j-1≤ i-1+j)).trans ((h.right h₂.ge).mono (by omega))
lemma Cl.of_pow (h:Cl v x y i) (hx:Hi v x 0) (hy:Hi v y 0) (n:ℕ):
  Cl v (x^n) (y^n) i:=by
 induction n with
 | zero => simp only [pow_zero];apply Cl.refl
 | succ n ih =>
  rw [pow_succ,pow_succ]
  exact ih.mul h ((hx.pow n).mono (by simp)) hy
lemma Cl.unit (h:Cl v x y i) (hy:At v y 0) (e:0 < i):At v x 0:=
 h.atVal hy e
lemma Cl.square (h:Cl v x y i) (hy:At v y 0) (e:0 < i):
  Cl v (x^2) (y^2) i:=h.of_pow (h.unit hy e).ge hy.ge 2
lemma Hi.base (h:Hi v x i) (hi:0≤ i):Hi v x 0:=h.mono hi
lemma Hi.of_square (h:Hi v (x^2) i) (e:∀ t:ℤ,i≤2*t→ j≤ t):
  Hi v x j:=Hi.of_pow h (by simpa using e)
lemma At.two (h3:At v (3:F) 2):At v (2:F) 0:=by
 exact ((At.one v).neg.add h3.ge (by decide)).of_eq (by ring)
lemma At.four (h3:At v (3:F) 2):At v (4:F) 0:=
 ((At.one v).add h3.ge (by decide)).of_eq (by ring)
lemma cube_valuation {m:ℤ} (hm:2≤ m) (h3:At v (3:F) 2)
  (hy:At v y 0) (hx:At v (x-y) m):At v (x^3-y^3) (m+2):=by
 have h₁:At v (3*y^2+3*y*(x-y)+(x-y)^2) 2:=by
  have hn:At v (3*y^2) 2:=(h3.mul (hy.pow 2)).change (by norm_num)
  exact (hn.add ((h3.mul hy).mul hx).ge (by omega)).add (hx.pow 2).ge (by norm_num;omega)
 exact (hx.mul h₁).of_eq (by ring)
lemma cube_congr (h3:At v (3:F) 2) (hy:At v y 0)
  (hc:Cl v (x^3) (y^3) 1):Cl v x y 1:=by
 have hx:At v (x^3) 0:=hc.unit ((hy.pow 3).change (by norm_num)) (by decide)
 have hx':Hi v x 0:=Hi.of_pow hx.ge (by norm_num)
 have h:=(((h3.ge.mul hx').mul hy.ge).mul (hx'.sub hy.ge)).mono (show (1:ℤ)≤2+0+0+0 by decide)
 exact Hi.of_pow ((hc.high.sub h).of_eq (show (x-y)^3=x^3-y^3-3*x*y*(x-y) by ring)) (by norm_num;omega)
end C3D.Lc
namespace C3D
variable {F:Type} [Field F] [CharZero F]

-- 对称坐标对应曲线 v²=(t³+H)²−(H²−D) 上的一对点。
structure Pair (H D R L S P:F):Prop where
 product:L^2 - D*R^2=P^3*(1-R^2)
 sum:(S^3-3*P*S)*(1-R^2)=2*(L+H*R^2)
variable {H D R L S P u d s p ρ δ:F}
set_option maxHeartbeats 1400000 in
lemma root_coordinates {U V W:F}
  (hU:(1-R)*U^3=1+R) (hV:(1-R)*V^3=L+δ*R)
  (hW:(1-R)*W^3=L-δ*R) (hprod:V*W=P*U)
  (hn:δ≠0) (hh:δ^2=D)
  (hz:u≠0) (hu:(1-u)*U=1+u) (hv:(1-u)*p*V=d*p+δ*u)
  (hw:(1-u)*p*W=d*p-δ*u) (hp:p≠0)
  (hR:1-R≠0):
  R*(1+3*u^2)=u*(3+u^2)∧
  D*u^2=p^2*(p*(3+u^2)-3*d^2)∧
  P*(1-u^2)=4*d^2-p*(3+u^2)∧
  L*(1+3*u^2)=d*(3*p*(3+u^2)-8*d^2):=by
 have h₁:(1-R)*(1+u)^3=(1+R)*(1-u)^3:=by
  rw [←hu,mul_pow,←hU];ring
 have h₂:(1-R)*(d*p+δ*u)^3=(L+δ*R)*(1-u)^3*p^3:=by
  rw [←hv,mul_pow,mul_pow,←hV];ring
 have h₃:(1-R)*(d*p-δ*u)^3=(L-δ*R)*(1-u)^3*p^3:=by
  rw [←hw,mul_pow,mul_pow,←hW];ring
 have hr:R*(1+3*u^2)=u*(3+u^2):=by linear_combination -h₁/2
 have hi:R*(1-u)^3=(1-R)*u*(3+u^2):=by linear_combination hr
 have hj:(1-u)^3=(1-R)*(1+3*u^2):=by linear_combination hr
 have hk:(d*p+δ*u)*(d*p-δ*u)=p^2*(1-u^2)*P:=by
  rw [←hv,←hw]
  calc
   _=p^2*(1-u)*(V*W)*(1-u):=by ring
   _=p^2*(1-u)*P*((1-u)*U):=by rw [hprod];ring
   _=_:=by rw [hu];ring
 have he:D*u^2=p^2*(p*(3+u^2)-3*d^2):=by
  rw [←hh]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hR hn) hz)
  linear_combination h₂/2 - h₃/2+δ*p^3*hi
 refine ⟨hr,he,?_,?_⟩
 ·apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  rw [←hh] at he
  linear_combination -hk - he
 ·apply mul_left_cancel₀ (mul_ne_zero hR (pow_ne_zero 3 hp))
  rw [←hh] at he
  linear_combination -h₂/2 - h₃/2+3*d*p*(1-R)*he - L*p^3*hj
set_option maxHeartbeats 1400000 in
lemma prepare_division (pair:Pair H D R L S P)
  (hr:R*(1+3*u^2)=u*(3+u^2))
  (hl:L*(1+3*u^2)=d*(3*p*(3+u^2)-8*d^2))
  (hp:P*(1-u^2)=4*d^2-p*(3+u^2))
  (hs:S*(1-u^2)=-((3+u^2)*s+4*d))
  (ha:3+u^2≠0):
  2*H*u^2+12*d^2*s+6*d*p+12*d*s^2-3*p*s*u^2+3*p*s+s^3*u^2+3*s^3=0:=by
 have h₁:(1-R^2)*(1+3*u^2)^2=(1-u^2)^3:=by
  linear_combination -(R*(1+3*u^2)+u*(3+u^2))*hr
 have h₂:=congrArg (fun x => x*(1+3*u^2)^2) pair.sum
 rw [mul_assoc,h₁] at h₂
 have h₃:(S*(1-u^2))^3 - 3*(P*(1-u^2))*(S*(1-u^2))*(1-u^2) =
   2*(L*(1+3*u^2)*(1+3*u^2)+H*(R*(1+3*u^2))^2):=by
  linear_combination h₂
 rw [hs,hp,hl,hr] at h₃
 apply mul_left_cancel₀ (pow_ne_zero 2 ha)
 linear_combination -h₃
set_option maxHeartbeats 1400000 in
lemma division (hρ:ρ^2=-3)
  (he:D*u^2=p^2*(p*(3+u^2)-3*d^2))
  (hf:2*H*u^2+12*d^2*s+6*d*p+12*d*s^2-3*p*s*u^2+3*p*s+s^3*u^2+3*s^3=0)
  (hq:2*d*s+p+s^2≠0)
  (hR:R*(2*d*s+p+s^2)*ρ=-u*(s^2-p))
  (hL:L*(2*d*s+p+s^2)=-p*(d*p+d*s^2+2*p*s)):
  Pair H D R L s p:=by
 have hh:3*R^2*(2*d*s+p+s^2)^2=-u^2*(s^2-p)^2:=by
  have h:=congrArg (fun x => x^2) hR
  rw [mul_pow,hρ] at h
  linear_combination -h
 constructor
 ·apply mul_left_cancel₀ (show 3*(2*d*s+p+s^2)^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hq))
  have h:=congrArg (fun x => x^2) hL
  linear_combination 3*h+(p^3-D)*hh+(s^2-p)^2*he
 ·apply mul_left_cancel₀ (show 3*(2*d*s+p+s^2)^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hq))
  linear_combination -(s^3-3*p*s+2*H)*hh - 6*(2*d*s+p+s^2)*hL+(s^2-p)^2*hf
end C3D
namespace C3D
variable {F:Type} [Field F] [CharZero F]
lemma coordinate_system {H δ R L S P X Y Z:F} (pair:Pair H (δ^2) R L S P)
  (hX:(1-R)*X=1+R) (hY:(1-R)*Y=L+δ*R) (hZ:(1-R)*Z=L-δ*R)
  (hr:1-R≠0):
  Y*Z=X*P^3∧Y-Z=δ*(X-1)∧
  X*(S^3-3*P*S)=X*Z+Y+((H+δ)/2)*(X-1)^2:=by
 have hp:(1-R)^2*(Y*Z)=(L+δ*R)*(L-δ*R):=by rw [←hY,←hZ];ring
 refine ⟨?_,?_,?_⟩
 ·apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  linear_combination hp+pair.product - (1-R)*P^3*hX
 ·apply mul_left_cancel₀ hr
  linear_combination hY - hZ - δ*hX
 ·apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  linear_combination pair.sum - (1+R)*hZ - (1-R)*hY +
   ((1-R)*(S^3-3*P*S-Z) - (H+δ)/2*((1-R)*(X-1)+2*R))*hX
end C3D
namespace C3D
variable {F:Type} [Field F] [CharZero F]
set_option maxHeartbeats 1400000 in
lemma discriminant {H D L u d s p:F}
  (he:D*u^2=p^2*(p*(3+u^2)-3*d^2))
  (hf:2*H*u^2+12*d^2*s+6*d*p+12*d*s^2-3*p*s*u^2+3*p*s+s^3*u^2+3*s^3=0)
  (hL:L*(2*d*s+p+s^2)=-p*(d*p+d*s^2+2*p*s)):
  3*(2*d*s+p+s^2)^2*(s^2-4*p)+u^2*((s^3-3*p*s+2*H)*(s^3-3*p*s+2*L)+4*D-4*p^3)=0:=by
 linear_combination (s^3-3*p*s+2*L)*hf+4*he - 6*(2*d+s)*hL
lemma first_pair {a j k n P:F} (ha:a≠0) (hx:2-a*n≠0)
  (hp:P^3*(1-a*n)=(1-j*n)*(1-k*n)):
  Pair ((2*j*k-a*(j+k))/a^2) (((j-k)/a)^2) ((-a*n)/(2-a*n))
   ((2-(j+k)*n)/(2-a*n)) (1+P) P:=by
 constructor
 ·have hz:1-((-a*n)/(2-a*n))^2=4*(1-a*n)/(2-a*n)^2:=by
   field_simp [hx]
   ring
  rw [hz,←mul_div_assoc,mul_left_comm (P^3) (4:F),hp]
  field_simp [hx]
  ring
 ·field_simp [hx]
  linear_combination 4*hp
end C3D
namespace C3D
variable {F:Type} [Field F] [CharZero F]
lemma admissible {a j k n P y U:F} (hu:U^3=1-a*n) (hx:1-a*n≠0)
  (hp:P*(U^2)=-y)
  (hs:a+j+k=5) (ht:a*j+a*k+j*k=9) (hv:a*j*k=7)
  (he:7*n^3-9*n^2+5*n-1=y^3):
  P^3*(1-a*n)=(1-j*n)*(1-k*n):=by
 apply mul_left_cancel₀ hx
 have h:P^3*(1-a*n)^2=(-y)^3:=by
  rw [←hu,←pow_mul,mul_comm (3:ℕ),pow_mul,←mul_pow,hp]
 linear_combination h+he+n*hs - n^2*ht+n^3*hv
end C3D
namespace C3D
variable {F:Type} [Field F] [CharZero F]
structure Symmetry (σ τ:F ≃+* F) (δ ρ:F):Prop where
 sd:σ δ=-δ
 td:τ δ=δ
 sr:σ ρ=ρ
 tr:τ ρ=-ρ
structure Fixed (σ τ:F ≃+* F) (x:F):Prop where
 fst:σ x=x
 snd:τ x=x
def Signed (σ τ:F ≃+* F) (b:Bool) (x:F):Prop:=
 σ x=x∧τ x=if b then -x else x
structure Rational (σ τ:F ≃+* F) (b:Bool) (R L S P:F):Prop where
 sr:Signed σ τ b R
 fl:Fixed σ τ L
 fs:Fixed σ τ S
 fp:Fixed σ τ P
structure Roots (σ τ:F ≃+* F) (b:Bool) (δ R L U J:F):Prop where
 cubeX:(1-R)*U^3=1+R
 cubeB:(L-δ*R)*J^3=L+δ*R
 su:σ U=U
 tu:τ U=if b then U⁻¹ else U
 sj:σ J=J⁻¹
 tj:τ J=if b then J⁻¹ else J
variable {σ τ:F ≃+* F} {δ ρ R L S P U V W u d p J H s:F} {b:Bool}
set_option maxHeartbeats 1400000 in
lemma build_factors (h:Pair H (δ^2) R L S P)
  (hz:Roots σ τ b δ R L U J)
  (hr:1-R≠0) (hr':1+R≠0) (hp:P≠0)
  (hd:δ≠0) (hn:R≠0):
  ∃ V W:F,(1-R)*V^3=L+δ*R∧(1-R)*W^3=L-δ*R∧V*W=P*U∧
   V=J*W∧V≠W∧V≠0∧W≠0:=by
 have he:(L+δ*R)*(L-δ*R)=P^3*(1-R)*(1+R):=by linear_combination h.product
 have hn':(L+δ*R)*(L-δ*R)≠0:=
  he.symm▸mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hp) hr) hr'
 have hv:=left_ne_zero_of_mul hn'
 have hw:=right_ne_zero_of_mul hn'
 have hj:J≠0:=fun e => hv (by rw [←hz.cubeB,e];ring)
 have hu:U≠0:=fun e => hr' (by rw [←hz.cubeX,e];ring)
 let W:=(L-δ*R)*J/((1-R)*P*U)
 have ew:(1-R)*W^3=L-δ*R:=by
  dsimp [W]
  field_simp
  linear_combination (L-δ*R)^2*hz.cubeB+(L-δ*R)*he - (L-δ*R)*P^3*(1-R)*hz.cubeX
 have w:W≠0:=fun e => hw (by rw [←ew,e];ring)
 have ep:(J*W)*W=P*U:=by
  apply mul_right_cancel₀ w
  calc
   _=J*W^3:=by ring
   _=_:=by
    apply mul_left_cancel₀ hr
    rw [←mul_assoc,mul_right_comm,ew]
    dsimp [W];field_simp
 have ev:(1-R)*(J*W)^3=L+δ*R:=by rw [mul_pow,mul_left_comm,ew,mul_comm,hz.cubeB]
 refine ⟨J*W,W,ev,ew,ep,rfl,?_,mul_ne_zero hj w,w⟩
 intro e
 rw [e] at ev
 apply mul_ne_zero hd hn
 linear_combination (ew-ev)/2
set_option maxHeartbeats 1400000 in
lemma build_coordinates (hz:Roots σ τ b δ R L U J)
  (hf:Fixed σ τ P) (hs:Symmetry σ τ δ ρ)
  (hL:Fixed σ τ L) (hR:Signed σ τ b R) (hr:1-R≠0) (hr':1+R≠0)
  (hV:(1-R)*V^3=L+δ*R) (hW:(1-R)*W^3=L-δ*R)
  (hp:P≠0) (hd:δ≠0) (hu:U≠0) (hm:1+U≠0) (hn:U≠1)
  (hv:V≠0) (hw:W≠0) (hne:V≠W) (hj:V=J*W) (hpr:V*W=P*U)
  (eu:u=(U-1)/(U+1)) (ed:d=(V+W)/(U+1)) (ep:p=δ*(U-1)/(V-W)):
  Signed σ τ b u∧Fixed σ τ d∧Fixed σ τ p∧u≠0∧p≠0∧
  (1-u)*U=1+u∧(1-u)*p*V=d*p+δ*u∧(1-u)*p*W=d*p-δ*u∧σ V=W∧τ V=(if b then W/U else V):=by
 have hm':U+1≠0:=by rwa [add_comm]
 have hu':=sub_ne_zero.mpr hn
 have hvw:=sub_ne_zero.mpr hne
 have hj':J≠0:=fun e => hv (by rw [hj,e,zero_mul])
 have hu₁:=hz.cubeX
 have hu₂:=hz.cubeB
 subst u d p
 have uniq (x y:F) (hy:y≠0) (h2:x^2=y^2) (h3:x^3=y^3):x=y:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 hy)
  calc
   _=x^3:=by rw [←h2];ring
   _=_:=by rw [h3];ring
 have se:=congrArg σ hV
 have st:=congrArg σ hpr
 have sj:=congrArg σ hj
 simp only [map_add,map_mul,map_sub,map_one,map_pow,hf.fst,hz.su,hz.sj,hL.fst,hs.sd,hR.1,
  neg_mul,←sub_eq_add_neg] at se st sj
 have sv:σ V=W:=by
  refine uniq _ _ hw ?_ ?_
  ·calc
    _=(σ V*σ W)*J⁻¹:=by rw [sj];ring
    _=_:=by rw [st,←hpr,hj];field_simp
  ·exact mul_left_cancel₀ hr (se.trans hW.symm)
 have sw:σ W=V:=by
  rw [sv] at sj
  rw [hj];conv_rhs => rw [sj,mul_inv_cancel_left₀ hj']
 have te:=congrArg τ hV
 have tt:=congrArg τ hpr
 have tj:=congrArg τ hj
 simp only [map_add,map_mul,map_sub,map_one,map_pow,hf.snd,hz.tu,hz.tj,hL.snd,hs.td,hR.2] at te tt tj
 have tvw:τ V=(if b then W/U else V)∧τ W=(if b then V/U else W):=by
  cases b
  ·simp only [Bool.false_eq_true,↓reduceIte] at te tt tj ⊢
   have tv:τ V=V:=by
    refine uniq _ _ hv ?_ ?_
    ·calc
      _=(τ V*τ W)*J:=by rw [tj];ring
      _=_:=by rw [tt,←hpr,hj];ring
    ·exact mul_left_cancel₀ hr (te.trans hV.symm)
   rw [tv,hj] at tj
   exact ⟨tv,(mul_left_cancel₀ hj' tj).symm⟩
  ·simp only [↓reduceIte,sub_neg_eq_add,mul_neg,←sub_eq_add_neg] at te tt tj ⊢
   have tv:τ V=W/U:=by
    refine uniq _ _ (div_ne_zero hw hu) ?_ ?_
    ·calc
      _=(τ V*τ W)*J⁻¹:=by rw [tj];ring
      _=_:=by rw [tt,show P=V*W/U from (eq_div_iff hu).mpr hpr.symm,hj];field_simp
    ·apply mul_left_cancel₀ hr'
     rw [te,←hW,div_pow,←hu₁];field_simp
   rw [tv] at tj
   refine ⟨tv,?_⟩
   rw [hj,mul_div_assoc,tj,mul_inv_cancel_left₀ hj']
 obtain ⟨tv,tw⟩:=tvw
 refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,div_ne_zero hu' hm',div_ne_zero (mul_ne_zero hd hu') hvw,
  ?_,?_,?_,sv,tv⟩
 all_goals try simp only [map_div₀,map_sub,map_mul,map_add,map_one,sv,sw,tv,tw,hz.su,hz.tu,hs.sd,hs.td]
 all_goals try (field_simp;ring;done)
 all_goals cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
  (field_simp <;> ring)
end C3D
namespace C3D
variable {F:Type} [Field F] [CharZero F]
variable {σ τ:F ≃+* F} {δ ρ R L S P U V W u d p J H s R' L':F} {b:Bool}
structure Inverse (H δ R L S P u d p s:F):Prop where
 r:R*(1+3*u^2)=u*(3+u^2)
 e:δ^2*u^2=p^2*(p*(3+u^2)-3*d^2)
 a:P*(1-u^2)=4*d^2-p*(3+u^2)
 l:L*(1+3*u^2)=d*(3*p*(3+u^2)-8*d^2)
 srel:S*(1-u^2)=-((3+u^2)*s+4*d)
 f:2*H*u^2+12*d^2*s+6*d*p+12*d*s^2-3*p*s*u^2+3*p*s+s^3*u^2+3*s^3=0
lemma Inverse.eq (h:Inverse H δ R L S P u d p s):
  δ^2*u^2=p^2*(d^2-P*(1-u^2)):=by
 linear_combination h.e+p^2*h.a
lemma Inverse.l' (h:Inverse H δ R L S P u d p s):
  L*(1+3*u^2)=d*(4*d^2-3*P*(1-u^2)):=by
 linear_combination h.l+3*d*h.a
lemma Inverse.nonzero (h:Inverse H δ R L S P u d p s)
  (ht:s^3-3*p*s+2*H≠0) (hn:s^2-p≠0) (hu:u≠0):2*d*s+p+s^2≠0:=by
 intro hq
 apply mul_ne_zero (mul_ne_zero ht (pow_ne_zero 2 hu)) (pow_ne_zero 2 hn)
 linear_combination (s^2-p)^2*h.f - (3*(s^3-3*p*s)*(2*d*s+p+s^2)+6*p*(d*p+d*s^2+2*p*s))*hq
lemma step_field (hf:Symmetry σ τ δ ρ)
  (hu:Signed σ τ b u) (hd:Fixed σ τ d) (hp:Fixed σ τ p)
  (hs:Fixed σ τ s)
  (hr:R'=-(u*(s^2-p))/((2*d*s+p+s^2)*ρ))
  (hl:L'= -p*(d*p+d*s^2+2*p*s)/(2*d*s+p+s^2)):
  Rational σ τ (!b) R' L' s p:=by
 subst R' L'
 refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hs,hp⟩
 all_goals simp only [map_div₀,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,
  hf.sr,hf.tr,hu.1,hu.2,hd.fst,hd.snd,hp.fst,hp.snd,hs.fst,hs.snd]
 cases b <;> simp [div_neg,neg_div]
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P u d p H s:F} {m:ℤ}
structure Domain (v:Pl F) (m:ℤ) (L S P:F):Prop where
 unit:At v S 0
 nearL:Cl v L (-S) 1
 nearP:Cl v P 1 1
 disc:Hi v (S^2-4*P) (2*m)
lemma Domain.atP (h:Domain v m L S P):At v P 0:=h.nearP.unit (At.one v) (by decide)
lemma Domain.atL (h:Domain v m L S P):At v L 0:=h.nearL.unit h.unit.neg (by decide)
lemma Domain.square (h:Domain v m L S P) (hm:1≤ m) (ht:At v (3:F) 2):
  Cl v (S^2) 1 1:=by
 apply Cl.trans _ h.nearP
 exact ((h.disc.mono (show 1≤2*m by omega)).add ((ht.mul h.atP).ge.mono (by decide))).approx (by ring)
set_option maxHeartbeats 700000 in
lemma integral_inverse (h:Inverse H δ R L S P u d p s) (g:Domain v m L S P)
  (hm:2≤ m) (ht:At v (3:F) 2) (hδ:At v δ 0) (hu:At v u m):
  (At v p 0∨At v p (m-1))∧Cl v d (-S) 1:=by
 have hu2:At v (u^2) (2*m):=(hu.pow 2).change (by norm_num)
 have h1:=(At.one v).sub hu2.ge (by omega)
 have hc:=ht.add hu2.ge (by omega)
 have he:4*δ^2*u^2=p^2*(p*(3+u^2)-3*P*(1-u^2)):=by
  linear_combination 4*h.e+3*p^2*h.a
 have he':At v (p^2*(p*(3+u^2)-3*P*(1-u^2))) (2*m):=
  (((ht.four.mul (hδ.pow 2)).mul hu2).change (by norm_num)).of_eq he.symm
 have hp0:p≠0:=fun e => he'.nz (by simp [e])
 obtain ⟨l,hl⟩:=exactOrZero v hp0
 have ha:=(ht.mul g.atP).mul h1
 have cp:At v p 0∨At v p (m-1):=by
  rcases lt_trichotomy l 0 with e|e|e
  ·have hh:=(hl.mul hc).sub ha.ge (by omega)
   have:=he'.eq ((hl.pow 2).mul hh)
   norm_num at this;omega
  ·exact .inl (hl.change e)
  ·have hh:=(ha.sub (hl.mul hc).ge (by omega)).neg
   rw [neg_sub] at hh
   have:=he'.eq ((hl.pow 2).mul hh)
   norm_num at this;exact .inr (hl.change (by omega))
 have hp:Hi v p 0:=cp.elim At.ge (fun e => e.ge.mono (by omega))
 have hd:At v d 0:=by
  have ha:At v (4*d^2) 0:=by
   have he':4*d^2=P*(1-u^2)+p*(3+u^2):=by linear_combination -h.a
   rw [he']
   exact ((g.atP.mul h1).add (hp.mul hc.ge) (by decide)).change (by norm_num)
  obtain ⟨q,hq⟩:=exactOrZero v (show d≠0 from fun e => ha.nz (by simp [e]))
  have he:=ha.eq (ht.four.mul (hq.pow 2))
  norm_num at he;exact hq.change (by omega)
 refine ⟨cp,cube_congr ht g.unit.neg ?_⟩
 have hld:Cl v (d^3) L 1:=by
  have h₀:d^3-L=3*(L*u^2+d*P*(1-u^2)-d^3):=by linear_combination -h.l'
  unfold Cl;rw [h₀]
  exact (ht.ge.mul (((g.atL.ge.mul (hu2.ge.mono (show 0≤2*m by omega))).add
   ((hd.ge.mul g.atP.ge).mul h1.ge)).sub ((hd.pow 3).ge.mono (by norm_num)))).mono (by norm_num)
 apply hld.trans
 apply g.nearL.trans
 have hh:=(g.square (by omega) ht).right g.unit.ge
 exact (hh.high.mono (by norm_num:(1:ℤ)≤1+0)).approx (by ring)
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P u d p H s:F} {m:ℤ}
set_option maxHeartbeats 800000 in
lemma regular (h:Inverse H δ R L S P u d p s) (g:Domain v m L S P)
  (hm:2≤ m) (ht:At v (3:F) 2) (hδ:At v δ 0) (hu:At v u m)
  (hd:Cl v d (-S) 1) (hp:At v p 0):
  Cl v p 1 1∧Cl v s (-S) 1∧Cl v (2*d*s+p+s^2) 1 1:=by
 have hu2:At v (u^2) (2*m):=(hu.pow 2).change (by norm_num)
 have ha:=ht.add hu2.ge (by omega)
 have hd0:=hd.unit g.unit.neg (by decide)
 have hb:Hi v (d^2-P*(1-u^2)) (2*m):=
  ((hδ.pow 2).mul hu2).ge.of_factor (by rw [mul_comm,h.eq]) (hp.pow 2) (by norm_num)
 have hc:Hi v (d^2-P) (2*m):=(hb.sub ((g.atP.mul hu2).ge.mono (by omega))).of_eq (by ring)
 have hs:At v (S+2*d) 0:=by
  have h₂:Cl v (S+2*d) (-S) 1:=(ht.two.ge.mul hd.high).approx (by ring)
  exact h₂.unit g.unit.neg (by decide)
 have hsm:Hi v (S-2*d) (2*m):=by
  have h₁:=g.disc.sub ((ht.four.ge.mul hc).mono (show 2*m≤0+2*m by omega))
  exact h₁.of_factor (by ring) hs (by omega)
 have hx:Cl v s (-S) 1:=by
  have e:(s- -S)*(3+u^2)=2*((S-2*d)+S*u^2):=by linear_combination h.srel
  exact (ht.two.ge.mul (hsm.add ((g.unit.mul hu2).ge.mono (by omega)))).of_factor e ha (by omega)
 have hy:Cl v p 1 1:=by
  have h₁:(p-P)*(3+u^2)=4*(d^2-P):=by linear_combination h.a
  apply Cl.trans _ g.nearP
  exact (ht.four.ge.mul hc).of_factor h₁ ha (by omega)
 refine ⟨hy,hx,Cl.trans ?_ hy⟩
 have hs0:=hx.unit g.unit.neg (by decide)
 have h₁:Hi v (2*d+s) 1:=
  (((ht.two.ge.mul hd.high).add hx.high).sub
   ((ht.mul g.unit).ge.mono (by decide))).of_eq (by ring)
 exact (h₁.mul hs0.ge).approx (by ring)
set_option maxHeartbeats 800000 in
lemma exceptional (h:Inverse H δ R L S P u d p s) (g:Domain v m L S P)
  (hm:2≤ m) (ht:At v (3:F) 2) (hu:At v u m)
  (hd:Cl v d (-S) 1) (hp:At v p (m-1)):
  Hi v s (m-1)∧At v (s^2-p) (m-1)∧Hi v (2*d*s+p+s^2) (m-1)∧
   Hi v (s^3-3*p*s) 3:=by
 have hu2:At v (u^2) (2*m):=(hu.pow 2).change (by norm_num)
 have ha:=ht.add hu2.ge (by omega)
 have hd0:=hd.unit g.unit.neg (by decide)
 have hb:Hi v (4*d^2-P) (m+1):=by
  have e:4*d^2-P=p*(3+u^2)-P*u^2:=by linear_combination -h.a
  rw [e];exact (hp.mul ha).ge.minus (g.atP.mul hu2).ge (by omega) (by omega)
 have hs:At v (S-4*d) 0:=by
  have h₂:Cl v (S-4*d) (2*S) 1:=
   ((ht.ge.mul g.unit.ge).minus (ht.four.ge.mul hd.high) (by decide) (by decide)).approx (by ring)
  exact h₂.unit (ht.two.mul g.unit) (by decide)
 have hsm:Hi v (S+4*d) (m+1):=by
  have h₁:=g.disc.minus (ht.four.ge.mul hb) (by omega:m+1≤2*m) (by omega)
  exact h₁.of_factor (by ring) hs (by omega)
 have hx:Hi v s (m-1):=by
  have e:s*(3+u^2)=S*u^2-(S+4*d):=by linear_combination h.srel
  exact (((g.unit.mul hu2).ge.mono (show m+1≤0+2*m by omega)).sub hsm).of_factor e ha (by omega)
 have hn:At v (s^2-p) (m-1):=(val_sum (hx.pow 2) hp.neg (by norm_num;omega)).of_eq (by ring)
 have hq:=((ht.two.mul hd0).ge.mul hx).mono (show m-1≤0+0+(m-1) by omega)
 exact ⟨hx,hn,(hq.add hp.ge).add ((hx.pow 2).mono (by norm_num;omega)),
  (hx.pow 3).minus ((ht.mul hp).ge.mul hx) (by norm_num;omega) (by omega)⟩
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P u d p H s N Q R' L' a:F} {m:ℤ}
def gram (H δ L' s p:F):=(s^3-3*p*s+2*H)*(s^3-3*p*s+2*L')+4*δ^2-4*p^3
lemma derive_domain (ht:At v (3:F) 2) (hδ:At v δ 0) (hH:At v H 2)
  (hm:2≤ m) (hu:At v u m) (hQ:At v Q 0) (hs:At v s 0) (hss:Cl v (s^2) 1 1)
  (hp:Cl v p 1 1) (hr:Hi v R' 1) (pair:Pair H (δ^2) R' L' s p)
  (eq:3*Q^2*(s^2-4*p)+u^2*gram H δ L' s p=0):
  Domain v (m-1) L' s p∧Cl v (gram H δ L' s p) (1+δ^2) 1:=by
 have h₁:=At.one v
 have hp':=hp.unit h₁ (by decide)
 have hT:Cl v (s^3-3*p*s) s 1:=by
  have h₀:=hss.right hs.ge
  exact (h₀.high.minus ((ht.mul hp').mul hs).ge (by decide) (by decide)).approx (by ring)
 have ht':=hT.unit hs (by decide)
 have hrr:=hr.pow 2
 have hL:Cl v L' (-s) 1:=by
  have hz:2*(L'- -s)=(s^3-3*p*s-s)+3*s-(s^3-3*p*s)*R'^2-2*H*R'^2:=by
   linear_combination -pair.sum
  rw [mul_comm] at hz
  have hh:=((hT.high.add ((ht.mul hs).ge.mono (by decide))).sub
   ((ht'.ge.mul hrr).mono (by decide))).sub (((ht.two.mul hH).ge.mul hrr).mono (by decide))
  exact hh.of_factor hz ht.two (by decide)
 have hLa:=hL.unit hs.neg (by decide)
 have hG:Cl v (gram H δ L' s p) (1+δ^2) 1:=by
  have h₁':Cl v (s^3-3*p*s+2*H) s 1:=
   (hT.high.add ((ht.two.mul hH).ge.mono (by decide))).approx (by ring)
  have h₂:Cl v (s^3-3*p*s+2*L') (-s) 1:=
   (hT.high.add (ht.two.ge.mul hL.high)).approx (by ring)
  have h₃:=h₁'.mul h₂ (h₁'.unit hs (by decide)).ge hs.neg.ge
  have h₄:Cl v (4*δ^2) (δ^2) 1:=
   ((ht.mul (hδ.pow 2)).ge.mono (by norm_num:(1:ℤ)≤2+↑(2:ℕ)*0)).approx (by ring)
  have h₅:Cl v (4*p^3) 1 1:=by
   have hn:=hp.of_pow hp'.ge h₁.ge 3
   exact ((ht.four.ge.mul hn.high).add (ht.ge.mono (by decide))).approx (by ring)
  unfold gram
  exact ((((h₃.high.sub hss.high).add h₄.high).sub h₅.high).sub (ht.ge.mono (by decide))).approx (by ring)
 have hg:Hi v (gram H δ L' s p) 0:=by
  exact (hG.high.mono (by decide:(0:ℤ)≤1) |>.add (h₁.ge.add (hδ.pow 2).ge)).of_eq (by ring)
 refine ⟨⟨hs,hL,hp,?_⟩,hG⟩
 exact ((hu.pow 2).ge.mul hg).neg.of_factor (by linear_combination eq) (ht.mul (hQ.pow 2))
  (by norm_num;omega)
lemma approx_u (h:Inverse H δ R L S P u d p s) (hm:2≤ m)
  (ht:At v (3:F) 2) (hu:At v u m) (hr:At v R (m+2)):
  Cl v R (3*u) (m+3):=by
 have hu':=hu.pow 2
 have t:=((hu.mul hu').ge.minus ((ht.mul hr).mul hu').ge
  (by norm_num;omega:m+3≤ m+↑(2:ℕ)*m) (by norm_num;omega))
 exact t.approx (by linear_combination h.r)
lemma approx_n (hm:2 < m) (h:Domain v (m-1) L' s p)
  (ht:At v (3:F) 2):Cl v (s^2-p) 3 3:=by
 exact ((h.disc.mono (show 3≤2*(m-1) by omega)).add
  (ht.ge.mul h.nearP.high)).approx (by ring)
lemma approx_n_last (ht:At v (3:F) 2) (hδ:At v δ 0)
  (ha:At v a 0) (hu:Cl v u (3*a) 3)
  (hQ:Cl v Q 1 1) (g:Domain v 1 L' s p)
  (eq:3*Q^2*(s^2-4*p)+u^2*gram H δ L' s p=0)
  (he:Cl v (gram H δ L' s p) (1+δ^2) 1):
  Cl v (s^2-p) (3*(1-a^2*(1+δ^2))) 3:=by
 let G:=gram H δ L' s p
 have hQ₂:=hQ.square (At.one v) (by decide)
 have hu₂:Cl v (u^2) ((3*a)^2) 5:=by
  simpa only [sq,show (3:ℤ)+3-1=5 by decide] using hu.prod hu (ht.mul ha) (ht.mul ha)
 have hh:Hi v G 0:=
  ((he.high.mono (show (0:ℤ)≤1 by decide)).add ((At.one v).ge.add (hδ.pow 2).ge)).of_eq (by dsimp [G];ring)
 have h₁:Hi v (3*(Q^2-1^2)*(s^2-4*p)) 5:=(ht.ge.mul hQ₂.high).mul g.disc
 have h₂:Hi v ((u^2-(3*a)^2)*G) 5:=hu₂.high.mul hh
 have h₃:Hi v ((3*a)^2*(G-(1+δ^2))) 5:=((ht.mul ha).pow 2).ge.mul he.high
 have h₄:Hi v (3*3*(p-1)) 5:=(ht.mul ht).ge.mul g.nearP.high
 refine (((h₄.sub h₁).sub h₂).sub h₃).of_factor ?_ ht (by decide)
 dsimp [G];linear_combination eq
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P u d p H s N Q R' L' a:F} {m:ℤ}
set_option maxHeartbeats 750000 in
lemma pole (ht:At v (3:F) 2) (hδ:At v δ 0) (hH:At v H 2)
  (hρ:At v ρ 1) (hm:2≤ m) (hu:At v u m) (hp:At v p (m-1))
  (hs:Hi v s (m-1)) (hQ:Hi v Q (m-1)) (hn:At v (s^2-p) (m-1)) (hT:Hi v (s^3-3*p*s) 3)
  (hr:R*Q*ρ=-u*(s^2-p)) (pair:Pair H (δ^2) R L s p):
  At v R (-2):=by
 have h₁:=At.one v
 have he:=(hu.neg.mul hn).of_eq hr
 obtain ⟨l,hl⟩:=exactOrZero v (show R≠0 from fun e => he.nz (by simp [e]))
 have hle:=he.bound ((hl.ge.mul hQ).mul hρ.ge)
 have h₀:2*L=(s^3-3*p*s)*(1-R^2)-2*H*R^2:=by linear_combination -pair.sum
 have h₂:0 > l:=by
  by_contra! hg
  have huS:Hi v (s^3-3*p*s) (2*m-1):=(hs.pow 3).minus ((ht.mul hp).ge.mul hs) (by norm_num;omega) (by omega)
  have hz:=h₁.ge.sub ((hl.pow 2).ge.mono (show 0≤↑(2:ℕ)*l by norm_num;omega))
  have hL:Hi v L (l+1):=by
   have hh:=(huS.mul hz).minus ((ht.two.mul hH).ge.mul (hl.pow 2).ge)
    (by omega:l+1≤2*m-1+0) (by norm_num;omega)
   exact hh.of_factor (by rw [mul_comm,h₀]) ht.two (by omega)
  have hD:=((hδ.pow 2).mul (hl.pow 2))
  have hh:=hD.sub (hL.pow 2) (by norm_num)
  have hn':Hi v (δ^2*R^2-L^2) (↑(3:ℕ)*(m-1)+0):=
   (((hp.pow 3).ge.mul hz).neg).of_eq (by linear_combination -pair.product)
  have:=hh.bound hn'
  norm_num at this;omega
 have hz:=((hl.pow 2).neg.add h₁.ge (by norm_num;omega)).of_eq
  (show 1-R^2= -(R^2)+1 by ring)
 have hx:=(((ht.two.mul hH).mul (hl.pow 2)).neg.add (hT.mul hz.ge)
  (by omega)).of_eq (show 2*L= _ from by rw [h₀];ring)
 rw [mul_comm] at hx
 have hL:=hx.of_mul ht.two
 have hD:=((hδ.pow 2).mul (hl.pow 2)).add ((hp.pow 3).ge.mul hz.ge) (by norm_num;omega)
 have hL':=hD.of_eq (show L^2=_ by linear_combination pair.product)
 have:=hL'.eq (hL.pow 2)
 norm_num at this
 exact hl.change (by omega)
lemma pole_congr (ht:At v (3:F) 2) (hδ:At v δ 0) (hH:At v H 2)
  (hp:Hi v p 2) (hs:Hi v s 2)
  (hr:At v R (-2)) (pair:Pair H (δ^2) R L s p):
  Cl v ((L/R)^2) (δ^2) 6∧Cl v (L/R^2) (-H) 6:=by
 have hh:=(At.one v).div (hr.pow 2)
 have hu:At v (1/R^2-1) 0:=(val_sum hh.ge (At.one v).neg (by norm_num)).of_eq (by ring)
 have h₀:(L/R)^2-δ^2=p^3*(1/R^2-1):=by
  field_simp [hr.nz]
  linear_combination pair.product
 have h₁:(L/R^2- -H)*2=(s^3-3*p*s)*(1/R^2-1):=by
  field_simp [hr.nz]
  linear_combination -pair.sum
 refine ⟨?_,?_⟩
 ·exact ((hp.pow 3).mul hu.ge).approx h₀
 ·have h₃:Hi v (s^3-3*p*s) 6:=(hs.pow 3).sub ((ht.ge.mul hp).mul hs)
  exact (h₃.mul hu.ge).of_factor h₁ ht.two (by decide)
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P u d p H s N Q R' L' a z:F} {n:ℕ}
def Direction (v:Pl F) (δ a z:F):Prop:=
 At v a 0∧Cl v ((a*(1-a^2*(1+δ^2)))^2) z 1
lemma Direction.neg (h:Direction v δ a z):Direction v δ (-a) z:=by
 unfold Direction
 simp only [neg_sq,neg_mul]
 exact ⟨h.1.neg,h.2⟩
lemma direction_step (ht:At v (3:F) 2) (hρ:At v ρ 1)
  (ha:At v a 0) (hu:At v u (n:ℤ))
  (hQ:Cl v Q 1 1) (hr:R'*Q*ρ= -u*N)
  (hx:Cl v R (ρ^(n+2)*a) (↑n+3))
  (he:Cl v R (3*u) (↑n+3)) (hn:Cl v N 3 3):
  Cl v R' (ρ^(n+1)*(-a)) (↑n+2):=by
 have hz:=(hx.symm.trans he).high
 have h₁:Hi v (ρ^(n+2)*a* (Q-1)) (↑n+3):=
  (((hρ.pow _).mul ha).ge.mul hQ.high).mono (by push_cast;omega)
 have h₂:=(hu.ge.mul hn.high)
 refine ((h₁.add hz).sub h₂).of_factor ?_ ((hQ.unit (At.one v) (by decide)).mul hρ) (by omega)
 rw [pow_succ ρ (n+1)];linear_combination hr
lemma direction_end (ht:At v (3:F) 2) (hρ:At v ρ 1)
  (hρ':ρ^2=-3)
  (hz:At v z 0) (ha:Direction v δ a z) (hQ:Cl v Q 1 1) (hr:R'*Q*ρ= -u*N)
  (hu:Cl v u (3*a) 3)
  (hn:Cl v N (3*(1-a^2*(1+δ^2))) 3):
  ∃ w:F,At v w 0∧Cl v (w^2) z 1∧Cl v R' (ρ^3*w) 4:=by
 let b:=1-a^2*(1+δ^2)
 have hw:=ha.2.unit hz (by decide)
 have hb:At v b 0:=by
  obtain ⟨l,hl⟩:=exactOrZero v (show b≠0 from fun e =>
   hw.nz (by change (a*b)^2=0;rw [e];ring))
  have:=hw.eq ((ha.1.mul hl).pow 2)
  norm_num at this;exact hl.change (by omega)
 refine ⟨-(a*b),(ha.1.mul hb).neg,by rw [neg_sq];exact ha.2,?_⟩
 have h₁:Hi v (ρ^4*(a*b)*(Q-1)) 5:=
  ((hρ.pow _).mul (ha.1.mul hb)).ge.mul hQ.high
 have h₂:Cl v (u*N) (3*a*(3*b)) 5:=
  (hu.prod hn (ht.mul ha.1) (ht.mul hb)).mono (by decide)
 refine (h₁.sub h₂.high).of_factor ?_ ((hQ.unit (At.one v) (by decide)).mul hρ) (by decide)
 have en:ρ^4=9:=by rw [show ρ^4=(ρ^2)^2 by ring,hρ'];ring
 linear_combination hr+a*b*en
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R L S P Z Y X B x y z:F} {b:Bool}
def Cube (x:F):Prop:=∃ w,w^3=x
def InvBy (σ:F ≃+* F) (b:Bool) (x:F):=σ x=if b then x⁻¹ else x
structure Involutions (σ τ:F ≃+* F):Prop where
 s:Function.Involutive σ
 t:Function.Involutive τ
 st:Function.Commute σ τ
lemma project_cube (inv:Involutions σ τ) {a:Bool} (hx:x≠0)
  (hs:InvBy σ a x) (ht:InvBy τ b x) (hc:Cube x):
  ∃ u:F,u^3=x∧InvBy σ a u∧InvBy τ b u:=by
 obtain ⟨w,rfl⟩:=hc
 have hw:w≠0:=fun e => hx (by rw [e];ring)
 let y:=if a then w/σ w else w*σ w
 have hn:y≠0:=by unfold y;split <;> simp [hw]
 have h₁:y^3=(w^3)^2:=by
  unfold y;unfold InvBy at hs
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte,map_pow] at hs ⊢
  ·rw [mul_pow,hs,sq]
  ·rw [div_pow,hs,div_inv_eq_mul,sq]
 have h₂:InvBy σ a y:=by
  unfold y InvBy
  cases a <;> simp [inv.s w,mul_comm]
 have h₃:InvBy σ a (τ y):=by
  unfold InvBy at h₂ ⊢
  rw [inv.st y,h₂];split <;> simp
 let z:=if b then y/τ y else y*τ y
 have h₄:z^3=(w^3)^2*(w^3)^2:=by
  have ht':(τ y)^3= (if b then (w^3)⁻¹ else w^3)^2:=by
   rw [←map_pow,h₁,map_pow,ht]
  unfold z;cases b <;> simp [mul_pow,div_pow,ht',h₁,div_inv_eq_mul]
 have h₅:InvBy σ a z:=by
  unfold z;unfold InvBy at h₂ h₃ ⊢
  cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte,map_mul,map_div₀,
   h₂,h₃,map_inv₀,mul_inv_rev,div_inv_eq_mul,inv_div,inv_inv,inv_div_inv,div_eq_mul_inv,mul_comm]
 have h₆:InvBy τ b z:=by
  unfold z InvBy;cases b <;> simp [inv.t y,mul_comm]
 refine ⟨z/w^3,?_,?_,?_⟩
 ·rw [div_pow,h₄];field_simp
 ·unfold InvBy at hs h₅ ⊢
  rw [map_div₀,h₅,hs]
  cases a <;> simp [div_eq_mul_inv,mul_comm]
 ·unfold InvBy at ht h₆ ⊢
  rw [map_div₀,h₆,ht]
  cases b <;> simp [div_eq_mul_inv,mul_comm]
lemma affine_pair {H:F} (h:Pair H (δ^2) R L S P) (hr:1-R≠0) (hr':1+R≠0)
  (hp:P≠0) (he:X=(1+R)/(1-R)) (hf:Y=(L+δ*R)/(1-R))
  (hg:Z=(L-δ*R)/(1-R)):Aff δ ((H+δ)/2) X Y Z S P:=by
 have hn:=(div_ne_zero hr' hr)
 rw [←he] at hn
 obtain ⟨a,b,c⟩:=coordinate_system (X:=X) (Y:=Y) (Z:=Z) h
  (by rw [he,mul_div_cancel₀ _ hr]) (by rw [hf,mul_div_cancel₀ _ hr]) (by rw [hg,mul_div_cancel₀ _ hr]) hr
 have hh:=mul_ne_zero hn (pow_ne_zero 3 hp)
 rw [←a] at hh
 exact ⟨hn,left_ne_zero_of_mul hh,right_ne_zero_of_mul hh,hp,a,b,c⟩
lemma affine_sym (h:Symmetry σ τ δ ρ)
  (hr:Rational σ τ b R L S P) (he:X=(1+R)/(1-R)) (hf:B=(L+δ*R)/(L-δ*R)):
  InvBy σ false X∧InvBy τ b X∧InvBy σ true B∧InvBy τ b B:=by
 subst X B
 cases b <;> simp [InvBy,hr.sr.1,hr.sr.2,hr.fl.fst,hr.fl.snd,h.sd,h.td,sub_neg_eq_add,←sub_eq_add_neg]
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R U ω:F} {b:Bool} {m:ℤ}
lemma deep_factor {x y z:F} (p:Hi v (x*y*z) 4) (hx:Hi v x 1)
  (hy:Hi v y 1) (hz:Hi v z 1):Hi v x 2∨Hi v y 2∨Hi v z 2:=by
 rcases hx.split with e|e
 ·rcases hy.split with f|f
  ·rcases hz.split with g|g
   ·have:=((e.mul f).mul g).bound p;omega
   ·exact .inr (.inr g)
  ·exact .inr (.inl f)
 ·exact .inl e
lemma select_unit (h3:At v (3:F) 2) (par:∀ {x:F} {i:ℤ},τ x=x→At v x i→Even i)
  (ho:ω^2+ω+1=0) (hs:σ ω=ω) (ht:τ ω=ω⁻¹)
  (hm:2≤ m) (hr:At v R (m+2))
  (hx:(1-R)*U^3=1+R) (su:InvBy σ false U) (tu:InvBy τ b U):
  ∃ u:F,(1-R)*u^3=1+R∧σ u=u∧InvBy τ b u∧At v (u-1) m:=by
 have hne:=(At.one v).sub hr.ge (by omega)
 have hu:At v (U^3-1) (m+2):=by
  exact (h3.two.mul hr).of_factor (by linear_combination hx) hne (by omega)
 have closeU (u:F) (he:u^3=U^3):Hi v (u-1) 1:=by
  apply cube_congr h3 (At.one v)
  rw [he,one_pow];exact hu.ge.mono (by omega)
 have get (u:F) (he:u^3=U^3) (hσ:σ u=u) (hτ:InvBy τ b u)
   (hn:Hi v (u-1) 2):(1-R)*u^3=1+R∧σ u=u∧InvBy τ b u∧At v (u-1) m:=by
  refine ⟨by rwa [he],hσ,hτ,?_⟩
  obtain ⟨i,hi⟩:=exactOrZero v (show u-1≠0 from by
   intro e;apply hu.nz;rw [←he,sub_eq_zero.mp e];ring)
  have hv:=cube_valuation (hi.bound hn) h3 (At.one v) hi
  rw [one_pow,he] at hv
  exact hi.change (by have:=hv.eq hu;omega)
 have hm':σ U=U:=su
 cases b
 ·refine ⟨U,get U rfl hm' tu ?_⟩
  rcases (closeU _ rfl).split with h|h
  ·have h₁:τ U=U:=tu
   have:=par (by rw [map_sub,h₁,map_one]) h
   obtain ⟨k,hk⟩:=this;omega
  ·exact h
 ·have hω:ω^3=1:=by linear_combination (ω-1)*ho
  have h₁:(ω*U)^3=U^3:=by rw [mul_pow,hω,one_mul]
  have h₂:(ω^2*U)^3=U^3:=by rw [mul_pow,←pow_mul,mul_comm (2:ℕ),pow_mul,hω,one_pow,one_mul]
  have h₃:(U-1)*(ω*U-1)*(ω^2*U-1)=U^3-1:=by
   linear_combination (U^3-U^2)*hω+(U-U^2)*ho
  have hh:=hu.ge.mono (show 4≤ m+2 by omega)
  rw [←h₃] at hh
  have hτ:τ U=U⁻¹:=tu
  rcases deep_factor hh (closeU _ rfl) (closeU _ h₁) (closeU _ h₂) with e|e|e
  ·exact ⟨U,get U rfl hm' tu e⟩
  ·exact ⟨_,get _ h₁ (by rw [map_mul,hs,hm']) (by simp [InvBy,hτ,ht,mul_comm]) e⟩
  ·exact ⟨_,get _ h₂ (by rw [map_mul,map_pow,hs,hm']) (by simp [InvBy,hτ,ht,mul_comm]) e⟩
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P w J:F}
def NoRoot (v:Pl F) (δ:F):Prop:=
 ∀ z:F,Hi v z 0→¬ Cl v (z^3-z) δ 1
lemma tip_exclusion (ht:At v (3:F) 2) (hρ:At v ρ 1) (hρ':ρ^2= -3)
  (hδ:At v δ 0) (hn:NoRoot v δ)
  (g:Domain v 1 L S P) (hw:At v w 0) (hw':Cl v (w^2) 1 1)
  (hr:Cl v R (ρ^3*w) 4)
  (hj:(L-δ*R)*J^3=L+δ*R):False:=by
 have h₁:=At.one v
 have hR:At v R 3:=hr.atVal ((hρ.pow 3).mul hw) (by decide)
 have hD:=g.atL.sub (hδ.mul hR).ge (by decide)
 have hh:At v (J^3-1) 3:=
  ((ht.two.mul hδ).mul hR).of_factor (by linear_combination hj) hD (by decide)
 have hJ:=cube_congr (x:=J) ht h₁ (by rw [one_pow];exact hh.ge.mono (by decide))
 let z:=(J-1)/ρ
 have hz:Hi v z 0:=hJ.high.div hρ
 have he:J=1+ρ*z:=by dsimp [z];rw [mul_div_cancel₀ _ hρ.nz];ring
 let t:=z^3-z
 have ht₀:Hi v t 0:=(hz.pow 3).sub hz
 have hE:ρ^3*t=J^3-1-3*ρ^2*z^2:=by
  rw [he];dsimp [t];linear_combination -ρ*z*hρ'
 have h₂:Cl v (L*t) (2*δ*w) 1:=by
  have h₃:Hi v (L*(3*ρ^2*z^2)) 4:=g.atL.ge.mul ((ht.ge.mul (hρ.pow 2).ge).mul (hz.pow 2))
  have h₄:=(((hδ.mul hR).mul hh).ge.mono (show (4:ℤ)≤0+3+3 by decide))
  have h₅:Hi v (2*δ*(R-ρ^3*w)) 4:=(ht.two.mul hδ).ge.mul hr.high
  refine ((h₄.sub h₃).add h₅).of_factor ?_ (hρ.pow 3) (by decide)
  linear_combination L*hE+hj
 have hl:Cl v (L^2) 1 1:=by
  have hs:=g.nearL.square g.unit.neg (by decide)
  rw [neg_sq] at hs;exact hs.trans (g.square (by decide) ht)
 let c:=-(L*w)
 have hc:At v c 0:=(g.atL.mul hw).neg
 have hc₂:Cl v (c^2) 1 1:=by
  dsimp [c];rw [neg_sq,mul_pow]
  simpa using hl.mul hw' (g.atL.pow 2).ge h₁.ge
 have h₆:Cl v (t*c) δ 1:=by
  have h₃:=h₂.high.mul hw.ge
  have h₄:=(ht.two.mul hδ).ge.mul hw'.high
  have h₅:=(ht.mul hδ).ge.mono (show (1:ℤ)≤2+0 by decide)
  exact ((h₃.neg.sub h₄).sub h₅).approx (by dsimp [c];ring)
 apply hn (z*c) (hz.mul hc.ge)
 apply Cl.trans _ h₆
 exact (((hz.pow 3).mul hc.ge).mul hc₂.high).approx (by dsimp [t];ring)
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P w J d:F}
def ShiftCube (ρ X:F):Prop:=
 ∃ d:F,(d=0∨d=1∨d= -1)∧∃ u:F,X*(1-ρ^3*d)=(1+ρ^3*d)*u^3
set_option maxHeartbeats 1000000 in
lemma shift_exclusion (ht:At v (3:F) 2) (hρ:At v ρ 1) (hρ':ρ^2= -3)
  (hn:∀ d:F,d=0∨d=1∨d= -1→NoRoot v (w-d))
  (hw:At v w 0) (hr:Cl v R (ρ^3*w) 4)
  (h:ShiftCube ρ ((1+R)/(1-R))):False:=by
 have h₁:=At.one v
 have hR:At v R 3:=hr.atVal ((hρ.pow 3).mul hw) (by decide)
 obtain ⟨d,hd,u,hu⟩:=h
 have hd':Hi v d 0:=by rcases hd with rfl|rfl|rfl;exact Hi.zero _ _;exact h₁.ge;exact h₁.neg.ge
 have hd₁:Hi v (ρ^3*d) 3:=(hρ.pow 3).ge.mul hd'
 have hD:=h₁.sub hR.ge (by decide)
 have hE:=h₁.add hd₁ (by decide)
 have he:(1+R)*(1-ρ^3*d)=(1-R)*(1+ρ^3*d)*u^3:=by
  field_simp [hD.nz] at hu
  linear_combination hu
 have hh:Hi v (u^3-1) 3:=
  (ht.two.ge.mul (hR.ge.sub hd₁)).of_factor (by linear_combination -he) (hD.mul hE) (by decide)
 have hJ:=cube_congr (x:=u) ht h₁ (by rw [one_pow];exact hh.mono (by decide))
 let z:=(u-1)/ρ
 have hz:Hi v z 0:=hJ.high.div hρ
 have hzu:u=1+ρ*z:=by dsimp [z];rw [mul_div_cancel₀ _ hρ.nz];ring
 let t:=z^3-z
 have ht₀:Hi v t 0:=(hz.pow 3).sub hz
 have hT:ρ^3*t=u^3-1-3*ρ^2*z^2:=by
  rw [hzu];dsimp [t];linear_combination -ρ*z*hρ'
 have hA:Hi v ((1-R)*(1+ρ^3*d)-1) 3:=
  ((hd₁.sub hR.ge).sub ((hR.ge.mul hd₁).mono (by decide))).of_eq (by ring)
 have hB:Hi v (3*ρ^2*z^2) 4:=(ht.ge.mul (hρ.pow 2).ge).mul (hz.pow 2)
 have hC:Hi v (3*(R-ρ^3*d)) 4:=(ht.ge.mul (hR.ge.sub hd₁)).mono (by decide)
 apply hn d hd (-z) hz.neg
 refine (((((hA.mul hh).mono (by decide:(4:ℤ)≤3+3)).add hB).sub hC).add hr.high).of_factor ?_
  (hρ.pow 3) (by decide)
 change ((-z)^3 - -z - (w-d))*ρ^3=_
 dsimp [t] at hT
 linear_combination he - hT
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R L S P Z Y X B x y z H:F} {b:Bool}
structure Sieve (σ τ:F ≃+* F) (v:Pl F) (H δ ρ:F):Prop where
 sym:Symmetry σ τ δ ρ
 invol:Involutions σ τ
 h3:At v 3 2
 hδ:At v δ 0
 hH:At v H 2
 hρ:At v ρ 1
 sq:ρ^2=-3
 par:∀ {x:F} {i:ℤ},τ x=x→At v x i→Even i
 no:NoRoot v δ
 noShift:∀ {w:F},Cl v (w^2) (δ^4) 1→
  ∀ d:F,d=0∨d=1∨d= -1→NoRoot v (w-d)
 localCube:∀ {X Y Z S P:F} {b:Bool},
  Aff δ ((H+δ)/2) X Y Z S P→
  InvBy σ false X→InvBy τ b X→InvBy σ true (Y/Z)→InvBy τ b (Y/Z)→
  Cl v X 1 3→Cl v (Y/Z) 1 3→
  ShiftCube ρ X∧(Cl v X 1 4→Cl v (Y/Z) 1 4→Cube X∧Cube (Y/Z))
 exceptionalClass:∀ {X Y Z S P w:F},
  Aff δ ((H+δ)/2) X Y Z S P→
  InvBy σ true (Y/Z)→InvBy τ false (Y/Z)→
  (Cube (w/(Y/Z))∨Cube (w*(Y/Z)))→
  Cl v w (4*δ^4/(H^2-δ^2)) 4→False
lemma Sieve.get (c:Sieve σ τ v H δ ρ) (pair:Pair H (δ^2) R L S P)
  (rat:Rational σ τ b R L S P)
  (hr:Hi v R 3) (hl:At v L 0) (hp:At v P 0):
  ShiftCube ρ ((1+R)/(1-R))∧
  (Hi v R 4→∃ U J,Roots σ τ b δ R L U J):=by
 let X:=(1+R)/(1-R)
 let Y:=(L+δ*R)/(1-R)
 let Z:=(L-δ*R)/(1-R)
 have h₁:=At.one v
 have ht:=c.h3.two
 have hu:=h₁.sub hr (by decide)
 have hv:=h₁.add hr (by decide)
 have hz:=hl.sub (c.hδ.ge.mul hr) (by decide)
 have aff:Aff δ ((H+δ)/2) X Y Z S P:=affine_pair pair hu.nz hv.nz hp.nz rfl rfl rfl
 have e:Y/Z=(L+δ*R)/(L-δ*R):=by dsimp [Y,Z];field_simp [hu.nz,hz.nz]
 obtain ⟨s,t,q,r⟩:=affine_sym c.sym rat (show X=_ from rfl) e
 have hx (i:ℤ) (hr:Hi v R i):Cl v X 1 i:=by
  exact (ht.ge.mul hr).of_factor (by dsimp [X];rw [sub_mul,div_mul_cancel₀ _ hu.nz];ring)
   hu (by omega)
 have hB (i:ℤ) (hr:Hi v R i):Cl v (Y/Z) 1 i:=by
  rw [e]
  exact ((ht.mul c.hδ).ge.mul hr).of_factor (by rw [sub_mul,div_mul_cancel₀ _ hz.nz];ring)
   hz (by omega)
 obtain ⟨hx₁,imp⟩:=c.localCube aff s t q r (hx 3 hr) (hB 3 hr)
 refine ⟨hx₁,fun h => ?_⟩
 obtain ⟨cx,cb⟩:=imp (hx 4 h) (hB 4 h)
 obtain ⟨U,hU,hU₁,hU₂⟩:=project_cube c.invol aff.nx s t cx
 obtain ⟨J,hJ,hJ₁,hJ₂⟩:=project_cube c.invol (div_ne_zero aff.ny aff.nz) q r cb
 refine ⟨U,J,⟨?_,?_,hU₁,hU₂,hJ₁,hJ₂⟩⟩
 ·rw [hU];exact mul_div_cancel₀ _ hu.nz
 ·rw [hJ,e,mul_div_cancel₀ _ hz.nz]
lemma Sieve.roots (c:Sieve σ τ v H δ ρ) {i:ℤ} (pair:Pair H (δ^2) R L S P)
  (rat:Rational σ τ b R L S P) (hi:2≤ i)
  (hr:At v R (i+2)) (hl:At v L 0) (hp:At v P 0):
  ∃ U J,Roots σ τ b δ R L U J∧At v (U-1) i:=by
 obtain ⟨U,J,h⟩:=(c.get pair rat (hr.ge.mono (by omega)) hl hp).2 (hr.ge.mono (by omega))
 let ω:=(ρ-1)/2
 have e:ω^2+ω+1=0:=by dsimp [ω];linear_combination c.sq/4
 have hs:σ ω=ω:=by simp [ω,map_ofNat,c.sym.sr]
 have ht:τ ω=ω⁻¹:=by
  apply eq_inv_of_mul_eq_one_left
  simp only [ω,map_div₀,map_ofNat,map_sub,map_one,c.sym.tr]
  linear_combination -c.sq/4
 obtain ⟨u,hu,hs',ht',hv⟩:=select_unit (b:=b) c.h3 c.par e hs ht hi hr h.cubeX h.su h.tu
 exact ⟨u,J,⟨hu,h.cubeB,hs',ht',h.sj,h.tj⟩,hv⟩
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R L S P H x t:F}
lemma sign_choice (ht:At v (2:F) 0) (hδ:At v δ 0)
  (h:Cl v (x^2) (δ^2) 6):Cl v x δ 6∨Cl v x (-δ) 6:=by
 have hx:=h.unit ((hδ.pow 2).change (by norm_num)) (by decide)
 have hxx:Hi v x 0:=Hi.of_pow hx.ge (by norm_num)
 rcases (hxx.sub hδ.ge).split with h₁|h₁
 ·right;exact h.high.of_factor (by ring) h₁ (by decide)
 ·have h₂:At v (x+δ) 0:=
   ((ht.mul hδ).add h₁ (by decide)).of_eq (by ring)
  left;exact h.high.of_factor (by ring) h₂ (by decide)
lemma cross_close {a b c d:F} (hb:At v b 0) (hd:At v d 0)
  (hc:At v c 0) (h₁:Cl v a c 6) (h₂:Cl v b d 6):
  Cl v (a/b) (c/d) 4:=by
 have hh:Hi v ((a-c)*d-c*(b-d)) 6:=
  (h₁.high.mul hd.ge).sub (hc.ge.mul h₂.high)
 exact hh.of_factor (by field_simp [hb.nz,hd.nz];ring) (hb.mul hd) (by decide)
lemma pole_test (ht:At v (3:F) 2) (hd:At v δ 0) (hh:At v H 2)
  (hu:At v t 2) (hc:Cl v (x^2) (δ^2) 6)
  (he:Cl v (x*t) (-H) 6) (h:Cl v x δ 6):
  Cl v ((x+δ)^2/(t^2-1)) (4*δ^4/(H^2-δ^2)) 4:=by
 have h₁:=At.one v
 have hd':At v (δ^2) 0:=(hd.pow 2).change (by norm_num)
 have hb:At v (t^2-1) 0:=(val_sum (hu.pow 2).ge h₁.neg (by norm_num)).of_eq (by ring)
 have hD:At v (H^2-δ^2) 0:=(val_sum (hh.pow 2).ge hd'.neg (by norm_num)).of_eq (by ring)
 have hz:Cl v ((x+δ)^2*δ^2) (4*δ^4) 6:=by
  have h₂:Cl v (x+δ) (2*δ) 6:=h.high.approx (by ring)
  exact ((h₂.square (ht.two.mul hd) (by decide)).high.mul hd'.ge).approx (by ring)
 have hw:Cl v ((t^2-1)*δ^2) (H^2-δ^2) 6:=by
  have hx:At v (x*t) 2:=he.atVal hh.neg (by decide)
  have h₀:=he.high.mul (hx.ge.add hh.neg.ge)
  exact (h₀.minus (hc.high.mul (hu.pow 2).ge) (by decide:(6:ℤ)≤6+2)
   (by norm_num)).approx (by ring)
 rw [←mul_div_mul_right _ _ hd'.nz]
 exact cross_close (hb.mul hd') hD ((ht.four.mul (hd.pow 4)).change (by norm_num)) hz hw
set_option maxHeartbeats 1400000 in
lemma Sieve.reject (c:Sieve σ τ v H δ ρ) (pair:Pair H (δ^2) R L S P)
  (rat:Rational σ τ false R L S P)
  (hr:At v R (-2)) (hp:Hi v P 2) (hs:Hi v S 2) (np:P≠0):False:=by
 have h₁:=At.one v
 have hm:1-R≠0:=((val_sum h₁.ge hr.neg (by decide)).of_eq (show 1-R=1+ -R by ring)).nz
 have hn:=(val_sum h₁.ge hr (by decide)).nz
 let X:=(1+R)/(1-R)
 let Y:=(L+δ*R)/(1-R)
 let Z:=(L-δ*R)/(1-R)
 have aff:Aff δ ((H+δ)/2) X Y Z S P:=affine_pair pair hm hn np rfl rfl rfl
 have e:Y/Z=(L+δ*R)/(L-δ*R):=by dsimp [Y,Z];rw [div_div_div_cancel_right₀ hm]
 obtain ⟨_,_,q,r⟩:=affine_sym c.sym rat (show X=_ from rfl) e
 have hB:L-δ*R≠0:=fun f => aff.nz (by simp [Z,f])
 have hA:L+δ*R≠0:=fun f => aff.ny (by simp [Y,f])
 obtain ⟨hx,hz⟩:=pole_congr c.h3 c.hδ c.hH hp hs hr pair
 have he:Cl v (L/R*(1/R)) (-H) 6:=by rw [show L/R*(1/R)=L/R^2 by ring];exact hz
 have hY:At v (1/R) 2:=h₁.div hr
 have hQ:(1/R)^2-1≠0:=by
  exact ((val_sum (hY.pow 2).ge h₁.neg (by norm_num)).of_eq (show (1/R)^2-1=(1/R)^2+ -1 by ring)).nz
 have hq:1-R^2≠0:=by rw [show 1-R^2=(1-R)*(1+R) by ring];exact mul_ne_zero hm hn
 have aa:(L/R+δ)^2/((1/R)^2-1)=Y^2/X:=by
  dsimp [Y,X];field_simp [hr.nz,hq,hm,hn];ring
 have bb:(L/R+ -δ)^2/((1/R)^2-1)=Z^2/X:=by
  dsimp [Z,X];field_simp [hr.nz,hq,hm,hn];ring
 rcases sign_choice c.h3.two c.hδ hx with hx'|hx'
 ·have hcl:=pole_test c.h3 c.hδ c.hH hY hx he hx'
  rw [aa] at hcl
  refine c.exceptionalClass aff q r ?_ hcl
  left;refine ⟨P,?_⟩
  rw [show Y^2/X/(Y/Z)=Y*Z/X by field_simp [aff.nx,aff.ny,aff.nz],aff.prod]
  field_simp [aff.nx]
 ·have hcl:=pole_test c.h3 c.hδ.neg c.hH hY (by rwa [neg_sq]) he hx'
  rw [bb,neg_sq,show (-δ)^4=δ^4 by ring] at hcl
  refine c.exceptionalClass aff q r ?_ hcl
  right;refine ⟨P,?_⟩
  rw [show Z^2/X*(Y/Z)=Y*Z/X by field_simp [aff.nx,aff.nz],aff.prod]
  field_simp [aff.nx]
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R L S P u d p J H s R' L' a:F} {n:ℕ} {b:Bool}
structure Criteria (σ τ:F ≃+* F) (v:Pl F) (H δ ρ:F):Prop where
 sym:Symmetry σ τ δ ρ
 h3:At v 3 2
 hδ:At v δ 0
 hH:At v H 2
 hρ:At v ρ 1
 sq:ρ^2=-3
 par:∀ {x:F} {i:ℤ},τ x=x→At v x i→Even i
 roots:∀ {R L S P:F} {b:Bool} {i:ℤ},
  Pair H (δ^2) R L S P→Rational σ τ b R L S P→
  2≤ i→At v R (i+2)→At v L 0→At v P 0→
  ∃ U J,Roots σ τ b δ R L U J∧At v (U-1) i
 far:∀ {R L S P:F},Pair H (δ^2) R L S P→Rational σ τ false R L S P→
  At v R (-2)→Hi v P 2→Hi v S 2→P≠0→False
structure Extracted (σ τ:F ≃+* F) (b:Bool) (H δ R L S P u d p s:F):Prop where
 inv:Inverse H δ R L S P u d p s
 witness:∃ U V W:F,
  (1-R)*U^3=1+R∧(1-R)*V^3=L+δ*R∧(1-R)*W^3=L-δ*R∧V*W=P*U∧
  σ U=U∧τ U=(if b then U⁻¹ else U)∧σ V=W∧τ V=(if b then W/U else V)∧
  u*(U+1)=U-1∧d*(U+1)=V+W∧p*(V-W)=δ*(U-1)∧
  S*(1-u^2)= -((3+u^2)*s+4*d)∧U≠0∧U+1≠0∧V≠W
set_option maxHeartbeats 1600000 in
lemma findInverse (c:Criteria σ τ v H δ ρ) (g:Domain v n L S P)
  (pair:Pair H (δ^2) R L S P) (rat:Rational σ τ b R L S P)
  (hn:2≤ n) (hr:At v R (↑n+2)):
  ∃ u d p s,Inverse H δ R L S P u d p s∧
   Signed σ τ b u∧Fixed σ τ d∧Fixed σ τ p∧Fixed σ τ s∧At v u n∧Extracted σ τ b H δ R L S P u d p s:=by
 obtain ⟨U,J,roots,hU⟩:=c.roots pair rat (by omega) hr g.atL g.atP
 have hr₁:=((At.one v).sub hr.ge (by omega)).nz
 have hr₂:=((At.one v).add hr.ge (by omega)).nz
 have hu:=(Cl.atVal (show Cl v U 1 n from hU.ge) (At.one v) (by omega))
 have hw:=(c.h3.two.add hU.ge (by omega)).of_eq (show U+1=2+(U-1) by ring)
 obtain ⟨V,W,hv,hw',hpr,hj,hne,hvn,hwn⟩:=build_factors pair roots hr₁ hr₂ g.atP.nz c.hδ.nz hr.nz
 let u:=(U-1)/(U+1)
 let d:=(V+W)/(U+1)
 let p:=δ*(U-1)/(V-W)
 let s:=-(S*(1-u^2)+4*d)/(3+u^2)
 obtain ⟨su,fd,fp,un,pn,h₁,h₂,h₃,sv,tv⟩:=build_coordinates roots rat.fp c.sym rat.fl rat.sr hr₁ hr₂ hv hw'
  g.atP.nz c.hδ.nz hu.nz (by rw [add_comm];exact hw.nz) (sub_ne_zero.mp hU.nz)
  hvn hwn hne hj hpr (show u=_ from rfl) (show d=_ from rfl) (show p=_ from rfl)
 have u₀:At v u n:=(hU.div hw).change (by omega)
 have hnz:=(c.h3.add (u₀.pow 2).ge (by norm_num;omega)).nz
 have h₄:S*(1-u^2)=-((3+u^2)*s+4*d):=by
  dsimp [s];rw [mul_div_cancel₀ _ hnz];ring
 obtain ⟨e₁,e₂,e₃,e₄⟩:=root_coordinates roots.cubeX hv hw' hpr c.hδ.nz rfl un h₁ h₂ h₃ pn hr₁
 refine ⟨u,d,p,s,⟨e₁,e₂,e₃,e₄,h₄,prepare_division pair e₁ e₄ e₃ h₄ hnz⟩,
  su,fd,fp,⟨?_,?_⟩,u₀,?_⟩
 ·dsimp only [s];simp only [map_div₀,map_mul,map_pow,map_one,map_neg,map_add,map_ofNat,
   map_sub,rat.fs.fst,fd.fst,su.1]
 ·dsimp only [s];simp only [map_div₀,map_mul,map_pow,map_one,map_neg,map_add,map_ofNat,
   map_sub,rat.fs.snd,fd.snd,su.2,ite_pow,neg_sq,ite_self]
 ·exact ⟨⟨e₁,e₂,e₃,e₄,h₄,prepare_division pair e₁ e₄ e₃ h₄ hnz⟩,U,V,W,roots.cubeX,hv,hw',hpr,roots.su,roots.tu,sv,tv,
   div_mul_cancel₀ _ hw.nz,div_mul_cancel₀ _ hw.nz,div_mul_cancel₀ _ (sub_ne_zero.mpr hne),h₄,hu.nz,hw.nz,hne⟩
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ H:F}
lemma Sieve.criteria (c:Sieve σ τ v H δ ρ):Criteria σ τ v H δ ρ:=by
 exact ⟨c.sym,c.h3,c.hδ,c.hH,c.hρ,c.sq,c.par,c.roots,c.reject⟩
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R L S P u d p J H s R' L' a z:F} {n:ℕ} {b:Bool}
def Chain (σ τ:F ≃+* F) (v:Pl F) (H δ ρ z:F):
  ℕ→Bool→F→F→F→F→Prop
 | 0,b,R,L,S,P => Pair H (δ^2) R L S P∧Rational σ τ b R L S P∧
   Domain v 1 L S P∧∃ w:F,At v w 0∧Cl v (w^2) z 1∧Cl v R (ρ^3*w) 4
 | n+1,b,R,L,S,P => (Pair H (δ^2) R L S P∧Rational σ τ b R L S P∧
   R≠0∧1+R≠0∧P≠0)∧∃ u d p s R' L',
   Extracted σ τ b H δ R L S P u d p s∧
   R'*(2*d*s+p+s^2)*ρ= -u*(s^2-p)∧
   L'*(2*d*s+p+s^2)= -p*(d*p+d*s^2+2*p*s)∧
   2*d*s+p+s^2≠0∧Chain σ τ v H δ ρ z n (!b) R' L' s p
set_option maxHeartbeats 2000000 in
theorem descent (c:Criteria σ τ v H δ ρ) (g:Domain v n L S P)
  (pair:Pair H (δ^2) R L S P) (rat:Rational σ τ b R L S P)
  (hn:2≤ n) (hz:At v z 0) (ha:Direction v δ a z)
  (hr:Cl v R (ρ^(n+2)*a) (↑n+3)):
  Chain σ τ v H δ ρ z (n-1) b R L S P:=by
 induction n using Nat.strong_induction_on generalizing a b R L S P with
 | h n ih =>
  have hm:(2:ℤ)≤ n:=by omega
  have hR:At v R (↑n+2):=
   hr.atVal (((c.hρ.pow _).mul ha.1).change (by push_cast;omega)) (by omega)
  obtain ⟨u,d,p,s,h,su,fd,fp,fs,hu,et⟩:=findInverse c g pair rat hn hR
  obtain ⟨casesP,hd⟩:=integral_inverse h g hm c.h3 c.hδ hu
  let Q:=2*d*s+p+s^2
  let N:=s^2-p
  let R':=-(u*(s^2-p))/((2*d*s+p+s^2)*ρ)
  let L':=-p*(d*p+d*s^2+2*p*s)/(2*d*s+p+s^2)
  have rat':Rational σ τ (!b) R' L' s p:=step_field c.sym su fd fp fs rfl rfl
  have rel (hq:Q≠0):R'*Q*ρ= -u*(s^2-p)∧
    L'*Q= -p*(d*p+d*s^2+2*p*s)∧Pair H (δ^2) R' L' s p:=by
   have h₁:R'*Q*ρ= -u*(s^2-p):=by
    rw [mul_assoc,neg_mul];exact div_mul_cancel₀ _ (mul_ne_zero hq c.hρ.nz)
   have h₂:L'*Q= -p*(d*p+d*s^2+2*p*s):=div_mul_cancel₀ _ hq
   exact ⟨h₁,h₂,division c.sq h.e h.f hq h₁ h₂⟩
  rcases casesP with hp|hp
  ·obtain ⟨hp',hs,hq⟩:=regular h g hm c.h3 c.hδ hu hd hp
   have hQ:=hq.unit (At.one v) (by decide)
   obtain ⟨h₁,h₂,pair'⟩:=rel hQ.nz
   have hs0:=hs.unit g.unit.neg (by decide)
   have hss:Cl v (s^2) 1 1:=by
    have hh:=hs.square g.unit.neg (by decide)
    rw [neg_sq] at hh
    exact hh.trans (g.square (by omega) c.h3)
   have hu':Hi v R' 1:=by
    have h₃:=hu.neg.ge.mul (((hs0.pow 2).ge.mono (show (0:ℤ)≤↑(2:ℕ)*0 by norm_num)).sub hp.ge)
    exact h₃.of_factor ((mul_assoc _ _ _).symm.trans h₁) (hQ.mul c.hρ) (by omega)
   have h₄:=discriminant h.e h.f h₂
   obtain ⟨g',hG⟩:=derive_domain c.h3 c.hδ c.hH hm hu hQ hs0 hss hp' hu' pair' h₄
   have hru:=approx_u h hm c.h3 hu hR
   rw [show n-1=n-2+1 by omega,Chain]
   refine ⟨⟨pair,rat,hR.nz,((At.one v).add hR.ge (by omega)).nz,g.atP.nz⟩,u,d,p,s,R',L',et,h₁,h₂,hQ.nz,?_⟩
   rcases hn.eq_or_lt with he|he
   ·subst n
    norm_num at g' hr hru
    have hwu:Cl v u (3*a) 3:=by
     have h₅:=hru.symm.trans hr
     have h₆:ρ^4=9:=by rw [show ρ^4=(ρ^2)^2 by ring,c.sq];ring
     rw [h₆] at h₅
     exact h₅.high.of_factor (by ring) c.h3 (by decide)
    have hN:=approx_n_last c.h3 c.hδ ha.1 hwu hq g' h₄ hG
    obtain ⟨w,hw,hw',hw''⟩:=direction_end c.h3 c.hρ c.sq hz ha hq h₁ hwu hN
    rw [show 2-2=0 by decide,Chain]
    exact ⟨pair',rat',g',w,hw,hw',hw''⟩
   ·have hN:=approx_n (by omega:(2:ℤ) < n) g' c.h3
    have hdir:=direction_step c.h3 c.hρ ha.1 hu hq h₁ hr hru hN
    have e:(↑(n-1):ℤ)=↑n-1:=by omega
    rw [show n-2=n-1-1 by omega]
    refine ih (n-1) (by omega) ?_ pair' rat' (by omega) ha.neg ?_
    ·rwa [e]
    ·rwa [e,show n-1+2=n+1 by omega,show (n:ℤ)-1+3=↑n+2 by omega]
  ·obtain ⟨hs,hN,hq,hT⟩:=exceptional h g hm c.h3 hu hd hp
   have hh:At v (s^3-3*p*s+2*H) 2:=
    val_sum hT (c.h3.two.mul c.hH) (by decide)
   have hQ:=h.nonzero hh.nz hN.nz hu.nz
   obtain ⟨h₁,_,pair'⟩:=rel hQ
   have hr':=pole c.h3 c.hδ c.hH c.hρ hm hu hp hs hq hN hT h₁ pair'
   have hpar:=c.par fp.snd hp
   have hn':(2:ℤ)≤(n:ℤ)-1:=by rcases hpar with ⟨a,ha⟩;omega
   have hb:b=true:=by
    by_contra he
    have hy:=c.par (show τ R=R by rw [rat.sr.2];simp [he]) hR
    obtain ⟨r,er⟩:=hy
    obtain ⟨t,et⟩:=hpar
    omega
   subst b
   exact (c.far pair' rat' hr' (hp.ge.mono hn') (hs.mono hn') hp.nz).elim
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ H R L S P:F} {b:Bool}
theorem Sieve.reject_dir (c:Sieve σ τ v H δ ρ)
  (n:ℕ) (ch:Chain σ τ v H δ ρ (δ^4) n b R L S P):False:=by
 induction n generalizing b R L S P with
 | succ n ih =>
  rw [Chain] at ch
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩:=ch
  exact ih h
 | zero =>
  rw [Chain] at ch
  obtain ⟨pair,rat,g,w,hw,hw',hr⟩:=ch
  have hR:At v R 3:=hr.atVal ((c.hρ.pow 3).mul hw) (by decide)
  exact shift_exclusion c.h3 c.hρ c.sq (c.noShift hw') hw hr
   (c.get pair rat hR.ge g.atL g.atP).1
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ R L S P u d p J H s R' L' a j k:F} {n:ℕ} {b:Bool}
structure Data (σ τ:F ≃+* F) (a j k ρ:F):Prop where
 sum:a+j+k=5
 prod:a*j*k=7
 middle:a*j+a*k+j*k=9
 fa:Fixed σ τ a
 sj:σ j=k
 sk:σ k=j
 tj:τ j=j
 tk:τ k=k
 sr:σ ρ=ρ
 tr:τ ρ= -ρ
 sq:ρ^2= -3
lemma Data.minimal (e:Data σ τ a j k ρ):a^3-5*a^2+9*a-7=0:=by
 linear_combination a^2*e.sum - a*e.middle+e.prod
lemma Data.direction (e:Data σ τ a j k ρ) (ha:At v a 0)
  (ht:At v (3:F) 2):Direction v ((j-k)/a) a 1:=by
 have hh:a*(1-a^2*(1+((j-k)/a)^2))=14-6*a:=by
  rw [div_pow,mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 ha.nz)]
  linear_combination -(a*(a+j+k+5))*e.sum+2*a*e.middle+2*e.prod
 have h:Cl v (14-6*a) (-1) 1:=
  ((ht.ge.mul ((show Hi v (5:F) 0 by simpa using Hi.nat v 5).sub
  (ht.two.ge.mul ha.ge))).mono (show (1:ℤ)≤2+0 by decide)).approx (by ring)
 refine ⟨ha,?_⟩
 rw [hh]
 simpa using h.square (At.one v).neg (by decide)
def Short (σ τ:F ≃+* F) (v:Pl F) (H δ ρ a j k:F):Prop:=
 ∀ (x:ℕ) (P:F) (n:ℕ),0 < x→2≤ n→ n≤4→At v (x:F) (↑n+2)→
  Fixed σ τ P→P^3*(1-a*x)=(1-j*x)*(1-k*x)→
  Chain σ τ v H δ ρ 1 (n-1) false ((-a*x)/(2-a*x))
   ((2-(j+k)*x)/(2-a*x)) (1+P) P→False

-- 深层初值先平移，浅层初值保留整数条件，在 2 和 47 上方筛选。
def Translate (σ τ:F ≃+* F) (v:Pl F) (H δ ρ a j k:F):Prop:=
 ∀ (x:ℕ) (P:F) (n:ℕ),6≤ n→At v (x:F) (↑n+2)→
  Fixed σ τ P→P^3*(1-a*x)=(1-j*x)*(1-k*x)→Cl v P 1 n→
  ∃ (m:ℕ) (R L S P' b:F),2≤ m∧Domain v m L S P'∧Pair H (δ^2) R L S P'∧
   Rational σ τ false R L S P'∧Direction v δ b (δ^4)∧Cl v R (ρ^(m+2)*b) (↑m+3)
set_option maxHeartbeats 1400000 in
lemma avoid_cube (f:Sieve σ τ v H δ ρ) (e:Data σ τ a j k ρ)
  (ha:At v a 0) (hj:At v j 0) (hk:At v k 0)
  (hH:H=(2*j*k-a*(j+k))/a^2) (hδ:δ=(j-k)/a)
  (sh:Short σ τ v H δ ρ a j k) (tr:Translate σ τ v H δ ρ a j k)
  (i:ℕ) (hi:0 < i) {x y U:F} (ix:x=i) (fx:Fixed σ τ x) (fy:Fixed σ τ y) (fu:Fixed σ τ U)
  (hcu:U^3=1-a*x)
  (h:7*x^3-9*x^2+5*x-1=y^3)
  (hn:2≤ n) (hx:At v x (↑n+2))
  (hsign:Cl v x (ρ^(n+2)) (↑n+3)∨Cl v x (-(ρ^(n+2))) (↑n+3)):False:=by
 have c:=f.criteria
 have h₁:=At.one v
 have h₀:=c.h3.two
 have htt:=h₁.sub (ha.mul hx).ge (by omega)
 have hxx:=h₀.sub (ha.mul hx).ge (by omega)
 have hu:U≠0:=fun hu => htt.nz (by rw [←hcu,hu];ring)
 let P:=-y/U^2
 let R:=(-a*x)/(2-a*x)
 let L:=(2-(j+k)*x)/(2-a*x)
 have hp:P^3*(1-a*x)=(1-j*x)*(1-k*x):=
  admissible hcu htt.nz (div_mul_cancel₀ _ (pow_ne_zero 2 hu)) e.sum e.middle e.prod h
 have pair:Pair H (δ^2) R L (1+P) P:=by
  rw [hH,hδ];exact first_pair ha.nz hxx.nz hp
 have fP:Fixed σ τ P:=by
  constructor <;> simp [P,fy.fst,fy.snd,fu.fst,fu.snd]
 have frat:Rational σ τ false R L (1+P) P:=by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,fP⟩
  all_goals simp [map_ofNat,R,L,fx.fst,fx.snd,e.fa.fst,e.fa.snd,e.sj,e.sk,e.tk,e.tj,
   fP.fst,fP.snd,add_comm]
 have hc:Cl v (P^3) (1^3) (↑n+2):=by
  have he:(P^3-1^3)*(1-a*x)=((a-j-k)+j*k*x)*x:=by linear_combination hp
  exact (((ha.ge.sub hj.ge).sub hk.ge).add (((hj.mul hk).mul hx).ge.mono (by omega)) |>.mul hx.ge).of_factor he htt (by omega)
 have hc':Cl v P 1 n:=by
  by_cases h1:P=1
  ·rw [h1];exact Cl.refl _ _ _
  obtain ⟨l,hl⟩:=exactOrZero v (sub_ne_zero.mpr h1)
  have hpl:=cube_congr c.h3 h₁ (hc.mono (by omega))
  have hl₁:=hl.bound hpl
  obtain ⟨z,hz⟩:=c.par (show τ (P-1)=P-1 by rw [map_sub,fP.snd,map_one]) hl
  have hh:=(cube_valuation (by omega:2≤ l) c.h3 h₁ hl).bound hc
  exact hl.ge.mono (by omega)
 by_cases hsm:n≤4
 case neg =>
  have h6:6≤ n:=by
   obtain ⟨l,hel⟩:=c.par fx.snd hx
   omega
  rw [ix] at hx hp
  obtain ⟨m,A,B,C,D,b,hm,g,hp',hr',hd,hR⟩:=tr i P n h6 hx fP hp hc'
  exact f.reject_dir _ (descent c g hp' hr' hm ((c.hδ.pow 4).change (by norm_num)) hd hR)
 have hg:Domain v n L (1+P) P:=by
  have hs:Cl v (1+P) 2 1:=(hc'.high.mono (by omega:(1:ℤ)≤ n)).approx (by ring)
  have hl:Cl v L 1 1:=by
   have he:(L-1)*(2-a*x)=(a-(j+k))*x:=by dsimp [L];rw [sub_mul,div_mul_cancel₀ _ hxx.nz];ring
   exact ((ha.ge.sub (hj.ge.add hk.ge)).mul hx.ge).of_factor he hxx (by omega)
  refine ⟨hs.unit h₀ (by decide),?_,hc'.mono (by omega),?_⟩
  ·exact ((hl.high.add hs.high).add (c.h3.ge.mono (by decide))).approx (by ring)
  ·exact (hc'.high.pow 2).of_eq (by ring)
 have hR:Cl v R (a*x) (↑n+3):=by
  have he:(R-a*x)*(2-a*x)=a*x*(a*x-3):=by dsimp [R];field_simp [hxx.nz];ring
  exact ((ha.mul hx).ge.mul (((ha.mul hx).ge.mono (by omega:(2:ℤ)≤0+(n+2:ℤ))).sub
   c.h3.ge)).of_factor he hxx (by omega)
 have dir:Direction v δ a 1:=by rw [hδ];exact e.direction ha c.h3
 have short:Chain σ τ v H δ ρ 1 (n-1) false R L (1+P) P→False:=by
  intro h
  dsimp only [R,L] at h
  rw [ix] at hx hp h
  exact sh i P n hi hn hsm hx fP hp h
 apply short
 rcases hsign with hpos|hneg
 ·apply descent c hg pair frat hn (At.one v) dir
  rw [mul_comm (ρ^_)];exact hR.trans ((hpos.left ha.ge).mono (by omega))
 ·apply descent c hg pair frat hn (At.one v) dir.neg
  rw [mul_comm (ρ^_),neg_mul,←mul_neg];exact hR.trans ((hneg.left ha.ge).mono (by omega))
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ a j k:F}
lemma natStart (hρ:At v ρ 1) (hsq:ρ^2=-3) (ht:At v (3:F) 2)
  (x:ℕ) (hx:0 < x) (hx':9∣x):
  ∃ n:ℕ,2≤ n∧At v (x:F) (↑n+2)∧
   (Cl v (x:F) (ρ^(n+2)) (↑n+3)∨Cl v (x:F) (-(ρ^(n+2))) (↑n+3)):=by
 obtain ⟨l,rfl⟩:=hx'
 obtain ⟨r,t,hn,h⟩:=Nat.exists_eq_pow_mul_and_not_dvd (by omega:l≠0) 3 (by decide)
 have e:(9:F)*l=3^(r+2)*t:=by rw [h];push_cast;ring
 have et:Cl v (t:F) 1 1∨Cl v (t:F) (-1) 1:=by
  rcases (show t=3*(t/3)+1∨t+1=3*(t/3+1) by omega) with h|h
  ·left;exact ((ht.ge.mul (Hi.nat v (t/3))).mono (by decide:(1:ℤ)≤2+0)).approx
    (by have hh:(t:F)=3*(↑(t/3:ℕ):F)+1:=by exact_mod_cast h
        linear_combination hh)
  ·right;exact ((ht.ge.mul (Hi.nat v (t/3+1))).mono (by decide:(1:ℤ)≤2+0)).approx
    (by have hh:(t:F)+1=3*(↑(t/3+1:ℕ):F):=by exact_mod_cast h
        linear_combination hh)
 have hatt:At v (t:F) 0:=
  et.elim (fun h => h.unit (At.one v) (by decide)) (fun h => h.unit (At.one v).neg (by decide))
 refine ⟨2*r+2,by omega,?_,?_⟩
 ·push_cast
  rw [e]
  exact ((ht.pow (r+2)).mul hatt).change (by push_cast;omega)
 ·push_cast
  rw [e,show 2*r+2+2=2*(r+2) by omega,pow_mul,hsq,neg_pow]
  have hn':(-1:F)^(r+2)=1∨(-1:F)^(r+2)= -1:=neg_one_pow_eq_or _ _
  have h₁:=ht.pow (r+2)
  rcases et with h|h <;> rcases hn' with h'|h' <;> rw [h']
  ·left;simpa using (h.left h₁.ge).mono (by push_cast;omega:(2:ℤ)*r+2+3≤↑(r+2:ℕ)*(2:ℤ)+1)
  ·right;simpa using (h.left h₁.ge).mono (by push_cast;omega:(2:ℤ)*r+2+3≤↑(r+2:ℕ)*(2:ℤ)+1)
  ·right;simpa using (h.left h₁.ge).mono (by push_cast;omega:(2:ℤ)*r+2+3≤↑(r+2:ℕ)*(2:ℤ)+1)
  ·left;simpa using (h.left h₁.ge).mono (by push_cast;omega:(2:ℤ)*r+2+3≤↑(r+2:ℕ)*(2:ℤ)+1)
end C3D
namespace C3D
open Lc Tri229
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ a j k:F}
lemma evaluate (e:Data σ τ a j k ρ) (i:ℕ) (q:E)
  (he:(cube q).x=i∧(cube q).y=-(i:ℤ)-1∧(cube q).z=(i:ℤ)+1):
  ∃ U:F,Fixed σ τ U∧U^3=1-a*((i:F)+1):=by
 let r:=a^2-3*a+3
 have hr:r^3-r^2-r-1=0:=by
  dsimp [r]
  linear_combination (a^3-4*a^2+6*a-2)*e.minimal
 have hr':1-r+r^2=a:=by
  dsimp [r]
  linear_combination (a-1)*e.minimal
 let ev' (q:E):F:=q.x+q.y*r+q.z*r^2
 have mul' (b c:E):ev' (mul b c)=ev' b*ev' c:=by
  simp only [mul,ev',Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -((b.z:F)*c.y+((b.y:F)+b.z)*c.z+r*b.z*c.z)*hr
 refine ⟨-ev' q,?_,?_⟩
 ·constructor <;> simp [ev',r,map_intCast,map_ofNat,e.fa.fst,e.fa.snd]
 ·rw [neg_pow,show (-1:F)^3= -1 by ring]
  have hq:(ev' q)^3=ev' (cube q):=by rw [cube,mul',mul'];ring
  rw [hq]
  dsimp only [ev']
  rw [he.1,he.2.1,he.2.2]
  push_cast
  linear_combination -((i:F)+1)*hr'
theorem solve (e:Data σ τ a j k ρ)
  (c:Sieve σ τ v ((2*j*k-a*(j+k))/a^2) ((j-k)/a) ρ)
  (ha:At v a 0) (hj:At v j 0) (hk:At v k 0)
  (sh:Short σ τ v ((2*j*k-a*(j+k))/a^2) ((j-k)/a) ρ a j k)
  (tr:Translate σ τ v ((2*j*k-a*(j+k))/a^2) ((j-k)/a) ρ a j k):
  type_of% @OMA.S_oeis_a245621.main:=by
 apply GreedyCube.all_of_last
 intro i y hy hi
 obtain ⟨q,hq⟩:=Tri229.extract_zero i y hy hi
 obtain ⟨U,hu,hU⟩:=evaluate e i q hq
 obtain ⟨n,hn,hx,hs⟩:=natStart c.hρ c.sq c.h3 (i+1) (by omega) (by omega)
 push_cast at hx hs
 have he:7*(i:F)^3+12*(i:F)^2+8*(i:F)+2=(y:F)^3:=by exact_mod_cast hy
 exact avoid_cube c e ha hj hk rfl rfl sh tr (i+1) (by omega)
  (x:=(i:F)+1) (y:=(y:F)) (by simp) (by constructor <;> simp) (by constructor <;> simp)
  hu hU (by linear_combination he) hn hx hs
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ H e z S P R L:F} {n:ℕ}
structure Line (H D e z S P:F):Prop where
 linear:S-2*z=e^2*(S^2-P)*(S^3-3*P*S+2*H)
 const:z^2-P=e^2*((H-S*P)^2+D-H^2-(S^2-P)^2*P)
set_option maxHeartbeats 800000 in
lemma Line.pair (h:Line H (δ^2) e z S P) (hR:R=e*(S^2-P))
  (hL:2*L=(S^3-3*P*S)*(1-R^2)-2*H*R^2):Pair H (δ^2) R L S P:=by
 constructor
 ·have h':4*L^2=((S^3-3*P*S)*(1-R^2)-2*H*R^2)^2:=by rw [←hL];ring
  subst R
  linear_combination h'/4 +
   (S^2-P)^2*(S+2*z-e^2*(S^2-P)*(S^3-3*P*S+2*H))*h.linear/4+(S^2-P)^2*h.const
 ·linear_combination -hL
lemma Line.high_disc (h:Line H (δ^2) e z S P) (he:At v e n) (hH:Hi v H 0)
  (hδ:Hi v δ 0) (hz:Hi v z 0) (hs:Hi v S 0) (hp:Hi v P 0):
  Hi v (S^2-4*P) (2*(n:ℤ)):=by
 have ht:=(high_three v)
 have h₂:Hi v (2:F) 0:=by simpa using Hi.nat v 2
 have h₄:Hi v (4:F) 0:=by simpa using Hi.nat v 4
 have hm:=((hs.pow 2).base (by norm_num)).sub hp
 have hb:=(((hs.pow 3).base (by norm_num)).sub ((ht.mul hp).mul hs)).add (h₂.mul hH)
 have hf:=((((hH.sub (hs.mul hp)).pow 2).base (by norm_num)).add
  ((hδ.pow 2).base (by norm_num))).sub ((hH.pow 2).base (by norm_num))
 have hc:=hf.sub (((hm.pow 2).base (by norm_num)).mul hp)
 have ha:=(((hs.add (h₂.mul hz)).mul hm).mul hb).add (h₄.mul hc)
 refine (((he.pow 2).ge.mul ha).mono (by norm_num:2*(n:ℤ)≤↑(2:ℕ)*(n:ℤ)+0)).of_eq ?_
 linear_combination (S+2*z)*h.linear+4*h.const
def Moved (σ τ:F ≃+* F) (v:Pl F) (H δ ρ:F):Prop:=
 ∃ (m:ℕ) (R L S P b:F),2≤ m∧Domain v m L S P∧Pair H (δ^2) R L S P∧
  Rational σ τ false R L S P∧Direction v δ b (δ^4)∧Cl v R (ρ^(m+2)*b) (↑m+3)
set_option maxHeartbeats 1500000 in
lemma Line.moved (h:Line H (δ^2) e z S P) (hn:2≤ n)
  (he:At v e n) (hb:Cl v (e^2) ((ρ^n)^2) (2*(n:ℤ)+1))
  (hz:Hi v z 0) (hs:Cl v S 2 1) (hp:Cl v P 1 1)
  (h3:At v (3:F) 2) (hH:Hi v H 0) (hδ:At v δ 0)
  (hρ:At v ρ 1) (sq:ρ^2= -3)
  (fe:Fixed σ τ e) (fs:Fixed σ τ S) (fp:Fixed σ τ P) (fh:Fixed σ τ H):
  Moved σ τ v H δ ρ:=by
 let b:=-(e/ρ^n)
 let R:=e*(S^2-P)
 let T:=S^3-3*P*S
 let L:=(T*(1-R^2)-2*H*R^2)/2
 have h₁:=At.one v
 have ht:=h3.two
 have hs':=hs.unit ht (by decide)
 have hp':=hp.unit h₁ (by decide)
 have hd:=h.high_disc he hH hδ.ge hz hs'.ge hp'.ge
 have ha:At v b 0:=(he.div (hρ.pow n)).neg.change (by ring)
 have hb':Cl v (b^2) 1 1:=by
  refine hb.high.of_factor ?_ ((hρ.pow n).pow 2) (by norm_num)
  dsimp [b];field_simp [hρ.nz]
 have hh:Direction v δ b (δ^4):=by
  refine ⟨ha,?_⟩
  have hj:Cl v (1-b^2*(1+δ^2)) (-(δ^2)) 1:=
   (hb'.high.mul (h₁.ge.add ((hδ.pow 2).ge.base (by norm_num)))).neg.approx (by ring)
  have hk:=hj.square ((hδ.pow 2).neg.change (by norm_num)) (by decide)
  have hx:=hb'.mul hk ((ha.pow 2).ge.base (by norm_num))
   (((hδ.pow 2).neg.pow 2).ge.base (by norm_num))
  rwa [mul_pow,show δ^4=1*(-(δ^2))^2 by ring]
 have hN:Cl v (S^2-P) 3 3:=
  ((hd.mono (show (3:ℤ)≤2*(n:ℤ) by omega)).add (h3.ge.mul hp.high)).approx (by ring)
 have hR:Cl v R (ρ^(n+2)*b) (↑n+3):=by
  have hw:ρ^(n+2)*b=e*3:=by dsimp [b];rw [pow_add,sq];field_simp [hρ.nz]
  rw [hw];exact hN.left he.ge
 have hr:=hR.atVal (((hρ.pow _).mul ha).change (show ↑(n+2:ℕ)*1+0=(n:ℤ)+2 by push_cast;ring)) (by omega)
 have hL:2*L=T*(1-R^2)-2*H*R^2:=by dsimp [L];field_simp
 have hT:Cl v T 2 1:=by
  have he':=hs.of_pow hs'.ge ht.ge 3
  exact ((he'.high.sub ((h3.ge.mul hp'.ge).mul hs'.ge |>.mono (by decide))).add
   ((ht.ge.mul h3.ge).mono (by decide))).approx (by dsimp [T];ring)
 have hr':=(hr.pow 2).ge.mono (show (1:ℤ)≤↑(2:ℕ)*((n:ℤ)+2) by norm_num;omega)
 have hl:Cl v L (-S) 1:=by
  have hi:=((hT.unit ht (by decide)).ge.add (ht.ge.mul hH)).mul hr'
  have hj:=(ht.ge.mul hs.high).add ((ht.ge.mul h3.ge).mono (by decide))
  refine ((hT.high.sub hi).add hj).of_factor ?_ ht (by decide)
  linear_combination hL
 refine ⟨n,R,L,S,P,b,hn,⟨hs',hl,hp,hd⟩,h.pair rfl hL,⟨⟨?_,?_⟩,⟨?_,?_⟩,fs,fp⟩,hh,hR⟩
 all_goals simp [R,L,T,map_ofNat,fe.fst,fe.snd,fs.fst,fs.snd,fp.fst,fp.snd,fh.fst,fh.snd]
end C3D
namespace C3D
open Lc IsLocalRing
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {x y:F}
noncomputable def FR (σ τ:F ≃+* F) (v:Pl F):Subring F where
 carrier:={x:F | Fixed σ τ x∧Hi v x 0}
 add_mem':=fun {x y} hx hy => ⟨⟨by rw [map_add,hx.1.fst,hy.1.fst],
  by rw [map_add,hx.1.snd,hy.1.snd]⟩,hx.2.add hy.2⟩
 zero_mem':=⟨⟨map_zero _,map_zero _⟩,Hi.zero _ _⟩
 one_mem':=⟨⟨map_one _,map_one _⟩,(At.one v).ge⟩
 mul_mem':=fun {x y} hx hy => ⟨⟨by rw [map_mul,hx.1.fst,hy.1.fst],
  by rw [map_mul,hx.1.snd,hy.1.snd]⟩,hx.2.mul hy.2⟩
 neg_mem':=fun {x} hx => ⟨⟨by rw [map_neg,hx.1.fst],by rw [map_neg,hx.1.snd]⟩,hx.2.neg⟩
lemma FR.fixed (a:FR σ τ v):Fixed σ τ (a:F):=a.2.1
lemma FR.high (a:FR σ τ v):Hi v (a:F) 0:=a.2.2
lemma FR.unit {a:FR σ τ v} (ha:At v (a:F) 0):IsUnit a:=by
 have he:=FR.fixed a
 have hn:=(At.one v).div ha
 rw [one_div] at hn
 let b:FR σ τ v:=⟨(a:F)⁻¹,⟨by rw [map_inv₀,he.fst],by rw [map_inv₀,he.snd]⟩,hn.ge⟩
 exact isUnit_iff_exists_inv.mpr ⟨b,Subtype.ext (mul_inv_cancel₀ ha.nz)⟩
instance FR.localRing:IsLocalRing (FR σ τ v):=by
 apply of_isUnit_or_isUnit_one_sub_self
 intro a
 rcases (FR.high a).split with h|h
 ·exact .inl (FR.unit h)
 exact .inr (FR.unit ((At.one v).sub h (by decide)))
lemma FR.nonunit {a:FR σ τ v} (ha:Hi v (a:F) 1):
  residue (FR σ τ v) a=0:=by
 by_contra e
 obtain ⟨b,hb⟩:=((residue_ne_zero_iff_isUnit _).mp e).exists_right_inv
 have he:(a:F)*(b:F)=1:=congrArg Subtype.val hb
 have hh:=ha.mul (FR.high b)
 rw [he] at hh
 exact (by have:=(At.one v).bound hh;omega)
lemma FR.close {a b:FR σ τ v}
  (h:residue (FR σ τ v) a=residue (FR σ τ v) b):Cl v (a:F) (b:F) 1:=by
 rcases (FR.high (a-b)).split with e|e
 ·have:=(residue_ne_zero_iff_isUnit _).mpr (FR.unit e)
  rw [map_sub,h,sub_self] at this
  exact (this rfl).elim
 exact e
lemma FR.dvd {a b:FR σ τ v} {i:ℤ}
  (ha:At v (a:F) i) (hb:Hi v (b:F) i):a∣b:=by
 have x₁:=FR.fixed a
 have x₂:=FR.fixed b
 have hh:Hi v ((b:F)/(a:F)) 0:=(hb.div ha).mono (by omega)
 exact ⟨⟨(b:F)/(a:F),⟨by rw [map_div₀,x₁.fst,x₂.fst],by rw [map_div₀,x₁.snd,x₂.snd]⟩,hh⟩,
  Subtype.ext (mul_div_cancel₀ (b:F) ha.nz).symm⟩
end C3D
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
variable {p q r h l k:A[X]}
def Quad (q:A[X]):Prop:=q.Monic∧q.natDegree=2
lemma Quad.map (hq:Quad q) (f:A→+* B):Quad (q.map f):=
 ⟨hq.1.map f,(hq.1.natDegree_map f).trans hq.2⟩
lemma Quad.ne (hq:Quad q):q≠1:=by
 rintro rfl;simpa using hq.2
lemma Quad.eq (hq:Quad q):q=X^2+C (q.coeff 1)*X+C (q.coeff 0):=by
 have hc:q.coeff 2=1:=hq.2▸hq.1.leadingCoeff
 ext n
 match n with
 | 0 => simp
 | 1 => simp [coeff_X_pow]
 | 2 => simp [coeff_X_pow,hc]
 | n+3 => simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < n+3 by rw [hq.2];omega),
   coeff_X_pow]
lemma monic_vanish (hp:p.Monic) (hd:p∣q) (h:q.natDegree < p.natDegree):
  q=0:=by
 rcases hd with ⟨s,rfl⟩
 by_cases h0:s=0
 ·simp [h0]
 rw [hp.natDegree_mul' h0] at h;omega
lemma coprime_lift (f:A→+* B) (fu:∀ x,IsUnit (f x)→IsUnit x)
  (hp:p.Monic) (h:IsCoprime (p.map f) (q.map f)):IsCoprime p q:=by
 rw [←isUnit_resultant_iff_isCoprime hp]
 apply fu
 rw [←resultant_map_map,←hp.natDegree_map f]
 have he:=natDegree_map_le (p:=q) (f:=f)
 obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le he
 rw [hd,resultant_add_right_deg _ _ _ _ _ le_rfl]
 rw [←leadingCoeff,(hp.map f).leadingCoeff,one_pow,one_mul]
 exact (isUnit_resultant_iff_isCoprime (hp.map f)).mpr h
lemma coprime_res [IsLocalRing A] (hp:p.Monic)
  (h:IsCoprime (p.map (residue A)) (q.map (residue A))):IsCoprime p q:=
 coprime_lift _ (fun x hx => (residue_ne_zero_iff_isUnit x).mp hx.ne_zero) hp h
lemma interpolate (hp:Quad p) (hq:Quad q) (hc:IsCoprime p q) (u v:A[X]):
  ∃ h:A[X],h.natDegree≤3∧p∣h-u∧q∣h-v:=by
 obtain ⟨a,b,h⟩:=hc
 let k:=a*p*v+b*q*u
 let l:=k %ₘ (p*q)
 have hm:=hp.1.mul hq.1
 have hd:(p*q).natDegree=4:=by rw [hp.1.natDegree_mul hq.1,hp.2,hq.2]
 have hn:p*q≠1:=by intro he;rw [he,natDegree_one] at hd;contradiction
 have hlt:=natDegree_modByMonic_lt k hm hn
 rw [hd] at hlt
 obtain ⟨m,he⟩:p*q∣l-k:=dvd_modByMonic_sub k (p*q)
 refine ⟨l,Nat.le_of_lt_succ hlt,⟨q*m+a*(v-u),?_⟩,⟨p*m+b*(u-v),?_⟩⟩
 ·dsimp [k] at he;linear_combination he+u*h
 ·dsimp [k] at he;linear_combination he+v*h
lemma unique (hp:Quad p) (hq:Quad q) (hc:IsCoprime p q)
  (hh:h.natDegree≤3) (hl:l.natDegree≤3)
  (ep:p∣h-l) (eq:q∣h-l):h=l:=by
 refine sub_eq_zero.mp (monic_vanish (hp.1.mul hq.1) (hc.mul_dvd ep eq) ?_)
 rw [hp.1.natDegree_mul hq.1,hp.2,hq.2]
 exact lt_of_le_of_lt (natDegree_sub_le_of_le hh hl) (by decide)
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
variable {p q r h l k:A[X]}
def shift (p:A[X]) (a b:A):A[X]:=
 -(X+C (p.coeff 1))*C a - C b
lemma shift_map (p:A[X]) (a b:A) (f:A→+* B):
  (shift p a b).map f=shift (p.map f) (f a) (f b):=by
 simp [shift,coeff_map]
lemma mobius (hp:Quad p) (hq:Quad q) (a b:A):
  (p*shift q a b-q*shift p a b).natDegree≤1:=by
 have he:p*shift q a b-q*shift p a b =
   ((C (q.coeff 0) - C (p.coeff 0))*C a+(C (q.coeff 1) - C (p.coeff 1))*C b)*X +
   ((C (p.coeff 1)*C (q.coeff 0) - C (q.coeff 1)*C (p.coeff 0))*C a +
    (C (q.coeff 0) - C (p.coeff 0))*C b):=by
  unfold shift
  linear_combination (-(X+C (q.coeff 1))*C a-C b)*hp.eq+((X+C (p.coeff 1))*C a+C b)*hq.eq
 rw [he]
 rw [←map_mul C (p.coeff 1),←map_mul C (q.coeff 1),←map_sub C (p.coeff 1*q.coeff 0),
←map_sub C (q.coeff 0),←map_sub C (q.coeff 1),←map_mul,←map_mul,←map_mul,←map_mul,
←map_add,←map_add]
 exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C];decide))
def changeTerm (p q r:A[X]) (a b c d:A):A[X]:=
 q*r*shift p a b+r*p*shift q c d+p*q*shift r (-a-c) (-b-d)
lemma changeTerm.degree (hp:Quad p) (hq:Quad q) (hr:Quad r) (a b c d:A):
  (changeTerm p q r a b c d).natDegree≤3:=by
 rw [show changeTerm p q r a b c d =
  q*(r*shift p a b - p*shift r a b)+p*(r*shift q c d-q*shift r c d)
  by simp only [changeTerm,shift,map_sub,map_neg];ring]
 exact natDegree_add_le_of_le (natDegree_mul_le_of_le hq.2.le (mobius hr hp _ _))
  (natDegree_mul_le_of_le hp.2.le (mobius hr hq _ _))
lemma perturb {R:Type} [CommRing R] {s g u v h p q r f k l:R}
  (hs:s^2=0) (he:h^2-f=k*p*q*r)
  (hl:2*l=k*(q*r*g+r*p*u+p*q*v)):
  (h+s*l)^2-f=k*(p+s*h*g)*(q+s*h*u)*(r+s*h*v):=by
 linear_combination he+s*h*hl +
  (l^2 - k*h^2*(r*g*u+q*g*v+p*u*v+s*h*g*u*v))*hs
lemma perturb_dvd {R:Type} [CommRing R] {s p h g a:R}
  (hs:s^2=0) (ha:p∣a-h*g):p+s*a∣p+s*h*g:=by
 obtain ⟨w,hw⟩:=ha
 refine ⟨1-s*w,?_⟩
 linear_combination -s*hw+a*w*hs
end
end C3D.Ch
namespace C3D.Ch
open Polynomial
noncomputable section
variable {A:Type} [CommRing A] [Nontrivial A]
variable {p q r h l k f P Q U V J H:A[X]} {s a b c d:A}
def vary (p h:A[X]) (s a b:A):A[X]:=
 p+C s*((h*shift p a b) %ₘ p)
lemma vary_dvd (hs:s^2=0) (p h:A[X]) (a b:A):
  vary p h s a b∣p+C s*h*shift p a b:=
 perturb_dvd (by rw [←map_pow,hs,map_zero]) (dvd_modByMonic_sub _ _)
lemma recover (hs:s^2=0) (hp:Quad p) (hP:Quad P)
  (hd:P∣p+C s*h*shift p a b):P=vary p h s a b:=by
 have hx:C s^2=0:=by rw [←map_pow,hs,map_zero]
 have hsp:P∣C s*p:=by
  convert dvd_mul_of_dvd_right hd (C s) using 1
  linear_combination -h*shift p a b*hx
 have he:=dvd_modByMonic_sub (h*shift p a b) p
 have h₁:P∣vary p h s a b:=by
  obtain ⟨w,hw⟩:=he
  convert dvd_add hd (dvd_mul_of_dvd_left hsp w) using 1
  dsimp [vary];linear_combination C s*hw
 apply sub_eq_zero.mp
 apply monic_vanish hP.1 (dvd_sub (dvd_refl P) h₁)
 have h₂:(P-p).natDegree≤1:=by
  rw [show P-p=(C (P.coeff 1)-C (p.coeff 1))*X+(C (P.coeff 0)-C (p.coeff 0))
   by linear_combination hP.eq - hp.eq]
  rw [←map_sub,←map_sub]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
 have h₃:=natDegree_modByMonic_lt (h*shift p a b) hp.1 hp.ne
 rw [hp.2] at h₃
 rw [vary,←sub_sub,hP.2]
 exact lt_of_le_of_lt (natDegree_sub_le_of_le h₂
  ((natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ h₃))) (by decide)
lemma fit (hc:IsCoprime P (U+V)) (hu:P∣U^2-f) (hv:P∣V^2-f):
  P∣U-V:=by
 apply hc.dvd_of_dvd_mul_right
 convert dvd_sub hu hv using 1
 ring
set_option maxHeartbeats 1200000 in
lemma differential (hs:s^2=0)
  (hp:Quad P) (hq:Quad Q) (hr:Quad r) (hj:Quad J)
  (h0:Quad p) (h1:Quad q)
  (hH:H.natDegree≤3) (hh:h.natDegree≤3)
  (hl:2*l=k*changeTerm p q r a b c d)
  (hu:IsUnit k) (hh':l.natDegree≤3)
  (he:h^2-f=k*p*q*r) (hP:P=vary p h s a b) (hQ:Q=vary q h s c d)
  (h₁:P∣H^2-f) (h₂:Q∣H^2-f) (h₃:J∣H^2-f)
  (cpq:IsCoprime P Q) (cp:IsCoprime P (H+(h+C s*l)))
  (cq:IsCoprime Q (H+(h+C s*l))) (cj:IsCoprime J (p+C s*h*shift p a b))
  (cj':IsCoprime J (q+C s*h*shift q c d)):
  H=h+C s*l∧J=vary r h s (-a-c) (-b-d):=by
 have he':=perturb (show C s ^2=0 by rw [←map_pow,hs,map_zero]) he
  (show 2*l=k*(q*r*shift p a b+r*p*shift q c d+p*q*shift r (-a-c) (-b-d)) from hl)
 have hd:(h+C s*l).natDegree≤3:=
  natDegree_add_le_of_le hh ((natDegree_C_mul_le _ _).trans hh')
 have h₄:H=h+C s*l:=by
  apply unique hp hq cpq hH hd
  ·apply fit cp h₁
   rw [he',hP]
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (vary_dvd hs p h a b) _) _) _
  ·apply fit cq h₂
   rw [he',hQ]
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (vary_dvd hs q h c d) _) _
 refine ⟨h₄,recover hs hr hj ?_⟩
 rw [h₄,he'] at h₃
 have hk':IsCoprime J k:=by
  obtain ⟨x,hx⟩:=hu.exists_left_inv
  exact ⟨0,x,by rw [zero_mul,zero_add,hx]⟩
 exact ((hk'.mul_right cj).mul_right cj').dvd_of_dvd_mul_left h₃
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [Nontrivial A]
variable {p q r h l k f:A[X]}
lemma normalize {z:A} (hp:Quad p) (hq:Quad q)
  (df:f.natDegree≤6) (ef:f.coeff 6=z) (hz:IsUnit z)
  (hf:p*q∣f):∃ r,Quad r∧f=C z*p*q*r:=by
 obtain ⟨u,hu⟩:=hz.exists_left_inv
 have hff:(C u*f).natDegree≤6:=(natDegree_C_mul_le _ _).trans df
 have hfe:(C u*f).coeff 6=1:=by rw [coeff_C_mul,ef,hu]
 have hm:=monic_of_natDegree_le_of_coeff_eq_one 6 hff hfe
 have hd:(C u*f).natDegree=6:=
  natDegree_eq_of_le_of_coeff_ne_zero hff (by rw [hfe];exact one_ne_zero)
 obtain ⟨r,hr⟩:=dvd_mul_of_dvd_right hf (C u)
 rw [hr] at hd hm
 have hM:=hp.1.mul hq.1
 rw [hM.natDegree_mul' (right_ne_zero_of_mul hm.ne_zero),hp.1.natDegree_mul hq.1,hp.2,hq.2] at hd
 have hm':=Monic.of_mul_monic_left hM hm
 refine ⟨r,⟨hm',by omega⟩,?_⟩
 rw [mul_assoc,mul_assoc,←mul_assoc p,←hr,←mul_assoc,←map_mul,mul_comm z u,hu,map_one,one_mul]
lemma residual (hp:Quad p) (hq:Quad q) (hf:f.natDegree≤6)
  (hh:h.natDegree≤3) (u:IsUnit (h.coeff 3 ^2 - f.coeff 6))
  (ep:p∣h^2-f) (eq:q∣h^2-f) (cp:IsCoprime p q):
  ∃ r,Quad r∧h^2-f=C (h.coeff 3 ^2 - f.coeff 6)*p*q*r:=by
 apply normalize hp hq _ _ u (cp.mul_dvd ep eq)
 ·rw [sq];exact natDegree_sub_le_of_le (natDegree_mul_le_of_le hh hh) hf
 ·rw [coeff_sub,sq,sq,show 6=3+3 by rfl,coeff_mul_add_eq_of_natDegree_le hh hh]
lemma coeff_factor {z:A} (hp:Quad p) (hq:Quad q) (hr:Quad r)
  (hh:h.natDegree≤3) (he:h^2-f=C z*p*q*r):
  h.coeff 3 ^2 - f.coeff 6=z:=by
 have hm:=(hp.1.mul hq.1).mul hr.1
 have hd:(p*q*r).natDegree=6:=by
  rw [(hp.1.mul hq.1).natDegree_mul hr.1,hp.1.natDegree_mul hq.1,hp.2,hq.2,hr.2]
 have hv:(p*q*r).coeff 6=1:=hd▸hm.leadingCoeff
 have e:=congrArg (fun w:A[X] => w.coeff 6) he
 rw [mul_assoc (C z),mul_assoc (C z),coeff_C_mul,hv,mul_one,coeff_sub,sq,
  show 6=3+3 by rfl,coeff_mul_add_eq_of_natDegree_le hh hh] at e
 rw [sq];exact e
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
variable {p q r h l k f P Q U V J H:A[X]} {s a b c d z:A}
structure Tri (f h p q r:A[X]) (z:A):Prop where
 ph:Quad p
 qh:Quad q
 rh:Quad r
 df:f.natDegree≤6
 dh:h.natDegree≤3
 unit:IsUnit z
 two:IsUnit (2:A)
 rel:h^2-f=C z*p*q*r
 pq:IsCoprime p q
 qr:IsCoprime q r
 rp:IsCoprime r p
 cp:IsCoprime p h
 cq:IsCoprime q h
 cr:IsCoprime r h
lemma Tri.rot (t:Tri f h p q r z):Tri f h q r p z:=
 ⟨t.qh,t.rh,t.ph,t.df,t.dh,t.unit,t.two,by rw [t.rel];ring,t.qr,t.rp,t.pq,t.cq,t.cr,t.cp⟩
lemma Tri.symm (t:Tri f h p q r z):Tri f h q p r z:=
 ⟨t.qh,t.ph,t.rh,t.df,t.dh,t.unit,t.two,by rw [t.rel];ring,t.pq.symm,t.rp.symm,t.qr.symm,
  t.cq,t.cp,t.cr⟩
lemma Tri.correction (t:Tri f h p q r z) (a b c d:A):
  ∃ l:A[X],l.natDegree≤3∧2*l=C z*changeTerm p q r a b c d:=by
 obtain ⟨u,hu⟩:=t.two.exists_right_inv
 refine ⟨C (u*z)*changeTerm p q r a b c d,
  (natDegree_C_mul_le _ _).trans (changeTerm.degree t.ph t.qh t.rh _ _ _ _),?_⟩
 rw [←mul_assoc,show (2:A[X])=C 2 by rw [map_ofNat],←map_mul,←mul_assoc,hu,one_mul]
lemma Tri.red (t:Tri f h p q r z) (φ:A→+* B):
  Tri (f.map φ) (h.map φ) (p.map φ) (q.map φ) (r.map φ) (φ z):=by
 refine ⟨t.ph.map φ,t.qh.map φ,t.rh.map φ,natDegree_map_le.trans t.df,
  natDegree_map_le.trans t.dh,t.unit.map φ,by simpa only [map_ofNat] using t.two.map φ,?_,
  t.pq.map (mapRingHom φ),t.qr.map (mapRingHom φ),t.rp.map (mapRingHom φ),
  t.cp.map (mapRingHom φ),t.cq.map (mapRingHom φ),t.cr.map (mapRingHom φ)⟩
 simpa using congrArg (Polynomial.map φ) t.rel
lemma Tri.cancel (t:Tri f h p q r z)
  (hr:J∣h^2-f) (hJ:Quad J) (hK:h^2-f=C z*p*q*J):
  J=r:=by
 have hu:=t.unit.map (C:A→+* A[X])
 have e:p*q*J=p*q*r:=by
  apply hu.mul_right_inj.mp
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,←hK,t.rel]
 apply sub_eq_zero.mp;rw [←(t.ph.1.mul t.qh.1).mul_right_eq_zero_iff,mul_sub,e,sub_self]
variable [IsLocalRing A]
def Jet (f h p:A[X]) (π:A→+* B) (s a b:A):Prop:=
 ∃ P U:A[X],Quad P∧P∣U^2-f∧P.map (residue A)=p.map (residue A)∧
  U.map (residue A)=h.map (residue A)∧
  P.map π=vary (p.map π) (h.map π) (π s) (π a) (π b)
lemma Tri.const (t:Tri f h p q r z) (π:A→+* B) (s:A):
  Jet f h p π s 0 0:=by
 refine ⟨p,h,t.ph,?_,rfl,rfl,by simp [vary,shift]⟩
 rw [t.rel]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
lemma Tri.interpolate (t:Tri f h p q r z)
  (hP:Quad P) (hQ:Quad Q) (dp:P∣U^2-f) (dq:Q∣V^2-f)
  (ep:P.map (residue A)=p.map (residue A)) (eq:Q.map (residue A)=q.map (residue A))
  (eu:U.map (residue A)=h.map (residue A)) (ev:V.map (residue A)=h.map (residue A)):
  ∃ H J:A[X],H.natDegree≤3∧H.map (residue A)=h.map (residue A)∧
   P∣H^2-f∧Q∣H^2-f∧Quad J∧J∣H^2-f∧J.map (residue A)=r.map (residue A):=by
 have t₀:=t.red (residue A)
 have hc:IsCoprime P Q:=coprime_res hP.1 (by rw [ep,eq];exact t₀.pq)
 obtain ⟨H,hH,hu,hv⟩:=Ch.interpolate hP hQ hc U V
 have he:H.map (residue A)=h.map (residue A):=by
  apply unique t₀.ph t₀.qh t₀.pq (natDegree_map_le.trans hH) t₀.dh
  ·rw [←ep,←eu,←Polynomial.map_sub];exact Polynomial.map_dvd _ hu
  ·rw [←eq,←ev,←Polynomial.map_sub];exact Polynomial.map_dvd _ hv
 have ez:residue A (H.coeff 3 ^2-f.coeff 6)=residue A z:=by
  have ha:=coeff_factor t₀.ph t₀.qh t₀.rh t₀.dh t₀.rel
  rw [←he] at ha
  simpa [coeff_map] using ha
 have hz:IsUnit (H.coeff 3 ^2-f.coeff 6):=
  (residue_ne_zero_iff_isUnit _).mp (by rw [ez];exact t₀.unit.ne_zero)
 have h₁:P∣H^2-f:=by
  rw [show H^2-f=(H-U)*(H+U)+(U^2-f) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) dp
 have h₂:Q∣H^2-f:=by
  rw [show H^2-f=(H-V)*(H+V)+(V^2-f) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hv _) dq
 obtain ⟨J,hJ,hk⟩:=residual hP hQ t.df hH hz h₁ h₂ hc
 have h₃:J∣H^2-f:=by rw [hk];exact dvd_mul_left _ _
 refine ⟨H,J,hH,he,h₁,h₂,hJ,h₃,?_⟩
 have hk':=congrArg (Polynomial.map (residue A)) hk
 simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,he,ez,ep,eq] at hk'
 apply t₀.cancel _ (hJ.map _) hk'
 rw [hk'];exact dvd_mul_left _ _
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
variable {p q r h l k f P Q U V J H:A[X]} {s a b c d z:A} {π:A→+* B}
lemma map_cp (hp:Quad p) (φ:A→+* B)
  (hc:IsCoprime (p.map (residue A)) (q.map (residue A))):
  IsCoprime (p.map φ) (q.map φ):=(coprime_res hp.1 hc).map (mapRingHom φ)
lemma sum_cp (hp:Quad P) (φ:A→+* B) (hs:residue A s=0)
  (ht:IsUnit (2:A)) (hc:IsCoprime p h)
  (ep:P.map (residue A)=p.map (residue A)) (eh:H.map (residue A)=h.map (residue A)):
  IsCoprime (P.map φ) (H.map φ+(h.map φ+C (φ s)*l.map φ)):=by
 rw [←Polynomial.map_C,←Polynomial.map_mul,←Polynomial.map_add,←Polynomial.map_add]
 refine map_cp hp _ ?_
 rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hs,map_zero,
  zero_mul,add_zero,ep,eh,←two_mul]
 have hu:IsUnit (2:(ResidueField A)[X]):=by simpa only [map_ofNat] using ht.map ((C (R:=ResidueField A)).comp (residue A))
 obtain ⟨u,he⟩:=hu.exists_left_inv
 exact IsCoprime.mul_right ⟨0,u,by rw [zero_mul,zero_add,he]⟩ (hc.map (mapRingHom (residue A)))
lemma other_cp (hj:Quad J) (φ:A→+* B) (hs:residue A s=0)
  (ep:J.map (residue A)=r.map (residue A)) (hc:IsCoprime r p) (h:A[X]) (a b:A):
  IsCoprime (J.map φ)
   (p.map φ+C (φ s)*h.map φ*shift (p.map φ) (φ a) (φ b)):=by
 rw [←shift_map,←Polynomial.map_C,←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_add]
 apply map_cp hj
 rw [ep,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,hs,map_zero,zero_mul,zero_mul,add_zero]
 exact hc.map (mapRingHom (residue A))
lemma factor_map (φ:A→+* B) (e:P∣H^2-f):P.map φ∣(H.map φ)^2-f.map φ:=by
 rw [←Polynomial.map_pow,←Polynomial.map_sub]
 exact Polynomial.map_dvd φ e
set_option maxHeartbeats 1000000 in
lemma Tri.add (t:Tri f h p q r z) (hs:residue A s=0) (hs':(π s)^2=0)
  (x:Jet f h p π s a b) (y:Jet f h q π s c d):
  Jet f h r π s (-a-c) (-b-d):=by
 obtain ⟨P,U,hP,dp,ep,eu,mp⟩:=x
 obtain ⟨Q,V,hQ,dq,eq,ev,mq⟩:=y
 obtain ⟨H,J,hH,eh,h₁,h₂,h₃,h₄,ej⟩:=t.interpolate hP hQ dp dq ep eq eu ev
 obtain ⟨l,hl,el⟩:=t.correction a b c d
 refine ⟨J,H,h₃,h₄,ej,eh,?_⟩
 have t':=t.red π
 have el':2*l.map π=C (π z)*changeTerm (p.map π) (q.map π) (r.map π)
   (π a) (π b) (π c) (π d):=by
  simpa only [changeTerm,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_ofNat,
   Polynomial.map_C,shift_map,map_sub,map_neg] using congrArg (Polynomial.map π) el
 have cp:IsCoprime (P.map π) (Q.map π):=
  map_cp hP π (by rw [ep,eq];exact (t.red _).pq)
 rw [map_sub,map_sub,map_neg,map_neg]
 exact (differential hs' (hP.map π) (hQ.map π) t'.rh (h₃.map π)
  t'.ph t'.qh (natDegree_map_le.trans hH) t'.dh el' (t'.unit.map C) (natDegree_map_le.trans hl)
  t'.rel mp mq (factor_map π h₁) (factor_map π h₂) (factor_map π h₄) cp
  (sum_cp hP π hs t.two t.cp ep eh) (sum_cp hQ π hs t.two t.cq eq eh)
  (other_cp h₃ π hs ej t.rp h a b) (other_cp h₃ π hs ej t.qr.symm h c d)).2
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
variable {p q r h l k f P Q U V J H:A[X]} {s a b c d z:A} {π:A→+* B}
lemma shift_coord (hp:Quad p) (hc:IsCoprime p h) (w:A[X]):
  ∃ u v:A,p∣w-h*shift p u v:=by
 obtain ⟨i,j,e⟩:=hc
 have hd:=natDegree_modByMonic_lt (j*w) hp.1 hp.ne
 rw [hp.2] at hd
 obtain ⟨u,v,he⟩:=exists_eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ hd)
 obtain ⟨t,ht⟩:=dvd_modByMonic_sub (j*w) p
 rw [he] at ht
 refine ⟨-u,p.coeff 1*u-v,i*w-h*t,?_⟩
 simp only [shift,map_mul,map_neg,map_sub]
 linear_combination -h*ht - w*e
def Motion (f h p:A[X]) (s a b:A):Prop:=
 ∃ P U:A[X],Quad P∧P∣U^2-f∧P.map (residue A)=p.map (residue A)∧
  U.map (residue A)=h.map (residue A)∧
  p∣P-p-C s*h*shift p a b
lemma Motion.jet (x:Motion f h p s a b) (hp:Quad p) (π:A→+* B):
  Jet f h p π s a b:=by
 obtain ⟨P,U,hP,hU,ep,eu,dp⟩:=x
 refine ⟨P,U,hP,hU,ep,eu,?_⟩
 have hx:=dvd_mul_of_dvd_left (dvd_modByMonic_sub (h*shift p a b) p) (C s)
 have hy:p∣P-vary p h s a b:=by
  convert dvd_sub dp hx using 1
  dsimp [vary];ring
 have hd:(P-p).natDegree≤1:=by
  rw [show P-p=(C (P.coeff 1)-C (p.coeff 1))*X+(C (P.coeff 0)-C (p.coeff 0))
   by linear_combination hP.eq - hp.eq]
  rw [←map_sub,←map_sub]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
 have ht:=natDegree_modByMonic_lt (h*shift p a b) hp.1 hp.ne
 rw [hp.2] at ht
 have he:P=vary p h s a b:=by
  apply sub_eq_zero.mp;apply monic_vanish hp.1 hy
  rw [vary,←sub_sub,hp.2]
  exact lt_of_le_of_lt (natDegree_sub_le_of_le hd
   ((natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ ht))) (by decide)
 rw [he,vary,vary,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_modByMonic π hp.1,
  Polynomial.map_mul,shift_map]
lemma Jet.lift (x:Jet f h p π s a b) (hp:Quad p) (hc:IsCoprime p h)
  (hx:∀ w:A,π w=0→ s*z∣w):
  ∃ u v,Motion f h p s (a+z*u) (b+z*v):=by
 obtain ⟨P,U,hP,hU,ep,eu,dp⟩:=x
 have hv:C (s*z)∣P-vary p h s a b:=by
  have he:(P-vary p h s a b).map π=0:=by
   rw [Polynomial.map_sub,dp,vary,vary,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    map_modByMonic π hp.1,Polynomial.map_mul,shift_map,sub_self]
  rw [C_dvd_iff_dvd_coeff]
  intro i;apply hx;rw [←coeff_map,he,coeff_zero]
 obtain ⟨w,hw⟩:=hv
 obtain ⟨u,v,t,ht⟩:=shift_coord hp hc w
 obtain ⟨r,hr⟩:=dvd_modByMonic_sub (h*shift p a b) p
 refine ⟨u,v,P,U,hP,hU,ep,eu,C s*r+C s*C z*t,?_⟩
 unfold vary at hw
 rw [map_mul] at hw
 simp only [shift,map_add,map_mul] at ht hr hw ⊢
 linear_combination hw+C s*hr+C s*C z*ht
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
variable {p q r h f:A[X]} {s a b c d z:A} {π:A→+* B}
lemma Tri.sub (t:Tri f h p q r z) (hs:residue A s=0) (hs':(π s)^2=0)
  (x:Jet f h p π s a b) (y:Jet f h p π s c d):
  Jet f h p π s (a-c) (b-d):=by
 have y':=t.rot.rot.add hs hs' (t.rot.rot.const π s) y
 have tmp:=t.add hs hs' x y'
 have out:=t.rot.add hs hs' (t.rot.const π s) tmp
 simpa only [neg_zero,zero_sub,neg_sub,neg_neg,sub_neg_eq_add,neg_add_rev,add_comm,sub_eq_add_neg,
  add_zero,zero_add] using out
lemma Tri.plus (t:Tri f h p q r z) (hs:residue A s=0) (hs':(π s)^2=0)
  (x:Jet f h p π s a b) (y:Jet f h p π s c d):
  Jet f h p π s (a+c) (b+d):=by
 simpa using t.sub hs hs' x (t.sub hs hs' (t.const π s) y)
lemma Tri.multiple (t:Tri f h p q r z) (hs:residue A s=0) (hs':(π s)^2=0)
  (x:Jet f h p π s a b) (n:ℕ):Jet f h p π s (n*a) (n*b):=by
 induction n with
 | zero => simpa using t.const π s
 | succ n ih => simpa [add_mul] using t.plus hs hs' ih x
lemma Motion.scale (x:Motion f h p s (c*a) (c*b)):Motion f h p (s*c) a b:=by
 obtain ⟨P,U,hP,hU,ep,eu,dp⟩:=x
 refine ⟨P,U,hP,hU,ep,eu,?_⟩
 convert dp using 1
 simp only [shift,map_mul];ring
lemma Motion.tripling (t:Tri f h p q r z) (hs:residue A s=0)
  (hd:(81:A)∣s) (x:Motion f h p s a b):
  ∃ u v,Motion f h p (s*3) (a+27*u) (b+27*v):=by
 let I:Ideal A:=Ideal.span {s*81}
 have hm:I≤ maximalIdeal A:=by
  rw [Ideal.span_singleton_le_iff_mem,←residue_eq_zero_iff,map_mul,hs,zero_mul]
 letI:Nontrivial (A ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (maximalIdeal.isMaximal A)) hm)
 let π:=Ideal.Quotient.mk I
 have hx (w:A):π w=0↔s*81∣w:=by
  rw [Ideal.Quotient.eq_zero_iff_mem];exact Ideal.mem_span_singleton
 have hs':(π s)^2=0:=by rw [←map_pow,hx,sq];exact mul_dvd_mul_left _ hd
 have hj:=t.multiple hs hs' (x.jet t.ph π) 3
 obtain ⟨u,v,h⟩:=hj.lift t.ph t.cp (z:=81) (fun w => (hx w).mp)
 refine ⟨u,v,Motion.scale ?_⟩
 push_cast at h
 convert h using 1 <;> ring
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [IsLocalRing A]
variable {p q r h f:A[X]} {s a b c d z:A}
def Step (f h p:A[X]) (s a:A):Prop:=
 ∃ u v,Motion f h p s (a+27*u) (a+27*v)
lemma Step.raise (t:Tri f h p q r z) (hs:residue A s=0)
  (hd:(81:A)∣s) (x:Step f h p s a):Step f h p (s*3) a:=by
 obtain ⟨u,v,h⟩:=x
 obtain ⟨u',v',h'⟩:=h.tripling t hs hd
 refine ⟨u+u',v+v',?_⟩
 convert h' using 1 <;> ring
lemma Step.extend (t:Tri f h p q r z) (h3:residue A 3=0)
  (x:Step f h p 27 a) (y:Step f h p 81 a) {k:ℕ} (hk:3≤ k):
  Step f h p (3^k) a:=by
 rcases hk.eq_or_lt with rfl|hk
 ·norm_num;exact x
 have h₄:4≤ k:=hk
 induction k,h₄ using Nat.le_induction with
 | base => norm_num;exact y
 | succ k h ih =>
  rw [pow_succ]
  apply Step.raise t _ _ (ih (by omega) (by omega))
  ·rw [map_pow,h3,zero_pow (by omega)]
  ·rw [show (81:A)=3^4 by norm_num];exact pow_dvd_pow _ h
lemma Step.move (t:Tri f h p q r z) (hs:residue A s=0)
  (hd:(27:A)∣s) (x:Step f h p s a)
  (y:Step f h p s b) (m:ℕ):Step f h q s (-(m*a+b)):=by
 let I:Ideal A:=Ideal.span {s*27}
 have hm:I≤ maximalIdeal A:=by
  rw [Ideal.span_singleton_le_iff_mem,←residue_eq_zero_iff,map_mul,hs,zero_mul]
 letI:Nontrivial (A ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr
  (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (maximalIdeal.isMaximal A)) hm)
 let π:=Ideal.Quotient.mk I
 have hx (w:A):π w=0↔s*27∣w:=by
  rw [Ideal.Quotient.eq_zero_iff_mem];exact Ideal.mem_span_singleton
 have hs':(π s)^2=0:=by rw [←map_pow,hx,sq];exact mul_dvd_mul_left _ hd
 obtain ⟨u,v,h⟩:=x
 obtain ⟨u',v',h'⟩:=y
 have j₁:=t.multiple hs hs' (h.jet t.ph π) m
 have j₂:=t.plus hs hs' j₁ (h'.jet t.ph π)
 have j₃:=t.rot.rot.add hs hs' (t.rot.rot.const π s) j₂
 obtain ⟨w,w',hw⟩:=j₃.lift t.qh t.cq (z:=27) (fun w => (hx w).mp)
 refine ⟨w-m*u-u',w'-m*v-v',?_⟩
 convert hw using 1 <;> ring
lemma Step.cancel (t:Tri f h p q r z) (hs:residue A s=0)
  (hd:(27:A)∣s) (x:Step f h p s (a-9))
  (m:ℕ) (y:Step f h p s (-(m:A)*a)):
  ∃ u v,Motion f h q (s*9) (m+3*u) (m+3*v):=by
 obtain ⟨u,v,h⟩:=Step.move t hs hd x y m
 refine ⟨u,v,Motion.scale ?_⟩
 convert h using 1 <;> ring
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [Nontrivial A]
variable {p q r h l k f P Q U V J H D W:A[X]} {s a b c d z:A}
lemma Quad.cancel [IsDomain A] (hp:Quad p) (hs:s≠0) (hd:p∣C s*h):
  p∣h:=by
 have H:=dvd_mul_of_dvd_right (dvd_modByMonic_sub h p) (C s)
 have he:p∣C s*(h %ₘ p):=by
  simpa only [mul_sub,sub_add_cancel] using dvd_add H hd
 have hv:=monic_vanish hp.1 he
  (lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_modByMonic_lt h hp.1 hp.ne))
 exact (modByMonic_eq_zero_iff_dvd hp.1).mp ((mul_eq_zero.mp hv).resolve_left (C_ne_zero.mpr hs))
lemma kd (hp:Quad p) (hd:IsCoprime p D) (u:A[X]):
  ∃ W:A[X],W.natDegree≤1∧p∣D*W+u:=by
 obtain ⟨i,j,e⟩:=hd
 let w:=-(j*u)
 have h₀:=natDegree_modByMonic_lt w hp.1 hp.ne
 rw [hp.2] at h₀
 obtain ⟨v,hv⟩:=dvd_modByMonic_sub w p
 refine ⟨w %ₘ p,Nat.le_of_lt_succ h₀,D*v+i*u,?_⟩
 dsimp [w] at hv ⊢
 linear_combination D*hv-u*e
lemma product_factor [IsDomain A] (hP:Quad P) (hs:s≠0) (hd:IsCoprime P D)
  (hp:P=p+C s*D) (e₁:p∣f) (e₂:P∣f):p*P∣f:=by
 obtain ⟨w,rfl⟩:=e₁
 obtain ⟨i,hi⟩:=e₂
 have hm:P∣C s*(D*w):=by
  refine ⟨w-i,?_⟩
  linear_combination -hi - w*hp
 exact mul_dvd_mul_left p (hd.dvd_of_dvd_mul_left (hP.cancel hs hm))
lemma double_factor [IsDomain A] (hP:Quad P) (hs:s≠0) (hd:IsCoprime P D)
  (hp:P=p+C s*D) (hW:P∣D*W+(U+h)) (du:P∣U^2-f) (dh:p∣h^2-f):
  p*P∣(p*W-C s*h)^2-C s^2*f:=by
 apply product_factor hP hs hd hp
 ·have hb:=dvd_mul_of_dvd_right dh (C s^2)
  convert dvd_add (dvd_mul_right p (W*(p*W-2*C s*h))) hb using 1
  ring
 ·have hw:P∣p*W-C s*h-C s*U:=by
   convert dvd_sub (dvd_mul_right P W) (dvd_mul_of_dvd_right hW (C s)) using 1
   linear_combination -W*hp
  convert dvd_add (dvd_mul_of_dvd_left hw (p*W-C s*h+C s*U))
   (dvd_mul_of_dvd_right du (C s^2)) using 1
  ring
lemma companion (hp:Quad p):p=C (p.eval 1)+(X-1)*(X+1+C (p.coeff 1)):=by
 have he:=congrArg (Polynomial.eval 1) hp.eq
 simp at he
 rw [he]
 simp only [map_add,map_one]
 linear_combination hp.eq
lemma shift_factor (hp:Quad p) (b:A):
  shift p b b*(X-1)=C (b*p.eval 1)-p*C b:=by
 dsimp [shift];rw [map_mul]
 linear_combination C b*companion hp
lemma cp_dvd (h:p∣q-r) (hr:IsCoprime p r):IsCoprime p q:=by
 obtain ⟨i,j,e⟩:=hr
 obtain ⟨k,hk⟩:=h
 exact ⟨i-j*k,j,by linear_combination e+j*hk⟩
lemma iso (hu:IsUnit h):IsCoprime p h:=by
 obtain ⟨u,hu⟩:=hu.exists_left_inv
 exact ⟨0,u,by rw [zero_mul,zero_add,hu]⟩
lemma inv_res (hp:Quad p) (hc:IsCoprime p h) (hb:IsUnit (b*p.eval 1))
  (hd:p∣D-h*shift p b b):IsCoprime p D:=by
 apply cp_dvd hd
 apply hc.mul_right
 suffices IsCoprime p (shift p b b*(X-1)) from this.of_mul_right_left
 refine cp_dvd ?_ (iso (hb.map C))
 rw [shift_factor hp,sub_right_comm,sub_self,zero_sub];exact dvd_neg.mpr (dvd_mul_right _ _)
lemma line_res (hp:Quad p) (hc:IsCoprime p D) (hd:p∣D-h*shift p b b)
  (ht:b*p.eval 1*c= -2) (hW:W.natDegree≤1)
  (hw:p∣D*W+(h+h)):W=C c*(X-1):=by
 have hx:p∣D*(C c*(X-1))+(h+h):=by
  obtain ⟨j,hj⟩:=hd
  refine ⟨j*(C c*(X-1))-h*C b*C c,?_⟩
  have h':=congrArg (C:A→+* A[X]) ht
  rw [map_mul,map_neg,map_ofNat] at h'
  linear_combination C c*(X-1)*hj+h*C c*shift_factor hp b+h*h'
 apply sub_eq_zero.mp
 apply monic_vanish hp.1
 ·apply hc.dvd_of_dvd_mul_left
  convert dvd_sub hw hx using 1;ring
 ·rw [hp.2]
  have hh:=natDegree_C_mul_le c (X-1)
  exact lt_of_le_of_lt (natDegree_sub_le_of_le hW
   (hh.trans ((natDegree_sub_le _ _).trans (by simp:_≤1)))) (by decide)
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [Nontrivial A]
variable {p q r h l k f P Q U V J H D W:A[X]} {s a b c d z:A}
lemma lead_res (hp:Quad p) (c:A):
  (p*(C c*(X-1))).coeff 3=c:=by
 have h₁:(C c*(X-1)).natDegree≤1:=(natDegree_C_mul_le _ _).trans
  ((natDegree_sub_le _ _).trans (by simp))
 have h₂:p.coeff 2=1:=hp.2▸hp.1.leadingCoeff
 rw [show 3=2+1 by rfl,coeff_mul_add_eq_of_natDegree_le hp.2.le h₁,h₂]
 simp [coeff_one]
lemma quad_res {K:Type} [Field K] {p J:K[X]} {c:K} (hp:Quad p) (hc:c≠0)
  (he:(p*(C c*(X-1)))^2=C (c^2)*p*p*J):J=(X-1)^2:=by
 apply mul_left_cancel₀ (show C (c^2)*p*p≠0 by
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hc)) hp.1.ne_zero) hp.1.ne_zero)
 rw [←he,map_pow];ring
lemma rem_res (hp:Quad p) (c:A):
  (p*(C c*(X-1))) %ₘ ((X-1)^2)=C (p.eval 1*c)*(X-1):=by
 have hm:((X:A[X])-1).Monic:=by simpa using monic_X_sub_C (1:A)
 have hm':=hm.pow 2
 have hd:((X:A[X])-1).natDegree=1:=by simpa using natDegree_X_sub_C (1:A)
 have hd':((X:A[X])-1).natDegree < ((X:A[X])-1).natDegree+1:=by omega
 have hn:(((X:A[X])-1)^2).natDegree=2:=by rw [sq,hm.natDegree_mul hm,hd]
 have hw:((X:A[X])-1)^2≠1:=fun he => by rw [he,natDegree_one] at hn;contradiction
 apply sub_eq_zero.mp
 apply monic_vanish hm'
 ·have h₀:(X-1)^2∣p*(C c*(X-1))-C (p.eval 1*c)*(X-1):=by
   refine ⟨C c*(X+1+C (p.coeff 1)),?_⟩
   rw [map_mul]
   linear_combination C c*(X-1)*companion hp
  convert dvd_add (dvd_modByMonic_sub (p*(C c*(X-1))) ((X-1)^2)) h₀ using 1;ring
 ·have he:=natDegree_modByMonic_lt (p*(C c*(X-1))) hm' hw
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  exact max_lt he (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [hn,hd];decide))
variable [IsLocalRing A] [IsDomain A]
lemma solve_mod (hp:Quad p) (hh:IsCoprime p h)
  (ep:P.map (residue A)=p.map (residue A)) (hP:Quad P)
  (eu:U.map (residue A)=h.map (residue A)) (h2:IsUnit (2:A))
  (hb:IsUnit (b*p.eval 1)) (hab:residue A a=residue A b)
  (eD:D=(h*shift p a b) %ₘ p):
  IsCoprime P D∧∃ (W:A[X]) (c:ResidueField A),c≠0∧
   residue A b*(p.map (residue A)).eval 1*c= -2∧W.natDegree≤1∧
   P∣D*W+(U+h)∧W.map (residue A)=C c*(X-1):=by
 let φ:=residue A
 have ep1:φ (p.eval 1)=(p.map φ).eval 1:=by simpa using (eval_map_apply φ p 1).symm
 have hw:IsUnit (φ b*(p.map φ).eval 1):=by rw [←ep1,←map_mul];exact hb.map φ
 let c:=-2/(φ b*(p.map φ).eval 1)
 have h₂:(2:ResidueField A)≠0:=by simpa only [map_ofNat] using (h2.map φ).ne_zero
 have h₁:φ b*(p.map φ).eval 1*c= -2:=mul_div_cancel₀ _ hw.ne_zero
 have hd:p.map φ∣D.map φ-h.map φ*shift (p.map φ) (φ b) (φ b):=by
  rw [eD,map_modByMonic _ hp.1,Polynomial.map_mul,shift_map,show φ a=φ b from hab]
  apply dvd_modByMonic_sub
 have hc:=inv_res (hp.map φ) (hh.map (mapRingHom φ)) hw hd
 have hk:IsCoprime P D:=coprime_res hP.1 (by rw [ep];exact hc)
 obtain ⟨W,hW,hw'⟩:=kd hP hk (U+h)
 refine ⟨hk,W,c,div_ne_zero (neg_ne_zero.mpr h₂) hw.ne_zero,h₁,hW,hw',?_⟩
 apply line_res (hp.map φ) hc hd h₁ (natDegree_map_le.trans hW)
 have h₀:=Polynomial.map_dvd (residue A) hw'
 rwa [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_add,ep,eu] at h₀
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [IsLocalRing A] [IsDomain A]
variable {p q r h f U H D W:A[X]} {s a b c d z:A}
lemma res_finish (hp:Quad p) (hU:Quad U) (hu:U.map (residue A)=p.map (residue A))
  (hf:f.natDegree≤6) (hs:residue A s=0)
  (c:ResidueField A) (hc:c≠0)
  (hd:H.natDegree≤3)
  (he:H.map (residue A)=p.map (residue A)*(C c*(X-1)))
  (dv:p*U∣H^2-C s^2*f):
  ∃ J L,Quad J∧J∣L^2-C s^2*f∧L.natDegree≤1∧
   J.map (residue A)=(X-1)^2∧L.map (residue A)=C ((p.map (residue A)).eval 1*c)*(X-1):=by
 have h₁:(C s^2*f).natDegree≤6:=by rw [←map_pow];exact (natDegree_C_mul_le _ _).trans hf
 have hv:residue A (H.coeff 3^2-(C s^2*f).coeff 6)=c^2:=by
  rw [map_sub,map_pow,←coeff_map,←coeff_map,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_C,hs,map_zero,zero_pow (by decide),zero_mul,coeff_zero,sub_zero,he,
   lead_res (hp.map _)]
 have hz:=(residue_ne_zero_iff_isUnit _).mp (hv.symm▸pow_ne_zero 2 hc:
  residue A (H.coeff 3^2-(C s^2*f).coeff 6)≠0)
 obtain ⟨J,hJ,heq⟩:=normalize hp hU
  (show (H^2-C s^2*f).natDegree≤6 by rw [sq];exact natDegree_sub_le_of_le (natDegree_mul_le_of_le hd hd) h₁)
  (by rw [coeff_sub,sq,show 6=3+3 by rfl,coeff_mul_add_eq_of_natDegree_le hd hd,sq (H.coeff 3)]) hz dv
 have hj:J.map (residue A)=(X-1)^2:=by
  have hh:=congrArg (Polynomial.map (residue A)) heq
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,hu,he,hs,
   hv,map_zero,zero_pow (by decide:2≠0),zero_mul,sub_zero] at hh
  exact quad_res (hp.map _) hc hh
 have h₂:=natDegree_modByMonic_lt H hJ.1 hJ.ne
 rw [hJ.2] at h₂
 refine ⟨J,H %ₘ J,hJ,?_,Nat.le_of_lt_succ h₂,hj,?_⟩
 ·have h₃:J∣H^2-C s^2*f:=by rw [heq];exact dvd_mul_left _ _
  convert dvd_add (dvd_mul_of_dvd_left (dvd_modByMonic_sub H J) (H %ₘ J+H)) h₃ using 1
  ring
 ·rw [map_modByMonic _ hJ.1,hj,he,rem_res (hp.map _)]
set_option maxHeartbeats 900000 in
lemma Motion.finish (t:Tri f h p q r z) (x:Motion f h p s a b)
  (hs:s≠0) (hs':residue A s=0) (hb:IsUnit (b*p.eval 1)) (hab:residue A a=residue A b):
  ∃ (J L:A[X]) (w:ResidueField A),Quad J∧J∣L^2-C s^2*f∧L.natDegree≤1∧
   J.map (residue A)=(X-1)^2∧L.map (residue A)=C w*(X-1)∧residue A b*w= -2:=by
 obtain ⟨P,U,hP,hU,ep,eu,dp⟩:=x.jet t.ph (RingHom.id A)
 let D:=(h*shift p a b) %ₘ p
 have hp:P=p+C s*D:=by simpa only [Polynomial.map_id,RingHom.id_apply,vary] using dp
 obtain ⟨hd,W,c,hc,h₁,hW,h₂,hw⟩:=solve_mod t.ph t.cp ep hP eu t.two hb hab (show D=_ from rfl)
 have dh:p∣h^2-f:=by rw [t.rel];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
 have dd:(p*W-C s*h).natDegree≤3:=natDegree_sub_le_of_le
  (natDegree_mul_le_of_le t.ph.2.le hW) ((natDegree_C_mul_le _ _).trans t.dh)
 obtain ⟨J,L,hJ,hL,h₃,h₄,h₅⟩:=res_finish t.ph hP ep t.df hs' c hc dd
  (by rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,hw,Polynomial.map_C,
   hs',map_zero,zero_mul,sub_zero]) (double_factor hP hs hd hp h₂ hU dh)
 exact ⟨J,L,(p.map (residue A)).eval 1*c,hJ,hL,h₃,h₄,h₅,by rwa [←mul_assoc]⟩
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [Nontrivial A]
def poly (H D:A):A[X]:=(X^3+C H)^2-C H^2+C D
def quad (S P:A):A[X]:=X^2-C S*X+C P
lemma quad_spec (S P:A):Quad (quad S P):=by
 have h:(quad S P).natDegree≤2:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
   (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
 have h₂:(quad S P).coeff 2=1:=by simp [quad,coeff_X_pow]
 exact ⟨monic_of_natDegree_le_of_coeff_eq_one 2 h h₂,
  natDegree_eq_of_le_of_coeff_ne_zero h (by rw [h₂];exact one_ne_zero)⟩
lemma zero_linear {S P a b:A} (hd:quad S P∣C a*X+C b):a=0∧b=0:=by
 have h:=quad_spec S P
 have he:=monic_vanish h.1 hd (by
  rw [h.2]
  exact lt_of_le_of_lt (natDegree_add_le_of_le
   ((natDegree_C_mul_le _ _).trans (by simp:(X:A[X]).natDegree≤1))
   (by simp:(C b).natDegree≤1)) (by decide))
 exact ⟨by simpa using congrArg (fun p:A[X] => p.coeff 1) he,
  by simpa using congrArg (fun p:A[X] => p.coeff 0) he⟩
set_option maxHeartbeats 1000000 in
lemma quad_coeff {S P l d s H D:A}
  (h:quad S P∣(C l*X+C d)^2-C s^2*poly H D):
  l^2*S+2*l*d=s^2*(S^2-P)*(S^3-3*P*S+2*H)∧
  d^2-l^2*P=s^2*((H-S*P)^2+D-H^2-(S^2-P)^2*P):=by
 refine And.imp sub_eq_zero.mp sub_eq_zero.mp ?_
 apply zero_linear (S:=S) (P:=P)
 obtain ⟨w,hw⟩:=h
 refine ⟨w-C l^2+C s^2*((X+C S)*(X^3+C H+((C S^2-C P)*X+C H-C S*C P))+
  (C S^2-C P)^2),?_⟩
 unfold quad poly at *
 simp only [map_sub,map_add,map_mul,map_pow,map_ofNat]
 linear_combination hw
variable [IsLocalRing A]
lemma read_pair {p L:A[X]} {H D s:A} {w:ResidueField A} (hp:Quad p)
  (hd:p∣L^2-C s^2*poly H D) (hl:L.natDegree≤1)
  (ep:p.map (residue A)=(X-1)^2) (el:L.map (residue A)=C w*(X-1)):
  ∃ S P l d:A,residue A S=2∧residue A P=1∧residue A l=w∧
   l^2*S+2*l*d=s^2*(S^2-P)*(S^3-3*P*S+2*H)∧
   d^2-l^2*P=s^2*((H-S*P)^2+D-H^2-(S^2-P)^2*P):=by
 obtain ⟨l,d,rfl⟩:=exists_eq_X_add_C_of_natDegree_le_one hl
 have he:p=quad (-(p.coeff 1)) (p.coeff 0):=by
  rw [quad,map_neg,neg_mul,sub_neg_eq_add];exact hp.eq
 have h₁:=congrArg (fun p:(ResidueField A)[X] => p.coeff 1) ep
 have h₀:=congrArg (fun p:(ResidueField A)[X] => p.coeff 0) ep
 have hl':=congrArg (fun p:(ResidueField A)[X] => p.coeff 1) el
 rw [he] at hd
 refine ⟨_,_,l,d,?_,?_,?_,quad_coeff hd⟩
 ·rw [map_neg]
  simp [coeff_map,sub_sq,coeff_one,coeff_X_pow,show (2:(ResidueField A)[X])=C 2 by rw [map_ofNat]]
   at h₁
  rw [h₁,neg_neg]
 ·simpa [coeff_map,sq,coeff_one] using h₀
 ·simpa [coeff_map,coeff_one] using hl'
end
end C3D.Ch
namespace C3D
open Lc IsLocalRing Polynomial Ch
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ:F} {n:ℕ}
lemma FR.orderZero {a:FR σ τ v}
  (h:residue (FR σ τ v) a≠0):At v (a:F) 0:=by
 rcases (FR.high a).split with e|e
 ·exact e
 ·exact (h (FR.nonunit e)).elim
lemma FR.residue_three (σ τ:F ≃+* F) (ht:At v 3 2):
  residue (FR σ τ v) 3=0:=
 FR.nonunit (by push_cast;exact ht.ge.mono (by decide))
set_option maxHeartbeats 800000 in
lemma move_slope {s l:FR σ τ v}
  (ht:At v 3 2) (hs:At v (s:F) n) (hsq:(s:F)^2=(ρ^n)^2)
  (hl:residue (FR σ τ v) l^2=1):
  At v ((s:F)/l) n∧Cl v (((s:F)/l)^2) ((ρ^n)^2) (2*(n:ℤ)+1):=by
 have hh:At v (l:F) 0:=
  FR.orderZero (fun e => one_ne_zero (by rw [←hl,e];ring))
 have h₁:=FR.close (a:=l^2) (b:=1) (by rw [map_pow,map_one,hl])
 push_cast at h₁
 refine ⟨(hs.div hh).change (by omega),?_⟩
 refine (((hs.pow 2).ge.mul h₁.high).neg).of_factor ?_ (hh.pow 2) (by norm_num)
 rw [div_pow,←hsq];field_simp [hh.nz];ring
lemma line_div {S P l d s H D:F}
  (hl:l≠0)
  (e₁:l^2*S+2*l*d=s^2*(S^2-P)*(S^3-3*P*S+2*H))
  (e₂:d^2-l^2*P=s^2*((H-S*P)^2+D-H^2-(S^2-P)^2*P)):
  Line H D (s/l) (-d/l) S P:=by
 constructor
 ·field_simp
  linear_combination e₁
 ·field_simp
  linear_combination e₂
set_option maxHeartbeats 1200000 in
theorem motion_moved {p q r h:(FR σ τ v)[X]} {H D s a b z:FR σ τ v}
  (t:Tri (poly H D) h p q r z) (x:Motion (poly H D) h p s a b)
  (hn:2≤ n) (hs:At v (s:F) n) (hsq:(s:F)^2=(ρ^n)^2)
  (ht:At v 3 2) (hρ:At v ρ 1) (sq:ρ^2= -3) (hδ:At v δ 0) (hD:(D:F)=δ^2)
  (hp:IsUnit (p.eval 1))
  (hab:residue (FR σ τ v) a=residue (FR σ τ v) b)
  (hb:residue (FR σ τ v) b ^2=1):
  Moved σ τ v (H:F) δ ρ:=by
 let φ:=residue (FR σ τ v)
 have hb':IsUnit b:=(residue_ne_zero_iff_isUnit _).mp (by
  intro h;exact one_ne_zero (by rw [←hb,h];ring))
 obtain ⟨J,L,w,hJ,hL,dL,ej,el,ew⟩:=x.finish t
  (fun he => hs.nz (by rw [he];rfl))
  (FR.nonunit (hs.ge.mono (by omega))) (hb'.mul hp) hab
 obtain ⟨S,P,l,d,hh,hp',hl,e₁,e₂⟩:=read_pair hJ hL dL ej el
 have h₃:(3:ResidueField (FR σ τ v))=0:=by
  rw [←map_ofNat (residue (FR σ τ v)) 3];exact FR.residue_three _ _ ht
 have hl':φ l^2=1:=by
  have he:=congrArg (fun x => x^2) ew
  rw [mul_pow,hb,one_mul] at he
  rw [show φ l=w from hl,he]
  linear_combination h₃
 have hnz:=FR.orderZero (a:=l) (fun he => one_ne_zero (by
  change φ l=0 at he;rw [←hl',he];ring))
 obtain ⟨hev,hec⟩:=move_slope (l:=l) ht hs hsq hl'
 have e₃:=congrArg (FR σ τ v).subtype e₁
 have e₄:=congrArg (FR σ τ v).subtype e₂
 simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,Subring.subtype_apply,hD] at e₃ e₄
 have h:=line_div hnz.nz e₃ e₄
 have hS:=FR.close (a:=S) (b:=2) (by rw [hh,map_ofNat])
 have hP:=FR.close (a:=P) (b:=1) (by rw [hp',map_one])
 push_cast at hS hP
 have fs:=FR.fixed s
 have fl:=FR.fixed l
 exact h.moved hn hev hec ((FR.high d).neg.div hnz) hS hP ht
  (FR.high H) hδ hρ sq ⟨by rw [map_div₀,fs.fst,fl.fst],by rw [map_div₀,fs.snd,fl.snd]⟩
  (FR.fixed S) (FR.fixed P) (FR.fixed H)
end C3D
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A:Type} [CommRing A] [IsLocalRing A]
variable {p q r h f:A[X]} {s a b e t w z:A}
set_option maxHeartbeats 900000 in
lemma first_step (k:Tri f h p q r z) (ep:p=(X-1)*(X-C t))
  (et:IsUnit (1-t)) (ea:residue A a=1) (ew:residue A w=residue A (h.eval 1))
  (ef:w^2=f.eval a) (e₁:a-1=s*h.eval 1*b):
  Motion f h p s b b:=by
 have ht:=(residue_ne_zero_iff_isUnit _).mpr et
 have ha:IsUnit (a-t):=(residue_ne_zero_iff_isUnit _).mp (by
  rw [map_sub,ea];rwa [map_sub,map_one] at ht)
 obtain ⟨u,hu⟩:=ha.exists_left_inv
 let d:=u*(w-h.eval a)
 have he:residue A (h.eval a)=residue A (h.eval 1):=by
  rw [←eval_map_apply,←eval_map_apply,ea,map_one]
 have hd:residue A d=0:=by dsimp [d];rw [map_mul,map_sub,ew,he,sub_self,mul_zero]
 let P:=(X-C a)*(X-C t)
 let H:=h+C d*(X-C t)
 have hP:Quad P:=by
  have hi:=monic_X_sub_C a
  have hj:=monic_X_sub_C t
  exact ⟨hi.mul hj,by dsimp [P];rw [hi.natDegree_mul hj,natDegree_X_sub_C,natDegree_X_sub_C]⟩
 have ha':H.eval a=w:=by
  simp only [H,eval_add,eval_mul,eval_C,eval_sub,eval_X,d]
  linear_combination (w-h.eval a)*hu
 have ht':(h^2-f).eval t=0:=by
  apply dvd_iff_isRoot.mp
  rw [k.rel,ep]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
 have sp:p.coeff 1= -(1+t):=by
  rw [ep,show (X-1)*(X-C t)=X^2-C (1+t)*X+C t by rw [map_add,map_one];ring]
  simp [coeff_X_pow]
 refine ⟨P,H,hP,?_,?_,?_,?_⟩
 ·apply (isCoprime_X_sub_C_of_isUnit_sub ha).mul_dvd
  ·rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_pow,ha',ef,sub_self]
  ·rw [dvd_iff_isRoot,IsRoot]
   simpa [H] using ht'
 ·simp [P,ep,ea]
 ·simp [H,hd]
 rw [shift,sp,ep]
 apply (show IsCoprime (X-1) (X-C t) by
  simpa using isCoprime_X_sub_C_of_isUnit_sub et).mul_dvd
 ·rw [show (1:A[X])=C 1 by rw [map_one],dvd_iff_isRoot,IsRoot]
  simp only [P,eval_add,eval_mul,eval_sub,eval_C,eval_neg,eval_X]
  linear_combination (t-1)*e₁
 ·rw [dvd_iff_isRoot,IsRoot]
  simp [P]
end
end C3D.Ch
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ H a j k x T A s m:F} {u:ℕ}
set_option maxHeartbeats 1200000 in
lemma first_value (ha:a≠0) (hx:1-a*x≠0)
  (hp:T^3*(1-a*x)=(1-j*x)*(1-k*x))
  (hH:H=(2*j*k-a*(j+k))/a^2) (hδ:δ=(j-k)/a):
  (2*(1-a*x)*(j*k)/a^2-T^3-H)^2=(T^3+H)^2-H^2+δ^2:=by
 rw [hH,hδ];field_simp
 linear_combination -4*a^2*j*k*hp
lemma first_order (ht:At v (3:F) 2)
  (ha:At v a 0) (hj:At v j 0) (hk:At v k 0) (hH:Hi v H 0)
  (eH:H=(2*j*k-a*(j+k))/a^2) (eA:A=(j+k-a)/a)
  (hx:Hi v x 1) (hp:Cl v T 1 1):
  Cl v (2*(1-a*x)*(j*k)/a^2-T^3-H) A 1:=by
 have hh:=hp.of_pow (hp.unit (At.one v) (by decide)).ge (At.one v).ge 3
 have ha':At v (a^2) 0:=(ha.pow 2).change (by norm_num)
 rw [eA,eH]
 refine (((ht.two.ge.mul (ha.ge.mul hx)).mul (hj.mul hk).ge).neg.sub
  (hh.high.mul ha'.ge)).of_factor ?_ ha' (by decide)
 field_simp [ha.nz]
 ring
set_option maxHeartbeats 900000 in
lemma first_error (ht:At v (3:F) 2)
  (ha:At v a 0) (hj:At v j 0) (hk:At v k 0)
  (eA:A=(j+k-a)/a) (hu:3≤ u) (hx:At v x (2*(u:ℤ)+2))
  (hp:Cl v T 1 (2*(u:ℤ))) (e:x=3*s*m)
  (h:T^3*(1-a*x)=(1-j*x)*(1-k*x)):
  Hi v (T-1-s*A*(-m*a)) (2*(u:ℤ)+6):=by
 have h₁:=At.one v
 have hn:=h₁.sub (ha.mul hx).ge (by omega)
 have h₂:Hi v (T^3-1-(a-j-k)*x) (2*(u:ℤ)+8):=by
  have hw:=(hx.pow 2).ge.mul ((hj.mul hk).ge.add (ha.ge.mul ((ha.ge.sub hj.ge).sub hk.ge)))
  refine hw.of_factor ?_ hn (by norm_num;omega)
  linear_combination h
 have h₃:Hi v (T+2) 2:=
  ((hp.high.mono (show 2≤2*(u:ℤ) by omega)).add ht.ge).of_eq (by ring)
 have h₄:=(hp.high.pow 2).mul h₃
 refine (h₂.sub (h₄.mono (by norm_num;omega))).of_factor ?_ ht (by omega)
 rw [eA,e];field_simp [ha.nz];ring
lemma FR.linear {T A a:FR σ τ v} (ht:At v (3:F) 2)
  (ha:At v (A:F) 0) (m u:ℕ)
  (he:Hi v ((T:F)-1-(3:F)^u*(A:F)*(-(m:F)*(a:F))) (2*(u:ℤ)+6)):
  ∃ d:FR σ τ v,T-1=3^u*A*(-(m:FR σ τ v)*a+27*d):=by
 let R:=FR σ τ v
 have h₀:At v ((↑(3^u*A*27:R)):F) (2*(u:ℤ)+6):=by
  change At v ((3:F)^u*(A:F)*27) _
  rw [show (27:F)=3^3 by norm_num]
  exact (((ht.pow u).mul ha).mul (ht.pow 3)).change (by norm_num;ring)
 obtain ⟨d,hd⟩:=FR.dvd (a:=3^u*A*27) (b:=T-1-3^u*A*(-(m:R)*a)) h₀
  (by push_cast;exact he)
 exact ⟨d,by linear_combination hd⟩
end C3D
namespace C3D
open Lc IsLocalRing Polynomial Ch
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {σ τ:F ≃+* F} {δ ρ H a j k:F}
def Calibration (σ τ:F ≃+* F) (v:Pl F) (H δ a j k:F):Prop:=
 ∃ (p q r h:(FR σ τ v)[X]) (t z H₀ D a₀:FR σ τ v),
  (H₀:F)=H∧(D:F)=δ^2∧(a₀:F)=a∧
  Tri (poly H₀ D) h p q r z∧p=(X-1)*(X-C t)∧IsUnit (1-t)∧
  (↑(h.eval 1):F)=(j+k-a)/a∧IsUnit (h.eval 1)∧IsUnit (q.eval 1)∧
  Step (poly H₀ D) h p 27 (a₀-9)∧Step (poly H₀ D) h p 81 (a₀-9)
lemma nat_exponent (ht:At v 3 2) (x n:ℕ) (hx:At v (x:F) (↑n+2)):
  ∃ u m:ℕ,n=2*u∧(x:F)=3*3^u*(m:F)∧(m%3=1∨m%3=2):=by
 have hx₀:x≠0:=by intro e;exact hx.nz (by simp [e])
 obtain ⟨l,m,hm,e⟩:=Nat.exists_eq_pow_mul_and_not_dvd hx₀ 3 (by decide)
 have h₁:At v (m:F) 0:=by
  have ha:At v ((3:F)*(m/3:ℕ)+1) 0:=
   val_sum (ht.ge.mul (Hi.nat _ _)) (At.one v) (by decide)
  have hb:At v ((3:F)*(m/3:ℕ)+2) 0:=
   val_sum (ht.ge.mul (Hi.nat _ _)) ht.two (by decide)
  rcases (show m=3*(m/3)+1∨m=3*(m/3)+2 by omega) with h|h
  ·exact ha.of_eq (by exact_mod_cast h)
  ·exact hb.of_eq (by exact_mod_cast h)
 have he:(x:F)=3^l*(m:F):=by exact_mod_cast e
 rw [he] at hx
 have h₂:=hx.eq ((ht.pow l).mul h₁)
 refine ⟨l-1,m,by omega,?_,by omega⟩
 rw [he,show 3*(3:F)^(l-1)=3^l by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
set_option maxHeartbeats 1700000 in
theorem calibrated_move (cal:Calibration σ τ v H δ a j k)
  (ht:At v 3 2) (hρ:At v ρ 1) (sq:ρ^2= -3) (hδ:At v δ 0)
  (ha:At v a 0) (hj:At v j 0) (hk:At v k 0)
  (hH:H=(2*j*k-a*(j+k))/a^2) (ed:δ=(j-k)/a)
  (x n:ℕ) (T:F) (hn:6≤ n) (hx:At v (x:F) (↑n+2))
  (ft:Fixed σ τ T) (h:T^3*(1-a*x)=(1-j*x)*(1-k*x))
  (hc:Cl v T 1 n):Moved σ τ v H δ ρ:=by
 obtain ⟨p,q,r,g,t,z,H₀,D,a₀,eH,eD,ea,tri,ep,et,ev,hv,hq,w₃,w₄⟩:=cal
 obtain ⟨u,m,rfl,ex,hm⟩:=nat_exponent ht x n hx
 norm_num at hx hc
 have hu:3≤ u:=by omega
 let R:=FR σ τ v
 let φ:=residue R
 have h₃:φ 3=0:=FR.residue_three σ τ ht
 have h₃':(3:ResidueField R)=0:=by simpa only [map_ofNat] using h₃
 have mm:(m:ResidueField R)^2=1:=by
  have hh:(m:ResidueField R)=(m%3:ℕ):=by
   have he:(m:ResidueField R)=↑(m%3:ℕ)+3*(m/3:ℕ):=by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (Nat.cast:ℕ→ResidueField R) (Nat.mod_add_div m 3).symm
   rw [he,h₃',zero_mul,add_zero]
  rw [hh]
  rcases hm with hm|hm
  ·simp [hm]
  ·rw [hm];push_cast;linear_combination h₃'
 have hsm:φ (3^u)=0:=by rw [map_pow,h₃,zero_pow (by omega)]
 have hcw:=hc.mono (show 1≤2*(u:ℤ) by omega)
 let T₀:R:=⟨T,ft,(hcw.unit (At.one v) (by decide)).ge⟩
 have herr:=first_error ht ha hj hk ev hu hx hc ex h
 have hv₀:At v (↑(g.eval 1):F) 0:=
  FR.orderZero ((residue_ne_zero_iff_isUnit _).mpr hv)
 obtain ⟨b,hb⟩:=FR.linear (T:=T₀) (a:=a₀) ht hv₀ m u (by rw [ea];exact herr)
 let Y:=2*(1-a*x)*(j*k)/a^2-T^3-H
 have hy:Cl v Y (↑(g.eval 1):F) 1:=
  first_order ht ha hj hk (eH▸FR.high H₀) hH ev (hx.ge.mono (by omega)) hcw
 have fy:Fixed σ τ Y:=by
  have e:j*k=(H*a^2+a*(j+k))/2:=by rw [hH];field_simp [ha.nz];ring
  have hsum:j+k=↑(g.eval 1)*a+a:=by rw [ev,div_mul_cancel₀ _ ha.nz];ring
  dsimp only [Y];rw [e,hsum,←eH,←ea]
  constructor <;> simp [map_ofNat,ft.fst,ft.snd,(FR.fixed H₀).fst,(FR.fixed H₀).snd,
   (FR.fixed a₀).fst,(FR.fixed a₀).snd,(FR.fixed (g.eval 1)).fst,(FR.fixed (g.eval 1)).snd]
 let Y₀:R:=⟨Y,fy,(hy.unit hv₀ (by decide)).ge⟩
 have yf:Y₀^2=(poly H₀ D).eval T₀:=by
  simp only [poly,eval_add,eval_sub,eval_pow,eval_C,eval_X]
  apply Subtype.ext
  change Y^2=(T^3+(H₀:F))^2-(H₀:F)^2+(D:F)
  rw [eH,eD];exact first_value ha.nz ((At.one v).sub (ha.mul hx).ge (by omega)).nz h hH ed
 have ht':φ T₀=1:=by
  rw [←sub_eq_zero,←map_one φ,←map_sub];exact FR.nonunit hcw.high
 have hw':φ Y₀=φ (g.eval 1):=by
  rw [←sub_eq_zero,←map_sub];exact FR.nonunit hy.high
 have ch:Step (poly H₀ D) g p (3^u) (-(m:R)*a₀):=
  ⟨b,b,first_step tri ep et ht' hw' yf hb⟩
 have ch':=Step.extend tri h₃ w₃ w₄ hu
 have hu₃:(27:R)∣3^u:=by rw [show (27:R)=3^3 by norm_num];exact pow_dvd_pow _ hu
 obtain ⟨i,j',motion⟩:=Step.cancel tri hsm hu₃ ch' m ch
 have hs:At v (↑((3:R)^u*9):F) (↑(2*(u+2):ℕ)):=by
  change At v ((3:F)^u*9) _
  rw [show (9:F)=3^2 by norm_num]
  exact ((ht.pow _).mul (ht.pow _)).change (by norm_num;ring)
 have hs':(↑((3:R)^u*9):F)^2=(ρ^(2*(u+2)))^2:=by
  change ((3:F)^u*9)^2=_
  rw [pow_mul ρ,sq,neg_pow,mul_pow ((-1:F)^_),←pow_mul (-1:F),mul_comm (u+2) 2,pow_mul (-1:F),neg_one_sq,one_pow,one_mul,pow_add];ring
 rw [←eH]
 apply motion_moved tri.rot motion (by omega:2≤2*(u+2)) hs hs' ht hρ sq hδ eD hq
 ·simp only [map_add,map_mul,FR.residue_three σ τ ht,zero_mul,add_zero]
 ·rw [map_add,map_mul,FR.residue_three σ τ ht,zero_mul,add_zero,map_natCast];exact mm
end C3D
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
variable {p q r h l k f P Q U V:A[X]} {s a b c d z:A}
variable {π:A→+* B}
structure Chart (π:A→+* B):Prop where
 lift:∀ x,IsUnit (π x)→IsUnit x
structure Arc (π:A→+* B) (f:A[X]) (p l:B[X]):Prop where
 point:∃ P U:A[X],Quad P∧P∣U^2-f∧P.map π=p∧p∣U.map π-l
lemma Arc.neg {p l:B[X]} (e:Arc π f p l):Arc π f p (-l):=by
 obtain ⟨P,U,hp,hu,ep,eu⟩:=e.point
 exact ⟨P,-U,hp,by rwa [neg_sq],ep,by rw [Polynomial.map_neg,neg_sub_neg];exact dvd_sub_comm.mp eu⟩
structure Link (f p q r l k w:B[X]) (h:B[X]) (z:B):Prop where
 quad:Quad r
 deg:h.natDegree≤3
 unit:IsUnit z
 cp:IsCoprime p q
 a:p∣h-l
 b:q∣h-k
 c:r∣h-w
 eq:h^2-f=C z*p*q*r
variable {x y t l₀ k₀ w h₀:B[X]} {u:B}
lemma Chart.liftLink (e:Chart π) (df:f.natDegree≤6)
  (hp:Quad P) (hq:Quad Q) (dp:P∣U^2-f) (dq:Q∣V^2-f)
  (ep:P.map π=x) (eq:Q.map π=y)
  (eu:x∣U.map π-l₀) (ev:y∣V.map π-k₀)
  (c:Link (f.map π) x y t l₀ k₀ w h₀ u):
  ∃ H J:A[X],∃ Z:A,H.natDegree≤3∧H.map π=h₀∧
   P∣H-U∧Q∣H-V∧Quad J∧J.map π=t∧IsUnit Z∧H^2-f=C Z*P*Q*J:=by
 have hc:=coprime_lift π e.lift hp.1 (q:=Q) (by rw [ep,eq];exact c.cp)
 obtain ⟨H,hh,hu,hv⟩:=interpolate hp hq hc U V
 have hp':=hp.map π
 have hq':=hq.map π
 rw [ep] at hp';rw [eq] at hq'
 have he:H.map π=h₀:=by
  apply unique hp' hq' c.cp (natDegree_map_le.trans hh) c.deg
  ·have hi:=Polynomial.map_dvd π hu
   rw [ep,Polynomial.map_sub] at hi
   convert dvd_sub (dvd_add hi eu) c.a using 1;ring
  ·have hi:=Polynomial.map_dvd π hv
   rw [eq,Polynomial.map_sub] at hi
   convert dvd_sub (dvd_add hi ev) c.b using 1;ring
 let Z:=H.coeff 3^2-f.coeff 6
 have hz:π Z=u:=by
  have hi:=coeff_factor hp' hq' c.quad c.deg c.eq
  rw [←he] at hi;simpa [Z,coeff_map] using hi
 have hz':=e.lift Z (by rw [hz];exact c.unit)
 have h₁:P∣H^2-f:=by
  rw [show H^2-f=(H-U)*(H+U)+(U^2-f) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) dp
 have h₂:Q∣H^2-f:=by
  rw [show H^2-f=(H-V)*(H+V)+(V^2-f) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hv _) dq
 obtain ⟨J,hJ,hk⟩:=residual hp hq df hh hz' h₁ h₂ hc
 change H^2-f=C Z*P*Q*J at hk
 refine ⟨H,J,Z,hh,he,hu,hv,hJ,?_,hz',hk⟩
 have hk':=congrArg (Polynomial.map π) hk
 simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,he,hz,ep,eq] at hk'
 have h₃:=c.unit.map (C:B→+* B[X])
 apply sub_eq_zero.mp;rw [←(hp'.1.mul hq'.1).mul_right_eq_zero_iff,mul_sub]
 apply sub_eq_zero.mpr;apply h₃.mul_right_inj.mp
 rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,←hk',c.eq]
lemma Chart.run (e:Chart π) (df:f.natDegree≤6)
  (a:Arc π f x l₀) (b:Arc π f y k₀)
  (c:Link (f.map π) x y t l₀ k₀ w h₀ u):Arc π f t w:=by
 obtain ⟨P,U,hp,dp,ep,eu⟩:=a.point
 obtain ⟨Q,V,hq,dq,eq,ev⟩:=b.point
 obtain ⟨H,J,Z,_,he,_,_,hj,ej,_,hk⟩:=e.liftLink df hp hq dp dq ep eq eu ev c
 exact ⟨J,H,hj,by rw [hk];exact dvd_mul_left _ _,ej,by rw [he];exact c.c⟩
lemma Chart.tri (e:Chart π) (df:f.natDegree≤6)
  (hp:Quad P) (hq:Quad Q) (dp:P∣U^2-f) (dq:Q∣V^2-f)
  (ep:P.map π=x) (eq:Q.map π=y)
  (eu:x∣U.map π-l₀) (ev:y∣V.map π-k₀)
  (c:Link (f.map π) x y t l₀ k₀ w h₀ u) (two:IsUnit (2:A))
  (cy:IsCoprime y t) (ct:IsCoprime t x)
  (cp:IsCoprime x l₀) (cq:IsCoprime y k₀) (cr:IsCoprime t w):
  ∃ H J:A[X],∃ Z:A,Tri f H P Q J Z∧H.map π=h₀∧P∣H-U:=by
 obtain ⟨H,J,Z,hh,he,hu,hv,hj,ej,hz,hk⟩:=e.liftLink df hp hq dp dq ep eq eu ev c
 have hc:∀ p q:B[X],IsCoprime p q→ p∣h₀-q→IsCoprime p h₀:=by
  rintro p q ⟨a,b,h⟩ ⟨d,hd⟩
  exact ⟨a-b*d,b,by linear_combination h+b*hd⟩
 refine ⟨H,J,Z,⟨hp,hq,hj,df,hh,hz,two,hk,?_,?_,?_,?_,?_,?_⟩,he,hu⟩
 ·apply coprime_lift π e.lift hp.1;rw [ep,eq];exact c.cp
 ·apply coprime_lift π e.lift hq.1;rw [eq,ej];exact cy
 ·apply coprime_lift π e.lift hj.1;rw [ej,ep];exact ct
 ·apply coprime_lift π e.lift hp.1;rw [ep,he];exact hc _ _ cp c.a
 ·apply coprime_lift π e.lift hq.1;rw [eq,he];exact hc _ _ cq c.b
 ·apply coprime_lift π e.lift hj.1;rw [ej,he];exact hc _ _ cr c.c
end
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
structure W where
 i:ℕ
 j:ℕ
 k:ℕ
def W.num (n:ℕ):W:=⟨n,0,0⟩
instance:Add W:=⟨fun x y => ⟨x.i+y.i,x.j+y.j,x.k+y.k⟩⟩
instance:Mul W:=⟨fun x y =>
 let u:=x.j*y.k+x.k*y.j
 let v:=x.k*y.k
 ⟨x.i*y.i+7*u+35*v,x.i*y.j+x.j*y.i+2178*u+2149*v,
  x.i*y.k+x.j*y.j+x.k*y.i+5*u+16*v⟩⟩
instance:Neg W:=⟨fun x => W.num 2186*x⟩
instance:Sub W:=⟨fun x y => x+-y⟩
def W.test (x y:W):Bool:=
 x.i%2187==y.i%2187 && x.j%2187==y.j%2187 && x.k%2187==y.k%2187
variable {B:Type} [CommRing B]
structure Table (B:Type) [CommRing B] where
 a:B
 hz:(2187:B)=0
 ha:a^3-5*a^2+9*a-7=0
namespace Table
variable (t:Table B)
def val (x:W):=(x.i:B)+x.j*t.a+x.k*t.a^2
lemma num (n:ℕ):t.val (W.num n)=(n:B):=by simp [val,W.num]
lemma add (x y:W):t.val (x+y)=t.val x+t.val y:=by
 change t.val ⟨x.i+y.i,x.j+y.j,x.k+y.k⟩=_
 simp only [val,Nat.cast_add];ring
lemma mul (x y:W):t.val (x*y)=t.val x*t.val y:=by
 have h3:7+2178*t.a+5*t.a^2=t.a^3:=by linear_combination -t.ha+t.a*t.hz
 have h4:35+2149*t.a+16*t.a^2=t.a^2*t.a^2:=by linear_combination -(t.a+5)*t.ha+t.a*t.hz
 let u:=x.j*y.k+x.k*y.j
 let v:=x.k*y.k
 change t.val ⟨x.i*y.i+7*u+35*v,x.i*y.j+x.j*y.i+2178*u+2149*v,
  x.i*y.k+x.j*y.j+x.k*y.i+5*u+16*v⟩=_
 dsimp only [u,v]
 simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 linear_combination ((x.j:B)*y.k+x.k*y.j)*h3+((x.k:B)*y.k)*h4
lemma neg (x:W):t.val (-x)= -t.val x:=by
 change t.val (W.num 2186*x)=_
 rw [t.mul,t.num];push_cast;linear_combination t.val x*t.hz
lemma sub (x y:W):t.val (x-y)=t.val x-t.val y:=by
 change t.val (x+-y)=_
 rw [t.add,t.neg,sub_eq_add_neg]
include t in
lemma red (n:ℕ):(n:B)=↑(n%2187:ℕ):=by
 have he:=congrArg (Nat.cast:ℕ→B) (Nat.mod_add_div n 2187)
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,t.hz,zero_mul,add_zero] at he
 exact he.symm
lemma ok {x y:W} (h:x.test y=true):t.val x=t.val y:=by
 simp only [W.test,Bool.and_eq_true,beq_iff_eq] at h
 rw [val,val,t.red x.i,t.red x.j,t.red x.k,t.red y.i,t.red y.j,t.red y.k,
  h.1.1,h.1.2,h.2]
end Table
end C3D.Ch
namespace C3D.Ch
open Polynomial
structure Card where
 s:W
 p:W
 l:W
 d:W
def Card.flip (p:Card):Card:=⟨p.s,p.p,-p.l,-p.d⟩
structure Ink where
 a:W
 b:W
 c:W
 d:W
 u:W
 v:W
def Card.cp (p:Card) (u v w:W):=
 ((v*v+u*(p.s*v+p.p*u))*w).test (W.num 1)
def Card.separate (p q:Card) (w:W):=p.cp (p.s-q.s) (q.p-p.p) w
def Ink.onCard (g:Ink) (p:Card):=
 let y:=g.b+g.a*p.s
 (g.c+y*p.s-g.a*p.p).test p.l && (g.d-y*p.p).test p.d
def Ink.z (g:Ink):=g.a*g.a-W.num 1
def Ink.check (g:Ink) (p q r:Card) (H D:W):=
 let A:=p.s+q.s
 let B:=p.p+q.p+p.s*q.s
 let C:=p.p*q.s+p.s*q.p
 let E:=p.p*q.p
 let z:=g.z
 (z*g.u).test (W.num 1) && (p.separate q g.v) &&
 g.onCard p && g.onCard q && g.onCard r &&
 (W.num 2*g.a*g.b).test (-(z*(A+r.s))) &&
 (g.b*g.b+W.num 2*g.a*g.c).test (z*(B+A*r.s+r.p)) &&
 (W.num 2*(g.a*g.d+g.b*g.c-H)).test (-(z*(C+B*r.s+A*r.p))) &&
 (g.c*g.c+W.num 2*g.b*g.d).test (z*(E+C*r.s+B*r.p)) &&
 (W.num 2*g.c*g.d).test (-(z*(E*r.s+C*r.p))) &&
 (g.d*g.d-D).test (z*E*r.p)
namespace Table
variable {B:Type} [CommRing B] [Nontrivial B] (t:Table B)
noncomputable section
def Q (p:Card):=quad (t.val p.s) (t.val p.p)
def L (p:Card):B[X]:=C (t.val p.l)*X+C (t.val p.d)
def G (g:Ink):B[X]:=C (t.val g.a)*X^3+C (t.val g.b)*X^2+C (t.val g.c)*X+C (t.val g.d)
def F (H D:W):=poly (t.val H) (t.val D)
variable {p q r:Card} {g:Ink} {H D:W}
lemma cp {u v w:W} (h:p.cp u v w=true):
  IsCoprime (t.Q p) (C (t.val u)*X+C (t.val v)):=by
 have e:=congrArg (C:B→+* B[X]) (t.ok (x:=(v*v+u*(p.s*v+p.p*u))*w) (y:=W.num 1) h)
 simp only [t.mul,t.add,t.num,Nat.cast_one,map_mul,map_add,map_one] at e
 refine ⟨C (t.val u)^2*C (t.val w),(C (t.val v)+C (t.val u)*(C (t.val p.s)-X))*C (t.val w),?_⟩
 dsimp only [Q,quad];linear_combination e
lemma separate {w:W} (h:p.separate q w=true):IsCoprime (t.Q p) (t.Q q):=by
 obtain ⟨a,b,hb⟩:=t.cp (p:=p) (u:=p.s-q.s) (v:=q.p-p.p) (w:=w) h
 simp only [Q,quad,t.sub,map_sub] at hb ⊢
 exact ⟨a-b,b,by linear_combination hb⟩
lemma passes (h:g.onCard p=true):t.Q p∣t.G g-t.L p:=by
 simp only [Ink.onCard,Bool.and_eq_true] at h
 have h₁:=congrArg (C:B→+* B[X]) (t.ok h.1)
 have h₂:=congrArg (C:B→+* B[X]) (t.ok h.2)
 simp only [t.mul,t.add,t.sub,map_mul,map_add,map_sub] at h₁ h₂
 refine ⟨C (t.val g.a)*X+C (t.val g.b)+C (t.val g.a)*C (t.val p.s),?_⟩
 dsimp only [Q,quad,G,L];linear_combination X*h₁+h₂
lemma deg (g:Ink):(t.G g).natDegree≤3:=by
 unfold G
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact (natDegree_C_mul_le _ _).trans (by simp)
   ·exact (natDegree_C_mul_le _ _).trans (by simp)
  ·exact (natDegree_C_mul_le _ _).trans (by simp)
 ·simp
set_option maxHeartbeats 2000000 in
lemma checked (h:g.check p q r H D=true):
  Link (t.F H D) (t.Q p) (t.Q q) (t.Q r) (t.L p) (t.L q) (t.L r) (t.G g) (t.val g.z):=by
 simp only [Ink.check,Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀,hc⟩,hp⟩,hq⟩,hr⟩,h₅⟩,h₄⟩,h₃⟩,h₂⟩,h₁⟩,h₆⟩:=h
 refine ⟨quad_spec _ _,t.deg g,?_,t.separate hc,t.passes hp,t.passes hq,t.passes hr,?_⟩
 ·exact isUnit_iff_exists_inv.mpr ⟨t.val g.u,by simpa only [t.mul,t.num,Nat.cast_one] using t.ok h₀⟩
 have e₅:=congrArg (C:B→+* B[X]) (t.ok h₅)
 have e₄:=congrArg (C:B→+* B[X]) (t.ok h₄)
 have e₃:=congrArg (C:B→+* B[X]) (t.ok h₃)
 have e₂:=congrArg (C:B→+* B[X]) (t.ok h₂)
 have e₁:=congrArg (C:B→+* B[X]) (t.ok h₁)
 have e₀:=congrArg (C:B→+* B[X]) (t.ok h₆)
 simp only [G,F,Q,quad,poly,Ink.z,t.mul,t.neg,t.add,t.sub,t.num,Nat.cast_one,Nat.cast_ofNat,
  map_mul,map_neg,map_add,map_sub,map_ofNat,map_one] at e₅ e₄ e₃ e₂ e₁ e₀ ⊢
 linear_combination X^5*e₅+X^4*e₄+X^3*e₃+X^2*e₂+X*e₁+e₀
end
end Table
end C3D.Ch
namespace C3D.Ch.Sample
open Polynomial
def H:W:=⟨804,1425,1965⟩
def D:W:=⟨2008,1385,535⟩
def p0:Card:=⟨⟨1094,1,1093⟩,⟨1093,1,1093⟩,⟨2039,2020,1565⟩,⟨2027,2038,1560⟩⟩
def p1:Card:=⟨⟨0,0,0⟩,⟨2185,2,2186⟩,⟨306,318,1248⟩,⟨626,623,313⟩⟩
def p2:Card:=⟨⟨1865,1705,418⟩,⟨1831,838,514⟩,⟨1787,427,1154⟩,⟨758,1837,1980⟩⟩
def p3:Card:=⟨⟨1090,4,1092⟩,⟨1095,2186,1094⟩,⟨795,769,941⟩,⟨1566,465,783⟩⟩
def r0:Card:=⟨⟨239,1700,989⟩,⟨1737,324,466⟩,⟨1413,526,591⟩,⟨1364,1756,1069⟩⟩
def g0:Ink:=⟨⟨15,2173,3⟩,⟨144,1263,1715⟩,⟨311,310,1251⟩,⟨1409,312,156⟩,⟨1346,1049,1829⟩,⟨1873,1876,937⟩⟩
def r1:Card:=⟨⟨1445,1570,1684⟩,⟨1088,2180,1769⟩,⟨1173,2059,1602⟩,⟨1775,1586,2115⟩⟩
def g1:Ink:=⟨⟨732,1877,1475⟩,⟨1976,918,275⟩,⟨419,167,1512⟩,⟨376,1942,524⟩,⟨1851,2149,229⟩,⟨2134,714,2140⟩⟩
def r2:Card:=⟨⟨1426,2022,1492⟩,⟨2109,138,2035⟩,⟨1055,90,60⟩,⟨1844,1727,1253⟩⟩
def g2:Ink:=⟨⟨822,2037,1753⟩,⟨318,872,1715⟩,⟨666,228,60⟩,⟨2116,363,890⟩,⟨1048,1110,683⟩,⟨1039,904,1970⟩⟩
def r3:Card:=⟨⟨227,2081,551⟩,⟨1194,117,1666⟩,⟨1494,1082,1383⟩,⟨346,2018,1871⟩⟩
def g3:Ink:=⟨⟨2022,740,1002⟩,⟨1230,588,586⟩,⟨565,965,1404⟩,⟨1483,309,576⟩,⟨1760,1169,1328⟩,⟨1985,1674,1559⟩⟩
def r4:Card:=⟨⟨1688,147,679⟩,⟨894,120,2151⟩,⟨593,576,431⟩,⟨1708,2185,51⟩⟩
def g4:Ink:=⟨⟨1468,273,1586⟩,⟨443,998,645⟩,⟨907,1257,1273⟩,⟨2014,466,2025⟩,⟨1804,1958,1628⟩,⟨687,2140,1474⟩⟩
def r5:Card:=⟨⟨1370,1195,1927⟩,⟨73,1267,1837⟩,⟨1565,571,740⟩,⟨710,715,1296⟩⟩
def g5:Ink:=⟨⟨529,1836,1543⟩,⟨1932,1721,2092⟩,⟨1495,712,54⟩,⟨767,266,2100⟩,⟨52,784,1187⟩,⟨318,2037,463⟩⟩
def r6:Card:=⟨⟨1160,224,413⟩,⟨1170,1143,118⟩,⟨687,1658,258⟩,⟨841,1163,1535⟩⟩
def g6:Ink:=⟨⟨1086,1004,1500⟩,⟨1311,1554,1930⟩,⟨547,1703,150⟩,⟨19,1176,144⟩,⟨1547,1097,53⟩,⟨1327,1465,487⟩⟩
def r7:Card:=⟨⟨1800,1503,948⟩,⟨1726,1988,311⟩,⟨522,1785,1455⟩,⟨401,1820,1312⟩⟩
def g7:Ink:=⟨⟨2043,193,699⟩,⟨1083,2163,137⟩,⟨191,361,1416⟩,⟨749,1341,873⟩,⟨716,590,1070⟩,⟨537,455,2019⟩⟩
def r8:Card:=⟨⟨1370,1195,1927⟩,⟨73,1267,1837⟩,⟨1565,571,740⟩,⟨710,715,1296⟩⟩
def g8:Ink:=⟨⟨1101,1183,687⟩,⟨876,633,257⟩,⟨1640,484,2037⟩,⟨2168,1011,2043⟩,⟨1547,1097,53⟩,⟨129,613,1528⟩⟩
def r9:Card:=⟨⟨200,1349,152⟩,⟨792,1098,1480⟩,⟨303,647,2169⟩,⟨409,1004,188⟩⟩
def g9:Ink:=⟨⟨732,1301,984⟩,⟨102,1203,1456⟩,⟨784,1913,975⟩,⟨832,2019,741⟩,⟨1268,917,905⟩,⟨2131,148,82⟩⟩
def r10:Card:=⟨⟨1043,2119,2032⟩,⟨1438,688,1402⟩,⟨173,1057,1868⟩,⟨1913,1147,1077⟩⟩
def g10:Ink:=⟨⟨1944,580,1587⟩,⟨429,831,1571⟩,⟨584,640,177⟩,⟨326,1539,132⟩,⟨614,1334,1751⟩,⟨252,1375,1573⟩⟩
def r11:Card:=⟨⟨1409,215,449⟩,⟨1494,1890,1069⟩,⟨1809,5,1983⟩,⟨1714,1817,236⟩⟩
def g11:Ink:=⟨⟨402,842,1803⟩,⟨279,1203,1060⟩,⟨1336,2153,1125⟩,⟨775,1824,2157⟩,⟨146,866,1379⟩,⟨253,358,667⟩⟩
def r12:Card:=⟨⟨1410,1218,2040⟩,⟨811,962,1451⟩,⟨1386,1812,1581⟩,⟨419,2045,1258⟩⟩
def g12:Ink:=⟨⟨456,2050,1668⟩,⟨846,1641,392⟩,⟨2,1186,1020⟩,⟨1865,1545,2127⟩,⟨2096,2072,761⟩,⟨2166,1820,1896⟩⟩
def r13:Card:=⟨⟨1457,383,1874⟩,⟨1920,114,313⟩,⟨30,2051,1341⟩,⟨976,2036,1205⟩⟩
def g13:Ink:=⟨⟨888,1226,1050⟩,⟨420,246,1378⟩,⟨1414,1448,885⟩,⟨1960,1770,123⟩,⟨839,2147,1964⟩,⟨481,1045,613⟩⟩
def r14:Card:=⟨⟨1410,1218,2040⟩,⟨811,962,1451⟩,⟨1386,1812,1581⟩,⟨419,2045,1258⟩⟩
def g14:Ink:=⟨⟨1299,961,1137⟩,⟨1767,1941,809⟩,⟨773,739,1302⟩,⟨227,417,2064⟩,⟨839,2147,1964⟩,⟨132,749,1029⟩⟩
def r15:Card:=⟨⟨1556,394,1156⟩,⟨31,757,340⟩,⟨1445,184,1238⟩,⟨1712,2050,1446⟩⟩
def g15:Ink:=⟨⟨1911,535,336⟩,⟨2028,114,44⟩,⟨992,1483,1605⟩,⟨1409,1983,1965⟩,⟨1358,2123,512⟩,⟨1857,1960,1627⟩⟩
def r16:Card:=⟨⟨1370,461,455⟩,⟨1599,1227,502⟩,⟨1239,1901,744⟩,⟨1390,2102,581⟩⟩
def g16:Ink:=⟨⟨1332,686,1689⟩,⟨651,1845,421⟩,⟨265,2003,612⟩,⟨1663,1485,330⟩,⟨140,1700,2006⟩,⟨2170,1336,1504⟩⟩
def r17:Card:=⟨⟨1073,1084,1426⟩,⟨1192,874,1639⟩,⟨320,346,1406⟩,⟨1361,604,1431⟩⟩
def g17:Ink:=⟨⟨1314,1579,1992⟩,⟨1023,387,425⟩,⟨1655,1351,1131⟩,⟨68,756,1290⟩,⟨1919,1451,1904⟩,⟨1179,622,1024⟩⟩
def r18:Card:=⟨⟨1193,1853,296⟩,⟨288,1800,61⟩,⟨27,1697,1020⟩,⟨364,1277,1028⟩⟩
def g18:Ink:=⟨⟨975,1541,1464⟩,⟨963,753,2056⟩,⟨1510,785,1464⟩,⟨574,1803,2076⟩,⟨854,479,302⟩,⟨1357,430,1090⟩⟩
def r19:Card:=⟨⟨18,1710,531⟩,⟨601,830,1520⟩,⟨1440,264,141⟩,⟨1463,1811,394⟩⟩
def g19:Ink:=⟨⟨546,670,2082⟩,⟨1071,1758,455⟩,⟨860,895,1836⟩,⟨1589,735,939⟩,⟨2012,2048,533⟩,⟨1659,1823,1668⟩⟩
def r20:Card:=⟨⟨1751,613,1336⟩,⟨1822,1243,859⟩,⟨1256,1858,1502⟩,⟨1379,49,867⟩⟩
def g20:Ink:=⟨⟨1869,283,678⟩,⟨207,57,1157⟩,⟨32,2101,1854⟩,⟨1760,519,1614⟩,⟨1409,1301,983⟩,⟨744,1372,1717⟩⟩
def r21:Card:=⟨⟨2066,2168,8⟩,⟨1593,2061,1276⟩,⟨1548,1976,1740⟩,⟨796,1394,371⟩⟩
def g21:Ink:=⟨⟨678,2030,1131⟩,⟨1620,1554,1723⟩,⟨1525,959,2178⟩,⟨490,111,1896⟩,⟨50,275,1226⟩,⟨1144,688,1423⟩⟩
def r22:Card:=⟨⟨1193,253,1984⟩,⟨688,379,868⟩,⟨797,2182,1520⟩,⟨407,247,1794⟩⟩
def g22:Ink:=⟨⟨240,1390,1596⟩,⟨1242,2172,113⟩,⟨320,895,1566⟩,⟨248,888,399⟩,⟨581,419,461⟩,⟨816,31,151⟩⟩
def r23:Card:=⟨⟨671,458,125⟩,⟨1278,1107,1924⟩,⟨963,311,1569⟩,⟨2119,782,1334⟩⟩
def g23:Ink:=⟨⟨1740,275,1185⟩,⟨1881,87,742⟩,⟨1885,1436,1980⟩,⟨1516,66,1572⟩,⟨842,1742,56⟩,⟨1918,1399,964⟩⟩
def r24:Card:=⟨⟨1512,27,135⟩,⟨592,1514,188⟩,⟨792,1614,1572⟩,⟨950,1271,1285⟩⟩
def g24:Ink:=⟨⟨1608,823,165⟩,⟨1710,1290,1580⟩,⟨257,121,1062⟩,⟨491,1824,318⟩,⟨1886,887,857⟩,⟨894,212,129⟩⟩
def r25:Card:=⟨⟨581,1081,607⟩,⟨850,1135,1066⟩,⟨229,1139,2134⟩,⟨160,743,1950⟩⟩
def g25:Ink:=⟨⟨1524,1040,402⟩,⟨666,2139,391⟩,⟨607,1364,1719⟩,⟨805,1470,1140⟩,⟨1454,617,236⟩,⟨78,310,1825⟩⟩
def r26:Card:=⟨⟨1512,27,135⟩,⟨592,1514,188⟩,⟨792,1614,1572⟩,⟨950,1271,1285⟩⟩
def g26:Ink:=⟨⟨1608,823,165⟩,⟨1710,1290,1580⟩,⟨257,121,1062⟩,⟨491,1824,318⟩,⟨1886,887,857⟩,⟨894,212,129⟩⟩
def r27:Card:=⟨⟨1607,1108,850⟩,⟨2065,1783,1120⟩,⟨662,805,1619⟩,⟨1298,445,2154⟩⟩
def g27:Ink:=⟨⟨1689,1120,570⟩,⟨1062,1047,770⟩,⟨1175,1066,387⟩,⟨1247,1419,885⟩,⟨1049,590,263⟩,⟨888,715,772⟩⟩
def r28:Card:=⟨⟨374,674,719⟩,⟨1548,1890,466⟩,⟨1881,1148,84⟩,⟨499,1133,821⟩⟩
def g28:Ink:=⟨⟨363,959,1455⟩,⟨288,384,823⟩,⟨337,1310,1989⟩,⟨1858,2172,411⟩,⟨860,1886,20⟩,⟨1873,742,208⟩⟩
def r29:Card:=⟨⟨2120,28,2065⟩,⟨1579,2107,1147⟩,⟨14,1777,215⟩,⟨2027,1039,2019⟩⟩
def g29:Ink:=⟨⟨447,796,1137⟩,⟨1980,102,2012⟩,⟨581,1093,252⟩,⟨1814,1797,1614⟩,⟨1481,860,1613⟩,⟨1104,1795,448⟩⟩
def r30:Card:=⟨⟨1535,161,584⟩,⟨360,486,466⟩,⟨1341,1985,1515⟩,⟨337,1484,1766⟩⟩
def g30:Ink:=⟨⟨876,2012,888⟩,⟨99,600,1039⟩,⟨202,1283,2124⟩,⟨1291,336,1140⟩,⟨563,1427,2099⟩,⟨1036,931,1504⟩⟩
def r31:Card:=⟨⟨162,81,405⟩,⟨1780,164,566⟩,⟨1764,2019,33⟩,⟨1598,380,1042⟩⟩
def g31:Ink:=⟨⟨420,310,489⟩,⟨468,1344,1310⟩,⟨149,1930,684⟩,⟨842,474,642⟩,⟨779,563,1100⟩,⟨57,725,129⟩⟩
def r32:Card:=⟨⟨1742,1054,1822⟩,⟨364,1216,1012⟩,⟨391,896,784⟩,⟨160,1931,222⟩⟩
def g32:Ink:=⟨⟨228,905,1212⟩,⟨99,195,229⟩,⟨256,338,1098⟩,⟨859,660,1545⟩,⟨1670,1940,1424⟩,⟨1077,202,1096⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c0:g0.check p0 p1 r0 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c1:g1.check r0 p3 r1 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c2:g2.check r1.flip p3 r2 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c3:g3.check r2.flip p3 r3 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c4:g4.check r3.flip p1.flip r4 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c5:g5.check r4.flip p1.flip r5 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c6:g6.check r5.flip p1.flip r6 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c7:g7.check p0 r6.flip r7 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c8:g8.check p1 r6.flip r8 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c9:g9.check r7.flip r8.flip r9 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c10:g10.check p1 r9.flip r10 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c11:g11.check r7.flip r10.flip r11 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c12:g12.check r11.flip p2 r12 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c13:g13.check r12.flip p0.flip r13 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c14:g14.check p0 r13.flip r14 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c15:g15.check p1 r13.flip r15 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c16:g16.check r14.flip r15.flip r16 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c17:g17.check p1 r16.flip r17 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c18:g18.check r14.flip r17.flip r18 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c19:g19.check p0 r18.flip r19 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c20:g20.check p1 r18.flip r20 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c21:g21.check r19.flip r20.flip r21 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c22:g22.check p1 r21.flip r22 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c23:g23.check r19.flip r22.flip r23 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c24:g24.check p0 r23.flip r24 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c25:g25.check r24.flip r0.flip r25 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c26:g26.check p0 r23.flip r26 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c27:g27.check p1 r23.flip r27 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c28:g28.check r26.flip r27.flip r28 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c29:g29.check p1 r28.flip r29 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c30:g30.check r26.flip r29.flip r30 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c31:g31.check p0 r30.flip r31 H D=true:=by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
lemma c32:g32.check r31.flip r0.flip r32 H D=true:=by decide +kernel
end C3D.Ch.Sample
namespace C3D.Ch
open Polynomial IsLocalRing
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [Nontrivial A]
variable {π:A→+* B} {f p q r h:A[X]} {s a b z:A}
variable {t:Table B}
def Hit (t:Table B) (π:A→+* B) (f:A[X]) (p:Card):=Arc π f (t.Q p) (t.L p)
namespace Sample
variable (t:Table B) {p₁ p₂ p₃:Card} {w:Ink}
lemma flip (x:Hit t π f p₁):Hit t π f p₁.flip:=by
 have he:t.L p₁.flip=-t.L p₁:=by
  simp only [Table.L,Card.flip,t.neg,map_neg];ring
 unfold Hit;rw [he]
 exact Arc.neg x
lemma add (e:Chart π) (df:f.natDegree≤6) (ef:f.map π=t.F H D)
  (x:Hit t π f p₁) (y:Hit t π f p₂)
  (c:w.check p₁ p₂ p₃ H D=true):Hit t π f p₃:=by
 have hh:=t.checked c
 rw [←ef] at hh
 exact e.run df x y hh
set_option maxHeartbeats 1400000 in
lemma trace (e:Chart π) (df:f.natDegree≤6) (ef:f.map π=t.F H D)
  (hp0:Hit t π f p0) (hp1:Hit t π f p1) (hp2:Hit t π f p2)
  (hp3:Hit t π f p3):Hit t π f r25.flip∧Hit t π f r32.flip:=by
 have hr0:=add t e df ef hp0 hp1 c0
 have hr1:=add t e df ef hr0 hp3 c1
 have hr2:=add t e df ef (flip t hr1) hp3 c2
 have hr3:=add t e df ef (flip t hr2) hp3 c3
 have hr4:=add t e df ef (flip t hr3) (flip t hp1) c4
 have hr5:=add t e df ef (flip t hr4) (flip t hp1) c5
 have hr6:=add t e df ef (flip t hr5) (flip t hp1) c6
 have hr7:=add t e df ef hp0 (flip t hr6) c7
 have hr8:=add t e df ef hp1 (flip t hr6) c8
 have hr9:=add t e df ef (flip t hr7) (flip t hr8) c9
 have hr10:=add t e df ef hp1 (flip t hr9) c10
 have hr11:=add t e df ef (flip t hr7) (flip t hr10) c11
 have hr12:=add t e df ef (flip t hr11) hp2 c12
 have hr13:=add t e df ef (flip t hr12) (flip t hp0) c13
 have hr14:=add t e df ef hp0 (flip t hr13) c14
 have hr15:=add t e df ef hp1 (flip t hr13) c15
 have hr16:=add t e df ef (flip t hr14) (flip t hr15) c16
 have hr17:=add t e df ef hp1 (flip t hr16) c17
 have hr18:=add t e df ef (flip t hr14) (flip t hr17) c18
 have hr19:=add t e df ef hp0 (flip t hr18) c19
 have hr20:=add t e df ef hp1 (flip t hr18) c20
 have hr21:=add t e df ef (flip t hr19) (flip t hr20) c21
 have hr22:=add t e df ef hp1 (flip t hr21) c22
 have hr23:=add t e df ef (flip t hr19) (flip t hr22) c23
 have hr24:=add t e df ef hp0 (flip t hr23) c24
 have hr25:=add t e df ef (flip t hr24) (flip t hr0) c25
 have hr26:=add t e df ef hp0 (flip t hr23) c26
 have hr27:=add t e df ef hp1 (flip t hr23) c27
 have hr28:=add t e df ef (flip t hr26) (flip t hr27) c28
 have hr29:=add t e df ef hp1 (flip t hr28) c29
 have hr30:=add t e df ef (flip t hr26) (flip t hr29) c30
 have hr31:=add t e df ef hp0 (flip t hr30) c31
 have hr32:=add t e df ef (flip t hr31) (flip t hr0) c32
 exact ⟨flip t hr25,flip t hr32⟩
end Sample
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
variable {π:A→+* B} {f p q r h:A[X]} {s a b z:A}
variable {x y l w:B[X]}
lemma lift_poly (u:(ResidueField A)[X]):
  ∃ v:A[X],v.map (residue A)=u:=by
 exact Polynomial.map_surjective _ residue_surjective u
lemma Arc.jet (d:Arc π f y w)
  (φ:B→+* ResidueField A) (eφ:φ.comp π=residue A)
  (hp:Quad p) (ep:p.map π=x) (eh:x∣h.map π-l)
  (hs:residue A s=0) (he:y.map φ=x.map φ) (hw:w.map φ=l.map φ)
  (hd:x∣y-x-C (π s)*l*shift x (π a) (π a)):
  Jet f h p π s a a:=by
 obtain ⟨P,U,hP,hU,eP,eU⟩:=d.point
 have h₁:P.map (residue A)=p.map (residue A):=by
  rw [←eφ,←Polynomial.map_map,←Polynomial.map_map,eP,ep,he]
 have h₂:P.map (residue A)∣U.map (residue A)-h.map (residue A):=by
  have h₃:=Polynomial.map_dvd φ eU
  have h₄:=Polynomial.map_dvd φ eh
  rw [Polynomial.map_sub,he,hw] at h₃
  rw [Polynomial.map_sub] at h₄
  rw [h₁,←eφ,←Polynomial.map_map,←Polynomial.map_map,←Polynomial.map_map,ep]
  convert dvd_sub h₃ h₄ using 1;ring
 obtain ⟨v,hv⟩:=h₂
 obtain ⟨V,hV⟩:=lift_poly v
 refine ⟨P,U-P*V,hP,?_,h₁,?_,?_⟩
 ·rw [show (U-P*V)^2-f=U^2-f+P*(P*V^2-2*V*U) by ring]
  exact dvd_add hU (dvd_mul_right _ _)
 ·rw [Polynomial.map_sub,Polynomial.map_mul,hV,←hv];ring
 have hq:=hp.map π
 have hq':=hP.map π
 rw [ep] at hq;rw [eP] at hq'
 rw [eP,ep]
 have hm:=dvd_modByMonic_sub (h.map π*shift x (π a) (π a)) x
 have hd':x∣y-vary x (h.map π) (π s) (π a) (π a):=by
  convert dvd_sub hd (dvd_mul_of_dvd_right (dvd_add hm
   (dvd_mul_of_dvd_left eh (shift x (π a) (π a)))) (C (π s))) using 1
  unfold vary;ring
 have hlt:(y-x).natDegree≤1:=by
  rw [show y-x=(C (y.coeff 1)-C (x.coeff 1))*X+(C (y.coeff 0)-C (x.coeff 0))
   by linear_combination hq'.eq - hq.eq]
  rw [←map_sub,←map_sub]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
 have ht:=natDegree_modByMonic_lt (h.map π*shift x (π a) (π a)) hq.1 hq.ne
 rw [hq.2] at ht
 apply sub_eq_zero.mp;apply monic_vanish hq.1 hd'
 rw [vary,←sub_sub,hq.2]
 exact lt_of_le_of_lt (natDegree_sub_le_of_le hlt
  ((natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ ht))) (by decide)
lemma normalize_step (tr:Tri f h p q r z) (hs:residue A s=0)
  (hs':(π s)^2=0) (hx:∀ w:A,π w=0→ s*27∣w)
  (m:Jet f h p π s (25*a-9) (25*a-9)):Step f h p s (a-9):=by
 obtain ⟨i,j,hm⟩:=(tr.multiple hs hs' m 13).lift tr.ph tr.cp hx
 refine ⟨i+12*a-4,j+12*a-4,?_⟩
 push_cast at hm
 convert hm using 1 <;> ring
end C3D.Ch
namespace C3D.Ch
open Polynomial IsLocalRing
def W.root:W:=⟨0,1,0⟩
def Card.test (p q e:Card) (n:ℕ):=
 let b:=W.num n*(W.num 25*W.root-W.num 9)
 q.s.test (p.s+b*(p.l+p.d)+W.num n*W.num 27*e.s) &&
 q.p.test (p.p+b*(p.l*p.p+p.d*(p.s-W.num 1))+W.num n*W.num 27*e.p) &&
 q.l.test (p.l+W.num 3*e.l) && q.d.test (p.d+W.num 3*e.d)
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
variable {π:A→+* B} {f p q r h:A[X]} {s a b z:A}
variable {x y l w:B[X]}
lemma poly_motion {S P L E d:B}:
  quad S P∣quad (S+d*(L+E)) (P+d*(L*P+E*(S-1)))-quad S P-
   C d*(C L*X+C E)*shift (quad S P) 1 1:=by
 have hm:(quad S P).coeff 1= -S:=by simp [quad,coeff_X_pow]
 refine ⟨C d*C L,?_⟩
 unfold shift;rw [hm]
 simp only [quad,map_add,map_neg,map_mul,map_sub,map_one];ring
lemma apply_motion {S P L E d n:B}:
  quad S P∣quad (S+n*d*(L+E)) (P+n*d*(L*P+E*(S-1)))-quad S P-
   C n*(C L*X+C E)*shift (quad S P) d d:=by
 convert poly_motion (S:=S) (P:=P) (L:=L) (E:=E) (d:=n*d) using 1
 simp only [shift,map_mul,map_one];ring
set_option maxHeartbeats 1700000 in
lemma Table.offset (t:Table B) {u v e:Card} {n:ℕ}
  (tr:Tri f h p q r z)
  (φ:B→+* ResidueField A) (eφ:φ.comp π=residue A) (ea:π a=t.a)
  (h₃:residue A 3=0) (hn:residue A n=0)
  (hh:(π (n:A))^2=0) (hx:∀ w:A,π w=0↔(n:A)*27∣w)
  (ep:p.map π=t.Q u) (eh:t.Q u∣h.map π-t.L u)
  (hy:Hit t π f v) (hc:u.test v e n=true):Step f h p n (a-9):=by
 have hz:(n:B)*27=0:=by
  simpa only [map_mul,map_natCast,map_ofNat] using (hx ((n:A)*27)).mpr dvd_rfl
 have hn':φ n=0:=by rw [←map_natCast π n,←RingHom.comp_apply,eφ,hn]
 have ht':φ 3=0:=by
  have h:φ (π 3)=0:=by rw [←RingHom.comp_apply,eφ,h₃]
  rwa [map_ofNat π] at h
 have ert:t.val W.root=t.a:=by simp [Table.val,W.root]
 simp only [Card.test,Bool.and_eq_true] at hc
 obtain ⟨⟨⟨hs,hp⟩,hl⟩,hd⟩:=hc
 have s₁:=t.ok hs
 have s₂:=t.ok hp
 have s₃:=t.ok hl
 have s₄:=t.ok hd
 simp only [t.mul,t.add,t.num,t.sub,ert,Nat.cast_ofNat,Nat.cast_one,hz,zero_mul,add_zero] at s₁ s₂ s₃ s₄
 apply normalize_step tr hn hh (fun w => (hx w).mp)
 refine Arc.jet hy φ eφ tr.ph ep eh hn ?_ ?_ ?_
 ·simp only [Q,quad,s₁,s₂,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
   Polynomial.map_C,map_add,map_mul,hn',map_zero,zero_mul,add_zero]
 ·simp only [L,s₃,s₄,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
   map_add,map_mul,ht',map_zero,zero_mul,add_zero]
 ·rw [map_sub,map_mul,ea,map_ofNat,map_ofNat,map_natCast]
  simp only [Q,L,s₁,s₂]
  exact apply_motion
end C3D.Ch
namespace C3D.Ch.Sample
lemma result27:p0.test r25.flip ⟨⟨1746,660,1416⟩,⟨776,1839,2038⟩,⟨2160,405,954⟩,⟨729,531,1017⟩⟩ 27=true:=by decide +kernel
lemma result81:p0.test r32.flip ⟨⟨1704,621,1394⟩,⟨780,1867,2041⟩,⟨648,1215,1404⟩,⟨1458,1593,135⟩⟩ 81=true:=by decide +kernel
end C3D.Ch.Sample
namespace C3D.Ch
open Polynomial IsLocalRing
noncomputable section
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
structure Seed (A:Type) where
 s:A
 p:A
 l:A
 d:A
def Seed.Q (u:Seed A):=quad u.s u.p
def Seed.L (u:Seed A):A[X]:=C u.l*X+C u.d
def Seed.good (u:Seed A) (f:A[X]):=u.Q∣u.L^2-f
lemma Seed.rule {u:Seed A} {H D:A}
  (h₁:u.l^2*u.s+2*u.l*u.d=(u.s^2-u.p)*(u.s^3-3*u.p*u.s+2*H))
  (h₂:u.d^2-u.l^2*u.p=(H-u.s*u.p)^2+D-H^2-(u.s^2-u.p)^2*u.p):
  u.good (poly H D):=by
 refine ⟨C u.l^2-((X+C u.s)*(X^3+C H+((C u.s^2-C u.p)*X+C H-C u.s*C u.p))+
  (C u.s^2-C u.p)^2),?_⟩
 have e₁:=congrArg (C:A→+* A[X]) h₁
 have e₂:=congrArg (C:A→+* A[X]) h₂
 simp only [Q,L,quad,poly,map_add,map_sub,map_mul,map_pow,map_ofNat] at e₁ e₂ ⊢
 linear_combination X*e₁+e₂
def Fits (u:Seed A) (a:A) (p:Card):Prop:=
 ∀ {B:Type} [CommRing B] [Nontrivial B] (π:A→+* B) (t:Table B),
  π a=t.a→ u.Q.map π=t.Q p∧u.L.map π=t.L p
lemma Fits.hit {u:Seed A} {p:Card} {a:A} {f:A[X]}
  (e:Fits u a p) (d:u.good f) {π:A→+* B} {t:Table B} (ha:π a=t.a):
  Hit t π f p:=by
 obtain ⟨eq,el⟩:=e π t ha
 exact ⟨u.Q,u.L,quad_spec _ _,d,eq,by rw [el,sub_self];exact dvd_zero _⟩
lemma Fits.make {u:Seed A} {p:Card} {a:A}
  (e:∀ {B:Type} [CommRing B] [Nontrivial B] (π:A→+* B) (t:Table B),
   π a=t.a→π u.s=t.val p.s∧π u.p=t.val p.p∧π u.l=t.val p.l∧π u.d=t.val p.d):
  Fits u a p:=by
 intro B _ _ π t ea
 obtain ⟨he,hf,hg,hi⟩:=e π t ea
 simp [Seed.Q,Seed.L,quad,Table.Q,Table.L,he,hf,hg,hi]
lemma char3Unit (ht:residue A 3=0) (d:ℕ) (hd:d%3=1∨d%3=2):
  IsUnit (d:A):=by
 apply (residue_ne_zero_iff_isUnit _).mp
 have he:(3:ResidueField A)=0:=by simpa only [map_ofNat] using ht
 have ht':(2:ResidueField A)≠0:=by
  intro h;apply one_ne_zero (α:=ResidueField A);linear_combination he-h
 have hm:=congrArg (Nat.cast:ℕ→ResidueField A) (Nat.mod_add_div d 3)
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,he,zero_mul,add_zero] at hm
 rw [map_natCast,←hm];rcases hd with h|h <;> simp [h,ht']
lemma size6 (H D:A):(poly H D).natDegree≤6:=by
 have hm:((X:A[X])^3+C H).natDegree≤3:=
  (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
 unfold poly
 refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
 ·rw [sq];exact natDegree_mul_le_of_le hm hm
 ·rw [←map_pow,natDegree_C];decide
 ·simp
end
end C3D.Ch
namespace C3D.Ch.Sample
open Polynomial IsLocalRing
variable {A B:Type} [CommRing A] [CommRing B] [Nontrivial B] [IsLocalRing A]
variable {a H₀ D₀:A} {u v w l:Seed A} {h p q r:A[X]} {z:A}
def Spells (a x:A) (b:W):Prop:=
 ∀ {B:Type} [CommRing B] [Nontrivial B] (π:A→+* B) (t:Table B),
  π a=t.a→π x=t.val b
structure Pack (a H₀ D₀:A) (u v w l:Seed A):Prop where
 ht:residue A 3=0
 ha:a^3-5*a^2+9*a-7=0
 eH:Spells a H₀ H
 eD:Spells a D₀ D
 gu:u.good (poly H₀ D₀)
 gv:v.good (poly H₀ D₀)
 gw:w.good (poly H₀ D₀)
 gl:l.good (poly H₀ D₀)
 fu:Fits u a p0
 fv:Fits v a p1
 fw:Fits w a p2
 fl:Fits l a p3
lemma Pack.ef (c:Pack a H₀ D₀ u v w l) (π:A→+* B) (t:Table B) (ha:π a=t.a):
  (poly H₀ D₀).map π=t.F H D:=by
 simp [Table.F,poly,c.eH π t ha,c.eD π t ha]
lemma Pack.table (c:Pack a H₀ D₀ u v w l) (π:A→+* B) (hm:(2187:B)=0):
  ∃ t:Table B,π a=t.a:=by
 refine ⟨⟨π a,hm,?_⟩,rfl⟩
 simpa [map_ofNat] using congrArg π c.ha
set_option maxHeartbeats 900000 in
lemma Pack.tri (c:Pack a H₀ D₀ u v w l):
  ∃ h r:A[X],∃ z:A,Tri (poly H₀ D₀) h u.Q v.Q r z∧u.Q∣h-u.L:=by
 let π:=residue A
 have h3:(3:ResidueField A)=0:=by simpa only [map_ofNat] using c.ht
 obtain ⟨t,ea⟩:=c.table π (by linear_combination 729*h3)
 have e:Chart π:=⟨fun x hx => (residue_ne_zero_iff_isUnit _).mp hx.ne_zero⟩
 have hc:=t.checked c0
 rw [←c.ef π t ea] at hc
 obtain ⟨eu,hu⟩:=c.fu π t ea
 obtain ⟨ev,hv⟩:=c.fv π t ea
 have ht:IsUnit (2:A):=by simpa using char3Unit c.ht 2 (by decide)
 obtain ⟨h,r,z,tr,_,d⟩:=e.tri (size6 _ _) (quad_spec _ _) (quad_spec _ _) c.gu c.gv eu ev
  (by rw [hu,sub_self];exact dvd_zero _) (by rw [hv,sub_self];exact dvd_zero _) hc ht
  (t.separate (w:=⟨672,364,1096⟩) (by decide +kernel))
  (t.separate (w:=⟨219,1049,129⟩) (by decide +kernel))
  (t.cp (p:=p0) (u:=p0.l) (v:=p0.d) (w:=⟨2097,1462,1313⟩) (by decide +kernel))
  (t.cp (p:=p1) (u:=p1.l) (v:=p1.d) (w:=⟨403,1729,790⟩) (by decide +kernel))
  (t.cp (p:=r0) (u:=r0.l) (v:=r0.d) (w:=⟨1680,842,10⟩) (by decide +kernel))
 exact ⟨h,r,z,tr,d⟩
set_option maxHeartbeats 1300000 in
lemma Pack.step (c:Pack a H₀ D₀ u v w l)
  (tr:Tri (poly H₀ D₀) h u.Q v.Q r z) (du:u.Q∣h-u.L) (n:ℕ)
  (hn:n=27∨n=81):Step (poly H₀ D₀) h u.Q n (a-9):=by
 have hs:residue A n=0:=by
  have h3:(3:ResidueField A)=0:=by simpa only [map_ofNat] using c.ht
  rw [map_natCast]
  rcases hn with rfl|rfl <;> push_cast
  ·linear_combination 9*h3
  ·linear_combination 27*h3
 let I:Ideal A:=Ideal.span {(n:A)*27}
 have hm:I≤ maximalIdeal A:=by
  rw [Ideal.span_singleton_le_iff_mem,←residue_eq_zero_iff,map_mul,hs,zero_mul]
 letI:Nontrivial (A ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr
  (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (maximalIdeal.isMaximal A)) hm)
 let π:=Ideal.Quotient.mk I
 let φ:A ⧸ I→+* ResidueField A:=Ideal.Quotient.factor hm
 have hφ:φ.comp π=residue A:=rfl
 have e:Chart π:=by
  refine ⟨fun x hx => (residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [←hφ,RingHom.comp_apply];exact (hx.map φ).ne_zero
 have hx (x:A):π x=0↔(n:A)*27∣x:=by
  rw [Ideal.Quotient.eq_zero_iff_mem];exact Ideal.mem_span_singleton
 have hh:(π (n:A))^2=0:=by
  rw [←map_pow,hx,sq]
  apply mul_dvd_mul_left
  rcases hn with rfl|rfl <;> push_cast
  ·exact dvd_rfl
  ·exact ⟨3,by ring⟩
 have he:(2187:A ⧸ I)=0:=by
  have er:π 2187=(2187:A ⧸ I):=by rw [map_ofNat]
  rw [←er,hx]
  rcases hn with rfl|rfl <;> push_cast
  ·exact ⟨3,by ring⟩
  ·exact ⟨1,by ring⟩
 obtain ⟨t,ea⟩:=c.table π he
 obtain ⟨h₁,h₂⟩:=trace t e (size6 _ _) (c.ef π t ea)
  (Fits.hit c.fu c.gu ea) (Fits.hit c.fv c.gv ea) (Fits.hit c.fw c.gw ea) (Fits.hit c.fl c.gl ea)
 obtain ⟨eu,hu⟩:=c.fu π t ea
 have ed:=Polynomial.map_dvd π du
 rw [eu,Polynomial.map_sub,hu] at ed
 rcases hn with rfl|rfl
 ·exact t.offset tr φ hφ ea c.ht hs hh hx eu ed h₁ result27
 ·exact t.offset tr φ hφ ea c.ht hs hh hx eu ed h₂ result81
end C3D.Ch.Sample
namespace C3D.Ch.Sample
open Polynomial IsLocalRing Lc
variable {F:Type} [Field F] [CharZero F] {σ τ:F ≃+* F} {v:Pl F}
lemma inscribe {a:FR σ τ v} (ht:residue (FR σ τ v) 3=0)
  (n:FR σ τ v) (d:ℕ) (hd:d%3=1∨d%3=2) (p:W)
  (e:∀ {B:Type} [CommRing B] [Nontrivial B] (π:FR σ τ v→+* B) (t:Table B),
   π a=t.a→π n=(d:B)*t.val p):
  ∃ x:FR σ τ v,(x:F)=(n:F)/d∧Spells a x p:=by
 have h:=char3Unit ht d hd
 obtain ⟨u,hu⟩:=h.exists_right_inv
 let x:=u*n
 have he:d*x=n:=by dsimp [x];rw [←mul_assoc,hu,one_mul]
 refine ⟨x,?_,?_⟩
 ·have he':=congrArg (FR σ τ v).subtype he
  have hd':=(h.map (FR σ τ v).subtype).ne_zero
  simp only [map_mul,map_natCast] at he' hd'
  apply (eq_div_iff hd').mpr
  rw [mul_comm];exact he'
 intro B _ _ π t ea
 apply (h.map π).mul_right_inj.mp
 rw [←map_mul,he,map_natCast];exact e π t ea
variable {a:F} {a₀ H₀ D₀:FR σ τ v}
set_option maxHeartbeats 2000000 in
lemma seed0 (ht:residue (FR σ τ v) 3=0) (ea:(a₀:F)=a)
  (ha:a^3-5*a^2+9*a-7=0)
  (hH:(H₀:F)=(30+(-159)*a+(57)*a^2)/49) (hD:(D₀:F)=(-23+(68)*a+(-29)*a^2)/49):
  ∃ u:Seed (FR σ τ v),u.good (poly H₀ D₀)∧Fits u a₀ p0∧
   u.s=1+u.p∧(↑(u.L.eval 1):F)*a=5-2*a∧IsUnit (1-u.p):=by
 subst a
 let a:F:=a₀
 obtain ⟨s,es,ms⟩:=inscribe (a:=a₀) ht (1+(2)*a₀+(-1)*a₀^2) 2 (by decide) p0.s (by
  intro B _ _ π t ea
  simp only [Table.val,p0,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-1+(0)*t.a+(-1)*t.a^2)*t.hz)
 change (s:F)=(1+(2)*a+(-1)*a^2)/2 at es
 obtain ⟨p,ep,mp⟩:=inscribe (a:=a₀) ht (-1+(2)*a₀+(-1)*a₀^2) 2 (by decide) p0.p (by
  intro B _ _ π t ea
  simp only [Table.val,p0,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-1+(0)*t.a+(-1)*t.a^2)*t.hz)
 change (p:F)=(-1+(2)*a+(-1)*a^2)/2 at ep
 obtain ⟨l,el,ml⟩:=inscribe (a:=a₀) ht (115+(-151)*a₀+(40)*a₀^2) 14 (by decide) p0.l (by
  intro B _ _ π t ea
  simp only [Table.val,p0,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-13+(-13)*t.a+(-10)*t.a^2)*t.hz)
 change (l:F)=(115+(-151)*a+(40)*a^2)/14 at el
 obtain ⟨d,ed,md⟩:=inscribe (a:=a₀) ht (-53+(101)*a₀+(-30)*a₀^2) 14 (by decide) p0.d (by
  intro B _ _ π t ea
  simp only [Table.val,p0,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-13+(-13)*t.a+(-10)*t.a^2)*t.hz)
 change (d:F)=(-53+(101)*a+(-30)*a^2)/14 at ed
 let u:Seed (FR σ τ v):=⟨s,p,l,d⟩
 have hu:u.good (poly H₀ D₀):=by
  apply Seed.rule
  all_goals apply Subtype.ext
  ·change (l:F)^2*(s:F)+2*(l:F)*(d:F)=((s:F)^2-p)*((s:F)^3-3*(p:F)*s+2*H₀)
   rw [el,ed,es,ep,hH]
   linear_combination (a^7/32-5*a^6/32+9*a^5/32-7*a^4/32-6969*a^3/1568+30605*a^2/1568-32425*a/1568+961/224)*ha
  ·change (d:F)^2-(l:F)^2*p=((H₀:F)-(s:F)*p)^2+D₀-(H₀:F)^2-((s:F)^2-p)^2*p
   rw [el,ed,es,ep,hH,hD]
   linear_combination (-a^7/32+5*a^6/32-9*a^5/32+7*a^4/32+6969*a^3/1568-30605*a^2/1568+33225*a/1568-10727/1568)*ha
 have hf:Fits u a₀ p0:=by
  apply Fits.make
  intro B _ _ π t he
  exact ⟨ms π t he,mp π t he,ml π t he,md π t he⟩
 refine ⟨u,hu,hf,?_,?_,?_⟩
 ·apply Subtype.ext;change (s:F)=1+(p:F);rw [es,ep];ring
 ·simp only [Seed.L,eval_add,eval_mul,eval_C,eval_X,mul_one]
  change ((l:F)+(d:F))*a=5-2*a
  rw [el,ed]
  linear_combination (5/7)*ha
 ·refine isUnit_iff_exists_inv.mpr ⟨3-a₀,?_⟩
  apply Subtype.ext
  change (1-(p:F))*(3-a)=1
  rw [ep];linear_combination -ha/2
set_option maxHeartbeats 2000000 in
lemma seed1 (ht:residue (FR σ τ v) 3=0) (ea:(a₀:F)=a)
  (ha:a^3-5*a^2+9*a-7=0)
  (hH:(H₀:F)=(30+(-159)*a+(57)*a^2)/49) (hD:(D₀:F)=(-23+(68)*a+(-29)*a^2)/49):
  ∃ u:Seed (FR σ τ v),u.good (poly H₀ D₀)∧Fits u a₀ p1:=by
 subst a
 let a:F:=a₀
 obtain ⟨s,es,ms⟩:=inscribe (a:=a₀) ht (0+(0)*a₀+(0)*a₀^2) 1 (by decide) p1.s (by
  intro B _ _ π t ea
  simp only [Table.val,p1,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (0+(0)*t.a+(0)*t.a^2)*t.hz)
 rw [Nat.cast_one] at es
 change (s:F)=(0+(0)*a+(0)*a^2)/1 at es
 obtain ⟨p,ep,mp⟩:=inscribe (a:=a₀) ht (-2+(2)*a₀+(-1)*a₀^2) 1 (by decide) p1.p (by
  intro B _ _ π t ea
  simp only [Table.val,p1,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-1+(0)*t.a+(-1)*t.a^2)*t.hz)
 rw [Nat.cast_one] at ep
 change (p:F)=(-2+(2)*a+(-1)*a^2)/1 at ep
 obtain ⟨l,el,ml⟩:=inscribe (a:=a₀) ht (-45+(39)*a₀+(-12)*a₀^2) 7 (by decide) p1.l (by
  intro B _ _ π t ea
  simp only [Table.val,p1,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-1+(-1)*t.a+(-4)*t.a^2)*t.hz)
 change (l:F)=(-45+(39)*a+(-12)*a^2)/7 at el
 obtain ⟨d,ed,md⟩:=inscribe (a:=a₀) ht (8+(-13)*a₀+(4)*a₀^2) 7 (by decide) p1.d (by
  intro B _ _ π t ea
  simp only [Table.val,p1,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-2+(-2)*t.a+(-1)*t.a^2)*t.hz)
 change (d:F)=(8+(-13)*a+(4)*a^2)/7 at ed
 let u:Seed (FR σ τ v):=⟨s,p,l,d⟩
 have hu:u.good (poly H₀ D₀):=by
  apply Seed.rule
  all_goals apply Subtype.ext
  ·change (l:F)^2*(s:F)+2*(l:F)*(d:F)=((s:F)^2-p)*((s:F)^3-3*(p:F)*s+2*H₀)
   rw [el,ed,es,ep,hH]
   linear_combination (120/49-30*a/7)*ha
  ·change (d:F)^2-(l:F)^2*p=((H₀:F)-(s:F)*p)^2+D₀-(H₀:F)^2-((s:F)^2-p)^2*p
   rw [el,ed,es,ep,hH,hD]
   linear_combination (95*a^3/49-65*a^2/7+765*a/49-535/49)*ha
 have hf:Fits u a₀ p1:=by
  apply Fits.make
  intro B _ _ π t he
  exact ⟨ms π t he,mp π t he,ml π t he,md π t he⟩
 exact ⟨u,hu,hf⟩
set_option maxHeartbeats 2000000 in
lemma seed2 (ht:residue (FR σ τ v) 3=0) (ea:(a₀:F)=a)
  (ha:a^3-5*a^2+9*a-7=0)
  (hH:(H₀:F)=(30+(-159)*a+(57)*a^2)/49) (hD:(D₀:F)=(-23+(68)*a+(-29)*a^2)/49):
  ∃ u:Seed (FR σ τ v),u.good (poly H₀ D₀)∧Fits u a₀ p2:=by
 subst a
 let a:F:=a₀
 obtain ⟨s,es,ms⟩:=inscribe (a:=a₀) ht (-26+(29)*a₀+(-7)*a₀^2) 68 (by decide) p2.s (by
  intro B _ _ π t ea
  simp only [Table.val,p2,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-58+(-53)*t.a+(-13)*t.a^2)*t.hz)
 change (s:F)=(-26+(29)*a+(-7)*a^2)/68 at es
 obtain ⟨p,ep,mp⟩:=inscribe (a:=a₀) ht (-151+(122)*a₀+(-40)*a₀^2) 68 (by decide) p2.p (by
  intro B _ _ π t ea
  simp only [Table.val,p2,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-57+(-26)*t.a+(-16)*t.a^2)*t.hz)
 change (p:F)=(-151+(122)*a+(-40)*a^2)/68 at ep
 obtain ⟨l,el,ml⟩:=inscribe (a:=a₀) ht (-34877735+(24056756)*a₀+(-6040841)*a₀^2) 10066448 (by decide) p2.l (by
  intro B _ _ π t ea
  simp only [Table.val,p2,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-8241253+(-1954420)*t.a+(-5314459)*t.a^2)*t.hz)
 change (l:F)=(-34877735+(24056756)*a+(-6040841)*a^2)/10066448 at el
 obtain ⟨d,ed,md⟩:=inscribe (a:=a₀) ht (270412+(1098215)*a₀+(-459387)*a₀^2) 1438064 (by decide) p2.d (by
  intro B _ _ π t ea
  simp only [Table.val,p2,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-498300+(-1207419)*t.a+(-1302161)*t.a^2)*t.hz)
 change (d:F)=(270412+(1098215)*a+(-459387)*a^2)/1438064 at ed
 let u:Seed (FR σ τ v):=⟨s,p,l,d⟩
 have hu:u.good (poly H₀ D₀):=by
  apply Seed.rule
  all_goals apply Subtype.ext
  ·change (l:F)^2*(s:F)+2*(l:F)*(d:F)=((s:F)^2-p)*((s:F)^3-3*(p:F)*s+2*H₀)
   rw [el,ed,es,ep,hH]
   linear_combination (16807*a^7/1453933568-132055*a^6/726966784+5456787*a^5/1453933568-11277007*a^4/363483392+160883569126353*a^3/984381360413696-646343498137861*a^2/1722667380723968-4012327829817481*a/6890669522895872+1294578003443435/3445334761447936)*ha
  ·change (d:F)^2-(l:F)^2*p=((H₀:F)-(s:F)*p)^2+D₀-(H₀:F)^2-((s:F)^2-p)^2*p
   rw [el,ed,es,ep,hH,hD]
   linear_combination (-12005*a^7/181741696+702121*a^6/726966784-24641757*a^5/1453933568+179134837*a^4/1453933568-987856533462327*a^3/3445334761447936-1027012950277297*a^2/3445334761447936+12277426535834079*a/6890669522895872-2115237213334919/984381360413696)*ha
 have hf:Fits u a₀ p2:=by
  apply Fits.make
  intro B _ _ π t he
  exact ⟨ms π t he,mp π t he,ml π t he,md π t he⟩
 exact ⟨u,hu,hf⟩
set_option maxHeartbeats 2000000 in
lemma seed3 (ht:residue (FR σ τ v) 3=0) (ea:(a₀:F)=a)
  (ha:a^3-5*a^2+9*a-7=0)
  (hH:(H₀:F)=(30+(-159)*a+(57)*a^2)/49) (hD:(D₀:F)=(-23+(68)*a+(-29)*a^2)/49):
  ∃ u:Seed (FR σ τ v),u.good (poly H₀ D₀)∧Fits u a₀ p3:=by
 subst a
 let a:F:=a₀
 obtain ⟨s,es,ms⟩:=inscribe (a:=a₀) ht (-7+(8)*a₀+(-3)*a₀^2) 2 (by decide) p3.s (by
  intro B _ _ π t ea
  simp only [Table.val,p3,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-1+(0)*t.a+(-1)*t.a^2)*t.hz)
 change (s:F)=(-7+(8)*a+(-3)*a^2)/2 at es
 obtain ⟨p,ep,mp⟩:=inscribe (a:=a₀) ht (3+(-2)*a₀+(1)*a₀^2) 2 (by decide) p3.p (by
  intro B _ _ π t ea
  simp only [Table.val,p3,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-1+(-2)*t.a+(-1)*t.a^2)*t.hz)
 change (p:F)=(3+(-2)*a+(1)*a^2)/2 at ep
 obtain ⟨l,el,ml⟩:=inscribe (a:=a₀) ht (195+(-169)*a₀+(52)*a₀^2) 14 (by decide) p3.l (by
  intro B _ _ π t ea
  simp only [Table.val,p3,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-5+(-5)*t.a+(-6)*t.a^2)*t.hz)
 change (l:F)=(195+(-169)*a+(52)*a^2)/14 at el
 obtain ⟨d,ed,md⟩:=inscribe (a:=a₀) ht (54+(-51)*a₀+(27)*a₀^2) 14 (by decide) p3.d (by
  intro B _ _ π t ea
  simp only [Table.val,p3,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-10+(-3)*t.a+(-5)*t.a^2)*t.hz)
 change (d:F)=(54+(-51)*a+(27)*a^2)/14 at ed
 let u:Seed (FR σ τ v):=⟨s,p,l,d⟩
 have hu:u.good (poly H₀ D₀):=by
  apply Seed.rule
  all_goals apply Subtype.ext
  ·change (l:F)^2*(s:F)+2*(l:F)*(d:F)=((s:F)^2-p)*((s:F)^3-3*(p:F)*s+2*H₀)
   rw [el,ed,es,ep,hH]
   linear_combination (243*a^7/32-2025*a^6/32+7587*a^5/32-16299*a^4/32+144615*a^3/224-96437*a^2/224+116913*a/1568+65663/1568)*ha
  ·change (d:F)^2-(l:F)^2*p=((H₀:F)-(s:F)*p)^2+D₀-(H₀:F)^2-((s:F)^2-p)^2*p
   rw [el,ed,es,ep,hH,hD]
   linear_combination (81*a^7/32-621*a^6/32+2295*a^5/32-5073*a^4/32+48457*a^3/224-37921*a^2/224+77769*a/1568+30533/1568)*ha
 have hf:Fits u a₀ p3:=by
  apply Fits.make
  intro B _ _ π t he
  exact ⟨ms π t he,mp π t he,ml π t he,md π t he⟩
 exact ⟨u,hu,hf⟩
lemma build_pack (ht:residue (FR σ τ v) 3=0) (ha:(a₀:F)^3-5*(a₀:F)^2+9*(a₀:F)-7=0):
  ∃ (H₀ D₀:FR σ τ v) (u v' w l:Seed (FR σ τ v)),
  Pack a₀ H₀ D₀ u v' w l∧(H₀:F)=(30+(-159)*(a₀:F)+57*(a₀:F)^2)/49∧
  (D₀:F)=(-23+68*(a₀:F)+(-29)*(a₀:F)^2)/49∧u.s=1+u.p∧
  (↑(u.L.eval 1):F)*(a₀:F)=5-2*(a₀:F)∧IsUnit (1-u.p):=by
 let a:F:=a₀
 obtain ⟨H₀,eH₀,mH₀⟩:=inscribe (a:=a₀) ht (30+(-159)*a₀+(57)*a₀^2) 49 (by decide) H (by
  intro B _ _ π t ea
  simp only [Table.val,H,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-18+(-32)*t.a+(-44)*t.a^2)*t.hz)
 change (H₀:F)=(30+(-159)*a+(57)*a^2)/49 at eH₀
 obtain ⟨D₀,eD₀,mD₀⟩:=inscribe (a:=a₀) ht (-23+(68)*a₀+(-29)*a₀^2) 49 (by decide) D (by
  intro B _ _ π t ea
  simp only [Table.val,D,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,map_zero,ea,
   Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linear_combination (-45+(-31)*t.a+(-12)*t.a^2)*t.hz)
 change (D₀:F)=(-23+(68)*a+(-29)*a^2)/49 at eD₀
 obtain ⟨u,gu,fu,hu,he,et⟩:=seed0 ht (a₀:=a₀) rfl ha eH₀ eD₀
 obtain ⟨v',gv,fv⟩:=seed1 ht (a₀:=a₀) rfl ha eH₀ eD₀
 obtain ⟨w,gw,fw⟩:=seed2 ht (a₀:=a₀) rfl ha eH₀ eD₀
 obtain ⟨l,gl,fl⟩:=seed3 ht (a₀:=a₀) rfl ha eH₀ eD₀
 exact ⟨H₀,D₀,u,v',w,l,⟨ht,Subtype.ext ha,mH₀,mD₀,gu,gv,gw,gl,fu,fv,fw,fl⟩,eH₀,eD₀,hu,he,et⟩
end C3D.Ch.Sample
namespace C3D
open Polynomial IsLocalRing Lc Ch Ch.Sample
variable {F:Type} [Field F] [CharZero F] {σ τ:F ≃+* F} {v:Pl F}
variable {a j k ρ:F}
lemma eval_unit {A:Type} [CommRing A] {p q:A[X]} (h:IsCoprime p q) (hp:p.eval 1=0):
  IsUnit (q.eval 1):=by
 obtain ⟨i,j,e⟩:=h
 have he:=congrArg (Polynomial.eval 1) e
 rw [eval_add,eval_mul,eval_mul,hp,mul_zero,zero_add,eval_one] at he
 exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans he⟩
set_option maxHeartbeats 1200000 in
lemma make_calibration (ht:At v (3:F) 2) (e:Data σ τ a j k ρ) (ha:At v a 0):
  Calibration σ τ v ((2*j*k-a*(j+k))/a^2) ((j-k)/a) a j k:=by
 let a₀:FR σ τ v:=⟨a,e.fa,ha.ge⟩
 obtain ⟨H₀,D₀,u,w,b,l,c,hH,hD,hu,he,et⟩:=
  build_pack (a₀:=a₀) (FR.residue_three σ τ ht) e.minimal
 obtain ⟨h,r,z,tr,dh⟩:=c.tri
 have ep:u.Q=(X-1)*(X-C u.p):=by
  simp only [Seed.Q,quad,hu,map_add,map_one];ring
 have hz:u.Q.eval 1=0:=by simp [ep]
 obtain ⟨s,hs⟩:=dh
 have hv:h.eval 1=u.L.eval 1:=by
  apply sub_eq_zero.mp;rw [←eval_sub,hs,eval_mul,hz,zero_mul]
 refine ⟨u.Q,w.Q,r,h,u.p,z,H₀,D₀,a₀,?_,?_,rfl,tr,ep,et,?_,eval_unit tr.cp hz,eval_unit tr.pq hz,?_,?_⟩
 ·rw [hH]
  change (30+(-159)*a+57*a^2)/49=_
  rw [div_eq_div_iff (by norm_num) (pow_ne_zero _ ha.nz)]
  apply mul_left_cancel₀ ha.nz
  linear_combination -2*49*e.prod+49*a^2*e.sum+(57*a^2+126*a+98)*e.minimal
 ·rw [hD]
  change (-23+68*a+(-29)*a^2)/49=_
  rw [div_pow,div_eq_div_iff (by norm_num) (pow_ne_zero _ ha.nz)]
  apply mul_left_cancel₀ ha.nz
  linear_combination 4*49*e.prod-49*a*(j+k+5-a)*e.sum-(29*a^2+77*a+196)*e.minimal
 ·rw [hv];apply (eq_div_iff ha.nz).mpr
  change (↑(u.L.eval 1):F)*a=5-2*a at he
  linear_combination he-e.sum
 ·simpa only [Nat.cast_ofNat] using c.step tr ⟨s,hs⟩ 27 (Or.inl rfl)
 ·simpa only [Nat.cast_ofNat] using c.step tr ⟨s,hs⟩ 81 (Or.inr rfl)
theorem finish (e:Data σ τ a j k ρ)
  (c:Sieve σ τ v ((2*j*k-a*(j+k))/a^2) ((j-k)/a) ρ)
  (ha:At v a 0) (hj:At v j 0) (hk:At v k 0)
  (sh:Short σ τ v ((2*j*k-a*(j+k))/a^2) ((j-k)/a) ρ a j k):
  type_of% @OMA.S_oeis_a245621.main:=by
 refine solve e c ha hj hk sh ?_
 intro x T n hn hx ft h hc
 exact calibrated_move (make_calibration c.h3 e ha) c.h3 c.hρ c.sq c.hδ ha hj hk
  rfl rfl x n T hn hx ft h hc
end C3D
namespace C3D.Lc
variable {F K:Type} [Field F] [Field K] {v:Pl F}
structure Screen (v:Pl F) (K:Type) [Field K] where
 red:F→K
 van:∀ {x:F},Hi v x 0→(red x=0↔Hi v x 1)
 plus:∀ {x y:F},Hi v x 0→Hi v y 0→ red (x+y)=red x+red y
 times:∀ {x y:F},Hi v x 0→Hi v y 0→ red (x*y)=red x*red y
 one:red 1=1
 onto:∀ a:K,∃ x,Hi v x 0∧red x=a
structure Red (t:Screen v K) (x:F) (a:K):Prop where
 high:Hi v x 0
 val:t.red x=a
namespace Red
variable {t:Screen v K} {x y z:F} {a b c:K}
lemma add (h:Red t x a) (g:Red t y b):Red t (x+y) (a+b):=
 ⟨h.high.add g.high,by rw [t.plus h.high g.high,h.val,g.val]⟩
lemma mul (h:Red t x a) (g:Red t y b):Red t (x*y) (a*b):=
 ⟨h.high.mul g.high,by rw [t.times h.high g.high,h.val,g.val]⟩
lemma one (t:Screen v K):Red t 1 1:=⟨(At.one _).ge,t.one⟩
lemma zero (t:Screen v K):Red t 0 0:=
 ⟨Hi.zero _ _,(t.van (Hi.zero _ _)).mpr (Hi.zero _ _)⟩
lemma num (t:Screen v K) (n:ℕ):Red t n n:=by
 induction n with
 | zero => simpa using zero t
 | succ n ih => simpa using ih.add (one t)
lemma two (t:Screen v K):Red t 2 2:=by simpa using num t 2
lemma three (t:Screen v K):Red t 3 3:=by simpa using num t 3
lemma neg (h:Red t x a):Red t (-x) (-a):=by
 refine ⟨h.high.neg,eq_neg_of_add_eq_zero_left ?_⟩
 rw [←h.val,←t.plus h.high.neg h.high,neg_add_cancel,(zero t).val]
lemma sub (h:Red t x a) (g:Red t y b):Red t (x-y) (a-b):=by
 rw [sub_eq_add_neg,sub_eq_add_neg];exact h.add g.neg
lemma pow (h:Red t x a) (n:ℕ):Red t (x^n) (a^n):=by
 induction n with
 | zero => simpa using one t
 | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
lemma eq (h:Red t x a) (g:Red t x b):a=b:=h.val.symm.trans g.val
lemma change (h:Red t x a) (e:a=b):Red t x b:=e▸h
lemma of_eq (h:Red t x a) (e:y=x):Red t y a:=e.symm▸h
lemma same (h:Red t x a) (g:Red t y b) (e:x=y):a=b:=h.eq (g.of_eq e)
lemma nil (h:Red t x a) (ha:a=0):Hi v x 1:=(t.van h.high).mp (h.val.trans ha)
lemma of_high (t:Screen v K) (h:Hi v x 1):Red t x 0:=
 ⟨h.mono (by decide),(t.van (h.mono (by decide))).mpr h⟩
lemma unit (h:Red t x a) (ha:a≠0):At v x 0:=by
 rcases h.high.split with h'|h'
 ·exact h'
 exact (ha (h.eq (of_high t h'))).elim
lemma ne (h:Red t x a) (ha:At v x 0):a≠0:=by
 intro e;have:=ha.bound (h.nil e);omega
lemma close (h:Red t x a) (g:Red t y a):Cl v x y 1:=(h.sub g).nil (sub_self _)
lemma div (h:Red t x a) (g:Red t y b) (hb:b≠0):Red t (x/y) (a/b):=by
 have hv:=g.unit hb
 have hw:Hi v (x/y) 0:=h.high.div hv
 refine ⟨hw,(eq_div_iff hb).mpr ?_⟩
 rw [←g.val,←t.times hw g.high,div_mul_cancel₀ _ hv.nz,h.val]
lemma solve (h:Red t x a) (g:Red t y b) (hb:b≠0)
  (e:z*y=x) (ec:c*b=a):Red t z c:=by
 rw [(eq_div_iff (g.unit hb).nz).mpr e,(eq_div_iff hb).mpr ec]
 exact h.div g hb
lemma of_pow {n:ℕ} (h:Red t (x^n) a) (hn:0<n):
  ∃ b,Red t x b∧b^n=a:=by
 have hw:Hi v x 0:=by
  by_cases ex:x=0
  ·rw [ex];exact Hi.zero _ _
  obtain ⟨i,hi⟩:=exactOrZero v ex
  have hh:=(hi.pow n).bound h.high
  exact hi.ge.mono (by nlinarith)
 have hu:Red t x (t.red x):=⟨hw,rfl⟩
 exact ⟨_,hu,(hu.pow _).eq h⟩
lemma lc (h:Red t x a) (ha:a≠0) (e:∃ u:K,u^3=a):LC v x:=by
 obtain ⟨u,rfl⟩:=e
 obtain ⟨y,hy,he⟩:=t.onto u
 exact lcLeading (h.unit ha) (h.close ((show Red t y u from ⟨hy,he⟩).pow 3))
lemma lc_cube (h:Red t x a) (e:LC v x):∃ u:K,u^3=a:=by
 by_cases ha:a=0
 ·exact ⟨0,by simp [ha]⟩
 obtain ⟨u,n,hu,he⟩:=e
 have hn:=(h.unit ha).eq (he.atVal ((hu.pow 3).change (by norm_num:(↑(3:ℕ):ℤ)*n=3*n)) (by omega))
 have hn':n=0:=by omega
 subst n
 have g:Red t u (t.red u):=⟨hu.ge,rfl⟩
 have h₀:=(h.sub (g.pow 3)).eq (of_high t he)
 exact ⟨_,(sub_eq_zero.mp h₀).symm⟩
end Red
end C3D.Lc
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {σ τ:F ≃+* F} {b:Bool}
variable {H δ ρ R L S P u d p s R' L' U V W:F}
def denom (U V W s p:F):=(1+U)*(s^2+p)+2*(V+W)*s
structure Project (δ ρ U V W S R L s p:F):Prop where
 h:p*(1+U+U^2)=V^2+V*W+W^2
 t:s*(1+U+U^2)= -(U*S+(1+U)*(V+W))
 d:p*(V-W)=δ*(U-1)
 r:R*denom U V W s p*ρ= -(U-1)*(s^2-p)
 l:L*denom U V W s p= -p*((V+W)*(p+s^2)+2*(1+U)*p*s)
 nz:denom U V W s p≠0
structure Radicals (σ τ:F ≃+* F) (b:Bool) (δ R L P U V W:F):Prop where
 x:(1-R)*U^3=1+R
 y:(1-R)*V^3=L+δ*R
 z:(1-R)*W^3=L-δ*R
 prod:V*W=P*U
 su:σ U=U
 tu:τ U=(if b then U⁻¹ else U)
 sv:σ V=W
 tv:τ V=(if b then W/U else V)
set_option maxHeartbeats 1200000 in
lemma Extracted.project (e:Extracted σ τ b H δ R L S P u d p s)
  (hr:R'*(2*d*s+p+s^2)*ρ= -u*(s^2-p))
  (hl:L'*(2*d*s+p+s^2)= -p*(d*p+d*s^2+2*p*s))
  (hq:2*d*s+p+s^2≠0):
  ∃ U V W,Radicals σ τ b δ R L P U V W∧Project δ ρ U V W S R' L' s p∧
   u*(U+1)=U-1∧d*(U+1)=V+W:=by
 obtain ⟨U,V,W,x,y,z,m,i,j,k,l,hu,hd,hp,hs,nu,nu',nv⟩:=e.witness
 have hq':denom U V W s p=(U+1)*(2*d*s+p+s^2):=by
  unfold denom;linear_combination -2*s*hd
 have h₁:(U+1)^2*u^2=(U-1)^2:=by rw [←mul_pow,mul_comm _ u,hu]
 have h₂:(U+1)^2*d^2=(V+W)^2:=by rw [←mul_pow,mul_comm _ d,hd]
 refine ⟨U,V,W,⟨x,y,z,m,i,j,k,l⟩,⟨?_,?_,hp,?_,?_,?_⟩,hu,hd⟩
 ·linear_combination ((U+1)^2*e.inv.a+(P-p)*h₁+4*h₂+4*m)/4
 ·linear_combination ((U+1)^2*hs+(S-s)*h₁-4*(U+1)*hd)/4
 ·rw [hq'];linear_combination (U+1)*hr-(s^2-p)*hu
 ·rw [hq'];linear_combination (U+1)*hl-p*(p+s^2)*hd
 ·rw [hq'];exact mul_ne_zero nu' hq
lemma Radicals.initial {a j k x:F}
  (e:Radicals σ τ false ((j-k)/a) ((-a*x)/(2-a*x)) ((2-(j+k)*x)/(2-a*x)) P U V W)
  (ha:a≠0) (hn:2-a*x≠0):
  U^3=1-a*x∧V^3=1-j*x∧W^3=1-k*x:=by
 have ex:=e.x
 have ey:=e.y
 have ez:=e.z
 field_simp [hn,ha] at ex ey ez
 refine ⟨?_,?_,?_⟩
 ·linear_combination ex/2
 ·linear_combination ey/2
 ·linear_combination ez/2
end C3D
namespace C3D.Mod47
open Lc
structure E where
 a:ℕ
 b:ℕ
def n (x:ℕ):E:=⟨x,0⟩
def r:E:=⟨0,1⟩
def ω:E:=⟨23,24⟩
instance:Add E:=⟨fun x y => ⟨(x.a+y.a)%47,(x.b+y.b)%47⟩⟩
instance:Mul E:=⟨fun x y => ⟨(x.a*y.a+44*x.b*y.b)%47,(x.a*y.b+x.b*y.a)%47⟩⟩
instance:Neg E:=⟨fun x => n 46*x⟩
instance:Sub E:=⟨fun x y => x+-y⟩
def E.eq (x y:E):Bool:=x.a%47==y.a%47 && x.b%47==y.b%47
def E.ok (x:E):Bool:=(x.a*x.a+3*x.b*x.b)%47 != 0
def E.sq (x:E):=x*x
def E.cu (x:E):=x*x*x
def E.char (x:E):=(x.sq.sq.sq.sq*x.sq.sq*x.sq*x).sq.sq.sq.sq.sq
variable {K:Type} [Field K]
structure Base (K:Type) [Field K] where
 b:K
 zero:(47:K)=0
 square:b^2= -3
 powers:∀ u:K,u^2209=u
namespace Base
variable (c:Base K)
def ev (x:E):=(x.a:K)+x.b*c.b
include c in
lemma rem (i:ℕ):(↑(i%47:ℕ):K)=i:=by
 have h:=congrArg (Nat.cast:ℕ→K) (Nat.mod_add_div i 47)
 rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,c.zero,zero_mul,add_zero] at h
lemma num (i:ℕ):c.ev (n i)=i:=by simp [ev,n]
lemma root:c.ev r=c.b:=by simp [ev,r]
lemma add (x y:E):c.ev (x+y)=c.ev x+c.ev y:=by
 change c.ev ⟨(x.a+y.a)%47,(x.b+y.b)%47⟩=_
 simp only [ev,c.rem,Nat.cast_add];ring
lemma mul (x y:E):c.ev (x*y)=c.ev x*c.ev y:=by
 change c.ev ⟨(x.a*y.a+44*x.b*y.b)%47,(x.a*y.b+x.b*y.a)%47⟩=_
 simp only [ev,c.rem,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 linear_combination (x.b:K)*y.b*c.zero-(x.b:K)*y.b*c.square
lemma neg (x:E):c.ev (-x)= -c.ev x:=by
 change c.ev (n 46*x)=_
 rw [c.mul,c.num];push_cast;linear_combination c.ev x*c.zero
lemma sub (x y:E):c.ev (x-y)=c.ev x-c.ev y:=by
 change c.ev (x+-y)=_
 rw [c.add,c.neg,sub_eq_add_neg]
lemma sq (x:E):c.ev x.sq=c.ev x^2:=by rw [E.sq,c.mul,pow_two]
lemma cu (x:E):c.ev x.cu=c.ev x^3:=by rw [E.cu,c.mul,c.mul];ring
lemma eq {x y:E} (h:x.eq y=true):c.ev x=c.ev y:=by
 simp only [E.eq,Bool.and_eq_true,beq_iff_eq] at h
 rw [ev,ev,←c.rem x.a,←c.rem x.b,h.1,h.2,c.rem,c.rem]
lemma nz {x:E} (h:x.ok=true):c.ev x≠0:=by
 simp only [E.ok,bne_iff_ne] at h
 letI:Fact (Nat.Prime 47):=⟨by decide⟩
 haveI:CharP K 47:=(CharP.charP_iff_prime_eq_zero (by decide)).mpr c.zero
 have ht:(↑(x.a*x.a+3*x.b*x.b:ℕ):K)≠0:=mt (CharP.cast_eq_zero_iff K 47 _).mp
  (mt Nat.mod_eq_zero_of_dvd h)
 push_cast at ht
 intro e;apply ht;unfold ev at e
 linear_combination ((x.a:K)-x.b*c.b)*e+(x.b:K)^2*c.square
lemma noncube {x:E} (hx:x.ok=true) (h:(x.char-n 1).ok=true):
  ¬ ∃ u:K,u^3=c.ev x:=by
 rintro ⟨u,hu⟩
 have hn:=c.nz h
 apply hn
 rw [c.sub,c.num,sub_eq_zero,Nat.cast_one]
 unfold E.char
 simp only [c.sq,c.mul,←hu]
 apply mul_left_cancel₀ (show u≠0 by intro e;exact c.nz hx (by rw [←hu,e];ring))
 rw [mul_one];exact (show _=u^2209 by ring).trans (c.powers u)
end Base
variable {F:Type} [Field F] {v:Pl F} {τ:F ≃+* F} {ρ:F}
structure Spot (v:Pl F) (K:Type) [Field K] (τ:F ≃+* F) (ρ:F) where
 t:Screen v K
 c:Base K
 rho:Red t ρ c.b
 fix:∀ {x:F} {z:K},τ x=x→Red t x z→ z^47=z
namespace Spot
variable (g:Spot v K τ ρ)
lemma root {x:F} {m:ℕ} (h:Red g.t (x^3) ((m:K)^3)) (e:τ x=x):
  Red g.t x m:=by
 obtain ⟨b,hb,he⟩:=h.of_pow (by decide)
 have hc:=g.fix e hb
 have hd:=g.fix (map_natCast τ m) (Red.num g.t m)
 have q (y:K) (hy:y^47=y):(y^3)^31=y:=by
  have h₁:(y^3)^31=y^47*y^46:=by ring
  rw [h₁,hy,←pow_succ'];exact hy
 exact hb.change (by rw [←q b hc,he,q _ hd])
lemma mod (m:ℕ):Red g.t m (↑(m%47:ℕ)):=(Red.num g.t m).change (g.c.rem m).symm
end Spot
end C3D.Mod47
namespace C3D.Mod47
open Lc
structure Frame where
 x:E
 y:E
 z:E
 s:E
 p:E
variable {F K:Type} [Field F] [Field K] {v:Pl F} {τ:F ≃+* F} {ρ:F}
variable {δ R L S P U V W s p:F} {a b e m h j k:E} {o:Frame} {g:Spot v K τ ρ}
structure Scene (g:Spot v K τ ρ) (δ R L s p:F) (o:Frame):Prop where
 x:Red g.t ((1+R)/(1-R)) (g.c.ev o.x)
 y:Red g.t ((L+δ*R)/(1-R)) (g.c.ev o.y)
 z:Red g.t ((L-δ*R)/(1-R)) (g.c.ev o.z)
 s:Red g.t s (g.c.ev o.s)
 p:Red g.t p (g.c.ev o.p)
def Frame.last (o:Frame) (δ M R L:E):=
 (M-R).ok && (o.x*(M-R)).eq (M+R) && (o.y*(M-R)).eq (L+δ*R) &&
  (o.z*(M-R)).eq (L-δ*R)
def Frame.endpoints (o:Frame) (δ U V W:E):=
 let Q:=(n 1+U)*(o.s.sq+o.p)+n 2*(V+W)*o.s
 let R:=-(U-n 1)*(o.s.sq-o.p)
 let L:=-o.p*((V+W)*(o.p+o.s.sq)+n 2*(n 1+U)*o.p*o.s)
 o.last δ (Q*r) R (L*r)
def Frame.reg (o:Frame) (δ U V W S:E):=
 let A:=n 1+U+U.sq
 A.ok && (o.p*A).eq (V.sq+V*W+W.sq) &&
  (o.s*A).eq (-(U*S+(n 1+U)*(V+W))) && o.endpoints δ U V W
lemma last {M:F} (hδ:Red g.t δ (g.c.ev e))
  (hM:Red g.t M (g.c.ev a)) (hR:Red g.t (R*M) (g.c.ev b))
  (hL:Red g.t (L*M) (g.c.ev m))
  (hs:Red g.t s (g.c.ev o.s)) (hp:Red g.t p (g.c.ev o.p))
  (ck:o.last e a b m=true):Scene g δ R L s p o:=by
 simp only [Frame.last,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨hn,hx⟩,hy⟩,hz⟩:=ck
 have hne:=g.c.nz hn
 have ex:=g.c.eq hx
 have ey:=g.c.eq hy
 have ez:=g.c.eq hz
 simp only [g.c.sub,g.c.mul,g.c.add] at hne ex ey ez
 have hh:=hM.sub hR
 have u:1-R≠0:=by
  intro h;apply (hh.unit hne).nz
  rw [←sub_eq_zero.mp h,one_mul,sub_self]
 refine ⟨(hM.add hR).solve hh hne ?_ ex,(hL.add (hδ.mul hR)).solve hh hne ?_ ey,
  (hL.sub (hδ.mul hR)).solve hh hne ?_ ez,hs,hp⟩
 all_goals rw [show M-R*M=(1-R)*M by ring,←mul_assoc,div_mul_cancel₀ _ u];ring
lemma endpoints (pr:Project δ ρ U V W S R L s p)
  (hδ:Red g.t δ (g.c.ev e)) (hu:Red g.t U (g.c.ev a))
  (hv:Red g.t V (g.c.ev b)) (hw:Red g.t W (g.c.ev m))
  (hs:Red g.t s (g.c.ev o.s)) (hp:Red g.t p (g.c.ev o.p))
  (ck:o.endpoints e a b m=true):Scene g δ R L s p o:=by
 let i:=Red.one g.t
 let j:=Red.two g.t
 apply last (M:=denom U V W s p*ρ) hδ _ _ _ hs hp ck
 ·simp only [g.c.mul,g.c.add,g.c.num,g.c.root,g.c.sq,Nat.cast_ofNat,Nat.cast_one]
  exact ((((i.add hu).mul ((hs.pow 2).add hp)).add ((j.mul (hv.add hw)).mul hs)).mul g.rho)
 ·rw [←mul_assoc,pr.r]
  simp only [g.c.neg,g.c.mul,g.c.sub,g.c.num,g.c.sq,Nat.cast_one]
  exact (hu.sub i).neg.mul ((hs.pow 2).sub hp)
 ·rw [←mul_assoc,pr.l]
  simp only [g.c.neg,g.c.mul,g.c.add,g.c.num,g.c.root,g.c.sq,Nat.cast_one,Nat.cast_ofNat]
  exact (hp.neg.mul (((hv.add hw).mul (hp.add (hs.pow 2))).add
   (((j.mul (i.add hu)).mul hp).mul hs))).mul g.rho
lemma reg (pr:Project δ ρ U V W S R L s p)
  (hδ:Red g.t δ (g.c.ev e)) (hu:Red g.t U (g.c.ev a))
  (hv:Red g.t V (g.c.ev b)) (hw:Red g.t W (g.c.ev m))
  (hS:Red g.t S (g.c.ev h)) (ck:o.reg e a b m h=true):Scene g δ R L s p o:=by
 simp only [Frame.reg,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨hn,hp⟩,hs⟩,hc⟩:=ck
 have hne:=g.c.nz hn
 have ep:=g.c.eq hp
 have es:=g.c.eq hs
 simp only [g.c.mul,g.c.add,g.c.neg,g.c.sq,g.c.num,Nat.cast_one] at hne es ep
 have ht:=(Red.one g.t).add hu
 have ht':=ht.add (hu.pow 2)
 exact endpoints pr hδ hu hv hw
  (((hu.mul hS).add (ht.mul (hv.add hw))).neg.solve ht' hne pr.t es)
  ((((hv.pow 2).add (hv.mul hw)).add (hw.pow 2)).solve ht' hne pr.h ep) hc
end C3D.Mod47
namespace C3D.Mod47
open Lc
structure Row where
 a:ℕ
 j:ℕ
 k:ℕ
 d:ℕ
def mainRow:Row:=⟨38,40,21,24⟩
def sideRow:Row:=⟨40,21,38,36⟩
structure Entry where
 u:ℕ
 v:ℕ
 w:ℕ
 p:ℕ
 out:Frame
def Entry.good (e:Entry) (d:Row) (i:ℕ):Bool:=
 ((n e.u).cu.eq (n 1-n d.a*n i)) && ((n e.v).cu.eq (n 1-n d.j*n i)) &&
 ((n e.w).cu.eq (n 1-n d.k*n i)) && (n e.u).ok &&
 (n e.p*n e.u).eq (n e.v*n e.w) &&
 e.out.reg (n d.d) (n e.u) (n e.v) (n e.w) (n 1+n e.p)
def E.refute (x:E):=x.ok && (x.char-n 1).ok
def Frame.refute (o:Frame):=o.x.refute || o.y.refute || o.z.refute
variable {F K:Type} [Field F] [Field K] {v:Pl F} {τ σ:F ≃+* F} {ρ:F}
variable {a j k δ R L S P U V W s p:F} {i x:ℕ} {o:Frame} {g:Spot v K τ ρ} {d:Row}
structure Match (g:Spot v K τ ρ) (a j k δ:F) (d:Row):Prop where
 ra:Red g.t a d.a
 rj:Red g.t j d.j
 rk:Red g.t k d.k
 rd:Red g.t δ d.d
structure First (τ:F ≃+* F) (a j k δ ρ:F) (x:ℕ) (R L s p:F):Prop where
 start:∃ U V W P:F,U^3=1-a*x∧V^3=1-j*x∧W^3=1-k*x∧
  τ U=U∧τ V=V∧τ W=W∧V*W=P*U∧Project δ ρ U V W (1+P) R L s p
lemma First.apply (f:First τ a j k δ ρ x R L s p) (m:Match g a j k δ d)
  (hi:x%47=i) {e:Entry} (h:e.good d i=true):Scene g δ R L s p e.out:=by
 obtain ⟨U,V,W,P,hu,hv,hw,tu,tv,tw,hp,pr⟩:=f.start
 simp only [Entry.good,Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨u,w⟩,z⟩,e₁⟩,e₂⟩,e₃⟩:=h
 have eu:=g.c.eq u
 have ev:=g.c.eq w
 have ew:=g.c.eq z
 have ep:=g.c.eq e₂
 have en:=g.c.nz e₁
 simp only [g.c.num,g.c.sub,g.c.mul,g.c.cu,Nat.cast_one] at eu ev ew ep en
 have hx:Red g.t x i:=(g.mod x).change (by rw [hi])
 have ru:=g.root (((Red.one g.t).sub (m.ra.mul hx)).of_eq hu |>.change eu.symm) tu
 have rv:=g.root (((Red.one g.t).sub (m.rj.mul hx)).of_eq hv |>.change ev.symm) tv
 have rw':=g.root (((Red.one g.t).sub (m.rk.mul hx)).of_eq hw |>.change ew.symm) tw
 have rp:=(rv.mul rw').solve ru en hp.symm ep
 apply reg pr _ _ _ _ _ e₃ <;> simp only [g.c.num,g.c.add,Nat.cast_one]
 ·exact m.rd
 ·exact ru
 ·exact rv
 ·exact rw'
 ·exact (Red.one _).add rp
lemma Radical.read [CharZero F] {b:Bool} (h:Radicals σ τ b δ R L P U V W):
  (1+R)/(1-R)=U^3∧(L+δ*R)/(1-R)=V^3∧(L-δ*R)/(1-R)=W^3:=by
 have hn:1-R≠0:=by
  intro e
  have he:=h.x
  rw [e,zero_mul,←sub_eq_zero.mp e] at he
  norm_num at he
 exact ⟨(div_eq_iff hn).mpr ((mul_comm _ _).trans h.x).symm,
  (div_eq_iff hn).mpr ((mul_comm _ _).trans h.y).symm,
  (div_eq_iff hn).mpr ((mul_comm _ _).trans h.z).symm⟩
lemma not_cube {a:E} (ha:Red g.t U (g.c.ev a)) (h:U=V^3) (e:a.refute=true):False:=by
 obtain ⟨b,_,hb⟩:=(ha.of_eq h.symm).of_pow (by decide:0<3)
 exact g.c.noncube (Bool.and_eq_true _ _ |>.mp e).1 (Bool.and_eq_true _ _ |>.mp e).2 ⟨b,hb⟩
lemma First.block [CharZero F] (f:First τ a j k δ ρ x R L s p)
  (m:Match g a j k δ d) (rad:Radicals σ τ true δ R L p U V W)
  (hi:x%47=i) {e:Entry} (h:(e.good d i && e.out.refute)=true):False:=by
 simp only [Bool.and_eq_true,Frame.refute,Bool.or_eq_true] at h
 obtain ⟨h,h'⟩:=h
 have sc:=f.apply m hi h
 obtain ⟨ex,ey,ez⟩:=Radical.read rad
 rcases h' with (u|u)|u
 ·exact not_cube sc.x ex u
 ·exact not_cube sc.y ey u
 ·exact not_cube sc.z ez u
end C3D.Mod47
namespace C3D.Mod47
open Lc
def e0:Entry:=⟨1,1,1,1,⟨⟨1,0⟩,⟨46,0⟩,⟨46,0⟩,⟨45,0⟩,⟨1,0⟩⟩⟩
lemma k0:e0.good mainRow 0=true:=by decide +kernel
def e1:Entry:=⟨20,2,3,5,⟨⟨29,40⟩,⟨15,5⟩,⟨1,32⟩,⟨42,0⟩,⟨14,0⟩⟩⟩
lemma k1:(e1.good mainRow 1 && e1.out.refute)=true:=by decide +kernel
def e2:Entry:=⟨41,11,24,3,⟨⟨0,4⟩,⟨43,33⟩,⟨20,31⟩,⟨14,0⟩,⟨31,0⟩⟩⟩
lemma k2:(e2.good mainRow 2 && e2.out.refute)=true:=by decide +kernel
def e3:Entry:=⟨30,36,6,26,⟨⟨31,44⟩,⟨0,26⟩,⟨1,40⟩,⟨31,0⟩,⟨16,0⟩⟩⟩
lemma k3:(e3.good sideRow 3 && e3.out.refute)=true:=by decide +kernel
def e4:Entry:=⟨27,33,35,1,⟨⟨28,31⟩,⟨39,9⟩,⟨2,17⟩,⟨22,0⟩,⟨17,0⟩⟩⟩
lemma k4:(e4.good mainRow 4 && e4.out.refute)=true:=by decide +kernel
def e5:Entry:=⟨12,27,46,33,⟨⟨10,22⟩,⟨24,26⟩,⟨29,33⟩,⟨18,0⟩,⟨41,0⟩⟩⟩
lemma k5:(e5.good sideRow 5 && e5.out.refute)=true:=by decide +kernel
def e6:Entry:=⟨2,29,42,45,⟨⟨0,4⟩,⟨38,13⟩,⟨15,11⟩,⟨37,0⟩,⟨9,0⟩⟩⟩
lemma k6:(e6.good mainRow 6 && e6.out.refute)=true:=by decide +kernel
def e7:Entry:=⟨4,28,8,9,⟨⟨27,33⟩,⟨12,29⟩,⟨46,36⟩,⟨41,0⟩,⟨13,0⟩⟩⟩
lemma k7:e7.good mainRow 7=true:=by decide +kernel
def e8:Entry:=⟨22,20,25,27,⟨⟨11,17⟩,⟨3,3⟩,⟨45,18⟩,⟨10,0⟩,⟨12,0⟩⟩⟩
lemma k8:(e8.good mainRow 8 && e8.out.refute)=true:=by decide +kernel
def e9:Entry:=⟨4,0,13,0,⟨⟨41,45⟩,⟨31,8⟩,⟨1,33⟩,⟨37,0⟩,⟨17,0⟩⟩⟩
lemma k9:(e9.good sideRow 9 && e9.out.refute)=true:=by decide +kernel
def e10:Entry:=⟨19,9,22,3,⟨⟨28,31⟩,⟨29,21⟩,⟨39,29⟩,⟨30,0⟩,⟨21,0⟩⟩⟩
lemma k10:(e10.good mainRow 10 && e10.out.refute)=true:=by decide +kernel
def e11:Entry:=⟨24,5,39,14,⟨⟨31,44⟩,⟨6,6⟩,⟨38,31⟩,⟨5,0⟩,⟨28,0⟩⟩⟩
lemma k11:(e11.good mainRow 11 && e11.out.refute)=true:=by decide +kernel
def e12:Entry:=⟨11,15,5,41,⟨⟨6,45⟩,⟨41,15⟩,⟨15,16⟩,⟨29,0⟩,⟨24,0⟩⟩⟩
lemma k12:(e12.good mainRow 12 && e12.out.refute)=true:=by decide +kernel
def e13:Entry:=⟨9,26,20,16,⟨⟨28,31⟩,⟨19,33⟩,⟨29,41⟩,⟨32,0⟩,⟨32,0⟩⟩⟩
lemma k13:(e13.good mainRow 13 && e13.out.refute)=true:=by decide +kernel
def e14:Entry:=⟨40,39,12,7,⟨⟨4,18⟩,⟨14,24⟩,⟨36,15⟩,⟨27,0⟩,⟨19,0⟩⟩⟩
lemma k14:(e14.good mainRow 14 && e14.out.refute)=true:=by decide +kernel
def e15:Entry:=⟨34,11,8,33,⟨⟨43,29⟩,⟨6,17⟩,⟨45,7⟩,⟨36,0⟩,⟨20,0⟩⟩⟩
lemma k15:(e15.good sideRow 15 && e15.out.refute)=true:=by decide +kernel
def e16:Entry:=⟨18,41,23,8,⟨⟨36,17⟩,⟨30,21⟩,⟨36,36⟩,⟨9,0⟩,⟨7,0⟩⟩⟩
lemma k16:(e16.good mainRow 16 && e16.out.refute)=true:=by decide +kernel
def e17:Entry:=⟨10,22,44,31,⟨⟨4,18⟩,⟨18,29⟩,⟨40,20⟩,⟨38,0⟩,⟨3,0⟩⟩⟩
lemma k17:(e17.good mainRow 17 && e17.out.refute)=true:=by decide +kernel
def e18:Entry:=⟨30,40,46,30,⟨⟨23,23⟩,⟨17,6⟩,⟨6,18⟩,⟨34,0⟩,⟨25,0⟩⟩⟩
lemma k18:(e18.good mainRow 18 && e18.out.refute)=true:=by decide +kernel
def e19:Entry:=⟨5,31,17,2,⟨⟨28,31⟩,⟨13,12⟩,⟨23,20⟩,⟨16,0⟩,⟨27,0⟩⟩⟩
lemma k19:(e19.good mainRow 19 && e19.out.refute)=true:=by decide +kernel
def e20:Entry:=⟨31,0,18,0,⟨⟨18,7⟩,⟨32,33⟩,⟨0,6⟩,⟨32,0⟩,⟨7,0⟩⟩⟩
lemma k20:(e20.good mainRow 20 && e20.out.refute)=true:=by decide +kernel
def e21:Entry:=⟨21,16,43,35,⟨⟨10,25⟩,⟨13,20⟩,⟨32,31⟩,⟨45,0⟩,⟨24,0⟩⟩⟩
lemma k21:(e21.good mainRow 21 && e21.out.refute)=true:=by decide +kernel
def e22:Entry:=⟨35,7,32,44,⟨⟨24,23⟩,⟨2,7⟩,⟨14,19⟩,⟨14,0⟩,⟨20,0⟩⟩⟩
lemma k22:(e22.good mainRow 22 && e22.out.refute)=true:=by decide +kernel
def e23:Entry:=⟨44,25,13,17,⟨⟨11,17⟩,⟨1,8⟩,⟨43,23⟩,⟨32,0⟩,⟨39,0⟩⟩⟩
lemma k23:(e23.good mainRow 23 && e23.out.refute)=true:=by decide +kernel
def e24:Entry:=⟨33,6,7,44,⟨⟨0,43⟩,⟨27,31⟩,⟨4,33⟩,⟨0,0⟩,⟨31,0⟩⟩⟩
lemma k24:(e24.good mainRow 24 && e24.out.refute)=true:=by decide +kernel
def e25:Entry:=⟨15,13,31,30,⟨⟨24,24⟩,⟨42,22⟩,⟨7,10⟩,⟨1,0⟩,⟨44,0⟩⟩⟩
lemma k25:(e25.good mainRow 25 && e25.out.refute)=true:=by decide +kernel
def e26:Entry:=⟨8,41,0,0,⟨⟨29,7⟩,⟨39,41⟩,⟨18,24⟩,⟨9,0⟩,⟨5,0⟩⟩⟩
lemma k26:(e26.good sideRow 26 && e26.out.refute)=true:=by decide +kernel
def e27:Entry:=⟨32,21,26,20,⟨⟨10,25⟩,⟨25,43⟩,⟨44,7⟩,⟨28,0⟩,⟨11,0⟩⟩⟩
lemma k27:(e27.good mainRow 27 && e27.out.refute)=true:=by decide +kernel
def e28:Entry:=⟨14,32,9,34,⟨⟨27,14⟩,⟨23,0⟩,⟨10,40⟩,⟨1,0⟩,⟨34,0⟩⟩⟩
lemma k28:e28.good mainRow 28=true:=by decide +kernel
def e29:Entry:=⟨3,42,28,16,⟨⟨9,41⟩,⟨11,26⟩,⟨7,29⟩,⟨36,0⟩,⟨37,0⟩⟩⟩
lemma k29:(e29.good mainRow 29 && e29.out.refute)=true:=by decide +kernel
def e30:Entry:=⟨12,38,33,34,⟨⟨4,18⟩,⟨2,9⟩,⟨24,0⟩,⟨13,0⟩,⟨34,0⟩⟩⟩
lemma k30:(e30.good mainRow 30 && e30.out.refute)=true:=by decide +kernel
def e31:Entry:=⟨26,43,2,25,⟨⟨6,45⟩,⟨30,45⟩,⟨4,46⟩,⟨29,0⟩,⟨41,0⟩⟩⟩
lemma k31:(e31.good mainRow 31 && e31.out.refute)=true:=by decide +kernel
def e32:Entry:=⟨16,27,37,36,⟨⟨10,25⟩,⟨25,43⟩,⟨44,7⟩,⟨30,0⟩,⟨11,0⟩⟩⟩
lemma k32:(e32.good mainRow 32 && e32.out.refute)=true:=by decide +kernel
def e33:Entry:=⟨42,19,10,9,⟨⟨43,29⟩,⟨6,39⟩,⟨32,1⟩,⟨37,0⟩,⟨31,0⟩⟩⟩
lemma k33:(e33.good mainRow 33 && e33.out.refute)=true:=by decide +kernel
def e34:Entry:=⟨17,18,45,20,⟨⟨38,41⟩,⟨4,21⟩,⟨9,24⟩,⟨40,0⟩,⟨38,0⟩⟩⟩
lemma k34:(e34.good mainRow 34 && e34.out.refute)=true:=by decide +kernel
def e35:Entry:=⟨37,35,14,45,⟨⟨37,22⟩,⟨46,43⟩,⟨28,32⟩,⟨13,0⟩,⟨21,0⟩⟩⟩
lemma k35:(e35.good mainRow 35 && e35.out.refute)=true:=by decide +kernel
def e36:Entry:=⟨29,14,19,27,⟨⟨22,11⟩,⟨10,4⟩,⟨23,22⟩,⟨5,0⟩,⟨16,0⟩⟩⟩
lemma k36:(e36.good mainRow 36 && e36.out.refute)=true:=by decide +kernel
def e37:Entry:=⟨39,17,38,25,⟨⟨36,17⟩,⟨44,16⟩,⟨3,31⟩,⟨17,0⟩,⟨17,0⟩⟩⟩
lemma k37:(e37.good mainRow 37 && e37.out.refute)=true:=by decide +kernel
def e38:Entry:=⟨7,36,21,14,⟨⟨20,33⟩,⟨18,19⟩,⟨32,26⟩,⟨5,0⟩,⟨19,0⟩⟩⟩
lemma k38:(e38.good mainRow 38 && e38.out.refute)=true:=by decide +kernel
def e39:Entry:=⟨38,45,6,17,⟨⟨27,33⟩,⟨29,44⟩,⟨16,4⟩,⟨40,0⟩,⟨30,0⟩⟩⟩
lemma k39:(e39.good mainRow 39 && e39.out.refute)=true:=by decide +kernel
def e40:Entry:=⟨36,46,16,10,⟨⟨10,22⟩,⟨28,10⟩,⟨0,46⟩,⟨27,0⟩,⟨28,0⟩⟩⟩
lemma k40:(e40.good mainRow 40 && e40.out.refute)=true:=by decide +kernel
def e41:Entry:=⟨23,24,40,7,⟨⟨0,4⟩,⟨45,41⟩,⟨22,39⟩,⟨41,0⟩,⟨14,0⟩⟩⟩
lemma k41:(e41.good mainRow 41 && e41.out.refute)=true:=by decide +kernel
def e42:Entry:=⟨28,10,34,39,⟨⟨23,24⟩,⟨5,29⟩,⟨41,17⟩,⟨37,0⟩,⟨20,0⟩⟩⟩
lemma k42:(e42.good mainRow 42 && e42.out.refute)=true:=by decide +kernel
def e43:Entry:=⟨34,44,15,36,⟨⟨27,14⟩,⟨10,17⟩,⟨44,10⟩,⟨42,0⟩,⟨3,0⟩⟩⟩
lemma k43:(e43.good mainRow 43 && e43.out.refute)=true:=by decide +kernel
def e44:Entry:=⟨25,3,4,8,⟨⟨24,24⟩,⟨4,25⟩,⟨16,13⟩,⟨38,0⟩,⟨35,0⟩⟩⟩
lemma k44:(e44.good mainRow 44 && e44.out.refute)=true:=by decide +kernel
def e45:Entry:=⟨43,37,29,2,⟨⟨22,36⟩,⟨12,40⟩,⟨25,22⟩,⟨27,0⟩,⟨32,0⟩⟩⟩
lemma k45:(e45.good mainRow 45 && e45.out.refute)=true:=by decide +kernel
def e46:Entry:=⟨23,30,45,26,⟨⟨4,29⟩,⟨1,36⟩,⟨34,26⟩,⟨15,0⟩,⟨13,0⟩⟩⟩
lemma k46:(e46.good sideRow 46 && e46.out.refute)=true:=by decide +kernel
variable {F K:Type} [Field F] [Field K] [CharZero F] {K':Type} [Field K'] {v v':Pl F} {τ σ:F ≃+* F} {ρ:F}
variable {a j k δ R L P U V W s p:F} {x:ℕ} {g:Spot v K τ ρ} {g':Spot v' K' τ ρ}
set_option maxHeartbeats 1500000 in
lemma first_cases (f:First τ a j k δ ρ x R L s p)
  (m:Match g a j k δ mainRow) (m':Match g' a j k δ sideRow)
  (rad:Radicals σ τ true δ R L p U V W):
  x%47=0∨x%47=7∨x%47=28:=by
 generalize h:x%47=i
 have he:i < 47:=h▸Nat.mod_lt _ (by decide)
 interval_cases i
 ·left;rfl
 ·exact (f.block m rad h k1).elim
 ·exact (f.block m rad h k2).elim
 ·exact (f.block m' rad h k3).elim
 ·exact (f.block m rad h k4).elim
 ·exact (f.block m' rad h k5).elim
 ·exact (f.block m rad h k6).elim
 ·right;left;rfl
 ·exact (f.block m rad h k8).elim
 ·exact (f.block m' rad h k9).elim
 ·exact (f.block m rad h k10).elim
 ·exact (f.block m rad h k11).elim
 ·exact (f.block m rad h k12).elim
 ·exact (f.block m rad h k13).elim
 ·exact (f.block m rad h k14).elim
 ·exact (f.block m' rad h k15).elim
 ·exact (f.block m rad h k16).elim
 ·exact (f.block m rad h k17).elim
 ·exact (f.block m rad h k18).elim
 ·exact (f.block m rad h k19).elim
 ·exact (f.block m rad h k20).elim
 ·exact (f.block m rad h k21).elim
 ·exact (f.block m rad h k22).elim
 ·exact (f.block m rad h k23).elim
 ·exact (f.block m rad h k24).elim
 ·exact (f.block m rad h k25).elim
 ·exact (f.block m' rad h k26).elim
 ·exact (f.block m rad h k27).elim
 ·right;right;rfl
 ·exact (f.block m rad h k29).elim
 ·exact (f.block m rad h k30).elim
 ·exact (f.block m rad h k31).elim
 ·exact (f.block m rad h k32).elim
 ·exact (f.block m rad h k33).elim
 ·exact (f.block m rad h k34).elim
 ·exact (f.block m rad h k35).elim
 ·exact (f.block m rad h k36).elim
 ·exact (f.block m rad h k37).elim
 ·exact (f.block m rad h k38).elim
 ·exact (f.block m rad h k39).elim
 ·exact (f.block m rad h k40).elim
 ·exact (f.block m rad h k41).elim
 ·exact (f.block m rad h k42).elim
 ·exact (f.block m rad h k43).elim
 ·exact (f.block m rad h k44).elim
 ·exact (f.block m rad h k45).elim
 ·exact (f.block m' rad h k46).elim
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ R L S P U V W s p:F}
variable {o:Frame} {g:Spot v K τ ρ} {u v₁ w:E}
lemma Base.triple (c:Base K) {x y:K} (h:x^3=y^3):
  x=y∨x=y*c.ev ω∨x=y*c.ev ω.sq:=by
 have he:=c.eq (show (ω.sq+ω+n 1).eq (n 0)=true by decide +kernel)
 rw [c.add,c.add,c.sq,c.num,c.num,Nat.cast_zero,Nat.cast_one] at he
 rw [c.sq]
 have h₁:(x-y)*(x-y*c.ev ω)*(x-y*c.ev ω^2)=0:=by
  linear_combination h+(x-y)*(-x*y+(c.ev ω-1)*y^2)*he
 simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h₁
lemma choices {x:E} (h:Red g.t (U^3) (g.c.ev x)) (e:u.cu.eq x=true):
  Red g.t U (g.c.ev u)∨Red g.t U (g.c.ev (u*ω))∨Red g.t U (g.c.ev (u*ω.sq)):=by
 have hr:=g.c.eq e
 rw [g.c.cu] at hr
 obtain ⟨a,ha,he⟩:=h.of_pow (by decide)
 rw [g.c.mul,g.c.mul]
 exact (g.c.triple (he.trans hr.symm)).imp (fun h => ha.change h)
  (Or.imp (fun h => ha.change h) (fun h => ha.change h))
lemma Scene.choose (sc:Scene g δ R L S P o) (rad:Radicals σ τ true δ R L P U V W)
  (e:(u.cu.eq o.x && v₁.cu.eq o.y)=true):
  (Red g.t U (g.c.ev u)∨Red g.t U (g.c.ev (u*ω))∨Red g.t U (g.c.ev (u*ω.sq)))∧
  (Red g.t V (g.c.ev v₁)∨Red g.t V (g.c.ev (v₁*ω))∨Red g.t V (g.c.ev (v₁*ω.sq))):=by
 obtain ⟨hx,hy,_⟩:=Radical.read rad
 simp only [Bool.and_eq_true] at e
 exact ⟨choices (sc.x.of_eq hx.symm) e.1,choices (sc.y.of_eq hy.symm) e.2⟩
lemma Scene.third (sc:Scene g δ R L S P o) (rad:Radicals σ τ true δ R L P U V W)
  (hu:Red g.t U (g.c.ev u)) (hv:Red g.t V (g.c.ev v₁))
  (ck:(v₁.ok && (w*v₁).eq (o.p*u))=true):Red g.t W (g.c.ev w):=by
 simp only [Bool.and_eq_true] at ck
 have he:=g.c.eq ck.2
 rw [g.c.mul,g.c.mul] at he
 exact (sc.p.mul hu).solve hv (g.c.nz ck.1) ((mul_comm _ _).trans rad.prod) he
structure Trail where
 u:ℕ
 v:ℕ
 w:ℕ
 out:Frame
 cube:E
def Trail.check (t:Trail) (o:Frame):=
 (n t.u).cu.eq o.x && (n t.v).cu.eq o.y && (n t.w).cu.eq o.z &&
  t.out.reg (n 24) (n t.u) (n t.v) (n t.w) o.s &&
  t.out.z.ok && t.cube.cu.eq t.out.z
variable {R' L':F}
lemma Scene.simple (sc:Scene g δ R L S P o) (hd:Red g.t δ (g.c.ev (n 24)))
  (rad:Radicals σ τ false δ R L P U V W) (tw:τ W=W)
  (pr:Project δ ρ U V W S R' L' s p)
  {t:Trail} (ck:t.check o=true):LC v ((L'-δ*R')/(1-R')):=by
 simp only [Trail.check,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩:=ck
 have e₁:=g.c.eq h₁
 have e₂:=g.c.eq h₂
 have e₃:=g.c.eq h₃
 have e₆:=g.c.eq h₆
 simp only [g.c.cu,g.c.num] at e₁ e₂ e₃ e₆
 obtain ⟨hx,hy,hz⟩:=Radical.read rad
 have hu:=g.root ((sc.x.of_eq hx.symm).change e₁.symm) rad.tu
 have hv:=g.root ((sc.y.of_eq hy.symm).change e₂.symm) rad.tv
 have hw:=g.root ((sc.z.of_eq hz.symm).change e₃.symm) tw
 have sc':=reg pr hd (hu.change (g.c.num _).symm) (hv.change (g.c.num _).symm)
  (hw.change (g.c.num _).symm) sc.s h₄
 exact sc'.z.lc (g.c.nz h₅) ⟨_,e₆⟩
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W s p:F}
variable {o:Frame} {g:Spot v K τ ρ} {u v₁ w:E}
structure Tail (σ τ:F ≃+* F) (v:Pl F) (H δ ρ R L S P:F):Prop where
 tip:∃ U V W u d R' L' s p:F,Radicals σ τ false δ R L P U V W∧τ W=W∧
  Project δ ρ U V W S R' L' s p∧Inverse H δ R L S P u d p s∧
  u*(U+1)=U-1∧d*(U+1)=V+W∧R'*(2*d*s+p+s^2)*ρ= -u*(s^2-p)∧
  2*d*s+p+s^2≠0∧Pair H (δ^2) R' L' s p∧p≠0∧1-R'≠0∧1+R'≠0∧R'≠0∧
  ¬ LC v ((L'-δ*R')/(1-R'))
lemma Tail.cut (t:Tail σ τ v H δ ρ R L S P)
  (hd:Red g.t δ (g.c.ev (n 24))) (sc:Scene g δ R L S P o) {l:Trail}
  (ck:l.check o=true):False:=by
 obtain ⟨_,_,_,_,_,_,_,_,_,r,tw,pr,_,_,_,_,_,_,_,_,_,_,bad⟩:=t.tip
 exact bad (sc.simple hd r tw pr ck)
variable {R' L':F}
def Shift.valid (i:Frame) (u v w:E) (o:Frame):=
 (v.ok && (w*v).eq (i.p*u)) && o.reg (n 24) u v w i.s
lemma shift {i:Frame} (sc:Scene g δ R L S P i)
  (hd:Red g.t δ (g.c.ev (n 24))) (rad:Radicals σ τ true δ R L P U V W)
  (pr:Project δ ρ U V W S R' L' s p) (hu:Red g.t U (g.c.ev u)) (hv:Red g.t V (g.c.ev v₁))
  (h:Shift.valid i u v₁ w o=true):Scene g δ R' L' s p o:=by
 rw [Shift.valid,Bool.and_eq_true] at h
 exact reg pr hd hu hv (sc.third rad hu hv h.1) sc.s h.2
end C3D.Mod47
namespace C3D.Mod47
open Lc
def a7:E:=⟨11,17⟩
def b7:E:=⟨1,2⟩
lemma choose7:(a7.cu.eq e7.out.x && b7.cu.eq e7.out.y)=true:=by decide +kernel
def s7_00:Frame:=⟨⟨1,0⟩,⟨45,0⟩,⟨45,0⟩,⟨21,0⟩,⟨18,0⟩⟩
lemma mv7_00:Shift.valid e7.out a7 b7 ⟨19,42⟩ s7_00=true:=by decide +kernel
def s7_01:Frame:=⟨⟨13,0⟩,⟨45,0⟩,⟨39,0⟩,⟨0,0⟩,⟨23,0⟩⟩
lemma mv7_01:Shift.valid e7.out a7 (b7*ω) ⟨30,40⟩ s7_01=true:=by decide +kernel
def l7_01:Trail:=⟨10,26,45,⟨⟨38,41⟩,⟨20,33⟩,⟨25,36⟩,⟨37,0⟩,⟨1,0⟩⟩,⟨19,31⟩⟩
lemma lt7_01:l7_01.check s7_01=true:=by decide +kernel
def s7_02:Frame:=⟨⟨25,0⟩,⟨19,0⟩,⟨7,0⟩,⟨37,0⟩,⟨22,0⟩⟩
lemma mv7_02:Shift.valid e7.out a7 (b7*ω.sq) ⟨45,12⟩ s7_02=true:=by decide +kernel
def l7_02:Trail:=⟨17,41,16,⟨⟨29,7⟩,⟨30,22⟩,⟨16,42⟩,⟨9,0⟩,⟨21,0⟩⟩,⟨6,29⟩⟩
lemma lt7_02:l7_02.check s7_02=true:=by decide +kernel
def s7_10:Frame:=⟨⟨41,0⟩,⟨36,0⟩,⟨16,0⟩,⟨33,0⟩,⟨26,0⟩⟩
lemma mv7_10:Shift.valid e7.out (a7*ω) b7 ⟨45,12⟩ s7_10=true:=by decide +kernel
def l7_10:Trail:=⟨23,12,42,⟨⟨23,24⟩,⟨5,29⟩,⟨41,17⟩,⟨33,0⟩,⟨20,0⟩⟩,⟨24,9⟩⟩
lemma lt7_10:l7_10.check s7_10=true:=by decide +kernel
def s7_11:Frame:=⟨⟨41,0⟩,⟨9,0⟩,⟨36,0⟩,⟨32,0⟩,⟨31,0⟩⟩
lemma mv7_11:Shift.valid e7.out (a7*ω) (b7*ω) ⟨19,42⟩ s7_11=true:=by decide +kernel
def l7_11:Trail:=⟨23,32,12,⟨⟨1,0⟩,⟨42,0⟩,⟨42,0⟩,⟨39,0⟩,⟨17,0⟩⟩,⟨8,0⟩⟩
lemma lt7_11:l7_11.check s7_11=true:=by decide +kernel
def s7_12:Frame:=⟨⟨46,0⟩,⟨5,0⟩,⟨6,0⟩,⟨21,0⟩,⟨4,0⟩⟩
lemma mv7_12:Shift.valid e7.out (a7*ω) (b7*ω.sq) ⟨30,40⟩ s7_12=true:=by decide +kernel
def l7_12:Trail:=⟨46,39,24,⟨⟨24,24⟩,⟨26,1⟩,⟨38,36⟩,⟨21,0⟩,⟨25,0⟩⟩,⟨6,24⟩⟩
lemma lt7_12:l7_12.check s7_12=true:=by decide +kernel
def s7_20:Frame:=⟨⟨21,0⟩,⟨4,0⟩,⟨41,0⟩,⟨25,0⟩,⟨41,0⟩⟩
lemma mv7_20:Shift.valid e7.out (a7*ω.sq) b7 ⟨30,40⟩ s7_20=true:=by decide +kernel
def l7_20:Trail:=⟨25,18,23,⟨⟨11,17⟩,⟨42,23⟩,⟨37,38⟩,⟨20,0⟩,⟨7,0⟩⟩,⟨2,46⟩⟩
lemma lt7_20:l7_20.check s7_20=true:=by decide +kernel
def s7_21:Frame:=⟨⟨1,0⟩,⟨16,0⟩,⟨16,0⟩,⟨5,0⟩,⟨25,0⟩⟩
lemma mv7_21:Shift.valid e7.out (a7*ω.sq) (b7*ω) ⟨45,12⟩ s7_21=true:=by decide +kernel
def s7_22:Frame:=⟨⟨44,0⟩,⟨41,0⟩,⟨43,0⟩,⟨14,0⟩,⟨45,0⟩⟩
lemma mv7_22:Shift.valid e7.out (a7*ω.sq) (b7*ω.sq) ⟨19,42⟩ s7_22=true:=by decide +kernel
def l7_22:Trail:=⟨19,23,29,⟨⟨31,3⟩,⟨21,38⟩,⟨6,13⟩,⟨2,0⟩,⟨22,0⟩⟩,⟨16,4⟩⟩
lemma lt7_22:l7_22.check s7_22=true:=by decide +kernel
lemma finish7 {F K:Type} [Field F] [Field K] [CharZero F]
  {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W s p R' L':F}
  {g:Spot v K τ ρ} (sc:Scene g δ R L S P e7.out) (hd:Red g.t δ (g.c.ev (n 24)))
  (rad:Radicals σ τ true δ R L P U V W)
  (pr:Project δ ρ U V W S R' L' s p) (t:Tail σ τ v H δ ρ R' L' s p)
  (bad7_00:Scene g δ R' L' s p s7_00→False)
  (bad7_21:Scene g δ R' L' s p s7_21→False)
:False:=by
 obtain ⟨hu,hv⟩:=sc.choose rad choose7
 rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv
 ·have hs:=shift sc hd rad pr hu hv mv7_00
  exact bad7_00 hs
 ·have hs:=shift sc hd rad pr hu hv mv7_01
  exact t.cut hd hs lt7_01
 ·have hs:=shift sc hd rad pr hu hv mv7_02
  exact t.cut hd hs lt7_02
 ·have hs:=shift sc hd rad pr hu hv mv7_10
  exact t.cut hd hs lt7_10
 ·have hs:=shift sc hd rad pr hu hv mv7_11
  exact t.cut hd hs lt7_11
 ·have hs:=shift sc hd rad pr hu hv mv7_12
  exact t.cut hd hs lt7_12
 ·have hs:=shift sc hd rad pr hu hv mv7_20
  exact t.cut hd hs lt7_20
 ·have hs:=shift sc hd rad pr hu hv mv7_21
  exact bad7_21 hs
 ·have hs:=shift sc hd rad pr hu hv mv7_22
  exact t.cut hd hs lt7_22
def a28:E:=⟨11,30⟩
def b28:E:=⟨28,19⟩
lemma choose28:(a28.cu.eq e28.out.x && b28.cu.eq e28.out.y)=true:=by decide +kernel
def s28_00:Frame:=⟨⟨17,0⟩,⟨17,0⟩,⟨9,0⟩,⟨8,0⟩,⟨32,0⟩⟩
lemma mv28_00:Shift.valid e28.out a28 b28 ⟨44,20⟩ s28_00=true:=by decide +kernel
def l28_00:Trail:=⟨4,4,32,⟨⟨11,30⟩,⟨20,16⟩,⟨15,1⟩,⟨19,0⟩,⟨31,0⟩⟩,⟨10,20⟩⟩
lemma lt28_00:l28_00.check s28_00=true:=by decide +kernel
def s28_01:Frame:=⟨⟨2,0⟩,⟨25,0⟩,⟨1,0⟩,⟨5,0⟩,⟨12,0⟩⟩
lemma mv28_01:Shift.valid e28.out a28 (b28*ω) ⟨8,15⟩ s28_01=true:=by decide +kernel
def l28_01:Trail:=⟨21,17,1,⟨⟨18,7⟩,⟨28,34⟩,⟨43,7⟩,⟨38,0⟩,⟨30,0⟩⟩,⟨25,31⟩⟩
lemma lt28_01:l28_01.check s28_01=true:=by decide +kernel
def s28_02:Frame:=⟨⟨19,0⟩,⟨33,0⟩,⟨24,0⟩,⟨40,0⟩,⟨34,0⟩⟩
lemma mv28_02:Shift.valid e28.out a28 (b28*ω.sq) ⟨42,12⟩ s28_02=true:=by decide +kernel
def l28_02:Trail:=⟨41,40,9,⟨⟨0,43⟩,⟨23,0⟩,⟨0,2⟩,⟨2,0⟩,⟨34,0⟩⟩,⟨0,11⟩⟩
lemma lt28_02:l28_02.check s28_02=true:=by decide +kernel
def s28_10:Frame:=⟨⟨5,0⟩,⟨38,0⟩,⟨36,0⟩,⟨0,0⟩,⟨1,0⟩⟩
lemma mv28_10:Shift.valid e28.out (a28*ω) b28 ⟨42,12⟩ s28_10=true:=by decide +kernel
def l28_10:Trail:=⟨39,15,12,⟨⟨10,22⟩,⟨22,45⟩,⟨41,34⟩,⟨33,0⟩,⟨22,0⟩⟩,⟨2,10⟩⟩
lemma lt28_10:l28_10.check s28_10=true:=by decide +kernel
def s28_11:Frame:=⟨⟨28,0⟩,⟨7,0⟩,⟨17,0⟩,⟨32,0⟩,⟨42,0⟩⟩
lemma mv28_11:Shift.valid e28.out (a28*ω) (b28*ω) ⟨44,20⟩ s28_11=true:=by decide +kernel
def l28_11:Trail:=⟨6,16,4,⟨⟨4,18⟩,⟨6,14⟩,⟨28,5⟩,⟨36,0⟩,⟨10,0⟩⟩,⟨14,28⟩⟩
lemma lt28_11:l28_11.check s28_11=true:=by decide +kernel
def s28_12:Frame:=⟨⟨3,0⟩,⟨25,0⟩,⟨24,0⟩,⟨39,0⟩,⟨34,0⟩⟩
lemma mv28_12:Shift.valid e28.out (a28*ω) (b28*ω.sq) ⟨8,15⟩ s28_12=true:=by decide +kernel
def l28_12:Trail:=⟨28,17,9,⟨⟨25,11⟩,⟨23,0⟩,⟨11,18⟩,⟨36,0⟩,⟨34,0⟩⟩,⟨17,44⟩⟩
lemma lt28_12:l28_12.check s28_12=true:=by decide +kernel
def s28_20:Frame:=⟨⟨25,0⟩,⟨24,0⟩,⟨12,0⟩,⟨22,0⟩,⟨18,0⟩⟩
lemma mv28_20:Shift.valid e28.out (a28*ω.sq) b28 ⟨8,15⟩ s28_20=true:=by decide +kernel
def l28_20:Trail:=⟨17,9,34,⟨⟨6,45⟩,⟨11,37⟩,⟨32,38⟩,⟨18,0⟩,⟨26,0⟩⟩,⟨24,6⟩⟩
lemma lt28_20:l28_20.check s28_20=true:=by decide +kernel
def s28_21:Frame:=⟨⟨35,0⟩,⟨33,0⟩,⟨16,0⟩,⟨0,0⟩,⟨28,0⟩⟩
lemma mv28_21:Shift.valid e28.out (a28*ω.sq) (b28*ω) ⟨42,12⟩ s28_21=true:=by decide +kernel
def l28_21:Trail:=⟨13,40,42,⟨⟨16,3⟩,⟨21,19⟩,⟨37,41⟩,⟨4,0⟩,⟨44,0⟩⟩,⟨18,28⟩⟩
lemma lt28_21:l28_21.check s28_21=true:=by decide +kernel
def s28_22:Frame:=⟨⟨14,0⟩,⟨7,0⟩,⟨24,0⟩,⟨42,0⟩,⟨34,0⟩⟩
lemma mv28_22:Shift.valid e28.out (a28*ω.sq) (b28*ω.sq) ⟨44,20⟩ s28_22=true:=by decide +kernel
def l28_22:Trail:=⟨7,16,9,⟨⟨22,36⟩,⟨23,0⟩,⟨36,29⟩,⟨7,0⟩,⟨34,0⟩⟩,⟨4,37⟩⟩
lemma lt28_22:l28_22.check s28_22=true:=by decide +kernel
lemma finish28 {F K:Type} [Field F] [Field K] [CharZero F]
  {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W s p R' L':F}
  {g:Spot v K τ ρ} (sc:Scene g δ R L S P e28.out) (hd:Red g.t δ (g.c.ev (n 24)))
  (rad:Radicals σ τ true δ R L P U V W)
  (pr:Project δ ρ U V W S R' L' s p) (t:Tail σ τ v H δ ρ R' L' s p)
:False:=by
 obtain ⟨hu,hv⟩:=sc.choose rad choose28
 rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv
 ·have hs:=shift sc hd rad pr hu hv mv28_00
  exact t.cut hd hs lt28_00
 ·have hs:=shift sc hd rad pr hu hv mv28_01
  exact t.cut hd hs lt28_01
 ·have hs:=shift sc hd rad pr hu hv mv28_02
  exact t.cut hd hs lt28_02
 ·have hs:=shift sc hd rad pr hu hv mv28_10
  exact t.cut hd hs lt28_10
 ·have hs:=shift sc hd rad pr hu hv mv28_11
  exact t.cut hd hs lt28_11
 ·have hs:=shift sc hd rad pr hu hv mv28_12
  exact t.cut hd hs lt28_12
 ·have hs:=shift sc hd rad pr hu hv mv28_20
  exact t.cut hd hs lt28_20
 ·have hs:=shift sc hd rad pr hu hv mv28_21
  exact t.cut hd hs lt28_21
 ·have hs:=shift sc hd rad pr hu hv mv28_22
  exact t.cut hd hs lt28_22
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
variable {o:Frame} {g:Spot v K τ ρ}
set_option maxHeartbeats 1000000 in
lemma quotients (h:Inverse H δ R L S P u d p s)
  (e:R'*(2*d*s+p+s^2)*ρ= -u*(s^2-p)) (hn:2*d*s+p+s^2≠0)
  (hp:p≠0) (hr:R'≠0) (hρ:ρ≠0):
  ∃ q m,q*(3*(2*d+s))= -(s^3-3*p*s+2*H)∧
   m^2*(3*p^2)=4*s^2*(3*p^2*q+p^3-δ^2)∧
   (1/R')*(m+u*q)=ρ*q:=by
 let Q:=2*d*s+p+s^2
 have hu:u≠0:=by
  intro hx;rw [hx,neg_zero,zero_mul] at e
  exact mul_ne_zero (mul_ne_zero hr hn) hρ e
 let q:=Q/u^2
 have eq:q*u^2=Q:=div_mul_cancel₀ _ (pow_ne_zero 2 hu)
 let m:=(ρ*R'-u)*q
 have em:m*u= -2*s*(s+d):=by
  apply mul_right_cancel₀ hu
  dsimp only [m];rw [mul_assoc _ u u,←sq,mul_assoc,eq]
  unfold Q;linear_combination e
 refine ⟨q,m,?_,?_,by dsimp [m];field_simp [hr];ring⟩
 ·apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  dsimp [Q] at eq
  linear_combination 3*(2*d+s)*eq+h.f
 ·apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  dsimp [Q] at eq
  linear_combination 3*p^2*(m*u-2*s*(s+d))*em-12*s^2*p^2*eq+4*s^2*h.e
lemma pair_ratios (h:Pair H (δ^2) R L s p) (hr:R≠0):
  (L/R)*(2*(1/R))=(s^3-3*p*s)*((1/R)^2-1)-2*H∧
  (L/R)^2=δ^2+p^3*((1/R)^2-1):=by
 constructor <;> field_simp [hr]
 ·linear_combination -h.sum
 ·linear_combination h.product
lemma plus_minus {x:F} {y:K} (h:Red g.t (x^2) (y^2)):
  Red g.t x y∨Red g.t x (-y):=by
 obtain ⟨z,hz,he⟩:=h.of_pow (by decide)
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp (fun h => hz.change h) (fun h => hz.change h)
lemma by_ratio {a b c:E} (hd:Red g.t δ (g.c.ev (n 24)))
  (hr:R≠0) (hn:1-R≠0) (hM:Red g.t (1/R) (g.c.ev a))
  (hL:Red g.t (L/R) (g.c.ev b))
  (ck:((a-n 1).ok && c.ok && (c.cu*(a-n 1)).eq (b-n 24))=true):
  LC v ((L-δ*R)/(1-R)):=by
 simp only [Bool.and_eq_true] at ck
 obtain ⟨⟨h₁,h₂⟩,h₃⟩:=ck
 have hne:=g.c.nz h₁
 have he:=g.c.eq h₃
 have hnz:=g.c.nz h₂
 simp only [g.c.mul,g.c.sub,g.c.cu,g.c.num,Nat.cast_one] at he hne hd
 have h:=(hL.sub hd).solve (hM.sub (Red.one g.t)) hne
  (show (L-δ*R)/(1-R)*(1/R-1)=_ by field_simp [hr,hn]) he
 exact h.lc (pow_ne_zero 3 hnz) ⟨_,rfl⟩
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
variable {o:Frame} {g:Spot v K τ ρ}
structure Cusp where
 d:ℕ
 s:E
 p:E
 q:E
 j:E
 m:E
def Cusp.ck (c:Cusp) (o:Frame):=
 let b:=n c.d
 let a:=(n 1+n 1+(n 1).sq)
 let t:=c.s.cu-n 3*c.p*c.s
 let l:=n 3*(n 2*b+c.s)
 let w:=n 3*c.p.sq
 o.x.eq (n 1).cu && b.cu.eq o.y && b.cu.eq o.z &&
 a.ok && (n 1+n 1).ok &&
 (c.p*a).eq (b.sq+b*b+b.sq) && (c.s*a).eq (-(n 1*o.s+(n 1+n 1)*(b+b))) &&
 l.ok && (c.q*l).eq (-(t+n 2*n 31)) && w.ok &&
 (c.m.sq*w).eq ((n 2).sq*c.s.sq*(w*c.q+c.p.cu-(n 24).sq)) &&
 c.m.ok && (c.j*c.m).eq (r*c.q)
def Cusp.strong (c:Cusp) (b z:E):=
 let t:=c.s.cu-n 3*c.p*c.s
 (n 2*c.j).ok && (b*(n 2*c.j)).eq (t*(c.j.sq-n 1)-n 2*n 31) &&
 (c.j-n 1).ok && z.ok && (z.cu*(c.j-n 1)).eq (b-n 24) &&
 (-c.j-n 1).ok && (-z).ok && ((-z).cu*(-c.j-n 1)).eq (-b-n 24)
def Cusp.weak (c:Cusp) (b z w:E):=
 b.sq.eq ((n 24).sq+c.p.cu*(c.j.sq-n 1)) && (-c.j).eq c.j &&
 (c.j-n 1).ok && z.ok && (z.cu*(c.j-n 1)).eq (b-n 24) &&
 w.ok && (w.cu*(c.j-n 1)).eq (-b-n 24)
set_option maxHeartbeats 2000000 in
lemma cusp_lift {c:Cusp} (sc:Scene g δ R L S P o)
  (hd:Red g.t δ (g.c.ev (n 24))) (hh:Red g.t H (g.c.ev (n 31)))
  (rad:Radicals σ τ false δ R L P U V W) (tw:τ W=W)
  (pr:Project δ ρ U V W S R' L' s p) (inv:Inverse H δ R L S P u d p s)
  (eu:u*(U+1)=U-1) (ed:d*(U+1)=V+W)
  (er:R'*(2*d*s+p+s^2)*ρ= -u*(s^2-p)) (qn:2*d*s+p+s^2≠0)
  (pn:p≠0) (rn:R'≠0) (ρn:ρ≠0) (ck:c.ck o=true):
  Red g.t s (g.c.ev c.s)∧Red g.t p (g.c.ev c.p)∧
  (Red g.t (1/R') (g.c.ev c.j)∨Red g.t (1/R') (g.c.ev (-c.j))):=by
 simp only [Cusp.ck,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩,h₁₂⟩,h₁₃⟩:=ck
 have e₁:=g.c.eq h₁
 have e₂:=g.c.eq h₂
 have e₃:=g.c.eq h₃
 have e₄:=g.c.nz h₄
 have e₅:=g.c.nz h₅
 have e₆:=g.c.eq h₆
 have e₇:=g.c.eq h₇
 have e₈:=g.c.nz h₈
 have e₉:=g.c.eq h₉
 have e₁₀:=g.c.nz h₁₀
 have e₁₁:=g.c.eq h₁₁
 have e₁₂:=g.c.nz h₁₂
 have e₁₃:=g.c.eq h₁₃
 simp only [g.c.num,g.c.add,g.c.mul,g.c.sub,g.c.neg,g.c.sq,g.c.cu,g.c.root,Nat.cast_one,
  Nat.cast_ofNat] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₃ hd hh
 obtain ⟨x,y,z⟩:=Radical.read rad
 have hu:Red g.t U 1:=by
  simpa only [Nat.cast_one] using g.root (m:=1) ((sc.x.of_eq x.symm).change
   (by simpa only [Nat.cast_one] using e₁)) rad.tu
 have hv:=g.root ((sc.y.of_eq y.symm).change e₂.symm) rad.tv
 have hw:=g.root ((sc.z.of_eq z.symm).change e₃.symm) tw
 have h:=Red.one g.t
 have j:=Red.two g.t
 have k:=Red.three g.t
 have he:=(h.add hu).add (hu.pow 2)
 have hS:=(((hu.mul sc.s).add ((h.add hu).mul (hv.add hw))).neg).solve he e₄ pr.t e₇
 have hP:=(((hv.pow 2).add (hv.mul hw)).add (hw.pow 2)).solve he e₄ pr.h e₆
 have hU:=(hu.sub h).solve (hu.add h) e₅ eu (by ring:(0:K)*(1+1)=1-1)
 have hD:=(hv.add hw).solve (hu.add h) e₅ ed (by ring:(c.d:K)*(1+1)=c.d+c.d)
 obtain ⟨q,m,eq,em,ej⟩:=quotients inv er qn pn rn ρn
 have hQ:=((((hS.pow 3).sub ((k.mul hP).mul hS)).add (j.mul hh)).neg).solve
  (k.mul ((j.mul hD).add hS)) e₈ eq e₉
 have hB:=k.mul (hP.pow 2)
 have hM:=(((j.pow 2).mul (hS.pow 2)).mul (((hB.mul hQ).add (hP.pow 3)).sub (hd.pow 2))).solve
  hB e₁₀ (by rw [show (2:F)^2=4 by ring];exact em:m^2*(3*p^2)=_) e₁₁
 refine ⟨hS,hP,?_⟩
 rcases plus_minus hM with hm|hm
 ·exact .inl ((g.rho.mul hQ).solve (hm.add (hU.mul hQ)) (by simpa using e₁₂) ej (by simpa using e₁₃))
 ·rw [g.c.neg];exact .inr ((g.rho.mul hQ).solve (hm.add (hU.mul hQ))
   (by simp [e₁₂]) ej (by simpa using e₁₃))
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P s p:F}
variable {o:Frame} {g:Spot v K τ ρ} {c:Cusp} {b z w:E}
lemma strong (h:Pair H (δ^2) R L s p) (hr:R≠0) (hn:1-R≠0)
  (hd:Red g.t δ (g.c.ev (n 24))) (hh:Red g.t H (g.c.ev (n 31)))
  (hs:Red g.t s (g.c.ev c.s)) (hp:Red g.t p (g.c.ev c.p))
  (hj:Red g.t (1/R) (g.c.ev c.j)∨Red g.t (1/R) (g.c.ev (-c.j)))
  (ck:c.strong b z=true):LC v ((L-δ*R)/(1-R)):=by
 simp only [Cusp.strong,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨⟨⟨⟨⟨a,e⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩:=ck
 have he:=g.c.eq e
 have ha:=g.c.nz a
 simp only [g.c.num,g.c.mul,g.c.sub,g.c.cu,g.c.sq,Nat.cast_one,Nat.cast_ofNat] at he ha hh
 have ht:=(hs.pow 3).sub (((Red.three g.t).mul hp).mul hs)
 have hq:=(pair_ratios h hr).1
 have h₂':=Red.two g.t
 rcases hj with hj|hj
 ·refine by_ratio (b:=b) (c:=z) hd hr hn hj ?_ (by simp only [Bool.and_eq_true,h₁,h₂,h₃,and_self])
  exact ((ht.mul ((hj.pow 2).sub (Red.one g.t))).sub (h₂'.mul hh)).solve (h₂'.mul hj) ha hq he
 ·refine by_ratio (b:=-b) (c:=-z) hd hr hn hj ?_ (by simp only [Bool.and_eq_true,h₄,h₅,h₆,and_self])
  rw [g.c.neg] at hj ⊢
  exact ((ht.mul ((hj.pow 2).sub (Red.one g.t))).sub (h₂'.mul hh)).solve (h₂'.mul hj)
   (by simpa using ha) hq (by simpa using he)
lemma weak (h:Pair H (δ^2) R L s p) (hr:R≠0) (hn:1-R≠0)
  (hd:Red g.t δ (g.c.ev (n 24))) (hp:Red g.t p (g.c.ev c.p))
  (hj:Red g.t (1/R) (g.c.ev c.j)∨Red g.t (1/R) (g.c.ev (-c.j)))
  (ck:c.weak b z w=true):LC v ((L-δ*R)/(1-R)):=by
 simp only [Cusp.weak,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨⟨⟨⟨e,a⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩:=ck
 have he:=g.c.eq e
 have hm:=hj.elim id (fun h => h.change (g.c.eq a))
 simp only [g.c.add,g.c.mul,g.c.sub,g.c.num,g.c.sq,g.c.cu,Nat.cast_one] at he
 have h₀:=hd
 rw [g.c.num] at h₀
 have hu:=((h₀.pow 2).add ((hp.pow 3).mul ((hm.pow 2).sub (Red.one g.t)))).of_eq
  (pair_ratios h hr).2
 rcases plus_minus (hu.change he.symm) with hb|hb
 ·exact by_ratio (c:=z) hd hr hn hm hb (by simp only [Bool.and_eq_true,h₁,h₂,h₃,and_self])
 ·exact by_ratio (c:=w) hd hr hn hm (hb.change (g.c.neg b).symm)
   (by simp only [Bool.and_eq_true,h₁,h₄,h₅,and_self])
lemma Tail.cusp (t:Tail σ τ v H δ ρ R L S P) (sc:Scene g δ R L S P o)
  (hd:Red g.t δ (g.c.ev (n 24))) (hh:Red g.t H (g.c.ev (n 31))) (hρ:ρ≠0)
  (ck:c.ck o=true) (cond:(∃ b z,c.strong b z=true)∨(∃ b z w,c.weak b z w=true)):False:=by
 obtain ⟨_,_,_,_,_,_,_,_,_,rad,tw,pr,inv,eu,ed,er,qn,pair,pn,hn,_,rn,bad⟩:=t.tip
 obtain ⟨hs,hp,hj⟩:=cusp_lift sc hd hh rad tw pr inv eu ed er qn pn rn hρ ck
 rcases cond with ⟨b,z,h⟩|⟨b,z,w,h⟩
 ·exact bad (strong pair rn hn hd hh hs hp hj h)
 ·exact bad (weak pair rn hn hd hp hj h)
def cA:Cusp:=⟨26,n 21,n 18,n 33,r,n 33⟩
def cB:Cusp:=⟨42,n 5,n 25,n 0,n 0,n 33⟩
lemma checkA:cA.strong ⟨0,39⟩ ⟨0,10⟩=true:=by decide +kernel
lemma checkB:cB.weak ⟨0,12⟩ ⟨3,16⟩ ⟨3,31⟩=true:=by decide +kernel
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
lemma pairFlip (h:Pair H (δ^2) R L S P):Pair H (δ^2) (-R) L S P:=
 ⟨by rw [neg_sq];exact h.product,by rw [neg_sq];exact h.sum⟩
set_option maxHeartbeats 1100000 in
lemma mirror (h:Project δ ρ U V W S R L s p) (hn:U≠0):
  Project δ ρ (1/U) (W/U) (V/U) S (-R) L s p:=by
 have he:denom (1/U) (W/U) (V/U) s p=denom U V W s p/U:=by
  unfold denom;field_simp [hn];ring
 constructor
 ·field_simp [hn];linear_combination h.h
 ·field_simp [hn];linear_combination h.t
 ·field_simp [hn];linear_combination -h.d
 ·rw [he];field_simp [hn];linear_combination -h.r
 ·rw [he];field_simp [hn];linear_combination h.l
 ·rw [he];exact div_ne_zero h.nz hn
set_option maxHeartbeats 1600000 in
lemma Tail.flip (t:Tail σ τ v H δ ρ R L S P)
  (hi:Function.Involutive σ) (hn:1+R≠0):Tail σ τ v H δ ρ (-R) L S P:=by
 obtain ⟨U,V,W,u,d,A,B,s,p,h,tw,pr,e,eu,ed,er,qn,pair,pn,h₁,h₂,an,bad⟩:=t.tip
 have hu:U≠0:=fun he => hn (by rw [←h.x,he];ring)
 have su:=h.su
 have tu:τ U=U:=h.tu
 have tv:τ V=V:=h.tv
 have sw:σ W=V:=by rw [←h.sv,hi V]
 refine ⟨1/U,W/U,V/U,-u,d,-A,B,s,p,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,mirror pr hu,
  ⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,qn,pairFlip pair,pn,?_,?_,neg_ne_zero.mpr an,?_⟩
 ·rw [sub_neg_eq_add,div_pow,one_pow,←h.x];field_simp [hu];ring
 ·rw [sub_neg_eq_add,div_pow,←h.x];field_simp [hu];linear_combination h.z
 ·rw [sub_neg_eq_add,div_pow,←h.x];field_simp [hu];linear_combination h.y
 ·field_simp [hu];linear_combination h.prod
 ·rw [map_div₀,map_one,su]
 ·simp [tu]
 ·rw [map_div₀,sw,su]
 ·simp [tw,tu]
 ·rw [map_div₀,tv,tu]
 ·rw [neg_sq];linear_combination -e.r
 ·rw [neg_sq];exact e.e
 ·rw [neg_sq];exact e.a
 ·rw [neg_sq];exact e.l
 ·rw [neg_sq];exact e.srel
 ·rw [neg_sq];exact e.f
 ·field_simp [hu];linear_combination -eu
 ·field_simp [hu];linear_combination ed
 ·linear_combination -er
 ·simpa using h₂
 ·simpa only [sub_eq_add_neg] using h₁
 ·intro h'
  apply bad
  refine h'.other (z:=p) ?_ pn
  rw [sub_neg_eq_add,mul_neg,sub_neg_eq_add]
  field_simp [h₁,h₂];linear_combination pair.product
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
variable {o:Frame} {g:Spot v K τ ρ} {a b m:E}
structure Exit where
 i:ℕ
 j:ℕ
 k:ℕ
 e:ℕ
 o:Frame
 z:E
def Exit.ck (t:Exit) (a b:E):=
 let u:=n t.i
 let v:=n t.j
 let w:=n t.k
 let h:=n 1+u+u.sq
 (n 1-a).ok && (u.cu*(n 1-a)).eq (n 1+a) &&
 (v.cu*(n 1-a)).eq (b+n 24*a) && (w.cu*(n 1-a)).eq (b-n 24*a) &&
 h.ok && (t.o.p*h).eq (v.sq+v*w+w.sq) &&
 (t.o.s*h).eq (-(n t.e+(n 1+u)*(v+w))) &&
 t.o.endpoints (n 24) u v w && t.o.z.ok && t.z.cu.eq t.o.z
lemma leave (t:Tail σ τ v H δ ρ R L S P)
  (hd:Red g.t δ (g.c.ev (n 24))) (hr:Red g.t R (g.c.ev a))
  (hl:Red g.t L (g.c.ev b)) {l:Exit} (ck:l.ck a b=true)
  (slope:∀ U,τ U=U→(1-R)*U^3=1+R→Red g.t U l.i→Red g.t (U*S) l.e):False:=by
 obtain ⟨U,V,W,_,_,_,_,_,_,rad,tw,pr,_,_,_,_,_,_,_,_,_,_,bad⟩:=t.tip
 simp only [Exit.ck,Bool.and_eq_true] at ck
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hx⟩,hy⟩,hz⟩,hq⟩,hp⟩,hs⟩,h₁⟩,h₂⟩,h₃⟩:=ck
 have h0:=g.c.nz ha
 have e₁:=g.c.eq hx
 have e₂:=g.c.eq hy
 have e₃:=g.c.eq hz
 have e₄:=g.c.nz hq
 have e₅:=g.c.eq hp
 have e₆:=g.c.eq hs
 have e₇:=g.c.eq h₃
 simp only [g.c.sub,g.c.add,g.c.mul,g.c.cu,g.c.sq,g.c.num,g.c.neg,Nat.cast_one] at h0 e₁ e₂ e₃ e₄ e₅ e₆ e₇ hd
 have d:=(Red.one g.t).sub hr
 have hu:=g.root (((Red.one g.t).add hr).solve d h0 ((mul_comm _ _).trans rad.x) e₁) rad.tu
 have hv:=g.root ((hl.add (hd.mul hr)).solve d h0 ((mul_comm _ _).trans rad.y) e₂) rad.tv
 have hw:=g.root ((hl.sub (hd.mul hr)).solve d h0 ((mul_comm _ _).trans rad.z) e₃) tw
 have hu':=slope U rad.tu rad.x hu
 have hi:=(Red.one g.t).add hu
 have hA:=hi.add (hu.pow 2)
 have hS:=((hu'.add (hi.mul (hv.add hw))).neg).solve hA e₄ pr.t e₆
 have hP:=(((hv.pow 2).add (hv.mul hw)).add (hw.pow 2)).solve hA e₄ pr.h e₅
 have sc:=endpoints pr (hd.change (g.c.num _).symm) (hu.change (g.c.num _).symm) (hv.change (g.c.num _).symm)
  (hw.change (g.c.num _).symm) hS hP h₁
 exact bad (sc.z.lc (g.c.nz h₂) ⟨_,e₇⟩)
lemma leave_small (t:Tail σ τ v H δ ρ R L S P)
  (hd:Red g.t δ (g.c.ev (n 24))) (hr:Red g.t R (g.c.ev a))
  (hl:Red g.t L (g.c.ev b)) (hs:Red g.t S (g.c.ev m)) {l:Exit}
  (ck:(l.ck a b && (n l.i*m).eq (n l.e))=true):False:=by
 simp only [Bool.and_eq_true] at ck
 apply leave t hd hr hl ck.1
 intro U _ _ hu
 exact (hu.mul hs).change (by simpa only [g.c.mul,g.c.num] using g.c.eq ck.2)
lemma leave_large (t:Tail σ τ v H δ ρ R L S P)
  (hd:Red g.t δ (g.c.ev (n 24))) (hh:Red g.t H (g.c.ev (n 31)))
  (hr:Red g.t R (g.c.ev a)) (hl:Red g.t L (g.c.ev b))
  (h:Pair H (δ^2) R L S P) (hn:S≠0) (hs:Red g.t (1/S) 0)
  (ts:τ S=S) (hp:Hi v P 0) {l:Exit}
  (ck:(l.ck a b && (n l.e).cu.eq ((n 2*(b+n 31*a.sq))*m))=true)
  (inv:(m*(n 1-a).sq).eq (n 1)=true):False:=by
 simp only [Bool.and_eq_true] at ck
 apply leave t hd hr hl ck.1
 intro U tu hu _
 have he:(U*S)^3*((1-3*P*(1/S)^2)*(1-R)^2)=2*(L+H*R^2):=by
  rw [mul_pow,show U^3*S^3*((1-3*P*(1/S)^2)*(1-R)^2)
   =((1-R)*U^3)*(1-R)*(S^3-3*P*S) by field_simp [hn],hu,←h.sum];ring
 have h₀:=g.c.nz (x:=n 1-a) (by simp only [Exit.ck,Bool.and_eq_true] at ck;exact ck.1.1.1.1.1.1.1.1.1.1)
 have h₁:=g.c.eq ck.2
 have h₂:=g.c.eq inv
 simp only [g.c.mul,g.c.add,g.c.num,g.c.sub,g.c.sq,g.c.cu,Nat.cast_one,Nat.cast_ofNat] at h₀ h₁ h₂ hh
 have f:=((Red.one g.t).sub (((Red.three g.t).mul (show Red g.t P (g.t.red P) from ⟨hp,rfl⟩)).mul (hs.pow 2))).mul
  (((Red.one g.t).sub hr).pow 2)
 apply g.root _ (by rw [map_mul,tu,ts])
 refine ((Red.two g.t).mul (hl.add (hh.mul (hr.pow 2)))).solve f (by simp [h₀]) he ?_
 simp only [zero_pow (by decide:(2:ℕ)≠0),mul_zero,sub_zero,one_mul]
 rw [h₁,mul_assoc,h₂,mul_one]
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
variable {o:Frame} {g:Spot v K τ ρ} {a b m:E}
structure Mid (H δ ρ R L S P U V W u d R' L' s p:F):Prop where
 pr:Project δ ρ U V W S R' L' s p
 inv:Inverse H δ R L S P u d p s
 eu:u*(U+1)=U-1
 ed:d*(U+1)=V+W
 er:R'*(2*d*s+p+s^2)*ρ= -u*(s^2-p)
 el:L'*(2*d*s+p+s^2)= -p*(d*p+d*s^2+2*p*s)
 qn:2*d*s+p+s^2≠0
 pn:p≠0
 rn:R'≠0
 pair:Pair H (δ^2) R' L' s p
lemma Base.two (c:Base K):(2:K)≠0:=by
 simpa only [c.num,Nat.cast_ofNat] using c.nz (x:=n 2) (by decide)
lemma Mid.coord (c:Mid H δ ρ R L S P U V W u d R' L' s p)
  (hU:Red g.t U (g.c.ev a)) (hV:Red g.t V (g.c.ev b)) (hW:Red g.t W (g.c.ev m))
  {i j:E} (ck:((a+n 1).ok && (i*(a+n 1)).eq (a-n 1) && (j*(a+n 1)).eq (b+m))=true):
  Red g.t u (g.c.ev i)∧Red g.t d (g.c.ev j):=by
 simp only [Bool.and_eq_true] at ck
 have hn:=g.c.nz ck.1.1
 have hu:=g.c.eq ck.1.2
 have hd:=g.c.eq ck.2
 simp only [g.c.add,g.c.sub,g.c.num,g.c.mul,Nat.cast_one] at hn hu hd
 exact ⟨(hU.sub (Red.one _)).solve (hU.add (Red.one _)) hn c.eu hu,
  (hV.add hW).solve (hU.add (Red.one _)) hn c.ed hd⟩
lemma Mid.pval (c:Mid H δ ρ R L S P U V W u d R' L' s p)
  (hU:Red g.t U (g.c.ev a)) (hV:Red g.t V (g.c.ev b)) (hW:Red g.t W (g.c.ev m))
  (hδ:Red g.t δ (g.c.ev (n 24))) {i:E}
  (ck:((b-m).ok && (i*(b-m)).eq (n 24*(a-n 1)))=true):Red g.t p (g.c.ev i):=by
 simp only [Bool.and_eq_true] at ck
 have hn:=g.c.nz ck.1
 have hp:=g.c.eq ck.2
 simp only [g.c.sub,g.c.num,g.c.mul,Nat.cast_one] at hn hp hδ
 exact (hδ.mul (hU.sub (Red.one _))).solve (hV.sub hW) hn c.pr.d hp
set_option maxHeartbeats 1100000 in
lemma Mid.largeS (c:Mid H δ ρ R L S P U V W u d R' L' s p)
  {j:K} (hu:Red g.t u j) (hj:j^2= -3) (hd:Red g.t d (-1))
  (hS:Red g.t S (-2)) (hp:Red g.t p (g.c.ev a))
  {i:E} (he:g.c.ev i*g.c.b= -j):
  s≠0∧Red g.t (1/s) 0∧Red g.t R' (g.c.ev i)∧Red g.t L' (g.c.ev a):=by
 have hb:=g.c.square
 have hρ:g.c.b≠0:=by simpa only [g.c.root] using g.c.nz (x:=r) (by decide)
 have hn:(-2:K)*(1-j^2)+4*(-1)≠0:=by
  have hn:=g.c.nz (x:=n 12) (by decide)
  rw [g.c.num,Nat.cast_ofNat] at hn
  intro h;apply hn;linear_combination -h+2*hj
 have k:=Red.three g.t
 have t:=Red.two g.t
 have w:=Red.one g.t
 have m:=((hS.mul (w.sub (hu.pow 2))).add (((t.pow 2).change (by ring:(2:K)^2=4)).mul hd))
 have em:S*(1-u^2)+2^2*d= -(3+u^2)*s:=by linear_combination c.inv.srel
 have ns:s≠0:=by intro h;exact (m.unit hn).nz (by rw [em,h,mul_zero])
 have h:Red g.t (1/s) 0:=((k.add (hu.pow 2)).neg).solve m hn
  (by rw [em];field_simp [ns]) (by rw [hj];ring)
 have hq:=(((t.mul hd).mul h).add (hp.mul (h.pow 2))).add w
 have hy:=(w.sub (hp.mul (h.pow 2)))
 have hn':2*(-1:K)*0+g.c.ev a*0^2+1=1:=by ring
 have hh:=hq.change hn'
 have hr:=(hu.neg.mul hy).solve (hh.mul g.rho) (by simpa using hρ)
  (show R'*((2*d*(1/s)+p*(1/s)^2+1)*ρ)= -u*(1-p*(1/s)^2) by
   field_simp [ns];linear_combination c.er) (c:=g.c.ev i)
  (by simpa using he)
 have hl:=(hp.neg.mul (((hd.mul hp).mul (h.pow 2)).add hd |>.add ((t.mul hp).mul h))).solve
  hh one_ne_zero (show L'*(2*d*(1/s)+p*(1/s)^2+1)= -p*(d*p*(1/s)^2+d+2*p*(1/s)) by
   field_simp [ns];linear_combination c.el) (c:=g.c.ev a) (by ring)
 exact ⟨ns,h,hr,hl⟩
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
variable {g:Spot v K τ ρ} {a b m:E}
lemma Mid.s_equation (c:Mid H δ ρ R L S P U V W u d R' L' s p):
  s*(3*(1-u^2)+12*d*(s/p)+(4*d^2-P*(1-u^2))*(s/p)^2)=
   -(2*H*u^2*(1/p)+12*d^2*(s/p)+6*d):=by
 have hh:4*d^2-P*(1-u^2)=p*(3+u^2):=by linear_combination -c.inv.a
 rw [hh]
 field_simp [c.pn]
 linear_combination c.inv.f
set_option maxHeartbeats 1600000 in
lemma Mid.largeP (c:Mid H δ ρ R L S P U V W u d R' L' s p)
  {j:K} (hu:Red g.t u j) (hj:j^2= -3) (hd:Red g.t d 2)
  (hS:Red g.t S (-2)) (hP:Red g.t P 1)
  (hh:Red g.t H (g.c.ev (n 31))) (hδ:Red g.t δ (g.c.ev (n 24)))
  (hU:Red g.t U (g.c.ev a)) (hV:Red g.t V (g.c.ev b)) (hW:Red g.t W (g.c.ev m))
  {i:E} (he:g.c.ev i*g.c.b=j)
  (ck:((n 24*(a-n 1)).ok && b.eq m)=true):
  Red g.t s (-1)∧Red g.t R' (g.c.ev i)∧Red g.t L' (-(g.c.ev (n 31))):=by
 simp only [Bool.and_eq_true] at ck
 have hvw:=g.c.eq ck.2
 have hn:=g.c.nz ck.1
 simp only [g.c.mul,g.c.sub,g.c.num,Nat.cast_one] at hn hδ
 have hρ:g.c.b≠0:=by simpa only [g.c.root] using g.c.nz (x:=r) (by decide)
 have nt:(12:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 12) (by decide)
 have n₁:=Red.one g.t
 have n₂:=Red.two g.t
 have n₃:=Red.three g.t
 have n₄:Red g.t 4 4:=by simpa using Red.num g.t 4
 have n₆:Red g.t 6 6:=by simpa using Red.num g.t 6
 have n₁₂:Red g.t 12 12:=by simpa using Red.num g.t 12
 have hp:Red g.t (1/p) 0:=(hV.sub hW).solve (hδ.mul (hU.sub n₁)) hn
  (by rw [←c.pr.d];field_simp [c.pn]) (by rw [hvw];ring)
 have ht:=(n₄.mul (hd.pow 2)).sub (hP.mul (n₁.sub (hu.pow 2)))
 have ht':=ht.change (show (4:K)*2^2-1*(1-j^2)=12 by rw [hj];ring)
 have hsp:Red g.t (s/p) 0:=
  (((hS.mul (n₁.sub (hu.pow 2))).add (n₄.mul hd)).neg).solve ht' nt
   (by rw [show 4*d^2-P*(1-u^2)=p*(3+u^2) by linear_combination -c.inv.a]
       field_simp [c.pn];linear_combination c.inv.srel)
   (by rw [hj];ring)
 have h₁:=((n₃.mul (n₁.sub (hu.pow 2))).add ((n₁₂.mul hd).mul hsp)).add (ht'.mul (hsp.pow 2))
 have h₂:=(((((n₂.mul hh).mul (hu.pow 2)).mul hp).add
  ((n₁₂.mul (hd.pow 2)).mul hsp)).add (n₆.mul hd)).neg
 have hs:Red g.t s (-1):=h₂.solve h₁ (by rw [hj];convert nt using 1;ring)
  c.s_equation (by rw [hj];ring)
 have hm:=((((n₂.mul hd).mul hs).mul hp).add n₁).add ((hs.pow 2).mul hp)
 have hq:Red g.t (2*d*s*(1/p)+1+s^2*(1/p)) 1:=hm.change (by ring)
 have hr:Red g.t R' (g.c.ev i):=
  (hu.neg.mul (((hs.pow 2).mul hp).sub n₁)).solve (hq.mul g.rho) (by simpa using hρ)
   (by field_simp [c.pn];linear_combination c.er) (by simpa using he)
 have hl:Red g.t (L'/p) 0:=
  (((hd.add ((hd.mul (hs.pow 2)).mul hp)).add (n₂.mul hs)).neg).solve hq one_ne_zero
   (by field_simp [c.pn];linear_combination c.el) (by ring)
 have hy:Red g.t (p*(1-R'^2)) 0:=by
  refine ((hl.pow 2).sub (((hδ.mul hr).mul hp).pow 2)).change (by ring:_=(0:K)) |>.of_eq ?_
  field_simp [c.pn];linear_combination -c.pair.product
 have hx:=(hy.mul hp).of_eq (show 1-R'^2=p*(1-R'^2)*(1/p) by field_simp [c.pn])
 have h₃:=((hs.pow 3).mul hx).sub ((n₃.mul hs).mul hy)
 have hr₁:(g.c.ev i)^2=1:=by
  have h₄:=hx.eq (n₁.sub (hr.pow 2))
  linear_combination h₄
 refine ⟨hs,hr,(h₃.sub ((n₂.mul hh).mul (hr.pow 2))).solve n₂ g.c.two ?_ ?_⟩
 ·linear_combination -c.pair.sum
 ·rw [hr₁];ring
end C3D.Mod47
namespace C3D.Mod47
open Lc
variable {F K:Type} [Field F] [Field K] [CharZero F]
variable {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
variable {g:Spot v K τ ρ} {a b m:E}
set_option maxHeartbeats 1200000 in
lemma Mid.small_eq (c:Mid H δ ρ R L S P U V W u d R' L' s p) (hρ:ρ≠0):
  ∃ q,q*(3*(2*d+s))= -(s^3-3*p*s+2*H)∧
   R'*(q*ρ*(2*d+s)*(V-W))=2*δ*(U+1)*(s+d)-s*u*q*(V-W):=by
 let q:=(2*d*s+p+s^2)/u^2
 have hu:u≠0:=by
  intro e
  have he:=c.er
  rw [e,neg_zero,zero_mul] at he
  exact mul_ne_zero (mul_ne_zero c.rn c.qn) hρ he
 have hq:q*u^2=2*d*s+p+s^2:=div_mul_cancel₀ _ (pow_ne_zero 2 hu)
 have er:R'*q*ρ*u= -(s^2-p):=by
  apply mul_right_cancel₀ hu
  linear_combination R'*ρ*hq+c.er
 refine ⟨q,?_,?_⟩
 ·apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  linear_combination 3*(2*d+s)*hq+c.inv.f
 ·apply mul_right_cancel₀ hu
  linear_combination (2*d+s)*(V-W)*er+s*(V-W)*hq+2*(s+d)*c.pr.d - 2*δ*(s+d)*c.eu
set_option maxHeartbeats 1300000 in
lemma Mid.small (c:Mid H δ ρ R L S P U V W u d R' L' s p)
  (hu:Red g.t u 0) (hd:Red g.t d 24) (hS:Red g.t S (-2))
  (hh:Red g.t H (g.c.ev (n 31))) (hδ:Red g.t δ (g.c.ev (n 24)))
  (hU:Red g.t U (g.c.ev a)) (hV:Red g.t V (g.c.ev b)) (hW:Red g.t W (g.c.ev m))
  {i:E} (hρ:ρ≠0)
  (ck:((b-m).ok && a.eq (n 1) && (i*(n 42*r*(n 2*n 24)*(b-m))).eq
   (n 2*n 24*(a+n 1)*n 24) && (n 36).eq (-(n 31*i.sq)))=true):
  Red g.t s 0∧Red g.t R' (g.c.ev i)∧Red g.t L' (g.c.ev (n 36)):=by
 simp only [Bool.and_eq_true] at ck
 obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩:=ck
 have hn:=g.c.nz h₁
 have hA:=g.c.eq h₂
 have hB:=g.c.eq h₃
 have hC:=g.c.eq h₄
 simp only [g.c.sub,g.c.mul,g.c.num,g.c.add,g.c.sq,g.c.neg,g.c.root,Nat.cast_one,Nat.cast_ofNat] at hn hA hB hC hh hδ
 have n₁:=Red.one g.t
 have n₂:=Red.two g.t
 have n₃:=Red.three g.t
 have n₄:Red g.t 4 4:=by simpa using Red.num g.t 4
 have ht:(3:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 3) (by decide)
 have hs:Red g.t s 0:=
  (((hS.mul (n₁.sub (hu.pow 2))).add (n₄.mul hd)).neg).solve
   (n₃.add (hu.pow 2)) (by simpa using ht) (by linear_combination c.inv.srel)
   (by linear_combination 2*g.c.zero)
 have hp:Red g.t p 0:=(hδ.mul (hU.sub n₁)).solve (hV.sub hW) hn c.pr.d (by rw [hA];ring)
 obtain ⟨q,eq,er⟩:=c.small_eq hρ
 have hj:=(n₂.mul hd).add hs
 have hq:Red g.t q 42:=
  ((((hs.pow 3).sub ((n₃.mul hp).mul hs)).add (n₂.mul hh)).neg).solve
   (n₃.mul hj) (by
    have h:(144:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 144) (by decide)
    convert h using 1;ring) eq (by linear_combination 130*g.c.zero)
 have hρ':g.c.b≠0:=by simpa only [g.c.root] using g.c.nz (x:=r) (by decide)
 have h₄₂:(42:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 42) (by decide)
 have h₂₄:(24:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 24) (by decide)
 have hR:Red g.t R' (g.c.ev i):=
  ((((n₂.mul hδ).mul (hU.add n₁)).mul (hs.add hd)).sub
   (((hs.mul hu).mul hq).mul (hV.sub hW))).solve
   (((hq.mul g.rho).mul hj).mul (hV.sub hW))
   (by simp [h₄₂,hρ',g.c.two,h₂₄,hn]) er (by simpa using hB)
 refine ⟨hs,hR,?_⟩
 apply (((((hs.pow 3).sub ((n₃.mul hp).mul hs)).mul (n₁.sub (hR.pow 2))).sub
  ((n₂.mul hh).mul (hR.pow 2))).solve n₂ g.c.two)
 ·linear_combination -c.pair.sum
 ·rw [g.c.num,Nat.cast_ofNat,hC];ring
end C3D.Mod47
namespace C3D.Mod47
open Lc
def α:E:=n 1
def β:E:=n 46
lemma e0roots:(α.cu.eq e0.out.x && β.cu.eq e0.out.y)=true:=by decide +kernel
def identity:Frame:=⟨⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨2,0⟩,⟨1,0⟩⟩
def plain:Trail:=⟨1,1,1,⟨⟨1,0⟩,⟨46,0⟩,⟨46,0⟩,⟨45,0⟩,⟨1,0⟩⟩,⟨24,23⟩⟩
def end01:Exit:=⟨8,19,0,0,⟨⟨10,22⟩,⟨7,15⟩,⟨26,4⟩,⟨35,0⟩,⟨41,0⟩⟩,⟨5,16⟩⟩
def end02:Exit:=⟨6,0,20,0,⟨⟨10,25⟩,⟨7,32⟩,⟨26,43⟩,⟨35,0⟩,⟨41,0⟩⟩,⟨5,31⟩⟩
def end10:Exit:=⟨0,0,9,18,⟨⟨20,33⟩,⟨23,0⟩,⟨37,7⟩,⟨20,0⟩,⟨34,0⟩⟩,⟨3,27⟩⟩
def end11:Exit:=⟨0,38,0,3,⟨⟨16,44⟩,⟨8,22⟩,⟨24,0⟩,⟨6,0⟩,⟨34,0⟩⟩,⟨9,0⟩⟩
def end12:Exit:=⟨0,29,44,0,⟨⟨24,24⟩,⟨44,7⟩,⟨9,42⟩,⟨21,0⟩,⟨11,0⟩⟩,⟨3,28⟩⟩
def end20:Exit:=⟨0,0,9,18,⟨⟨20,33⟩,⟨23,0⟩,⟨37,7⟩,⟨20,0⟩,⟨34,0⟩⟩,⟨3,27⟩⟩
def end21:Exit:=⟨0,29,44,0,⟨⟨24,24⟩,⟨44,7⟩,⟨9,42⟩,⟨21,0⟩,⟨11,0⟩⟩,⟨3,28⟩⟩
def end22:Exit:=⟨0,38,0,3,⟨⟨16,44⟩,⟨8,22⟩,⟨24,0⟩,⟨6,0⟩,⟨34,0⟩⟩,⟨9,0⟩⟩
set_option maxHeartbeats 3800000 in
lemma finish0 {F K:Type} [Field F] [Field K] [CharZero F]
  {v:Pl F} {τ σ:F ≃+* F} {ρ δ H R L S P U V W u d s p R' L':F}
  {g:Spot v K τ ρ} (sc:Scene g δ R L S P e0.out) (hd:Red g.t δ (g.c.ev (n 24)))
  (hh:Red g.t H (g.c.ev (n 31))) (hn:ρ≠0) (hi:Function.Involutive σ)
  (ts:τ s=s) (hr₁:1+R'≠0)
  (rad:Radicals σ τ true δ R L P U V W)
  (c:Mid H δ ρ R L S P U V W u d R' L' s p) (t:Tail σ τ v H δ ρ R' L' s p):False:=by
 have hS:Red g.t S (-2):=sc.s.change (by
  have he:=g.c.eq (x:=e0.out.s) (y:=-(n 2)) (by decide +kernel)
  simpa only [g.c.neg,g.c.num,Nat.cast_ofNat] using he)
 have hP:Red g.t P 1:=sc.p.change (by
  have he:=g.c.eq (x:=e0.out.p) (y:=n 1) (by decide +kernel)
  simpa only [g.c.num,Nat.cast_one] using he)
 obtain ⟨hu,hv⟩:=sc.choose rad e0roots
 rcases hu with hU|hU|hU <;> rcases hv with hV|hV|hV
 ·have he:=shift (w:=β) (o:=identity) sc hd rad c.pr hU hV (by decide +kernel)
  exact t.cut (l:=plain) hd he (by decide +kernel)
 ·have hW:=sc.third (w:=⟨24,24⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=(n 0)) (j:=(n 24)) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  obtain ⟨hs,hr,hl⟩:=c.small (i:=n 25) hu hw hS hh hd hU hV hW hn (by decide +kernel)
  exact leave_small (l:=end01) (m:=n 0) t hd hr hl
   (by simpa only [g.c.num,Nat.cast_zero] using hs) (by decide +kernel)
 ·have hW:=sc.third (w:=⟨24,23⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=(n 0)) (j:=(n 24)) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  obtain ⟨hs,hr,hl⟩:=c.small (i:=n 22) hu hw hS hh hd hU hV hW hn (by decide +kernel)
  exact leave_small (l:=end02) (m:=n 0) t hd hr hl
   (by simpa only [g.c.num,Nat.cast_zero] using hs) (by decide +kernel)
 ·have hW:=sc.third (w:=⟨24,23⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=r) (j:=(-(n 1))) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  have hp:=c.pval (i:=n 24) hU hV hW hd (by decide +kernel)
  obtain ⟨ns,hs,hr,hl⟩:=c.largeS (i:=(-(n 1))) hu g.c.square hw hS hp (by simp only [g.c.num,g.c.neg,Nat.cast_one];ring)
  apply leave_large (l:=end10) (a:=-(n 1)) (m:=n 12) t hd hh
   hr hl c.pair ns hs ts hp.high
  ·decide +kernel
  ·decide +kernel
 ·have hW:=sc.third (w:=⟨46,0⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=r) (j:=(-(n 1))) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  have hp:=c.pval (i:=n 23) hU hV hW hd (by decide +kernel)
  obtain ⟨ns,hs,hr,hl⟩:=c.largeS (i:=(-(n 1))) hu g.c.square hw hS hp (by simp only [g.c.num,g.c.neg,Nat.cast_one];ring)
  apply leave_large (l:=end11) (a:=-(n 1)) (m:=n 12) t hd hh
   hr hl c.pair ns hs ts hp.high
  ·decide +kernel
  ·decide +kernel
 ·have hW:=sc.third (w:=⟨24,24⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=r) (j:=(n 2)) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  obtain ⟨hs,hr,hl⟩:=c.largeP (i:=(n 1)) hu g.c.square hw hS hP hh hd hU hV hW
   (by simp only [g.c.num,g.c.neg,Nat.cast_one];ring) (by decide +kernel)
  exact leave_small (l:=end12) (m:=-(n 1)) (t.flip hi hr₁) hd
   (hr.neg.change (g.c.neg _).symm) (hl.change (g.c.neg _).symm)
   (by simpa only [g.c.neg,g.c.num,Nat.cast_one] using hs) (by decide +kernel)
 ·have hW:=sc.third (w:=⟨24,24⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=(-r)) (j:=(-(n 1))) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  have hp:=c.pval (i:=n 24) hU hV hW hd (by decide +kernel)
  obtain ⟨ns,hs,hr,hl⟩:=c.largeS (i:=(n 1)) hu (by rw [neg_sq,g.c.square]) hw hS hp (by simp only [g.c.num,g.c.neg,Nat.cast_one];ring)
  apply leave_large (l:=end20) (a:=-(n 1)) (m:=n 12) (t.flip hi hr₁) hd hh
   (hr.neg.change (g.c.neg _).symm) hl (pairFlip c.pair) ns hs ts hp.high
  ·decide +kernel
  ·decide +kernel
 ·have hW:=sc.third (w:=⟨24,23⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=(-r)) (j:=(n 2)) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  obtain ⟨hs,hr,hl⟩:=c.largeP (i:=(-(n 1))) hu (by rw [neg_sq,g.c.square]) hw hS hP hh hd hU hV hW
   (by simp only [g.c.num,g.c.neg,Nat.cast_one];ring) (by decide +kernel)
  exact leave_small (l:=end21) (m:=-(n 1)) t hd
   hr (hl.change (g.c.neg _).symm)
   (by simpa only [g.c.neg,g.c.num,Nat.cast_one] using hs) (by decide +kernel)
 ·have hW:=sc.third (w:=⟨46,0⟩) rad hU hV (by decide +kernel)
  obtain ⟨hu,hw⟩:=c.coord (i:=(-r)) (j:=(-(n 1))) hU hV hW (by decide +kernel)
  simp only [g.c.num,g.c.neg,g.c.root,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hu hw
  have hp:=c.pval (i:=n 23) hU hV hW hd (by decide +kernel)
  obtain ⟨ns,hs,hr,hl⟩:=c.largeS (i:=(n 1)) hu (by rw [neg_sq,g.c.square]) hw hS hp (by simp only [g.c.num,g.c.neg,Nat.cast_one];ring)
  apply leave_large (l:=end22) (a:=-(n 1)) (m:=n 12) (t.flip hi hr₁) hd hh
   (hr.neg.change (g.c.neg _).symm) hl (pairFlip c.pair) ns hs ts hp.high
  ·decide +kernel
  ·decide +kernel
end C3D.Mod47
namespace C3D.Mod47
open Lc
lemma third_cases {F K K':Type} [Field F] [Field K] [Field K'] [CharZero F]
  {v v':Pl F} {τ σ:F ≃+* F} {a j k ρ δ H R L S P U V W u d s p R' L':F}
  {g:Spot v K τ ρ} {g':Spot v' K' τ ρ} {x:ℕ}
  (f:First τ a j k δ ρ x R L S P) (m:Match g a j k δ mainRow)
  (m':Match g' a j k δ sideRow)
  (hh:Red g.t H (g.c.ev (n 31))) (hn:ρ≠0) (hi:Function.Involutive σ)
  (ts:τ s=s) (hr₁:1+R'≠0)
  (rad:Radicals σ τ true δ R L P U V W)
  (c:Mid H δ ρ R L S P U V W u d R' L' s p) (t:Tail σ τ v H δ ρ R' L' s p):False:=by
 have hd:Red g.t δ (g.c.ev (n 24)):=m.rd.change (g.c.num 24).symm
 rcases first_cases f m m' rad with hx|hx|hx
 ·exact finish0 (f.apply m hx k0) hd hh hn hi ts hr₁ rad c t
 ·apply finish7 (f.apply m hx k7) hd rad c.pr t
  ·intro sc;exact t.cusp (c:=cA) sc hd hh hn (by decide +kernel) (.inl ⟨_,_,checkA⟩)
  ·intro sc;exact t.cusp (c:=cB) sc hd hh hn (by decide +kernel) (.inr ⟨_,_,_,checkB⟩)
 ·exact finish28 (f.apply m hx k28) hd rad c.pr t
end C3D.Mod47
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {σ τ:F ≃+* F} {v:Pl F}
variable {a j k δ ρ R L S P U V W s p:F}
lemma fixed_cubes (hr:τ ρ= -ρ) (hs:ρ^2= -3)
  (hu:τ U=U) (hv:τ V=V) (h:U^3=V^3):U=V:=by
 have e:(U-V)*(2*U+(1+ρ)*V)*(2*U+(1-ρ)*V)=0:=by
  linear_combination 4*h - (U-V)*V^2*hs
 have hn:ρ≠0:=by intro e;rw [e] at hs;norm_num at hs
 rcases mul_eq_zero.mp e with e|e
 ·rcases mul_eq_zero.mp e with e|e
  ·exact sub_eq_zero.mp e
  have e':=congrArg τ e
  simp only [map_mul,map_add,map_ofNat,map_one,map_zero,hr,hu,hv] at e'
  apply mul_left_cancel₀ hn;linear_combination ((ρ-3)*e+(ρ+3)*e')/4
 ·have e':=congrArg τ e
  simp only [map_mul,map_add,map_sub,map_ofNat,map_one,map_zero,hr,hu,hv] at e'
  apply mul_left_cancel₀ hn;linear_combination ((ρ+3)*e+(ρ-3)*e')/4
lemma unit_of_cube (hu:At v (U^3) 0):At v U 0:=by
 obtain ⟨i,hi⟩:=exactOrZero v (show U≠0 by intro e;exact hu.nz (by simp [e]))
 have he:=hu.eq (hi.pow 3)
 exact hi.change (by norm_num at he;omega)
structure Dyadic (σ τ:F ≃+* F) (v:Pl F) (a j k:F):Prop where
 two:At v 2 3
 root:At v (a-1) 1
 unit:∀ {x:F},σ x=x→τ x=x→At v x 0→Cl v x 1 1
 cycle:∃ g:F ≃+* F,g a=j∧g j=k∧(∀ x,τ (g x)=g (τ x))∧
  ∀ x,Cl v x 1 1→Cl v (g x) 1 1
lemma Dyadic.first (c:Dyadic σ τ v a j k)
  (x:ℕ) (h:U^3=1-a*x) (su:σ U=U) (tu:τ U=U):Cl v U 1 1:=by
 have ha:=Cl.atVal (show Cl v a 1 1 from c.root.ge) (At.one v) (by decide)
 have hx:=c.two.ge.mul (Hi.nat v (x/2))
 rcases (show x=2*(x/2)∨x=2*(x/2)+1 by omega) with he|he
 ·apply c.unit su tu;apply unit_of_cube
  have hh:(x:F)=2*↑(x/2:ℕ):=by exact_mod_cast he
  rw [h,hh];exact (At.one v).sub (ha.ge.mul hx) (by decide)
 have hh:(x:F)=2*↑(x/2:ℕ)+1:=by exact_mod_cast he
 have hv:At v (U^3) 1:=(c.root.neg.sub (ha.ge.mul hx) (by decide)).of_eq (by rw [h,hh];ring)
 obtain ⟨i,hi⟩:=exactOrZero v (show U≠0 by intro e;exact hv.nz (by simp [e]))
 have he':=hv.eq (hi.pow 3)
 norm_num at he';omega
lemma Dyadic.roots (c:Dyadic σ τ v a j k) (hr:τ ρ= -ρ) (hs:ρ^2= -3)
  (x:ℕ) (h:U^3=1-a*x) (h':V^3=1-j*x) (h'':W^3=1-k*x)
  (su:σ U=U) (tu:τ U=U) (tv:τ V=V) (tw:τ W=W):
  Cl v U 1 1∧Cl v V 1 1∧Cl v W 1 1:=by
 obtain ⟨g,ea,ej,hg,hg'⟩:=c.cycle
 have hv:V=g U:=fixed_cubes hr hs tv (by rw [hg,tu])
  (by rw [←map_pow,h',h,map_sub,map_one,map_mul,ea,map_natCast])
 have hw:W=g V:=fixed_cubes hr hs tw (by rw [hg,tv])
  (by rw [←map_pow,h'',h',map_sub,map_one,map_mul,ej,map_natCast])
 have hu:=c.first x h su tu
 rw [hw,hv];exact ⟨hu,hg' _ hu,hg' _ (hg' _ hu)⟩
end C3D
namespace C3D
open Lc
variable {F:Type} [Field F] [CharZero F] {v:Pl F}
variable {δ ρ R L S P U V W s p:F}
set_option maxHeartbeats 1000000 in
lemma Project.two (pr:Project δ ρ U V W (1+P) R L s p)
  (h₂:At v (2:F) 3) (hr:ρ^2= -3) (hp:V*W=P*U)
  (hU:Cl v U 1 1) (hV:Cl v V 1 1) (hW:Cl v W 1 1) (hn:1-R≠0):
  Cl v ((1+R)/(1-R)) 1 1:=by
 have h:=At.one v
 have hu:=hU.unit h (by decide)
 have hv:=hV.unit h (by decide)
 have hw:=hW.unit h (by decide)
 have eu:Hi v (1+U) 1:=(hU.high.add (h₂.ge.mono (by decide))).of_eq (by ring)
 have ev:Hi v (V+W) 1:=((hV.high.add hW.high).add (h₂.ge.mono (by decide))).of_eq (by ring)
 have e:Hi v (1+P) 1:=by
  refine (((hV.mul hW hv.ge h.ge).high.add hU.high).add (h₂.ge.mono (by decide))).of_factor ?_ hu (by decide)
  linear_combination -hp
 have ha:At v (1+U+U^2) 0:=
  (((hu.pow 2).change (by decide:(2:ℕ)*(0:ℤ)=0)).add eu (by decide)).of_eq (by ring)
 have hh:At v (V^2+V*W+W^2) 0:=by
  have hvw:=((hV.square h (by decide)).add (hV.mul hW hv.ge h.ge)).add (hW.square h (by decide))
  exact ((hvw.high.add (h₂.ge.mono (by decide))).approx (by ring:V^2+V*W+W^2-1=_)).unit h (by decide)
 have hP:At v p 0:=hh.of_factor pr.h ha (by decide)
 have hs:Hi v s 1:=
  ((hu.ge.mul e).add ((eu.mul ev).mono (by decide))).neg.of_factor pr.t ha (by decide)
 have hm:Hi v (denom U V W s p) 1:=
  (eu.mul (((hs.pow 2).mono (by decide:(0:ℤ)≤↑(2:ℕ)*1)).add hP.ge)).add
   (((h₂.ge.mul ev).mul hs).mono (by decide))
 let ω:=(ρ-1)/2
 have he:2*ω=ρ-1:=mul_div_cancel₀ _ h₂.nz
 have ho:At v ω 0:=by
  apply unit_of_cube
  have ho':ω^3=1:=by
   dsimp [ω];linear_combination (ρ-3)*hr/8
  rw [ho'];exact h
 let t:=p+U*s^2+(V+W)*s+ω*denom U V W s p
 have ht:At v t 0:=((hP.add (hu.ge.mul (hs.pow 2)) (by decide)).add
  (ev.mul hs) (by decide)).add (ho.ge.mul hm) (by decide)
 have hf:2*t=(1-R)*denom U V W s p*ρ:=by
  dsimp only [t]
  have er:=pr.r
  unfold denom at *
  linear_combination er+((1+U)*(s^2+p)+2*(V+W)*s)*he
 have he':((1+R)/(1-R)-1)*t= -(U-1)*(s^2-p):=by
  have he₀:=pr.r
  field_simp [hn]
  linear_combination R*hf+(1-R)*he₀
 exact (hU.high.neg.mul (((hs.pow 2).mono (by decide:(0:ℤ)≤↑(2:ℕ)*1)).sub hP.ge)).of_factor
  he' ht (by decide)
end C3D
namespace C3D
open Lc
variable {F K K':Type} [Field F] [CharZero F] [Field K] [Field K']
variable {σ τ:F ≃+* F} {v v₂ v₄ v₅:Pl F} {ρ H δ a j k R L S P:F}
def EndSieve (σ τ:F ≃+* F) (v v₂ v₄:Pl F) (H δ:F):Prop:=
 ∀ {X Y Z S P:F},Aff δ ((H+δ)/2) X Y Z S P→
  InvBy σ false X→InvBy τ true X→InvBy σ true (Y/Z)→InvBy τ true (Y/Z)→
  Cl v X 1 3→Cl v (Y/Z) 1 3→
  Cube (Y/Z)∨(¬Cl v₂ X 1 1∧¬LC v₄ Z)
lemma final_place (c:Sieve σ τ v H δ ρ) (f:EndSieve σ τ v v₂ v₄ H δ)
  (ch:Chain σ τ v H δ ρ 1 0 true R L S P):
  Pair H (δ^2) R L S P∧P≠0∧1-R≠0∧1+R≠0∧R≠0∧
  ¬Cl v₂ ((1+R)/(1-R)) 1 1∧¬LC v₄ ((L-δ*R)/(1-R)):=by
 rw [Chain] at ch
 obtain ⟨pair,rat,g,w,hw,hw',hr⟩:=ch
 have hR:At v R 3:=hr.atVal ((c.hρ.pow 3).mul hw) (by decide)
 let X:=(1+R)/(1-R)
 let Y:=(L+δ*R)/(1-R)
 let Z:=(L-δ*R)/(1-R)
 have hu:=(At.one v).sub hR.ge (by decide)
 have hv:=(At.one v).add hR.ge (by decide)
 have hz:=g.atL.sub (c.hδ.mul hR).ge (by decide)
 have aff:Aff δ ((H+δ)/2) X Y Z S P:=affine_pair pair hu.nz hv.nz g.atP.nz rfl rfl rfl
 have e:Y/Z=(L+δ*R)/(L-δ*R):=by dsimp [Y,Z];field_simp [hu.nz,hz.nz]
 obtain ⟨s,t,q,r⟩:=affine_sym c.sym rat (show X=_ from rfl) e
 have hx:Cl v X 1 3:=(c.h3.two.ge.mul hR.ge).of_factor
  (by dsimp [X];rw [sub_mul,div_mul_cancel₀ _ hu.nz];ring) hu (by decide)
 have hb:Cl v (Y/Z) 1 3:=by
  rw [e]
  exact ((c.h3.two.mul c.hδ).ge.mul hR.ge).of_factor (by rw [sub_mul,div_mul_cancel₀ _ hz.nz];ring)
   hz (by decide)
 refine ⟨pair,g.atP.nz,hu.nz,hv.nz,hR.nz,?_⟩
 rcases f aff s t q r hx hb with ⟨J,hj⟩|good
 ·exfalso
  apply tip_exclusion c.h3 c.hρ c.sq c.hδ c.no g hw hw' hr (J:=J)
  rw [hj,e,mul_div_cancel₀ _ hz.nz]
 ·exact good
lemma Radicals.tw {U V W:F} (rt:Radicals σ τ false δ R L P U V W)
  (iv:Involutions σ τ):τ W=W:=by
 have ht:τ V=V:=rt.tv
 rw [←rt.sv,←iv.st V,ht]
lemma end_tail (c:Sieve σ τ v H δ ρ) (f:EndSieve σ τ v v₂ v₄ H δ)
  (ch:Chain σ τ v H δ ρ 1 1 false R L S P):
  (Pair H (δ^2) R L S P∧Rational σ τ false R L S P∧R≠0∧1+R≠0∧P≠0)∧
   Mod47.Tail σ τ v₄ H δ ρ R L S P:=by
 rw [Chain] at ch
 obtain ⟨h,u,d,p,s,R',L',e,hr,hl,hq,ch⟩:=ch
 obtain ⟨U,V,W,rt,hp,eu,ed⟩:=e.project hr hl hq
 obtain ⟨pair,pn,hn,hn',rn,_,bad⟩:=final_place c f ch
 exact ⟨h,⟨U,V,W,u,d,R',L',s,p,rt,rt.tw c.invol,hp,e.inv,eu,ed,hr,hq,pair,pn,hn,hn',rn,bad⟩⟩
open Mod47 in
lemma half_four (c:Sieve σ τ v H δ ρ) (f:EndSieve σ τ v v₂ v₄ H δ)
  {g:Spot v₄ K τ ρ} {g':Spot v₅ K' τ ρ} (m:Match g a j k δ mainRow)
  (m':Match g' a j k δ sideRow) (hh:Red g.t H (g.c.ev (n 31)))
  {x:ℕ} (first:First τ a j k δ ρ x R L S P)
  (ch:Chain σ τ v H δ ρ 1 2 true R L S P):False:=by
 rw [Chain] at ch
 obtain ⟨_,u,d,p,s,R',L',e,hr,hl,hq,ch⟩:=ch
 obtain ⟨U,V,W,rt,hp,eu,ed⟩:=e.project hr hl hq
 obtain ⟨⟨pair,rat,rn,h₁,pn⟩,t⟩:=end_tail c f ch
 exact third_cases first m m' hh c.hρ.nz c.invol.s rat.fs.snd h₁ rt
  ⟨hp,e.inv,eu,ed,hr,hl,hq,pn,rn,pair⟩ t
open Mod47 in
set_option maxHeartbeats 1600000 in
lemma short_done (c:Sieve σ τ v H δ ρ) (f:EndSieve σ τ v v₂ v₄ H δ)
  (dy:Dyadic σ τ v₂ a j k)
  {g:Spot v₄ K τ ρ} {g':Spot v₅ K' τ ρ} (m:Match g a j k δ mainRow)
  (m':Match g' a j k δ sideRow) (hh:Red g.t H (g.c.ev (n 31)))
  (ha:At v a 0) (ed:δ=(j-k)/a):Short σ τ v H δ ρ a j k:=by
 intro x P n _ h₂ h₄ hx _ _ ch
 have hn:=(c.h3.two.sub (ha.mul hx).ge (by omega)).nz
 have ht:τ (x:F)=x:=map_natCast τ x
 obtain ⟨k',hk'⟩:=c.par ht hx
 have hi:n=2∨n=4:=by omega
 have e:n-1=n-2+1:=by omega
 rw [e,Chain] at ch
 obtain ⟨_,u,d,p,s,R',L',et,hr,hl,hq,ch⟩:=ch
 obtain ⟨U,V,W,rt,pr,eu,ed'⟩:=et.project hr hl hq
 obtain ⟨hU,hV,hW⟩:=Radicals.initial (a:=a) (j:=j) (k:=k) (x:=(x:F)) (ed▸rt) ha.nz hn
 have tw:=rt.tw c.invol
 rcases hi with rfl|rfl
 ·obtain ⟨hu,hv,hw⟩:=dy.roots c.sym.tr c.sq x hU hV hW rt.su rt.tu rt.tv tw
  obtain ⟨_,_,h₁,_,_,bad,_⟩:=final_place c f ch
  exact bad (pr.two dy.two c.sq rt.prod hu hv hw h₁)
 ·exact half_four c f m m' hh (x:=x) ⟨U,V,W,P,hU,hV,hW,rt.tu,rt.tv,tw,rt.prod,pr⟩ ch
end C3D

-- 在三次多项式的分裂域中加入 ρ，其中 ρ²=−3。用 Minkowski 界证明类数为一。
namespace C3D.Ar
noncomputable section
open Lc NumberField IsDedekindDomain WithZero
open scoped NumberField
abbrev Pt (F:Type) [Field F] [NumberField F]:=HeightOneSpectrum (𝓞 F)
variable {F:Type} [Field F] [NumberField F] {P Q:Pt F} {x:F} {n:ℕ}
abbrev val (P:Pt F):Pl F:=P.valuation F
abbrev auto (g:F ≃ₐ[ℚ] F):=RingOfIntegers.mapRingEquiv g.toRingEquiv
lemma integral (P:Pt F) (h:IsIntegral ℤ x):Hi (val P) x 0:=by
 unfold Hi;rw [neg_zero,exp_zero];exact P.valuation_le_one (K:=F) (⟨x,h⟩:𝓞 F)
lemma inHigh (P:Pt F) (x:𝓞 F) (n:ℕ):
  Hi (val P) (x:F) n↔x∈P.asIdeal^n:=by
 unfold Hi val
 rw [HeightOneSpectrum.valuation_of_algebraMap]
 exact P.intValuation_le_pow_iff_mem _ _
lemma inPrime (P:Pt F) (x:𝓞 F):Hi (val P) (x:F) 1↔x∈P.asIdeal:=by
 simpa using inHigh P x 1
lemma outPrime (P:Pt F) (x:𝓞 F):At (val P) (x:F) 0↔x∉P.asIdeal:=by
 unfold At val
 rw [neg_zero,exp_zero]
 exact P.valuation_eq_one_iff_notMem
lemma autopow (g:𝓞 F ≃+* 𝓞 F) (I:Ideal (𝓞 F)):
  Ideal.comap g (I^n)=(Ideal.comap g I)^n:=by
 rw [←RingEquiv.symm_symm g,←Ideal.map_comap_of_equiv,←Ideal.map_comap_of_equiv,Ideal.map_pow]
def pull (g:F ≃ₐ[ℚ] F) (P:Pt F):Pt F where
 asIdeal:=Ideal.comap (auto g) P.asIdeal
 isPrime:=P.isPrime.comap _
 ne_bot:=by
  rw [←RingEquiv.symm_symm (auto g),←Ideal.map_comap_of_equiv]
  exact fun h => P.ne_bot ((Ideal.map_eq_bot_iff_of_injective (auto g).symm.injective).mp h)
lemma pull_trans (g f:F ≃ₐ[ℚ] F) (P:Pt F):
  pull (g.trans f) P=pull g (pull f P):=by
 apply HeightOneSpectrum.ext;ext;rfl
lemma pull_int (g:F ≃ₐ[ℚ] F) (P:Pt F) (x:𝓞 F):
  val (pull g P) (x:F)=val P (g x):=by
 have hs (n:ℕ):Hi (val (pull g P)) (x:F) n↔Hi (val P) (g x) n:=by
  rw [inHigh,show g x=(auto g x:F) from rfl,inHigh]
  change _∈(Ideal.comap (auto g) P.asIdeal)^n↔_
  rw [←autopow];rfl
 by_cases hz:(x:F)=0
 ·simp [hz]
 obtain ⟨i,hi⟩:=exactOrZero (val (pull g P)) hz
 obtain ⟨j,hj⟩:=exactOrZero (val P) ((map_ne_zero_iff g g.injective).mpr hz)
 have hn:0≤ i:=hi.bound (integral _ x.property)
 have hm:0≤ j:=hj.bound (integral _ (auto g x).property)
 have l:i≤ j:=by
  have:=hj.bound ((hs i.toNat).mp (hi.ge.mono (by omega)));omega
 have u:j≤ i:=by
  have:=hi.bound ((hs j.toNat).mpr (hj.ge.mono (by omega)));omega
 exact (hi.change (le_antisymm l u)).trans hj.symm
lemma pull_val (g:F ≃ₐ[ℚ] F) (P:Pt F) (x:F):
  val (pull g P) x=val P (g x):=by
 obtain ⟨n,d,_,rfl⟩:=IsFractionRing.div_surjective (𝓞 F) x
 rw [map_div₀,map_div₀,map_div₀,pull_int,pull_int]
lemma all_int (x:F) (hx:∀ P:Pt F,Hi (val P) x 0):∃ y:𝓞 F,(y:F)=x:=by
 exact HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F) F x
  (fun P => by simpa [Hi] using hx P)
lemma support_int {x:𝓞 F} (hx:x≠0):∀ᶠ P:Pt F in Filter.cofinite,At (val P) (x:F) 0:=by
 rw [Filter.eventually_cofinite]
 refine (Ideal.finite_factors (I:=Ideal.span {x}) (by simpa using hx)).subset ?_
 intro P h
 simpa [outPrime,Ideal.dvd_span_singleton] using h
lemma support {x:F} (hx:x≠0):∀ᶠ P:Pt F in Filter.cofinite,At (val P) x 0:=by
 obtain ⟨n,d,hd,rfl⟩:=IsFractionRing.div_surjective (𝓞 F) x
 have hn:n≠0:=fun h => hx (by simp [h])
 filter_upwards [support_int hn,support_int (nonZeroDivisors.ne_zero hd)] with P hi hj
 exact hi.div hj
variable [IsPrincipalIdealRing (𝓞 F)]
def pi (P:Pt F):𝓞 F:=Submodule.IsPrincipal.generator P.asIdeal
lemma pi_eq (P:Pt F):P.asIdeal=Ideal.span {pi P}:=
 (Ideal.span_singleton_generator _).symm
lemma pi_ne (P:Pt F):pi P≠0:=by
 intro h;apply P.ne_bot;rw [pi_eq,h];simp
lemma pi_at (P:Pt F):At (val P) (pi P:F) 1:=by
 unfold At val
 rw [HeightOneSpectrum.valuation_of_algebraMap]
 exact P.intValuation_singleton (pi_ne P) (pi_eq P)
lemma pi_other (h:P≠Q):At (val P) (pi Q:F) 0:=by
 apply (outPrime P _).mpr
 intro hm
 exact h (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isPrime.ne_top
  (by rw [pi_eq Q];exact (Ideal.span_singleton_le_iff_mem _).mpr hm)).symm)
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField IsDedekindDomain WithZero
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {P:Pt F} {x:F}
lemma approximate (P:Pt F) (x:F):∃ a:𝓞 F,Hi (val P) x 0→Cl (val P) (a:F) x 1:=by
 by_cases h:Hi (val P) x 0
 ·obtain ⟨a,ha⟩:=P.exists_valuation_sub_lt_of_integer
   (show P.valuation F x≤1 by simpa [Hi] using h) 1
  have hh:val P ((a:F)-x)<1:=ha
  have hl:Hi (val P) ((a:F)-x) 0:=by simpa [Hi] using hh.le
  refine ⟨a,fun _ => hl.split.resolve_left ?_⟩
  intro he;apply hh.ne;simpa [At] using he
 ·exact ⟨0,fun hx => (h hx).elim⟩
lemma qeq (P:Pt F) (u v:𝓞 F):
  Ideal.Quotient.mk P.asIdeal u=Ideal.Quotient.mk P.asIdeal v↔
   Cl (val P) (u:F) (v:F) 1:=by
 rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,←inPrime]
 change Hi (val P) (algebraMap (𝓞 F) F (u-v)) 1↔_
 rw [map_sub];rfl
abbrev Res (P:Pt F):=𝓞 F ⧸ P.asIdeal
abbrev quotientField (P:Pt F):Field (Res P):=Ideal.Quotient.field P.asIdeal
def screen (P:Pt F):@Screen F _ (val P) (Res P) (quotientField P):=by
 letI:=quotientField P
 choose b hb using approximate P
 let q:=Ideal.Quotient.mk P.asIdeal
 refine ⟨fun x => q (b x),?_,?_,?_,?_,?_⟩
 ·intro x hx
  refine (show q (b x)=0↔q (b x)=q 0 from ⟨fun h => h.trans (map_zero q).symm,fun h => h.trans (map_zero q)⟩).trans ?_
  rw [qeq]
  change Hi _ (_ - algebraMap (𝓞 F) F 0) _↔_
  rw [map_zero,sub_zero]
  constructor
  ·intro h;exact (h.sub (hb x hx).high).of_eq (by ring)
  ·intro h;exact ((hb x hx).high.add h).of_eq (by ring)
 ·intro x y hx hy
  rw [←map_add,qeq]
  change Cl _ _ (algebraMap (𝓞 F) F (_+_)) _
  rw [map_add]
  exact (hb _ (hx.add hy)).trans ((hb _ hx).add (hb _ hy)).symm
 ·intro x y hx hy
  rw [←map_mul,qeq]
  change Cl _ _ (algebraMap (𝓞 F) F (_*_)) _
  rw [map_mul]
  exact (hb _ (hx.mul hy)).trans ((hb _ hx).mul (hb _ hy) (integral P (b x).property) hy).symm
 ·refine Eq.trans ?_ (map_one q)
  rw [qeq]
  change Cl _ _ (algebraMap (𝓞 F) F 1) _
  rw [map_one];exact hb _ (At.one _).ge
 ·intro y
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
  have h:=integral P x.property
  exact ⟨x,h,(qeq P _ _).mpr (hb _ h)⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField IsDedekindDomain WithZero
open scoped NumberField
local instance resField {E:Type} [Field E] [NumberField E] (P:Pt E):Field (Res P):=quotientField P
variable {F:Type} [Field F] [NumberField F] {P Q:Pt F} {x:F} {p:ℕ}
def Above (P:Pt F) (p:ℕ):=Hi (val P) (p:F) 1
lemma above_iff:Above P p↔(p:𝓞 F)∈P.asIdeal:=by
 rw [←inPrime]
 change _↔Hi _ (algebraMap (𝓞 F) F p) _
 rw [map_natCast];rfl
lemma Above.of_pull (h:Above P p) (g:F ≃ₐ[ℚ] F):Above (Ar.pull g P) p:=by
 unfold Above Hi at *
 rwa [pull_val,map_natCast]
lemma exists_above (F:Type) [Field F] [NumberField F] (hp:p.Prime):∃ P:Pt F,Above P p:=by
 obtain ⟨P,hP,hL,_⟩:=Ideal.exists_isMaximal_dvd_of_dvd_absNorm
  (Nat.prime_iff_prime_int.mp hp) (⊥:Ideal (𝓞 F)) (by simp)
 haveI:P.LiesOver (Ideal.span {(p:ℤ)}):=⟨hL.symm⟩
 refine ⟨⟨P,hP.isPrime,Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩,above_iff.mpr ?_⟩
 change (p:𝓞 F)∈P
 simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p:ℤ)}) p).mp (Ideal.mem_span_singleton_self _)
lemma Above.char (h:Above P p) (hp:p.Prime):CharP (Res P) p:=by
 apply (CharP.charP_iff_prime_eq_zero hp).2
 exact (map_natCast (Ideal.Quotient.mk P.asIdeal) p).symm.trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr (above_iff.mp h))
lemma Above.spectrum (h:Above P p) (hp:p.Prime):
  ∃ e f:ℕ,0<e∧0<f∧At (val P) (p:F) e∧P.asIdeal.absNorm=p^f∧
   ∀ x:Res P,x^(p^f)=x:=by
 haveI:CharP (Res P) p:=h.char hp
 have h0:P.asIdeal.absNorm≠0:=by rw [Ne,Ideal.absNorm_eq_zero_iff];exact P.ne_bot
 haveI:Finite (Res P):=(Ideal.absNorm_ne_zero_iff _).mp h0
 letI:=Fintype.ofFinite (Res P)
 obtain ⟨f,_,hf⟩:=FiniteField.card (Res P) p
 obtain ⟨e,he⟩:=exactOrZero (val P) (Nat.cast_ne_zero (R:=F).mpr hp.ne_zero)
 have hi:=he.bound h
 refine ⟨e.toNat,f,by omega,f.2,he.change (by omega),
  (Nat.card_eq_fintype_card (α:=Res P)).trans hf,fun x => ?_⟩
 rw [←hf];exact FiniteField.pow_card x
lemma Above.other (h:Above P p) (hp:p.Prime) {n:ℕ} (hn:¬p∣n):At (val P) (n:F) 0:=by
 haveI:CharP (Res P) p:=h.char hp
 apply (Red.num (screen P) n).unit
 exact mt (CharP.cast_eq_zero_iff (Res P) p n).mp hn
lemma atprod {I:Type} {w:Pl F} (s:Finset I) (f:I→F) (n:I→ℤ)
  (h:∀ i∈s,At w (f i) (n i)):At w (∏ i∈s,f i) (∑ i∈s,n i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using At.one w
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Finset.sum_insert ha]
  exact (h a (by simp)).mul (ih (fun i hi => h i (by simp [hi])))
variable [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
open scoped Classical in
def fiber (P Q:Pt F):Finset (F ≃ₐ[ℚ] F):=
 Finset.univ.filter fun g => pull g P=Q
lemma fiber_mem {g:F ≃ₐ[ℚ] F}:g∈fiber P Q↔pull g P=Q:=by
 classical
 simp [fiber]
lemma fiber_card {e f:ℕ} (he:At (val P) (p:F) e) (hf:Q.asIdeal.absNorm=p^f):
  (fiber P Q).card=e*f:=by
 classical
 let x:=pi Q
 have hv:At (val P) (∏ g:F ≃ₐ[ℚ] F,g x) ((fiber P Q).card:ℤ):=by
  have h:=atprod (w:=val P) Finset.univ (fun g:F ≃ₐ[ℚ] F => g x)
   (fun g => if pull g P=Q then 1 else 0) (by
    intro g _
    unfold At;rw [←pull_val]
    split
    ·next hh => rw [hh];exact pi_at Q
    ·next hh => exact pi_other hh)
  simpa [fiber] using h
 have hn:(Algebra.norm ℤ x).natAbs=p^f:=by
  rw [pi_eq Q,Ideal.absNorm_span_singleton] at hf;exact hf
 rw [←Algebra.norm_eq_prod_automorphisms,←Algebra.coe_norm_int,map_intCast] at hv
 have hm:At (val P) ((p:F)^f) ((fiber P Q).card:ℤ):=by
  have eq:((Algebra.norm ℤ x).natAbs:F)=(p:F)^f:=by exact_mod_cast hn
  rw [←eq]
  rcases Int.natAbs_eq (Algebra.norm ℤ x) with h|h
  ·exact hv.of_eq (by rw [←Int.cast_natCast,h.symm])
  ·exact hv.neg.of_eq (by rw [←Int.cast_natCast,show ((Algebra.norm ℤ x).natAbs:ℤ)= -Algebra.norm ℤ x by omega,Int.cast_neg])
 have eq:=hm.eq (he.pow f)
 rw [mul_comm] at eq
 exact_mod_cast eq
lemma Above.conjugate (h:Above P p) (h':Above Q p) (hp:p.Prime):
  ∃ g:F ≃ₐ[ℚ] F,pull g P=Q:=by
 obtain ⟨e,_,he,_,v,_⟩:=h.spectrum hp
 obtain ⟨_,f,_,hf,_,u,_⟩:=h'.spectrum hp
 obtain ⟨g,hg⟩:=Finset.card_pos.mp (show 0<(fiber P Q).card by
  rw [fiber_card v u];exact Nat.mul_pos he hf)
 exact ⟨g,fiber_mem.mp hg⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {g:F ≃ₐ[ℚ] F} {a b:F} {p e f:ℕ}
local instance fieldRes (P:Pt F):Field (Res P):=quotientField P
structure Profile (P:Pt F) (p e f:ℕ):Prop where
 ord:At (val P) (p:F) e
 power:∀ x:Res P,x^(p^f)=x
 size:P.asIdeal.absNorm=p^f
lemma room (hp:p.Prime) (h:Above P p)
  (he:0<e) (hf:0<f) (hv:Hi (val P) (p:F) e)
  (hw:∀ j:ℕ,0<j→(∀ x:Res P,x^(p^j)=x)→ f≤ j)
  {I:Type} [Fintype I] (fn:I→F ≃ₐ[ℚ] F) (hn:Fintype.card I=e*f)
  (hi:∀ g,pull g P=P→∃ i,fn i=g):
  Profile P p e f∧∀ i,pull (fn i) P=P:=by
 classical
 obtain ⟨m,n,hm,hn',v,u,t⟩:=h.spectrum hp
 have hs:fiber P P⊆Finset.univ.image fn:=by
  intro g hg
  obtain ⟨i,hi⟩:=hi g (fiber_mem.mp hg)
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
 have hl:(Finset.univ.image fn).card≤ e*f:=by
  rw [←hn];exact Finset.card_image_le
 have H:=(Finset.card_le_card hs).trans hl
 rw [fiber_card v u] at H
 have l:e≤ m:=by exact_mod_cast v.bound hv
 have r:=hw n hn' t
 have em:e=m:=le_antisymm l (le_of_mul_le_mul_right
  ((Nat.mul_le_mul_left m r).trans H) hf)
 have fn':f=n:=le_antisymm r (le_of_mul_le_mul_left
  ((Nat.mul_le_mul_right n l).trans H) he)
 subst m n
 have eq:=Finset.eq_of_subset_of_card_le hs (by rw [fiber_card v u];exact hl)
 refine ⟨⟨v,t,u⟩,fun i => fiber_mem.mp ?_⟩
 rw [eq];exact Finset.mem_image_of_mem fn (Finset.mem_univ i)
lemma at_pull {i:ℤ}:At (val (pull g P)) a i↔At (val P) (g a) i:=by
 unfold At;rw [pull_val]
lemma high_pull {i:ℤ}:Hi (val (pull g P)) a i↔Hi (val P) (g a) i:=by
 unfold Hi;rw [pull_val]
lemma close_pull {i:ℤ}:Cl (val (pull g P)) a b i↔Cl (val P) (g a) (g b) i:=by
 unfold Cl;rw [high_pull,map_sub]
lemma stable {i:ℤ} (h:pull g P=P):Hi (val P) (g a) i↔Hi (val P) a i:=by
 rw [←high_pull,h]
lemma stable_close {i:ℤ} (h:pull g P=P):
  Cl (val P) (g a) (g b) i↔Cl (val P) a b i:=by rw [←close_pull,h]
lemma stable_at {i:ℤ} (h:pull g P=P):At (val P) (g a) i↔At (val P) a i:=by
 rw [←at_pull,h]
lemma stableRed (h:pull g P=P) {n:ℕ} (hr:Red (screen P) a (n:Res P)):
  Red (screen P) (g a) (n:Res P):=by
 have hc:=(stable_close h).mpr (hr.close (Red.num _ n))
 rw [map_natCast] at hc
 have ht:Red (screen P) (g a) ((screen P).red (g a)):=⟨(stable h).mpr hr.high,rfl⟩
 exact ht.change (sub_eq_zero.mp ((ht.sub (Red.num _ n)).eq (Red.of_high _ hc)))
end
end C3D.Ar
namespace C3D.Ar
open Polynomial
noncomputable section
def cubic (A:Type) [CommRing A]:A[X]:=X^3-C 5*X^2+C 9*X-C 7
def prodPoly:ℚ[X]:=cubic ℚ*(X^2+C 3)
def root {A:Type} [CommRing A] (x:A):=x^3-5*x^2+9*x-7=0
lemma cubic_monic (A:Type) [CommRing A] [Nontrivial A]:(cubic A).Monic:=by
 unfold cubic;monicity!
lemma cubic_int {A:Type} [CommRing A] {x:A} (h:root x):IsIntegral ℤ x:=
 ⟨cubic ℤ,cubic_monic _,by simpa [cubic,root,aeval_def,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,map_ofNat] using h⟩
lemma no_rat (x:ℚ):¬root x:=by
 intro h
 obtain ⟨i,hi⟩:=UniqueFactorizationMonoid.integer_of_integral (cubic_int h)
 rw [←hi] at h
 have e:root i:=by unfold root at *;simp only [algebraMap_int_eq,Int.coe_castRingHom] at h;exact_mod_cast h
 have t:root (i:ZMod 3):=by
  unfold root at *
  simpa only [map_sub,map_pow,map_mul,map_add,map_zero,map_ofNat,algebraMap_int_eq,Int.coe_castRingHom] using
   congrArg (algebraMap ℤ (ZMod 3)) e
 exact (show ∀ x:ZMod 3,x^3-5*x^2+9*x-7≠0 by decide) i t
lemma no_rat_sq (x:ℚ):x^2≠33:=by
 intro h
 have e:IsIntegral ℤ x:=
  ⟨X^2-C 33,by monicity!,by simp [map_ofNat,h]⟩
 obtain ⟨i,hi⟩:=UniqueFactorizationMonoid.integer_of_integral e
 rw [←hi] at h
 have t:i^2=(33:ℤ):=by simp only [algebraMap_int_eq,Int.coe_castRingHom] at h;exact_mod_cast h
 have z:(i:ZMod 5)^2=33:=by
  simpa only [map_pow,map_ofNat,algebraMap_int_eq,Int.coe_castRingHom] using congrArg (algebraMap ℤ (ZMod 5)) t
 exact (show ∀ x:ZMod 5,x^2≠33 by decide) i z
variable {F:Type} [Field F] [CharZero F]
structure Triplet (a j k:F):Prop where
 sum:a+j+k=5
 middle:a*j+a*k+j*k=9
 prod:a*j*k=7
namespace Triplet
variable {a j k:F}
lemma roll (c:Triplet a j k):Triplet j k a:=
 ⟨by linear_combination c.sum,by linear_combination c.middle,by linear_combination c.prod⟩
lemma rev (c:Triplet a j k):Triplet a k j:=
 ⟨by linear_combination c.sum,by linear_combination c.middle,by linear_combination c.prod⟩
lemma first (c:Triplet a j k):root a:=by
 unfold root;linear_combination a^2*c.sum-a*c.middle+c.prod
lemma classify (c:Triplet a j k) {x:F} (h:root x):x=a∨x=j∨x=k:=by
 have he:(x-a)*((x-j)*(x-k))=0:=by
  unfold root at h;linear_combination h-x^2*c.sum+x*c.middle-c.prod
 simpa only [mul_eq_zero,sub_eq_zero] using he
lemma nz (c:Triplet a j k):a≠0:=by
 intro h;have:=c.prod;rw [h] at this;norm_num at this
end Triplet
structure Tower (a j k ρ:F):Prop extends Triplet a j k where
 sq:ρ^2= -3
 ext:∀ g h:F ≃ₐ[ℚ] F,g a=h a→ g j=h j→ g ρ=h ρ→ g=h
lemma get_triplet (h:(cubic F).Splits):∃ a j k:F,Triplet a j k:=by
 have hd:(cubic F).natDegree=3:=by unfold cubic;compute_degree!
 obtain ⟨a,ha⟩:=h.exists_eval_eq_zero (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
 simp only [cubic,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C] at ha
 let q:F[X]:=X^2+C (a-5)*X+C (a^2-5*a+9)
 have he:cubic F=(X-C a)*q:=by
  have ht:=congrArg (C:F→+* F[X]) ha
  simp only [cubic,q,map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero] at ht ⊢
  linear_combination ht
 rw [he,splits_X_sub_C_mul_iff] at h
 have hq:q.natDegree=2:=by dsimp [q];compute_degree!
 obtain ⟨j,hj⟩:=h.exists_eval_eq_zero (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
 simp only [q,eval_add,eval_mul,eval_pow,eval_X,eval_C] at hj
 exact ⟨a,j,5-a-j,⟨by ring,by linear_combination -hj,by linear_combination ha-a*hj⟩⟩
variable [IsSplittingField ℚ F prodPoly]
lemma tower_ext {a j k ρ:F} (c:Triplet a j k) (hs:ρ^2= -3):
  Tower a j k ρ:=by
 refine ⟨c,hs,?_⟩
 intro g h ha hj hp
 have hk:g k=h k:=by
  rw [show k=5-a-j by linear_combination c.sum]
  simp only [map_sub,map_ofNat,ha,hj]
 refine AlgEquiv.ext fun y =>
  (AlgHom.mem_equalizer g.toAlgHom h.toAlgHom y).mp
   ((SetLike.ext_iff.mp ?_ y).mpr Algebra.mem_top)
 rw [eq_top_iff,←IsSplittingField.adjoin_rootSet F prodPoly,Algebra.adjoin_le_iff]
 intro x hx
 change g x=h x
 have he:=(mem_rootSet.mp hx).2
 simp only [prodPoly,cubic,map_sub,map_mul,map_add,map_pow,aeval_X,aeval_C,map_ofNat] at he
 rcases mul_eq_zero.mp he with e|e
 ·rcases c.classify e with rfl|rfl|rfl
  ·exact ha
  ·exact hj
  ·exact hk
 have hz:x^2=ρ^2:=by rw [hs];linear_combination e
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with rfl|rfl
 ·exact hp
 ·change g (-ρ)=h (-ρ);rw [map_neg,map_neg,hp]
theorem tower_exists (F:Type) [Field F] [CharZero F] [IsSplittingField ℚ F prodPoly]:∃ a j k ρ:F,Tower a j k ρ:=by
 have hs:=IsSplittingField.splits F prodPoly
 have e:prodPoly.map (algebraMap ℚ F)=cubic F*(X^2+C 3):=by
  simp [prodPoly,cubic,map_ofNat]
 rw [e] at hs
 have hd:(X^2+C 3:F[X]).natDegree=2:=by compute_degree!
 have hn:(cubic F)*(X^2+C 3)≠0:=mul_ne_zero (cubic_monic F).ne_zero
  (by intro he;rw [he,natDegree_zero] at hd;contradiction)
 obtain ⟨a,j,k,t⟩:=get_triplet (hs.of_dvd hn (dvd_mul_right _ _))
 obtain ⟨ρ,hr⟩:=(hs.of_dvd hn (dvd_mul_left _ _)).exists_eval_eq_zero
  (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
 simp only [eval_add,eval_pow,eval_X,eval_C] at hr
 exact ⟨a,j,k,ρ,tower_ext t (by linear_combination hr)⟩
lemma realize (E:Type) [Field E] [CharZero E] (s:Algebra ℚ E)
  (h:@IsSplittingField ℚ E _ _ s prodPoly):
  ∃ (_:NumberField E) (_:IsGalois ℚ E) (a j k ρ:E),Tower a j k ρ:=by
 have eq:s=(DivisionRing.toRatAlgebra:Algebra ℚ E):=Subsingleton.elim _ _
 subst s
 haveI:Normal ℚ E:=Normal.of_isSplittingField prodPoly
 haveI:FiniteDimensional ℚ E:=IsSplittingField.finiteDimensional E prodPoly
 exact ⟨⟨⟩,⟨⟩,tower_exists E⟩
theorem a_field:∃ (E:Type) (_:Field E) (_:NumberField E) (_:IsGalois ℚ E) (a j k ρ:E),Tower a j k ρ:=
 ⟨prodPoly.SplittingField,inferInstance,realize _ _ (IsSplittingField.splittingField prodPoly)⟩
end
end C3D.Ar
namespace C3D.Ar
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharZero F] {a j k ρ:F}
def orient (a j k:F):=(a-j)*(a-k)*(j-k)/2
lemma Triplet.disc (e:Triplet a j k):orient a j k^2= -11:=by
 have h₁:(a-j)*(a-k)=3*a^2-10*a+9:=by linear_combination e.middle - 2*a*e.sum
 have h₂:(j-k)^2=(5-a)^2-4*(9-a*(5-a)):=by
  linear_combination (j+k+5-a+4*a)*e.sum - 4*e.middle
 have h₃:=e.first
 unfold root at h₃
 unfold orient
 rw [h₁,div_pow,mul_pow,h₂]
 linear_combination (-27*a^3+135*a^2-243*a+121)*h₃/4
lemma Triplet.distinct (e:Triplet a j k):a≠j:=by
 intro h
 have hd:=e.disc
 rw [h] at hd;norm_num [orient] at hd
lemma Triplet.image (e:Triplet a j k) (g:F ≃ₐ[ℚ] F):Triplet (g a) (g j) (g k):=
 ⟨by simpa [map_ofNat] using congrArg g e.sum,
  by simpa [map_ofNat] using congrArg g e.middle,by simpa [map_ofNat] using congrArg g e.prod⟩
lemma Triplet.perm (e:Triplet a j k) (g:F ≃ₐ[ℚ] F):
  (g a=a∧g j=j∧g k=k)∨(g a=j∧g j=k∧g k=a)∨(g a=k∧g j=a∧g k=j)∨
  (g a=a∧g j=k∧g k=j)∨(g a=j∧g j=a∧g k=k)∨(g a=k∧g j=j∧g k=a):=by
 have h:=e.image g
 have h₁:=e.classify h.first
 have h₂:=e.classify h.roll.first
 have h₃:=e.classify h.roll.roll.first
 have h₄:=h.distinct
 have h₅:=h.rev.distinct
 have h₆:=h.roll.distinct
 grind
lemma Tower.roll (e:Tower a j k ρ):Tower j k a ρ:=by
 refine ⟨e.toTriplet.roll,e.sq,fun g h x y z => e.ext g h ?_ x z⟩
 rw [show a=5-j-k by linear_combination e.sum]
 simp only [map_sub,map_ofNat,x,y]
lemma image_o (g:F ≃ₐ[ℚ] F):
  g (orient a j k)=orient (g a) (g j) (g k):=by simp [orient,map_ofNat]
lemma image_sq (g:F ≃ₐ[ℚ] F) {x:F} {n:ℕ} (e:x^2= -(n:F)):
  g x=x∨g x= -x:=sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,e,map_neg,map_natCast])
lemma Triplet.even (e:Triplet a j k) (g:F ≃ₐ[ℚ] F)
  (he:g (orient a j k)=orient a j k):
  (g a=a∧g j=j∧g k=k)∨(g a=j∧g j=k∧g k=a)∨(g a=k∧g j=a∧g k=j):=by
 have hn:orient a j k≠0:=by intro h;have hh:=e.disc;rw [h] at hh;norm_num at hh
 rw [image_o] at he
 rcases e.perm g with h|h|h|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr h)
 all_goals exfalso;apply hn;rw [x,y,z] at he;unfold orient at *;linear_combination -he/2
lemma Triplet.odd (e:Triplet a j k) (g:F ≃ₐ[ℚ] F)
  (he:g (orient a j k)= -orient a j k):
  (g a=a∧g j=k∧g k=j)∨(g a=j∧g j=a∧g k=k)∨(g a=k∧g j=j∧g k=a):=by
 have hn:orient a j k≠0:=by intro h;have hh:=e.disc;rw [h] at hh;norm_num at hh
 rw [image_o] at he
 rcases e.perm g with h|h|h|h|h|h
 rotate_left 3
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr h)
 all_goals obtain ⟨x,y,z⟩:=h;exfalso;apply hn;rw [x,y,z] at he;unfold orient at *;linear_combination he/2
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F] {a j k ρ:F}
lemma move (x:F) (h:∀ q:ℚ,algebraMap ℚ F q≠x):∃ g:(F ≃ₐ[ℚ] F),g x≠x:=by
 by_contra! hg
 obtain ⟨q,hq⟩:=(IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) x).2 hg
 exact h q hq
lemma flip (x:F) (n:ℕ) (hn:0<n) (h:x^2= -(n:F)):
  ∃ g:(F ≃ₐ[ℚ] F),g x= -x:=by
 obtain ⟨g,hg⟩:=move x (by
  intro q e
  have hv:q^2= -(n:ℚ):=(algebraMap ℚ F).injective (by rw [map_pow,e,h,map_neg,map_natCast])
  have:(0:ℚ)<n:=by positivity
  nlinarith [sq_nonneg q])
 exact ⟨g,(image_sq g h).resolve_left hg⟩
lemma Tower.findT (e:Tower a j k ρ):
  ∃ t:(F ≃ₐ[ℚ] F),t a=a∧t j=j∧t k=k∧t ρ= -ρ:=by
 let d:=orient a j k
 have hd:d^2= -11:=e.toTriplet.disc
 have h₁:∃ g:(F ≃ₐ[ℚ] F),g d=d∧g ρ= -ρ:=by
  obtain ⟨m,hm⟩:=move (d*ρ) (by
   intro q hq
   exact no_rat_sq q ((algebraMap ℚ F).injective (by
    rw [map_pow,hq,mul_pow,hd,e.sq,map_ofNat];norm_num)))
  rw [map_mul] at hm
  obtain ⟨u,hu⟩:=flip ρ 3 (by decide) (by simpa using e.sq)
  rcases image_sq u (n:=11) (by simpa using hd:d^2= -↑(11:ℕ)) with h|h
  ·exact ⟨u,h,hu⟩
  rcases image_sq m (n:=11) (by simpa using hd:d^2= -↑(11:ℕ)) with x|x <;>
   rcases image_sq m (n:=3) (by simpa using e.sq:ρ^2= -↑(3:ℕ)) with y|y
  ·exact (hm (by rw [x,y])).elim
  ·exact ⟨m,x,y⟩
  ·exact ⟨m.trans u,by simp [x,h],by simp [y,hu]⟩
  ·exact (hm (by rw [x,y,neg_mul_neg])).elim
 obtain ⟨g,hg,hr⟩:=h₁
 refine ⟨(g.trans g).trans g,?_⟩
 rcases e.toTriplet.even g hg with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;>
  simp only [AlgEquiv.trans_apply,map_neg,neg_neg,hr,x,y,z,and_self]
structure System (a j k ρ:F) (s t c:(F ≃ₐ[ℚ] F)):Prop extends Tower a j k ρ where
 sa:s a=a
 sj:s j=k
 sk:s k=j
 sr:s ρ=ρ
 ta:t a=a
 tj:t j=j
 tk:t k=k
 tr:t ρ= -ρ
 ca:c a=j
 cj:c j=k
 ck:c k=a
 cr:c ρ=ρ
lemma Tower.complete (e:Tower a j k ρ) (s t:(F ≃ₐ[ℚ] F))
  (sa:s a=a) (sj:s j=k) (sk:s k=j) (sr:s ρ=ρ)
  (ta:t a=a) (tj:t j=j) (tk:t k=k) (tr:t ρ= -ρ):
  ∃ c:(F ≃ₐ[ℚ] F),System a j k ρ s t c:=by
 obtain ⟨m,hm⟩:=move a (by
  intro q hq
  exact no_rat q ((algebraMap ℚ F).injective (by
   simp only [map_sub,map_pow,map_add,map_mul,map_ofNat,hq,map_zero];exact e.first)))
 have:∃ g:(F ≃ₐ[ℚ] F),g a=j∧g ρ=ρ:=by
  have h:∃ f:(F ≃ₐ[ℚ] F),f a=j:=by
   rcases (e.classify (e.image m).first).resolve_left hm with he|he
   ·exact ⟨m,he⟩
   ·exact ⟨m.trans s,by simp [he,sk]⟩
  obtain ⟨f,hf⟩:=h
  rcases image_sq f (n:=3) (by simpa using e.sq:ρ^2= -↑(3:ℕ)) with h|h
  ·exact ⟨f,hf,h⟩
  ·exact ⟨f.trans t,by simp [hf,tj],by simp [h,tr]⟩
 obtain ⟨g,ga,gr⟩:=this
 have ha:=e.distinct
 have hk:=e.roll.distinct
 rcases e.perm g with h|h|h|h|h|h
 ·exact (ha (h.1.symm.trans ga)).elim
 ·exact ⟨g,e,sa,sj,sk,sr,ta,tj,tk,tr,ga,h.2.1,h.2.2,gr⟩
 ·exact (hk (ga.symm.trans h.1)).elim
 ·exact (ha (h.1.symm.trans ga)).elim
 ·exact ⟨s.trans g,e,sa,sj,sk,sr,ta,tj,tk,tr,by simp [sa,ga],by simp [sj,h.2.2],
   by simp [sk,h.2.1],by simp [sr,gr]⟩
 ·exact (hk (ga.symm.trans h.1)).elim
theorem system_exists (e:Tower a j k ρ):
  ∃ (x y z:F) (s t c:(F ≃ₐ[ℚ] F)),System x y z ρ s t c:=by
 obtain ⟨t,ta,tj,tk,tr⟩:=e.findT
 obtain ⟨g,hg⟩:=flip (orient a j k) 11 (by decide) (by simpa using e.disc)
 have:∃ s:(F ≃ₐ[ℚ] F),s (orient a j k)= -orient a j k∧s ρ=ρ:=by
  rcases image_sq g (n:=3) (by simpa using e.sq:ρ^2= -↑(3:ℕ)) with h|h
  ·exact ⟨g,hg,h⟩
  ·exact ⟨g.trans t,by simp only [AlgEquiv.trans_apply,hg,map_neg,image_o t,ta,tj,tk],
    by simp [h,tr]⟩
 obtain ⟨s,hs,sr⟩:=this
 rcases e.odd s hs with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
 ·exact ⟨a,j,k,s,t,e.complete s t x y z sr ta tj tk tr⟩
 ·exact ⟨k,a,j,s,t,e.roll.roll.complete s t z x y sr tk ta tj tr⟩
 ·exact ⟨j,k,a,s,t,e.roll.complete s t y z x sr tj tk ta tr⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
abbrev Six:=Fin 3 ⊕ Fin 3
abbrev Twelve:=Six ⊕ Six
variable {F:Type} [Field F] [NumberField F] {a j k ρ:F}
variable {s t c:F ≃ₐ[ℚ] F}
def spin (c:(F ≃ₐ[ℚ] F)):Fin 3→(F ≃ₐ[ℚ] F):=![AlgEquiv.refl,c,c.trans c]
def twice {I:Type} (s:(F ≃ₐ[ℚ] F)) (f:I→(F ≃ₐ[ℚ] F)):I ⊕ I→(F ≃ₐ[ℚ] F):=
 Sum.elim f fun i => s.trans (f i)
def table (s t c:(F ≃ₐ[ℚ] F)):=twice t (twice s (spin c))
lemma twice_inj {I:Type} {f:I→(F ≃ₐ[ℚ] F)} (hf:Function.Injective f)
  {x:F} (hx:∀ i,f i x=x) (hs:s x≠x):Function.Injective (twice s f):=by
 have h:∀ i j,s.trans (f i)≠f j:=by
  intro i j he
  apply hs
  apply (f i).injective
  change s.trans (f i) x=f i x
  rw [he,hx,hx]
 intro i j he
 cases i <;> cases j
 ·exact congrArg Sum.inl (hf he)
 ·exact (h _ _ he.symm).elim
 ·exact (h _ _ he).elim
 ·refine congrArg Sum.inr (hf (AlgEquiv.ext fun y => ?_))
  obtain ⟨z,rfl⟩:=s.surjective y
  exact DFunLike.congr_fun he z
lemma System.orbit (e:System a j k ρ s t c):
  ∀ i,spin c i (orient a j k)=orient a j k:=by
 intro i;fin_cases i
 ·rfl
 ·change c _=_
  rw [image_o,e.ca,e.cj,e.ck];unfold orient;ring
 ·change c (c _)=_
  rw [image_o,image_o,e.ca,e.cj,e.ck,e.ca];unfold orient;ring
lemma System.injective (e:System a j k ρ s t c):Function.Injective (table s t c):=by
 have h:Function.Injective (spin c):=by
  intro i l he
  have m:=DFunLike.congr_fun he a
  have ha:=e.distinct
  have hj:=e.roll.distinct
  have hk:=e.roll.roll.distinct
  fin_cases i <;> fin_cases l <;> first | rfl | (simp [spin,e.ca,e.cj] at m;grind)
 have hn:s (orient a j k)≠orient a j k:=by
  have h₁:s (orient a j k)= -orient a j k:=by
   rw [image_o,e.sa,e.sj,e.sk];unfold orient;ring
  intro he
  have h₂:orient a j k=0:=by linear_combination (h₁-he)/2
  have hv:=e.disc;rw [h₂] at hv;norm_num at hv
 refine twice_inj (twice_inj h e.orbit hn) (x:=ρ) ?_ ?_
 ·have hr:∀ i,spin c i ρ=ρ:=by
   intro i;fin_cases i <;> simp [spin,e.cr]
  rintro (i|i)
  ·exact hr i
  ·change spin c i (s ρ)=ρ
   rw [e.sr,hr]
 ·intro ht
  have hz:ρ=0:=by linear_combination (e.tr-ht)/2
  have hv:=e.sq;rw [hz] at hv;norm_num at hv
lemma System.surjective (e:System a j k ρ s t c):Function.Surjective (table s t c):=by
 have h:∀ g:(F ≃ₐ[ℚ] F),g ρ=ρ→∃ i,twice s (spin c) i=g:=by
  intro g hg
  rcases e.perm g with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  ·exact ⟨.inl 0,e.ext _ _ x.symm y.symm hg.symm⟩
  ·exact ⟨.inl 1,e.ext _ _ (e.ca.trans x.symm) (e.cj.trans y.symm) (e.cr.trans hg.symm)⟩
  ·refine ⟨.inl 2,e.ext (c.trans c) _ ?_ ?_ ?_⟩
   all_goals simp [x,y,hg,e.ca,e.cj,e.ck,e.cr]
  ·exact ⟨.inr 0,e.ext _ _ (e.sa.trans x.symm) (e.sj.trans y.symm) (e.sr.trans hg.symm)⟩
  ·refine ⟨.inr 1,e.ext (s.trans c) _ ?_ ?_ ?_⟩
   all_goals simp [x,y,hg,e.sa,e.sj,e.sr,e.ca,e.cj,e.ck,e.cr]
  ·refine ⟨.inr 2,e.ext (s.trans (c.trans c)) _ ?_ ?_ ?_⟩
   all_goals simp [x,y,hg,e.sa,e.sj,e.sr,e.ca,e.cj,e.ck,e.cr]
 intro g
 rcases image_sq g (n:=3) (by simpa using e.sq:ρ^2= -↑(3:ℕ)) with hg|hg
 ·obtain ⟨i,hi⟩:=h g hg
  exact ⟨.inl i,hi⟩
 ·obtain ⟨i,hi⟩:=h (t.trans g) (by simp [e.tr,hg])
  refine ⟨.inr i,?_⟩
  change t.trans (twice s (spin c) i)=g
  rw [hi]
  apply e.ext <;> simp [e.ta,e.tj,e.tr]
def System.labels (e:System a j k ρ s t c):Twelve ≃ (F ≃ₐ[ℚ] F):=
 Equiv.ofBijective (table s t c) ⟨e.injective,e.surjective⟩
lemma System.degree [IsGalois ℚ F] (e:System a j k ρ s t c):Module.finrank ℚ F=12:=by
 rw [←IsGalois.card_aut_eq_finrank,←Nat.card_congr e.labels,Nat.card_eq_fintype_card]
 simp [Twelve,Six]
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Matrix NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
variable {I:Type} [DecidableEq I] [Fintype I]
def expansion (f:I→F ≃ₐ[ℚ] F) (b:I→F):Matrix I I F:=Matrix.of fun i l => f l (b i)
def enlarge (u:F) (b:I→F):I ⊕ I→F:=Sum.elim b (fun i => b i*u)
lemma block (f:I→F ≃ₐ[ℚ] F) (b:I→F) (u:F) (s:F ≃ₐ[ℚ] F)
  (h:∀ i,s (b i)=b i):
  (expansion (twice s f) (enlarge u b)).det =
   (expansion f b).det^2*∏ i,f i (s u-u):=by
 let A:=expansion f b
 let D:=diagonal fun i => f i (s u-u)
 let C:=A*diagonal fun i => f i u
 have he:expansion (twice s f) (enlarge u b)=fromBlocks A A C (C+A*D):=by
  ext i l
  cases i <;> cases l <;>
   simp [A,C,D,expansion,enlarge,twice,h,Matrix.mul_diagonal,map_sub] <;> ring
 have hm:fromBlocks A A C (C+A*D) =
   fromBlocks A 0 C (A*D)*fromBlocks (1:Matrix I I F) 1 0 1:=by
  simp [fromBlocks_multiply]
 rw [he,hm,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_mul]
 dsimp [A,D]
 rw [det_diagonal];ring
lemma disc_dvd [IsGalois ℚ F] (e:System a j k ρ s t c) (b:Twelve→F)
  (hb:∀ i,IsIntegral ℤ (b i)) {n:ℤ} (hn:(expansion (table s t c) b).det^2=(n:F)):
  NumberField.discr F∣n:=by
 let B:Twelve→𝓞 F:=fun i => ⟨b i,hb i⟩
 let U:=expansion (table s t c) b
 have ht:(Algebra.traceMatrix ℤ B).map (algebraMap ℤ F)=U*Uᵀ:=by
  ext i l
  simp only [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,
   Matrix.mul_apply,Matrix.transpose_apply]
  rw [IsScalarTower.algebraMap_apply ℤ ℚ F]
  change algebraMap ℚ F (↑(Algebra.trace ℤ _ (B i*B l)):ℚ)=_
  rw [Algebra.coe_trace_int,trace_eq_sum_automorphisms,←Equiv.sum_comp e.labels]
  apply Finset.sum_congr rfl
  intro m _
  change table s t c m (b i*b l)=table s t c m (b i)*table s t c m (b l)
  rw [map_mul]
 have hd:Algebra.discr ℤ B=n:=by
  apply FaithfulSMul.algebraMap_injective ℤ F
  rw [Algebra.discr_def,RingHom.map_det,RingHom.mapMatrix_apply,ht,det_mul,det_transpose,←sq]
  exact hn
 let d:=RingOfIntegers.basis F
 let p:=Fintype.equivOfCardEq (α:=Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (β:=Twelve)
  (by rw [←Module.finrank_eq_card_basis d,RingOfIntegers.rank,e.degree];simp [Twelve,Six])
 let v:=d.reindex p
 let M:Matrix Twelve Twelve ℤ:=Matrix.of fun i l => v.repr (B i) l
 have hv:B=M.map (algebraMap ℤ (𝓞 F)) *ᵥ (v:Twelve→𝓞 F):=by
  funext i
  simpa only [M,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,Algebra.smul_def] using
   (v.sum_repr (B i)).symm
 rw [←hd,hv,Algebra.discr_of_matrix_mulVec,NumberField.discr_eq_discr]
 exact dvd_mul_left _ _
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Polynomial Matrix NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
def theta (a j:F):=(j-1)/(a-1)
def zeta (ρ:F):=(ρ-1)/2
lemma Triplet.shifted (e:Triplet a j k):(a-1)*(j-1)*(k-1)=2:=by
 linear_combination e.prod-e.middle+e.sum
lemma Triplet.n1 (e:Triplet a j k):a-1≠0:=by
 intro h;have he:=e.shifted;rw [h] at he;norm_num at he
lemma Triplet.second (e:Triplet a j k):j^2+(a-5)*j+a^2-5*a+9=0:=by
 linear_combination (a+j)*e.sum-e.middle
lemma Triplet.theta_sq (e:Triplet a j k):theta a j ^2-(a-2)^2*theta a j+(a-2)=0:=by
 unfold theta
 have h:=e.n1
 field_simp
 have hf:=e.first;unfold root at hf
 linear_combination e.second+(2-j)*hf
lemma Triplet.theta_int (e:Triplet a j k):IsIntegral ℤ (theta a j):=by
 let x:𝓞 F:=⟨a,cubic_int e.first⟩
 apply isIntegral_trans (A:=𝓞 F)
 refine ⟨X^2-C ((x-2)^2)*X+C (x-2),by monicity!,?_⟩
 simpa only [eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,eval₂_ofNat,map_sub,map_pow,map_ofNat,
  show algebraMap (𝓞 F) F x=a from rfl] using e.theta_sq
lemma zeta_sq (e:ρ^2= -3):zeta ρ ^2+zeta ρ+1=0:=by
 unfold zeta;linear_combination e/4
lemma zeta_int (e:ρ^2= -3):IsIntegral ℤ (zeta ρ):=
 ⟨X^2+X+1,by monicity!,by simpa using zeta_sq e⟩
def tri (a:F):Fin 3→F:=![1,a,a^2]
def hex (a j:F):=enlarge (theta a j) (tri a)
def lattice (a j ρ:F):=enlarge (zeta ρ) (hex a j)
lemma lattice_int (e:Tower a j k ρ):∀ i,IsIntegral ℤ (lattice a j ρ i):=by
 have h:∀ i,IsIntegral ℤ (tri a i):=by
  intro i;fin_cases i
  ·exact isIntegral_one
  ·exact cubic_int e.first
  ·exact (cubic_int e.first).pow 2
 have g:∀ i,IsIntegral ℤ (hex a j i):=by
  rintro (i|i)
  ·exact h i
  ·exact (h i).mul e.theta_int
 rintro (i|i)
 ·exact g i
 ·exact (g i).mul (zeta_int e.sq)
lemma System.initial_det (e:System a j k ρ s t c):
  (expansion (spin c) (tri a)).det=-2*orient a j k:=by
 rw [det_fin_three]
 simp [spin,tri,expansion,e.ca,e.cj,orient]
 <;> ring
lemma System.second_det (e:System a j k ρ s t c):
  (expansion (twice s (spin c)) (hex a j)).det^2= -21296:=by
 have hs:∀ i,s (tri a i)=tri a i:=by intro i;fin_cases i <;> simp [tri,e.sa]
 have hd:(∏ i,spin c i (s (theta a j)-theta a j))=orient a j k:=by
  rw [Fin.prod_univ_three]
  simp [spin,theta,e.sa,e.sj,e.ca,e.cj,e.ck]
  have h₁:=e.n1;have h₂:=e.roll.n1;have h₃:=e.roll.roll.n1
  field_simp
  unfold orient
  linear_combination -(a-j)*(a-k)*(j-k)*e.shifted/2
 unfold hex
 rw [block _ _ _ _ hs,hd,e.initial_det,mul_pow,mul_pow,e.disc]
 norm_num
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Matrix NumberField NumberField.InfinitePlace Module
open scoped NumberField Real
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
lemma System.discriminant (e:System a j k ρ s t c):NumberField.discr F∣330615800064:=by
 apply disc_dvd e (lattice a j ρ) (lattice_int e.toTower)
 have ht:∀ i,t (hex a j i)=hex a j i:=by
  have hv:∀ i,t (tri a i)=tri a i:=by intro i;fin_cases i <;> simp [tri,e.ta]
  rintro (i|i)
  ·exact hv i
  ·simp [hex,enlarge,theta,hv,e.ta,e.tj]
 have hr:∀ i,twice s (spin c) i (t (zeta ρ)-zeta ρ)= -ρ:=by
  have h:t (zeta ρ)-zeta ρ= -ρ:=by simp [zeta,e.tr,map_ofNat];ring
  have g:∀ i,spin c i ρ=ρ:=by intro i;fin_cases i <;> simp [spin,e.cr]
  rintro (i|i) <;> simp [h,twice,g,e.sr]
 unfold lattice table
 rw [block _ _ _ _ ht,e.second_det]
 simp only [hr,Finset.prod_const,Finset.card_univ]
 rw [show Fintype.card Six=6 by simp [Six],show (-ρ)^6=(ρ^2)^3 by ring,e.sq]
 norm_num
lemma System.infinite (e:System a j k ρ s t c):nrRealPlaces F=0∧nrComplexPlaces F=6:=by
 have hr:nrRealPlaces F=0:=by
  classical
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w,h⟩ => ?_⟩
  let f:=embedding_of_isReal h
  have he:f ρ ^2= -3:=by simpa [map_ofNat] using congrArg f e.sq
  nlinarith [sq_nonneg (f ρ)]
 have:=card_add_two_mul_card_eq_rank F
 rw [hr,e.degree] at this
 exact ⟨hr,by omega⟩
lemma System.bound (e:System a j k ρ s t c):
  ⌊(4/π)^nrComplexPlaces F*((Nat.factorial (finrank ℚ F):ℝ) /
    (finrank ℚ F:ℝ)^(finrank ℚ F)*√|NumberField.discr F|)⌋₊ < 132:=by
 have hn:(NumberField.discr F).natAbs≤330615800064:=
  Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr e.discriminant)
 have hs:√|(NumberField.discr F:ℝ)|≤574992:=by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num,?_⟩
  rw [←Int.cast_abs,←Int.natCast_natAbs]
  rw [show (574992:ℝ)^2=330615800064 by norm_num]
  exact_mod_cast hn
 rw [e.infinite.2,e.degree,Nat.floor_lt (by positivity)]
 calc
  _≤(4/(3.1415:ℝ))^6*((Nat.factorial 12:ℝ)/(12:ℝ)^12*574992):=by
   push_cast
   gcongr
   exact Real.pi_gt_d4.le
  _ < _:=by norm_num [Nat.factorial]
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
lemma prod_twice {I:Type} [Fintype I] (x:F) (s:F ≃ₐ[ℚ] F) (f:I→F ≃ₐ[ℚ] F):
  (∏ i,twice s f i x)=∏ i,f i (x*s x):=by
 simp only [Fintype.prod_sum_type,twice,Sum.elim_inl,Sum.elim_inr,
  AlgEquiv.trans_apply,map_mul,Finset.prod_mul_distrib]
def norm3 {A:Type} [CommRing A] (u v w:A):=
 25*u^2*w+45*u*v*w+35*(-2*u*w^2+v^2*w)+5*u^2*v+81*u*w^2+
  63*v*w^2+9*(-2*u^2*w+u*v^2)+49*w^3+7*(-3*u*v*w+v^3)+u^3
lemma Triplet.nprod (e:Triplet a j k) (u v w:F):
  (u+v*a+w*a^2)*(u+v*j+w*j^2)*(u+v*k+w*k^2)=norm3 u v w:=by
 calc
  _=(a+j+k)^2*u^2*w+(a+j+k)*(a*j+a*k+j*k)*u*v*w+
    (a+j+k)*(a*j*k)*(-2*u*w^2+v^2*w)+(a+j+k)*u^2*v+(a*j+a*k+j*k)^2*u*w^2+
    (a*j+a*k+j*k)*(a*j*k)*v*w^2+(a*j+a*k+j*k)*(-2*u^2*w+u*v^2)+
    (a*j*k)^2*w^3+(a*j*k)*(-3*u*v*w+v^3)+u^3:=by ring
  _=_:=by rw [e.sum,e.middle,e.prod];unfold norm3;ring
lemma System.product (e:System a j k ρ s t c) (x:𝓞 F) (u v w:ℤ) (y:F)
  (ht:(x:F)*t x=y) (hs:y*s y=u+v*a+w*a^2):
  Algebra.norm ℤ x=norm3 u v w:=by
 apply Int.cast_injective (α:=ℚ)
 rw [Algebra.coe_norm_int]
 apply (algebraMap ℚ F).injective
 rw [Algebra.norm_eq_prod_automorphisms,←Equiv.prod_comp e.labels]
 change (∏ i,twice t (twice s (spin c)) i (x:F))=_
 rw [prod_twice,ht,prod_twice,hs,Fin.prod_univ_three]
 simp [spin,e.ca,e.cj,e.nprod,map_ofNat]
 <;> simp [norm3,map_ofNat]
lemma System.neg_zeta (e:System a j k ρ s t c):t (zeta ρ)= -1-zeta ρ:=by
 simp [zeta,e.tr,map_ofNat];ring
lemma System.other_theta (e:System a j k ρ s t c):s (theta a j)=(a-2)^2-theta a j:=by
 simp [theta,e.sa,e.sj]
 have h:=e.n1
 field_simp
 have ha:=e.first;unfold root at ha
 linear_combination e.sum-ha
lemma System.nt (e:System a j k ρ s t c) {x y:F} (hx:t x=x) (hy:t y=y):
  (x+y*zeta ρ)*t (x+y*zeta ρ)=x^2-x*y+y^2:=by
 rw [map_add,map_mul,e.neg_zeta,hx,hy]
 linear_combination -y^2*zeta_sq e.sq
lemma System.ns (e:System a j k ρ s t c) {x y:F} (hx:s x=x) (hy:s y=y):
  (x+y*theta a j)*s (x+y*theta a j)=x^2+x*y*(a-2)^2+y^2*(a-2):=by
 rw [map_add,map_mul,e.other_theta,hx,hy]
 linear_combination -y^2*e.theta_sq
def HasNorm (F:Type) [Field F] [NumberField F] (n:ℕ):=
 ∃ x:𝓞 F,Algebra.norm ℤ x=(n:ℤ)
set_option maxHeartbeats 800000 in
lemma System.norm4 (e:System a j k ρ s t c):HasNorm F 4:=by
 let mk:∀ {A:Type} [CommRing A],A→A→A→A:=fun {_} _ a T Z => ((1 - a)+(-1)*T)+((-1)+(a - 2)*T)*Z
 have hm {A B:Type} [CommRing A] [CommRing B] (f:A→+* B) (a T Z:A):
   f (mk a T Z)=mk (f a) (f T) (f Z):=by simp [mk,map_ofNat]
 let x:𝓞 F:=mk ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 refine ⟨x,?_⟩
 have hx:(x:F)=((1 - a)+(-1)*(theta a j))+((-1)+(a - 2)*(theta a j))*(zeta ρ):=by
  exact hm (algebraMap (𝓞 F) F) ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 have ht:t (theta a j)=theta a j:=by simp [theta,e.ta,e.tj]
 have ha:=e.first;unfold root at ha
 have hq:=e.theta_sq
 refine (e.product x (3) (-2) (1) ((a^2 - 3*a+2)+(a^2 - 2*a+1)*theta a j) ?_ ?_).trans (by decide)
 ·rw [hx,e.nt (by simp [map_ofNat,e.ta,ht]) (by simp [map_ofNat,e.ta,ht])]
  linear_combination (a^2 - 3*a+3)*hq+(a*(theta a j) - 2*(theta a j) - 1)*ha
 ·rw [e.ns (by simp [map_ofNat,e.sa]) (by simp [map_ofNat,e.sa])]
  push_cast
  linear_combination (a^3 - 3*a^2+4*a - 1)*ha
set_option maxHeartbeats 800000 in
lemma System.norm27 (e:System a j k ρ s t c):HasNorm F 27:=by
 let mk:∀ {A:Type} [CommRing A],A→A→A→A:=fun {_} _ a T Z => ((-a^2+4*a - 4)+(-a^2+2*a)*T)+((a - 3)+(-a^2+3*a - 2)*T)*Z
 have hm {A B:Type} [CommRing A] [CommRing B] (f:A→+* B) (a T Z:A):
   f (mk a T Z)=mk (f a) (f T) (f Z):=by simp [mk,map_ofNat]
 let x:𝓞 F:=mk ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 refine ⟨x,?_⟩
 have hx:(x:F)=((-a^2+4*a - 4)+(-a^2+2*a)*(theta a j))+((a - 3)+(-a^2+3*a - 2)*(theta a j))*(zeta ρ):=by
  exact hm (algebraMap (𝓞 F) F) ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 have ht:t (theta a j)=theta a j:=by simp [theta,e.ta,e.tj]
 have ha:=e.first;unfold root at ha
 have hq:=e.theta_sq
 refine (e.product x (12) (-12) (3) ((7 - 3*a)+(2*a^2 - 7*a+6)*theta a j) ?_ ?_).trans (by decide)
 ·rw [hx,e.nt (by simp [map_ofNat,e.ta,ht]) (by simp [map_ofNat,e.ta,ht])]
  linear_combination (a^4 - 5*a^3+9*a^2 - 8*a+4)*hq+(a^3*(theta a j) - 4*a^2*(theta a j) - a^2+5*a*(theta a j)+3*a - 2*(theta a j) - 2)*ha
 ·rw [e.ns (by simp [map_ofNat,e.sa]) (by simp [map_ofNat,e.sa])]
  push_cast
  linear_combination (-2*a^2+13*a - 19)*ha
set_option maxHeartbeats 800000 in
lemma System.norm49 (e:System a j k ρ s t c):HasNorm F 49:=by
 let mk:∀ {A:Type} [CommRing A],A→A→A→A:=fun {_} _ a T Z => ((a - 2)+(-a^2+3*a - 2)*T)+((-1)+(0)*T)*Z
 have hm {A B:Type} [CommRing A] [CommRing B] (f:A→+* B) (a T Z:A):
   f (mk a T Z)=mk (f a) (f T) (f Z):=by simp [mk,map_ofNat]
 let x:𝓞 F:=mk ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 refine ⟨x,?_⟩
 have hx:(x:F)=((a - 2)+(-a^2+3*a - 2)*(theta a j))+((-1)+(0)*(theta a j))*(zeta ρ):=by
  exact hm (algebraMap (𝓞 F) F) ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 have ht:t (theta a j)=theta a j:=by simp [theta,e.ta,e.tj]
 have ha:=e.first;unfold root at ha
 have hq:=e.theta_sq
 refine (e.product x (9) (-5) (1) ((4 - a)+(1 - a)*theta a j) ?_ ?_).trans (by decide)
 ·rw [hx,e.nt (by simp [map_ofNat,e.ta,ht]) (by simp [map_ofNat,e.ta,ht])]
  linear_combination (a^4 - 6*a^3+13*a^2 - 12*a+4)*hq+(a^3*(theta a j) - 5*a^2*(theta a j) - a^2+7*a*(theta a j)+3*a - 3*(theta a j) - 1)*ha
 ·rw [e.ns (by simp [map_ofNat,e.sa]) (by simp [map_ofNat,e.sa])]
  push_cast
  linear_combination (a - 3)*ha
set_option maxHeartbeats 800000 in
lemma System.norm121 (e:System a j k ρ s t c):HasNorm F 121:=by
 let mk:∀ {A:Type} [CommRing A],A→A→A→A:=fun {_} _ a T Z => ((-a^2+4*a - 4)+(2)*T)+((0)+(0)*T)*Z
 have hm {A B:Type} [CommRing A] [CommRing B] (f:A→+* B) (a T Z:A):
   f (mk a T Z)=mk (f a) (f T) (f Z):=by simp [mk,map_ofNat]
 let x:𝓞 F:=mk ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 refine ⟨x,?_⟩
 have hx:(x:F)=((-a^2+4*a - 4)+(2)*(theta a j))+((0)+(0)*(theta a j))*(zeta ρ):=by
  exact hm (algebraMap (𝓞 F) F) ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 have ht:t (theta a j)=theta a j:=by simp [theta,e.ta,e.tj]
 have ha:=e.first;unfold root at ha
 have hq:=e.theta_sq
 refine (e.product x (9) (-12) (4) ((3 - 2*a)+(0)*theta a j) ?_ ?_).trans (by decide)
 ·rw [hx,e.nt (by simp [map_ofNat,e.ta,ht]) (by simp [map_ofNat,e.ta,ht])]
  linear_combination (4)*hq+(a - 3)*ha
 ·rw [e.ns (by simp [map_ofNat,e.sa]) (by simp [map_ofNat,e.sa])]
  push_cast
  linear_combination (0)*ha
set_option maxHeartbeats 800000 in
lemma System.norm103 (e:System a j k ρ s t c):HasNorm F 103:=by
 let mk:∀ {A:Type} [CommRing A],A→A→A→A:=fun {_} _ a T Z => ((a - 2)+(-a^2+4*a - 4)*T)+((-a^2+4*a - 5)+(-a^2+3*a - 2)*T)*Z
 have hm {A B:Type} [CommRing A] [CommRing B] (f:A→+* B) (a T Z:A):
   f (mk a T Z)=mk (f a) (f T) (f Z):=by simp [mk,map_ofNat]
 let x:𝓞 F:=mk ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 refine ⟨x,?_⟩
 have hx:(x:F)=((a - 2)+(-a^2+4*a - 4)*(theta a j))+((-a^2+4*a - 5)+(-a^2+3*a - 2)*(theta a j))*(zeta ρ):=by
  exact hm (algebraMap (𝓞 F) F) ⟨a,cubic_int e.first⟩ ⟨theta a j,e.theta_int⟩ ⟨zeta ρ,zeta_int e.sq⟩
 have ht:t (theta a j)=theta a j:=by simp [theta,e.ta,e.tj]
 have ha:=e.first;unfold root at ha
 have hq:=e.theta_sq
 refine (e.product x (13) (-9) (3) ((a^2 - 2*a+1)+(2*a - 3)*theta a j) ?_ ?_).trans (by decide)
 ·rw [hx,e.nt (by simp [map_ofNat,e.ta,ht]) (by simp [map_ofNat,e.ta,ht])]
  linear_combination (a^4 - 7*a^3+19*a^2 - 24*a+12)*hq+(a^3*(theta a j) - 6*a^2*(theta a j) - a^2+13*a*(theta a j)+5*a - 9*(theta a j) - 6)*ha
 ·rw [e.ns (by simp [map_ofNat,e.sa]) (by simp [map_ofNat,e.sa])]
  push_cast
  linear_combination (2*a^2 - 4*a+6)*ha
end
end C3D.Ar
namespace C3D.Ar
def tripleTest (p:ℕ):=(∃ x:ZMod p,x^2+x+1=0)∧
  (∃ x:ZMod p,x^3-5*x^2+9*x-7=0)∧(∃ x:ZMod p,x^2= -11)
instance (p:ℕ) [NeZero p]:Decidable (tripleTest p):=by unfold tripleTest;infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
lemma small (p:ℕ) (hp:p.Prime) (hl:p<132) (ht:tripleTest p):p=103:=by
 have h:∀ r:Fin 130,Nat.Prime (r.val+2)→ tripleTest (r.val+2)→ r.val+2=103:=by
  decide +kernel
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' hp.two_le
 exact h ⟨n,by omega⟩ hp ht
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [CharP K p]
lemma lift_prime {x:K} (h:x^p=x):∃ i:ZMod p,ZMod.castHom (m:=p) dvd_rfl K i=x:=by
 have hx:=(Subfield.mem_bot_iff_pow_eq_self K p).mpr h
 rw [←ZMod.fieldRange_castHom_eq_bot p] at hx
 exact hx
lemma split_test {a d z:K} (h:root a) (hd:d^2= -11) (hz:z^2+z+1=0)
  (hp:∀ x:K,x^p=x):tripleTest p:=by
 obtain ⟨i,rfl⟩:=lift_prime (hp a)
 obtain ⟨l,rfl⟩:=lift_prime (hp d)
 obtain ⟨m,rfl⟩:=lift_prime (hp z)
 have hi:=(ZMod.castHom (m:=p) dvd_rfl K).injective
 unfold root at h
 refine ⟨⟨m,hi ?_⟩,⟨i,hi ?_⟩,⟨l,hi ?_⟩⟩ <;> simp only [map_ofNat,map_one,map_zero,
  map_add,map_mul,map_pow,map_sub,map_neg,hz,h,hd]
end C3D.Ar
namespace C3D.Ar
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [CharP K p]
lemma force_root {a:K} (h:root a) (h₂:a^(p^2)=a):∃ i:ZMod p,root i:=by
 suffices ∃ x:K,x^p=x∧root x by
  obtain ⟨x,hx,hr⟩:=this
  obtain ⟨i,rfl⟩:=lift_prime hx
  refine ⟨i,(ZMod.castHom (m:=p) dvd_rfl K).injective ?_⟩
  unfold root at hr
  simpa only [map_pow,map_sub,map_mul,map_add,map_ofNat,map_zero] using hr
 let f:=frobenius K p
 by_cases ht:f a=a
 ·exact ⟨a,ht,h⟩
 have hf:f (f a)=a:=by change (a^p)^p=a;rw [←pow_mul,←sq,h₂]
 refine ⟨5-a-f a,?_,?_⟩
 ·change f (5-a-f a)=_
  rw [map_sub,map_sub,map_ofNat,hf];ring
 ·unfold root at *
  have h₁:=congrArg f h
  simp only [map_sub,map_add,map_pow,map_mul,map_zero,map_ofNat] at h₁
  have hm:(f a)^2+(a-5)*f a+a^2-5*a+9=0:=by
   apply (mul_eq_zero.mp (show (f a-a)*((f a)^2+(a-5)*f a+a^2-5*a+9)=0 by
    linear_combination h₁-h)).resolve_left (sub_ne_zero.mpr ht)
  linear_combination h+(5-2*a-f a)*hm
lemma odd_zeta {z:K} (hz:z^2+z+1=0) (h₃:z^(p^3)=z):
  ∃ i:ZMod p,i^2+i+1=0:=by
 let f:=frobenius K p
 have hf:f (f (f z))=z:=by
  change ((z^p)^p)^p=z
  rw [←pow_mul,←pow_mul,show p*(p*p)=p^3 by ring,h₃]
 have he:z^p=z:=by
  change f z=z
  by_contra h
  have he:=congrArg f hz
  simp only [map_one,map_zero,map_pow,map_add] at he
  have h₁:=(mul_eq_zero.mp (show (f z-z)*(f z+z+1)=0 by
   linear_combination he-hz)).resolve_left (sub_ne_zero.mpr h)
  have h₂:=congrArg f h₁
  simp only [map_add,map_one,map_zero] at h₂
  have heq:f (f z)=z:=by linear_combination h₂-h₁
  rw [heq] at hf
  exact h hf
 obtain ⟨i,rfl⟩:=lift_prime he
 refine ⟨i,(ZMod.castHom (m:=p) dvd_rfl K).injective ?_⟩
 simpa only [map_pow,map_one,map_add,map_zero] using hz
def needed (p:ℕ):=if p=2 then 4 else if p=3 then 27 else if p=7 then 49 else
 if p=11 then 121 else if p=103 then 103 else 132
lemma noSmall0:∀ i:ZMod 3,i^3-5*i^2+9*i-7≠0:=by decide
lemma noSmall1:∀ i:ZMod 5,i^3-5*i^2+9*i-7≠0:=by decide
lemma noSmall2:∀ i:ZMod 5,i^2+i+1≠0:=by decide
lemma lower {a d z:K} (h:root a) (hd:d^2= -11) (hz:z^2+z+1=0)
  {f:ℕ} (hf:0<f) (hp:∀ x:K,x^(p^f)=x) (hl:p<132):needed p≤ p^f:=by
 have pr:Nat.Prime p:=Fact.out
 by_cases h1:f=1
 ·subst f
  simp only [pow_one] at hp ⊢
  rw [small p pr hl (split_test h hd hz hp)]
  decide
 have h₂:p*p≤ p^f:=by rw [←sq];exact Nat.pow_le_pow_right pr.pos (by omega)
 have h₃:p=3∨p=5→3≤ f:=by
  intro hr
  by_contra! hlt
  have he:f=2:=by omega
  rw [he] at hp
  obtain ⟨i,hi⟩:=force_root h (hp a)
  rcases hr with rfl|rfl
  ·exact noSmall0 i hi
  ·exact noSmall1 i hi
 have h₄:p=5→4≤ f:=by
  intro he
  have hlt:=h₃ (.inr he)
  by_contra! hlt'
  have:f=3:=by omega
  rw [this] at hp
  obtain ⟨i,hi⟩:=odd_zeta hz (hp z)
  subst p
  exact noSmall2 i hi
 have hcases:p=2∨p=3∨p=5∨p=7∨p=11∨12≤ p:=by
  by_cases hh:12≤ p
  ·exact .inr (.inr (.inr (.inr (.inr hh))))
  interval_cases p <;> revert pr <;> decide
 rcases hcases with rfl|rfl|rfl|rfl|rfl|hh
 ·exact h₂
 ·exact Nat.pow_le_pow_right (by decide:0<3) (h₃ (.inl rfl))
 ·exact le_trans (by decide:132≤5^4) (Nat.pow_le_pow_right pr.pos (h₄ rfl))
 ·exact h₂
 ·exact h₂
 ·have:12*12≤ p^f:=(Nat.mul_le_mul hh hh).trans h₂
  unfold needed;split_ifs <;> omega
end C3D.Ar
namespace C3D.Ar
noncomputable section
open NumberField Ideal
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
lemma properties {K:Type} [Field K] (g:𝓞 F→+* K) (e:Tower a j k ρ):
  ∃ A D Z:K,root A∧D^2= -11∧Z^2+Z+1=0:=by
 have hd:IsIntegral ℤ (orient a j k):=
  ⟨Polynomial.X^2+Polynomial.C 11,by monicity!,by simpa [map_ofNat] using
   (show orient a j k^2+11=0 by rw [e.disc];ring)⟩
 let A:𝓞 F:=⟨a,cubic_int e.first⟩
 let D:𝓞 F:=⟨orient a j k,hd⟩
 let Z:𝓞 F:=⟨zeta ρ,zeta_int e.sq⟩
 have lift {R:Type} [CommRing R] (f:R→+* F) (hf:Function.Injective f)
   (u v w:R) (x:f u=a) (y:f v=orient a j k) (z:f w=zeta ρ):
   root u∧v^2= -11∧w^2+w+1=0:=by
  refine ⟨hf ?_,hf ?_,hf ?_⟩ <;>
   simp only [map_add,map_pow,map_mul,map_sub,map_neg,map_ofNat,map_zero,map_one,x,y,z,
    e.disc,zeta_sq e.sq]
  exact e.first
 obtain ⟨ha,hd',hz⟩:=lift (algebraMap (𝓞 F) F)
  (FaithfulSMul.algebraMap_injective (𝓞 F) F) A D Z rfl rfl rfl
 unfold root at ha
 exact ⟨g A,g D,g Z,by simpa [root,map_ofNat] using congrArg g ha,
  by simpa [map_ofNat] using congrArg g hd',by simpa using congrArg g hz⟩
lemma lowerNorm (e:Tower a j k ρ) (p:ℕ) (hp:p.Prime) (hl:p<132)
  (P:Ideal (𝓞 F)) [P.IsMaximal] [P.LiesOver (span {(p:ℤ)})]:needed p≤P.absNorm:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have h:=pow_inertiaDeg p P
 have hp0:P.absNorm≠0:=by rw [←h];exact pow_ne_zero _ hp.ne_zero
 haveI:Finite (𝓞 F ⧸ P):=(absNorm_ne_zero_iff P).mp hp0
 letI:=Fintype.ofFinite (𝓞 F ⧸ P)
 letI:=Ideal.Quotient.field P
 haveI:CharP (𝓞 F ⧸ P) p:=by
  apply (CharP.charP_iff_prime_eq_zero hp).2
  rw [←map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
  simpa using (mem_of_liesOver P (span {(p:ℤ)}) p).mp (mem_span_singleton_self _)
 obtain ⟨n,_,he⟩:=FiniteField.card (𝓞 F ⧸ P) p
 obtain ⟨A,D,Z,ha,hd,hz⟩:=properties (Ideal.Quotient.mk P) e
 rw [show P.absNorm=p^(n:ℕ) from (Nat.card_eq_fintype_card (α:=𝓞 F ⧸ P)).trans he]
 exact lower ha hd hz n.2 (fun x => by rw [←he];exact FiniteField.pow_card x) hl
lemma principal_over (e:Tower a j k ρ) (p:ℕ) (hp:p.Prime) (hl:p<132)
  (h:needed p<132→ p∣needed p∧HasNorm F (needed p)):
  ∃ P∈primesOver (span {(p:ℤ)}) (𝓞 F),132≤ p^P.inertiaDeg ℤ∨Submodule.IsPrincipal P:=by
 by_cases h':needed p<132
 ·obtain ⟨hd,x,hx⟩:=h h'
  let I:=span {x}
  have he:absNorm I=needed p:=by rw [absNorm_span_singleton,hx];simp
  obtain ⟨P,hP,hL,J,hJ⟩:=exists_isMaximal_dvd_of_dvd_absNorm
   (Nat.prime_iff_prime_int.mp hp) I (by rw [he];exact_mod_cast hd)
  haveI:P.LiesOver (span {(p:ℤ)}):=⟨hL.symm⟩
  refine ⟨P,⟨hP.isPrime,inferInstance⟩,.inr ?_⟩
  have hv:=lowerNorm e p hp hl P
  rw [hJ,map_mul] at he
  have hn:0<P.absNorm:=by rw [←pow_inertiaDeg p P];exact pow_pos hp.pos _
  have h₁:J.absNorm≤1:=by
   apply le_of_mul_le_mul_left _ hn
   rw [he,mul_one];exact hv
  have h₂:J.absNorm≠0:=by
   intro h0;rw [h0,mul_zero] at he;unfold needed at he;split_ifs at he <;> contradiction
  rw [absNorm_eq_one_iff.mp (by omega:J.absNorm=1),←Ideal.one_eq_top,mul_one] at hJ
  rw [←hJ]
  exact inferInstanceAs (Submodule.IsPrincipal (span {x}))
 ·obtain ⟨P,hP,hL,_⟩:=exists_isMaximal_dvd_of_dvd_absNorm
   (Nat.prime_iff_prime_int.mp hp) (⊥:Ideal (𝓞 F)) (by simp)
  haveI:P.LiesOver (span {(p:ℤ)}):=⟨hL.symm⟩
  refine ⟨P,⟨hP.isPrime,inferInstance⟩,.inl ?_⟩
  rw [pow_inertiaDeg p P]
  exact (not_lt.mp h').trans (lowerNorm e p hp hl P)
theorem System.pid (e:System a j k ρ s t c):IsPrincipalIdealRing (𝓞 F):=by
 apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
 intro p h hp
 have hl:=e.bound
 obtain ⟨P,hP,H⟩:=principal_over e.toTower p hp ((Finset.mem_Icc.mp h).2.trans_lt hl) (by
  unfold needed
  split_ifs with h₂ h₃ h₇ h₁₁ h₁₀₃
  ·subst p;exact fun _ => ⟨by decide,e.norm4⟩
  ·subst p;exact fun _ => ⟨by decide,e.norm27⟩
  ·subst p;exact fun _ => ⟨by decide,e.norm49⟩
  ·subst p;exact fun _ => ⟨by decide,e.norm121⟩
  ·subst p;exact fun _ => ⟨by decide,e.norm103⟩
  ·exact fun h => (lt_irrefl _ h).elim)
 exact ⟨P,hP,H.imp_left (fun h' => hl.trans_le h')⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F} {p e f:ℕ}
local instance placeField (P:Pt F):Field (Res P):=quotientField P
lemma System.local_profile (u:System a j k ρ s t c) (h:Above P p)
  (hp:p.Prime) (hl:p<132) (he:0<e) (hf:0<f) (hs:p^(f-1)<needed p)
  (hv:Hi (val P) (p:F) e)
  {I:Type} [Fintype I] (fn:I→F ≃ₐ[ℚ] F) (hn:Fintype.card I=e*f)
  (hi:∀ g,pull g P=P→∃ i,fn i=g):
  Profile P p e f∧∀ i,pull (fn i) P=P:=by
 refine room hp h he hf hv ?_ fn hn hi
 haveI:Fact p.Prime:=⟨hp⟩
 haveI:CharP (Res P) p:=h.char hp
 intro m hm ho
 obtain ⟨A,D,Z,ha,hd,hz⟩:=properties (Ideal.Quotient.mk P.asIdeal) u.toTower
 have hm':=lower (K:=Res P) ha hd hz hm ho hl
 by_contra! he'
 exact (not_lt.mpr (Nat.pow_le_pow_right hp.pos (by omega:m≤ f-1))) (hs.trans_le hm')
lemma scaledSq {x y:F} (h:x^2= -y) (hy:Hi (val P) y 1):
  Hi (val P) x 1∧Hi (val P) y 2:=by
 have hx:=(hy.neg.of_eq h).of_square (j:=1) (by omega)
 exact ⟨hx,(hx.mul hx).neg.of_eq (by linear_combination h)⟩
lemma Triplet.first_red (e:Triplet a j k) (P:Pt F):
  ∃ z,Red (screen P) a z∧root z:=by
 have h:Red (screen P) a ((screen P).red a):=⟨integral _ (cubic_int e.first),rfl⟩
 have m:=(((h.pow 3).sub ((Red.num _ 5).mul (h.pow 2))).add
  ((Red.num _ 9).mul h)).sub (Red.num _ 7)
 norm_num only [Nat.cast_ofNat] at m
 exact ⟨_,h,m.same (Red.zero _) e.first⟩
lemma System.ts (e:System a j k ρ s t c):t.trans s=s.trans t:=by
 apply e.ext <;> simp [e.sa,e.sj,e.ta,e.tj,e.tk,e.sr,e.tr]
lemma System.tc (e:System a j k ρ s t c):t.trans c=c.trans t:=by
 apply e.ext <;> simp [e.ca,e.cj,e.ta,e.tj,e.tk,e.cr,e.tr]
lemma System.ss (e:System a j k ρ s t c):s.trans s=AlgEquiv.refl:=by
 apply e.ext <;> simp [e.sa,e.sj,e.sk,e.sr]
lemma System.tt (e:System a j k ρ s t c):t.trans t=AlgEquiv.refl:=by
 apply e.ext <;> simp [e.ta,e.tj,e.tr]
lemma System.ts_apply (e:System a j k ρ s t c) (x:F):t (s x)=s (t x):=
 DFunLike.congr_fun e.ts.symm x
lemma System.tc_apply (e:System a j k ρ s t c) (x:F):t (c x)=c (t x):=
 DFunLike.congr_fun e.tc.symm x
lemma System.ss_apply (e:System a j k ρ s t c) (x:F):s (s x)=x:=
 DFunLike.congr_fun e.ss x
lemma System.tt_apply (e:System a j k ρ s t c) (x:F):t (t x)=x:=
 DFunLike.congr_fun e.tt x
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField WithZero
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x:F} {s t c:F ≃ₐ[ℚ] F} {p:ℕ}
local instance fc3 (P:Pt F):Field (Res P):=quotientField P
lemma val_zpow {w:Pl F} {i:ℤ} (h:At w x i) (n:ℤ):
  At w (x^n) (n*i):=by
 unfold At at *
 rw [map_zpow₀,h,←exp_zsmul,zsmul_eq_mul,mul_neg];simp
lemma stable_sign (h:pull t P=P) (h₂:At (val P) 2 0) {y:F}
  (hy:At (val P) y 0) (ht:t y= -y)
  (m:ℕ) (hm:Odd m) (hu:((screen P).red y)^m=1∨((screen P).red y)^m= -1):False:=by
 have r:Red (screen P) y ((screen P).red y):=⟨hy.ge,rfl⟩
 have hc:Cl (val P) (t (y^m)) (y^m) 1:=by
  rcases hu with hu|hu
  ·have hv:=((r.pow m).change hu).close (Red.one _)
   exact ((stable_close h).mpr hv).trans (by simpa using hv.symm)
  ·have hv:=((r.pow m).change hu).close (Red.one _).neg
   exact ((stable_close h).mpr hv).trans (by simpa using hv.symm)
 rw [map_pow,ht,hm.neg_pow] at hc
 have he:=h₂.neg.mul (hy.pow m)
 have:=he.bound (hc.high.of_eq (by ring));omega
lemma orientation_fixed (h:Above P 3) (hd:x^2= -11)
  (ht:pull t P=P) (he:t x=x∨t x= -x):t x=x:=by
 have h₂:At (val P) 2 0:=by simpa using h.other (by decide) (n:=2) (by decide)
 have hx:At (val P) (x^2) 0:=by
  rw [hd];simpa using (h.other (by decide) (n:=11) (by decide)).neg
 obtain ⟨n,hn⟩:=exactOrZero (val P) (show x≠0 by intro g;apply hx.nz;rw [g];norm_num)
 have hi:=hx.eq (hn.pow 2)
 have hu:=hn.change (by norm_num at hi;omega:n=0)
 have hr:Red (screen P) x ((screen P).red x):=⟨hu.ge,rfl⟩
 have hh:=(hr.pow 2).same (Red.num _ 11).neg (by simpa using hd)
 have h₃:(3:Res P)=0:=by simpa using (Red.num (screen P) 3).eq (Red.of_high _ h)
 have hm:((screen P).red x)^2=1^2:=by
  norm_num only [Nat.cast_ofNat] at hh
  linear_combination hh-4*h₃
 rcases he with he|he
 ·exact he
 ·exact (stable_sign ht h₂ hu he 1 (by decide) (by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hm)).elim
lemma System.at3 (e:System a j k ρ s t c) (h:Above P 3):
  Profile P 3 2 3∧pull t P=P∧pull c P=P∧At (val P) ρ 1∧
  (∀ {x:F} {n:ℤ},t x=x→At (val P) x n→Even n):=by
 have h3:Hi (val P) (3:F) 1:=by simpa using (show Hi (val P) ((3:ℕ):F) 1 from h)
 obtain ⟨u,v⟩:=e.local_profile h (by decide) (by decide) (e:=2) (f:=3) (by decide)
  (by decide) (by decide) (by simpa using (scaledSq e.sq h3).2)
  (twice t (spin c)) (by simp) (by
   intro g hg
   have ho:=orientation_fixed h e.disc hg
    (image_sq g (n:=11) (by simpa using e.disc:orient a j k^2= -↑(11:ℕ)))
   rcases e.even g ho with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;>
    rcases image_sq g (n:=3) (by simpa using e.sq:ρ^2= -↑(3:ℕ)) with hr|hr
   ·exact ⟨.inl 0,e.ext _ _ x.symm y.symm hr.symm⟩
   ·exact ⟨.inr 0,e.ext _ _ (e.ta.trans x.symm) (e.tj.trans y.symm) (e.tr.trans hr.symm)⟩
   ·exact ⟨.inl 1,e.ext _ _ (e.ca.trans x.symm) (e.cj.trans y.symm) (e.cr.trans hr.symm)⟩
   ·refine ⟨.inr 1,e.ext (t.trans c) _ ?_ ?_ ?_⟩
    all_goals simp [x,y,hr,e.ta,e.tj,e.tr,e.ca,e.cj,e.cr]
   ·refine ⟨.inl 2,e.ext (c.trans c) _ ?_ ?_ ?_⟩
    all_goals simp [x,y,hr,e.ca,e.cj,e.ck,e.cr]
   ·refine ⟨.inr 2,e.ext (t.trans (c.trans c)) _ ?_ ?_ ?_⟩
    all_goals simp [x,y,hr,e.ta,e.tj,e.tr,e.ca,e.cj,e.ck,e.cr])
 have ht:pull t P=P:=v (.inr 0)
 have h₃:At (val P) 3 2:=by simpa using u.ord
 have hr:At (val P) ρ 1:=by
  obtain ⟨i,hi⟩:=exactOrZero (val P) (show ρ≠0 by intro a;have:=e.sq;rw [a] at this;norm_num at this)
  have hz:=(hi.pow 2).eq (h₃.neg.of_eq e.sq)
  exact hi.change (by norm_num at hz;omega)
 refine ⟨u,ht,v (.inl 1),hr,?_⟩
 intro x n tx hx
 by_contra hn
 have hn':=Int.not_even_iff_odd.mp hn
 have hu:=(hx.div (val_zpow hr n)).change (by ring:n-n*1=0)
 have hy:t (x/ρ^n)= -(x/ρ^n):=by rw [map_div₀,tx,map_zpow₀,e.tr,hn'.neg_zpow,div_neg_eq_neg_div]
 apply stable_sign ht h₃.two hu hy 13 (by decide)
 let z:=(screen P).red (x/ρ^n)
 have hz:z≠0:=(show Red (screen P) _ z from ⟨hu.ge,rfl⟩).ne hu
 apply sq_eq_sq_iff_eq_or_eq_neg.mp
 change (z^13)^2=1^2
 rw [←pow_mul,one_pow]
 exact mul_right_cancel₀ hz (by rw [←pow_succ,one_mul];exact u.power z)
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
section
variable {K:Type} [Field K] [CharP K 3] {a:K}
def tr3 (x:K):=x+frobenius K 3 x+frobenius K 3 (frobenius K 3 x)
lemma tr_add (a b:K):tr3 (a+b)=tr3 a+tr3 b:=by simp only [tr3,map_add];ring
lemma tr_neg (a:K):tr3 (-a)= -tr3 a:=by simp only [tr3,map_neg];ring
lemma tr_sub (a b:K):tr3 (a-b)=tr3 a-tr3 b:=by rw [sub_eq_add_neg,tr_add,tr_neg,sub_eq_add_neg]
lemma tr_one:tr3 (1:K)=0:=by
 have h:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 simp only [tr3,map_one];linear_combination h
lemma trace_a (h:root a):
  tr3 (a+1)= -1∧tr3 ((a+1)^2)= -1∧a≠0∧a≠2∧a≠-1:=by
 let f:=frobenius K 3
 have h3:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 unfold root at h
 have e:f a=1-a^2:=by
  change a^3=_;linear_combination h+(2*a^2-3*a+2)*h3
 have d:f (f a)=(a+1)^2:=by
  rw [e,map_sub,map_pow,map_one,e]
  linear_combination (-a-5)*h+(-5*a^2+12*a-12)*h3
 have ha:tr3 a= -1:=by
  change a+f a+f (f a)=_
  rw [d,e];linear_combination (a+1)*h3
 have he:tr3 (f (f a))= -1:=by
  have hf (z:K):tr3 (f z)=f (tr3 z):=by unfold tr3;rw [map_add,map_add]
  rw [hf,hf,ha,map_neg,map_one,map_neg,map_one]
 rw [d] at he
 refine ⟨by rw [tr_add,ha,tr_one,add_zero],he,?_,?_,?_⟩
 ·intro H;rw [H] at h;apply one_ne_zero (α:=K);linear_combination -h-2*h3
 ·intro H;rw [H] at h;apply one_ne_zero (α:=K);linear_combination -h
 ·intro H;rw [H] at h;apply one_ne_zero (α:=K);linear_combination -h-7*h3
lemma trace_contra {F:Type} [Field F] {v:Pl F} {t:Screen v K} {x:F}
  (pow:∀ z:K,z^27=z) (hx:Red t x a) (h:tr3 a≠0):NoRoot v x:=by
 intro z hz hc
 let r:=t.red z
 have hr:Red t z r:=⟨hz,rfl⟩
 have he:r^3-r=a:=sub_eq_zero.mp ((((hr.pow 3).sub hr).sub hx).eq (Red.of_high t hc))
 apply h
 rw [←he,tr_sub,sub_eq_zero]
 let f:=frobenius K 3
 change tr3 (f r)=_
 have he:f (f (f r))=r:=by
  change ((r^3)^3)^3=r;rw [←pow_mul,←pow_mul];exact pow r
 change f r+f (f r)+f (f (f r))=r+f r+f (f r)
 rw [he];ring
end
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F] {a j k ρ:F} {P:Pt F}
local instance fc33 (P:Pt F):Field (Res P):=quotientField P
lemma three_screen (e:Tower a j k ρ) (h:Above P 3) (u:Profile P 3 2 3):
  At (val P) a 0∧At (val P) j 0∧At (val P) k 0∧
  At (val P) ((j-k)/a) 0∧At (val P) ((2*j*k-a*(j+k))/a^2) 2∧
  NoRoot (val P) ((j-k)/a)∧(∀ w,Cl (val P) (w^2) (((j-k)/a)^4) 1→
   ∀ d:F,d=0∨d=1∨d= -1→NoRoot (val P) (w-d)):=by
 haveI:CharP (Res P) 3:=h.char (by decide)
 let t:=screen P
 have h₃:(3:Res P)=0:=by simpa using CharP.cast_eq_zero (Res P) 3
 have hv:At (val P) 3 2:=by simpa using u.ord
 obtain ⟨A,ha,fa⟩:=e.first_red P
 obtain ⟨J,hj,fj⟩:=e.roll.first_red P
 obtain ⟨K,hk,fk⟩:=e.roll.roll.first_red P
 obtain ⟨h₁,h₂,h₄,h₅,h₆⟩:=trace_a fa
 have ua:=ha.unit h₄
 have uj:=hj.unit (trace_a fj).2.2.1
 have uk:=hk.unit (trace_a fk).2.2.1
 have hu:=(hj.sub hk).div ha h₄
 have hs:(J-K)^2=(5-A)^2-4*(9-A*(5-A)):=by
  have hx:(j-k)^2=(5-a)^2-4*(9-a*(5-a)):=by
   linear_combination (j+k+5-a+4*a)*e.sum-4*e.middle
  have he:=((hj.sub hk).pow 2).same (((Red.num _ 5).sub ha).pow 2 |>.sub
   ((Red.num _ 4).mul ((Red.num _ 9).sub (ha.mul ((Red.num _ 5).sub ha))))) hx
  simpa only [Nat.cast_ofNat] using he
 have hD:((J-K)/A)^2=(A+1)^2:=by
  unfold root at fa
  rw [div_pow,div_eq_iff (pow_ne_zero 2 h₄)]
  linear_combination hs+(-A-7)*fa+(-10*A^2+22*A-20)*h₃
 have hn:(J-K)/A≠0:=by
  intro he;rw [he,zero_pow (by decide:2≠0)] at hD
  exact h₆ (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hD.symm))
 have hm:tr3 ((J-K)/A)≠0:=by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with hm|hm <;> rw [hm] <;> first | rw [tr_neg,h₁];simp | rw [h₁];simp
 have pow:∀ z:Res P,z^27=z:=u.power
 refine ⟨ua,uj,uk,hu.unit hn,?_,trace_contra pow hu hm,?_⟩
 ·have hg:At (val P) (a-2) 0:=(ha.sub (Red.two _)).unit (sub_ne_zero.mpr h₅)
  have hr:=ua.sub hv.ge (by decide)
  have he:=((hv.mul hg).mul hr).div (ua.pow 2)
  apply (he.change (by norm_num:2+0+0-(↑(2:ℕ):ℤ)*0=2)).of_eq
  congr 1
  linear_combination 2*e.middle-3*a*e.sum
 ·intro w hc d hd
  have hw:Red t w (t.red w):=⟨Hi.of_square
   (((hc.high.base (by decide)).add (hu.pow 4).high).of_eq (by ring)) (by omega),rfl⟩
  have H:=sub_eq_zero.mp (((hw.pow 2).sub (hu.pow 4)).eq (Red.of_high _ hc))
  rw [show ((J-K)/A)^4=(((J-K)/A)^2)^2 by ring,hD] at H
  have ht:tr3 (t.red w)≠0:=by
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with he|he <;> simp [he,tr_neg,h₂]
  rcases hd with rfl|rfl|rfl
  ·simpa using trace_contra pow hw ht
  ·exact trace_contra pow (hw.sub (Red.one _)) (by simpa [tr_sub,tr_one] using ht)
  ·exact trace_contra pow (hw.sub (Red.one _).neg) (by rw [tr_sub,tr_neg,tr_one,neg_zero,sub_zero];exact ht)
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x:F} {s t c:F ≃ₐ[ℚ] F}
local instance fc2 (P:Pt F):Field (Res P):=quotientField P
lemma Triplet.at_two (e:Triplet a j k) (h:Above P 2):Red (screen P) a 1:=by
 have h₂:(2:Res P)=0:=by simpa using (Red.num (screen P) 2).eq (Red.of_high _ h)
 obtain ⟨A,ha,he⟩:=e.first_red P
 apply ha.change
 unfold root at he
 apply sub_eq_zero.mp
 apply eq_zero_of_pow_eq_zero (n:=3)
 linear_combination he+(A^2-3*A+3)*h₂
lemma System.zeta_two (e:System a j k ρ s t c) (h:Above P 2):
  ∃ z,Red (screen P) (zeta ρ) z∧z^2+z+1=0∧Red (screen P) (t (zeta ρ)) (1+z):=by
 have h₂:(2:Res P)=0:=by simpa using (Red.num (screen P) 2).eq (Red.of_high _ h)
 have hz:Red (screen P) (zeta ρ) ((screen P).red (zeta ρ)):=⟨integral _ (zeta_int e.sq),rfl⟩
 refine ⟨_,hz,(((hz.pow 2).add hz).add (Red.one _)).same (Red.zero _) (zeta_sq e.sq),?_⟩
 rw [e.neg_zeta]
 exact ((Red.one _).neg.sub hz).change (by linear_combination -(1+(screen P).red (zeta ρ))*h₂)
lemma System.moved_two (e:System a j k ρ s t c) (h:Above P 2):
  pull s P≠P∧pull t P≠P:=by
 have h₂:(2:Res P)=0:=by simpa using (Red.num (screen P) 2).eq (Red.of_high _ h)
 obtain ⟨z,hz,ez,hz'⟩:=e.zeta_two h
 let m:=(screen P).red (theta a j)
 have hm:Red (screen P) (theta a j) m:=⟨integral _ e.theta_int,rfl⟩
 have hd:=((e.at_two h).sub (Red.two _)).change (show 1-(2:Res P)=1 by rw [h₂,sub_zero])
 have he:m^2+m+1=0:=by
  have H:=(((hm.pow 2).sub ((hd.pow 2).mul hm)).add hd).same (Red.zero _) e.theta_sq
  linear_combination H+m*h₂
 have hm':Red (screen P) (s (theta a j)) (1+m):=by
  rw [e.other_theta]
  exact ((hd.pow 2).sub hm).change (by linear_combination -m*h₂)
 have ht:Red (screen P) (t (theta a j)) m:=by simpa [theta,e.ta,e.tj] using hm
 have hs:Red (screen P) (s (zeta ρ)) z:=by simpa [zeta,e.sr,map_ofNat] using hz
 have H:m=z∨m=1+z:=by
  have hh:(m-z)*(m-(1+z))=0:=by
   linear_combination he-ez+(-m*z-m+z^2+z)*h₂
  simpa only [mul_eq_zero,sub_eq_zero] using hh
 have ex {g:F ≃ₐ[ℚ] F} (hg:pull g P=P) {u v r q b}
   (hu:Red (screen P) u r) (hv:Red (screen P) v r)
   (hu':Red (screen P) (g u) q) (hv':Red (screen P) (g v) b):q=b:=
  sub_eq_zero.mp ((hu'.sub hv').eq (Red.of_high _ ((stable_close hg).mpr (hu.close hv))))
 rcases H with rfl|H
 ·constructor
  ·intro hg;have hh:=ex hg hm hz hm' hs
   exact one_ne_zero (α:=Res P) (by linear_combination hh)
  ·intro hg;have hh:=ex hg hm hz ht hz'
   exact one_ne_zero (α:=Res P) (by linear_combination -hh)
 ·constructor
  ·intro hg
   have h':Red (screen P) (s (t (zeta ρ))) (1+z):=by
    rw [e.neg_zeta,map_sub,map_neg,map_one,show s (zeta ρ)=zeta ρ by simp [zeta,e.sr,map_ofNat],
←e.neg_zeta];exact hz'
   have hh:=ex hg (hm.change H) hz' hm' h'
   exact one_ne_zero (α:=Res P) (by linear_combination hh-H)
  ·intro hg
   have hh:=ex hg (hm.change H) hz' ht (hz.of_eq (e.tt_apply _))
   exact one_ne_zero (α:=Res P) (by linear_combination hh-H)
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x:F} {s t c:F ≃ₐ[ℚ] F}
local instance fc22 (P:Pt F):Field (Res P):=quotientField P
lemma System.dyad_bounds (e:System a j k ρ s t c) (h:Above P 2):
  ∃ l n:ℕ,3≤ l∧2≤ n∧At (val P) 2 l∧P.asIdeal.absNorm=2^n∧
  (∀ z:Res P,z^(2^n)=z):=by
 have H:Hi (val P) (2:F) 3:=by
  have m:=((e.at_two h).close (Red.one _)).high.mul ((e.roll.at_two h).close (Red.one _)).high
  exact (m.mul ((e.roll.roll.at_two h).close (Red.one _)).high).of_eq e.shifted.symm
 obtain ⟨l,n,hl,hn,hu,hv,hw⟩:=h.spectrum (by decide)
 have v:At (val P) 2 l:=by simpa using hu
 refine ⟨l,n,?_,?_,v,hv,hw⟩
 ·exact_mod_cast v.bound H
 ·by_contra! hlt
  have hn':n=1:=by omega
  obtain ⟨z,_,hz,_⟩:=e.zeta_two h
  have hz':=hw z;rw [hn',pow_one] at hz'
  have h₂:(2:Res P)=0:=by simpa using (Red.num (screen P) 2).eq (Red.of_high _ h)
  exact one_ne_zero (α:=Res P) (by linear_combination hz-hz'-z*h₂)
lemma System.dyad_pair (e:System a j k ρ s t c) (h:Above P 2):
  Profile P 2 3 2∧(∀ g:F ≃ₐ[ℚ] F,pull g P=P∨pull g P=pull t P):=by
 classical
 let Q:=pull t P
 obtain ⟨l,n,hl,hn,hu,hv,hw⟩:=e.dyad_bounds h
 obtain ⟨_,m,_,hm,_,hy,_⟩:=e.dyad_bounds (h.of_pull t)
 have hd:Disjoint (fiber P P) (fiber P Q):=by
  apply Finset.disjoint_left.mpr
  intro g h₁ h₂
  exact (e.moved_two h).2 ((fiber_mem.mp h₂).symm.trans (fiber_mem.mp h₁))
 have u:At (val P) ((2:ℕ):F) l:=by simpa using hu
 have H:=Finset.card_union_of_disjoint hd
 rw [fiber_card u hv,fiber_card u hy] at H
 have hc:Fintype.card (F ≃ₐ[ℚ] F)=12:=by
  rw [←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,e.degree]
 have hb:l*n+l*m≤12:=by rw [←H,←hc];apply Finset.card_le_univ
 have h₁:l=3:=by nlinarith
 subst l
 have h₂:n=2:=by omega
 subst n
 have heq:fiber P P∪fiber P Q=Finset.univ:=
  Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ,hc,H];omega)
 refine ⟨⟨u,hw,hv⟩,fun g => ?_⟩
 rw [←fiber_mem,←fiber_mem,←Finset.mem_union]
 exact heq.symm▸Finset.mem_univ _
lemma System.at2 (e:System a j k ρ s t c) (h:Above P 2):
  Profile P 2 3 2∧pull (s.trans t) P=P∧pull c P=P∧At (val P) (a-1) 1∧
  (∀ {x:F},s x=x→ t x=x→At (val P) x 0→Cl (val P) x 1 1):=by
 obtain ⟨u,w⟩:=e.dyad_pair h
 have hst:pull (s.trans t) P=P:=by
  have hs:=(w s).resolve_left (e.moved_two h).1
  rw [←e.ts,pull_trans,hs,←pull_trans,e.tt];rfl
 have hc:pull c P=P:=by
  have hc:(c.trans c).trans c=AlgEquiv.refl:=by
   apply e.ext <;> simp [e.ca,e.cj,e.ck,e.cr]
  by_contra hn
  have hq:=(w c).resolve_left hn
  have he:=w (c.trans c)
  rw [pull_trans,←hq] at he
  have hh:pull c (pull c (pull c P))=P:=by rw [←pull_trans,←pull_trans,hc];rfl
  rcases he with he|he <;> rw [he] at hh
  ·exact hn hh
  ·exact hn (he.symm.trans hh)
 have ha:At (val P) (a-1) 1:=by
  obtain ⟨i,hi⟩:=exactOrZero (val P) e.n1
  have hj:=(stable_at hc).mpr hi
  rw [map_sub,map_one,e.ca] at hj
  have hk:=(stable_at hc).mpr hj
  rw [map_sub,map_one,e.cj] at hk
  have h2:At (val P) 2 3:=by simpa using u.ord
  have m:=((hi.mul hj).mul hk).eq (h2.of_eq e.shifted)
  exact hi.change (by omega)
 refine ⟨u,hst,hc,ha,?_⟩
 intro x sx tx hx
 obtain ⟨z,hz,ez,hz'⟩:=e.zeta_two h
 let r:=(screen P).red x
 have hr:Red (screen P) x r:=⟨hx.ge,rfl⟩
 have h₂:(2:Res P)=0:=by simpa using (Red.num (screen P) 2).eq (Red.of_high _ h)
 have he:r^4=r:=u.power r
 have hw:=hr.ne hx
 have hc:(r-1)*(r-z)*(r-(1+z))=0:=by
  apply mul_left_cancel₀ hw
  rw [mul_zero]
  linear_combination he+(r^2-r)*ez+((r^2-r)*(-r*z-r-1))*h₂
 have H {y:F} {b d:Res P} (hy:Red (screen P) y b)
   (hy':Red (screen P) (s.trans t y) d) (hne:b≠d):r≠b:=by
  intro eq
  have hv:=(stable_close hst).mpr ((hr.change eq).close hy)
  rw [AlgEquiv.trans_apply s t x,sx,tx] at hv
  exact hne (sub_eq_zero.mp (((hr.change eq).sub hy').eq (Red.of_high _ hv)))
 simp only [mul_eq_zero,sub_eq_zero] at hc
 rcases hc with (hc|hc)|hc
 ·exact (hr.change hc).close (Red.one _)
 ·exact (H hz (by simpa [show s (zeta ρ)=zeta ρ by simp [zeta,e.sr,map_ofNat]] using hz')
   (by simp) hc).elim
 ·have H':s.trans t (t (zeta ρ))=zeta ρ:=by
   rw [←e.ts,AlgEquiv.trans_apply,e.tt_apply];simp [zeta,e.sr,map_ofNat]
  exact (H hz' (hz.of_eq H') (by simp) hc).elim
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x:F} {s t c:F ≃ₐ[ℚ] F} {p n:ℕ}
local instance fcP (P:Pt F):Field (Res P):=quotientField P
def Has (P:Pt F) (x:F) (n:ℕ):=Cl (val P) x (n:F) 1
lemma has_iff:Has P x n↔Red (screen P) x (n:Res P):=by
 constructor
 ·intro h
  have hv:Hi (val P) x 0:=
   (((show Cl (val P) x (n:F) 1 from h).high.base (by decide)).add (Hi.nat _ n)).of_eq (by ring)
  have r:Red (screen P) x ((screen P).red x):=⟨hv,rfl⟩
  exact r.change (sub_eq_zero.mp ((r.sub (Red.num _ n)).eq (Red.of_high _ h)))
 ·exact fun h => h.close (Red.num _ _)
lemma has_pull {g:F ≃ₐ[ℚ] F}:Has (pull g P) x n↔Has P (g x) n:=by
 unfold Has;rw [close_pull,map_natCast]
lemma roots_at (u:Triplet a j k) (P:Pt F):
  ∃ A J K:Res P,Red (screen P) a A∧Red (screen P) j J∧Red (screen P) k K∧
   A+J+K=5∧A*J+A*K+J*K=9∧A*J*K=7:=by
 obtain ⟨A,hA,_⟩:=u.first_red P
 obtain ⟨J,hJ,_⟩:=u.roll.first_red P
 obtain ⟨K,hK,_⟩:=u.roll.roll.first_red P
 refine ⟨A,J,K,hA,hJ,hK,?_,?_,?_⟩
 ·simpa only [Nat.cast_ofNat] using ((hA.add hJ).add hK).same (Red.num _ 5) (by simpa using u.sum)
 ·simpa only [Nat.cast_ofNat] using (((hA.mul hJ).add (hA.mul hK)).add
   (hJ.mul hK)).same (Red.num _ 9) (by simpa using u.middle)
 ·simpa only [Nat.cast_ofNat] using ((hA.mul hJ).mul hK).same (Red.num _ 7) (by simpa using u.prod)
lemma pick_one (u:Triplet a j k) (P:Pt F) (hn:root (n:Res P)):
  Has P a n∨Has P j n∨Has P k n:=by
 obtain ⟨A,J,K,ha,hj,hk,h1,h2,h3⟩:=roots_at u P
 have H:((n:Res P)-A)*(((n:Res P)-J)*((n:Res P)-K))=0:=by
  unfold root at hn;linear_combination hn-(n:Res P)^2*h1+(n:Res P)*h2-h3
 simp only [mul_eq_zero,sub_eq_zero] at H
 simp only [has_iff]
 exact H.imp (fun h => ha.change h.symm) (Or.imp (fun h => hj.change h.symm) (fun h => hk.change h.symm))
lemma System.pick (u:System a j k ρ s t c) (hp:p.Prime) (hn:root (n:ZMod p)):
  ∃ P:Pt F,Above P p∧Has P k n:=by
 obtain ⟨P,hP⟩:=exists_above F hp
 haveI:=hP.char hp
 have hh:root (n:Res P):=by
  unfold root at *
  simpa only [map_pow,map_mul,map_sub,map_add,map_natCast,map_ofNat,map_zero]
   using congrArg (ZMod.castHom (m:=p) dvd_rfl (Res P)) hn
 rcases pick_one u.toTriplet P hh with h|h|h
 ·exact ⟨pull c P,hP.of_pull c,has_pull.mpr (by rw [u.ck];exact h)⟩
 ·exact ⟨pull s P,hP.of_pull s,has_pull.mpr (by rw [u.sk];exact h)⟩
 ·exact ⟨P,hP,h⟩
lemma prime_cast {K:Type} [Field K] (p:ℕ) [CharP K p] {x y:ℕ} (he:x%p=y%p):
  (x:K)=(y:K):=by
 have h (n:ℕ):(↑(n%p):K)=(n:K):=by
  simpa [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K p] using
   congrArg (Nat.cast:ℕ→K) (Nat.mod_add_div n p)
 rw [←h x,←h y,he]
lemma System.pick47 (u:System a j k ρ s t c):
  ∃ P:Pt F,Above P 47∧Has P a 38∧Has P j 40∧Has P k 21:=by
 obtain ⟨P,hP,hk⟩:=u.pick (n:=21) (p:=47) (by decide) (by unfold root;decide)
 haveI:=hP.char (by decide)
 have hh:(47:Res P)=0:=by simpa using CharP.cast_eq_zero (Res P) 47
 have hb:root ((38:ℕ):Res P):=by
  unfold root;push_cast;linear_combination 1021*hh
 have he:(38:Res P)≠21:=by
  have H:(17:Res P)≠0:=by
   simpa using (mt (CharP.cast_eq_zero_iff (Res P) 47 17).mp (by decide))
  exact fun H' => H (by linear_combination H')
 obtain ⟨A,J,K,ha,hj,hK,h1,_,_⟩:=roots_at u.toTriplet P
 have H:K=21:=by simpa using hK.eq (has_iff.mp hk)
 rcases pick_one u.toTriplet P hb with h|h|h
 ·have ha':A=38:=by simpa using ha.eq (has_iff.mp h)
  exact ⟨P,hP,h,has_iff.mpr (hj.change (by push_cast;linear_combination h1-ha'-H-2*hh)),hk⟩
 ·have hj':J=38:=by simpa using hj.eq (has_iff.mp h)
  have h':Has P a 40:=has_iff.mpr (ha.change (by push_cast;linear_combination h1-hj'-H-2*hh))
  let g:=s.trans c
  refine ⟨pull g P,hP.of_pull g,has_pull.mpr ?_,has_pull.mpr ?_,has_pull.mpr ?_⟩
  ·simpa [g,u.sa,u.ca] using h
  ·simpa [g,u.sj,u.ck] using h'
  ·simpa [g,u.sk,u.cj] using hk
 ·exact (he (by simpa using (has_iff.mp h).eq (has_iff.mp hk))).elim
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField Mod47
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x:F} {s t c:F ≃ₐ[ℚ] F} {p:ℕ}
local instance fc47 (P:Pt F):Field (Res P):=quotientField P
lemma Has.diff (h:Above P p) (hp:p.Prime) {m n:ℕ} (he:m%p≠n%p)
  (hm:Has P x m) (hn:Has P x n):False:=by
 haveI:Fact p.Prime:=⟨hp⟩
 haveI:CharP (Res P) p:=h.char hp
 have heq:=(has_iff.mp hm).eq (has_iff.mp hn)
 have h':(m:ZMod p)=n:=(ZMod.castHom (m:=p) dvd_rfl (Res P)).injective
  (by rw [map_natCast,map_natCast];exact heq)
 exact he (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp h')
lemma System.at47 (u:System a j k ρ s t c) (h:Above P 47)
  (ha:Has P a 38) (hj:Has P j 40) (hk:Has P k 21):
  Profile P 47 1 2∧pull t P=P:=by
 obtain ⟨m,v⟩:=u.local_profile h (by decide) (by decide) (e:=1) (f:=2) (by decide)
  (by decide) (by decide) h (![AlgEquiv.refl,t]) (by simp) (by
   intro g hg
   have fixed {x:F} {n:ℕ} (hx:Has P x n):Has P (g x) n:=
    has_pull.mp (by rwa [hg])
   have ga:g a=a:=by
    rcases u.classify (u.image g).first with he|he|he
    ·exact he
    ·exact (Has.diff h (by decide) (by decide:38%47≠40%47) (he▸fixed ha) hj).elim
    ·exact (Has.diff h (by decide) (by decide:38%47≠21%47) (he▸fixed ha) hk).elim
   have gj:g j=j:=by
    rcases u.classify (u.image g).roll.first with he|he|he
    ·exact (Has.diff h (by decide) (by decide:40%47≠38%47) (he▸fixed hj) ha).elim
    ·exact he
    ·exact (Has.diff h (by decide) (by decide:40%47≠21%47) (he▸fixed hj) hk).elim
   rcases image_sq g (n:=3) (by simpa using u.sq:ρ^2= -↑(3:ℕ)) with hr|hr
   ·exact ⟨0,u.ext _ _ ga.symm gj.symm hr.symm⟩
   ·exact ⟨1,u.ext _ _ (u.ta.trans ga.symm) (u.tj.trans gj.symm) (u.tr.trans hr.symm)⟩)
 exact ⟨m,v 1⟩
lemma prime_lift {K:Type} [Field K] [Fact p.Prime] [CharP K p] {y:K} (h:y^p=y):
  ∃ n:ℕ,y=(n:K):=by
 obtain ⟨i,rfl⟩:=lift_prime h
 exact ⟨i.val,by rw [←map_natCast (ZMod.castHom (m:=p) dvd_rfl K),ZMod.natCast_zmod_val]⟩
lemma spot47 (h:Above P 47) (u:Profile P 47 1 2) (ht:pull t P=P)
  (hr:ρ^2= -3) (tr:t ρ= -ρ):
  ∃ g:Spot (val P) (Res P) t.toRingEquiv ρ,g.t=screen P:=by
 haveI:Fact (Nat.Prime 47):=⟨by decide⟩
 haveI:CharP (Res P) 47:=h.char (by decide)
 have h47:(47:Res P)=0:=by simpa using CharP.cast_eq_zero (Res P) 47
 have h₂:(2:Res P)≠0:=by simpa using mt (CharP.cast_eq_zero_iff (Res P) 47 2).mp (by decide)
 have h₃:At (val P) 3 0:=by simpa using h.other (by decide) (n:=3) (by decide)
 have hv:At (val P) (ρ^2) 0:=h₃.neg.of_eq hr
 obtain ⟨b,hb,he⟩:=(show Red (screen P) (ρ^2) (-3) from (Red.three _).neg.of_eq hr).of_pow
  (by decide)
 have hn:=hb.ne (by
  obtain ⟨n,hn⟩:=exactOrZero (val P) (show ρ≠0 by intro e;exact hv.nz (by rw [e];norm_num))
  have hh:=hv.eq (hn.pow 2);exact hn.change (by norm_num at hh;omega))
 have h₁:b^47= -b:=by
  have H:(-3:Res P)^23= -1:=by linear_combination (-2003046358)*h47
  rw [show b^47=(b^2)^23*b by ring,he,H,neg_one_mul]
 refine ⟨⟨screen P,⟨b,h47,he,u.power⟩,hb,?_⟩,rfl⟩
 intro x z tx hx
 change t x=x at tx
 have hd:=((hx.pow 47).sub hx).div hb hn
 have hf:((z^47-z)/b)^47=(z^47-z)/b:=by
  rw [div_pow,h₁,sub_pow_char,←pow_mul,show 47*47=47^2 by decide,u.power]
  rw [show z-z^47= -(z^47-z) by ring,neg_div_neg_eq]
 obtain ⟨i,hi⟩:=prime_lift hf
 have hs:=stableRed ht (hd.change hi)
 rw [map_div₀,map_sub,map_pow,tx,tr,div_neg_eq_neg_div] at hs
 have hi':=hd.neg.eq hs
 have hz:(z^47-z)/b=0:=by
  apply mul_left_cancel₀ h₂
  rw [mul_zero];linear_combination hi-hi'
 exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hn)
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField Mod47
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P:Pt F} {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
local instance fc47r (P:Pt F):Field (Res P):=quotientField P
lemma rows (u:System a j k ρ s t c) (h:Above P 47)
  (ha:Has P a 38) (hj:Has P j 40) (hk:Has P k 21):
  ∃ (g:Spot (val P) (Res P) t.toRingEquiv ρ)
   (g':Spot (val (pull c P)) (Res (pull c P)) t.toRingEquiv ρ),
   Match g a j k ((j-k)/a) mainRow∧Match g' a j k ((j-k)/a) sideRow∧
   Red g.t ((2*j*k-a*(j+k))/a^2) (g.c.ev (n 31)):=by
 obtain ⟨v,ht⟩:=u.at47 h ha hj hk
 obtain ⟨g,hg⟩:=spot47 h v ht u.sq u.tr
 let Q:=pull c P
 have hQ:=h.of_pull c
 have ht':pull t Q=Q:=by rw [←pull_trans,u.tc,pull_trans,ht]
 have hf:Q.asIdeal.absNorm=47^2:=by
  have hi:Q.asIdeal=Ideal.map ((auto c).symm:𝓞 F→+* 𝓞 F) P.asIdeal:=by
   rw [Ideal.map_comap_of_equiv,RingEquiv.symm_symm];rfl
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ _ hi).symm.toEquiv).trans v.size
 have v':Profile Q 47 1 2:=by
  refine ⟨?_,?_,hf⟩
  ·unfold At;rw [pull_val,map_natCast];exact v.ord
  ·haveI:Finite (Res Q):=(Ideal.absNorm_ne_zero_iff _).mp (by rw [hf];decide)
   letI:=Fintype.ofFinite (Res Q)
   have eq:Fintype.card (Res Q)=47^2:=(Nat.card_eq_fintype_card (α:=Res Q)).symm.trans hf
   rw [←eq];exact FiniteField.pow_card
 obtain ⟨g',hg'⟩:=spot47 hQ v' ht' u.sq u.tr
 have ra:=has_iff.mp ha;have rj:=has_iff.mp hj;have rk:=has_iff.mp hk
 have ra':=has_iff.mp (show Has Q a 40 from has_pull.mpr (by rw [u.ca];exact hj))
 have rj':=has_iff.mp (show Has Q j 21 from has_pull.mpr (by rw [u.cj];exact hk))
 have rk':=has_iff.mp (show Has Q k 38 from has_pull.mpr (by rw [u.ck];exact ha))
 rw [←hg] at ra rj rk;rw [←hg'] at ra' rj' rk'
 have hn:a≠0:=u.nz
 have na:((38:ℕ):Res P)≠0:=by simpa [Base.ev,n] using g.c.nz (x:=n 38) (by decide)
 have na':((40:ℕ):Res Q)≠0:=by simpa [Base.ev,n] using g'.c.nz (x:=n 40) (by decide)
 refine ⟨g,g',⟨ra,rj,rk,?_⟩,⟨ra',rj',rk',?_⟩,?_⟩
 ·apply (rj.sub rk).solve ra na (div_mul_cancel₀ _ hn)
  dsimp [mainRow];push_cast;linear_combination 19*g.c.zero
 ·apply (rj'.sub rk').solve ra' na' (div_mul_cancel₀ _ hn)
  dsimp [sideRow];push_cast;linear_combination 31*g'.c.zero
 ·apply ((((Red.two _).mul rj).mul rk).sub (ra.mul (rj.add rk))).solve (ra.pow 2)
   (pow_ne_zero _ na) (div_mul_cancel₀ _ (pow_ne_zero _ hn))
  rw [g.c.num];push_cast;linear_combination 966*g.c.zero
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] {x y z u w:F} {v:Pl F} {i j:ℤ}
def Rel (x y:F):Prop:=∃ u:F,u≠0∧x=y*u^3
lemma Rel.refl (x:F):Rel x x:=⟨1,one_ne_zero,by simp⟩
lemma Rel.of_eq (h:x=y):Rel x y:=h▸Rel.refl _
lemma Rel.trans (h:Rel x y) (g:Rel y z):Rel x z:=by
 obtain ⟨u,hu,rfl⟩:=h;obtain ⟨w,hw,rfl⟩:=g
 exact ⟨w*u,mul_ne_zero hw hu,by ring⟩
lemma Rel.symm (h:Rel x y):Rel y x:=by
 obtain ⟨u,hu,rfl⟩:=h
 exact ⟨u⁻¹,inv_ne_zero hu,by rw [mul_assoc,←mul_pow,mul_inv_cancel₀ hu];simp⟩
lemma Rel.mul (h:Rel x y) (g:Rel z w):Rel (x*z) (y*w):=by
 obtain ⟨u,hu,rfl⟩:=h;obtain ⟨v,hv,rfl⟩:=g
 exact ⟨u*v,mul_ne_zero hu hv,by ring⟩
lemma Rel.div (h:Rel x y) (g:Rel z w):Rel (x/z) (y/w):=by
 obtain ⟨u,hu,rfl⟩:=h;obtain ⟨v,hv,rfl⟩:=g
 exact ⟨u/v,div_ne_zero hu hv,by rw [div_pow,mul_div_mul_comm]⟩
lemma Rel.pow (h:Rel x y) (n:ℕ):Rel (x^n) (y^n):=by
 obtain ⟨u,hu,rfl⟩:=h
 exact ⟨u^n,pow_ne_zero _ hu,by rw [mul_pow,pow_right_comm u]⟩
lemma Rel.map [CharZero F] (h:Rel x y) (g:F ≃ₐ[ℚ] F):Rel (g x) (g y):=by
 obtain ⟨u,hu,rfl⟩:=h
 exact ⟨g u,(map_ne_zero_iff g g.injective).mpr hu,by rw [map_mul,map_pow]⟩
lemma Rel.dvd (h:Rel x y) (hx:At v x i) (hy:At v y j):3∣i-j:=by
 obtain ⟨u,hu,rfl⟩:=h;obtain ⟨k,hk⟩:=exactOrZero v hu
 have he:=hx.eq (hy.mul (hk.pow 3));norm_num at he
 exact ⟨k,by omega⟩
lemma Rel.prod {I:Type} (s:Finset I) {f g:I→F} (h:∀ i∈s,Rel (f i) (g i)):
  Rel (∏ i∈s,f i) (∏ i∈s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp only [Finset.prod_empty];apply Rel.refl
 | @insert i s hi ih =>
  rw [Finset.prod_insert hi,Finset.prod_insert hi]
  exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))
lemma rel_pow (hx:x≠0) (z:ℤ):Rel (x^z) (x^(z:ZMod 3).val):=by
 have hd:3∣z-((z:ZMod 3).val:ℤ):=by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp
 obtain ⟨k,hk⟩:=hd
 refine ⟨x^k,zpow_ne_zero _ hx,?_⟩
 rw [←zpow_natCast,←zpow_natCast (x^k),←zpow_mul,←zpow_add₀ hx]
 congr 1;omega
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F] {x y:F}

-- 所有赋值均为 3 的倍数时，只需考虑单位模立方。
def Unram (x:F):=∀ P:Pt F,∃ k:ℤ,At (val P) x (3*k)
def U0 (x:F):=∀ P:Pt F,At (val P) x 0
lemma U0.unram (h:U0 x):Unram x:=fun P => ⟨0,(h P).change (by decide)⟩
lemma U0.mul (h:U0 x) (g:U0 y):U0 (x*y):=fun P => (h P).mul (g P)
lemma U0.pow (h:U0 x) (n:ℕ):U0 (x^n):=fun P => ((h P).pow n).change (by ring)
lemma U0.div (h:U0 x) (g:U0 y):U0 (x/y):=fun P => (h P).div (g P)
lemma U0.exists_unit (h:U0 x) (hx:x≠0):∃ u:(𝓞 F)ˣ,((u:𝓞 F):F)=x:=by
 obtain ⟨y,hy⟩:=all_int x (fun P => (h P).ge)
 obtain ⟨z,hz⟩:=all_int (1/x) (fun P => ((At.one _).div (h P)).ge)
 have hh:y*z=1:=by
  apply FaithfulSMul.algebraMap_injective (𝓞 F) F
  rw [map_mul,map_one]
  change (y:F)*(z:F)=1
  rw [hy,hz,one_div,mul_inv_cancel₀ hx]
 exact ⟨⟨y,z,hh,(mul_comm _ _).trans hh⟩,hy⟩
lemma Unram.exists_unit (h:Unram x) (hx:x≠0):∃ u:(𝓞 F)ˣ,Rel x ((u:𝓞 F):F):=by
 classical
 choose k hk using h
 let S:=(Filter.eventually_cofinite.mp (support hx)).toFinset
 let y:=∏ P∈S,(pi P:F)^(k P)
 have hu (P:Pt F):At (val P) y (k P):=by
  have ht:=atprod (w:=val P) S (fun Q => (pi Q:F)^(k Q))
   (fun Q => if P=Q then k Q else 0) (by
    intro Q hQ
    split
    ·next he => subst Q;exact (val_zpow (pi_at P) _).change (by ring)
    ·next he => exact (val_zpow (pi_other he) _).change (by ring))
  rw [Finset.sum_ite_eq] at ht
  by_cases hm:P∈S
  ·simpa only [if_pos hm] using ht
  ·have hi:At (val P) x 0:=by simpa [S] using hm
   have he:=hi.eq (hk P)
   rw [if_neg hm] at ht;exact ht.change (by omega)
 obtain ⟨P,_⟩:=exists_above F (p:=2) (by decide)
 have hy:=(hu P).nz
 have hm:U0 (x/y^3):=fun Q => ((hk Q).div ((hu Q).pow 3)).change (by norm_num)
 obtain ⟨u,he⟩:=hm.exists_unit (div_ne_zero hx (pow_ne_zero 3 hy))
 exact ⟨u,y,hy,by rw [he,div_mul_cancel₀ _ (pow_ne_zero _ hy)]⟩
abbrev Code (F:Type) [Field F] [NumberField F]:=
 ZMod 3 × (Fin (NumberField.Units.rank F)→ZMod 3)
lemma unit_factor (F:Type) [Field F] [NumberField F]:
  ∃ f:Code F→F,∀ u:(𝓞 F)ˣ,∃ i:Code F,Rel ((u:𝓞 F):F) (f i):=by
 let g:(𝓞 F)ˣ→* F:=(algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom _)
 have ng (u:(𝓞 F)ˣ):g u≠0:=((Group.isUnit u).map g).ne_zero
 obtain ⟨r,hr⟩:=IsCyclic.exists_generator (α:=NumberField.Units.torsion F)
 let b:=NumberField.Units.fundSystem F
 refine ⟨fun i => g r ^i.1.val*∏ k,g (b k) ^(i.2 k).val,fun u => ?_⟩
 obtain ⟨⟨z,l⟩,hu,_⟩:=NumberField.Units.exist_unique_eq_mul_prod F u
 obtain ⟨n,hn⟩:=hr z
 refine ⟨(n,fun k => (l k:ZMod 3)),?_⟩
 change Rel (g u) _
 change u=z.val*∏ k,b k ^l k at hu
 rw [hu,←hn,Subgroup.coe_zpow,map_mul,map_prod,map_zpow]
 apply (rel_pow (ng _) n).mul
 apply Rel.prod
 intro k _
 rw [map_zpow];exact rel_pow (ng _) _
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {I:Type} [Fintype I] {x:F}
theorem exhaust (hr:NumberField.Units.rank F=5) (r:I→F) (hc:Fintype.card I=729)
  (hu:∀ i,U0 (r i)) (hi:∀ i j,Rel (r i) (r j)→ i=j)
  (h:Unram x) (hx:x≠0):∃ i,Rel x (r i):=by
 obtain ⟨P,hP⟩:=exists_above F (p:=2) (by decide)
 obtain ⟨f,hf⟩:=unit_factor F
 have hl (i:I):∃ b:Code F,Rel (r i) (f b):=by
  obtain ⟨u,e⟩:=(hu i).exists_unit (hu i P).nz
  rw [←e];exact hf u
 choose g hg using hl
 have hinj:Function.Injective g:=by
  intro i j he
  exact hi i j ((hg i).trans (he.symm▸(hg j).symm))
 have hsurj:=((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,by
  simp [hc,Code,hr,Fintype.card_fun,ZMod.card]⟩).2
 obtain ⟨v,hv⟩:=h.exists_unit hx
 obtain ⟨b,hb⟩:=hf v
 obtain ⟨i,rfl⟩:=hsurj b
 exact ⟨i,hv.trans (hb.trans (hg i).symm)⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Matrix NumberField NumberField.InfinitePlace Module
open scoped NumberField Real
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
lemma System.rank5 (e:System a j k ρ s t c):NumberField.Units.rank F=5:=by
 rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,e.infinite.1,e.infinite.2]
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc
variable {F:Type} [Field F] [CharZero F] {x y z w:F} {s t:F ≃ₐ[ℚ] F} {b d:Bool}
structure Eig (s t:F ≃ₐ[ℚ] F) (b d:Bool) (x:F):Prop where
 nz:x≠0
 fs:s x=if b then x⁻¹ else x
 ft:t x=if d then x⁻¹ else x
lemma Eig.mul (h:Eig s t b d x) (g:Eig s t b d y):Eig s t b d (x*y):=
 ⟨mul_ne_zero h.nz g.nz,by rw [map_mul,h.fs,g.fs];cases b <;> simp [mul_comm],
  by rw [map_mul,h.ft,g.ft];cases d <;> simp [mul_comm]⟩
lemma Eig.div (h:Eig s t b d x) (g:Eig s t b d y):Eig s t b d (x/y):=
 ⟨div_ne_zero h.nz g.nz,by rw [map_div₀,h.fs,g.fs];cases b <;> simp [div_eq_mul_inv,mul_comm],
  by rw [map_div₀,h.ft,g.ft];cases d <;> simp [div_eq_mul_inv,mul_comm]⟩
lemma Eig.pow (h:Eig s t b d x) (n:ℕ):Eig s t b d (x^n):=
 ⟨pow_ne_zero n h.nz,by rw [map_pow,h.fs];cases b <;> simp,
  by rw [map_pow,h.ft];cases d <;> simp⟩
def proj (g:F ≃ₐ[ℚ] F) (i:Bool) (x:F):=if i then x/g x else x*g x
lemma proj_mul (g:F ≃ₐ[ℚ] F) (i:Bool) (x y:F):
  proj g i (x*y)=proj g i x*proj g i y:=by
 cases i <;> simp [proj,div_eq_mul_inv] <;> ring
lemma Rel.proj (h:Rel x y) (g:F ≃ₐ[ℚ] F) (i:Bool):
  Rel (Ar.proj g i x) (Ar.proj g i y):=by
 cases i
 ·exact h.mul (h.map g)
 ·exact h.div (h.map g)
def part (s t:F ≃ₐ[ℚ] F) (b d:Bool) (x:F):=proj t d (proj s b x)
lemma part_mul (s t:F ≃ₐ[ℚ] F) (b d:Bool) (x y:F):
  part s t b d (x*y)=part s t b d x*part s t b d y:=by
 unfold part;rw [proj_mul,proj_mul]
lemma Rel.part (h:Rel x y) (s t:F ≃ₐ[ℚ] F) (b d:Bool):
  Rel (Ar.part s t b d x) (Ar.part s t b d y):=(h.proj s b).proj t d
lemma Eig.project (h:Eig s t b d x) (i j:Bool):
  Rel (part s t i j x) (if i=b∧j=d then x else 1):=by
 have g:part s t i j x=if i=b∧j=d then x^4 else 1:=by
  cases i <;> cases j <;> cases b <;> cases d <;>
   simp [part,proj,h.fs,h.ft,h.nz,div_eq_mul_inv] <;> field_simp [h.nz] <;> ring
 rw [g];split
 ·exact ⟨x,h.nz,by ring⟩
 ·exact Rel.refl _
lemma Eig.ident (h:Eig s t b d x):Rel (part s t b d x) x:=by
 simpa using h.project b d
structure Pack (s t:F ≃ₐ[ℚ] F) (x y z w:F):Prop where
 a:Eig s t false false x
 l:Eig s t true false y
 m:Eig s t false true z
 n:Eig s t true true w
lemma Pack.pick (h:Pack s t x y z w) (i j:Bool):
  Rel (part s t i j (x*y*z*w)) (if j then (if i then w else z) else (if i then y else x)):=by
 rw [part_mul,part_mul,part_mul]
 have g:=(((h.a.project i j).mul (h.l.project i j)).mul (h.m.project i j)).mul (h.n.project i j)
 cases i <;> cases j <;> simpa using g
lemma Pack.separate {x' y' z' w':F} (h:Pack s t x y z w) (g:Pack s t x' y' z' w')
  (e:Rel (x*y*z*w) (x'*y'*z'*w')):Rel x x'∧Rel y y'∧Rel z z'∧Rel w w':=by
 have H (i j:Bool):=(h.pick i j).symm.trans ((e.part s t i j).trans (g.pick i j))
 exact ⟨H false false,H true false,H false true,H true true⟩
end
end C3D.Ar
namespace C3D.Ar
open Lc
structure Vec where
 i:ℤ
 j:ℤ
 k:ℤ
namespace Vec
def num (n:ℤ):Vec:=⟨n,0,0⟩
def arg:Vec:=⟨0,1,0⟩
instance:Add Vec:=⟨fun x y => ⟨x.i+y.i,x.j+y.j,x.k+y.k⟩⟩
instance:Neg Vec:=⟨fun x => ⟨-x.i,-x.j,-x.k⟩⟩
instance:Sub Vec:=⟨fun x y => x+-y⟩
instance:Mul Vec:=⟨fun x y =>
 let u:=x.j*y.k+x.k*y.j
 let v:=x.k*y.k
 ⟨x.i*y.i+7*u+35*v,x.i*y.j+x.j*y.i-9*u-38*v,
  x.i*y.k+x.j*y.j+x.k*y.i+5*u+16*v⟩⟩
def ok (x:Vec):Bool:=x.i%9==0 && x.j%9==0 && x.k%9==0
variable {R:Type} [CommRing R]
def ev (a:R) (x:Vec):=(x.i:R)+x.j*a+x.k*a^2
lemma const (a:R) (n:ℤ):ev a (num n)=n:=by simp [ev,num]
lemma var (a:R):ev a arg=a:=by simp [ev,arg]
lemma add (a:R) (x y:Vec):ev a (x+y)=ev a x+ev a y:=by
 change ev a ⟨x.i+y.i,x.j+y.j,x.k+y.k⟩=_
 simp only [ev,Int.cast_add];ring
lemma neg (a:R) (x:Vec):ev a (-x)= -ev a x:=by
 change ev a ⟨-x.i,-x.j,-x.k⟩=_
 simp only [ev,Int.cast_neg];ring
lemma sub (a:R) (x y:Vec):ev a (x-y)=ev a x-ev a y:=by
 change ev a (x+ -y)=_
 rw [add,neg,sub_eq_add_neg]
lemma mul {a:R} (ha:root a) (x y:Vec):ev a (x*y)=ev a x*ev a y:=by
 let u:=x.j*y.k+x.k*y.j
 let v:=x.k*y.k
 change ev a ⟨x.i*y.i+7*u+35*v,x.i*y.j+x.j*y.i-9*u-38*v,
  x.i*y.k+x.j*y.j+x.k*y.i+5*u+16*v⟩=_
 unfold root at ha
 simp only [ev,u,v,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
 linear_combination -((x.j:R)*y.k+x.k*y.j+(a+5)*x.k*y.k)*ha
end Vec
structure Duo where
 l:Vec
 r:Vec
namespace Duo
def num (n:ℤ):Duo:=⟨Vec.num n,Vec.num 0⟩
def arg:Duo:=⟨Vec.arg,Vec.num 0⟩
def ram:Duo:=⟨Vec.num 0,Vec.num 1⟩
instance:Add Duo:=⟨fun x y => ⟨x.l+y.l,x.r+y.r⟩⟩
instance:Neg Duo:=⟨fun x => ⟨-x.l,-x.r⟩⟩
instance:Sub Duo:=⟨fun x y => x+-y⟩
instance:Mul Duo:=⟨fun x y => ⟨x.l*y.l-Vec.num 3*(x.r*y.r),x.l*y.r+x.r*y.l⟩⟩
def eq (x y:Duo):Bool:=(x.l-y.l).ok && (x.r-y.r).ok
def square (x:Duo):=x*x
def power (x:Duo):=((x.square.square.square*x.square.square)*x).square
variable {F:Type} [Field F] [CharZero F] {a ρ:F}
def ev (a ρ:F) (x:Duo):=x.l.ev a+ρ*x.r.ev a
lemma const (a ρ:F) (n:ℤ):ev a ρ (num n)=n:=by simp [ev,num,Vec.const]
lemma var (a ρ:F):ev a ρ arg=a:=by simp [ev,arg,Vec.var,Vec.const]
lemma rad (a ρ:F):ev a ρ ram=ρ:=by simp [ev,ram,Vec.const]
lemma add (a ρ:F) (x y:Duo):ev a ρ (x+y)=ev a ρ x+ev a ρ y:=by
 change ev a ρ ⟨x.l+y.l,x.r+y.r⟩=_
 simp only [ev,Vec.add];ring
lemma neg (a ρ:F) (x:Duo):ev a ρ (-x)= -ev a ρ x:=by
 change ev a ρ ⟨-x.l,-x.r⟩=_
 simp only [ev,Vec.neg];ring
lemma sub (a ρ:F) (x y:Duo):ev a ρ (x-y)=ev a ρ x-ev a ρ y:=by
 change ev a ρ (x+ -y)=_
 rw [add,neg,sub_eq_add_neg]
lemma mul (ha:root a) (hr:ρ^2= -3) (x y:Duo):ev a ρ (x*y)=ev a ρ x*ev a ρ y:=by
 change ev a ρ ⟨x.l*y.l-Vec.num 3*(x.r*y.r),x.l*y.r+x.r*y.l⟩=_
 simp only [ev,Vec.add,Vec.sub,Vec.mul ha,Vec.const,Int.cast_ofNat]
 linear_combination -(Vec.ev a x.r*Vec.ev a y.r)*hr
lemma pow (ha:root a) (hr:ρ^2= -3) (x:Duo):ev a ρ x.power=ev a ρ x^26:=by
 simp only [power,square,mul ha hr];ring
end Duo
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc
structure Ref where
 P:Vec
 Q:Vec
 d:ℤ
def dz:Ref:=⟨⟨-1,0,0⟩,⟨1,0,0⟩,2⟩
def tauU:Ref:=⟨⟨-33,33,-11⟩,⟨-1,7,-3⟩,22⟩
def epsM:Ref:=⟨⟨5,-9,3⟩,⟨-7,5,-1⟩,2⟩
def prM:Ref:=⟨⟨-13,15,-3⟩,⟨-3,11,-5⟩,14⟩
def yM:Ref:=⟨⟨-13,0,0⟩,⟨-3,0,0⟩,14⟩
def epsN:Ref:=⟨⟨583,-462,99⟩,⟨-101,80,-17⟩,22⟩
def etaN:Ref:=⟨⟨187,-198,99⟩,⟨-73,60,-21⟩,22⟩
def prN:Ref:=⟨⟨385,-462,165⟩,⟨-7,16,1⟩,154⟩
def wN:Ref:=⟨⟨-72457,64746,-26433⟩,⟨-12831,11442,-4635⟩,308⟩
variable {F:Type} [Field F] [CharZero F] {a b m:F} {t:Ref}
def Ref.ev (a b:F) (t:Ref):=(t.P.ev a+b*t.Q.ev a)/t.d
def Vec.zero (q:Vec):Bool:=q.i==0 && q.j==0 && q.k==0
def Ref.test (t:Ref) (m:ℤ):Bool:=
 t.d != 0 && (t.P*t.P-Vec.num m*(t.Q*t.Q)-Vec.num (t.d*t.d)).zero
lemma Vec.zero_ev (a:F) {q:Vec} (h:q.zero=true):q.ev a=0:=by
 simp only [Vec.zero,Bool.and_eq_true,beq_iff_eq] at h
 simp [Vec.ev,h.1.1,h.1.2,h.2]
lemma Ref.norm {n:ℤ} (ha:root a) (hb:b^2=n) (ht:t.test n=true):
  t.ev a b*t.ev a (-b)=1:=by
 rw [Ref.test,Bool.and_eq_true,bne_iff_ne] at ht
 have hi:(t.d:F)≠0:=Int.cast_ne_zero.mpr ht.1
 have h:=Vec.zero_ev a ht.2
 simp only [Vec.sub,Vec.mul ha,Vec.const,Int.cast_mul] at h
 unfold Ref.ev;field_simp
 linear_combination h-(Vec.ev a t.Q)^2*hb
lemma Ref.map (s:F ≃ₐ[ℚ] F) (a b:F) (t:Ref):
  s (t.ev a b)=t.ev (s a) (s b):=by simp [Ref.ev,Vec.ev]
lemma Ref.inv {n:ℤ} (ha:root a) (hb:b^2=n) (ht:t.test n=true):
  t.ev a (-b)=(t.ev a b)⁻¹:=eq_inv_of_mul_eq_one_right (Ref.norm ha hb ht)
lemma Ref.nz {n:ℤ} (ha:root a) (hb:b^2=n) (ht:t.test n=true):
  t.ev a b≠0:=left_ne_zero_of_mul (show t.ev a b*t.ev a (-b)≠0 by
   rw [Ref.norm ha hb ht];exact one_ne_zero)
lemma Ref.trace {n:ℤ} (ha:root a) (hb:b^2=n) (ht:t.test n=true):
  t.ev a b+(t.ev a b)⁻¹=2*t.P.ev a/t.d:=by
 rw [←Ref.inv ha hb ht];unfold Ref.ev;ring
lemma trace_unit {v:Pl F} {x:F} (hx:x≠0)
  (h:Hi v (x+x⁻¹) 0):At v x 0:=by
 obtain ⟨i,hi⟩:=exactOrZero v hx
 have hr:At v x⁻¹ (-i):=by simpa using (At.one v).div hi
 rcases lt_trichotomy i 0 with l|l|l
 ·have:=(hi.add hr.ge (by omega)).bound h;omega
 ·exact hi.change l
 ·rw [add_comm] at h
  have:=(hr.add hi.ge (by omega)).bound h;omega
lemma trace_val {v:Pl F} {x:F} {m:ℤ} (hx:x≠0) (hm:m<0)
  (h:At v (x+x⁻¹) m):At v x m∨At v x (-m):=by
 obtain ⟨i,hi⟩:=exactOrZero v hx
 have hr:At v x⁻¹ (-i):=by simpa using (At.one v).div hi
 rcases lt_trichotomy i 0 with l|l|l
 ·exact .inl (hi.change ((hi.add hr.ge (by omega)).eq h))
 ·have:=h.bound (hi.ge.add (hr.ge.mono (by omega)));omega
 ·rw [add_comm] at h
  have:=(hr.add hi.ge (by omega)).eq h
  exact .inr (hi.change (by omega))
lemma Vec.high (q:Vec) {v:Pl F} (ha:Hi v a 0):Hi v (q.ev a) 0:=
 ((Hi.int _ _).add ((Hi.int _ _).mul ha)).add
  (((Hi.int _ _).mul (ha.pow 2)).mono (by simp))
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F] {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F}
namespace System
variable (e:System a j k ρ s t c)
include e
lemma os:s (orient a j k)= -orient a j k:=by
 rw [image_o,e.sa,e.sj,e.sk];unfold orient;ring
lemma ot:t (orient a j k)=orient a j k:=by rw [image_o,e.ta,e.tj,e.tk]
lemma sqD:orient a j k^2= ((-11:ℤ):F):=by push_cast;exact e.disc
lemma sqR:ρ^2= ((-3:ℤ):F):=by push_cast;exact e.sq
lemma sqN:(ρ*orient a j k)^2= ((33:ℤ):F):=by rw [mul_pow,e.sq,e.disc];norm_num
lemma eigL (q:Ref) (h:q.test (-11)=true):
  Eig s t true false (q.ev a (orient a j k)):=
 ⟨Ref.nz e.first e.sqD h,by simp only [Bool.false_eq_true,↓reduceIte];rw [Ref.map,e.sa,e.os,Ref.inv e.first e.sqD h],
  by simp only [Bool.false_eq_true,↓reduceIte];rw [Ref.map,e.ta,e.ot]⟩
lemma eigM (q:Ref) (h:q.test (-3)=true):Eig s t false true (q.ev a ρ):=
 ⟨Ref.nz e.first e.sqR h,by simp only [Bool.false_eq_true,↓reduceIte];rw [Ref.map,e.sa,e.sr],
  by simp only [Bool.false_eq_true,↓reduceIte];rw [Ref.map,e.ta,e.tr,Ref.inv e.first e.sqR h]⟩
lemma eigN (q:Ref) (h:q.test 33=true):Eig s t true true (q.ev a (ρ*orient a j k)):=
 ⟨Ref.nz e.first e.sqN h,
  by simp only [Bool.false_eq_true,↓reduceIte];rw [Ref.map,e.sa,map_mul,e.sr,e.os,mul_neg,Ref.inv e.first e.sqN h],
  by simp only [Bool.false_eq_true,↓reduceIte];rw [Ref.map,e.ta,map_mul,e.tr,e.ot,neg_mul,Ref.inv e.first e.sqN h]⟩
end System
lemma split0 {v:Pl F} {x y:F} (h:At v (x*y) 0)
  (g:Hi v x 0) (u:Hi v y 0):At v x 0∧At v y 0:=by
 obtain ⟨i,hi⟩:=exactOrZero v (left_ne_zero_of_mul h.nz)
 obtain ⟨j,hj⟩:=exactOrZero v (right_ne_zero_of_mul h.nz)
 have:=h.eq (hi.mul hj);have:=hi.bound g;have:=hj.bound u
 exact ⟨hi.change (by omega),hj.change (by omega)⟩
lemma Triplet.int (h:Triplet a j k) (P:Pt F):Hi (val P) a 0:=integral _ (cubic_int h.first)
lemma Triplet.u0 (h:Triplet a j k):U0 (a-2):=by
 intro P
 have H:(a-2)*((j-2)*(k-2))=1:=by linear_combination h.prod-2*h.middle+4*h.sum
 have he:Hi (val P) 2 0:=by simpa using Hi.nat (val P) 2
 exact (split0 (by rw [H];exact At.one _) ((h.int P).sub he)
  (((h.roll.int P).sub he).mul ((h.roll.roll.int P).sub he))).1
lemma Ref.u {q:Ref} {n:ℤ} {b:F} (ha:root a) (hb:b^2=n) (ht:q.test n=true)
  (p:Vec) (he:2*q.P.ev a/q.d=p.ev a):U0 (q.ev a b):=by
 intro P;apply trace_unit (Ref.nz ha hb ht)
 rw [Ref.trace ha hb ht,he];exact p.high (integral _ (cubic_int ha))
abbrev Ix:=Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3
def genA (a:F) (i:Ix):=(a-2)^i.1.val
def genL (a D:F) (i:Ix):=(tauU.ev a D)^i.2.1.val
def genM (a ρ:F) (i:Ix):=(dz.ev a ρ)^i.2.2.1.val*(epsM.ev a ρ)^i.2.2.2.1.val
def genN (a b:F) (i:Ix):=(epsN.ev a b)^i.2.2.2.2.1.val*(etaN.ev a b)^i.2.2.2.2.2.val
def unitGen (a ρ D:F) (i:Ix):=genA a i*genL a D i*genM a ρ i*genN a (ρ*D) i
namespace System
variable (e:System a j k ρ s t c)
include e
lemma pack (i:Ix):
  Pack s t (genA a i) (genL a (orient a j k) i) (genM a ρ i) (genN a (ρ*orient a j k) i):=by
 have h:Eig s t false false (a-2):=
  ⟨(e.u0 (exists_above F (p:=2) (by decide)).choose).nz,by simp [map_ofNat,e.sa],by simp [map_ofNat,e.ta]⟩
 exact ⟨h.pow _,(e.eigL tauU (by decide)).pow _,
  ((e.eigM dz (by decide)).pow _).mul ((e.eigM epsM (by decide)).pow _),
  ((e.eigN epsN (by decide)).pow _).mul ((e.eigN etaN (by decide)).pow _)⟩
lemma basisU:
  U0 (tauU.ev a (orient a j k))∧U0 (dz.ev a ρ)∧U0 (epsM.ev a ρ)∧
  U0 (epsN.ev a (ρ*orient a j k))∧U0 (etaN.ev a (ρ*orient a j k)):=by
 refine ⟨Ref.u e.first e.sqD (by decide) ⟨-3,3,-1⟩ ?_,
  Ref.u e.first e.sqR (by decide) ⟨-1,0,0⟩ ?_,
  Ref.u e.first e.sqR (by decide) ⟨5,-9,3⟩ ?_,
  Ref.u e.first e.sqN (by decide) ⟨53,-42,9⟩ ?_,
  Ref.u e.first e.sqN (by decide) ⟨17,-18,9⟩ ?_⟩ <;>
  norm_num [tauU,dz,epsM,epsN,etaN,Vec.ev] <;> ring
lemma codeU [IsPrincipalIdealRing (𝓞 F)] (i:Ix):U0 (unitGen a ρ (orient a j k) i):=by
 obtain ⟨l,z,m,n,q⟩:=e.basisU
 exact (((e.u0.pow _).mul (l.pow _)).mul ((z.pow _).mul (m.pow _))).mul ((n.pow _).mul (q.pow _))
end System
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x y:F} {s t c g:F ≃ₐ[ℚ] F} {p:ℕ}
local instance badF (P:Pt F):Field (Res P):=quotientField P
lemma simpleRoot (e:Triplet a j k) (h:Cl (val P) k x 1)
  (hx:Hi (val P) x 0) (hu:At (val P) (3*x^2-10*x+9) 0):
  At (val P) (a-k) 0∧At (val P) (j-k) 0:=by
 have z:=e.roll.roll.int P
 have hf:Cl (val P) ((a-k)*(j-k)) (3*x^2-10*x+9) 1:=by
  have g:=((h.of_pow z hx 2).left (Hi.nat _ 3)).sub (h.left (Hi.nat _ 10))
  norm_num only [Nat.cast_ofNat] at g
  exact g.high.approx (by linear_combination e.middle-2*k*e.sum)
 exact split0 (hf.unit hu (by decide)) ((e.int P).sub z) ((e.roll.int P).sub z)
lemma fixedRoot (u:System a j k ρ s t c) (hs:pull g P=P)
  (hx:Cl (val P) k x 1) (hg:g x=x)
  (hv:At (val P) (a-k) 0∧At (val P) (j-k) 0):
  (g a=a∧g j=j)∨(g a=j∧g j=a):=by
 have h:=(stable_close hs).mpr hx
 rw [hg] at h
 have hh:=h.trans hx.symm
 have ha:g k≠a:=by intro he;rw [he] at hh;have:=hv.1.bound hh;omega
 have hj:g k≠j:=by intro he;rw [he] at hh;have:=hv.2.bound hh;omega
 rcases u.perm g with l|l|l|l|l|l
 ·exact .inl ⟨l.1,l.2.1⟩
 ·exact (ha l.2.2).elim
 ·exact (hj l.2.2).elim
 ·exact (hj l.2.2).elim
 ·exact .inr ⟨l.1,l.2.1⟩
 ·exact (ha l.2.2).elim
lemma fixedRho (h:Above P 7) (hs:pull g P=P) (hr:ρ^2= -3):g ρ=ρ:=by
 have ht:Hi (val P) 7 1:=by simpa [Above] using h
 have ht':Hi (val P) (ρ^2-2^2) 1:=ht.neg.of_eq (by rw [hr];ring)
 have hv:Hi (val P) ρ 0:=
  Hi.of_square (by rw [hr];simpa using (Hi.nat (val P) 3).neg:Hi (val P) (ρ^2) 0) (by omega)
 have a:Red (screen P) ρ ((screen P).red ρ):=⟨hv,rfl⟩
 have q:=((a.pow 2).sub ((Red.two _).pow 2)).eq (Red.of_high _ ht')
 have hh:Cl (val P) (g ρ) ρ 1:=by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp q) with he|he
  ·have d:=(a.change he).close (Red.two _)
   have f:=(stable_close hs).mpr d
   rw [map_ofNat] at f;exact f.trans d.symm
  ·have d:=(a.change he).close (Red.two _).neg
   have f:=(stable_close hs).mpr d
   rw [map_neg,map_ofNat] at f;exact f.trans d.symm
 rcases image_sq g (n:=3) (by simpa using hr:ρ^2= -↑(3:ℕ)) with he|he
 ·exact he
 rw [he] at hh
 have h2:At (val P) 2 0:=by simpa using h.other (by decide) (n:=2) (by decide)
 have h3:At (val P) 3 0:=by simpa using h.other (by decide) (n:=3) (by decide)
 obtain ⟨i,hi⟩:=exactOrZero (val P) (show ρ≠0 by intro w;rw [w] at hr;norm_num at hr)
 have e:=(hi.pow 2).eq (h3.neg.of_eq hr)
 have:=(h2.neg.mul hi).bound (hh.high.of_eq (by ring))
 norm_num at e;omega
lemma System.seven (u:System a j k ρ s t c):
  ∃ P:Pt F,Above P 7∧Hi (val P) k 1∧At (val P) (a-k) 0∧At (val P) (j-k) 0∧
   Profile P 7 1 2∧pull (s.trans c) P=P:=by
 obtain ⟨P,h,hk⟩:=u.pick (p:=7) (n:=0) (by decide) (by unfold root;decide)
 have hc:Cl (val P) k 0 1:=by simpa [Has] using hk
 have hv:=simpleRoot u.toTriplet hc (Hi.zero _ _) (by
  norm_num;simpa using h.other (by decide) (n:=9) (by decide))
 obtain ⟨m,v⟩:=u.local_profile h (by decide) (by decide) (e:=1) (f:=2) (by decide)
  (by decide) (by decide) h (![AlgEquiv.refl,s.trans c]) (by simp) (by
   intro g hg
   have hr:=fixedRho h hg u.sq
   rcases fixedRoot u hg hc (map_zero _) hv with ⟨ha,hj⟩|⟨ha,hj⟩
   ·exact ⟨0,u.ext _ _ ha.symm hj.symm hr.symm⟩
   ·refine ⟨1,?_⟩;change s.trans c=g
    apply u.ext <;> simp [u.sa,u.sj,u.sr,u.ca,u.ck,u.cr,ha,hj,hr])
 exact ⟨P,h,by simpa [Cl] using hc,hv.1,hv.2,m,v 1⟩
lemma System.eleven (u:System a j k ρ s t c):
  ∃ P:Pt F,Above P 11∧Cl (val P) k 7 1∧At (val P) (a-k) 0∧At (val P) (j-k) 0∧
   Profile P 11 2 2∧pull (s.trans c) P=P∧pull t P=P:=by
 obtain ⟨P,h,hk⟩:=u.pick (p:=11) (n:=7) (by decide) (by unfold root;decide)
 have hc:Cl (val P) k 7 1:=by simpa [Has] using hk
 have hv:=simpleRoot u.toTriplet hc (by simpa using Hi.nat _ 7) (by
  norm_num;simpa using h.other (by decide) (n:=86) (by decide))
 have he:=(scaledSq u.disc (by simpa [Above] using h:Hi (val P) 11 1)).2
 obtain ⟨m,v⟩:=u.local_profile h (by decide) (by decide) (e:=2) (f:=2) (by decide)
  (by decide) (by decide) (by simpa using he) (![AlgEquiv.refl,s.trans c,t,t.trans (s.trans c)]) (by simp) (by
   intro g hg
   rcases fixedRoot u hg hc (map_ofNat _ _) hv with ⟨ha,hj⟩|⟨ha,hj⟩ <;>
    rcases image_sq g (n:=3) (by simpa using u.sq:ρ^2= -↑(3:ℕ)) with hr|hr
   ·exact ⟨0,u.ext _ _ ha.symm hj.symm hr.symm⟩
   ·exact ⟨2,u.ext _ _ (u.ta.trans ha.symm) (u.tj.trans hj.symm) (u.tr.trans hr.symm)⟩
   ·refine ⟨1,?_⟩;change s.trans c=g
    apply u.ext <;> simp [u.sa,u.sj,u.sr,u.ca,u.ck,u.cr,ha,hj,hr]
   ·refine ⟨3,?_⟩;change t.trans (s.trans c)=g
    apply u.ext <;> simp [u.ta,u.tj,u.tr,u.sa,u.sj,u.sr,u.ca,u.ck,u.cr,ha,hj,hr])
 exact ⟨P,h,hc,hv.1,hv.2,m,v 1,v 2⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P Q:Pt F} {a j k ρ x y:F} {s t c g:F ≃ₐ[ℚ] F} {b d:Bool} {p:ℕ}
def Free (P:Pt F) (x:F):=∃ i:ℤ,At (val P) x (3*i)
lemma free_of {i:ℤ} (hx:At (val P) x i) (h:3∣i):Free P x:=
 let ⟨_,e⟩:=h;⟨_,hx.change e⟩
lemma free_unit (h:At (val P) x 0):Free P x:=free_of h (dvd_zero _)
lemma Free.div (h:Free P x) (h':Free P y):Free P (x/y):=by
 obtain ⟨i,hi⟩:=h;obtain ⟨j,hj⟩:=h'
 exact ⟨i-j,(hi.div hj).change (by ring)⟩
lemma Free.pull (h:Free P x) (g:F ≃ₐ[ℚ] F) (hg:g x=if b then x⁻¹ else x):
  Free (Ar.pull g P) x:=by
 obtain ⟨i,hi⟩:=h
 cases b
 ·exact ⟨i,at_pull.mpr (by simpa [hg] using hi)⟩
 ·refine ⟨-i,at_pull.mpr ?_⟩
  simp only [hg,↓reduceIte]
  simpa using ((At.one _).div hi).change (by ring:0-3*i=3*(-i))
lemma stable_inv (hx:x≠0) (hp:pull g P=P) (h:g x=x⁻¹):At (val P) x 0:=by
 obtain ⟨i,hi⟩:=exactOrZero (val P) hx
 have hh:=(stable_at hp).mpr hi
 rw [h,←one_div] at hh
 have:=hh.eq ((At.one _).div hi)
 exact hi.change (by omega)
lemma System.c2stable (u:System a j k ρ s t c) (h:pull (s.trans c) P=P):
  pull s (pull (c.trans c) P)=pull (c.trans c) P:=by
 have he:s.trans (c.trans c)=(c.trans c).trans (s.trans c):=by
  apply u.ext <;> simp [u.sa,u.sj,u.sk,u.sr,u.ca,u.cj,u.ck,u.cr]
 rw [←pull_trans,he,pull_trans,h]
lemma Eig.above (u:System a j k ρ s t c) (e:Eig s t b d x)
  (h:Above P p) (hp:p.Prime) (hs:pull (s.trans c) P=P)
  (h₀:Free P x) (h₂:Free (pull (c.trans c) P) x) (hQ:Above Q p):Free Q x:=by
 have h₁:Free (pull c P) x:=by
  have he:pull c P=pull s P:=by
   have z:=congrArg (pull s) hs
   rw [pull_trans,←pull_trans,u.ss] at z
   exact z
  rw [he];exact h₀.pull _ e.fs
 have H (i:Fin 3):Free (pull (spin c i) P) x:=by
  fin_cases i
  ·exact h₀
  ·exact h₁
  ·exact h₂
 have L (i:Six):Free (pull (twice s (spin c) i) P) x:=by
  cases i with
  | inl i => exact H i
  | inr i => change Free (pull (s.trans (spin c i)) P) x;rw [pull_trans];exact (H i).pull _ e.fs
 obtain ⟨g,rfl⟩:=h.conjugate hQ hp
 obtain ⟨i,rfl⟩:=u.surjective g
 cases i with
 | inl i => exact L i
 | inr i =>
  change Free (pull (t.trans (twice s (spin c) i)) P) x
  rw [pull_trans];exact (L i).pull _ e.ft
structure Grid (a j k ρ:F) (s t c:F ≃ₐ[ℚ] F) where
 u:System a j k ρ s t c
 D:Pt F
 L:Pt F
 J:Pt F
 d:Above D 2
 l:Above L 7
 lk:Hi (val L) k 1
 la:At (val L) (a-k) 0
 lj:At (val L) (j-k) 0
 lp:Profile L 7 1 2
 ls:pull (s.trans c) L=L
 jh:Above J 11
 jk:Cl (val J) k 7 1
 ja:At (val J) (a-k) 0
 jj:At (val J) (j-k) 0
 jp:Profile J 11 2 2
 js:pull (s.trans c) J=J
 jt:pull t J=J
lemma System.grid (u:System a j k ρ s t c) (h:Above P 2):Nonempty (Grid a j k ρ s t c):=by
 obtain ⟨L,l,k',a',j',p',s'⟩:=u.seven
 obtain ⟨J,m,k'',a'',j'',p'',s'',t''⟩:=u.eleven
 exact ⟨⟨u,P,L,J,h,l,k',a',j',p',s',m,k'',a'',j'',p'',s'',t''⟩⟩
def Nice (P:Pt F):=At (val P) 2 0∧At (val P) 7 0∧At (val P) 11 0
lemma outside (h:¬Above P p):At (val P) (p:F) 0:=by
 by_cases he:(p:F)=0
 ·exact (h (by rw [Above,he];exact Hi.zero _ _)).elim
 obtain ⟨i,hi⟩:=exactOrZero (val P) he
 have:=hi.bound (Hi.nat _ _)
 exact hi.change (by by_contra e;exact h (hi.ge.mono (by omega)))
namespace Grid
variable (w:Grid a j k ρ s t c)
abbrev L':=pull (c.trans c) w.L
abbrev J':=pull (c.trans c) w.J
lemma check (e:Eig s t b d x) (hd:Free w.D x)
  (hl:Free w.L x) (hl':Free w.L' x) (hj:Free w.J x) (hj':Free w.J' x)
  (good:∀ P,Nice P→Free P x):Unram x:=by
 intro Q
 by_cases h:Above Q 2
 ·obtain ⟨g,rfl⟩:=w.d.conjugate h (by decide)
  rcases (w.u.dyad_pair w.d).2 g with l|l
  ·rw [l];exact hd
  ·rw [l];exact hd.pull _ e.ft
 by_cases l:Above Q 7
 ·exact e.above w.u w.l (by decide) w.ls hl hl' l
 by_cases jh:Above Q 11
 ·exact e.above w.u w.jh (by decide) w.js hj hj' jh
 exact good Q ⟨by simpa using outside h,by simpa using outside l,by simpa using outside jh⟩
lemma killD (e:Eig s t b d x) (h:b≠d):At (val w.D) x 0:=by
 apply stable_inv e.nz (w.u.at2 w.d).2.1
 change t (s x)=_
 cases b <;> cases d <;> simp_all [e.fs,e.ft]
lemma killL (e:Eig s t true d x):At (val w.L') x 0:=
 stable_inv e.nz (w.u.c2stable w.ls) e.fs
lemma killJ' (e:Eig s t true d x):At (val w.J') x 0:=
 stable_inv e.nz (w.u.c2stable w.js) e.fs
lemma killJ (e:Eig s t b true x):At (val w.J) x 0:=
 stable_inv e.nz w.jt e.ft
lemma killJJ (e:Eig s t b true x):At (val w.J') x 0:=by
 have he:t.trans (c.trans c)=(c.trans c).trans t:=by
  apply w.u.ext <;> simp [w.u.ta,w.u.tj,w.u.tk,w.u.tr,w.u.ca,w.u.cj,w.u.ck,w.u.cr]
 apply stable_inv e.nz _ e.ft
 rw [Grid.J',←pull_trans,he,pull_trans,w.jt]
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P:Pt F} {a j k ρ x y:F} {s t c:F ≃ₐ[ℚ] F} {p:ℕ}
def auxA (a:F):=a^2-4*a+6
def cent (a j k:F):=(2*j*k-a*(j+k))/a^2
def diffR (a j k:F):=(j-k)/a
def arm (a j k:F):=(cent a j k+diffR a j k)/2
lemma arm_eq (u:Triplet a j k):arm a j k=k*(j-a)/a^2:=by
 unfold arm cent diffR;field_simp [u.nz];ring
lemma arm_sub (u:Triplet a j k):arm a j k-diffR a j k=j*(k-a)/a^2:=by
 rw [arm_eq u];unfold diffR;field_simp [u.nz];ring
lemma other (h:Above P p) (hp:p.Prime) (n:ℕ) (hn:¬p∣n):
  At (val P) (n:F) 0:=h.other hp hn
namespace Triplet
variable (u:Triplet a j k)
include u
lemma units (h:At (val P) 7 0):
  At (val P) a 0∧At (val P) j 0∧At (val P) k 0:=by
 rw [←u.prod] at h
 obtain ⟨aj,hk⟩:=split0 h ((u.int P).mul (u.roll.int P)) (u.roll.roll.int P)
 exact ⟨(split0 aj (u.int P) (u.roll.int P)).1,(split0 aj (u.int P) (u.roll.int P)).2,hk⟩
lemma sep (h:At (val P) 2 0) (h':At (val P) 11 0):
  At (val P) (a-j) 0∧At (val P) (a-k) 0∧At (val P) (j-k) 0:=by
 have hd:At (val P) (orient a j k) 0:=by
  obtain ⟨n,hn⟩:=exactOrZero (val P)
   (show orient a j k≠0 by intro g;have:=u.disc;rw [g] at this;norm_num at this)
  have he:=(hn.pow 2).eq (h'.neg.of_eq u.disc);norm_num at he;exact hn.change (by omega)
 have he:=(hd.mul h).of_eq
  (show (a-j)*(a-k)*(j-k)=orient a j k*2 by unfold orient;ring)
 have fj:=(u.int P).sub (u.roll.int P)
 have fk:=(u.int P).sub (u.roll.roll.int P)
 have fl:=(u.roll.int P).sub (u.roll.roll.int P)
 obtain ⟨v,w⟩:=split0 he (fj.mul fk) fl
 exact ⟨(split0 v fj fk).1,(split0 v fj fk).2,w⟩
lemma minus1 (h:At (val P) 2 0):At (val P) (a-1) 0:=by
 have eq:(a-1)*((j-1)*(k-1))=2:=by linear_combination u.prod-u.middle+u.sum
 rw [←eq] at h
 exact (split0 h ((u.int P).sub (At.one _).ge)
  (((u.roll.int P).sub (At.one _).ge).mul ((u.roll.roll.int P).sub (At.one _).ge))).1
lemma aux_prod:auxA a*auxA j*auxA k=11:=by
 have e:=u.nprod 6 (-4) 1
 unfold auxA;norm_num [norm3] at e;linear_combination e
lemma aux_hi (P:Pt F):Hi (val P) (auxA a) 0:=by
 have h4:Hi (val P) 4 0:=by simpa using Hi.nat (val P) 4
 have h6:Hi (val P) 6 0:=by simpa using Hi.nat (val P) 6
 exact ((((u.int P).pow 2).mono (by simp:(0:ℤ)≤↑(2:ℕ)*0)).sub (h4.mul (u.int P))).add h6
lemma aux_unit (h:At (val P) 11 0):At (val P) (auxA a) 0:=by
 rw [←u.aux_prod] at h
 exact (split0 (split0 h ((u.aux_hi P).mul (u.roll.aux_hi P)) (u.roll.roll.aux_hi P)).1
  (u.aux_hi P) (u.roll.aux_hi P)).1
lemma regular (ha:At (val P) a 0) (hj:At (val P) j 0) (hk:At (val P) k 0)
  (hq:At (val P) (a-j) 0) (hr:At (val P) (a-k) 0):
  At (val P) (arm a j k) 0∧At (val P) (arm a j k-diffR a j k) 0:=by
 rw [arm_sub u,arm_eq u]
 exact ⟨((hk.mul (hq.neg.of_eq (by ring:j-a= -(a-j)))).div (ha.pow 2)).change (by ring),
  ((hj.mul (hr.neg.of_eq (by ring:k-a= -(a-k)))).div (ha.pow 2)).change (by ring)⟩
end Triplet
namespace Grid
variable (w:Grid a j k ρ s t c)
lemma hl':Above w.L' 7:=w.l.of_pull _
lemma hj':Above w.J' 11:=w.jh.of_pull _
lemma Lvals:
  At (val w.L) a 0∧At (val w.L) j 0∧At (val w.L) k 1∧At (val w.L) (a-j) 0:=by
 have ha:=(w.la.add w.lk (by decide)).of_eq (by ring:a=a-k+k)
 have hj:=(w.lj.add w.lk (by decide)).of_eq (by ring:j=j-k+k)
 have h7:At (val w.L) 7 1:=by simpa using w.lp.ord
 have hk:=h7.of_factor (by rw [mul_comm,w.u.prod]:k*(a*j)=7) (ha.mul hj) (by decide:(1:ℤ)-(0+0)=1)
 exact ⟨ha,hj,hk,(w.u.sep (by simpa using w.l.other (by decide) (n:=2) (by decide))
  (by simpa using w.l.other (by decide) (n:=11) (by decide))).1⟩
lemma Lvals':At (val w.L') a 1∧At (val w.L') j 0∧At (val w.L') k 0:=by
 obtain ⟨ha,hj,hk,_⟩:=w.Lvals
 simp only [L',at_pull,AlgEquiv.trans_apply,w.u.ca,w.u.cj,w.u.ck]
 exact ⟨hk,ha,hj⟩
lemma Jvals:At (val w.J) (a-j) 1∧At (val w.J) (auxA a) 1∧At (val w.J') (auxA a) 0:=by
 have h2:At (val w.J) 2 0:=by simpa using w.jh.other (by decide) (n:=2) (by decide)
 have h11:At (val w.J) 11 2:=by simpa using w.jp.ord
 obtain ⟨n,hn⟩:=exactOrZero (val w.J) (sub_ne_zero.mpr w.u.distinct)
 have ht:=(((hn.mul w.ja).mul w.jj).div h2).pow 2
 have hv:=ht.eq (h11.neg.of_eq w.u.disc);norm_num at hv
 have hc:Cl (val w.J) (auxA k) 27 1:=by
  have hx:=w.jk.of_pow (w.u.roll.roll.int _) (by simpa using Hi.nat (val w.J) 7) 2
  have g:=hx.sub (w.jk.left (Hi.nat _ 4))
  norm_num only [Nat.cast_ofNat] at g;exact g.high.approx (by unfold auxA;ring)
 have hk:=hc.unit (by simpa using w.jh.other (by decide) (n:=27) (by decide)) (by decide)
 have ha:auxA a≠0:=by intro e;have:=w.u.aux_prod;rw [e] at this;norm_num at this
 obtain ⟨l,hl⟩:=exactOrZero (val w.J) ha
 have hj:=(stable_at w.js).mpr hl
 simp only [auxA,AlgEquiv.trans_apply,map_add,map_sub,map_mul,map_pow,map_ofNat,w.u.sa,w.u.ca] at hj
 have eq:=((hl.mul hj).mul hk).eq (h11.of_eq w.u.aux_prod)
 refine ⟨hn.change (by omega),hl.change (by omega),?_⟩
 simpa only [J',at_pull,AlgEquiv.trans_apply,auxA,map_add,map_sub,map_pow,map_mul,map_ofNat,
  w.u.ca,w.u.cj] using hk
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {P:Pt F} {a j k ρ x y z X Y Z S U:F} {s t c:F ≃ₐ[ℚ] F} {b d:Bool} {v:Pl F}
def Bounded (x:F):=∀ P:Pt F,Nice P→Free P x
lemma Free.mul (h:Free P x) (h':Free P y):Free P (x*y):=by
 obtain ⟨i,hi⟩:=h;obtain ⟨j,hj⟩:=h'
 exact ⟨i+j,(hi.mul hj).change (by ring)⟩
lemma Free.pow (h:Free P x) (n:ℕ):Free P (x^n):=by
 obtain ⟨i,hi⟩:=h;exact ⟨n*i,(hi.pow n).change (by ring)⟩
lemma Free.dvd (h:Free P x) {i:ℤ} (hx:At (val P) x i):3∣i:=by
 obtain ⟨k,hk⟩:=h;exact ⟨k,hx.eq hk⟩
lemma Free.cancel (h:Free P (x/y)) (g:Free P y) (hy:y≠0):Free P x:=by
 simpa only [div_mul_cancel₀ _ hy] using h.mul g
lemma Free.rewrite (h:Free P x) (g:Rel x y) (hy:y≠0):Free P y:=by
 obtain ⟨i,hi⟩:=h;obtain ⟨j,hj⟩:=exactOrZero (val P) hy
 have:=g.dvd hi hj;exact free_of hj (by omega)
lemma Bounded.div (h:Bounded x) (h':Bounded y):Bounded (x/y):=fun P g => (h P g).div (h' P g)
lemma Bounded.pow (h:Bounded x) (n:ℕ):Bounded (x^n):=fun P g => (h P g).pow _
lemma Free.peel (h:Free P (x/y)) (g:Free P z):Free P (x/(y*z)):=by
 rw [show x/(y*z)=x/y/z by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]] 
 exact h.div g
def Simple (v:Pl F) (y:F):=At v y 1∨At v y (-1)
lemma digit (n:ℤ):∃ i:Fin 3,3∣n-i.val:=by
 refine ⟨⟨(n%3).toNat,by omega⟩,?_⟩
 change 3∣n-((n%3).toNat:ℤ);omega
lemma chooseExp (h:Simple (val P) y) (hx:x≠0):∃ i:Fin 3,Free P (x/y^i.val):=by
 obtain ⟨l,hl⟩:=exactOrZero (val P) hx
 rcases h with h|h
 ·obtain ⟨i,hi⟩:=digit l
  exact ⟨i,free_of (hl.div (h.pow _)) (by omega)⟩
 ·obtain ⟨i,hi⟩:=digit (-l)
  exact ⟨i,free_of (hl.div (h.pow _)) (by omega)⟩
lemma Simple.trivial (h:Simple (val P) y) {i:Fin 3} (hh:Free P (y^i.val)):i=0:=by
 rcases h with h|h <;> have:=hh.dvd (h.pow _) <;> omega
lemma Rel.restore (h:Rel (x/y) z) (hy:y≠0):Rel x (z*y):=by
 simpa only [div_mul_cancel₀ _ hy] using h.mul (Rel.refl y)
lemma bounded_aff (u:Triplet a j k) (h:Aff (diffR a j k) (arm a j k) X Y Z S U):
  Bounded X∧Bounded (Y/Z):=by
 suffices H:∀ P:Pt F,Nice P→Free P X∧Free P (Y/Z) from
  ⟨fun P g => (H P g).1,fun P g => (H P g).2⟩
 intro P g
 obtain ⟨ha,hj,hk⟩:=u.units g.2.1
 obtain ⟨m,n,l⟩:=u.sep g.1 g.2.2
 obtain ⟨r,r'⟩:=u.regular ha hj hk m n
 obtain ⟨_,hx⟩:=exactOrZero (val P) h.nx
 obtain ⟨_,hy⟩:=exactOrZero (val P) h.ny
 obtain ⟨_,hz⟩:=exactOrZero (val P) h.nz
 obtain ⟨d,e⟩:=h.good r r' hx hy hz
 exact ⟨free_of hx d,free_of (hy.div hz) (e (l.div ha))⟩
lemma balance (h:Aff (diffR a j k) (arm a j k) X Y Z S U) (hr:Hi (val P) (arm a j k) 1)
  (hd:At (val P) (diffR a j k) 0):
  Free P ((Y/Z)/X)∧(LC (val P) (diffR a j k)→LC (val P) Z):=by
 obtain ⟨l,hz⟩:=exactOrZero (val P) h.nz
 obtain ⟨i,hi⟩:=exactOrZero (val P) h.np
 obtain ⟨hl,hc⟩:=h.ram hr hd hz
 refine ⟨?_,hc⟩
 rw [show Y/Z/X=U^3/Z^2 by field_simp [h.nx,h.nz];linear_combination h.prod]
 exact free_of ((hi.pow 3).div (hz.pow 2)) (by norm_num;omega)
namespace Grid
variable (w:Grid a j k ρ s t c)
lemma bal7 (h:Aff (diffR a j k) (arm a j k) X Y Z S U):
  Free w.L ((Y/Z)/X)∧(LC (val w.L) (diffR a j k)→LC (val w.L) Z):=by
 have ha:=w.Lvals.1
 refine balance h ?_ (w.lj.div ha)
 rw [arm_eq w.u.toTriplet]
 exact ((w.lk.mul ((w.u.roll.int _).sub (w.u.int _))).div (ha.pow 2)).mono (by norm_num)
lemma bal11 (h:Aff (diffR a j k) (arm a j k) X Y Z S U):Free w.J ((Y/Z)/X):=by
 obtain ⟨ha,_,hk⟩:=w.u.units (by simpa using w.jh.other (by decide) (n:=7) (by decide):
  At (val w.J) 7 0)
 refine (balance h ?_ (w.jj.div ha)).1
 rw [arm_eq w.u.toTriplet]
 exact ((hk.ge.mul (w.Jvals.1.neg.ge.of_eq (by ring:j-a= -(a-j)))).div (ha.pow 2)).mono (by norm_num)
lemma simple11 (h:Aff (diffR a j k) (arm a j k) X Y Z S U):Free w.J' X:=by
 have h7:At (val w.J') 7 0:=by simpa using w.hj'.other (by decide) (n:=7) (by decide)
 obtain ⟨ha,hj,hk⟩:=w.u.units h7
 have q:At (val w.J') (a-j) 0:=by
  rw [J',at_pull,map_sub,AlgEquiv.trans_apply,AlgEquiv.trans_apply,w.u.ca,w.u.cj,w.u.ck]
  exact w.ja.neg.of_eq (by ring)
 have l:At (val w.J') (a-k) 0:=by
  simp only [J',at_pull,map_sub,AlgEquiv.trans_apply,w.u.ca,w.u.cj,w.u.ck]
  exact w.jj.neg.of_eq (by ring)
 obtain ⟨r,r'⟩:=w.u.regular ha hj hk q l
 obtain ⟨_,hx⟩:=exactOrZero (val w.J') h.nx
 obtain ⟨_,hy⟩:=exactOrZero (val w.J') h.ny
 obtain ⟨_,hz⟩:=exactOrZero (val w.J') h.nz
 exact free_of hx (h.good r r' hx hy hz).1
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x y D:F} {s t c:F ≃ₐ[ℚ] F} {b d:Bool}
structure Span (s t:F ≃ₐ[ℚ] F) (a ρ D:F):Prop where
 pos:∀ {x},Eig s t false false x→Unram x→∃ i:Fin 3,Rel x ((a-2)^i.val)
 left:∀ {x},Eig s t true false x→Unram x→∃ i:Fin 3,Rel x ((tauU.ev a D)^i.val)
 mid:∀ {x},Eig s t false true x→Unram x→
  ∃ i j:Fin 3,Rel x ((dz.ev a ρ)^i.val*(epsM.ev a ρ)^j.val)
 neg:∀ {x},Eig s t true true x→Unram x→
  ∃ i j:Fin 3,Rel x ((epsN.ev a (ρ*D))^i.val*(etaN.ev a (ρ*D))^j.val)
def groupA (a j k:F) (l n r h i:Fin 3):=
 (a-2)^l.val*(a-1)^n.val*a^r.val*(j*k)^h.val*(auxA a)^i.val
def groupL (a j k:F) (q r l:Fin 3):=
 (tauU.ev a (orient a j k))^q.val*(j/k)^r.val*((a-j)/(a-k))^l.val
def groupM (a ρ:F) (q r l i:Fin 3):=
 (dz.ev a ρ)^q.val*(epsM.ev a ρ)^r.val*(prM.ev a ρ)^l.val*(yM.ev a ρ)^i.val
def groupN (a B:F) (q r l i:Fin 3):=
 (epsN.ev a B)^q.val*(etaN.ev a B)^r.val*(prN.ev a B)^l.val*(wN.ev a B)^i.val
namespace Grid
variable (w:Grid a j k ρ s t c)
lemma D2:At (val w.D) 2 3:=by simpa using (w.u.at2 w.d).1.ord
lemma Da:At (val w.D) (a-1) 1:=(w.u.at2 w.d).2.2.2.1
lemma D7:At (val w.D) 7 0:=by simpa using w.d.other (by decide) (n:=7) (by decide)
lemma D11:At (val w.D) 11 0:=by simpa using w.d.other (by decide) (n:=11) (by decide)
lemma L2:At (val w.L) 2 0:=by simpa using w.l.other (by decide) (n:=2) (by decide)
lemma L7:At (val w.L) 7 1:=by simpa using w.lp.ord
lemma L11:At (val w.L) 11 0:=by simpa using w.l.other (by decide) (n:=11) (by decide)
lemma R2:At (val w.L') 2 0:=by simpa using w.hl'.other (by decide) (n:=2) (by decide)
lemma R7:At (val w.L') 7 1:=by rw [L',at_pull,map_ofNat];exact w.L7
lemma R11:At (val w.L') 11 0:=by simpa using w.hl'.other (by decide) (n:=11) (by decide)
lemma J2:At (val w.J) 2 0:=by simpa using w.jh.other (by decide) (n:=2) (by decide)
lemma J7:At (val w.J) 7 0:=by simpa using w.jh.other (by decide) (n:=7) (by decide)
lemma J2':At (val w.J') 2 0:=by simpa using w.hj'.other (by decide) (n:=2) (by decide)
lemma J7':At (val w.J') 7 0:=by simpa using w.hj'.other (by decide) (n:=7) (by decide)
set_option maxHeartbeats 900000 in
lemma repA (h:Span s t a ρ (orient a j k)) (e:Eig s t false false x)
  (hx:Bounded x) (hx':Free w.J' x):
  ∃ l n r m i,Rel x (groupA a j k l n r m i):=by
 have g:=w.u
 have f:Eig s t false false (auxA a):=
  ⟨w.Jvals.2.1.nz,by simp [auxA,g.sa,map_ofNat],by simp [auxA,g.ta,map_ofNat]⟩
 have o:Eig s t false false (j*k):=
  ⟨mul_ne_zero g.roll.nz g.roll.roll.nz,by simp [g.sj,g.sk,mul_comm],by simp [g.tj,g.tk]⟩
 have a':Eig s t false false a:=⟨g.nz,g.sa,g.ta⟩
 have b':Eig s t false false (a-1):=⟨w.Da.nz,by simp [g.sa],by simp [g.ta]⟩
 obtain ⟨i,hi⟩:=chooseExp (.inl w.Jvals.2.1) e.nz
 have ei:=e.div (f.pow i.val)
 obtain ⟨ha,hj,hk,_⟩:=w.Lvals
 obtain ⟨m,hm⟩:=chooseExp (.inl (hj.mul hk)) ei.nz
 have em:=ei.div (o.pow m.val)
 obtain ⟨ha',hj',hk'⟩:=w.Lvals'
 obtain ⟨r,hr⟩:=chooseExp (.inl ha') em.nz
 have er:=em.div (a'.pow r.val)
 obtain ⟨n,hn⟩:=chooseExp (.inl w.Da) er.nz
 have en:=er.div (b'.pow n.val)
 have F0:Unram (x/auxA a^i.val/(j*k)^m.val/a^r.val/(a-1)^n.val):=by
  apply w.check en hn
  ·exact (hm.div ((free_unit ha).pow _)).div ((free_unit (g.minus1 w.L2)).pow _)
  ·exact hr.div ((free_unit (g.minus1 w.R2)).pow _)
  ·obtain ⟨aJ,jJ,kJ⟩:=g.units w.J7
   exact ((hi.div ((free_unit (jJ.mul kJ)).pow _)).div ((free_unit aJ).pow _)).div
    ((free_unit (g.minus1 w.J2)).pow _)
  ·obtain ⟨aJ,jJ,kJ⟩:=g.units w.J7'
   exact (((hx'.div ((free_unit w.Jvals.2.2).pow _)).div ((free_unit (jJ.mul kJ)).pow _)).div
    ((free_unit aJ).pow _)).div ((free_unit (g.minus1 w.J2')).pow _)
  ·intro Q v
   obtain ⟨aQ,jQ,kQ⟩:=g.units v.2.1
   exact ((((hx Q v).div ((free_unit (g.aux_unit v.2.2)).pow _)).div
    ((free_unit (jQ.mul kQ)).pow _)).div ((free_unit aQ).pow _)).div ((free_unit (g.minus1 v.1)).pow _)
 obtain ⟨l,hl⟩:=h.pos en F0
 exact ⟨l,n,r,m,i,(((hl.restore (b'.pow _).nz).restore (a'.pow _).nz).restore (o.pow _).nz).restore
  (f.pow _).nz⟩
include w in
lemma repL (h:Span s t a ρ (orient a j k)) (e:Eig s t true false x) (hx:Bounded x):
  ∃ l n r,Rel x (groupL a j k l n r):=by
 have u:=w.u
 have f:Eig s t true false ((a-j)/(a-k)):=
  ⟨div_ne_zero (sub_ne_zero.mpr u.distinct) (sub_ne_zero.mpr u.rev.distinct),
   by simp [u.sa,u.sj,u.sk],by simp [u.ta,u.tj,u.tk]⟩
 have o:Eig s t true false (j/k):=
  ⟨div_ne_zero u.roll.nz u.roll.roll.nz,by simp [u.sj,u.sk],by simp [u.tj,u.tk]⟩
 obtain ⟨r,hr⟩:=chooseExp (.inl (w.Jvals.1.div w.ja)) e.nz
 have er:=e.div (f.pow r.val)
 obtain ⟨_,hj,hk,_⟩:=w.Lvals
 obtain ⟨n,hn⟩:=chooseExp (.inr (hj.div hk)) er.nz
 have en:=er.div (o.pow n.val)
 have F0:Unram (x/((a-j)/(a-k))^r.val/(j/k)^n.val):=by
  refine w.check en (free_unit (w.killD en (by decide))) hn (free_unit (w.killL en)) ?_
   (free_unit (w.killJ' en)) ?_
  ·obtain ⟨_,jJ,kJ⟩:=u.units w.J7
   exact hr.div ((free_unit (jJ.div kJ)).pow _)
  ·intro Q z
   obtain ⟨_,jQ,kQ⟩:=u.units z.2.1
   obtain ⟨q,w',_⟩:=u.sep z.1 z.2.2
   exact ((hx Q z).div ((free_unit (q.div w')).pow _)).div ((free_unit (jQ.div kQ)).pow _)
 obtain ⟨l,hl⟩:=h.left en F0
 exact ⟨l,n,r,(hl.restore (o.pow _).nz).restore (f.pow _).nz⟩
end Grid
end
end C3D.Ar
namespace C3D.Ar
open Lc
variable {F:Type} [Field F] {x y X Y Z U S δ r:F} {v:Pl F}
lemma lc_mul (h:LC v x) (g:LC v y):LC v (x*y):=by
 obtain ⟨a,i,ha,e⟩:=h
 obtain ⟨b,j,hb,f⟩:=g
 have t:=e.prod f ((ha.pow 3).change (by ring)) ((hb.pow 3).change (by ring))
 exact ⟨a*b,i+j,ha.mul hb,by rw [mul_pow];exact t.mono (by omega)⟩
lemma Rel.lc (h:Rel x y) (g:LC v x):LC v y:=by
 obtain ⟨u,hu,rfl⟩:=h.symm
 obtain ⟨i,hi⟩:=exactOrZero v hu
 exact lc_mul g ⟨u,i,hi,Cl.refl _ _ _⟩
lemma lc_ratio (h:Aff δ r X Y Z S U) (g:LC v Z):LC v ((Y/Z)/X):=by
 apply (lc_mul g g).other _ h.np
 field_simp [h.nx,h.nz];linear_combination h.prod
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x y:F} {s t c:F ≃ₐ[ℚ] F} {P:Pt F}
local instance sevenF (P:Pt F):Field (Res P):=quotientField P
def ratio7 (a j k:F):=
 tauU.ev a (orient a j k)*j^2*(a-j)/((a-k)*(a-1)*auxA a)
lemma sixteen {K:Type} [Field K] {A:K} (h:A^2-5*A+9=0) (g:(7:K)=0):
  (3*A+2)^16=2:=by
 have e:(3*A+2)^2=A:=by linear_combination 9*h+(8*A-11)*g
 have e':A^2= -2*A-2:=by linear_combination h+(A-1)*g
 have e'':(-2*A-2)^2=3:=by linear_combination 4*h+(4*A-5)*g
 rw [show 16=2*2*2*2 by decide,pow_mul,pow_mul,pow_mul,e,e',e'']
 linear_combination g
set_option maxHeartbeats 1200000 in
lemma Grid.character (w:Grid a j k ρ s t c):
  LC (val w.L) (diffR a j k)∧
   ∀ i:Fin 3,LC (val w.L) (ratio7 a j k^i.val)→ i=0:=by
 let t':=screen w.L
 have h7:(7:Res w.L)=0:=by simpa using (Red.num t' 7).eq (Red.of_high _ w.l)
 have h2:(2:Res w.L)≠0:=(Red.two t').ne w.L2
 obtain ⟨A,J,K,ha,hj,hk,h1,hq,h3⟩:=roots_at w.u.toTriplet w.L
 have eq:=hk.eq (Red.of_high t' w.lk)
 subst K
 have hj':J=5-A:=by linear_combination h1
 subst J
 have h:A^2-5*A+9=0:=by linear_combination -hq
 have H:Red t' (diffR a j k) (A+1):=by
  refine (hj.sub hk).solve ha (ha.ne w.Lvals.1) (div_mul_cancel₀ _ w.u.nz) ?_
  linear_combination h+(A-2)*h7
 have e':(A+1)^2= -1:=by linear_combination h+(A-1)*h7
 have dl:LC (val w.L) (diffR a j k):=
  H.lc (H.ne (w.lj.div w.Lvals.1)) ⟨-(A+1),by linear_combination -(A+1)*e'⟩
 refine ⟨dl,?_⟩
 have hd:Red t' (orient a j k) (2*A+2):=by
  refine (((ha.sub hj).mul (ha.sub hk)).mul (hj.sub hk)).solve (Red.two _) h2
   (div_mul_cancel₀ _ w.L2.nz) ?_
  linear_combination (2*A-5)*h+(7-2*A)*h7
 have h22:Red t' 22 22:=by simpa using Red.num t' 22
 have h22':At (val w.L) 22 0:=by simpa using w.l.other (by decide) (n:=22) (by decide)
 have ht:Red t' (tauU.ev a (orient a j k)) (3-3*A):=by
  have hu:=((Red.num t' 33).neg.add ((Red.num t' 33).mul ha)).sub ((Red.num t' 11).mul (ha.pow 2))
  have hv:=((Red.one t').neg.add ((Red.num t' 7).mul ha)).sub ((Red.three t').mul (ha.pow 2))
  norm_num only [Nat.cast_ofNat] at hu hv
  apply (hu.add (hd.mul hv)).solve h22 (h22.ne h22')
  ·norm_num [Ref.ev,tauU,Vec.ev];ring
  ·linear_combination (6*A+33)*h-28*h7
 have hf:Red t' (auxA a) (A^2-4*A+6):=by
  simpa [auxA] using ((ha.pow 2).sub ((Red.num t' 4).mul ha)).add (Red.num t' 6)
 have hg:=((ha.sub hk).mul (ha.sub (Red.one _))).mul hf
 have hh:=(w.la.mul (w.u.minus1 w.L2)).mul (w.u.aux_unit w.L11)
 have hr:Red t' (ratio7 a j k) (3*A+2):=by
  refine ((ht.mul (hj.pow 2)).mul (ha.sub hj)).solve hg (hg.ne hh) (div_mul_cancel₀ _ hh.nz) ?_
  linear_combination (3*A^3+8*A^2-48*A+65)*h+(10*A-30)*h7
 intro i hi
 obtain ⟨z,hz⟩:=(hr.pow i.val).lc_cube hi
 have hn:(3*A+2)≠0:=by
  intro g;apply h2;rw [←sixteen h h7,g];norm_num
 have hn':z≠0:=by intro g;apply pow_ne_zero i.val hn;rw [←hz,g];norm_num
 have v:(2:Res w.L)^i.val=1:=by
  rw [←sixteen h h7,pow_right_comm,←hz,←pow_mul]
  exact mul_right_cancel₀ hn' (by rw [←pow_succ,one_mul];exact w.lp.power z)
 fin_cases i
 ·rfl
 ·change (2:Res w.L)^1=1 at v
  exact (one_ne_zero (α:=Res w.L) (by linear_combination v)).elim
 ·change (2:Res w.L)^2=1 at v
  exact (one_ne_zero (α:=Res w.L) (by linear_combination h7-2*v)).elim
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x y X Y Z S U:F} {s t c:F ≃ₐ[ℚ] F}
namespace Grid
variable (w:Grid a j k ρ s t c)
lemma A7 (q n r m i:Fin 3):At (val w.L) (groupA a j k q n r m i) m.val:=by
 obtain ⟨ha,hj,hk,_⟩:=w.Lvals
 exact (((((w.u.u0 w.L).pow q.val).mul ((w.u.minus1 w.L2).pow n.val)).mul
  (ha.pow r.val)).mul ((hj.mul hk).pow m.val) |>.mul ((w.u.aux_unit w.L11).pow i.val)).change (by ring)
lemma A11 (q n r m i:Fin 3):At (val w.J) (groupA a j k q n r m i) i.val:=by
 obtain ⟨ha,hj,hk⟩:=w.u.units w.J7
 exact (((((w.u.u0 w.J).pow q.val).mul ((w.u.minus1 w.J2).pow n.val)).mul
  (ha.pow r.val)).mul ((hj.mul hk).pow m.val) |>.mul (w.Jvals.2.1.pow i.val)).change (by ring)
lemma T7 (l:Fin 3):At (val w.L) (groupL a j k l l l) (-l.val):=by
 obtain ⟨_,hj,hk,haj⟩:=w.Lvals
 exact ((((w.u.basisU.1 w.L).pow l.val).mul ((hj.div hk).pow l.val)).mul
  ((haj.div w.la).pow l.val)).change (by ring)
lemma T11 (l:Fin 3):At (val w.J) (groupL a j k l l l) l.val:=by
 obtain ⟨_,hj,hk⟩:=w.u.units w.J7
 exact ((((w.u.basisU.1 w.J).pow l.val).mul ((hj.div hk).pow l.val)).mul
  ((w.Jvals.1.div w.ja).pow l.val)).change (by ring)
include w in
lemma alphaRatio (l m:Fin 3) (e:3∣(l.val:ℤ)+m.val):
  Rel (groupL a j k l l l/groupA a j k 0 l 0 m l) (ratio7 a j k^l.val):=by
 have f:groupL a j k l l l/groupA a j k 0 l 0 m l =
   ratio7 a j k^l.val*((j*k)⁻¹)^(l.val+m.val):=by
  simp only [groupL,groupA,ratio7,Fin.val_zero,pow_zero,mul_one,one_mul,pow_add,div_pow,
   mul_pow,inv_pow,pow_mul]
  have hj:=w.u.roll.nz
  have hk:=w.u.roll.roll.nz
  rw [pow_right_comm j 2]
  field_simp [hj,hk]
  <;> ring
 rw [f]
 have he:3∣l.val+m.val:=by omega
 obtain ⟨q,hq⟩:=he
 exact ⟨((j*k)⁻¹)^q,pow_ne_zero _ (inv_ne_zero (mul_ne_zero w.u.roll.nz w.u.roll.roll.nz)),
  by rw [hq,mul_comm 3,pow_mul]⟩
include w in
lemma alphaEnd (h:Aff (diffR a j k) (arm a j k) X Y Z S U)
  {q r m i l:Fin 3}
  (ha:Rel X (groupA a j k q i r m i)) (hb:Rel (Y/Z) (groupL a j k l l l))
  (h1:3∣(q.val:ℤ)+i.val+m.val) (h2:3∣(r.val:ℤ)-i.val-m.val):
  Rel X 1∧Rel (Y/Z) 1:=by
 have g:=hb.div ha
 have f:=(w.T7 l).div (w.A7 q i r m i)
 have f':=(w.T11 l).div (w.A11 q i r m i)
 obtain ⟨b,d⟩:=w.bal7 h
 have u:=(b.rewrite g f.nz).dvd f
 have u':=((w.bal11 h).rewrite g f'.nz).dvd f'
 have hi:i=l:=by omega
 have hq:q=0:=by omega
 have hr:r=0:=by omega
 subst i;subst q;subst r
 obtain ⟨dl,rd⟩:=w.character
 have hl:=rd l ((g.trans (w.alphaRatio l m (by omega))).lc (lc_ratio h (d dl)))
 have hm:m=0:=by omega
 subst l;subst m
 exact ⟨by simpa [groupA] using ha,by simpa [groupL] using hb⟩
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x y:F} {s t c:F ≃ₐ[ℚ] F} {P:Pt F} {v:Pl F}
def mp:Vec:=⟨-13,15,-3⟩
def np:Vec:=⟨35,-42,15⟩
def nw:Vec:=⟨-6587,5886,-2403⟩
namespace System
variable (u:System a j k ρ s t c)
include u
lemma trM:prM.ev a ρ+(prM.ev a ρ)⁻¹=mp.ev a/7:=by
 rw [Ref.trace u.first u.sqR (by decide)]
 norm_num [prM,mp,Vec.ev];ring
lemma trY:yM.ev a ρ+(yM.ev a ρ)⁻¹= -13/7:=by
 rw [Ref.trace u.first u.sqR (by decide)]
 norm_num [yM,Vec.ev]
lemma trN:prN.ev a (ρ*orient a j k)+(prN.ev a (ρ*orient a j k))⁻¹=np.ev a/7:=by
 rw [Ref.trace u.first u.sqN (by decide)]
 norm_num [prN,np,Vec.ev];ring
lemma trW:wN.ev a (ρ*orient a j k)+(wN.ev a (ρ*orient a j k))⁻¹=nw.ev a/(2*7):=by
 rw [Ref.trace u.first u.sqN (by decide)]
 norm_num [wN,nw,Vec.ev];ring
lemma niceM (g:Nice P):At (val P) (prM.ev a ρ) 0∧At (val P) (yM.ev a ρ) 0:=by
 constructor
 ·apply trace_unit (u.eigM prM (by decide)).nz
  rw [u.trM];exact (mp.high (u.int P)).div g.2.1
 ·apply trace_unit (u.eigM yM (by decide)).nz
  rw [u.trY];exact (show Hi (val P) (-13) 0 by simpa using (Hi.nat (val P) 13).neg).div g.2.1
lemma niceN (g:Nice P):
  At (val P) (prN.ev a (ρ*orient a j k)) 0∧At (val P) (wN.ev a (ρ*orient a j k)) 0:=by
 constructor
 ·apply trace_unit (u.eigN prN (by decide)).nz
  rw [u.trN];exact (np.high (u.int P)).div g.2.1
 ·apply trace_unit (u.eigN wN (by decide)).nz
  rw [u.trW];exact (nw.high (u.int P)).div (g.1.mul g.2.1)
end System
lemma Simple.of_trace (hx:x≠0) (h:At v (x+x⁻¹) (-1)):Simple v x:=by
 simpa [Simple] using (trace_val hx (by decide) h).symm
namespace Grid
variable (w:Grid a j k ρ s t c)
lemma mL:At (val w.L) (prM.ev a ρ) 0:=by
 apply trace_unit (w.u.eigM prM (by decide)).nz
 rw [w.u.trM]
 have h:Hi (val w.L) (mp.ev a) 1:=by
  have u:=(w.L7.ge.mul w.L2.ge).sub ((Hi.nat (val w.L) 3).mul ((w.u.roll.int _).mul w.lk))
  norm_num only [Nat.cast_ofNat] at u
  apply u.of_eq;norm_num [mp,Vec.ev];linear_combination 3*w.u.middle-3*a*w.u.sum
 exact h.div w.L7
lemma mR:Simple (val w.L') (prM.ev a ρ):=by
 apply Simple.of_trace (w.u.eigM prM (by decide)).nz
 rw [w.u.trM]
 have h:At (val w.L') (-13) 0:=by simpa using (w.hl'.other (by decide) (n:=13) (by decide)).neg
 have hQ:=(Vec.high ⟨15,-3,0⟩ (w.u.int w.L')).mul w.Lvals'.1.ge
 have hp:At (val w.L') (mp.ev a) 0:=
  (h.add hQ (by decide)).of_eq (by norm_num [mp,Vec.ev];ring)
 exact hp.div w.R7
lemma yL:Simple (val w.L) (yM.ev a ρ):=by
 apply Simple.of_trace (w.u.eigM yM (by decide)).nz
 rw [w.u.trY]
 have h:At (val w.L) (-13) 0:=by simpa using (w.l.other (by decide) (n:=13) (by decide)).neg
 exact h.div w.L7
lemma nD:At (val w.D) (prN.ev a (ρ*orient a j k)) 0:=by
 apply trace_unit (w.u.eigN prN (by decide)).nz
 rw [w.u.trN];exact (np.high (w.u.int _)).div w.D7
lemma wD:Simple (val w.D) (wN.ev a (ρ*orient a j k)):=by
 apply Simple.of_trace (w.u.eigN wN (by decide)).nz
 rw [w.u.trW]
 have h:At (val w.D) (-2403) 0:=by simpa using (w.d.other (by decide) (n:=2403) (by decide)).neg
 have q:=w.D2.ge.mul (Vec.high ⟨-2092,540,0⟩ (w.u.int _))
 have hp:At (val w.D) (nw.ev a) 2:=
  ((h.mul (w.Da.pow 2)).add q (by decide)).of_eq (by norm_num [nw,Vec.ev];ring)
 exact hp.div (w.D2.mul w.D7)
lemma Lnear (b:Vec) (n:ℤ) {x:F} (e:x=b.ev a*7+n*(9-5*a+a^2)):
  Hi (val w.L) x 1:=by
 have h:9-5*a+a^2=j*k:=by linear_combination -w.u.middle+a*w.u.sum
 rw [e,h]
 exact ((b.high (w.u.int _)).mul w.L7.ge).add ((Hi.int _ _).mul ((w.u.roll.int _).mul w.lk))
lemma wL:Simple (val w.L) (wN.ev a (ρ*orient a j k)):=by
 apply Simple.of_trace (w.u.eigN wN (by decide)).nz
 rw [w.u.trW]
 have h3:At (val w.L) 3 0:=by simpa using w.l.other (by decide) (n:=3) (by decide)
 have h:Cl (val w.L) (nw.ev a) (3*(a-1)) 1:=
  w.Lnear ⟨2149,-876,0⟩ (-2403) (by norm_num [nw,Vec.ev];ring)
 exact (h.unit (h3.mul (w.u.minus1 w.L2)) (by decide)).div (w.L2.mul w.L7)
lemma nL:Simple (val w.L) (prN.ev a (ρ*orient a j k)):=by
 apply Simple.of_trace (w.u.eigN prN (by decide)).nz
 rw [w.u.trN]
 have h5:At (val w.L) 5 0:=by simpa using w.l.other (by decide) (n:=5) (by decide)
 have h22:At (val w.L) 22 0:=by simpa using w.l.other (by decide) (n:=22) (by decide)
 have he:(a+1)*((j+1)*(k+1))=22:=by linear_combination w.u.prod+w.u.middle+w.u.sum
 rw [←he] at h22
 have ha:=(split0 h22 ((w.u.int _).add (At.one _).ge)
  (((w.u.roll.int _).add (At.one _).ge).mul ((w.u.roll.roll.int _).add (At.one _).ge))).1
 have h:Cl (val w.L) (np.ev a) (5*(a+1)) 1:=
  w.Lnear ⟨-15,4,0⟩ 15 (by norm_num [np,Vec.ev];ring)
 exact (h.unit (h5.mul ha) (by decide)).div w.L7
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x y X Y Z S U:F} {s t c:F ≃ₐ[ℚ] F}
namespace Grid
variable (w:Grid a j k ρ s t c)
include w
lemma repM (h:Span s t a ρ (orient a j k)) (e:Eig s t false true x) (hx:Bounded x):
  ∃ l n r i,Rel x (groupM a ρ l n r i):=by
 have f:=w.u.eigM yM (by decide)
 have o:=w.u.eigM prM (by decide)
 obtain ⟨i,hi⟩:=chooseExp w.yL e.nz
 have ei:=e.div (f.pow i.val)
 obtain ⟨r,hr⟩:=chooseExp w.mR ei.nz
 have er:=ei.div (o.pow r.val)
 have H:Unram (x/(yM.ev a ρ)^i.val/(prM.ev a ρ)^r.val):=by
  refine w.check er (free_unit (w.killD er (by decide))) (hi.div ((free_unit w.mL).pow _))
   hr (free_unit (w.killJ er)) (free_unit (w.killJJ er)) ?_
  intro Q hQ
  obtain ⟨m,y⟩:=w.u.niceM hQ
  exact ((hx Q hQ).div ((free_unit y).pow _)).div ((free_unit m).pow _)
 obtain ⟨l,n,hl⟩:=h.mid er H
 exact ⟨l,n,r,i,(hl.restore (o.pow _).nz).restore (f.pow _).nz⟩
lemma repN (h:Span s t a ρ (orient a j k)) (e:Eig s t true true x) (hx:Bounded x):
  ∃ l n r i,Rel x (groupN a (ρ*orient a j k) l n r i):=by
 have f:=w.u.eigN wN (by decide)
 have o:=w.u.eigN prN (by decide)
 obtain ⟨i,hi⟩:=chooseExp w.wD e.nz
 have ei:=e.div (f.pow i.val)
 obtain ⟨r,hr⟩:=chooseExp w.nL ei.nz
 have er:=ei.div (o.pow r.val)
 have H:Unram (x/(wN.ev a (ρ*orient a j k))^i.val/(prN.ev a (ρ*orient a j k))^r.val):=by
  refine w.check er (hi.div ((free_unit w.nD).pow _)) hr (free_unit (w.killL er))
   (free_unit (w.killJ er)) (free_unit (w.killJJ er)) ?_
  intro Q hQ
  obtain ⟨m,y⟩:=w.u.niceN hQ
  exact ((hx Q hQ).div ((free_unit y).pow _)).div ((free_unit m).pow _)
 obtain ⟨l,n,hl⟩:=h.neg er H
 exact ⟨l,n,r,i,(hl.restore (o.pow _).nz).restore (f.pow _).nz⟩
lemma beta_zero (h:Aff (diffR a j k) (arm a j k) X Y Z S U)
  {i l:Fin 3} (hx:Rel X ((yM.ev a ρ)^i.val))
  (hy:Rel (Y/Z) ((wN.ev a (ρ*orient a j k))^l.val)):i=0↔l=0:=by
 have h1:=pow_ne_zero l.val (w.u.eigN wN (by decide)).nz
 have h2:=pow_ne_zero i.val (w.u.eigM yM (by decide)).nz
 have h3:=(w.bal7 h).1.rewrite (hy.div hx) (div_ne_zero h1 h2)
 constructor
 ·intro hi
  apply w.wL.trivial
  exact h3.cancel (by rw [hi,Fin.val_zero,pow_zero];exact free_unit (At.one _)) h2
 ·intro hl
  apply w.yL.trivial
  rw [hl,Fin.val_zero,pow_zero] at h3
  simpa using (free_unit (At.one (val w.L))).div h3
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x X Y Z S U:F} {s t c:F ≃ₐ[ℚ] F}
namespace Grid
variable (w:Grid a j k ρ s t c)
lemma diff2:At (val w.D) (diffR a j k) 1∧Hi (val w.D) (arm a j k) 1:=by
 obtain ⟨ha,_,hk⟩:=w.u.units w.D7
 obtain ⟨i,hi⟩:=exactOrZero (val w.D) (sub_ne_zero.mpr w.u.distinct)
 have hc:=(w.u.at2 w.d).2.2.1
 have h':=(stable_at hc).mpr hi
 rw [map_sub,w.u.ca,w.u.cj] at h'
 have h'':=(stable_at hc).mpr h'
 rw [map_sub,w.u.cj,w.u.ck] at h''
 have hm:=(((hi.mul (h''.neg.of_eq (by ring:a-k= -(k-a)))).mul h').div w.D2).pow 2
 have eq:=hm.eq (w.D11.neg.of_eq w.u.disc)
 norm_num at eq
 refine ⟨(h'.div ha).change (by omega),?_⟩
 rw [arm_eq w.u.toTriplet]
 exact ((hk.mul (hi.neg.of_eq (by ring:j-a= -(a-j)))).div (ha.pow 2)).ge.mono (by norm_num;omega)
lemma atD (h:Aff (diffR a j k) (arm a j k) X Y Z S U)
  {l:Fin 3} (hy:Rel (Y/Z) ((wN.ev a (ρ*orient a j k))^l.val))
  (hx:Cl (val w.D) X 1 1):l=0:=by
 obtain ⟨_,q⟩:=exactOrZero (val w.D) h.ny
 obtain ⟨_,r⟩:=exactOrZero (val w.D) h.nz
 have g:=free_of (q.div r) (h.at_two w.diff2.2 w.diff2.1 hx q r)
 exact w.wD.trivial (g.rewrite hy (pow_ne_zero _ (w.u.eigN wN (by decide)).nz))
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Mod47 Lc
variable {F K:Type} [Field F] [CharZero F] [Field K] {v:Pl F}
variable {a j k ρ X Y Z S U δ r b:F} {τ:F ≃+* F}
lemma lc_inv {x:F} (h:LC v x) (hx:x≠0):LC v (x⁻¹):=
 h.other (by rw [mul_inv_cancel₀ hx,one_pow]) one_ne_zero
lemma fortyY (g:Spot v K τ ρ) (a:F):
  Red g.t (yM.ev a ρ) (g.c.ev ⟨36,30⟩):=by
 have d:(14:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 14) (by decide)
 have h:=(Red.num g.t 13).neg.sub ((Red.three _).mul g.rho)
 have d':Red g.t 14 14:=by simpa using Red.num g.t 14
 norm_num only [Nat.cast_ofNat] at h
 apply h.solve d' d
 ·norm_num [Ref.ev,yM,Vec.ev];ring
 ·norm_num [Base.ev];linear_combination (11+9*g.c.b)*g.c.zero
lemma fortyW (g:Spot v K τ ρ) (ha:Red g.t a 38) (hb:Hi v b 0):
  Red g.t (wN.ev a b) (-1):=by
 have d:(308:K)≠0:=by simpa only [g.c.num,Nat.cast_ofNat] using g.c.nz (x:=n 308) (by decide)
 have d':Red g.t 308 308:=by simpa using Red.num g.t 308
 have hB:Red g.t b (g.t.red b):=⟨hb,rfl⟩
 have h:=((Red.num g.t 72457).neg.add ((Red.num g.t 64746).mul ha)).sub
  ((Red.num g.t 26433).mul (ha.pow 2))
 have q:=((Red.num g.t 12831).neg.add ((Red.num g.t 11442).mul ha)).sub
  ((Red.num g.t 4635).mul (ha.pow 2))
 norm_num only [Nat.cast_ofNat] at h q
 apply (h.add (hB.mul q)).solve d' d
 ·norm_num [Ref.ev,wN,Vec.ev];ring
 ·linear_combination (761299+133425*g.t.red b)*g.c.zero
lemma at_forty (g:Spot v K τ ρ) (ha:Red g.t a 38) (hb:Hi v b 0)
  (h:Aff δ r X Y Z S U)
  {i l:Fin 3} (hx:Rel X ((yM.ev a ρ)^i.val)) (hy:Rel (Y/Z) ((wN.ev a b)^l.val))
  (hz:LC v Z):i=0:=by
 have hw:=(fortyW g ha hb).pow l.val
 have hY:=hy.symm.lc (hw.lc (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  ⟨(-1:K)^l.val,by rw [pow_right_comm];norm_num⟩)
 have hX:=lc_mul hY (lc_inv (lc_ratio h hz) (div_ne_zero (div_ne_zero h.ny h.nz) h.nx))
 rw [show Y/Z*(Y/Z/X)⁻¹=X by field_simp [h.nx,h.ny,h.nz]] at hX
 have e:=((fortyY g a).pow i.val).lc_cube (hx.lc hX)
 fin_cases i
 ·rfl
 ·change ∃ z,z^3=(g.c.ev ⟨36,30⟩)^1 at e
  rw [pow_one] at e
  exact (g.c.noncube (by decide) (by decide) e).elim
 ·change ∃ z,z^3=(g.c.ev ⟨36,30⟩)^2 at e
  rw [←g.c.sq] at e
  exact (g.c.noncube (by decide) (by decide) e).elim
end
end C3D.Ar
namespace C3D.Ar
open Lc
variable {F K:Type} [Field F] [CharZero F] [Field K] {v:Pl F}
variable {t:Screen v K} {x y z d:F} {b c:K} {n:ℤ}
structure LogC (t:Screen v K) (d x:F) (c:K):Prop where
 unit:At v x 0
 coeff:Red t ((x^26-1)/d) c
lemma LogC.eq (h:LogC t d x b) (g:LogC t d x c):b=c:=h.coeff.eq g.coeff
lemma LogC.near (h:LogC t d x b) (hd:Hi v d 1) (hn:d≠0):
  Red t (x^26) 1:=by
 have e:=(h.coeff.mul (Red.of_high t hd)).add (Red.one t)
 rw [div_mul_cancel₀ _ hn,sub_add_cancel,mul_zero,zero_add] at e
 exact e
lemma LogC.mul (h:LogC t d x b) (g:LogC t d y c)
  (hd:Hi v d 1) (hn:d≠0):LogC t d (x*y) (b+c):=by
 refine ⟨h.unit.mul g.unit,?_⟩
 have he:=(h.coeff.mul (g.near hd hn)).add g.coeff
 rw [mul_one] at he
 exact he.of_eq (by rw [mul_pow];ring)
lemma LogC.div (h:LogC t d x b) (g:LogC t d y c)
  (hd:Hi v d 1) (hn:d≠0):LogC t d (x/y) (b-c):=by
 refine ⟨h.unit.div g.unit,?_⟩
 apply (h.coeff.sub g.coeff).solve (g.near hd hn) one_ne_zero _ (mul_one _)
 rw [div_pow];have:=g.unit.nz;field_simp;ring
lemma LogC.pow (h:LogC t d x b) (hd:Hi v d 1) (hn:d≠0) (r:ℕ):
  LogC t d (x^r) (r*b):=by
 induction r with
 | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact ⟨At.one _,by simpa using Red.zero t⟩
 | succ r hr =>
  rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact hr.mul h hd hn
lemma log_close (h:Cl v x 1 3) (hd:At v d n) (hn:n≤2) (t:Screen v K):
  LogC t d x 0:=by
 have hu:=h.unit (At.one _) (by decide)
 have hh:=h.of_pow hu.ge (At.one v).ge 26
 rw [one_pow] at hh
 exact ⟨hu,Red.of_high _ ((hh.high.div hd).mono (by omega))⟩
lemma log_cube (h3:At v 3 2) (ht:∀ z:K,z^27=z)
  (hx:At v x 0) (hd:At v d n) (hn:n≤2) (t:Screen v K):
  LogC t d (x^3) 0:=by
 have r:Red t x (t.red x):=⟨hx.ge,rfl⟩
 have hr:(t.red x)^26=1:=mul_right_cancel₀ (r.ne hx)
  (by rw [←pow_succ,one_mul];exact ht _)
 have hc:=((r.pow 26).change hr).close (Red.one _)
 have h:Cl v ((x^3)^26) 1 3:=by
  have u:=((hx.pow 26).change (by norm_num:(↑(26:ℕ):ℤ)*0=0))
  exact ((hc.high.pow 3).add (((h3.ge.mul u.ge).mul hc.high).mono (by norm_num))).approx
   (by rw [pow_right_comm x];ring)
 have H:=h.high.div hd
 exact ⟨(hx.pow 3).change (by norm_num),Red.of_high _ (H.mono (by omega))⟩
lemma log_transfer (h3:At v 3 2) (ht:∀ z:K,z^27=z)
  (hx:At v x 0) (hd:At v d n) (hn:1≤ n) (hn':n≤2)
  (he:Rel x y) (hy:LogC t d y c):LogC t d x c:=by
 obtain ⟨u,hu,rfl⟩:=he
 obtain ⟨k,hk⟩:=exactOrZero v hu
 have m:=hx.eq (hy.unit.mul (hk.pow 3))
 have h:=log_cube h3 ht (hk.change (by norm_num at m;omega:k=0)) hd hn' t
 simpa only [add_zero] using hy.mul h (hd.ge.mono hn) hd.nz
end C3D.Ar
namespace C3D.Ar
open Lc
variable {F K:Type} [Field F] [CharZero F] [Field K] {v:Pl F}
variable {t:Screen v K} {a ρ x y d:F} {A:K} {r q:Duo}
structure Sample (t:Screen v K) (a ρ:F) (A:K):Prop where
 fa:root a
 fr:ρ^2= -3
 ht:At v 3 2
 hr:At v ρ 1
 ra:Red t a A
 ua:At v a 0
def Fit (v:Pl F) (a ρ x:F) (r:Duo):=Cl v x (r.ev a ρ) 3
namespace Sample
lemma vec (h:Sample t a ρ A) (r:Vec):Red t (r.ev a) (r.ev A):=by
 have c (n:ℤ):Red t (n:F) (n:K):=by
  cases n with
  | ofNat n => simpa using Red.num t n
  | negSucc n => simpa using (Red.num t (n+1)).neg
 exact ((c r.i).add ((c r.j).mul h.ra)).add ((c r.k).mul (h.ra.pow 2))
lemma high (h:Sample t a ρ A) (r:Duo):Hi v (r.ev a ρ) 0:=
 (h.vec r.l).high.add ((h.hr.ge.mul (h.vec r.r).high).base (by decide))
lemma mod (h:Sample t a ρ A) (r:Vec) (e:r.ok=true):Hi v (r.ev a) 4:=by
 simp only [Vec.ok,Bool.and_eq_true,beq_iff_eq] at e
 have g {i:ℤ} (hi:i%9=0):Hi v (i:F) 4:=by
  obtain ⟨m,em⟩:=Int.dvd_of_emod_eq_zero hi
  rw [em,Int.cast_mul,Int.cast_ofNat,show (9:F)=3*3 by norm_num]
  exact (h.ht.ge.mul h.ht.ge).mul (Hi.int _ _)
 exact ((g e.1.1).add ((g e.1.2).mul h.ra.high)).add ((g e.2).mul (h.ra.pow 2).high)
lemma check (h:Sample t a ρ A) (e:r.eq q=true):
  Cl v (r.ev a ρ) (q.ev a ρ) 3:=by
 rw [Duo.eq,Bool.and_eq_true] at e
 exact ((h.mod _ e.1).plus (h.hr.ge.mul (h.mod _ e.2)) (by decide) (by decide)).approx
  (by simp only [Duo.ev,Vec.sub];ring)
lemma fit_high (h:Sample t a ρ A) (f:Fit v a ρ x r):Hi v x 0:=
 (((show Cl v x _ 3 from f).high.base (by decide)).add (h.high r)).of_eq (by ring)
lemma fit_mul (h:Sample t a ρ A) (f:Fit v a ρ x r) (g:Fit v a ρ y q):
  Fit v a ρ (x*y) (r*q):=by
 rw [Fit,Duo.mul h.fa h.fr]
 exact Cl.mul f g (h.fit_high f) (h.high q)
lemma fit_sub (h:Sample t a ρ A) (f:Fit v a ρ x r) (g:Fit v a ρ y q):
  Fit v a ρ (x-y) (r-q):=by
 rw [Fit,Duo.sub];exact Cl.sub f g
lemma fit_add (h:Sample t a ρ A) (f:Fit v a ρ x r) (g:Fit v a ρ y q):
  Fit v a ρ (x+y) (r+q):=by
 rw [Fit,Duo.add];exact Cl.add f g
lemma fit_num (h:Sample t a ρ A) (n:ℤ):Fit v a ρ n (Duo.num n):=by
 rw [Fit,Duo.const];apply Cl.refl
lemma fit_a (h:Sample t a ρ A):Fit v a ρ a Duo.arg:=by
 rw [Fit,Duo.var];apply Cl.refl
lemma fit_ram (h:Sample t a ρ A):Fit v a ρ ρ Duo.ram:=by
 rw [Fit,Duo.rad];apply Cl.refl
lemma solve (h:Sample t a ρ A) {z:F} {b:Duo}
  (f:Fit v a ρ x r) (g:Fit v a ρ y q) (hy:At v y 0)
  (e:z*y=x) (eq:(b*q).eq r=true):Fit v a ρ z b:=by
 have m:=h.check eq
 rw [Duo.mul h.fa h.fr] at m
 have n:=Cl.trans f (m.symm.trans (Cl.left (Cl.symm g) (h.high b)))
 exact n.high.of_factor (by rw [sub_mul,e]) hy (by decide)
lemma fit_unit (h:Sample t a ρ A) (f:Fit v a ρ x r) (e:r.l.ev A≠0):At v x 0:=by
 have hn:=(h.vec r.l).unit e
 exact Cl.atVal f (hn.add (h.hr.ge.mul (h.vec r.r).high) (by decide)) (by decide)
lemma read (h:Sample t a ρ A) (r:Duo):Red t (r.ev a ρ) (r.l.ev A):=by
 have g:=(h.vec r.l).add ((Red.of_high t h.hr.ge).mul (h.vec r.r))
 rwa [zero_mul,add_zero] at g
lemma log_eval (h:Sample t a ρ A) (f:Fit v a ρ x r) {n:ℤ}
  (hd:At v d n) (hn:1≤ n) (hm:n≤2) (hd':Fit v a ρ d q)
  (b:Duo) (he:r.power.eq (Duo.num 1+q*b)=true):LogC t d x (b.l.ev A):=by
 have hw:=h.check he
 rw [Duo.pow h.fa h.fr,Duo.add,Duo.mul h.fa h.fr,Duo.const,Int.cast_one] at hw
 have hx:=(Cl.of_pow f (h.fit_high f) (h.high r) 26).trans hw
 have hc:Cl v (x^26) (1+d*b.ev a ρ) 3:=
  hx.trans ((Cl.refl _ _ 3).add (Cl.right (Cl.symm hd') (h.read b).high))
 have hh:=(hc.high.div hd).mono (by omega:1≤3-n)
 have H:Cl v ((x^26-1)/d) (b.ev a ρ) 1:=hh.approx (by have:=hd.nz;field_simp;ring)
 have ha:=(h.read b).high
 have hv:=(Red.of_high t H).add (h.read b)
 rw [sub_add_cancel,zero_add] at hv
 refine ⟨?_,hv⟩
 have hu:=hc.unit ((At.one _).add (hd.ge.mul ha) (by omega)) (by decide)
 obtain ⟨i,hi⟩:=exactOrZero v (show x≠0 by intro e;apply hu.nz;rw [e];norm_num)
 have eq:=hu.eq (hi.pow 26);norm_num at eq;exact hi.change (by omega)
end Sample
end C3D.Ar
namespace C3D.Ar
open Lc
variable {F K:Type} [Field F] [CharZero F] [Field K] {v:Pl F}
variable {t:Screen v K} {a j k ρ x y d:F} {A:K} {r q:Duo}
lemma Sample.scalar (h:Sample t a ρ A) (s:Vec):
  Fit v a ρ (s.ev a) ⟨s,Vec.num 0⟩:=by
 simp only [Fit,Duo.ev,Vec.const,Int.cast_zero,mul_zero,add_zero];apply Cl.refl
lemma Sample.atRef (h:Sample t a ρ A) (hh:Fit v a ρ d q)
  (u:Ref) (hd:At v (u.d:F) 0)
  (e:(r*Duo.num u.d).eq (⟨u.P,Vec.num 0⟩+q*⟨u.Q,Vec.num 0⟩)=true):
  Fit v a ρ (u.ev a d) r:=
 h.solve (h.fit_add (h.scalar _) (h.fit_mul hh (h.scalar _))) (h.fit_num _) hd (div_mul_cancel₀ _ hd.nz) e
lemma Sample.atInt (h:Sample t a ρ A) [CharP K 3] {n:ℤ} (hn:¬(3:ℤ)∣n):
  At v (n:F) 0:=by
 have g:=h.vec (Vec.num n);rw [Vec.const,Vec.const] at g
 exact g.unit (by intro he;have:=(CharP.intCast_eq_zero_iff K 3 n).mp he;exact hn this)
def aj:Duo:=⟨⟨4,3,2⟩,Vec.num 0⟩
def ak:Duo:=⟨⟨1,5,7⟩,Vec.num 0⟩
lemma Sample.num (h:Sample t a ρ A) (n:ℕ):Fit v a ρ n (Duo.num n):=by
 simpa only [Int.cast_natCast] using h.fit_num n
lemma Sample.lifts (h:Sample t a ρ A) (u:Triplet a j k) (hd:Cl v (orient a j k) 4 3):
  Fit v a ρ j aj∧Fit v a ρ k ak:=by
 let g:=3*a^2-10*a+9
 have hg:Fit v a ρ g ⟨⟨9,-10,3⟩,Vec.num 0⟩:=by
  have H:=h.scalar ⟨9,-10,3⟩
  rw [show Vec.ev a ⟨9,-10,3⟩=g by simp [Vec.ev,g];ring] at H;exact H
 have hu:At v g 0:=by
  have e:Cl v g (-a) 1:=by
   have q:Hi v (a^2-3*a+3) 0:=
    ((h.ra.high.mul h.ra.high).sub ((h.ht.ge.base (by decide)).mul h.ra.high)).add
     (h.ht.ge.base (by decide)) |>.of_eq (by ring)
   exact ((h.ht.ge.mul q).mono (by decide:(1:ℤ)≤2+0)).approx (by dsimp [g];ring)
  exact e.unit h.ua.neg (by decide)
 have f2:Fit v a ρ 2 (Duo.num 2):=by simpa using h.num 2
 have f5:Fit v a ρ 5 (Duo.num 5):=by simpa using h.num 5
 have fd:Fit v a ρ (orient a j k) (Duo.num 4):=by
  rw [Fit,Duo.const,Int.cast_ofNat];exact hd
 have H:2*orient a j k=g*(j-k):=by
  have he:(a-j)*(a-k)=g:=by dsimp [g];linear_combination u.middle-2*a*u.sum
  unfold orient;rw [he];ring
 have hj:Fit v a ρ j aj:=h.solve (h.fit_add (h.fit_mul (h.fit_sub f5 h.fit_a) hg)
   (h.fit_mul f2 fd)) (h.fit_mul f2 hg) (h.ht.two.mul hu)
   (by linear_combination g*u.sum-H) (by decide)
 refine ⟨hj,?_⟩
 have hk:=h.fit_sub (h.fit_sub f5 h.fit_a) hj
 rw [show 5-a-j=k by linear_combination -u.sum] at hk
 exact Cl.trans hk (h.check (by decide))
end C3D.Ar
namespace C3D.Ar
open Lc
variable {F K:Type} [Field F] [CharZero F] [Field K] [CharP K 3] {v:Pl F}
variable {t:Screen v K} {a ρ D:F} {A:K}
lemma LogC.change {d x:F} {b c:K} (h:LogC t d x b) (he:b=c):
  LogC t d x c:=⟨h.unit,h.coeff.change he⟩
set_option maxHeartbeats 1000000 in
lemma Sample.log_dz (h:Sample t a ρ A):
  LogC t ρ (dz.ev a ρ) (1):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef h.fit_ram dz (h.atInt (by decide)) (r:=⟨⟨4,0,0⟩,⟨5,0,0⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨4,0,0⟩,⟨-1,0,0⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (1)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_epsM (h:Sample t a ρ A):
  LogC t ρ (epsM.ev a ρ) (-A^2-A-1):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef h.fit_ram epsM (h.atInt (by decide)) (r:=⟨⟨7,0,6⟩,⟨1,7,4⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨8,2,5⟩,⟨-2,0,-2⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (2*A^2+A+3)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_prM (h:Sample t a ρ A):
  LogC t ρ (prM.ev a ρ) (A^2-A):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef h.fit_ram prM (h.atInt (by decide)) (r:=⟨⟨1,3,3⟩,⟨3,4,8⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨6,5,1⟩,⟨0,-1,-1⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (2*A+2)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_yM (h:Sample t a ρ A):
  LogC t ρ (yM.ev a ρ) (0):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef h.fit_ram yM (h.atInt (by decide)) (r:=⟨⟨1,0,0⟩,⟨3,0,0⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨6,0,0⟩,⟨0,0,0⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (2)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_epsN (h:Sample t a ρ A) (hd:Fit v a ρ D (Duo.num 4)):
  LogC t ρ (epsN.ev a (ρ*D)) (-A^2+A-1):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef (h.fit_mul h.fit_ram hd) epsN (h.atInt (by decide)) (r:=⟨⟨4,6,0⟩,⟨7,8,1⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨2,1,8⟩,⟨-1,-2,0⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (3*A^2+1)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_etaN (h:Sample t a ρ A) (hd:Fit v a ρ D (Duo.num 4)):
  LogC t ρ (etaN.ev a (ρ*D)) (1):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef (h.fit_mul h.fit_ram hd) etaN (h.atInt (by decide)) (r:=⟨⟨4,0,0⟩,⟨8,6,6⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨1,3,3⟩,⟨-1,0,0⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (A^2+A)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_prN (h:Sample t a ρ A) (hd:Fit v a ρ D (Duo.num 4)):
  LogC t ρ (prN.ev a (ρ*D)) (-A^2-A+1):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef (h.fit_mul h.fit_ram hd) prN (h.atInt (by decide)) (r:=⟨⟨7,6,3⟩,⟨8,1,4⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨1,8,5⟩,⟨-2,-2,-1⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (2*A^2+3*A)*hc
set_option maxHeartbeats 1000000 in
lemma Sample.log_wN (h:Sample t a ρ A) (hd:Fit v a ρ D (Duo.num 4)):
  LogC t ρ (wN.ev a (ρ*D)) (0):=by
 have hc:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have hf:=h.atRef (h.fit_mul h.fit_ram hd) wN (h.atInt (by decide)) (r:=⟨⟨1,0,0⟩,⟨6,6,0⟩⟩) (by decide +kernel)
 apply (h.log_eval hf h.hr (by decide) (by decide) h.fit_ram ⟨⟨3,3,0⟩,⟨0,0,0⟩⟩ (by decide +kernel)).change
 simp only [Vec.ev];push_cast
 linear_combination (A+1)*hc
end C3D.Ar
namespace C3D.Ar
open Lc
variable {F K:Type} [Field F] [CharZero F] [Field K] [CharP K 3] {v:Pl F}
variable {t:Screen v K} {a j k ρ D:F} {A:K}
lemma Sample.three (h:Sample t a ρ A):Fit v a ρ 3 (Duo.num 3):=by
 simpa using h.num 3
lemma Sample.division (h:Sample t a ρ A) {x y:F} {r q b:Duo}
  (f:Fit v a ρ x r) (g:Fit v a ρ y q) (hy:At v y 0) (e:(b*q).eq r=true):
  Fit v a ρ (x/y) b:=h.solve f g hy (div_mul_cancel₀ _ hy.nz) e
set_option maxHeartbeats 1000000 in
lemma Sample.log_a0 (h:Sample t a ρ A):
  LogC t 3 (a-2) (1):=by
 have f:=h.fit_sub h.fit_a (h.fit_num 2)
 norm_num only [Int.cast_ofNat] at f
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨1,0,0⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_a1 (h:Sample t a ρ A):
  LogC t 3 (a-1) (-A^2+A+1):=by
 have f:=h.fit_sub h.fit_a (h.fit_num 1)
 norm_num only [Int.cast_one] at f
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨1,1,-1⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_a2 (h:Sample t a ρ A):
  LogC t 3 (a) (A^2):=by
 have f:=h.fit_a
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨0,0,1⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_a3 (h:Sample t a ρ A) (hj:Fit v a ρ j aj) (hk:Fit v a ρ k ak):
  LogC t 3 (j*k) (1-A^2):=by
 have f:=h.fit_mul hj hk
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨1,0,-1⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_a4 (h:Sample t a ρ A):
  LogC t 3 (a^2-4*a+6) (-A):=by
 have f:=h.fit_add (h.fit_sub (h.fit_mul h.fit_a h.fit_a) (h.fit_mul (h.fit_num 4) h.fit_a)) (h.fit_num 6)
 rw [Int.cast_ofNat,Int.cast_ofNat,←sq] at f
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨0,-1,0⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_t0 (h:Sample t a ρ A) (hd:Fit v a ρ D (Duo.num 4)):
  LogC t 3 (tauU.ev a D) (A^2+A-1):=by
 have f:=h.atRef hd tauU (h.atInt (by decide)) (r:=⟨⟨2,4,1⟩,Vec.num 0⟩) (by decide +kernel)
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨-1,1,1⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_t1 (h:Sample t a ρ A) (hj:Fit v a ρ j aj) (hk:Fit v a ρ k ak) (hu:At v k 0):
  LogC t 3 (j/k) (-A^2-A-1):=by
 have f:=h.division hj hk hu (b:=⟨⟨5,6,2⟩,Vec.num 0⟩) (by decide +kernel)
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨-1,-1,-1⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_t2 (h:Sample t a ρ A) (hj:Fit v a ρ j aj) (hk:Fit v a ρ k ak) (hu:At v (a-k) 0):
  LogC t 3 ((a-j)/(a-k)) (-1):=by
 have f:=h.division (h.fit_sub h.fit_a hj) (h.fit_sub h.fit_a hk) hu (b:=⟨⟨4,6,4⟩,Vec.num 0⟩) (by decide +kernel)
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨-1,0,0⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
set_option maxHeartbeats 1000000 in
lemma Sample.log_ex (h:Sample t a ρ A) (hj:Fit v a ρ j aj) (hk:Fit v a ρ k ak):
  LogC t 3 (-4*((j-k)/a)^2) (-A^2+A-1):=by
 have d:=h.division (h.fit_sub hj hk) h.fit_a h.ua (b:=⟨⟨7,7,3⟩,Vec.num 0⟩) (by decide +kernel)
 have f:=h.fit_mul (h.fit_num (-4)) (h.fit_mul d d)
 rw [Int.cast_neg,Int.cast_ofNat,←sq] at f
 apply (h.log_eval f h.ht (by decide) (by decide) h.three ⟨⟨-1,1,-1⟩,Vec.num 0⟩ (by decide +kernel)).change
 simp [Vec.ev] <;> ring
end C3D.Ar
namespace C3D.Ar
section
variable {K:Type} [Field K] [CharP K 3] {A:K}
lemma independent (h:root A) (pow:∀ z:K,z^27=z) (i j k:ℤ)
  (he:(i:K)+j*A+k*A^2=0):3∣i∧3∣j∧3∣k:=by
 let f:=frobenius K 3
 have h3:(3:K)=0:=by simpa using CharP.cast_eq_zero K 3
 have neq:f A≠A:=by
  intro e
  change A^3=A at e
  have g:A*(A-1)*(A+1)=0:=by linear_combination e
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at g
  unfold root at h
  rcases g with (r|r)|r <;> rw [r] at h <;> apply one_ne_zero (α:=K)
  ·linear_combination -h-2*h3
  ·linear_combination h+h3
  ·linear_combination -h-7*h3
 have d:f (f A)≠A:=by
  intro e;apply neq
  have g:f (f (f A))=A:=by change ((A^3)^3)^3=A;rw [←pow_mul,←pow_mul];exact pow A
  rwa [e] at g
 have e:=congrArg f he
 simp only [map_add,map_mul,map_intCast,map_pow,map_zero] at e
 have e':=congrArg f e
 simp only [map_add,map_mul,map_intCast,map_pow,map_zero] at e'
 have p:=mul_left_cancel₀ (sub_ne_zero.mpr neq)
  (show (f A-A)*((j:K)+k*(A+f A))=(f A-A)*0 by linear_combination e-he)
 have q:=mul_left_cancel₀ (sub_ne_zero.mpr d)
  (show (f (f A)-A)*((j:K)+k*(A+f (f A)))=(f (f A)-A)*0 by linear_combination e'-he)
 have hk:=mul_right_cancel₀ (sub_ne_zero.mpr (show f (f A)≠f A from fun l => neq (f.injective l)))
  (show (k:K)*(f (f A)-f A)=0*(f (f A)-f A) by linear_combination q-p)
 rw [hk,zero_mul,add_zero] at p
 rw [hk,p,zero_mul,zero_mul,add_zero,add_zero] at he
 exact ⟨(CharP.intCast_eq_zero_iff K 3 i).mp he,(CharP.intCast_eq_zero_iff K 3 j).mp p,
  (CharP.intCast_eq_zero_iff K 3 k).mp hk⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F K:Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field K] [CharP K 3]
variable {a j k ρ D x y:F} {v:Pl F} {r:Screen v K} {A b c:K}
structure Probe (r:Screen v K) (a ρ D:F) (A:K):Prop extends Sample r a ρ A where
 liftD:Fit v a ρ D (Duo.num 4)
 rootA:root A
 power:∀ z:K,z^27=z
namespace Probe
variable (p:Probe r a ρ D A)
include p
lemma compare {d:F} {n:ℤ} (hd:At v d n) (l:1≤ n) (u:n≤2)
  (h:LogC r d x b) (g:LogC r d y c) (e:Rel x y)
  (i j k:ℤ) (e':b-c=(i:K)+j*A+k*A^2):3∣i∧3∣j∧3∣k:=
 independent p.rootA p.power i j k
  (e'.symm.trans (sub_eq_zero.mpr (h.eq (log_transfer p.ht p.power h.unit hd l u e g))))
lemma la (i:Ix):LogC r 3 (genA a i) (i.1.val:K):=by
 simpa [genA] using p.log_a0.pow (p.ht.ge.mono (by decide)) p.ht.nz i.1.val
lemma ll (i:Ix):LogC r 3 (genL a D i) (i.2.1.val*(A^2+A-1)):=
 (p.log_t0 p.liftD).pow (p.ht.ge.mono (by decide)) p.ht.nz _
lemma lm (i:Ix):LogC r ρ (genM a ρ i)
  (i.2.2.1.val*1+i.2.2.2.1.val*(-A^2-A-1)):=
 (p.log_dz.pow p.hr.ge p.hr.nz _).mul (p.log_epsM.pow p.hr.ge p.hr.nz _) p.hr.ge p.hr.nz
lemma ln (i:Ix):LogC r ρ (genN a (ρ*D) i)
  (i.2.2.2.2.1.val*(-A^2+A-1)+i.2.2.2.2.2.val*1):=
 ((p.log_epsN p.liftD).pow p.hr.ge p.hr.nz _).mul
  ((p.log_etaN p.liftD).pow p.hr.ge p.hr.nz _) p.hr.ge p.hr.nz
lemma injA (i j:Ix) (e:Rel (genA a i) (genA a j)):i.1=j.1:=by
 have H:=p.compare p.ht (by decide) (by decide) (p.la i) (p.la j) e
  (i.1.val-(j.1.val:ℤ)) 0 0 (by simp)
 omega
lemma injL (i j:Ix) (e:Rel (genL a D i) (genL a D j)):i.2.1=j.2.1:=by
 let d:ℤ:=i.2.1.val-(j.2.1.val:ℤ)
 have H:=p.compare p.ht (by decide) (by decide) (p.ll i) (p.ll j) e
  (-d) d d (by dsimp [d];push_cast;ring)
 dsimp [d] at H;omega
lemma injM (i j:Ix) (e:Rel (genM a ρ i) (genM a ρ j)):
  i.2.2.1=j.2.2.1∧i.2.2.2.1=j.2.2.2.1:=by
 let l:ℤ:=i.2.2.1.val-(j.2.2.1.val:ℤ)
 let d:ℤ:=i.2.2.2.1.val-(j.2.2.2.1.val:ℤ)
 have H:=p.compare p.hr (by decide) (by decide) (p.lm i) (p.lm j) e
  (l-d) (-d) (-d) (by dsimp [l,d];push_cast;ring)
 dsimp [l,d] at H;constructor <;> omega
lemma injN (i j:Ix) (e:Rel (genN a (ρ*D) i) (genN a (ρ*D) j)):
  i.2.2.2.2.1=j.2.2.2.2.1∧i.2.2.2.2.2=j.2.2.2.2.2:=by
 let l:ℤ:=i.2.2.2.2.1.val-(j.2.2.2.2.1.val:ℤ)
 let d:ℤ:=i.2.2.2.2.2.val-(j.2.2.2.2.2.val:ℤ)
 have H:=p.compare p.hr (by decide) (by decide) (p.ln i) (p.ln j) e
  (d-l) l (-l) (by dsimp [l,d];push_cast;ring)
 dsimp [l,d] at H;constructor <;> omega
end Probe
variable {s t g:F ≃ₐ[ℚ] F} [IsPrincipalIdealRing (𝓞 F)]
lemma System.basis (u:System a j k ρ s t g) (p:Probe r a ρ (orient a j k) A)
  {i l:Bool} (h:Eig s t i l x) (hu:Unram x):
  ∃ m:Ix,Rel x (if l then (if i then genN a (ρ*orient a j k) m else genM a ρ m)
   else (if i then genL a (orient a j k) m else genA a m)):=by
 have L (m n:Ix) (he:Rel (unitGen a ρ (orient a j k) m) (unitGen a ρ (orient a j k) n)):
   m=n:=by
  obtain ⟨a',l',m',n'⟩:=(u.pack m).separate (u.pack n) he
  obtain ⟨z,q⟩:=p.injM m n m'
  obtain ⟨r',t'⟩:=p.injN m n n'
  exact Prod.ext (p.injA m n a') (Prod.ext (p.injL m n l')
   (Prod.ext z (Prod.ext q (Prod.ext r' t'))))
 obtain ⟨m,hm⟩:=exhaust u.rank5 _ (by simp [Ix]) u.codeU L hu h.nz
 exact ⟨m,h.ident.symm.trans ((hm.part s t i l).trans ((u.pack m).pick i l))⟩
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F K:Type} [Field F] [NumberField F] [IsGalois ℚ F] [IsPrincipalIdealRing (𝓞 F)]
 [Field K] [CharP K 3]
variable {a j k ρ x y:F} {v:Pl F} {r:Screen v K} {A:K} {s t c:F ≃ₐ[ℚ] F}

-- 用模 9 的局部展开区分单位类，再在 7 和 11 上方比较赋值。
structure Scan (r:Screen v K) (a j k ρ:F) (A:K):Prop extends Probe r a ρ (orient a j k) A where
 fj:Fit v a ρ j aj
 fk:Fit v a ρ k ak
 uk:At v k 0
 uak:At v (a-k) 0
namespace Scan
variable (p:Scan r a j k ρ A)
include p
lemma span (u:System a j k ρ s t c):Span s t a ρ (orient a j k):=by
 constructor
 ·intro x h g
  obtain ⟨i,hi⟩:=u.basis p.toProbe h g
  exact ⟨i.1,hi⟩
 ·intro x h g
  obtain ⟨i,hi⟩:=u.basis p.toProbe h g
  exact ⟨i.2.1,hi⟩
 ·intro x h g
  obtain ⟨i,hi⟩:=u.basis p.toProbe h g
  exact ⟨i.2.2.1,i.2.2.2.1,hi⟩
 ·intro x h g
  obtain ⟨i,hi⟩:=u.basis p.toProbe h g
  exact ⟨i.2.2.2.2.1,i.2.2.2.2.2,hi⟩
lemma logA (q n l m i:Fin 3):
  LogC r 3 (groupA a j k q n l m i)
   (q.val*1+n.val*(-A^2+A+1)+l.val*A^2+m.val*(1-A^2)+i.val*(-A)):=by
 have h:=p.ht.ge.mono (by decide:(1:ℤ)≤2)
 have e:=p.ht.nz
 exact ((((p.log_a0.pow h e _).mul (p.log_a1.pow h e _) h e).mul
  (p.log_a2.pow h e _) h e).mul ((p.log_a3 p.fj p.fk).pow h e _) h e).mul (p.log_a4.pow h e _) h e
lemma logL (q n l:Fin 3):
  LogC r 3 (groupL a j k q n l)
   (q.val*(A^2+A-1)+n.val*(-A^2-A-1)+l.val*(-1)):=by
 have h:=p.ht.ge.mono (by decide:(1:ℤ)≤2)
 have e:=p.ht.nz
 exact (((p.log_t0 p.liftD).pow h e _).mul ((p.log_t1 p.fj p.fk p.uk).pow h e _) h e).mul
  ((p.log_t2 p.fj p.fk p.uak).pow h e _) h e
lemma logM (q n l m:Fin 3):
  LogC r ρ (groupM a ρ q n l m)
   (q.val*1+n.val*(-A^2-A-1)+l.val*(A^2-A)+m.val*0):=by
 have h:=p.hr.ge
 have e:=p.hr.nz
 exact (((p.log_dz.pow h e _).mul (p.log_epsM.pow h e _) h e).mul
  (p.log_prM.pow h e _) h e).mul (p.log_yM.pow h e _) h e
lemma logN (q n l m:Fin 3):
  LogC r ρ (groupN a (ρ*orient a j k) q n l m)
   (q.val*(-A^2+A-1)+n.val*1+l.val*(-A^2-A+1)+m.val*0):=by
 have h:=p.hr.ge
 have e:=p.hr.nz
 exact ((((p.log_epsN p.liftD).pow h e _).mul ((p.log_etaN p.liftD).pow h e _) h e).mul
  ((p.log_prN p.liftD).pow h e _) h e).mul ((p.log_wN p.liftD).pow h e _) h e
lemma testA {q n l m i:Fin 3} (h:Rel x (groupA a j k q n l m i)) (hx:Cl v x 1 3):
  3∣(q.val:ℤ)+n.val+m.val∧n=i∧3∣(l.val:ℤ)-n.val-m.val:=by
 have g:=p.compare p.ht (by decide) (by decide) (p.logA q n l m i)
  (log_close hx p.ht (by decide) _) h.symm ((q.val:ℤ)+n.val+m.val)
  ((n.val:ℤ)-i.val) ((l.val:ℤ)-n.val-m.val) (by push_cast;ring)
 exact ⟨g.1,by omega,g.2.2⟩
lemma testL {q n l:Fin 3} (h:Rel x (groupL a j k q n l)) (hx:Cl v x 1 3):
  q=n∧n=l:=by
 have g:=p.compare p.ht (by decide) (by decide) (p.logL q n l)
  (log_close hx p.ht (by decide) _) h.symm (-(q.val:ℤ)-n.val-l.val)
  ((q.val:ℤ)-n.val) ((q.val:ℤ)-n.val) (by push_cast;ring)
 constructor <;> omega
lemma testM {q n l m:Fin 3} (h:Rel x (groupM a ρ q n l m)) (hx:Cl v x 1 3):
  Rel x ((yM.ev a ρ)^m.val):=by
 have g:=p.compare p.hr (by decide) (by decide) (p.logM q n l m)
  (log_close hx p.hr (by decide) _) h.symm ((q.val:ℤ)-n.val)
  (-(n.val:ℤ)-l.val) ((l.val:ℤ)-n.val) (by push_cast;ring)
 have f:q=0∧n=0∧l=0:=by refine ⟨?_,?_,?_⟩ <;> omega
 simpa [groupM,f.1,f.2.1,f.2.2] using h
lemma testN {q n l m:Fin 3} (h:Rel x (groupN a (ρ*orient a j k) q n l m)) (hx:Cl v x 1 3):
  Rel x ((wN.ev a (ρ*orient a j k))^m.val):=by
 have g:=p.compare p.hr (by decide) (by decide) (p.logN q n l m)
  (log_close hx p.hr (by decide) _) h.symm (-(q.val:ℤ)+n.val+l.val)
  ((q.val:ℤ)-l.val) (-(q.val:ℤ)-l.val) (by push_cast;ring)
 have f:q=0∧n=0∧l=0:=by refine ⟨?_,?_,?_⟩ <;> omega
 simpa [groupN,f.1,f.2.1,f.2.2] using h
lemma testEx {q n l:Fin 3} (h:Rel x (groupL a j k q n l))
  (hx:Cl v x (4*diffR a j k^4/(cent a j k^2-diffR a j k^2)) 4)
  (hd:At v (diffR a j k) 0) (hh:At v (cent a j k) 2):False:=by
 have hu:At v (cent a j k^2-diffR a j k^2) 0:=
  ((hd.pow 2).neg.add (hh.pow 2).ge (by decide)).of_eq (by ring)
 have hc:Cl v x (-4*diffR a j k^2) 3:=by
  refine (hx.mono (by decide)).trans ?_
  have m:=(p.ht.four.ge.mul (hd.pow 2).ge).mul (hh.pow 2).ge
  exact (m.div hu).mono (by decide:(3:ℤ)≤0+↑(2:ℕ)*0+↑(2:ℕ)*2-0) |>.approx
   (by field_simp [hu.nz];ring)
 have he:=p.log_ex p.fj p.fk
 have H:LogC r 3 x (-A^2+A-1):=by
  have f:=hc.unit he.unit (by decide)
  have g:=(hc.of_pow f.ge he.unit.ge 26).high.div p.ht
  have m:=(Red.of_high r (g.mono (by decide))).add he.coeff
  rw [zero_add] at m
  exact ⟨f,m.of_eq (by unfold diffR;ring)⟩
 have g:=p.compare p.ht (by decide) (by decide) (p.logL q n l) H h.symm
  (-(q.val:ℤ)-n.val-l.val+1) ((q.val:ℤ)-n.val-1) ((q.val:ℤ)-n.val+1) (by push_cast;ring)
 omega
end Scan
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F K:Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field K] [CharP K 3]
variable {a j k ρ x y z:F} {v:Pl F} {r:Screen v K} {A:K}
lemma Rel.recip (h:Rel x (y^2)) (hy:y≠0):Rel y (x^2):=by
 apply Rel.trans _ (h.symm.pow 2)
 exact ⟨y⁻¹,inv_ne_zero hy,by field_simp⟩
lemma Rel.flatten (h:Rel y x) (hy:At v y 0) (hx:Cl v x 1 4):
  ∃ z:F,Cl v (z^3) y 4:=by
 obtain ⟨z,hz,rfl⟩:=h
 have hu:=hx.unit (At.one _) (by decide)
 obtain ⟨i,hi⟩:=exactOrZero v hz
 have he:=hy.eq (hu.mul (hi.pow 3))
 have h:=hx.right ((hi.pow 3).ge.base (by norm_num at he ⊢;omega))
 exact ⟨z,by simpa using h.symm⟩
lemma deep_contra (h:Sample r a ρ A) (nr:NoRoot v (a+1))
  (e:Cl v (z^3) (1+ρ^3*(a+1)) 4):False:=by
 have hg:=h.ra.high.add (At.one _).ge
 have hh:Cl v (z^3) 1 3:=
  (e.mono (by decide)).trans (((h.hr.pow 3).ge.mul hg).approx (by ring))
 have hc:=cube_congr (x:=z) h.ht (At.one _) (by rw [one_pow];exact hh.mono (by decide))
 let u:=(z-1)/ρ
 have hu:Hi v u 0:=hc.high.div h.hr
 have eq:z=1+ρ*u:=by dsimp [u];rw [mul_div_cancel₀ _ h.hr.nz];ring
 have hf:Hi v (3*ρ^2*u^2) 4:=(h.ht.ge.mul (h.hr.pow 2).ge).mul (hu.pow 2)
 apply nr u hu
 exact (e.high.sub hf).of_factor (by rw [eq];linear_combination -ρ*u*h.fr) (h.hr.pow 3) (by decide)
namespace Scan
variable (p:Scan r a j k ρ A)
include p
lemma wclose:Cl v (wN.ev a (ρ*orient a j k)) (1+ρ^3*(a+1)) 4:=by
 have hd:=p.liftD
 rw [Fit,Duo.const,Int.cast_ofNat] at hd
 have m:=p.atInt (n:=308) (by decide)
 norm_num only [Int.cast_ofNat] at m
 let H:=Vec.ev a ⟨-8085,7194,-2937⟩
 let L:=Vec.ev a ⟨4277,-3814,1545⟩
 let T:=Vec.ev a ⟨5600,-5188,2060⟩
 have e:Hi v (3^2*H) 4:=(p.ht.pow 2).ge.mul (Vec.high _ p.ra.high)
 have f:Hi v ((orient a j k-4)*L+3*T) 1:=
  (hd.high.mul (Vec.high _ p.ra.high)).plus (p.ht.ge.mul (Vec.high _ p.ra.high)) (by decide) (by decide)
 apply (e.add ((p.hr.pow 3).ge.mul f)).of_factor _ m (by decide)
 have hl:4*L-308*(a+1)=3*T:=by norm_num [L,T,Vec.ev];ring
 have g:wN.ev a (ρ*orient a j k)*308=308+3^2*H+ρ^3*orient a j k*L:=by
  rw [pow_succ ρ 2,p.fr]
  norm_num [wN,Ref.ev,Vec.ev,L,H];ring
 linear_combination g+ρ^3*hl
lemma deep {m:Fin 3} (h:Rel x ((wN.ev a (ρ*orient a j k))^m.val))
  (hx:Cl v x 1 4):m=0:=by
 have hn:NoRoot v (a+1):=
  trace_contra p.power (p.ra.add (Red.one _)) (by rw [(trace_a p.rootA).1];exact neg_ne_zero.mpr one_ne_zero)
 have hu:=(p.log_wN p.liftD).unit
 by_contra h0
 have H:∃ z:F,Cl v (z^3) (wN.ev a (ρ*orient a j k)) 4:=by
  rcases show m.val=1∨m.val=2 by omega with l|l
  ·rw [l,pow_one] at h;exact h.symm.flatten hu hx
  ·rw [l] at h
   exact (h.recip hu.nz).flatten hu (by
    simpa using hx.of_pow (hx.unit (At.one _) (by decide)).ge (At.one _).ge 2)
 obtain ⟨z,hz⟩:=H
 exact deep_contra p.toSample hn (hz.trans p.wclose)
lemma shifted {m:Fin 3} (h:Rel x ((yM.ev a ρ)^m.val)):ShiftCube ρ x:=by
 have f:(yM.ev a ρ)*(1-ρ^3)=1+ρ^3:=by
  rw [pow_succ ρ 2,p.fr]
  norm_num [Ref.ev,yM,Vec.ev]
  linear_combination (-9/14)*p.fr
 have e:=p.log_yM.unit.nz
 obtain ⟨u,_,hu⟩:=h
 rw [hu]
 fin_cases m
 ·exact ⟨0,.inl rfl,u,by simp⟩
 ·refine ⟨1,.inr (.inl rfl),u,?_⟩
  simp only [Fin.val_mk,pow_one,mul_one]
  linear_combination u^3*f
 ·refine ⟨-1,.inr (.inr rfl),yM.ev a ρ*u,?_⟩
  simp only [Fin.val_mk]
  linear_combination -(yM.ev a ρ)^2*u^3*f
end Scan
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
variable {a j k ρ x:F} {s t c:F ≃ₐ[ℚ] F} {P:Pt F}
local instance selectF (P:Pt F):Field (Res P):=quotientField P
lemma choose_sign (h:At (val P) 3 2) (e:x^2= -11):
  Cl (val P) x 4 3∨Cl (val P) (-x) 4 3:=by
 by_cases z:x-4=0
 ·exact .inl (by rw [Cl,z];exact Hi.zero _ _)
 obtain ⟨i,hi⟩:=exactOrZero (val P) z
 rcases le_or_gt 3 i with h'|h'
 ·exact .inl (hi.ge.mono h')
 exact .inr ((h.pow 3).ge.of_factor (by linear_combination -e) hi (by norm_num;omega))
lemma System.choose3 (u:System a j k ρ s t c):
  ∃ P:Pt F,Above P 3∧Cl (val P) (orient a j k) 4 3:=by
 obtain ⟨P,h⟩:=exists_above F (p:=3) (by decide)
 have h3:At (val P) 3 2:=by simpa using (u.at3 h).1.ord
 rcases choose_sign h3 u.disc with hd|hd
 ·exact ⟨P,h,hd⟩
 exact ⟨pull s P,h.of_pull s,by rw [close_pull,u.os,map_ofNat];exact hd⟩
lemma System.scan (u:System a j k ρ s t c) (h:Above P 3) [CharP (Res P) 3]
  (hd:Cl (val P) (orient a j k) 4 3):
  ∃ A,Scan (screen P) a j k ρ A:=by
 obtain ⟨m,_,_,hr,_⟩:=u.at3 h
 obtain ⟨A,ha,hA⟩:=u.first_red P
 obtain ⟨qa,_,qk⟩:=u.units (by simpa using h.other (by decide) (n:=7) (by decide):At (val P) 7 0)
 have h3:At (val P) 3 2:=by simpa using m.ord
 have b:Sample (screen P) a ρ A:=⟨u.first,u.sq,h3,hr,ha,qa⟩
 obtain ⟨hj,hk⟩:=b.lifts u.toTriplet hd
 refine ⟨A,⟨⟨b,?_,hA,m.power⟩,hj,hk,qk,?_⟩⟩
 ·rw [Fit,Duo.const,Int.cast_ofNat];exact hd
 ·exact (u.sep h3.two (by simpa using h.other (by decide) (n:=11) (by decide))).2.1
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField Mod47
open scoped NumberField
variable {F K:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
 [Field K] [CharP K 3]
variable {a j k ρ x y X Y Z S U:F} {s t c:F ≃ₐ[ℚ] F}
variable {v:Pl F} {r:Screen v K} {A:K}
lemma Rel.isCube (h:Rel x 1):Cube x:=by
 obtain ⟨u,_,e⟩:=h
 exact ⟨u,by simpa using e.symm⟩
lemma Rel.cube0 {i:Fin 3} (h:Rel x (y^i.val)) (e:i=0):Cube x:=by
 rw [e,Fin.val_zero,pow_zero] at h;exact h.isCube
lemma Rel.exception (hx:x≠0) (hy:y≠0) (h:Cube (x/y)∨Cube (x*y)):
  Rel x y∨Rel x (y^2):=by
 rcases h with ⟨u,hu⟩|⟨u,hu⟩
 ·have hn:u≠0:=fun e => div_ne_zero hx hy (by rw [←hu,e];ring)
  exact .inl ⟨u,hn,by rw [hu];field_simp⟩
 ·have hn:u≠0:=fun e => mul_ne_zero hx hy (by rw [←hu,e];ring)
  exact .inr ⟨u/y,div_ne_zero hn hy,by rw [div_pow,hu];field_simp⟩
namespace Grid
variable (w:Grid a j k ρ s t c) (p:Scan r a j k ρ A)
include w p
lemma alpha (h:Aff (diffR a j k) (arm a j k) X Y Z S U)
  (e:Eig s t false false X) (f:Eig s t true false (Y/Z))
  (hx:Cl v X 1 3) (hy:Cl v (Y/Z) 1 3):Cube X∧Cube (Y/Z):=by
 have b:=p.span w.u
 obtain ⟨ha,hb⟩:=bounded_aff w.u.toTriplet h
 obtain ⟨q,n,l,m,i,g⟩:=w.repA b e ha (w.simple11 h)
 obtain ⟨r',n',l',g'⟩:=w.repL b f hb
 obtain ⟨h1,h2,h3⟩:=p.testA g hx
 obtain ⟨h4,h5⟩:=p.testL g' hy
 subst n;subst r';subst n'
 obtain ⟨a',b'⟩:=w.alphaEnd h g g' h1 h3
 exact ⟨a'.isCube,b'.isCube⟩
lemma beta (h:Aff (diffR a j k) (arm a j k) X Y Z S U)
  (e:Eig s t false true X) (f:Eig s t true true (Y/Z))
  (hx:Cl v X 1 3) (hy:Cl v (Y/Z) 1 3):
  ∃ i l:Fin 3,Rel X ((yM.ev a ρ)^i.val)∧
   Rel (Y/Z) ((wN.ev a (ρ*orient a j k))^l.val)∧(i=0↔l=0):=by
 have b:=p.span w.u
 obtain ⟨ha,hb⟩:=bounded_aff w.u.toTriplet h
 obtain ⟨q,n,l,m,g⟩:=w.repM b e ha
 obtain ⟨q',n',l',m',g'⟩:=w.repN b f hb
 have u:=p.testM g hx
 have u':=p.testN g' hy
 exact ⟨m,m',u,u',w.beta_zero h u u'⟩
lemma exception (h:Aff (diffR a j k) (arm a j k) X Y Z S U)
  (e:Eig s t true false (Y/Z)) (hd:At v (diffR a j k) 0) (hh:At v (cent a j k) 2)
  (he:Cube (x/(Y/Z))∨Cube (x*(Y/Z)))
  (hx:Cl v x (4*diffR a j k^4/(cent a j k^2-diffR a j k^2)) 4):False:=by
 have hu:At v (cent a j k^2-diffR a j k^2) 0:=
  ((hd.pow 2).neg.add (hh.pow 2).ge (by decide)).of_eq (by ring)
 have hn:=(hx.unit ((p.ht.four.mul (hd.pow 4)).div hu) (by decide)).nz
 have b:=p.span w.u
 have g:=(bounded_aff w.u.toTriplet h).2
 rcases Rel.exception hn e.nz he with h'|h'
 ·obtain ⟨_,_,_,q⟩:=w.repL b e g
  exact p.testEx (h'.trans q) hx hd hh
 ·obtain ⟨_,_,_,q⟩:=w.repL b (e.pow 2) (g.pow 2)
  exact p.testEx (h'.trans q) hx hd hh
end Grid
end
end C3D.Ar
namespace C3D.Ar
noncomputable section
open Lc NumberField Mod47
open scoped NumberField
variable {F K:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [IsGalois ℚ F]
 [Field K]
variable {a j k ρ:F} {s t c:F ≃ₐ[ℚ] F} {P W:Pt F}
local instance svF (P:Pt F):Field (Res P):=quotientField P
set_option maxHeartbeats 1200000 in
lemma Grid.sieves (w:Grid a j k ρ s t c) (h:Above P 3)
  (hd:Cl (val P) (orient a j k) 4 3)
  {g:Spot (val W) K t.toRingEquiv ρ} (ha:Red g.t a 38):
  Sieve s.toRingEquiv t.toRingEquiv (val P) (cent a j k) (diffR a j k) ρ∧
  EndSieve s.toRingEquiv t.toRingEquiv (val P) (val w.D) (val W) (cent a j k) (diffR a j k):=by
 haveI:=h.char (by decide)
 have u:=w.u
 obtain ⟨A,p⟩:=u.scan h hd
 obtain ⟨_,_,_,q,d,n,l⟩:=three_screen u.toTower h (u.at3 h).1
 constructor
 ·have sy:Symmetry s.toRingEquiv t.toRingEquiv (diffR a j k) ρ:=by
   refine ⟨?_,?_,u.sr,u.tr⟩
   ·change s ((j-k)/a)= -((j-k)/a)
    rw [map_div₀,map_sub,u.sj,u.sk,u.sa];ring
   ·change t ((j-k)/a)=(j-k)/a
    rw [map_div₀,map_sub,u.tj,u.tk,u.ta]
  refine ⟨sy,⟨u.ss_apply,u.tt_apply,fun x => (u.ts_apply x).symm⟩,p.ht,q,d,p.hr,u.sq,
   fun {x} {i} e hv => (u.at3 h).2.2.2.2 e hv,n,fun {z} => l z,?_,?_⟩
  ·intro X Y Z S U b aff sx tx sy' ty hx hy
   have ex:Eig s t false b X:=⟨aff.nx,sx,tx⟩
   have ey:Eig s t true b (Y/Z):=⟨div_ne_zero aff.ny aff.nz,sy',ty⟩
   cases b
   ·have R:=w.alpha p aff ex ey hx hy
    refine ⟨?_,fun _ _ => R⟩
    obtain ⟨z,hz⟩:=R.1
    exact ⟨0,.inl rfl,z,by simp [hz]⟩
   ·obtain ⟨i,m,f,f',e⟩:=w.beta p aff ex ey hx hy
    refine ⟨p.shifted f,fun _ h' => ?_⟩
    have hm:=p.deep f' h'
    exact ⟨f.cube0 (e.mpr hm),f'.cube0 hm⟩
  ·intro X Y Z S U x aff sy' ty he hx
   exact w.exception p aff ⟨div_ne_zero aff.ny aff.nz,sy',ty⟩ q d he hx
 ·intro X Y Z S U aff sx tx sy ty hx hy
  obtain ⟨i,m,f,f',e⟩:=w.beta p aff ⟨aff.nx,sx,tx⟩ ⟨div_ne_zero aff.ny aff.nz,sy,ty⟩ hx hy
  by_cases hm:m=0
  ·exact .inl (f'.cube0 hm)
  have hb:Hi (val W) (ρ*orient a j k) 0:=by
   apply Hi.of_square (i:=0) _ (by omega)
   rw [u.sqN];simpa using Hi.int (val W) 33
  exact .inr ⟨fun hv => hm (w.atD aff f' hv),fun hz => hm (e.mp (at_forty g ha hb aff f f' hz))⟩
end
end C3D.Ar
open C3D C3D.Ar C3D.Lc in
set_option maxHeartbeats 1500000 in
theorem OMA.solution:type_of% @OMA.S_oeis_a245621.main:=by
 obtain ⟨F,f,nf,gal,a₀,j₀,k₀,ρ,e⟩:=a_field
 obtain ⟨a,j,k,s,t,c,u⟩:=system_exists e
 haveI:=u.pid
 obtain ⟨P,hP,hd⟩:=u.choose3
 obtain ⟨D,hD⟩:=exists_above F (p:=2) (by decide)
 obtain ⟨L,hL,lk,la,lj,lp,ls⟩:=u.seven
 obtain ⟨J,hJ,jk,ja,jj,jp,js,jt⟩:=u.eleven
 let w:Grid a j k ρ s t c:=⟨u,D,L,J,hD,hL,lk,la,lj,lp,ls,hJ,jk,ja,jj,jp,js,jt⟩
 obtain ⟨W,hW,wa,wj,wk⟩:=u.pick47
 letI:Field (Res W):=quotientField W
 letI:Field (Res (pull c W)):=quotientField (pull c W)
 obtain ⟨g,g',m,m',r⟩:=rows u hW wa wj wk
 have ra:Red g.t a 38:=by simpa [Mod47.mainRow] using m.ra
 obtain ⟨sv,es⟩:=w.sieves hP hd (g:=g) ra
 have data:Data s.toRingEquiv t.toRingEquiv a j k ρ:=
  ⟨u.sum,u.prod,u.middle,⟨u.sa,u.ta⟩,u.sj,u.sk,u.tj,u.tk,u.sr,u.tr,u.sq⟩
 obtain ⟨ha,hj,hk,_⟩:=three_screen u.toTower hP (u.at3 hP).1
 obtain ⟨d,_,hc,hx,hy'⟩:=u.at2 hD
 have dy:Dyadic s.toRingEquiv t.toRingEquiv (val D) a j k:=by
  refine ⟨by simpa using d.ord,hx,hy',c.toRingEquiv,u.ca,u.cj,u.tc_apply,?_⟩
  intro x h
  change Cl _ (c x) _ _
  simpa using (stable_close hc).mpr h
 have sh:=short_done sv es dy m m' r ha rfl
 exact finish data sv ha hj hk sh
