import OMAStatements.S_mo_445277
import Mathlib

/-!
四个否定结论的证明只用整环上的下降和有限域中的计算。
记 W 为三次本原单位根，T³ = W，L = 1 - W。
先在 E = ℤ[W] 中分解立方和，再在 C = ℤ[T] 中分解相对范数。
两次提取立方后，剩下的条件是一个三元三次式 F 在本原向量上为零。
最后的十个三次式把这样的零点送到一个立方类。用七个六次恒等式
和三个线性组合验证这个立方类，再用模 π 的计算排除它。
-/

open OMA.S_mo_445277

namespace Eisen445277

-- 坐标取自上游 mo-445277.R1.H4，在原方程中直接验算。
theorem positive : cubeSum (0,53) := by
  refine ⟨((-35245697:ℚ)/10125882,(-22860616:ℚ)/5062941),
    ((-381172:ℚ)/5062941,(-14721037:ℚ)/3375294),?_⟩
  ext <;> norm_num [cubePair]

theorem least {α : Type} (f : α → ℤ) (s : α → Prop) (h : ∃ x, s x)
    (hn : ∀ x, 0 ≤ f x) : ∃ x, s x ∧ ∀ y, s y → f x ≤ f y := by
  classical
  have hh : ∃ n : ℕ, ∃ x, s x ∧ (f x).toNat = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec hh
  refine ⟨x,hx,fun y hy => ?_⟩
  have hmin := Nat.find_min' hh (m := (f y).toNat) ⟨y,hy,rfl⟩
  have := hn y
  omega

theorem pid {R : Type} [CommRing R] (N : R → ℤ) (hn : ∀ x, 0 ≤ N x)
    (div : ∀ x y, y ≠ 0 → ∃ q, N (x-y*q) < N y) : IsPrincipalIdealRing R where
  principal I := by
    by_cases h : ∃ x : R, x ∈ I ∧ x ≠ 0
    · obtain ⟨y,⟨hy,yn⟩,m⟩ := least N _ h hn
      refine ⟨y,Submodule.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · obtain ⟨q,hq⟩ := div x y yn
        apply Ideal.mem_span_singleton.mpr
        exact ⟨q,sub_eq_zero.mp (by
          by_contra hne
          exact (m _ ⟨I.sub_mem hx (I.mul_mem_right q hy),hne⟩).not_gt hq)⟩
      · obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hx
        exact I.mul_mem_right q hy
    · push Not at h
      have he : I = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        exact (Submodule.mem_bot _).mpr (h x hx)
      rw [he]
      infer_instance

structure E where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace E
theorem eq {x y : E} (h : x.a = y.a) (g : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance : Zero E := ⟨⟨0,0⟩⟩
instance : One E := ⟨⟨1,0⟩⟩
instance : Add E := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Neg E := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Mul E := ⟨fun x y => ⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩⟩
@[simp] theorem zero_a : (0:E).a = 0 := rfl
@[simp] theorem zero_b : (0:E).b = 0 := rfl
@[simp] theorem one_a : (1:E).a = 1 := rfl
@[simp] theorem one_b : (1:E).b = 0 := rfl
@[simp] theorem add_a (x y : E) : (x+y).a = x.a+y.a := rfl
@[simp] theorem add_b (x y : E) : (x+y).b = x.b+y.b := rfl
@[simp] theorem neg_a (x : E) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : E) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : E) : (x*y).a = x.a*y.a-x.b*y.b := rfl
@[simp] theorem mul_b (x y : E) : (x*y).b = x.a*y.b+x.b*y.a-x.b*y.b := rfl

instance : CommRing E := CommRing.ofMinimalAxioms
  (by intros; apply eq <;> simp <;> ring)
  (by intros; apply eq <;> simp)
  (by intros; apply eq <;> simp)
  (by intros; apply eq <;> simp <;> ring)
  (by intros; apply eq <;> simp <;> ring)
  (by intros; apply eq <;> simp)
  (by intros; apply eq <;> simp <;> ring)

@[simp] theorem sub_a (x y : E) : (x-y).a = x.a-y.a := rfl
@[simp] theorem sub_b (x y : E) : (x-y).b = x.b-y.b := rfl

def N (x : E) := x.a^2-x.a*x.b+x.b^2
def bar (x : E) : E := ⟨x.a-x.b,-x.b⟩
def W : E := ⟨0,1⟩
def L := 1-W
theorem w3 : W^3=1 := by decide
theorem w2 : W^2 = -1-W := by decide
theorem n0 : N 0 = 0 := by decide
theorem n1 : N 1 = 1 := by decide
theorem nm (x y : E) : N (x*y) = N x * N y := by simp only [N,mul_a,mul_b]; ring
theorem nn (x : E) : 0 ≤ N x := by
  unfold N
  nlinarith [sq_nonneg (x.a-x.b), sq_nonneg x.a,sq_nonneg x.b]
theorem nz {x : E} : N x = 0 ↔ x = 0 := by
  constructor
  · unfold N
    intro h
    apply eq <;> simp only [zero_a,zero_b] <;>
      nlinarith [sq_nonneg (x.a-x.b),sq_nonneg x.a,sq_nonneg x.b]
  · rintro rfl; exact n0
instance : Nontrivial E := ⟨0,1,by decide⟩
instance : NoZeroDivisors E := ⟨by
  intro x y h
  simpa only [nm,mul_eq_zero,nz] using (congrArg N h).trans n0⟩
instance : IsDomain E := NoZeroDivisors.to_isDomain _

theorem np {x : E} (hx : x ≠ 0) : 0 < N x := lt_of_le_of_ne (nn x) (mt (nz.mp ∘ Eq.symm) hx)
theorem nb (x : E) : x * bar x = ⟨N x,0⟩ := by
  apply eq <;> simp [bar,N] <;> ring

-- 六边形基本域。边界上达到最大距离时，记录第二个最近点。
set_option maxHeartbeats 2000000 in
theorem fit (x : E) (m : ℤ) (hm : 0 < m) :
    ∃ q q' : E, q ≠ q' ∧ 3*N (x-⟨m,0⟩*q) ≤ m^2 ∧
      (3*N (x-⟨m,0⟩*q) = m^2 → 3*N (x-⟨m,0⟩*q') ≤ m^2) := by
  let r (q : E) := x-⟨m,0⟩*q
  obtain ⟨q,_,hq⟩ := least (fun q => N (r q)) (fun _ => True) ⟨0,trivial⟩ (fun q => nn _)
  by_cases h : 3*N (r q) < m^2
  · exact ⟨q,q+1,by simp,h.le,fun g => (h.ne g).elim⟩
  have hall (d : E) : N (r q) ≤ N (r q-⟨m,0⟩*d) := by
    rw [show r q-⟨m,0⟩*d = r (q+d) by unfold r; ring]
    exact hq _ trivial
  suffices hh : ∃ d : E, d ≠ 0 ∧ 3*N (r q-⟨m,0⟩*d) ≤ m^2 by
    obtain ⟨d,hd,hb⟩ := hh
    have he : r q-⟨m,0⟩*d = r (q+d) := by unfold r; ring
    rw [he] at hb
    exact ⟨q,q+d,by simpa using hd,by change 3*N (r q) ≤ _; linarith [hq (q+d) trivial],fun _ => hb⟩
  have hel : ∀ u v : ℤ, ¬3*(u^2-u*v+v^2) < m^2 →
      (∀ d : E, N ⟨u,v⟩ ≤ N (⟨u,v⟩-⟨m,0⟩*d)) →
      ∃ d : E, d ≠ 0 ∧ 3*N (⟨u,v⟩-⟨m,0⟩*d) ≤ m^2 := by
    intro u v h hl
    have hh : ∀ a b : ℤ, 0 ≤ b → b ≤ a → ¬3*(a^2-a*b+b^2) < m^2 →
        m ≤ 2*a-b ∨ m ≤ a+b := by
      intro a b hb ha hk
      by_contra! h'
      rcases le_total (2*b) a with ht|ht
      · nlinarith [mul_nonneg (show 0 ≤ a+b by omega) (sub_nonneg.mpr ht), mul_pos (sub_pos.mpr h'.1)
           (show 0 < m+(2*a-b) by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ 2*a-b by omega) (sub_nonneg.mpr ht),
          mul_pos (sub_pos.mpr h'.2) (show 0 < m+(a+b) by omega)]
    have key : m ≤ 2*u-v ∨ m ≤ u+v ∨ m ≤ 2*v-u ∨ m ≤ v-2*u ∨ m ≤ -u-v ∨ m ≤ u-2*v := by
      rcases le_total u v with huv|huv <;> rcases le_total u 0 with hu|hu <;>
        rcases le_total v 0 with hv|hv
      all_goals first
        | have := hh u v (by omega) (by omega) (by linarith); omega
        | have := hh v u (by omega) (by omega) (by linarith); omega
        | have := hh (-u) (-v) (by omega) (by omega) (by linarith); omega
        | have := hh (-v) (-u) (by omega) (by omega) (by linarith); omega
        | have := hh (u-v) u (by omega) (by omega) (by linarith); omega
        | have := hh (v-u) v (by omega) (by omega) (by linarith); omega
    have upper (d : E) : N ⟨u,v⟩ ≤ N (⟨u,v⟩-⟨m,0⟩*d) := hl d
    have bounds : 2*u-v ≤ m ∧ u+v ≤ m ∧ 2*v-u ≤ m ∧ v-2*u ≤ m ∧ -u-v ≤ m ∧ u-2*v ≤ m := by
      have k0 := upper ⟨1,0⟩
      have k1 := upper ⟨1,1⟩
      have k2 := upper ⟨0,1⟩
      have k3 := upper ⟨-1,0⟩
      have k4 := upper ⟨-1,-1⟩
      have k5 := upper ⟨0,-1⟩
      simp only [N, sub_a, sub_b, mul_a, mul_b] at k0 k1 k2 k3 k4 k5
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hm <;> linarith
    have hn : 3*(u^2-u*v+v^2) ≤ m^2 := by
      have hex : ∀ a b : ℤ, 0 ≤ b → b ≤ a → 2*a-b ≤ m → a+b ≤ m →
          3*(a^2-a*b+b^2) ≤ m^2 := by
        intro a b hb ha hc hd
        rcases le_total (2*b) a with ht|ht
        · nlinarith [mul_nonneg (show 0 ≤ a+b by omega) (sub_nonneg.mpr ht),
            mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ m+(2*a-b) by omega)]
        · nlinarith [mul_nonneg (show 0 ≤ 2*a-b by omega) (sub_nonneg.mpr ht),
            mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ m+(a+b) by omega)]
      rcases le_total u v with huv|huv <;> rcases le_total u 0 with hu|hu <;>
        rcases le_total v 0 with hv|hv
      all_goals first
        | have := hex u v (by omega) (by omega) (by omega) (by omega); linarith
        | have := hex v u (by omega) (by omega) (by omega) (by omega); linarith
        | have := hex (-u) (-v) (by omega) (by omega) (by omega) (by omega); linarith
        | have := hex (-v) (-u) (by omega) (by omega) (by omega) (by omega); linarith
        | have := hex (u-v) u (by omega) (by omega) (by omega) (by omega); linarith
        | have := hex (v-u) v (by omega) (by omega) (by omega) (by omega); linarith
    rcases key with k|k|k|k|k|k
    · refine ⟨⟨1,0⟩,by decide,?_⟩
      simp only [N,sub_a,sub_b,mul_a,mul_b]
      linarith [mul_le_mul_of_nonneg_left k hm.le]
    · refine ⟨⟨1,1⟩,by decide,?_⟩
      simp only [N,sub_a,sub_b,mul_a,mul_b]
      linarith [mul_le_mul_of_nonneg_left k hm.le]
    · refine ⟨⟨0,1⟩,by decide,?_⟩
      simp only [N,sub_a,sub_b,mul_a,mul_b]
      linarith [mul_le_mul_of_nonneg_left k hm.le]
    · refine ⟨⟨-1,0⟩,by decide,?_⟩
      simp only [N,sub_a,sub_b,mul_a,mul_b]
      linarith [mul_le_mul_of_nonneg_left k hm.le]
    · refine ⟨⟨-1,-1⟩,by decide,?_⟩
      simp only [N,sub_a,sub_b,mul_a,mul_b]
      linarith [mul_le_mul_of_nonneg_left k hm.le]
    · refine ⟨⟨0,-1⟩,by decide,?_⟩
      simp only [N,sub_a,sub_b,mul_a,mul_b]
      linarith [mul_le_mul_of_nonneg_left k hm.le]
  exact hel _ _ h hall

instance : IsPrincipalIdealRing E := by
  apply pid N nn
  intro x y hy
  obtain ⟨q,_,_,h,_⟩ := fit (x*bar y) (N y) (np hy)
  refine ⟨q,?_⟩
  rw [← nb,show x*bar y-y*bar y*q = (x-y*q)*bar y by ring,nm] at h
  have hn : N (bar y) = N y := by simp [N,bar]; ring
  rw [hn] at h
  apply lt_of_mul_lt_mul_right _ (np hy).le
  nlinarith [np hy]

theorem nunit {x : E} : IsUnit x ↔ N x = 1 := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (hx.dvd : x ∣ 1)
    have h := congrArg N hy
    rw [n1,nm] at h
    have hp := np hx.ne_zero
    have hy' : 0 < N y := by nlinarith [nn y]
    nlinarith
  · intro h
    exact isUnit_iff_dvd_one.mpr ⟨bar x,by rw [nb,h]; rfl⟩

theorem units {x : E} (h : IsUnit x) :
    x = 1 ∨ x = -1 ∨ x = W ∨ x = -W ∨ x = W^2 ∨ x = -(W^2) := by
  rw [nunit,N] at h
  have ha : x.a^2 ≤ 1 := by nlinarith [sq_nonneg (2*x.b-x.a)]
  have hb : x.b^2 ≤ 1 := by nlinarith [sq_nonneg (2*x.a-x.b)]
  have ha' : -1 ≤ x.a ∧ x.a ≤ 1 := by constructor <;> nlinarith
  have hb' : -1 ≤ x.b ∧ x.b ≤ 1 := by constructor <;> nlinarith
  obtain ⟨a,b⟩ := x
  simp only at h ha' hb'
  obtain ⟨ha1,ha2⟩ := ha'
  obtain ⟨hb1,hb2⟩ := hb'
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at h

end E
open E

structure C where
  x : E
  y : E
  z : E
  deriving DecidableEq

namespace C
theorem eq {p q : C} (h : p.x = q.x) (g : p.y = q.y) (f : p.z = q.z) : p = q := by
  cases p; cases q; simp_all

instance : Zero C := ⟨⟨0,0,0⟩⟩
instance : One C := ⟨⟨1,0,0⟩⟩
instance : Add C := ⟨fun p q => ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩⟩
instance : Neg C := ⟨fun p => ⟨-p.x,-p.y,-p.z⟩⟩
instance : Mul C := ⟨fun p q => ⟨p.x*q.x+W*(p.z*q.y+p.y*q.z),
  p.x*q.y+p.y*q.x+W*p.z*q.z,p.x*q.z+p.z*q.x+p.y*q.y⟩⟩
@[simp] theorem zero_x : (0:C).x = 0 := rfl
@[simp] theorem one_x : (1:C).x = 1 := rfl
@[simp] theorem add_x (p q : C) : (p+q:C).x = p.x+q.x := rfl
@[simp] theorem neg_x (p : C) : (-p:C).x = -p.x := rfl
@[simp] theorem mul_x (p q : C) : (p*q:C).x = p.x*q.x+W*(p.z*q.y+p.y*q.z) := rfl
@[simp] theorem zero_y : (0:C).y = 0 := rfl
@[simp] theorem one_y : (1:C).y = 0 := rfl
@[simp] theorem add_y (p q : C) : (p+q:C).y = p.y+q.y := rfl
@[simp] theorem neg_y (p : C) : (-p:C).y = -p.y := rfl
@[simp] theorem mul_y (p q : C) : (p*q:C).y = p.x*q.y+p.y*q.x+W*p.z*q.z := rfl
@[simp] theorem zero_z : (0:C).z = 0 := rfl
@[simp] theorem one_z : (1:C).z = 0 := rfl
@[simp] theorem add_z (p q : C) : (p+q:C).z = p.z+q.z := rfl
@[simp] theorem neg_z (p : C) : (-p:C).z = -p.z := rfl
@[simp] theorem mul_z (p q : C) : (p*q:C).z = p.x*q.z+p.z*q.x+p.y*q.y := rfl
instance : CommRing C := CommRing.ofMinimalAxioms
  (by intros; apply eq <;> simp <;> ring)
  (by intros; apply eq <;> simp)
  (by intros; apply eq <;> simp)
  (by intros; apply eq <;> simp <;> ring)
  (by intros; apply eq <;> simp <;> ring)
  (by intros; apply eq <;> simp)
  (by intros; apply eq <;> simp <;> ring)
@[simp] theorem sub_x (p q : C) : (p-q).x = p.x-q.x := rfl
@[simp] theorem sub_y (p q : C) : (p-q).y = p.y-q.y := rfl
@[simp] theorem sub_z (p q : C) : (p-q).z = p.z-q.z := rfl

-- I 是自然嵌入，S 把 T 送到 WT，D 是相对范数。
def I (a : E) : C := ⟨a,0,0⟩
def T : C := ⟨0,1,0⟩
def U : C := 1+T
def V : C := 1+T^2
def S (p : C) : C := ⟨p.x,W*p.y,W^2*p.z⟩
def D (p : C) := p.x^3 + W*p.y^3 + W^2*p.z^3 - (1+1+1)*W*p.x*p.y*p.z
def norm (p : C) := N (D p)
theorem im (a b : E) : I (a*b) = I a * I b := by apply eq <;> simp [I]
theorem ia (a b : E) : I (a+b) = I a + I b := by apply eq <;> simp [I]
theorem ip (a : E) (k : ℕ) : I (a^k) = (I a)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih => rw [pow_succ,im,ih,pow_succ]
theorem inj {a b : E} (h : I a = I b) : a = b := congrArg C.x h
theorem sm (p q : C) : S (p*q) = S p * S q := by
  apply eq <;> simp only [S,mul_x,mul_y,mul_z]
  · linear_combination -W*(p.z*q.y+p.y*q.z)*w3
  · linear_combination -W^2*p.z*q.z*w3
  · ring
theorem ss (p : C) : S (S (S p)) = p := by
  apply eq <;> simp only [S]
  · linear_combination p.y*w3
  · linear_combination (W^3+1)*p.z*w3
theorem dprod (p : C) : p * S p * S (S p) = I (D p) := by
  apply eq <;> simp only [S,I,D,mul_x,mul_y,mul_z] <;>
    have h : W^2 + W + 1 = 0 := by rw [w2]; ring
  · linear_combination (W^6*p.z^3 - W^5*p.z^3 + W^4*p.x*p.y*p.z + W^3*(p.x*p.y*p.z + p.z^3) + W^2*(-2*p.x*p.y*p.z + p.y^3 - p.z^3) + W*(3*p.x*p.y*p.z - p.y^3)) * h
  · linear_combination (W^5*p.x*p.z^2 + W^4*(-p.x*p.z^2 + p.y^2*p.z) + W^3*p.x*p.z^2 + p.x^2*p.y) * h
  · linear_combination (W^5*p.y*p.z^2 + W^2*p.x^2*p.z + W*(-p.x^2*p.z + p.x*p.y^2) + p.x^2*p.z) * h
theorem dm (p q : C) : D (p*q) = D p * D q := by
  apply inj
  rw [im,← dprod,← dprod,← dprod,sm,sm]
  ring
theorem nmp (p q : C) : norm (p*q) = norm p * norm q := by rw [norm,dm,nm]; rfl
theorem ni (a : E) : norm (I a) = N a ^ 3 := by
  simp [norm,I,D,pow_succ,nm]

-- size 与 corr 分别是 p 乘复共轭后的常数项和 T 的系数。
def size (p : C) := N p.x + N p.y + N p.z
def corr (p : C) := p.y*bar p.x + p.z*bar p.y + W^2*p.x*bar p.z
def cn (p : C) : C := ⟨bar p.x,W^2*bar p.z,W^2*bar p.y⟩
def trace (a : E) := 2*a.a-a.b

theorem size_nn (p : C) : 0 ≤ size p := add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
theorem size_eq (p : C) : size p = 0 ↔ p = 0 := by
  constructor
  · unfold size
    intro h
    have := nn p.x
    have := nn p.y
    have := nn p.z
    apply eq <;> apply nz.mp <;> omega
  · rintro rfl; decide

theorem corr_prod (p : C) :
    p * cn p = ⟨⟨size p,0⟩,corr p,W^2*bar (corr p)⟩ := by
  have wb : W^2 = (⟨-1,-1⟩ : E) := by decide
  apply eq <;> apply E.eq <;>
    simp only [mul_x,mul_y,mul_z,cn,size,corr,wb,show W.a=0 from rfl,show W.b=1 from rfl,bar,N,add_a,add_b,mul_a,mul_b] <;> ring

theorem bc (a b : E) : bar (a*b) = bar a * bar b := by
  apply E.eq <;> simp [bar] <;> ring
theorem ba (a b : E) : bar (a+b) = bar a + bar b := by
  apply E.eq <;> simp [bar] <;> ring
theorem bs (a b : E) : bar (a-b) = bar a - bar b := by
  apply E.eq <;> simp [bar] <;> ring
theorem bp (a : E) : bar (a^3) = (bar a)^3 := by simp only [pow_succ,pow_zero,one_mul,bc]
theorem dc (p : C) : D (cn p) = bar (D p) := by
  have h1 : bar (1+1+1) = 1+1+1 := by decide
  have h2 : bar W = W^2 := by decide
  have h3 : bar (W^2) = W := by decide
  simp only [D,cn,bs,ba,bc,bp,h1,h2,h3,mul_pow,← pow_mul,show W^(2*3)=1 by decide]
  linear_combination -(1+1+1)*W^2*bar p.x*bar p.y*bar p.z*w3

theorem detform (p : C) : norm p =
    size p ^ 3 - 3 * size p * N (corr p) + trace (W * corr p ^ 3) := by
  have h := dm p (cn p)
  rw [dc,nb,corr_prod] at h
  unfold norm
  rw [← show (D (⟨⟨size p,0⟩,corr p,W^2*bar (corr p)⟩ : C)).a = N (D p) from congrArg E.a h]
  generalize size p = t
  generalize corr p = b
  simp only [D,trace,N,bar,W,pow_succ,pow_zero,one_mul,add_a,add_b,sub_a,mul_a,mul_b,
    one_a,one_b]
  ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem corr_le (p : C) : N (corr p) ≤ size p ^ 2 := by
  have h : size p^2 - N (corr p) = size (S p * S (S p)) := by
    have wb : W^2 = (⟨-1,-1⟩ : E) := by decide
    simp only [size,corr,S,wb,show W.a=0 from rfl,show W.b=1 from rfl,N,bar,mul_x,mul_y,mul_z,add_a,add_b,mul_a,mul_b]
    ring
  linarith [size_nn (S p * S (S p))]

theorem bound (p : C) : norm p + size p * N (corr p) ≤ size p ^ 3 := by
  rw [detform]
  suffices h : trace (W * corr p ^ 3) ≤ 2 * size p * N (corr p) by linarith
  have tr (a : E) : trace a ^ 2 ≤ 4*N a := by
    unfold trace N; nlinarith [sq_nonneg a.b]
  have h := tr (W*corr p^3)
  rw [nm,show N W = 1 by decide,one_mul,show N (corr p ^ 3) = N (corr p)^3 by
    simp [pow_succ,nm]] at h
  have k := mul_le_mul_of_nonneg_right (corr_le p) (sq_nonneg (N (corr p)))
  nlinarith only [h,k,mul_nonneg (size_nn p) (nn (corr p))]

theorem wz : W ≠ 0 := by decide
theorem uw : IsUnit W := nunit.mpr (by decide)

theorem noncube (a b : E) (h : a^3 = W * b^3) : b = 0 := by
  by_contra hb
  have ha : Associated (b^3) (a^3) := ⟨uw.unit,by rw [h,mul_comm]; rfl⟩
  obtain ⟨u,hu⟩ := (Associated.pow_iff (by decide : 3 ≠ 0)).mp ha
  rw [← hu,mul_pow,mul_comm W] at h
  have hh := mul_left_cancel₀ (pow_ne_zero 3 hb) h
  rcases units u.isUnit with H|H|H|H|H|H <;> rw [H] at hh <;> revert hh <;> decide

theorem zero_aux (p : C) (h : p * S p = 0) : p = 0 := by
  have g : p * S p = ⟨p.x^2-W*p.y*p.z,p.z^2-W^2*p.x*p.y,W*(p.y^2-p.x*p.z)⟩ := by
    have hh : W^2 + W + 1 = 0 := by rw [w2]; ring
    apply eq <;> simp only [S,mul_x,mul_y,mul_z]
    · linear_combination W*p.y*p.z*hh
    · linear_combination p.x*p.y*hh + p.z^2*w3
    · linear_combination p.x*p.z*hh
  rw [g] at h
  have h1 : p.x^2-W*p.y*p.z = 0 := congrArg C.x h
  have h2 : p.z^2-W^2*p.x*p.y = 0 := congrArg C.y h
  have h3 : W*(p.y^2-p.x*p.z) = 0 := congrArg C.z h
  have hy := noncube p.x p.y (by linear_combination p.x*h1 - p.y*h3)
  simp [hy] at h1 h2
  exact eq h1 hy h2

theorem dz (p : C) : D p = 0 → p = 0 := by
  intro h
  have h1 := dprod p
  rw [h,show I 0 = 0 from rfl] at h1
  apply zero_aux
  apply zero_aux
  rw [sm]
  rw [show p*S p*(S p*S (S p)) = p*S p*S (S p)*S p by ring,h1,zero_mul]

instance : Nontrivial C := ⟨0,1,by decide⟩
instance : NoZeroDivisors C := ⟨by
  intro p q h
  have he : D (p*q) = 0 := by rw [h]; decide
  rw [dm,mul_eq_zero] at he
  exact he.imp (dz _) (dz _)⟩
instance : IsDomain C := NoZeroDivisors.to_isDomain _
theorem pos {p : C} (h : p ≠ 0) : 0 < norm p := np (mt (dz _) h)

-- 分别逼近三个系数。若四种取整都达到等号，则 corr 都为零。
-- 对这四个等式取交错和，所得乘积的两个因子都非零。
theorem near (p : C) (m : ℤ) (hm : 0 < m) :
    ∃ q : C, norm (p-I ⟨m,0⟩*q) < (m^2)^3 := by
  obtain ⟨a,a',ha,na,ea⟩ := fit p.x m hm
  obtain ⟨b,b',hb,nb,eb⟩ := fit p.y m hm
  obtain ⟨c,_,_,nc,_⟩ := fit p.z m hm
  let d : E := ⟨m,0⟩
  let r (x y : E) : C := ⟨p.x-d*x,p.y-d*y,p.z-d*c⟩
  by_contra! bad
  have key (x y : E) (hx : 3*N (p.x-d*x) ≤ m^2) (hy : 3*N (p.y-d*y) ≤ m^2) :
      corr (r x y) = 0 ∧ size (r x y) = m^2 := by
    have hh := bad ⟨x,y,c⟩
    rw [show p-I ⟨m,0⟩*⟨x,y,c⟩ = r x y by apply eq <;> simp [I,r,d]] at hh
    have ns : size (r x y) ≤ m^2 := by
      simp only [r,size,d] at *
      linarith
    have hs := size_nn (r x y)
    have bb := bound (r x y)
    have hh' : size (r x y) = m^2 := by
      apply ns.eq_or_lt.resolve_right
      intro hl
      have := pow_lt_pow_left₀ hl hs (by decide : 3 ≠ 0)
      linarith [mul_nonneg hs (nn (corr (r x y)))]
    rw [hh'] at bb
    refine ⟨nz.mp ?_,hh'⟩
    have hp : 0 < m^2 := by positivity
    nlinarith only [hp,hh,bb,nn (corr (r x y))]
  have h := key a b na nb
  have h' := h.2
  simp only [r,size,d] at h'
  specialize ea (by linarith)
  specialize eb (by linarith)
  have e1 := (key a' b ea nb).1
  have e2 := (key a b' na eb).1
  have e3 := (key a' b' ea eb).1
  have e0 := h.1
  have he : (p.y-d*b-(p.y-d*b'))*(bar (p.x-d*a)-bar (p.x-d*a')) = 0 := by
    simp only [r,corr] at e0 e1 e2 e3
    linear_combination e0 - e1 - e2 + e3
  have dn : d ≠ 0 := by
    intro hd
    have : m = 0 := congrArg E.a hd
    omega
  rcases mul_eq_zero.mp he with e|e
  · exact hb (mul_left_cancel₀ dn (by linear_combination -e))
  · have eqb : Function.Injective bar := by
      intro x y heq
      have t (z : E) : bar (bar z) = z := by apply E.eq <;> simp [bar]
      simpa only [t] using congrArg bar heq
    exact ha (mul_left_cancel₀ dn (by linear_combination -(eqb (sub_eq_zero.mp e))))

instance : IsPrincipalIdealRing C := by
  apply pid norm (fun _ => nn _)
  intro x y hy
  let r := S y * S (S y) * I (bar (D y))
  have he : y*r = I ⟨norm y,0⟩ := by
    dsimp [r,norm]
    rw [← nb,im,← dprod]
    ring
  obtain ⟨q,hq⟩ := near (x*r) (norm y) (pos hy)
  have hr : r ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    have e : norm y = 0 := congrArg (fun z : C => z.x.a) he.symm
    exact (pos hy).ne' e
  refine ⟨q,lt_of_mul_lt_mul_right ?_ (pos hr).le⟩
  rw [← nmp,← nmp,he,ni,show N ⟨norm y,0⟩ = norm y^2 by simp [N]]
  rw [← he,show x*r-y*r*q = (x-y*q)*r by ring] at hq
  exact hq

-- 用六个单位约化 size。不能再约化的点落在六个锥之一，
-- 在每个锥内 3 * norm ≥ size³，所以最小代表的 size 为 1。
def det (t x y : ℤ) := t^3 - 3*t*(x*x-x*y+y*y) - (x^3-3*x*y*y+y^3) - 3*x*y*(x-y)
theorem dt (p : C) : det (size p) (corr p).a (corr p).b = norm p := by
  rw [detform]
  generalize corr p = d
  simp only [det,N,trace,W,pow_succ,pow_zero,one_mul,mul_a,mul_b]
  ring

theorem cone (t x y : ℤ) (hx : x ≤ 0) (hy : y ≤ 0)
    (h : 0 ≤ t+2*x-y) (k : 0 ≤ 2*t+x+4*y) : t^3 ≤ 3*det t x y := by
  rcases le_total x (2*y) with h1|h1
  · let a := t+2*x-y
    let b := -x+2*y
    let c := -y
    have ha : 0 ≤ a := h
    have hb : 0 ≤ b := by unfold b; omega
    have hc : 0 ≤ c := by unfold c; omega
    have he : 3*det t x y-t^3 =
        2*a^3+12*a^2*b+18*a^2*c+15*a*b^2+45*a*b*c+27*a*c^2+b^3+18*b^2*c+27*b*c^2 := by
      unfold det a b c; ring
    rw [← sub_nonneg,he]
    positivity
  · let a := 2*t+x+4*y
    let b := -x
    let c := x-2*y
    have ha : 0 ≤ a := k
    have hb : 0 ≤ b := by unfold b; omega
    have hc : 0 ≤ c := by unfold c; omega
    have he : 8*(3*det t x y-t^3) =
        2*a^3+18*a^2*b+12*a^2*c+27*a*b^2+72*a*b*c+15*a*c^2+27*b^2*c+18*b*c^2+c^3 := by
      unfold det a b c; ring
    have : 0 ≤ 8*(3*det t x y-t^3) := by rw [he]; positivity
    omega

theorem cones (t x y : ℤ) (h1 : 0 ≤ t+2*x-y) (h2 : 0 ≤ t-x+2*y)
    (h3 : 0 ≤ t-x-y) (h4 : 0 ≤ 2*t-5*x+y) (h5 : 0 ≤ 2*t+4*x-5*y)
    (h6 : 0 ≤ 2*t+x+4*y) : t^3 ≤ 3*det t x y := by
  by_cases h : x ≤ 0 ∧ y ≤ 0
  · exact cone _ _ _ h.1 h.2 h1 h6
  by_cases h' : 0 ≤ y ∧ x ≤ y
  · rw [show det t x y = det t (-y) (x-y) by unfold det; ring]
    exact cone _ _ _ (by omega) (by omega) (by omega) (by omega)
  · rw [show det t x y = det t (y-x) (-x) by unfold det; ring]
    exact cone _ _ _ (by omega) (by omega) (by omega) (by omega)

def Good (p : C) := ∃ i j k : ℕ, ∃ b : C, p = T^i * U^j * V^k * b^3
theorem good_mul {x y : C} (hx : Good x) (hy : Good y) : Good (x*y) := by
  obtain ⟨i,j,k,b,rfl⟩ := hx
  obtain ⟨l,m,n,c,rfl⟩ := hy
  exact ⟨i+l,j+m,k+n,b*c,by simp only [pow_add]; ring⟩
theorem good_inv {x y : C} (hx : Good x) (hy : x*y=1) : Good y := by
  have h := good_mul (good_mul hx hx) (show Good (y^3) from ⟨0,0,0,y,by simp⟩)
  rwa [show x*x*y^3 = y by linear_combination (x*y+1)*y*hy] at h

theorem gt (n : ℕ) : Good (T^n) := ⟨n,0,0,1,by simp⟩
theorem gu : Good U := ⟨0,1,0,1,by simp⟩
theorem gv : Good V := ⟨0,0,1,1,by simp⟩
theorem gn : Good (-1) := ⟨0,0,0,-1,by decide⟩
theorem small {p : C} (h : size p ≤ 1) (hp : p ≠ 0) : Good p := by
  have k : size p ≠ 0 := mt (size_eq p).mp hp
  unfold size at h k
  have h1 := nn p.x
  have h2 := nn p.y
  have h3 := nn p.z
  have aux (x : E) (hx : N x = 1) : Good (I x) := by
    rcases units (nunit.mpr hx) with e|e|e|e|e|e <;> rw [e]
    · exact gt 0
    · exact gn
    · rw [show I W = T^3 by decide]; exact gt 3
    · rw [show I (-W) = -1*T^3 by decide]; exact good_mul gn (gt 3)
    · rw [show I (W^2) = T^6 by decide]; exact gt 6
    · rw [show I (-(W^2)) = -1*T^6 by decide]; exact good_mul gn (gt 6)
  rcases (show N p.x = 1 ∨ N p.y = 1 ∨ N p.z = 1 by omega) with e|e|e
  · have he : p = I p.x := eq rfl (nz.mp (by omega)) (nz.mp (by omega))
    exact he.symm ▸ aux p.x e
  · have he : p = I p.y*T^1 := by
      apply eq <;> simp [I,T,nz.mp (show N p.x=0 by omega),nz.mp (show N p.z=0 by omega)]
    rw [he]; exact good_mul (aux p.y e) (gt 1)
  · have he : p = I p.z*T^2 := by
      apply eq <;> simp [I,T,pow_two,nz.mp (show N p.x=0 by omega),nz.mp (show N p.y=0 by omega)]
    rw [he]; exact good_mul (aux p.z e) (gt 2)
def u0 : C := ⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩
def u1 : C := ⟨⟨1,0⟩,⟨0,1⟩,⟨0,0⟩⟩
def u2 : C := ⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩
def u3 : C := ⟨⟨0,-1⟩,⟨0,1⟩,⟨0,-1⟩⟩
def u4 : C := ⟨⟨0,-1⟩,⟨-1,-1⟩,⟨-1,0⟩⟩
def u5 : C := ⟨⟨0,-1⟩,⟨1,0⟩,⟨1,1⟩⟩

theorem g0 : Good u0 := by rw [show u0 = U by decide]; exact gu
theorem g4 : Good u4 := by
  rw [show u4 = -1*T^1*U*V by decide]
  exact good_mul (good_mul (good_mul gn (gt 1)) gu) gv
theorem g2 : Good u2 := by
  rw [show u2 = T^7*V by decide]
  exact good_mul (gt 7) gv
theorem g3 : Good u3 := good_inv g0 (by decide)
theorem g1 : Good u1 := good_inv g4 (by decide)
theorem g5 : Good u5 := good_inv g2 (by decide)

theorem h0 (p : C) : size (p*u0) = 2*size p + (2)*(corr p).a + (-1)*(corr p).b := by
  simp only [size,corr,u0,mul_x,mul_y,mul_z,N,bar,W,pow_two,mul_a,mul_b,add_a,add_b]
  ring
theorem h1 (p : C) : size (p*u1) = 2*size p + (-1)*(corr p).a + (2)*(corr p).b := by
  simp only [size,corr,u1,mul_x,mul_y,mul_z,N,bar,W,pow_two,mul_a,mul_b,add_a,add_b]
  ring
theorem h2 (p : C) : size (p*u2) = 2*size p + (-1)*(corr p).a + (-1)*(corr p).b := by
  simp only [size,corr,u2,mul_x,mul_y,mul_z,N,bar,W,pow_two,mul_a,mul_b,add_a,add_b]
  ring
theorem h3 (p : C) : size (p*u3) = 3*size p + (-5)*(corr p).a + (1)*(corr p).b := by
  simp only [size,corr,u3,mul_x,mul_y,mul_z,N,bar,W,pow_two,mul_a,mul_b,add_a,add_b]
  ring
theorem h4 (p : C) : size (p*u4) = 3*size p + (4)*(corr p).a + (-5)*(corr p).b := by
  simp only [size,corr,u4,mul_x,mul_y,mul_z,N,bar,W,pow_two,mul_a,mul_b,add_a,add_b]
  ring
theorem h5 (p : C) : size (p*u5) = 3*size p + (1)*(corr p).a + (4)*(corr p).b := by
  simp only [size,corr,u5,mul_x,mul_y,mul_z,N,bar,W,pow_two,mul_a,mul_b,add_a,add_b]
  ring

theorem good {p : C} (hp : IsUnit p) : Good p := by
  by_contra h
  obtain ⟨q,⟨hq,bad⟩,mn⟩ := least size (fun x => IsUnit x ∧ ¬Good x) ⟨p,hp,h⟩ size_nn
  have le (u v : C) (h : u*v=1) (g : Good v) : size q ≤ size (q*u) := by
    apply mn
    refine ⟨hq.mul (isUnit_iff_dvd_one.mpr ⟨v,h.symm⟩), fun he => bad ?_⟩
    simpa only [mul_assoc,h,mul_one] using good_mul he g
  have k0 := le u0 u3 (by decide) g3
  rw [h0] at k0
  have k1 := le u1 u4 (by decide) g4
  rw [h1] at k1
  have k2 := le u2 u5 (by decide) g5
  rw [h2] at k2
  have k3 := le u3 u0 (by decide) g0
  rw [h3] at k3
  have k4 := le u4 u1 (by decide) g1
  rw [h4] at k4
  have k5 := le u5 u2 (by decide) g2
  rw [h5] at k5
  have hc := cones (size q) (corr q).a (corr q).b (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [dt] at hc
  have hu : norm q = 1 := by
    obtain ⟨r,hr⟩ := (hq.dvd : q ∣ 1)
    have h := congrArg norm hr
    rw [show norm 1=1 by decide,nmp] at h
    have hh := pos hq.ne_zero
    have hrp : 0 < norm r := by
      apply pos
      intro he
      rw [he,mul_zero] at hr
      exact one_ne_zero hr
    nlinarith
  rw [hu] at hc
  apply bad
  apply small _ hq.ne_zero
  by_contra! hh
  have hl := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2 ≤ size q by omega) 3
  omega
end C


theorem splitCube {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {a b c : R} (ha : IsCoprime a b) (h : a*b=c^3) :
    ∃ u v : R, IsUnit v ∧ a = v*u^3 := by
  obtain ⟨u,v,hv⟩ := exists_associated_pow_of_mul_eq_pow' ha h
  exact ⟨u,v,v.isUnit,by rw [mul_comm]; exact hv.symm⟩

def PrimitiveCover (M : E) :=
  ∃ u v w : E, u ≠ 0 ∧ IsCoprime v w ∧ M*u^3 + W*v^3 + W^2*w^3 = 0

theorem triple {M a b c z : E} (ab : IsCoprime a b) (ac : IsCoprime a c)
    (bc : IsCoprime b c) (hn : z ≠ 0) (h : a*b*c=z^3) (he : M*a+b+c=0)
    (small : ∀ u v w : E, u ≠ 0 → u ∣ z → M*u^3+v^3+w^3 ≠ 0) : PrimitiveCover M := by
  obtain ⟨u,α,hα,hA⟩ := splitCube (ab.mul_right ac) ((mul_assoc _ _ _).symm.trans h)
  obtain ⟨v,β,hβ,hB⟩ := splitCube (ab.symm.mul_right bc)
    (show b*(a*c)=z^3 by rw [← h]; ring)
  obtain ⟨i,hi⟩ := isUnit_iff_dvd_one.mp hα
  have iu : IsUnit i := isUnit_iff_dvd_one.mpr ⟨α,by rw [mul_comm]; exact hi⟩
  let r := i*β
  have ru : IsUnit r := iu.mul hβ
  have A : i*a = u^3 := by rw [hA,← mul_assoc,mul_comm i,← hi,one_mul]
  have B : i*b = r*v^3 := by rw [hB,← mul_assoc]
  have e : (i*z)^3 = (u*v)^3*r*(i*c) := by
    rw [mul_pow,← h,mul_pow,← A]
    linear_combination i^2*a*c*B
  have uv : u*v ∣ i*z := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨w,hw⟩ : u*v*r ∣ i*z := by simpa only [ru.mul_right_dvd] using uv
  have hh : u*v*r ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at hw
    exact mul_ne_zero iu.ne_zero hn hw
  have hu : u ≠ 0 := fun h0 => hh (by rw [h0,zero_mul,zero_mul])
  have ud : u ∣ z := by
    have h1 : u ∣ i*z := (dvd_mul_right u v).trans uv
    exact (iu.dvd_mul_left).mp h1
  have hc : i*c = r^2*w^3 := by
    apply mul_left_cancel₀ (show (u*v)^3*r ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hh)) ru.ne_zero)
    rw [← e,hw]
    ring
  have eq : M*u^3 + r*v^3 + r^2*w^3 = 0 := by
    rw [← A,← B,← hc]
    linear_combination i*he
  have cp : IsCoprime v w := by
    apply IsCoprime.mono (dvd_mul_of_dvd_right (dvd_pow_self v (by decide : 3 ≠ 0)) r)
      (dvd_mul_of_dvd_right (dvd_pow_self w (by decide : 3 ≠ 0)) (r^2))
    rw [← B,← hc]
    exact (isCoprime_mul_unit_left iu b c).mpr bc
  rcases units ru with hr|hr|hr|hr|hr|hr <;> rw [hr] at eq
  · exact (small u v w hu ud (by linear_combination eq)).elim
  · exact (small u (-v) w hu ud (by linear_combination eq)).elim
  · exact ⟨u,v,w,hu,cp,eq⟩
  · exact ⟨u,-v,w,hu,cp.neg_left,by linear_combination eq⟩
  · exact ⟨u,w,v,hu,cp.symm,by linear_combination eq-W*w^3*w3⟩
  · exact ⟨u,w,-v,hu,cp.symm.neg_right,by linear_combination eq-W*w^3*w3⟩
theorem enPrime {p : E} (h : Nat.Prime (N p).natAbs) : Prime p := by
  have h' := Int.prime_iff_natAbs_prime.mpr h
  apply Irreducible.prime
  refine ⟨fun u => h'.not_isUnit ((nunit.mp u).symm ▸ isUnit_one),?_⟩
  intro a b hab
  have he := congrArg N hab
  rw [nm] at he
  rcases h'.irreducible.isUnit_or_isUnit he with k|k
  · exact Or.inl (nunit.mpr (by rcases Int.isUnit_iff.mp k with hk|hk <;> linarith [nn a]))
  · exact Or.inr (nunit.mpr (by rcases Int.isUnit_iff.mp k with hk|hk <;> linarith [nn b]))

theorem lp : Prime L := enPrime (by decide)
theorem lw : L * ⟨2,1⟩ = (1+1+1 : E) := by decide
theorem Liff (x : E) : L ∣ x ↔ 3 ∣ x.a+x.b := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.b,by simp [L,W]; ring⟩
  · rintro ⟨k,h⟩
    exact ⟨⟨x.a-k,k⟩,by apply E.eq <;> simp [L,W]; linarith⟩

theorem ca (x : E) : (x^3).a = x.a^3+x.b^3-3*x.a*x.b^2 := by
  simp only [pow_succ,pow_zero,one_mul,mul_a,mul_b]; ring
theorem cb (x : E) : (x^3).b = 3*x.a*x.b*(x.a-x.b) := by
  simp only [pow_succ,pow_zero,one_mul,mul_a,mul_b]; ring

theorem lcube {x y z M : E} (hm : ¬3 ∣ M.b) (h : x^3+y^3=M*z^3) :
    L ∣ z ∧ L ∣ x+y := by
  have k : 3 ∣ M.b * (z.a+z.b)^3 := by
    have hb := congrArg E.b h
    simp only [mul_b,add_b,ca,cb] at hb
    refine ⟨x.a*x.b*(x.a-x.b)+y.a*y.b*(y.a-y.b) -
      (M.a-M.b)*z.a*z.b*(z.a-z.b)+M.b*(z.a^2*z.b+2*z.a*z.b^2),?_⟩
    linear_combination -hb
  have l : L ∣ z := (Liff z).mpr ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow
    (((show Prime (3:ℤ) by norm_num).dvd_or_dvd k).resolve_left hm))
  refine ⟨l,lp.dvd_of_dvd_pow (n:=3) ?_⟩
  obtain ⟨t,ht⟩ := l
  refine ⟨M*L^2*t^3+⟨2,1⟩*x*y*(x+y),?_⟩
  rw [ht] at h
  linear_combination h - x*y*(x+y)*lw

theorem fermat (x y : E) :
    (x+y)*(x+W*y)*(x+W^2*y)=x^3+y^3 := by
  have h : W^2 + W + 1 = 0 := by rw [w2]; ring
  linear_combination (x^2*y+x*y^2)*h+(x*y^2+y^3)*w3

theorem normSmaller {x y : E} (hy : y ≠ 0) (h : x ∣ y) : N x ≤ N y := by
  obtain ⟨a,rfl⟩ := h
  rw [nm]
  have k := np (right_ne_zero_of_mul hy)
  nlinarith [nn x]

theorem clear (M : E) (h : cubeSum (M.a,M.b)) : ∃ z : E, z ≠ 0 ∧
    ∃ x y : E, x^3+y^3=M*z^3 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e⟩ := h
  have f := congrArg Prod.fst e
  have g := congrArg Prod.snd e
  simp only [cubePair,Prod.fst_add,Prod.snd_add] at f g
  let n : ℤ := a.den*b.den*c.den*d.den
  let x : E := ⟨a.num*b.den*c.den*d.den,a.den*b.num*c.den*d.den⟩
  let y : E := ⟨a.den*b.den*c.num*d.den,a.den*b.den*c.den*d.num⟩
  have xa : (x.a:ℚ) = a*n := by simp [x,n,mul_assoc,← mul_assoc a, Rat.mul_den_eq_num]
  have xb : (x.b:ℚ) = b*n := by
    simp only [x,n,Int.cast_mul,Int.cast_natCast]
    rw [show b*(a.den*b.den*c.den*d.den:ℚ) = a.den*(b*b.den)*c.den*d.den by ring,Rat.mul_den_eq_num]
  have ya : (y.a:ℚ) = c*n := by
    simp only [y,n,Int.cast_mul,Int.cast_natCast]
    rw [show c*(a.den*b.den*c.den*d.den:ℚ) = a.den*b.den*(c*c.den)*d.den by ring,Rat.mul_den_eq_num]
  have yb : (y.b:ℚ) = d*n := by
    simp only [y,n,Int.cast_mul,Int.cast_natCast]
    rw [show d*(a.den*b.den*c.den*d.den:ℚ) = a.den*b.den*c.den*(d*d.den) by ring,Rat.mul_den_eq_num]
  refine ⟨⟨n,0⟩,?_,x,y,?_⟩
  · intro he
    have hn : n = 0 := congrArg E.a he
    have hp : 0 < n := by unfold n; positivity
    omega
  · apply E.eq <;> simp only [add_a,add_b,mul_a,mul_b,ca,cb] <;>
      apply Int.cast_injective (α := ℚ) <;> push_cast <;> rw [xa,xb,ya,yb]
    · linear_combination (n:ℚ)^3*f
    · linear_combination (n:ℚ)^3*g

theorem minimise {M p : E} (hp : Prime p) (hh : M ∣ p^2) (h : cubeSum (M.a,M.b)) :
    ∃ x y z : E, z ≠ 0 ∧ IsCoprime x y ∧ x^3+y^3=M*z^3 ∧
      ∀ u v w : E, u ≠ 0 → v^3+w^3=M*u^3 → N z ≤ N u := by
  obtain ⟨z,⟨hz,x,y,e⟩,m⟩ := least N _ (clear M h) nn
  refine ⟨x,y,z,hz,?_,e,fun u v w hu he => m u ⟨hu,v,w,he⟩⟩
  have mn : M ≠ 0 := fun h0 => pow_ne_zero 2 hp.ne_zero (zero_dvd_iff.mp (h0 ▸ hh))
  apply isCoprime_of_prime_dvd
  · rintro ⟨hx,hy⟩
    exact mul_ne_zero mn (pow_ne_zero 3 hz) (by rw [← e,hx,hy]; simp)
  intro r hr hx hy
  have hd : r^3 ∣ z^3*p^2 := by
    have h1 : r^3 ∣ M*z^3 := by
      rw [← e]; exact dvd_add (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)
    rw [mul_comm]
    exact h1.trans (mul_dvd_mul_right hh _)
  have hn : ¬ r^2 ∣ p := by
    rw [pow_two]
    rintro ⟨k,hk⟩
    rw [mul_assoc] at hk
    exact (hp.irreducible.isUnit_or_isUnit hk).elim hr.not_isUnit
      (fun h' => hr.not_isUnit (isUnit_of_mul_isUnit_left h'))
  have hd' := hr.dvd_of_pow_dvd_pow_mul_pow_of_square_not_dvd (n:=2) hd hn
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨t,ht⟩ := hd'
  have ht0 := right_ne_zero_of_mul (ht ▸ hz : r*t ≠ 0)
  have he : u^3+v^3=M*t^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hr.ne_zero)
    rw [hu,hv,ht] at e; linear_combination e
  have hle := m t ⟨ht0,u,v,he⟩
  rw [ht,nm] at hle
  have hneq := mt nunit.mpr hr.not_isUnit
  have hgt := np hr.ne_zero
  have hgt1 : 1 < N r := by omega
  nlinarith [np ht0]

-- 分母范数最小的解给出三个互素因子。单位为 ±1 的分支
-- 会使分母再缩小，其余分支在交换和变号后都给出同一覆盖。
theorem firstDescent {M p : E} (hp : Prime p) (hpl : ¬p ∣ L) (hm : p ∣ M)
    (hh : M ∣ p^2) (h3 : ¬3 ∣ M.b) (h : cubeSum (M.a,M.b)) : PrimitiveCover M := by
  obtain ⟨x,y,z,hz,hxy,he,mn⟩ := minimise hp hh h
  have hp' : p ∣ (x+y)*(x+W*y)*(x+W^2*y) := by
    rw [fermat,he]; exact hm.mul_right _
  have h0 : ∃ v : E, IsCoprime x v ∧ x^3+v^3=M*z^3 ∧ p ∣ x+v := by
    rcases hp.dvd_or_dvd hp' with hp'|hp'
    · rcases hp.dvd_or_dvd hp' with h1|h1
      · exact ⟨y,hxy,he,h1⟩
      · exact ⟨W*y,(isCoprime_mul_unit_left_right C.uw _ _).mpr hxy,
          by rw [mul_pow,w3,one_mul,he],h1⟩
    · exact ⟨W^2*y,(isCoprime_mul_unit_left_right (C.uw.pow 2) _ _).mpr hxy,
          by rw [mul_pow,show (W^2)^3=1 by decide,one_mul,he],hp'⟩
  obtain ⟨v,cp,eq,hv⟩ := h0
  obtain ⟨⟨t,ht⟩,⟨a,ha⟩⟩ := lcube h3 eq
  have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hz : L*t ≠ 0)
  let b := W*(a-v)
  let c := W^2*(a+W^2*v)
  have hs : a+b+c=0 := by
    dsimp [b,c]; rw [w2]
    have hw : W^2+W+1 = 0 := by rw [w2]; ring
    linear_combination v*hw
  have hab : IsCoprime a b := by
    apply (isCoprime_mul_unit_left_right C.uw _ _).mpr
    obtain ⟨i,j,hij⟩ := cp
    exact ⟨i*L+(j-i),i-j,by linear_combination hij-i*ha⟩
  have hac : IsCoprime a c := by
    obtain ⟨i,j,hij⟩ := hab
    exact ⟨i-j,-j,by linear_combination hij-j*hs⟩
  have hbc : IsCoprime b c := by
    obtain ⟨i,j,hij⟩ := hab
    exact ⟨j-i,-i,by linear_combination hij-i*hs⟩
  have abc : a*b*c=M*t^3 := by
    have h1 : x+W*v = L*(a-v) := by unfold L at *; linear_combination ha
    have h2 : x+W^2*v = L*(a+W^2*v) := by unfold L at *; linear_combination ha+v*w3
    apply mul_left_cancel₀ (pow_ne_zero 3 lp.ne_zero)
    rw [← fermat,ha,h1,h2,ht] at eq
    dsimp [b,c]
    linear_combination eq + L^3*a*(a-v)*(a+W^2*v)*w3
  have hd := (hp.dvd_or_dvd (ha ▸ hv : p ∣ L*a)).resolve_left hpl
  have cp' := (hab.mul_right hac).of_isCoprime_of_dvd_left hd
  have cm := (cp'.mul_left cp').of_isCoprime_of_dvd_left (show M ∣ p*p by rwa [← pow_two])
  obtain ⟨d,hd⟩ := cm.dvd_of_dvd_mul_right
    (show M ∣ a*(b*c) by rw [← mul_assoc,abc]; exact dvd_mul_right _ _)
  rw [hd] at abc hs
  have hm0 : M ≠ 0 := fun he => pow_ne_zero 2 hp.ne_zero (zero_dvd_iff.mp (he ▸ hh))
  apply triple (hab.of_isCoprime_of_dvd_left (show d ∣ a by rw [hd]; exact dvd_mul_left _ _))
    (hac.of_isCoprime_of_dvd_left (show d ∣ a by rw [hd]; exact dvd_mul_left _ _))
    hbc ht0 (mul_left_cancel₀ hm0 (by linear_combination abc)) hs
  intro u r s hu hd hbad
  have hle := mn u (-r) (-s) hu (by linear_combination -hbad)
  rw [ht,nm,show N L=3 by decide] at hle
  linarith [normSmaller ht0 hd,np ht0]
theorem lv {M u v w : E} (hm : 3 ∣ (W*M).b)
    (h : M*u^3 + W*v^3 + W^2*w^3 = 0) : L ∣ v := by
  have he : W*M*u^3+W^2*v^3+w^3=0 := by linear_combination W*h-w^3*w3
  rw [show W^2 = (⟨-1,-1⟩:E) by decide] at he
  have e := congrArg E.b he
  simp only [mul_b,add_b,ca,cb,zero_b] at e
  obtain ⟨k,hk⟩ := hm
  rw [mul_b] at hk
  rw [hk] at e
  apply (Liff v).mpr
  apply (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow (n:=3)
  refine ⟨((W*M).a-3*k)*u.a*u.b*(u.a-u.b)+k*(u.a^3+u.b^3-3*u.a*u.b^2)+
    w.a*w.b*(w.a-w.b)+v.a^2*v.b+2*v.a*v.b^2,?_⟩
  linear_combination -e

namespace C
theorem dpow (p : C) : D (p^3) = D p ^ 3 := by simp only [pow_succ,pow_zero,one_mul,dm]
theorem ds (p : C) : D (S p) = D p := by
  apply inj
  rw [← dprod,← dprod,ss]
  ring
theorem si (a : E) : S (I a) = I a := by apply eq <;> simp [S,I]
theorem sa (p q : C) : S (p+q) = S p+S q := by apply eq <;> simp [S,mul_add]
theorem mapcp {a b : E} (h : IsCoprime a b) : IsCoprime (I a) (I b) := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨I x,I y,by rw [← im,← im,← ia,h]; rfl⟩
theorem scp {p q : C} (h : IsCoprime p q) : IsCoprime (S p) (S q) := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨S x,S y,by rw [← sm,← sm,← sa,h]; decide⟩
theorem cnu {p : C} : IsUnit p ↔ norm p = 1 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (h.dvd : p ∣ 1)
    have k := congrArg norm hr
    rw [show norm 1 = 1 by decide,nmp] at k
    have hn := pos h.ne_zero
    have ht : 0 < norm r := pos (right_ne_zero_of_mul (hr ▸ one_ne_zero : p*r ≠ 0))
    nlinarith
  · intro h
    obtain ⟨a,ha⟩ := ((nunit.mpr h).dvd : D p ∣ 1)
    exact isUnit_iff_dvd_one.mpr ⟨S p*S (S p)*I a,by
      rw [← mul_assoc,← mul_assoc,dprod,← im,← ha]; rfl⟩
theorem cprime {p : C} (h : Nat.Prime (norm p).natAbs) : Prime p := by
  have h' := Int.prime_iff_natAbs_prime.mpr h
  apply Irreducible.prime
  refine ⟨fun u => h'.not_isUnit ((cnu.mp u).symm ▸ isUnit_one),?_⟩
  intro a b hab
  have he := congrArg norm hab
  rw [nmp] at he
  rcases h'.irreducible.isUnit_or_isUnit he with k|k
  · exact Or.inl (cnu.mpr (by rcases Int.isUnit_iff.mp k with hk|hk <;>
      linarith [(show 0 ≤ norm a from nn _)]))
  · exact Or.inr (cnu.mpr (by rcases Int.isUnit_iff.mp k with hk|hk <;>
      linarith [(show 0 ≤ norm b from nn _)]))

-- 将覆盖上的 (v,w) 写成 p = Tv + T²w。三个共轭元两两互素。
def Pair (p : C) : Prop := p.x = 0 ∧ L ∣ p.y ∧ ¬ L ∣ p.z ∧ IsCoprime p.y p.z

theorem pairS {p : C} (h : Pair p) : Pair (S p) := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨a,b.mul_left _,fun e => c (((uw.pow 2).dvd_mul_left).mp e),
    (isCoprime_mul_units_left uw (uw.pow 2) _ _).mpr d⟩

theorem pairCP {p : C} (h : Pair p) : IsCoprime p (S p) := by
  obtain ⟨a,b,c,d⟩ := h
  have hd : IsCoprime (I p.z) (I L) := mapcp ((lp.coprime_iff_not_dvd.mpr c).symm)
  have ht : IsUnit T := cnu.mpr (by decide)
  have hw : IsUnit (I W) := cnu.mpr (by decide)
  have hz : IsCoprime p (I L) := by
    obtain ⟨k,hk⟩ := b
    have eqp : p = T^2*I p.z+T*I k*I L := by
      apply eq <;> simp [a,hk,T,I,pow_two]; ring
    obtain ⟨r,s,rs⟩ := (isCoprime_mul_unit_left_left (ht.pow 2) _ _).mpr hd
    exact ⟨r,s-r*T*I k,by linear_combination rs+r*eqp⟩
  have cp : IsCoprime p (I p.z) := by
    obtain ⟨r,s,rs⟩ := (isCoprime_mul_unit_left_left ht _ _).mpr (mapcp d)
    have eqp : p = T*I p.y+T^2*I p.z := by apply eq <;> simp [a,T,I,pow_two]
    exact ⟨r,s-r*T^2,by linear_combination rs+r*eqp⟩
  have hc := (isCoprime_mul_unit_left_right (hw.mul (ht.pow 2)) _ _).mpr (hz.mul_right cp)
  have he : I W*T^2*(I L*I p.z) = I W*p-S p := by
    apply eq <;> simp [I,T,L,a,S,pow_two]; ring
  rw [he] at hc
  obtain ⟨r,s,rs⟩ := hc
  exact ⟨r+s*I W,-s,by linear_combination rs⟩

def Lift (A : C) := ∃ p : C, Pair p ∧ ∃ i j k : Fin 3, ∃ b : C,
    p = A * (T^i.val * U^j.val * V^k.val) * b^3

theorem extract {A P p : C} {u : E} (hp : Pair p) (hP : Prime P)
    (hAP : A ∣ P^2) (hpn : P ∣ p)
    (hd : D p = D A * u^3) : Lift A := by
  have cp := pairCP hp
  have c' := scp (scp cp)
  rw [ss] at c'
  have hcp := cp.mul_right c'.symm
  have h0 := hcp.of_isCoprime_of_dvd_left hpn
  have hc := (h0.mul_left h0).of_isCoprime_of_dvd_left (show A ∣ P*P by rwa [← pow_two])
  have he : p*(S p*S (S p)) = A*(S A*S (S A))*(I u)^3 := by
    rw [← mul_assoc,← mul_assoc A,dprod,dprod,← ip,← im,hd]
  obtain ⟨q,hq⟩ := hc.dvd_of_dvd_mul_right
    (show A ∣ p*(S p*S (S p)) by rw [he,mul_assoc]; exact dvd_mul_right _ _)
  have an : A ≠ 0 := fun h => pow_ne_zero 2 hP.ne_zero (zero_dvd_iff.mp (h ▸ hAP))
  rw [hq,sm,sm] at he
  have ee : A*(S A*S (S A))*(q*(S q*S (S q))) = A*(S A*S (S A))*(I u)^3 := by
    rw [← he]; ring
  have sn (t : C) (hn : t ≠ 0) : S t ≠ 0 := by
    intro e
    apply hn
    rw [← ss t,e]; decide
  have hq' := mul_left_cancel₀ (mul_ne_zero an (mul_ne_zero (sn A an) (sn _ (sn A an)))) ee
  have hdq : q ∣ p := by rw [hq]; exact dvd_mul_left _ _
  have sp {x y : C} (h : x ∣ y) : S x ∣ S y := by
    obtain ⟨z,rfl⟩ := h; rw [sm]; exact dvd_mul_right _ _
  obtain ⟨v,w,hw,hvw⟩ := splitCube (IsCoprime.mono hdq (mul_dvd_mul (sp hdq) (sp (sp hdq))) hcp) hq'
  obtain ⟨i,j,k,b,hb⟩ := good hw
  refine ⟨p,hp,⟨i%3,Nat.mod_lt _ (by decide)⟩,⟨j%3,Nat.mod_lt _ (by decide)⟩,
    ⟨k%3,Nat.mod_lt _ (by decide)⟩,T^(i/3)*U^(j/3)*V^(k/3)*b*v,?_⟩
  have e (x : C) (n : ℕ) : x^n = x^(n%3)*(x^(n/3))^3 := by
    rw [← pow_mul,← pow_add,Nat.mul_comm (n/3),Nat.mod_add_div]
  rw [hq,hvw,hb,e T i,e U j,e V k]
  dsimp
  ring
theorem liftAux {A P p : C} {u : E} (hp : Pair p) (hP : Prime P)
    (hPA : P ∣ A) (hAP : A ∣ P^2) (hd : D p = D A * u^3) : Lift A := by
  have he : p*S p*S (S p) = A*S A*S (S A)*(I u)^3 := by
    rw [dprod,dprod,← ip,← im,hd]
  have he' : P ∣ p*S p*S (S p) := by
    rw [he]; exact ((hPA.mul_right _).mul_right _).mul_right _
  rcases hP.dvd_or_dvd he' with h|h
  · rcases hP.dvd_or_dvd h with h|h
    · exact extract hp hP hAP h hd
    · exact extract (pairS hp) hP hAP h ((ds _).trans hd)
  · exact extract (pairS (pairS hp)) hP hAP h ((ds _).trans ((ds _).trans hd))

theorem liftCover {A P : C} {M : E} (hm : 3 ∣ (W*M).b) (h : PrimitiveCover M)
    (hP : Prime P) (hPA : P ∣ A) (hAP : A ∣ P^2)
    (hd : D A = M ∨ D A = -M) : Lift A := by
  obtain ⟨u,v,w,_,cp,he⟩ := h
  have hv := lv hm he
  have hw : ¬ L ∣ w := fun hw => lp.not_isUnit (cp.isUnit_of_dvd' hv hw)
  have hh : Pair ⟨0,v,w⟩ := ⟨rfl,hv,hw,cp⟩
  have he' : D ⟨0,v,w⟩ = -M*u^3 := by
    simp [D]; linear_combination he
  rcases hd with h1|h1
  · exact liftAux (u := -u) hh hP hPA hAP (by rw [he',h1]; ring)
  · exact liftAux (u := u) hh hP hPA hAP (by rw [he',h1])
def Prim (p : C) : Prop := ∀ q : E, q ∣ p.x → q ∣ p.y → q ∣ p.z → IsUnit q

theorem prim_of_pair {A b : C} (h : Pair (A*b^3)) : Prim b := by
  intro q hx hy hz
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  have he : b = I q * ⟨x,y,z⟩ := by apply eq <;> simp [I,hx,hy,hz]
  have hd : I q ∣ A*b^3 :=
    ((show I q ∣ b from ⟨_,he⟩).trans (dvd_pow_self b (by decide : 3 ≠ 0))).mul_left A
  obtain ⟨d,hd⟩ := hd
  have cp := h.2.2.2
  rw [hd] at cp
  exact cp.isUnit_of_dvd' (show q ∣ (I q*d).y by simp [I]) (show q ∣ (I q*d).z by simp [I])
theorem primT {b : C} (h : Prim b) : Prim (T*b) := by
  intro q hx hy hz
  simp [T] at hx hy hz
  exact h q hy hz (uw.dvd_mul_left.mp hx)
end C
-- 十个量按 x³, x²y, x²z, xy², xyz, xz², y³, y²z, yz², z³ 排列。
-- 令 n = gcd(a,b,c)。由 Bézout 等式，a² 整除 n³。
-- 商整除全部十个量，因此是单位，进而 a 与 (a/n)³ 相伴。
theorem cube_descent (a b c d e f g h i j : E) (ha : a ≠ 0)
    (d1 : a*d=b*b) (d2 : a*e=b*c) (d3 : a*f=c*c) (d4 : a*g=b*d)
    (d5 : a*h=b*e) (d6 : a*i=b*f) (d7 : a*j=c*f)
    (hp : ∀ p : E, Prime p → p ∣ a → p ∣ b → p ∣ c → p ∣ d → p ∣ e → p ∣ f →
      p ∣ g → p ∣ h → p ∣ i → p ∣ j → False) :
    ∃ u v : E, IsUnit u ∧ a = u*v^3 := by
  have e1 : a^2*d=a*b*b := by linear_combination a*d1
  have e2 : a^2*e=a*b*c := by linear_combination a*d2
  have e3 : a^2*f=a*c*c := by linear_combination a*d3
  have e4 : a^2*g=b*b*b := by linear_combination a*d4 + b*d1
  have e5 : a^2*h=b*b*c := by linear_combination a*d5 + b*d2
  have e6 : a^2*i=b*c*c := by linear_combination a*d6 + b*d3
  have e7 : a^2*j=c*c*c := by linear_combination a*d7 + c*d3
  let m := IsBezout.gcd b c
  let n := IsBezout.gcd a m
  obtain ⟨x,y,hm⟩ := IsBezout.gcd_eq_sum b c
  obtain ⟨z,t,hn⟩ := IsBezout.gcd_eq_sum a m
  have lin : n = z*a+(t*x)*b+(t*y)*c := by
    change x*b+y*c=m at hm
    change z*a+t*m=n at hn
    linear_combination -hn-t*hm
  have key (r s t : E) : a^2 ∣ (r*a+s*b+t*c)^3 := by
    refine ⟨r^3*a+3*r^2*s*b+3*r^2*t*c+3*r*s^2*d+6*r*s*t*e+3*r*t^2*f+
      s^3*g+3*s^2*t*h+3*s*t^2*i+t^3*j,?_⟩
    linear_combination -3*r*s^2*e1-6*r*s*t*e2-3*r*t^2*e3-s^3*e4-3*s^2*t*e5-
      3*s*t^2*e6-t^3*e7
  obtain ⟨q,hq⟩ : a^2 ∣ n^3 := lin.symm ▸ key z (t*x) (t*y)
  have da : n ∣ a := IsBezout.gcd_dvd_left _ _
  have dm : n ∣ m := IsBezout.gcd_dvd_right _ _
  have db : n ∣ b := dm.trans (IsBezout.gcd_dvd_left _ _)
  have dc : n ∣ c := dm.trans (IsBezout.gcd_dvd_right _ _)
  have aux {l r s t : E} (h : a^2*l=r*s*t) (hr : n ∣ r) (hs : n ∣ s) (ht : n ∣ t) :
      q ∣ l := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 ha)).mp
    rw [← hq,h,show n^3=n*n*n by ring]
    exact mul_dvd_mul (mul_dvd_mul hr hs) ht
  have qa := aux (show a^2*a=a*a*a by ring) da da da
  have qu : IsUnit q := by
    by_contra hu
    obtain ⟨p,hp',hq'⟩ := WfDvdMonoid.exists_irreducible_factor hu
      (fun h => ha (zero_dvd_iff.mp (h ▸ qa)))
    exact hp p hp'.prime (hq'.trans qa)
      (hq'.trans (aux (show a^2*b=a*a*b by ring) da da db))
      (hq'.trans (aux (show a^2*c=a*a*c by ring) da da dc))
      (hq'.trans (aux e1 da db db)) (hq'.trans (aux e2 da db dc)) (hq'.trans (aux e3 da dc dc))
      (hq'.trans (aux e4 db db db)) (hq'.trans (aux e5 db db dc))
      (hq'.trans (aux e6 db dc dc)) (hq'.trans (aux e7 dc dc dc))
  obtain ⟨v,hv⟩ := da
  refine ⟨q,v,qu,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  rw [← mul_assoc,← hq,← mul_pow,← hv]
  ring
namespace C

def residue (a : Fin 3) : E := ⟨a.val,0⟩
theorem red (x : E) : ∃ a : Fin 3, ∃ t, x = residue a + L*t := by
  let v := (x.a+x.b)%3
  have h : 0 ≤ v ∧ v < 3 := by unfold v; omega
  let a : Fin 3 := ⟨v.toNat,by omega⟩
  have hd : L ∣ x-residue a := by
    rw [Liff]
    simp only [E.sub_a,E.sub_b,residue,a]
    unfold v; omega
  obtain ⟨t,ht⟩ := hd
  exact ⟨a,t,by linear_combination ht⟩

-- 立方模 L³ 只依赖底数模 L，所以每个坐标只需枚举三个代表。
def smallPair (p : C) : Prop :=
  (3 ∣ p.x.a ∧ 3 ∣ p.x.b ∧ 9 ∣ p.x.a+p.x.b) ∧ 3 ∣ p.y.a+p.y.b ∧ ¬3 ∣ p.z.a+p.z.b
instance (p : C) : Decidable (smallPair p) := by unfold smallPair; infer_instance
theorem redPair (p d : C) (h : Pair (p+I (L^3)*d)) : smallPair p := by
  have e : p.x + L^3*d.x = 0 := by simpa [I] using h.1
  have y : L ∣ p.y + L^3*d.y := by simpa [I] using h.2.1
  have z : ¬ L ∣ p.z + L^3*d.z := by simpa [I] using h.2.2.1
  rw [dvd_add_left ((dvd_pow_self L (by decide : 3 ≠ 0)).mul_right _),Liff] at y z
  refine ⟨?_,y,z⟩
  rw [show L^3=(⟨-3,-6⟩:E) by decide] at e
  have ea := congrArg E.a e
  have eb := congrArg E.b e
  simp only [add_a,add_b,mul_a,mul_b,zero_a,zero_b] at ea eb
  omega

theorem red3 (A b : C) (h : Pair (A*b^3)) :
    ∃ i j k : Fin 3, smallPair (A*(⟨residue i,residue j,residue k⟩ : C)^3) := by
  obtain ⟨i,x,hx⟩ := red b.x
  obtain ⟨j,y,hy⟩ := red b.y
  obtain ⟨k,z,hz⟩ := red b.z
  let d : C := ⟨x,y,z⟩
  let c : C := ⟨residue i,residue j,residue k⟩
  have he : b = c+I L*d := by apply eq <;> simp [I,c,d,hx,hy,hz]
  have hl : I L^2 * I (-(W^2)) = 1+1+1 := by decide
  refine ⟨i,j,k,redPair _ (A*(I (-(W^2))*(c^2*d+c*I L*d^2)+d^3)) ?_⟩
  change Pair (A*c^3+_)
  rw [ip,show A*c^3+I L^3*(A*(I (-(W^2))*(c^2*d+c*I L*d^2)+d^3)) = A*b^3 by
    rw [he]; linear_combination A*(I L*c^2*d+c*(I L)^2*d^2)*hl]
  exact h

def localTest (A : C) : Prop := ∀ i j k : Fin 3, i = 0 ∧ j = 0 ∧ k = 0 ∨
    ∀ x y z : Fin 3, ¬smallPair (A*(T^i.val*U^j.val*V^k.val)*
        (⟨residue x,residue y,residue z⟩ : C)^3)
instance (A : C) : Decidable (localTest A) := by unfold localTest; infer_instance

theorem reduceLift {A : C} (test : localTest A) (h : Lift A) :
    ∃ b, Pair (A*b^3) := by
  obtain ⟨p,hp,i,j,k,b,rfl⟩ := h
  obtain ⟨x,y,z,hr⟩ := red3 _ _ hp
  rcases (test i j k).resolve_right (fun h => h x y z hr) with ⟨rfl,rfl,rfl⟩
  exact ⟨b,by simpa using hp⟩
end C
-- 按降序排列齐次多项式的系数。下面的乘法卷积由 prod_ev 证明正确。
structure Form where
  v0 : E
  v1 : E
  v2 : E
  v3 : E
  v4 : E
  v5 : E
  v6 : E
  v7 : E
  v8 : E
  v9 : E
  deriving DecidableEq
structure Sextic where
  v0 : E
  v1 : E
  v2 : E
  v3 : E
  v4 : E
  v5 : E
  v6 : E
  v7 : E
  v8 : E
  v9 : E
  v10 : E
  v11 : E
  v12 : E
  v13 : E
  v14 : E
  v15 : E
  v16 : E
  v17 : E
  v18 : E
  v19 : E
  v20 : E
  v21 : E
  v22 : E
  v23 : E
  v24 : E
  v25 : E
  v26 : E
  v27 : E
  deriving DecidableEq
def Form.ev (f : Form) (p : C) : E :=
  f.v0*p.x^3 +
  f.v1*p.x^2*p.y +
  f.v2*p.x^2*p.z +
  f.v3*p.x*p.y^2 +
  f.v4*p.x*p.y*p.z +
  f.v5*p.x*p.z^2 +
  f.v6*p.y^3 +
  f.v7*p.y^2*p.z +
  f.v8*p.y*p.z^2 +
  f.v9*p.z^3
def Sextic.ev (f : Sextic) (p : C) : E :=
  f.v0*p.x^6 +
  f.v1*p.x^5*p.y +
  f.v2*p.x^5*p.z +
  f.v3*p.x^4*p.y^2 +
  f.v4*p.x^4*p.y*p.z +
  f.v5*p.x^4*p.z^2 +
  f.v6*p.x^3*p.y^3 +
  f.v7*p.x^3*p.y^2*p.z +
  f.v8*p.x^3*p.y*p.z^2 +
  f.v9*p.x^3*p.z^3 +
  f.v10*p.x^2*p.y^4 +
  f.v11*p.x^2*p.y^3*p.z +
  f.v12*p.x^2*p.y^2*p.z^2 +
  f.v13*p.x^2*p.y*p.z^3 +
  f.v14*p.x^2*p.z^4 +
  f.v15*p.x*p.y^5 +
  f.v16*p.x*p.y^4*p.z +
  f.v17*p.x*p.y^3*p.z^2 +
  f.v18*p.x*p.y^2*p.z^3 +
  f.v19*p.x*p.y*p.z^4 +
  f.v20*p.x*p.z^5 +
  f.v21*p.y^6 +
  f.v22*p.y^5*p.z +
  f.v23*p.y^4*p.z^2 +
  f.v24*p.y^3*p.z^3 +
  f.v25*p.y^2*p.z^4 +
  f.v26*p.y*p.z^5 +
  f.v27*p.z^6
def prod (a b : Form) : Sextic :=
  ⟨a.v0*b.v0,
    a.v0*b.v1 + a.v1*b.v0,
    a.v0*b.v2 + a.v2*b.v0,
    a.v0*b.v3 + a.v1*b.v1 + a.v3*b.v0,
    a.v0*b.v4 + a.v1*b.v2 + a.v2*b.v1 + a.v4*b.v0,
    a.v0*b.v5 + a.v2*b.v2 + a.v5*b.v0,
    a.v0*b.v6 + a.v1*b.v3 + a.v3*b.v1 + a.v6*b.v0,
    a.v0*b.v7 + a.v1*b.v4 + a.v2*b.v3 + a.v3*b.v2 + a.v4*b.v1 + a.v7*b.v0,
    a.v0*b.v8 + a.v1*b.v5 + a.v2*b.v4 + a.v4*b.v2 + a.v5*b.v1 + a.v8*b.v0,
    a.v0*b.v9 + a.v2*b.v5 + a.v5*b.v2 + a.v9*b.v0,
    a.v1*b.v6 + a.v3*b.v3 + a.v6*b.v1,
    a.v1*b.v7 + a.v2*b.v6 + a.v3*b.v4 + a.v4*b.v3 + a.v6*b.v2 + a.v7*b.v1,
    a.v1*b.v8 + a.v2*b.v7 + a.v3*b.v5 + a.v4*b.v4 + a.v5*b.v3 + a.v7*b.v2 + a.v8*b.v1,
    a.v1*b.v9 + a.v2*b.v8 + a.v4*b.v5 + a.v5*b.v4 + a.v8*b.v2 + a.v9*b.v1,
    a.v2*b.v9 + a.v5*b.v5 + a.v9*b.v2,
    a.v3*b.v6 + a.v6*b.v3,
    a.v3*b.v7 + a.v4*b.v6 + a.v6*b.v4 + a.v7*b.v3,
    a.v3*b.v8 + a.v4*b.v7 + a.v5*b.v6 + a.v6*b.v5 + a.v7*b.v4 + a.v8*b.v3,
    a.v3*b.v9 + a.v4*b.v8 + a.v5*b.v7 + a.v7*b.v5 + a.v8*b.v4 + a.v9*b.v3,
    a.v4*b.v9 + a.v5*b.v8 + a.v8*b.v5 + a.v9*b.v4,
    a.v5*b.v9 + a.v9*b.v5,
    a.v6*b.v6,
    a.v6*b.v7 + a.v7*b.v6,
    a.v6*b.v8 + a.v7*b.v7 + a.v8*b.v6,
    a.v6*b.v9 + a.v7*b.v8 + a.v8*b.v7 + a.v9*b.v6,
    a.v7*b.v9 + a.v8*b.v8 + a.v9*b.v7,
    a.v8*b.v9 + a.v9*b.v8,
    a.v9*b.v9⟩
def sum6 (a b : Sextic) : Sextic :=
  ⟨a.v0+b.v0,
    a.v1+b.v1,
    a.v2+b.v2,
    a.v3+b.v3,
    a.v4+b.v4,
    a.v5+b.v5,
    a.v6+b.v6,
    a.v7+b.v7,
    a.v8+b.v8,
    a.v9+b.v9,
    a.v10+b.v10,
    a.v11+b.v11,
    a.v12+b.v12,
    a.v13+b.v13,
    a.v14+b.v14,
    a.v15+b.v15,
    a.v16+b.v16,
    a.v17+b.v17,
    a.v18+b.v18,
    a.v19+b.v19,
    a.v20+b.v20,
    a.v21+b.v21,
    a.v22+b.v22,
    a.v23+b.v23,
    a.v24+b.v24,
    a.v25+b.v25,
    a.v26+b.v26,
    a.v27+b.v27⟩
def plus (a b : Form) : Form :=
  ⟨a.v0+b.v0,
    a.v1+b.v1,
    a.v2+b.v2,
    a.v3+b.v3,
    a.v4+b.v4,
    a.v5+b.v5,
    a.v6+b.v6,
    a.v7+b.v7,
    a.v8+b.v8,
    a.v9+b.v9⟩
def scale3 (r : E) (a : Form) : Form :=
  ⟨r*a.v0,
    r*a.v1,
    r*a.v2,
    r*a.v3,
    r*a.v4,
    r*a.v5,
    r*a.v6,
    r*a.v7,
    r*a.v8,
    r*a.v9⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem prod_ev (a b : Form) (p : C) :
    (prod a b).ev p = a.ev p * b.ev p := by
  simp only [Sextic.ev,prod,Form.ev]
  ring
set_option maxHeartbeats 1000000 in
theorem sum6_ev (a b : Sextic) (p : C) :
    (sum6 a b).ev p = a.ev p + b.ev p := by
  simp only [Sextic.ev,sum6]
  ring
theorem plus_ev (a b : Form) (p : C) :
    (plus a b).ev p = a.ev p + b.ev p := by
  simp only [Form.ev,plus]
  ring
theorem scale3_ev (r : E) (a : Form) (p : C) :
    (scale3 r a).ev p = r * a.ev p := by
  simp only [Form.ev,scale3]
  ring

theorem verifyProd {a b c d F : Form} (q : Form)
    (he : prod a b = sum6 (prod c d) (prod F q)) {p : C} (hp : F.ev p = 0) :
    a.ev p * b.ev p = c.ev p * d.ev p := by
  rw [← prod_ev,he,sum6_ev,prod_ev,prod_ev,hp,zero_mul,add_zero]

def three : E := ⟨3,0⟩
def six : E := ⟨6,0⟩
def raw (A : C) : Form :=
  ⟨A.x,three*W*A.z,three*W*A.y,three*W*A.y,six*W*A.x,three*W^2*A.z,
   W*A.x,three*W^2*A.z,three*W^2*A.y,W^2*A.x⟩

theorem raw_ev (A p : C) : (raw A).ev p = (A*p^3).x := by
  have h : three = 1+1+1 := by decide
  have k : six = three+three := by decide
  simp only [raw,Form.ev,k,h,pow_succ,pow_zero,one_mul,C.mul_x,C.mul_y,C.mul_z]
  ring

theorem zero_ev {A p : C} {F : Form} (he : scale3 three F = raw A)
    (h : (A*p^3).x = 0) : F.ev p = 0 := by
  apply mul_left_cancel₀ (show three ≠ 0 by decide)
  rw [← scale3_ev,he,raw_ev,h,mul_zero]

structure Ten where
  a : Form
  b : Form
  c : Form
  d : Form
  e : Form
  f : Form
  g : Form
  h : Form
  i : Form
  j : Form

def combo (H : Ten) (F : Form) (s : E) (r : Form) : Form :=
  plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (scale3 s F) (scale3 r.v0 H.a)) (scale3 r.v1 H.b)) (scale3 r.v2 H.c)) (scale3 r.v3 H.d)) (scale3 r.v4 H.e)) (scale3 r.v5 H.f)) (scale3 r.v6 H.g)) (scale3 r.v7 H.h)) (scale3 r.v8 H.i)) (scale3 r.v9 H.j)
theorem divcombo (H : Ten) (F : Form) (s : E) (r : Form) {p : C} {q : E} (hf : F.ev p = 0)
    (da : q ∣ H.a.ev p)
    (db : q ∣ H.b.ev p)
    (dc : q ∣ H.c.ev p)
    (dd : q ∣ H.d.ev p)
    (de : q ∣ H.e.ev p)
    (df : q ∣ H.f.ev p)
    (dg : q ∣ H.g.ev p)
    (dh : q ∣ H.h.ev p)
    (di : q ∣ H.i.ev p)
    (dj : q ∣ H.j.ev p)
    : q ∣ (combo H F s r).ev p := by
  simp only [combo,plus_ev,scale3_ev,hf,mul_zero,zero_add]
  exact (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (da.mul_left _) (db.mul_left _)) (dc.mul_left _)) (dd.mul_left _)) (de.mul_left _)) (df.mul_left _)) (dg.mul_left _)) (dh.mul_left _)) (di.mul_left _)) (dj.mul_left _))
def x3 (m : E) : Form := ⟨m^2,0,0,0,0,0,0,0,0,0⟩
theorem x3ev (m : E) (p : C) : (x3 m).ev p = m^2*p.x^3 := by simp [x3,Form.ev]
def y3 (m : E) : Form := ⟨0,0,0,0,0,0,m^2,0,0,0⟩
theorem y3ev (m : E) (p : C) : (y3 m).ev p = m^2*p.y^3 := by simp [y3,Form.ev]
def z3 (m : E) : Form := ⟨0,0,0,0,0,0,0,0,0,m^2⟩
theorem z3ev (m : E) (p : C) : (z3 m).ev p = m^2*p.z^3 := by simp [z3,Form.ev]

-- 前七个等式在 F = 0 上给出 cube_descent 的输入。
-- 后三个等式保证任一公共素因子必定整除 M 或向量的全部坐标。
structure Cert (M : E) (F : Form) (H : Ten) : Prop where
  h1 : ∃ q, prod H.a H.d = sum6 (prod H.b H.b) (prod F q)
  h2 : ∃ q, prod H.a H.e = sum6 (prod H.b H.c) (prod F q)
  h3 : ∃ q, prod H.a H.f = sum6 (prod H.c H.c) (prod F q)
  h4 : ∃ q, prod H.a H.g = sum6 (prod H.b H.d) (prod F q)
  h5 : ∃ q, prod H.a H.h = sum6 (prod H.b H.e) (prod F q)
  h6 : ∃ q, prod H.a H.i = sum6 (prod H.b H.f) (prod F q)
  h7 : ∃ q, prod H.a H.j = sum6 (prod H.c H.f) (prod F q)
  cx : ∃ s r, combo H F s r = x3 M
  cy : ∃ s r, combo H F s r = y3 M
  cz : ∃ s r, combo H F s r = z3 M

theorem Cert.cube {M : E} {F : Form} {H : Ten} (cert : Cert M F H)
    {b : C} (hb : C.Prim b) (hf : F.ev b = 0) (ha : H.a.ev b ≠ 0)
    (cp : IsCoprime (H.a.ev b) M) : ∃ u v : E, IsUnit u ∧ H.a.ev b = u*v^3 := by
  obtain ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,⟨_,h4⟩,⟨_,h5⟩,⟨_,h6⟩,⟨_,h7⟩,
    ⟨sx,rx,hx⟩,⟨sy,ry,hy⟩,⟨sz,rz,hz⟩⟩ := cert
  apply cube_descent _ _ _ _ _ _ _ _ _ _ ha (verifyProd _ h1 hf) (verifyProd _ h2 hf)
    (verifyProd _ h3 hf) (verifyProd _ h4 hf) (verifyProd _ h5 hf) (verifyProd _ h6 hf)
    (verifyProd _ h7 hf)
  intro p hp da db dc dd de df dg dh di dj
  have comb (s r) := divcombo H F s r hf da db dc dd de df dg dh di dj
  have dx := comb sx rx
  have dy := comb sy ry
  have dz := comb sz rz
  rw [hx,x3ev] at dx
  rw [hy,y3ev] at dy
  rw [hz,z3ev] at dz
  have k (x : E) (h : p ∣ M^2*x^3) : p ∣ x := by
    rcases hp.dvd_or_dvd h with h|h
    · exact (hp.not_isUnit (cp.isUnit_of_dvd' da (hp.dvd_of_dvd_pow h))).elim
    · exact hp.dvd_of_dvd_pow h
  exact hp.not_isUnit (hb p (k _ dx) (k _ dy) (k _ dz))

section Residues
variable {p : ℕ} [Fact p.Prime]

def redHom (r : ZMod p) (hr : r^2+r+1 = 0) : E →+* ZMod p where
  toFun a := a.a + r * a.b
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [E.mul_a,E.mul_b,Int.cast_sub,Int.cast_add,Int.cast_mul]
    linear_combination -(a.b : ZMod p)*b.b*hr

def evalT (φ : E →+* ZMod p) (s : ZMod p) (b : C) : ZMod p :=
  φ b.x + s*φ b.y + s^2*φ b.z

theorem evalT_mul (φ : E →+* ZMod p) (s : ZMod p) (hs : s^3=φ W) (b c : C) :
    evalT φ s (b*c) = evalT φ s b * evalT φ s c := by
  simp only [evalT,C.mul_x,C.mul_y,C.mul_z,map_add,map_mul,← hs]
  ring

theorem evalT_pow (φ : E →+* ZMod p) (s : ZMod p) (hs : s^3=φ W) (A b : C) :
    evalT φ s (A*b^3) = evalT φ s A * evalT φ s b ^ 3 := by
  simp only [pow_succ,pow_zero,one_mul,evalT_mul φ s hs]

theorem rn (φ : E →+* ZMod p) : φ W ≠ 0 := by
  have h : φ W ^ 3 = 1 := by rw [← map_pow,w3,map_one]
  intro k; rw [k] at h; simp at h

theorem pair_nonzero (φ : E →+* ZMod p) (y z : ZMod p)
    (hy : y^3 = φ W) (hz : z^3 = φ W) (hne : y ≠ z) (A b : C)
    (hc : C.Pair (A*b^3)) (h : evalT φ y b = 0) (k : evalT φ z b = 0) : False := by
  have h1 := evalT_pow φ y hy A b
  have h2 := evalT_pow φ z hz A b
  rw [h] at h1
  rw [k] at h2
  simp only [evalT,hc.1,map_zero,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] at h1 h2
  have yn : y ≠ 0 := fun e => rn φ (by rw [← hy,e]; simp)
  have zn : z ≠ 0 := fun e => rn φ (by rw [← hz,e]; simp)
  have h3 : φ (A*b^3).y + y*φ (A*b^3).z = 0 := by
    apply mul_left_cancel₀ yn
    linear_combination h1
  have h4 : φ (A*b^3).y + z*φ (A*b^3).z = 0 := by
    apply mul_left_cancel₀ zn
    linear_combination h2
  have e : φ (A*b^3).z = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h3 - h4
  rw [e,mul_zero,add_zero] at h3
  have cp := hc.2.2.2.map φ
  rw [h3,e] at cp
  exact not_isCoprime_zero_zero cp

theorem cycle_eq (φ : E →+* ZMod p) (y z t l : ZMod p)
    (hy : y^3=φ W) (hz : z^3=φ W) (ht : t^3=φ W)
    (s : t+y+z=0) (s' : t^2+y^2+z^2=0)
    (A b : C) (h : (A*b^3).x=0) (ha : evalT φ t A=0)
    (hn : evalT φ y A ≠ 0) (he : evalT φ z A = -evalT φ y A*l^3) :
    evalT φ y b ^ 3 = (l*evalT φ z b)^3 := by
  have sum : evalT φ t (A*b^3) + evalT φ y (A*b^3) + evalT φ z (A*b^3) = 0 := by
    simp only [evalT,h,map_zero]
    linear_combination φ (A*b^3).y*s + φ (A*b^3).z*s'
  rw [evalT_pow φ t ht,evalT_pow φ y hy,evalT_pow φ z hz,ha,he] at sum
  apply mul_left_cancel₀ hn
  linear_combination sum

-- 将 b 乘以 T 循环置换三条直线，使其落在 Y = l Z 上。
theorem align (φ : E →+* ZMod p) (y z l : ZMod p) (hy : y^3=φ W)
    (hz : z^3=φ W) (he : z=φ W*y) (A b : C) (hc : C.Pair (A*b^3))
    (hn : evalT φ z b ≠ 0) (h : evalT φ y b ^ 3 = (l*evalT φ z b)^3) :
    ∃ q : C, C.Prim q ∧ (A*q^3).x = 0 ∧ evalT φ z q ≠ 0 ∧
      evalT φ y q = l*evalT φ z q := by
  have h0 : (evalT φ y b-l*evalT φ z b)*(evalT φ y b-φ W*(l*evalT φ z b))*
      (evalT φ y b-φ W^2*(l*evalT φ z b)) = 0 := by
    have h1 : φ W^2+φ W+1 = 0 := by rw [← map_pow,w2,map_sub,map_neg,map_one]; ring
    have h2 : φ W^3=1 := by rw [← map_pow,w3,map_one]
    generalize evalT φ y b = Y, l*evalT φ z b = Z at h ⊢
    linear_combination h + (-Y^2*Z+Y*Z^2)*h1 + (Y*Z^2-Z^3)*h2
  have kt (u : C) (e : (A*u^3).x = 0) : (A*(C.T*u)^3).x = 0 := by
    rw [mul_pow,show C.T^3=C.I W by decide,← mul_assoc,mul_comm A, mul_assoc]
    simp [C.I,e]
  have zn : z ≠ 0 := fun e => rn φ (by rw [← hz,e]; simp)
  have rz (d : ZMod p) (hd : d^3 = φ W) (q : C) :
      evalT φ d (C.T*q) = d * evalT φ d q := by
    rw [evalT_mul φ d hd,show evalT φ d C.T = d by simp [evalT,C.T]]
  have pr := C.prim_of_pair hc
  rcases mul_eq_zero.mp h0 with h0|h0
  · rcases mul_eq_zero.mp h0 with h0|h0
    · exact ⟨b,pr,hc.1,hn,sub_eq_zero.mp h0⟩
    · refine ⟨C.T*b,C.primT pr,kt _ hc.1,by rw [rz z hz]; exact mul_ne_zero zn hn,?_⟩
      rw [rz y hy,rz z hz,sub_eq_zero.mp h0,he]; ring
  · refine ⟨C.T*(C.T*b),C.primT (C.primT pr),kt _ (kt _ hc.1),?_,?_⟩
    · rw [rz z hz,rz z hz]; exact mul_ne_zero zn (mul_ne_zero zn hn)
    · rw [rz y hy,rz y hy,rz z hz,rz z hz,sub_eq_zero.mp h0,he]; ring

-- 在这条直线上消去首坐标，核对 H.a 的限制为 d Z³ 的四个系数。
structure Branch (φ : E →+* ZMod p) (y z l d a b : ZMod p) (f : Form) : Prop where
  ln : 1-l ≠ 0
  ka : (1-l)*a = l*z-y
  kb : (1-l)*b = l*z^2-y^2
  c0 : φ f.v0*a^3+φ f.v1*a^2+φ f.v3*a+φ f.v6 = d*(a+z)^3
  c1 : 3*φ f.v0*a^2*b+2*φ f.v1*a*b+φ f.v2*a^2+φ f.v3*b+φ f.v4*a+φ f.v7 =
    3*d*(a+z)^2*(b+z^2)
  c2 : 3*φ f.v0*a*b^2+φ f.v1*b^2+2*φ f.v2*a*b+φ f.v4*b+φ f.v5*a+φ f.v8 =
    3*d*(a+z)*(b+z^2)^2
  c3 : φ f.v0*b^3+φ f.v2*b^2+φ f.v5*b+φ f.v9 = d*(b+z^2)^3

theorem Branch.eval {φ : E →+* ZMod p} {y z l d a b : ZMod p} {f : Form}
    (hb : Branch φ y z l d a b f) (q : C) (h : evalT φ y q = l*evalT φ z q) :
    φ (f.ev q) = d*(evalT φ z q)^3 := by
  have k : φ q.x = a*φ q.y+b*φ q.z := by
    apply mul_left_cancel₀ hb.ln
    unfold evalT at h
    linear_combination h - φ q.y*hb.ka - φ q.z*hb.kb
  simp only [Form.ev,map_add,map_mul,map_pow,evalT,k]
  linear_combination (φ q.y)^3*hb.c0+(φ q.y)^2*φ q.z*hb.c1+φ q.y*(φ q.z)^2*hb.c2+
    (φ q.z)^3*hb.c3

theorem cube_unit (φ : E →+* ZMod p) (t : ZMod p) (ht : t^3=φ W) (u : E)
    (hu : IsUnit u) : ∃ r : ZMod p, φ u = r^3 := by
  rcases units hu with h|h|h|h|h|h <;> rw [h]
  · exact ⟨1,by simp⟩
  · exact ⟨-1,by rw [map_neg,map_one]; ring⟩
  · exact ⟨t,ht.symm⟩
  · exact ⟨-t,by rw [map_neg,← ht]; ring⟩
  · exact ⟨t^2,by rw [map_pow,← ht]; ring⟩
  · exact ⟨-(t^2),by rw [map_neg,map_pow,← ht]; ring⟩

theorem obstruct {A : C} {F : Form} {H : Ten} {M π : E}
    (cert : Cert M F H) (rawA : scale3 three F = raw A) (hπ : Prime π)
    (hm : M ∣ π^2) (φ : E →+* ZMod p) (y z t l d a b : ZMod p)
    (hφ : φ π = 0) (hy : y^3=φ W) (hz : z^3=φ W) (ht : t^3=φ W)
    (hzy : z=φ W*y) (hne : y ≠ z) (s : t+y+z=0) (s' : t^2+y^2+z^2=0)
    (ha : evalT φ t A=0) (hn : evalT φ y A ≠ 0)
    (he : evalT φ z A = -evalT φ y A*l^3)
    (hb : Branch φ y z l d a b H.a) (hd : d ≠ 0)
    (nd : ∀ u : ZMod p, d ≠ u^3)
    (lift : ∃ v, C.Pair (A*v^3)) : False := by
  obtain ⟨v,hv⟩ := lift
  have eq := cycle_eq φ y z t l hy hz ht s s' A v hv.1 ha hn he
  have hvz : evalT φ z v ≠ 0 := by
    intro e
    rw [e,mul_zero] at eq
    have hy0 : evalT φ y v = 0 := by simpa using eq
    exact pair_nonzero φ y z hy hz hne A v hv hy0 e
  obtain ⟨q,pr,hq,qn,eq'⟩ := align φ y z l hy hz hzy A v hv hvz eq
  have hh := hb.eval q eq'
  have hn' : φ (H.a.ev q) ≠ 0 := by rw [hh]; exact mul_ne_zero hd (pow_ne_zero _ qn)
  have hp : IsCoprime π (H.a.ev q) := by
    apply hπ.coprime_iff_not_dvd.mpr
    rintro ⟨k,hk⟩
    exact hn' (by rw [hk,map_mul,hφ,zero_mul])
  have cp := ((hp.mul_left hp).of_isCoprime_of_dvd_left (show M ∣ π*π by rwa [← pow_two])).symm
  obtain ⟨u,w,hu,hw⟩ := cert.cube pr (zero_ev rawA hq)
    (fun e => hn' (by rw [e,map_zero])) cp
  obtain ⟨r,hr⟩ := cube_unit φ t ht u hu
  rw [hw,map_mul,hr,map_pow,← mul_pow] at hh
  exact nd (r*φ w/evalT φ z q) (by rw [div_pow,hh,mul_div_cancel_right₀ _ (pow_ne_zero _ qn)])
end Residues
namespace Case19
def M : E := ⟨-16,5⟩
def A : C := ⟨⟨0,-3⟩,⟨-4,-2⟩,⟨0,1⟩⟩
def F : Form := ⟨⟨0,-1⟩,⟨-1,-1⟩,⟨2,-2⟩,⟨2,-2⟩,⟨6,6⟩,⟨1,0⟩,⟨1,1⟩,⟨1,0⟩,⟨2,4⟩,⟨-1,0⟩⟩
def H : Ten :=
  ⟨⟨⟨0,0⟩,⟨66,170⟩,⟨-317,112⟩,⟨256,415⟩,⟨-691,410⟩,⟨-555,-373⟩,⟨-94,44⟩,⟨-25,93⟩,⟨-517,-87⟩,⟨-165,-321⟩⟩,
   ⟨⟨0,0⟩,⟨17,-77⟩,⟨278,264⟩,⟨222,71⟩,⟨213,481⟩,⟨-7,215⟩,⟨19,66⟩,⟨47,55⟩,⟨-18,208⟩,⟨-138,-42⟩⟩,
   ⟨⟨0,0⟩,⟨175,90⟩,⟨-126,223⟩,⟨-96,24⟩,⟨56,-106⟩,⟨-153,176⟩,⟨-15,-32⟩,⟨-35,-5⟩,⟨39,-61⟩,⟨-16,53⟩⟩,
   ⟨⟨0,0⟩,⟨-120,-30⟩,⟨40,-189⟩,⟨-35,-198⟩,⟨360,128⟩,⟨128,23⟩,⟨54,21⟩,⟨34,-22⟩,⟨202,165⟩,⟨-11,73⟩⟩,
   ⟨⟨0,0⟩,⟨-2,-144⟩,⟨267,178⟩,⟨210,149⟩,⟨-120,146⟩,⟨159,159⟩,⟨-20,33⟩,⟨49,57⟩,⟨-149,21⟩,⟨-9,-22⟩⟩,
   ⟨⟨0,0⟩,⟨157,129⟩,⟨-67,172⟩,⟨-173,153⟩,⟨-381,-503⟩,⟨29,97⟩,⟨-73,-86⟩,⟨-61,9⟩,⟨-94,-319⟩,⟨123,50⟩⟩,
   ⟨⟨0,0⟩,⟨69,148⟩,⟨-197,-74⟩,⟨-221,-47⟩,⟨-63,-299⟩,⟨-74,-87⟩,⟨-19,-60⟩,⟨-51,-35⟩,⟨47,-153⟩,⟨74,48⟩⟩,
   ⟨⟨0,0⟩,⟨-180,-66⟩,⟨-9,-191⟩,⟨4,-232⟩,⟨293,160⟩,⟨50,-73⟩,⟨69,35⟩,⟨38,-41⟩,⟨175,188⟩,⟨-21,25⟩⟩,
   ⟨⟨0,0⟩,⟨38,-163⟩,⟨211,117⟩,⟨314,260⟩,⟨-94,269⟩,⟨86,51⟩,⟨-29,54⟩,⟨63,101⟩,⟨-195,54⟩,⟨-41,-77⟩⟩,
   ⟨⟨0,0⟩,⟨231,231⟩,⟨-61,147⟩,⟨-238,141⟩,⟨-459,-284⟩,⟨-52,-5⟩,⟨-69,-82⟩,⟨-119,-58⟩,⟨-204,-316⟩,⟨67,-35⟩⟩⟩
theorem raw_check : scale3 three F = raw A := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem checks : Cert M F H := by
  constructor
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨11553,2820⟩,⟨6996,26062⟩,⟨-7573,900⟩,⟨1326,3331⟩,⟨2711,4094⟩,⟨-4805,9421⟩,⟨-7968,-5091⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-5208,14443⟩,⟨-46101,-35795⟩,⟨5641,-10675⟩,⟨-5948,-4549⟩,⟨-4271,184⟩,⟨-17231,-24646⟩,⟨10011,-3873⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-23967,-34093⟩,⟨68626,-13639⟩,⟨11195,35828⟩,⟨8720,-2725⟩,⟨88,-5623⟩,⟨46020,16755⟩,⟨1692,27178⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-6174,-16256⟩,⟨29054,442⟩,⟨7953,9721⟩,⟨4867,81⟩,⟨1738,-2303⟩,⟨18910,9027⟩,⟨1386,9720⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20816,10462⟩,⟨7764,40623⟩,⟨-10940,-2989⟩,⟨1077,6545⟩,⟨3881,6120⟩,⟨-8063,14726⟩,⟨-11172,-8151⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-5759,17616⟩,⟨-54753,-21449⟩,⟨-4676,-15957⟩,⟨-7952,-4013⟩,⟨-8446,-2189⟩,⟨-26431,-24298⟩,⟨3078,-11115⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-30040,-39889⟩,⟨45104,-52361⟩,⟨27713,32787⟩,⟨7406,-4345⟩,⟨5322,-7033⟩,⟨46918,-267⟩,⟨17672,30036⟩⟩,by decide +kernel⟩
  · exact ⟨⟨416,231⟩,⟨⟨2,3⟩,⟨2,1⟩,⟨2,-3⟩,⟨7,0⟩,⟨1,13⟩,⟨-2,-2⟩,⟨-4,-4⟩,⟨11,-6⟩,⟨7,4⟩,⟨0,0⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨5,9⟩,⟨16,-8⟩,⟨4,11⟩,⟨25,-1⟩,⟨42,87⟩,⟨-2,-2⟩,⟨-28,-51⟩,⟨120,-31⟩,⟨62,50⟩,⟨0,0⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨-1,-1⟩,⟨-7,-5⟩,⟨6,2⟩,⟨0,22⟩,⟨-31,-30⟩,⟨11,0⟩,⟨4,-11⟩,⟨12,20⟩,⟨-4,3⟩,⟨0,0⟩⟩,by decide +kernel⟩
end Case19
namespace Case19

def π₀ : E := ⟨-5,-2⟩
def P : C := ⟨⟨-1,0⟩,⟨-1,0⟩,⟨-1,-1⟩⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem local_check : C.localTest A := by decide +kernel

set_option maxRecDepth 8000 in
theorem exclude : ¬cubeSum (M.a,M.b) := by
  intro sol
  have hp : Prime π₀ := enPrime (by decide +kernel)
  have hm : M ∣ π₀^2 := ⟨⟨-1,-1⟩,by decide +kernel⟩
  have h1 := firstDescent hp (fun h => absurd (normSmaller lp.ne_zero h) (by decide +kernel))
    (show π₀ ∣ M from ⟨⟨2,-3⟩,by decide +kernel⟩) hm (by decide +kernel) sol
  have h2 := C.liftCover (A := A) (by decide +kernel) h1
    (show Prime P from C.cprime (by decide +kernel))
    ⟨⟨⟨1,2⟩,⟨2,-1⟩,⟨-1,-1⟩⟩,by decide +kernel⟩ ⟨⟨⟨1,-2⟩,⟨3,2⟩,⟨0,3⟩⟩,by decide +kernel⟩
    (by decide +kernel)
  let : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
  let φ := redHom (7 : ZMod 19) (by decide +kernel)
  have br : Branch φ 9 6 15 14 1 12 H.a := by
    unfold φ
    constructor <;> decide +kernel
  have nd : ∀ u : ZMod 19, (14 : ZMod 19) ≠ u^3 := by
    intro u h
    have hn : u ≠ 0 := by
      intro he
      rw [he] at h
      revert h
      decide +kernel
    have hh := ZMod.pow_card_sub_one_eq_one hn
    rw [show 19-1=3*6 by decide,pow_mul,← h] at hh
    revert hh
    decide +kernel
  refine obstruct checks raw_check hp hm φ 9 6 4 15 14 1 12
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ br ?_ nd (C.reduceLift local_check h2)
  all_goals decide +kernel

end Case19

namespace Case109
def M : E := ⟨-7,5⟩
def A : C := ⟨⟨-3,-3⟩,⟨-2,-1⟩,⟨-2,1⟩⟩
def F : Form := ⟨⟨-1,-1⟩,⟨-1,-3⟩,⟨1,-1⟩,⟨1,-1⟩,⟨6,0⟩,⟨3,2⟩,⟨1,0⟩,⟨3,2⟩,⟨1,2⟩,⟨0,1⟩⟩
def H : Ten :=
  ⟨⟨⟨0,0⟩,⟨4,10⟩,⟨15,-1⟩,⟨3,11⟩,⟨-9,-5⟩,⟨-11,25⟩,⟨6,6⟩,⟨-45,-16⟩,⟨34,13⟩,⟨-13,-10⟩⟩,
   ⟨⟨0,0⟩,⟨2,3⟩,⟨24,17⟩,⟨3,1⟩,⟨-3,38⟩,⟨-32,8⟩,⟨7,11⟩,⟨-27,-21⟩,⟨-32,3⟩,⟨-14,-20⟩⟩,
   ⟨⟨0,0⟩,⟨7,4⟩,⟨-19,-17⟩,⟨14,21⟩,⟨-3,-37⟩,⟨16,-15⟩,⟨9,7⟩,⟨-19,-3⟩,⟨49,2⟩,⟨16,14⟩⟩,
   ⟨⟨0,0⟩,⟨9,-3⟩,⟨9,19⟩,⟨26,14⟩,⟨-32,25⟩,⟨-43,-27⟩,⟨2,20⟩,⟨-5,-2⟩,⟨-14,-33⟩,⟨11,-13⟩⟩,
   ⟨⟨0,0⟩,⟨-5,2⟩,⟨2,-4⟩,⟨-10,0⟩,⟨18,-8⟩,⟨23,23⟩,⟨4,-1⟩,⟨-4,-16⟩,⟨-4,31⟩,⟨-16,6⟩⟩,
   ⟨⟨0,0⟩,⟨16,12⟩,⟨-6,-14⟩,⟨27,32⟩,⟨-1,-8⟩,⟨3,-28⟩,⟨11,14⟩,⟨-17,13⟩,⟨30,-22⟩,⟨31,5⟩⟩,
   ⟨⟨0,0⟩,⟨27,12⟩,⟨8,20⟩,⟨35,62⟩,⟨-58,24⟩,⟨-29,-31⟩,⟨-33,5⟩,⟨-61,-17⟩,⟨-20,-18⟩,⟨5,4⟩⟩,
   ⟨⟨0,0⟩,⟨-13,-7⟩,⟨-12,-11⟩,⟨-10,-23⟩,⟨10,-29⟩,⟨9,3⟩,⟨14,5⟩,⟨45,6⟩,⟨15,-5⟩,⟨6,-11⟩⟩,
   ⟨⟨0,0⟩,⟨10,12⟩,⟨14,10⟩,⟨3,24⟩,⟨14,37⟩,⟨-4,18⟩,⟨-3,5⟩,⟨-35,-10⟩,⟨-23,19⟩,⟨-19,16⟩⟩,
   ⟨⟨0,0⟩,⟨13,4⟩,⟨14,-1⟩,⟨38,29⟩,⟨48,11⟩,⟨48,-1⟩,⟨23,16⟩,⟨28,46⟩,⟨34,-6⟩,⟨35,-6⟩⟩⟩
theorem raw_check : scale3 three F = raw A := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem checks : Cert M F H := by
  constructor
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-105,-34⟩,⟨191,175⟩,⟨232,99⟩,⟨-36,-21⟩,⟨194,-123⟩,⟨-493,321⟩,⟨-162,69⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨79,37⟩,⟨26,-112⟩,⟨-376,-183⟩,⟨44,-47⟩,⟨-154,328⟩,⟨381,-350⟩,⟨166,-212⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-48,-137⟩,⟨-454,44⟩,⟨575,399⟩,⟨-50,-11⟩,⟨-23,-295⟩,⟨-222,143⟩,⟨-164,413⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-168,-207⟩,⟨15,36⟩,⟨-26,221⟩,⟨-22,-140⟩,⟨734,410⟩,⟨-600,-350⟩,⟨-153,-389⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨71,105⟩,⟨92,90⟩,⟨170,-137⟩,⟨15,36⟩,⟨-308,-107⟩,⟨91,153⟩,⟨149,532⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,-68⟩,⟨90,-2⟩,⟨-346,-220⟩,⟨29,-83⟩,⟨77,272⟩,⟨324,-29⟩,⟨-9,-741⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-6,-58⟩,⟨-559,-208⟩,⟨160,493⟩,⟨41,33⟩,⟨-533,-429⟩,⟨-241,-186⟩,⟨165,941⟩⟩,by decide +kernel⟩
  · exact ⟨⟨95,119⟩,⟨⟨-2,-9⟩,⟨31,40⟩,⟨6,8⟩,⟨-51,-43⟩,⟨-46,-66⟩,⟨-9,-7⟩,⟨25,11⟩,⟨60,39⟩,⟨23,23⟩,⟨0,0⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨1,4⟩,⟨-9,-7⟩,⟨-7,-6⟩,⟨-1,-9⟩,⟨-2,-8⟩,⟨2,0⟩,⟨5,5⟩,⟨6,3⟩,⟨3,1⟩,⟨0,0⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨-1,2⟩,⟨2,-7⟩,⟨-1,-4⟩,⟨-2,6⟩,⟨0,8⟩,⟨2,3⟩,⟨1,-3⟩,⟨0,-7⟩,⟨-4,-3⟩,⟨0,0⟩⟩,by decide +kernel⟩
end Case109
namespace Case109

def π₀ : E := ⟨7,-5⟩
def P : C := ⟨⟨-3,-3⟩,⟨-2,-1⟩,⟨-2,1⟩⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem local_check : C.localTest A := by decide +kernel

set_option maxRecDepth 8000 in
theorem exclude : ¬cubeSum (M.a,M.b) := by
  intro sol
  have hp : Prime π₀ := enPrime (by decide +kernel)
  have hm : M ∣ π₀^2 := ⟨⟨-7,5⟩,by decide +kernel⟩
  have h1 := firstDescent hp (fun h => absurd (normSmaller lp.ne_zero h) (by decide +kernel))
    (show π₀ ∣ M from ⟨⟨-1,0⟩,by decide +kernel⟩) hm (by decide +kernel) sol
  have h2 := C.liftCover (A := A) (by decide +kernel) h1
    (show Prime P from C.cprime (by decide +kernel))
    ⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,by decide +kernel⟩ ⟨⟨⟨-3,-3⟩,⟨-2,-1⟩,⟨-2,1⟩⟩,by decide +kernel⟩
    (by decide +kernel)
  let : Fact (Nat.Prime 109) := ⟨by decide +kernel⟩
  let φ := redHom (45 : ZMod 109) (by decide +kernel)
  have br : Branch φ 75 105 101 79 80 39 H.a := by
    unfold φ
    constructor <;> decide +kernel
  have nd : ∀ u : ZMod 109, (79 : ZMod 109) ≠ u^3 := by
    intro u h
    have hn : u ≠ 0 := by
      intro he
      rw [he] at h
      revert h
      decide +kernel
    have hh := ZMod.pow_card_sub_one_eq_one hn
    rw [show 109-1=3*36 by decide,pow_mul,← h] at hh
    revert hh
    decide +kernel
  refine obstruct checks raw_check hp hm φ 75 105 38 101 79 80 39
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ br ?_ nd (C.reduceLift local_check h2)
  all_goals decide +kernel

end Case109

namespace Case379
def M : E := ⟨-22,-7⟩
def A : C := ⟨⟨3,0⟩,⟨2,1⟩,⟨-1,3⟩⟩
def F : Form := ⟨⟨1,0⟩,⟨-3,-4⟩,⟨-1,1⟩,⟨-1,1⟩,⟨0,6⟩,⟨4,1⟩,⟨0,1⟩,⟨4,1⟩,⟨-1,-2⟩,⟨-1,-1⟩⟩
def H : Ten :=
  ⟨⟨⟨0,0⟩,⟨-30,-57⟩,⟨5,12⟩,⟨-85,72⟩,⟨45,-101⟩,⟨-47,23⟩,⟨68,3⟩,⟨-115,-50⟩,⟨6,26⟩,⟨32,27⟩⟩,
   ⟨⟨0,0⟩,⟨-28,15⟩,⟨22,-6⟩,⟨101,102⟩,⟨-90,-127⟩,⟨-1,33⟩,⟨-38,-66⟩,⟨-40,80⟩,⟨49,42⟩,⟨23,-10⟩⟩,
   ⟨⟨0,0⟩,⟨-19,-113⟩,⟨-28,18⟩,⟨-331,-32⟩,⟨250,101⟩,⟨-84,-41⟩,⟨149,129⟩,⟨-106,-137⟩,⟨9,10⟩,⟨16,26⟩⟩,
   ⟨⟨0,0⟩,⟨15,12⟩,⟨-14,-15⟩,⟨40,-33⟩,⟨-101,13⟩,⟨43,23⟩,⟨-41,19⟩,⟨146,113⟩,⟨25,-57⟩,⟨-32,-37⟩⟩,
   ⟨⟨0,0⟩,⟨-81,-17⟩,⟨42,27⟩,⟨120,288⟩,⟨70,-195⟩,⟨-73,-13⟩,⟨30,-91⟩,⟨-144,-19⟩,⟨4,22⟩,⟨25,26⟩⟩,
   ⟨⟨0,0⟩,⟨61,-155⟩,⟨-117,-21⟩,⟨-752,-434⟩,⟨410,592⟩,⟨-26,-121⟩,⟨139,378⟩,⟨96,-177⟩,⟨-15,-69⟩,⟨-15,31⟩⟩,
   ⟨⟨0,0⟩,⟨6,15⟩,⟨-7,5⟩,⟨-25,-43⟩,⟨59,69⟩,⟨-4,-26⟩,⟨50,46⟩,⟨22,-139⟩,⟨-131,-81⟩,⟨-17,25⟩⟩,
   ⟨⟨0,0⟩,⟨-1,38⟩,⟨14,-4⟩,⟨211,48⟩,⟨-230,-221⟩,⟨19,60⟩,⟨-95,-43⟩,⟨86,152⟩,⟨6,18⟩,⟨19,-11⟩⟩,
   ⟨⟨0,0⟩,⟨-158,-112⟩,⟨36,61⟩,⟨-58,524⟩,⟨509,-36⟩,⟨-157,-142⟩,⟨254,21⟩,⟨-222,-312⟩,⟨-90,26⟩,⟨21,51⟩⟩,
   ⟨⟨0,0⟩,⟨246,-92⟩,⟨-259,-194⟩,⟨-1108,-1253⟩,⟨-37,1192⟩,⟨323,32⟩,⟨-270,614⟩,⟨680,17⟩,⟨62,-143⟩,⟨-116,-66⟩⟩⟩
theorem raw_check : scale3 three F = raw A := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem checks : Cert M F H := by
  constructor
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-325,534⟩,⟨548,-687⟩,⟨-338,237⟩,⟨385,-67⟩,⟨-1393,-47⟩,⟨551,985⟩,⟨489,35⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-766,-416⟩,⟨660,1726⟩,⟨394,-357⟩,⟨936,539⟩,⟨241,-354⟩,⟨323,499⟩,⟨-107,-637⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1743,813⟩,⟨-654,-1793⟩,⟨-793,75⟩,⟨428,-2758⟩,⟨-3809,-1746⟩,⟨725,2832⟩,⟨406,-491⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1275,354⟩,⟨-674,-180⟩,⟨303,217⟩,⟨-548,-450⟩,⟨1296,1825⟩,⟨1604,-351⟩,⟨-567,-680⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-327,1567⟩,⟨2356,-663⟩,⟨-968,-308⟩,⟨633,-815⟩,⟨-3319,-522⟩,⟨872,243⟩,⟨150,220⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-2261,-1598⟩,⟨-1052,4041⟩,⟨2148,-109⟩,⟨3174,2457⟩,⟨1405,1429⟩,⟨-787,-1508⟩,⟨351,-319⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6050,4957⟩,⟨-1886,-6354⟩,⟨-2621,-610⟩,⟨5760,-7849⟩,⟨-9858,-2861⟩,⟨-2790,1972⟩,⟨2762,1878⟩⟩,by decide +kernel⟩
  · exact ⟨⟨435,259⟩,⟨⟨7,9⟩,⟨-58,-41⟩,⟨-2,16⟩,⟨-7,66⟩,⟨57,11⟩,⟨-4,-6⟩,⟨27,13⟩,⟨-9,-29⟩,⟨-4,6⟩,⟨0,0⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨24,-1⟩,⟨-14,-38⟩,⟨-9,12⟩,⟨-21,-15⟩,⟨14,19⟩,⟨-3,-7⟩,⟨-6,1⟩,⟨5,-1⟩,⟨-4,-1⟩,⟨0,0⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨-13,-32⟩,⟨-24,29⟩,⟨12,27⟩,⟨9,30⟩,⟨-1,-26⟩,⟨-4,-6⟩,⟨9,14⟩,⟨-12,-8⟩,⟨3,4⟩,⟨0,0⟩⟩,by decide +kernel⟩
end Case379
namespace Case379

def π₀ : E := ⟨22,7⟩
def P : C := ⟨⟨3,0⟩,⟨2,1⟩,⟨-1,3⟩⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem local_check : C.localTest A := by decide +kernel

set_option maxRecDepth 8000 in
theorem exclude : ¬cubeSum (M.a,M.b) := by
  intro sol
  have hp : Prime π₀ := enPrime (by decide +kernel)
  have hm : M ∣ π₀^2 := ⟨⟨-22,-7⟩,by decide +kernel⟩
  have h1 := firstDescent hp (fun h => absurd (normSmaller lp.ne_zero h) (by decide +kernel))
    (show π₀ ∣ M from ⟨⟨-1,0⟩,by decide +kernel⟩) hm (by decide +kernel) sol
  have h2 := C.liftCover (A := A) (by decide +kernel) h1
    (show Prime P from C.cprime (by decide +kernel))
    ⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,by decide +kernel⟩ ⟨⟨⟨3,0⟩,⟨2,1⟩,⟨-1,3⟩⟩,by decide +kernel⟩
    (by decide +kernel)
  let : Fact (Nat.Prime 379) := ⟨by decide +kernel⟩
  let φ := redHom (51 : ZMod 379) (by decide +kernel)
  have br : Branch φ 339 234 251 189 153 235 H.a := by
    unfold φ
    constructor <;> decide +kernel
  have nd : ∀ u : ZMod 379, (189 : ZMod 379) ≠ u^3 := by
    intro u h
    have hn : u ≠ 0 := by
      intro he
      rw [he] at h
      revert h
      decide +kernel
    have hh := ZMod.pow_card_sub_one_eq_one hn
    rw [show 379-1=3*126 by decide,pow_mul,← h] at hh
    revert hh
    decide +kernel
  refine obstruct checks raw_check hp hm φ 339 234 185 251 189 153 235
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ br ?_ nd (C.reduceLift local_check h2)
  all_goals decide +kernel

end Case379

namespace Case577
def M : E := ⟨-19,8⟩
def A : C := ⟨⟨-3,-3⟩,⟨0,0⟩,⟨-2,-2⟩⟩
def F : Form := ⟨⟨-1,-1⟩,⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,0⟩,⟨0,2⟩,⟨1,0⟩,⟨0,2⟩,⟨0,0⟩,⟨0,1⟩⟩
def H : Ten :=
  ⟨⟨⟨0,0⟩,⟨-9,12⟩,⟨57,-11⟩,⟨-3,1⟩,⟨91,193⟩,⟨45,66⟩,⟨-8,-9⟩,⟨57,-30⟩,⟨260,548⟩,⟨-61,-10⟩⟩,
   ⟨⟨0,0⟩,⟨45,-16⟩,⟨36,30⟩,⟨-7,34⟩,⟨-109,-100⟩,⟨1,-33⟩,⟨28,-10⟩,⟨-14,228⟩,⟨-380,-195⟩,⟨17,-48⟩⟩,
   ⟨⟨0,0⟩,⟨9,22⟩,⟨41,59⟩,⟨-9,-13⟩,⟨-24,9⟩,⟨37,41⟩,⟨21,22⟩,⟨-52,-39⟩,⟨-214,-78⟩,⟨50,-14⟩⟩,
   ⟨⟨0,0⟩,⟨-38,63⟩,⟨-36,1⟩,⟨-100,-69⟩,⟨-15,3⟩,⟨33,4⟩,⟨-75,33⟩,⟨-266,-344⟩,⟨154,-144⟩,⟨44,33⟩⟩,
   ⟨⟨0,0⟩,⟨-23,-27⟩,⟨-27,-29⟩,⟨-6,-51⟩,⟨-17,-75⟩,⟨24,25⟩,⟨-6,-23⟩,⟨-13,-67⟩,⟨89,-62⟩,⟨40,62⟩⟩,
   ⟨⟨0,0⟩,⟨13,0⟩,⟨9,15⟩,⟨34,26⟩,⟨27,-9⟩,⟨3,25⟩,⟨0,12⟩,⟨46,7⟩,⟨1,-48⟩,⟨15,61⟩⟩,
   ⟨⟨0,0⟩,⟨31,-32⟩,⟨-27,-49⟩,⟨222,80⟩,⟨-22,-55⟩,⟨-1,45⟩,⟨-69,-169⟩,⟨374,111⟩,⟨97,250⟩,⟨-12,29⟩⟩,
   ⟨⟨0,0⟩,⟨-37,32⟩,⟨30,-17⟩,⟨-6,2⟩,⟨75,97⟩,⟨-42,-25⟩,⟨30,-7⟩,⟨81,45⟩,⟨37,115⟩,⟨-57,-17⟩⟩,
   ⟨⟨0,0⟩,⟨-33,-55⟩,⟨24,20⟩,⟨45,22⟩,⟨-109,-21⟩,⟨25,-12⟩,⟨-4,13⟩,⟨32,3⟩,⟨14,51⟩,⟨-32,-34⟩⟩,
   ⟨⟨0,0⟩,⟨34,13⟩,⟨-14,-4⟩,⟨-26,20⟩,⟨44,-80⟩,⟨29,66⟩,⟨-12,-25⟩,⟨38,75⟩,⟨-2,-10⟩,⟨-20,3⟩⟩⟩
theorem raw_check : scale3 three F = raw A := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem checks : Cert M F H := by
  constructor
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨83,-2100⟩,⟨-1741,-7102⟩,⟨796,-1641⟩,⟨213,1368⟩,⟨-5293,-8127⟩,⟨-4880,-14162⟩,⟨2152,339⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨907,681⟩,⟨4643,1173⟩,⟨3259,1695⟩,⟨-967,-595⟩,⟨4435,471⟩,⟨8807,513⟩,⟨1746,1998⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-244,42⟩,⟨620,2958⟩,⟨436,2914⟩,⟨151,-428⟩,⟨-333,1689⟩,⟨3567,6485⟩,⟨944,2609⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨3407,4214⟩,⟨1687,8795⟩,⟨1961,1209⟩,⟨801,-1552⟩,⟨3262,14904⟩,⟨10639,7850⟩,⟨-82,1310⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-163,1253⟩,⟨-5489,-5615⟩,⟨502,2127⟩,⟨95,537⟩,⟨-1963,-3091⟩,⟨-2965,2038⟩,⟨-324,349⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-967,-595⟩,⟨4670,615⟩,⟨-736,978⟩,⟨29,-407⟩,⟨497,3192⟩,⟨833,-6060⟩,⟨380,1571⟩⟩,by decide +kernel⟩
  · exact ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨151,-428⟩,⟨344,2315⟩,⟨379,53⟩,⟨135,95⟩,⟨-2153,-3011⟩,⟨9006,7748⟩,⟨-3293,354⟩⟩,by decide +kernel⟩
  · exact ⟨⟨368,665⟩,⟨⟨16,1⟩,⟨41,25⟩,⟨2,46⟩,⟨18,20⟩,⟨0,44⟩,⟨-61,-35⟩,⟨0,0⟩,⟨20,21⟩,⟨-16,9⟩,⟨-11,-37⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨4,13⟩,⟨-12,21⟩,⟨-36,-27⟩,⟨-17,1⟩,⟨-32,-50⟩,⟨19,-16⟩,⟨0,0⟩,⟨-1,-6⟩,⟨15,-1⟩,⟨11,11⟩⟩,by decide +kernel⟩
  · exact ⟨⟨0,0⟩,⟨⟨-4,-7⟩,⟨0,-8⟩,⟨13,6⟩,⟨2,-1⟩,⟨6,4⟩,⟨-4,3⟩,⟨0,0⟩,⟨2,-2⟩,⟨9,10⟩,⟨-1,7⟩⟩,by decide +kernel⟩
end Case577
namespace Case577

def π₀ : E := ⟨19,-8⟩
def P : C := ⟨⟨-3,-3⟩,⟨0,0⟩,⟨-2,-2⟩⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem local_check : C.localTest A := by decide +kernel

set_option maxRecDepth 8000 in
theorem exclude : ¬cubeSum (M.a,M.b) := by
  intro sol
  have hp : Prime π₀ := enPrime (by decide +kernel)
  have hm : M ∣ π₀^2 := ⟨⟨-19,8⟩,by decide +kernel⟩
  have h1 := firstDescent hp (fun h => absurd (normSmaller lp.ne_zero h) (by decide +kernel))
    (show π₀ ∣ M from ⟨⟨-1,0⟩,by decide +kernel⟩) hm (by decide +kernel) sol
  have h2 := C.liftCover (A := A) (by decide +kernel) h1
    (show Prime P from C.cprime (by decide +kernel))
    ⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,by decide +kernel⟩ ⟨⟨⟨-3,-3⟩,⟨0,0⟩,⟨-2,-2⟩⟩,by decide +kernel⟩
    (by decide +kernel)
  let : Fact (Nat.Prime 577) := ⟨by decide +kernel⟩
  let φ := redHom (363 : ZMod 577) (by decide +kernel)
  have br : Branch φ 435 384 384 28 47 121 H.a := by
    unfold φ
    constructor <;> decide +kernel
  have nd : ∀ u : ZMod 577, (28 : ZMod 577) ≠ u^3 := by
    intro u h
    have hn : u ≠ 0 := by
      intro he
      rw [he] at h
      revert h
      decide +kernel
    have hh := ZMod.pow_card_sub_one_eq_one hn
    rw [show 577-1=3*192 by decide,pow_mul,← h] at hh
    revert hh
    decide +kernel
  refine obstruct checks raw_check hp hm φ 435 384 335 384 28 47 121
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ br ?_ nd (C.reduceLift local_check h2)
  all_goals decide +kernel

end Case577

end Eisen445277

open Eisen445277

theorem OMA.solution : type_of% @OMA.S_mo_445277.main := by
  refine ⟨?_,Eisen445277.positive⟩
  intro d hd
  simp only [OMA.S_mo_445277.examples,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact Case19.exclude
  · exact Case109.exclude
  · exact Case379.exclude
  · exact Case577.exclude
