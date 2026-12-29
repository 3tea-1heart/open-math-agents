import OMAStatements.S_mo_148854

/-
反例的构造允许元素的阶没有统一的上界。从两个生成元的自由群出发，逐次添加
一个三幂阶关系。每一步都保留一个非平凡的立方和一个非平凡的交换子。
非平凡有限阶元素的中心化子在取商后仍由原中心化子的像给出。

几何部分采用旋转族和商空间中多边形的提升方法。相关背景见
Dahmani, Hagen, Sisto, arXiv 1812.09715, §3 及
Clay, Mangahas, “Hyperbolic quotients of projection complexes”。
以下直接使用整数距离和四点条件，在文件内证明所需的估计。
-/
namespace PowerFilling

noncomputable section

variable {X : Type}

structure Road (X : Type) where
  d : X → X → ℕ
  self : ∀ x, d x x = 0
  eq : ∀ {x y}, d x y = 0 → x = y
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  cut : ∀ x y (i : ℕ), i ≤ d x y → ∃ z, d x z = i ∧ d x z + d z y = d x y

namespace Road

variable (D : Road X)

def Four (k : ℕ) : Prop :=
  ∀ x y z w, D.d x z + D.d y w ≤ max (D.d x y + D.d z w) (D.d x w + D.d y z) + k

def Bet (x u y : X) : Prop := D.d x u + D.d u y = D.d x y

theorem flip {x u y : X} (h : D.Bet x u y) : D.Bet y u x := by
  unfold Bet at *
  rw [D.sym y u, D.sym u x, D.sym y x, add_comm, h]

theorem splice {x a u y : X} (h : D.Bet x u y) (ha : D.Bet x a u) :
    D.Bet x a y ∧ D.Bet a u y := by
  unfold Bet at *
  have := D.tri x a y
  have := D.tri a u y
  omega

theorem near {k : ℕ} (F : D.Four k) {x u y : X} {s : ℕ}
    (h : D.d x u + D.d u y ≤ D.d x y + s) :
    ∃ v, D.Bet x v y ∧ D.d u v ≤ s + k := by
  obtain ⟨v,hv,he⟩ := D.cut x y _ (min_le_right (D.d x u) _)
  refine ⟨v,he,?_⟩
  have hh := F x u y v
  rw [D.sym y v] at hh
  omega

theorem slim {k : ℕ} (F : D.Four k) {x u y : X} (h : D.Bet x u y) (z : X) :
    ∃ v, (D.Bet x v z ∨ D.Bet z v y) ∧ D.d u v ≤ 2*k := by
  have hh := F x u y z
  rw [D.sym y z] at hh
  unfold Bet at h
  by_cases ha : D.d x u + D.d u z ≤ D.d x z + k
  · obtain ⟨v,hv,e⟩ := D.near F ha
    exact ⟨v, .inl hv, by omega⟩
  · obtain ⟨v,hv,e⟩ := D.near F (show D.d z u + D.d u y ≤ D.d z y + k by
      rw [D.sym z u]; omega)
    exact ⟨v, .inr hv, by omega⟩

def Arc (x y : X) (s : Set X) : Prop :=
  x ∈ s ∧ y ∈ s ∧ (∀ a ∈ s, D.Bet x a y) ∧
  (∀ i ≤ D.d x y, ∃ a ∈ s, D.d x a = i) ∧
  ∀ a ∈ s, ∀ b ∈ s, D.d x a ≤ D.d x b → D.Bet x a b

theorem arc (x y : X) : ∃ s, D.Arc x y s := by
  by_cases h : x = y
  · subst y
    exact ⟨{x}, by simp [Arc, Bet, D.self]⟩
  have hp : 1 ≤ D.d x y := Nat.pos_of_ne_zero (mt D.eq h)
  obtain ⟨z,hz,he⟩ := D.cut x y 1 hp
  obtain ⟨s,hs,hy,hb,hi,ho⟩ := arc z y
  have hh (a) (ha : a ∈ s) : D.Bet x z a ∧ D.Bet x a y := by
    have := hb a ha
    have := D.tri x z a
    have := D.tri x a y
    unfold Bet at *
    omega
  refine ⟨insert x s, by simp, Set.mem_insert_of_mem _ hy, ?_, ?_, ?_⟩
  · rintro a (rfl | ha)
    · simp [Bet,D.self]
    · exact (hh a ha).2
  · rintro (_|i) hi'
    · exact ⟨x,by simp,D.self x⟩
    obtain ⟨a,ha,ea⟩ := hi i (by omega)
    have := (hh a ha).1
    unfold Bet at this
    exact ⟨a,Set.mem_insert_of_mem _ ha,by omega⟩
  · rintro a (rfl|ha) b hb' hab
    · simp [Bet,D.self]
    have ea := (hh a ha).1
    rcases hb' with rfl|hb'
    · rw [D.self] at hab
      unfold Bet at ea
      omega
    have eb := (hh b hb').1
    unfold Bet at ea eb
    have := ho a ha b hb' (by omega)
    unfold Bet at *
    omega
termination_by D.d x y
decreasing_by omega

theorem hit (x u : X) (E : Road X) (hl : ∀ a b, E.d a b ≤ D.d a b)
    (r : ℕ) (hr : r ≤ E.d u x) : ∃ a, D.Bet x a u ∧ E.d u a = r := by
  by_cases h : E.d u x = r
  · exact ⟨x, by simp [Bet, D.self], h⟩
  obtain ⟨z,hz,he⟩ := D.cut x u 1 (by rw [E.sym] at hr h; have := hl x u; omega)
  have := E.tri u z x
  have := hl x z
  have := E.sym z x
  obtain ⟨a,ha,ea⟩ := hit z u E hl r (by omega)
  refine ⟨a,?_,ea⟩
  have := D.tri x a u
  have := D.tri x z a
  unfold Bet at *
  omega
termination_by D.d x u
decreasing_by omega

end Road

namespace Road

theorem scale (k : ℕ) : ∃ M : ℕ, ∀ r > M, ∃ n : ℕ, 6*r ≤ 2^n ∧ (n+5)*k < r := by
  let t := 12*k+10
  have ht : t < 2^t := by exact Nat.lt_two_pow_self
  have hf : 6*((2*t+6)*k) ≤ 2^(2*t) := by
    rw [two_mul,pow_add]
    have := Nat.mul_le_mul (Nat.le_of_lt ht) (Nat.le_of_lt ht)
    dsimp [t] at *
    nlinarith
  have hg (n : ℕ) (hn : 2*t ≤ n) : 6*((n+6)*k) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => exact hf
    | succ n _ ih => rw [pow_succ]; nlinarith
  refine ⟨(2*t+5)*k, fun r hr => ?_⟩
  by_cases hk : k = 0
  · exact ⟨6*r, (Nat.lt_two_pow_self).le, by simp [hk] at *; omega⟩
  have hh : ∃ n : ℕ, r ≤ (n+6)*k := ⟨r, by nlinarith [show 1 ≤ k by omega]⟩
  let n := Nat.find hh
  have h : r ≤ (n+6)*k := Nat.find_spec hh
  have hn : 2*t ≤ n := by
    by_contra! he
    have := Nat.mul_le_mul_right k (show n+6 ≤ 2*t+5 by omega)
    omega
  refine ⟨n, le_trans (Nat.mul_le_mul_left _ h) (hg n hn), ?_⟩
  have he : n-1+6 = n+5 := by unfold t at hn; omega
  have ha : ¬r ≤ (n-1+6)*k := Nat.find_min hh (show n-1 < n by unfold t at hn; omega)
  rwa [he,not_le] at ha

variable {D E : Road X}

structure Shortcut (D E : Road X) (k : ℕ) : Prop where
  four : D.Four k
  le : ∀ x y, E.d x y ≤ D.d x y
  short : ∀ {x y u}, E.d x y ≤ 1 → D.Bet x u y → E.d x u ≤ k

variable {k : ℕ}

theorem Arc.split {x y s} (hs : E.Arc x y s) {a b} (ha : a ∈ s) (hb : b ∈ s)
    (n : ℕ) (hn : E.d a b ≤ 2*n) :
    ∃ c ∈ s, E.d a c ≤ n ∧ E.d c b ≤ n := by
  obtain ⟨_,_,hyb,hi,ho⟩ := hs
  have aux (u v) (hu : u ∈ s) (hv : v ∈ s) (h : E.d x u ≤ E.d x v)
      (he : E.d u v ≤ 2*n) : ∃ c ∈ s, E.d u c ≤ n ∧ E.d c v ≤ n := by
    by_cases h' : E.d u v ≤ n
    · exact ⟨v,hv,h',by simp [E.self]⟩
    have ht := ho u hu v hv h
    have hy := hyb v hv
    unfold Bet at ht hy
    obtain ⟨c,hc,ec⟩ := hi (E.d x u + n) (by omega)
    have h1 := ho u hu c hc (by omega)
    have h2 := ho c hc v hv (by omega)
    unfold Bet at h1 h2
    exact ⟨c,hc,by omega,by omega⟩
  rcases le_total (E.d x a) (E.d x b) with h|h
  · exact aux a b ha hb h hn
  obtain ⟨c,hc,h₁,h₂⟩ := aux b a hb ha h (by rw [E.sym]; exact hn)
  exact ⟨c,hc,by rwa [E.sym],by rwa [E.sym]⟩

namespace Shortcut
variable (S : Shortcut D E k)
include S

theorem logarithm {x y s} (hs : E.Arc x y s) (n : ℕ)
    {a b u} (ha : a ∈ s) (hb : b ∈ s) (hn : E.d a b ≤ 2^n) (hu : D.Bet a u b) :
    ∃ v ∈ s, E.d u v ≤ (n+1)*(2*k) := by
  induction n generalizing a b u with
  | zero =>
    have := S.short (by simpa using hn : E.d a b ≤ 1) hu
    exact ⟨a,ha,by rw [E.sym]; omega⟩
  | succ n ih =>
    rw [pow_succ'] at hn
    rw [Nat.succ_add, Nat.succ_mul]
    obtain ⟨c,hc,hac,hcb⟩ := hs.split ha hb _ hn
    obtain ⟨w,hw,ew⟩ := D.slim S.four hu c
    have h : ∃ v ∈ s, E.d w v ≤ (n+1)*(2*k) := by
      rcases hw with h|h
      · exact ih ha hc hac h
      · exact ih hc hb hcb h
    obtain ⟨v,hv,ev⟩ := h
    have := S.le u w
    have := E.tri u w v
    exact ⟨v,hv,by omega⟩

theorem detour {a b u : X} {n r : ℕ} (hb : E.d a b ≤ r) (hr : r ≤ 2^n)
    (hu : D.Bet a u b) : E.d u a ≤ (n+1)*(2*k) + r := by
  obtain ⟨s,hs⟩ := E.arc a b
  obtain ⟨v,hv,ev⟩ := S.logarithm hs n hs.1 hs.2.1 (hb.trans hr) hu
  have h := hs.2.2.1 v hv
  unfold Bet at h
  have := E.tri a v u
  rw [E.sym u a]; rw [E.sym u v] at ev
  omega

theorem bound {x y s} (hs : E.Arc x y s) (r : ℕ)
    (h : ∀ u, D.Bet x u y → ∃ v ∈ s, E.d u v ≤ r) {n : ℕ}
    (hr : 6*r ≤ 2^n) (hn : (n+5)*(2*k) < r) :
    ∀ u, D.Bet x u y → ∃ v ∈ s, E.d u v < r := by
  intro u hu
  have aux (a) (ha : a ∈ s) (hab : ∀ p, D.Bet a p u → D.Bet x p y) :
      ∃ p q, D.Bet a p u ∧ E.d u p ≤ 2*r ∧ q ∈ s ∧ E.d p q ≤ r ∧
      (p = q ∧ E.d u q < 2*r ∨ E.d u p = 2*r) := by
    by_cases e : 2*r ≤ E.d u a
    · obtain ⟨p,hp,ep⟩ := D.hit a u E S.le _ e
      have hh : D.Bet x p y := by
        -- 两端均在同一条原测地线的区间内
        exact hab p hp
      obtain ⟨q,hq,eq⟩ := h p hh
      exact ⟨p,q,hp,ep.le,hq,eq,.inr ep⟩
    · exact ⟨a,a,by simp [Bet,D.self],by omega,ha,by simp [E.self],.inl ⟨rfl,by omega⟩⟩
  obtain ⟨a,p,ha,ea,hp,ap,la⟩ := aux x hs.1 (fun _ g => (D.splice hu g).1)
  obtain ⟨b,q,hb,eb,hq,bq,lb⟩ := aux y hs.2.1 (fun _ g => D.flip (D.splice (D.flip hu) g).1)
  have ab : D.Bet a u b :=
    D.flip (D.splice (D.flip (D.splice hu ha).2) hb).2
  rw [Nat.add_mul] at hn
  have side (f g : X) (fg : E.d f g ≤ r) (hg : g ∈ s)
      (l : f = g ∧ E.d u g < 2*r ∨ E.d u f = 2*r)
      (v : X) (hv : D.Bet f v g) (ev : D.d u v ≤ 4*k) :
      ∃ w ∈ s, E.d u w < r := by
    have := S.le u v
    rcases l with ⟨rfl,_⟩|l
    · have e : f = v := D.eq (by unfold Bet at hv; rw [D.self] at hv; omega)
      exact ⟨f,hg,by rw [e]; omega⟩
    have := E.tri u v f
    have hd := S.detour fg (show r ≤ 2^n by omega) hv
    rw [Nat.add_mul] at hd
    omega
  obtain ⟨v,hv,ev⟩ := D.slim S.four ab p
  rcases hv with hv|hv
  · exact side a p ap hp la v hv (by omega)
  obtain ⟨w,hw,ew⟩ := D.slim S.four hv q
  have := D.tri u v w
  rcases hw with hw|hw
  · have ep := E.tri u a p
    have eq := E.tri u b q
    have := E.tri p u q
    rw [E.sym p u] at this
    obtain ⟨t,ht,et⟩ := S.logarithm hs n hp hq (by omega) hw
    have := S.le u w
    have := E.tri u w t
    rw [Nat.add_mul] at et
    exact ⟨t,ht,by omega⟩
  · exact side b q bq hq lb w (D.flip hw) (by omega)

theorem uniform : ∃ M, ∀ {x y s}, E.Arc x y s →
    ∀ u, D.Bet x u y → ∃ v ∈ s, E.d u v ≤ M := by
  obtain ⟨M,hm⟩ := scale (2*k)
  refine ⟨M, ?_⟩
  intro x y s hs
  let P := fun r => ∀ u, D.Bet x u y → ∃ v ∈ s, E.d u v ≤ r
  have hex : ∃ r, P r := by
    refine ⟨D.d x y,fun u h => ⟨x,hs.1,?_⟩⟩
    rw [E.sym]
    have := S.le x u
    unfold Bet at h
    omega
  classical
  let r := Nat.find hex
  have he : P r := Nat.find_spec hex
  have hr : r ≤ M := by
    by_contra! hr
    obtain ⟨n,hn,hn'⟩ := hm r hr
    apply Nat.find_min hex (show r-1 < r by omega)
    intro u hu
    obtain ⟨v,hv,ev⟩ := S.bound hs r he hn hn' u hu
    exact ⟨v,hv,by omega⟩
  intro u hu
  obtain ⟨v,hv,ev⟩ := he u hu
  exact ⟨v,hv,ev.trans hr⟩

theorem stable : ∃ M, ∀ x u y, D.d x u + D.d u y ≤ D.d x y + (3*k+1) →
    E.d x u + E.d u y ≤ E.d x y + M := by
  obtain ⟨m,hm⟩ := S.uniform
  refine ⟨2*(m+4*k+1), ?_⟩
  intro x u y h
  obtain ⟨a,ha,ea⟩ := D.near S.four h
  obtain ⟨s,hs⟩ := E.arc x y
  obtain ⟨v,hv,ev⟩ := hm hs a ha
  have := S.le u a
  have := E.tri u a v
  have := E.tri x v u
  have := E.tri u v y
  have := E.sym v u
  have hv' := hs.2.2.1 _ hv
  unfold Bet at hv'
  omega

theorem hyper : ∃ K, E.Four K := by
  obtain ⟨m,hm⟩ := S.stable
  refine ⟨3*m, ?_⟩
  intro x y z w
  obtain ⟨s,hs⟩ := D.arc x z
  have aux (b : X) : ∃ a ∈ s, E.d x a + E.d a b ≤ E.d x b + m ∧
      E.d b a + E.d a z ≤ E.d b z + m := by
    have e := D.tri x z b
    rw [D.sym z b] at e
    obtain ⟨a,ha,ea⟩ := hs.2.2.2.1 ((D.d x b + D.d x z - D.d b z)/2) (by omega)
    have hh := S.four x b z a
    rw [D.sym z a] at hh
    have ha' := hs.2.2.1 _ ha
    unfold Bet at ha'
    have := D.tri x b z
    have ez := D.tri b x z
    rw [D.sym b x] at ez
    exact ⟨a,ha,hm _ _ _ (by rw [D.sym a b]; omega),hm _ _ _ (by omega)⟩
  obtain ⟨a,ha,h₁,h₂⟩ := aux y
  obtain ⟨b,hb,h₃,h₄⟩ := aux w
  have aux' (p q v t) (hp : p ∈ s) (hq : q ∈ s) (h : D.d x p ≤ D.d x q)
      (e : E.d v p + E.d p z ≤ E.d v z + m)
      (f : E.d x q + E.d q t ≤ E.d x t + m) :
      E.d x z + E.d v t ≤ E.d x t + E.d v z + 3*m := by
    have hpq := (D.splice (hs.2.2.1 _ hq) (hs.2.2.2.2 p hp q hq h)).2
    unfold Bet at hpq
    have := hm p q z (by omega)
    have := E.tri x q z
    have := E.tri v p t
    have := E.tri p q t
    omega
  rcases le_total (D.d x a) (D.d x b) with h|h
  · have := aux' a b y w ha hb h h₂ h₃
    omega
  · have h' := aux' b a w y hb ha h h₄ h₁
    rw [E.sym w y,E.sym w z] at h'
    omega

end Shortcut
end Road

variable {G I : Type} [Group G]

structure Grid (G : Type) [Group G] extends Road G where
  left : ∀ g x y, d (g*x) (g*y) = d x y
  ball : ∀ r, {x | d 1 x ≤ r}.Finite

variable [MulAction G I]

structure Axes (G I : Type) [Group G] [MulAction G I] extends Grid G where
  k : ℕ
  pos : 1 ≤ k
  four : toRoad.Four k
  q : G → I
  p : I → G → G
  qm : ∀ g x, q (g*x) = g • q x
  pm : ∀ g A x, p (g • A) (g*x) = g*p A x
  foot : ∀ A x, q (p A x) = A
  fix : ∀ {A x}, q x = A → p A x = x
  gate : ∀ {A x y}, q y = A → d x (p A x) + d (p A x) y ≤ d x y + k
  sep : ∀ {A x y}, q x = q y → q x ≠ A → d (p A x) (p A y) ≤ k

namespace Axes

variable (L : Axes G I)

def ang (A : I) (x y : G) := L.d (L.p A x) (L.p A y)
def ht (A : I) (x : G) := L.d x (L.p A x)

theorem rev (A : I) (x y : G) : L.ang A x y = L.ang A y x := L.sym _ _
theorem add (A : I) (x y z : G) : L.ang A x z ≤ L.ang A x y + L.ang A y z :=
  L.tri _ _ _

theorem move (g : G) (A : I) (x y : G) :
    L.ang (g • A) (g*x) (g*y) = L.ang A x y := by
  simp only [ang, L.pm, L.left]

theorem up (g : G) (A : I) (x : G) : L.ht (g • A) (g*x) = L.ht A x := by
  simp only [ht,L.pm,L.left]

theorem route (A : I) (x y : G) :
    L.d x y ≤ L.ht A x + L.ang A x y + L.ht A y := by
  have := L.tri x (L.p A x) (L.p A y)
  have := L.tri x (L.p A y) y
  have := L.sym (L.p A y) y
  unfold ht ang
  omega

theorem far {A : I} {x y : G} (h : 2*L.k < L.ang A x y) :
    L.ht A x + L.ang A x y + L.ht A y ≤ L.d x y + 3*L.k := by
  have h₁ := L.gate (x := x) (L.foot A y)
  have h₂ := L.gate (x := y) (L.foot A x)
  have h₃ := L.four x y (L.p A y) (L.p A x)
  rw [L.sym (L.p A y) (L.p A x)] at h₂ h₃
  unfold ang ht at *
  omega

theorem squeeze (A : I) (x y : G) : L.ang A x y ≤ L.d x y + 3*L.k := by
  by_cases h : 2*L.k < L.ang A x y
  · have := L.far h
    omega
  omega

theorem rightAngle {A B : I} {x a b : G} (ha : L.q a = A) (hb : L.q b = B)
    (hne : A ≠ B) (h : 5*L.k < L.ang A x b) : L.ang B x a ≤ 5*L.k := by
  by_contra! h'
  have s₁ : L.ang A (L.p B x) b ≤ L.k := L.sep ((L.foot B x).trans hb.symm)
    (by rw [L.foot]; exact hne.symm)
  have s₂ : L.ang B (L.p A x) a ≤ L.k := L.sep ((L.foot A x).trans ha.symm)
    (by rw [L.foot]; exact hne)
  have := L.add A x (L.p B x) b
  have := L.add B x (L.p A x) a
  have f₁ := L.far (show 2*L.k < L.ang A x (L.p B x) by omega)
  have f₂ := L.far (show 2*L.k < L.ang B x (L.p A x) by omega)
  change L.ht A x + _ + _ ≤ L.ht B x + _ at f₁
  change L.ht B x + _ + _ ≤ L.ht A x + _ at f₂
  omega

end Axes

inductive Walk (R : X → X → Prop) : ℕ → X → X → Prop
  | nil (x) : Walk R 0 x x
  | step {x y z n} : R x y → Walk R n y z → Walk R (n+1) x z

namespace Walk
variable {R : X → X → Prop} {n m : ℕ} {x y z : X}

theorem join (h : Walk R n x y) (g : Walk R m y z) : Walk R (n+m) x z := by
  induction h with
  | nil => simpa
  | step a _ ih => rw [Nat.succ_add]; exact .step a (ih g)

theorem reverse (h : Walk R n x y) (s : ∀ a b, R a b → R b a) : Walk R n y x := by
  induction h with
  | nil => exact .nil _
  | step a _ ih => exact ih.join (.step (s _ _ a) (.nil _))

theorem split (h : Walk R n x y) (i : ℕ) (hi : i ≤ n) :
    ∃ u, Walk R i x u ∧ Walk R (n-i) u y := by
  induction h generalizing i with
  | nil => exact ⟨_,by rw [Nat.eq_zero_of_le_zero hi]; exact .nil _,by rw [Nat.zero_sub]; exact .nil _⟩
  | step a h ih =>
    cases i with
    | zero => exact ⟨_,.nil _,.step a h⟩
    | succ i =>
      obtain ⟨u,p,q⟩ := ih i (by omega)
      exact ⟨u,.step a p,by simpa using q⟩

theorem road (R : X → X → Prop) (s : ∀ a b, R a b → R b a)
    (c : ∀ a b, ∃ n, Walk R n a b) :
    ∃ E : Road X, (∀ a b, Walk R (E.d a b) a b) ∧
      ∀ {n a b}, Walk R n a b → E.d a b ≤ n := by
  classical
  let d := fun x y => Nat.find (c x y)
  have w (x y) : Walk R (d x y) x y := Nat.find_spec (c x y)
  have l {n x y} (h : Walk R n x y) : d x y ≤ n := Nat.find_min' (c x y) h
  have tr (a b t) : d a t ≤ d a b + d b t := l ((w a b).join (w b t))
  refine ⟨⟨d, fun x => Nat.eq_zero_of_le_zero (l (.nil x)),?_,fun x y =>
    le_antisymm (l ((w y x).reverse s)) (l ((w x y).reverse s)),tr,?_⟩,w,@l⟩
  · intro x y h
    have hh := w x y
    rw [h] at hh
    cases hh
    rfl
  · intro x y i hi
    obtain ⟨u,p,q⟩ := (w x y).split i hi
    have := l p
    have := l q
    have := tr x u y
    exact ⟨u,by omega,by omega⟩
end Walk

namespace Axes
variable (L : Axes G I)
def edge (x y : G) := L.d x y ≤ 1 ∨ L.q x = L.q y

structure Electric (E : Road G) : Prop where
  left : ∀ g x y, E.d (g*x) (g*y) = E.d x y
  unit : ∀ x y, E.d x y ≤ 1 ↔ L.edge x y
  short : L.toRoad.Shortcut E (4*L.k+1)

theorem electrify : ∃ E, L.Electric E := by
  have c (x y) : Walk L.edge (L.d x y) x y := by
    induction hn : L.d x y generalizing x with
    | zero => rw [L.eq hn]; exact .nil _
    | succ n ih =>
      obtain ⟨z,hz,e⟩ := L.cut x y 1 (by omega)
      exact .step (.inl hz.le) (ih z (by omega))
  have s (x y) (h : L.edge x y) : L.edge y x := by
    unfold edge at *
    rw [L.sym]; exact h.imp_right Eq.symm
  obtain ⟨E,w,l⟩ := Walk.road L.edge s (fun a b => ⟨_,c a b⟩)
  have mv (g x y) : E.d (g*x) (g*y) ≤ E.d x y := by
    apply l
    generalize hn : E.d x y = n
    have h := w x y
    rw [hn] at h
    clear hn
    induction h with
    | nil => exact .nil _
    | step a _ ih =>
      refine .step ?_ ih
      unfold edge at *
      rw [L.left,L.qm,L.qm]
      exact a.imp_right (congrArg _)
  have u (x y) : E.d x y ≤ 1 ↔ L.edge x y := by
    refine ⟨fun h => ?_, fun h => l (.step h (.nil _))⟩
    have hh := w x y
    interval_cases hn : E.d x y
    · exact Or.inr (congrArg _ (E.eq hn))
    · cases hh with
      | step a b => cases b; exact a
  have le (x y) := l (c x y)
  refine ⟨E, funE L E mv u le⟩
where
  funE (L : Axes G I) (E : Road G) (mv : ∀ g x y, E.d (g*x) (g*y) ≤ E.d x y)
      (u : ∀ x y, E.d x y ≤ 1 ↔ L.edge x y) (le : ∀ x y, E.d x y ≤ L.d x y) :
      L.Electric E := by
    refine ⟨fun g x y => le_antisymm (mv _ _ _) (by simpa using mv g⁻¹ (g*x) (g*y)), u,
      ⟨fun a b c d => le_trans (L.four a b c d) (Nat.add_le_add_left (by omega) _),le,?_⟩⟩
    intro x y t h ht
    unfold Road.Bet at ht
    rcases (u x y).mp h with h|h
    · have := le x t
      omega
    have e := L.gate (x := t) (A := L.q x) rfl
    have f := L.gate (x := t) h.symm
    have := L.tri x (L.p (L.q x) t) y
    rw [L.sym (L.p _ t) x,L.sym t x] at e
    have a := (u x (L.p (L.q x) t)).mpr (.inr (L.foot _ _).symm)
    have := le t (L.p (L.q x) t)
    have := E.tri x (L.p (L.q x) t) t
    rw [E.sym (L.p _ t) t] at this
    omega

variable {L : Axes G I} {E : Road G}

theorem Electric.bend (e : L.Electric E) {g : G} {A : I} (hg : g • A = A)
    {x y} (h : E.d x y < E.d x (g*y)) :
    L.ang A x y ≤ 4*L.k*E.d x y := by
  induction hn : E.d x y generalizing x with
  | zero =>
    rw [E.eq hn]
    simp [ang,L.self]
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := E.cut x y 1 (by omega)
    have f := E.tri x z (g*y)
    have hzy := ih (x := z) (by omega) (by omega)
    have hxz : L.ang A x z ≤ 4*L.k := by
      rcases (e.unit x z).mp hz.le with hp|hp
      · have := L.squeeze A x z
        have := L.pos
        omega
      by_cases ha : L.q x = A
      · have hq : L.q (g*z) = L.q x := by rw [L.qm,← hp,ha,hg]
        have := (e.unit x (g*z)).mpr (.inr hq.symm)
        have := E.tri x (g*z) (g*y)
        rw [e.left] at this
        omega
      exact (show L.ang A x z ≤ L.k from L.sep hp ha).trans (by omega)
    have := L.add A x z y
    rw [Nat.mul_succ]
    omega

theorem Electric.turn (e : L.Electric E) : ∃ T, ∀ {x y : G} {A : I}, T < L.ang A x y →
    ∀ g : G, g • A = A → E.d x (g*y) ≤ E.d x y := by
  obtain ⟨m,hm⟩ := e.short.stable
  refine ⟨4*L.k*(2*m+3) + 4*L.k, ?_⟩
  intro x y A ha g hg
  have low (a b) (h : E.d a b ≤ E.d a (L.p A a) - (m+1)) : L.ang A a b ≤ 2*L.k := by
    by_cases he : E.d a b = 0
    · rw [E.eq he]
      simp [ang,L.self]
    by_contra! hh
    have f := L.far hh
    have := L.tri (L.p A a) (L.p A b) b
    rw [L.sym (L.p A b) b] at this
    unfold ht ang at f
    have := hm a (L.p A a) b (by omega)
    omega
  have hu := E.tri x (L.p A x) y
  have hv := E.tri (L.p A x) (L.p A y) y
  rw [E.sym (L.p A y) y] at hv
  have hw := (e.unit (L.p A x) (L.p A y)).mpr (.inr (by rw [L.foot,L.foot]))
  obtain ⟨u,eu,hu'⟩ := E.cut x y _ (min_le_right (E.d x (L.p A x) - (m+1)) _)
  obtain ⟨v,ev,hv'⟩ := E.cut y u _ (min_le_right (E.d y (L.p A y) - (m+1)) _)
  rw [E.sym y u] at ev
  rw [E.sym y u,E.sym v u] at hv'
  have a := low x u (by omega)
  have b := low y v (by omega)
  rw [L.rev] at b
  have d : E.d u v ≤ 2*m+3 := by
    have ax : E.d x (L.p A x) ≤ (E.d x (L.p A x) - (m+1)) + m + 1 := by omega
    have ay : E.d y (L.p A y) ≤ (E.d y (L.p A y) - (m+1)) + m + 1 := by omega
    have : E.d x y ≤ (E.d x (L.p A x) - (m+1)) + (E.d y (L.p A y) - (m+1)) + 2*m + 3 := by omega
    omega
  by_contra! h
  have f := E.tri x u (g*y)
  have t := E.tri u (g*v) (g*y)
  rw [e.left, E.sym v y] at t
  have h' := e.bend hg (show E.d u v < E.d u (g*v) by omega)
  have := Nat.mul_le_mul_left (4*L.k) d
  have := L.add A x u y
  have := L.add A u v y
  omega

end Axes

/- 每个陪集都带有一个沿它平移的子群。 -/
structure Spins (G I : Type) [Group G] [MulAction G I] extends Axes G I where
  R : I → Subgroup G
  M : ℕ
  big : 1000*k ≤ M
  conj : ∀ {A r}, r ∈ R A → ∀ g : G, g*r*g⁻¹ ∈ R (g • A)
  holds : ∀ {A r}, r ∈ R A → r • A = A
  long : ∀ {A r}, r ∈ R A → r ≠ 1 → ∀ x, M + 500*k < d (p A x) (p A (r*x))
  drift : ∀ {A} {g : G}, g • A = A → g ≠ 1 → ∀ x b, ∃ n : ℕ, b < d (p A x) (p A (g^n*x))

namespace Spins

variable (S : Spins G I)

def span (W : Set G) (A : I) (t : ℕ) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, t < S.ang A x y

structure Patch (W : Set G) (H : Subgroup G) : Prop where
  base : (1 : G) ∈ W
  act : ∀ {h x}, h ∈ H → x ∈ W → h*x ∈ W
  tight : ∀ A, S.span W A (S.M + 40*S.k) → S.R A ≤ H

def active (W : Set G) (H : Subgroup G) (A : I) : Prop :=
  S.span W A S.M ∧ ¬ S.R A ≤ H

def domain (W : Set G) (A : I) (y : G) : Prop :=
  ∃ r ∈ S.R A, r ≠ 1 ∧ ∃ x ∈ W, S.ang A y (r*x) ≤ 10*S.k

def Word (W : Set G) (H : Subgroup G) : ℕ → G → Prop
  | 0, g => g ∈ H
  | n+1, g => ∃ A, S.active W H A ∧ ∃ r ∈ S.R A, ∃ t, Word W H n t ∧ g = r*t

variable {S} {W : Set G} {H : Subgroup G} {A B : I} {g h x y : G} {n : ℕ}

theorem Patch.shift (P : S.Patch W H) (ha : S.active W H A) (hh : h ∈ H) :
    S.active W H (h • A) := by
  obtain ⟨⟨x,hx,y,hy,d⟩,f⟩ := ha
  refine ⟨⟨_,P.act hh hx,_,P.act hh hy,by rwa [S.move]⟩,fun e => f ?_⟩
  intro r hr
  simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hh) (e (S.conj hr h))) hh

theorem Patch.disjoint (P : S.Patch W H) (ha : S.active W H A) (hh : h ∈ H)
    (he : h • A = A) : h = 1 := by
  by_contra h'
  obtain ⟨n,hn⟩ := S.drift he h' 1 (S.M + 40*S.k)
  exact ha.2 (P.tight A ⟨1,P.base,_,P.act (H.pow_mem hh n) P.base,hn⟩)

theorem Patch.width (P : S.Patch W H) (ha : S.active W H A)
    (hx : x ∈ W) (hy : y ∈ W) : S.ang A x y ≤ S.M + 40*S.k := by
  by_contra! h'
  exact ha.2 (P.tight A ⟨x,hx,y,hy,h'⟩)

theorem Patch.apart (P : S.Patch W H) (ha : S.active W H A)
    (hy : S.domain W A y) (hx : x ∈ W) : 400*S.k < S.ang A y x := by
  obtain ⟨r,hr,er,z,hz,d⟩ := hy
  have : S.M + 500*S.k < S.ang A z (r*z) := S.long hr er z
  have := P.width ha hx hz
  have := S.add A z y (r*z)
  have := S.add A y x z
  have := S.rev A z y
  omega

theorem marker (ha : S.span W A S.M) (hne : A ≠ B) (ha' : S.q x = A) :
    ∃ z ∈ W, S.ang B z x ≤ 5*S.k := by
  obtain ⟨u,hu,v,hv,d⟩ := ha
  let b := S.p B x
  by_cases e : 5*S.k < S.ang A u b
  · exact ⟨u,hu,S.rightAngle ha' (S.foot B x) hne e⟩
  have := S.add A u b v
  have := S.rev A b v
  have := S.big
  exact ⟨v,hv,S.rightAngle ha' (S.foot B x) hne (by change 5*S.k < S.ang A v b; omega)⟩

theorem Patch.cross (P : S.Patch W H) (ha : S.span W A S.M)
    (hb : S.active W H B) (hne : A ≠ B) (hy : S.domain W B y) :
    ∃ z ∈ W, S.ang A y z ≤ 10*S.k := by
  obtain ⟨u,hu,eu⟩ := marker ha hne (S.foot A y)
  have := P.apart hb hy hu
  have := S.add B y (S.p A y) u
  rw [S.rev B u _] at eu
  have e := S.rightAngle (x := y) (S.foot B y) (S.foot A y) hne.symm (by omega)
  obtain ⟨v,hv,ev⟩ := marker hb.1 hne.symm (S.foot B y)
  rw [S.rev A v _] at ev
  exact ⟨v,hv,(S.add A _ _ _).trans (by exact (add_le_add e ev).trans (by omega))⟩

theorem Patch.push (P : S.Patch W H) (ha : S.active W H A) {r}
    (hr : r ∈ S.R A) (er : r ≠ 1) (h : x ∈ W ∨ ∃ B, S.active W H B ∧ A ≠ B ∧ S.domain W B x) :
    S.domain W A (r*x) := by
  refine ⟨r,hr,er,?_⟩
  have hm (y : G) := S.move r A x y
  simp only [S.holds hr] at hm
  rcases h with hx|⟨B,hb,hne,hx⟩
  · exact ⟨x,hx,by rw [hm]; simp [Axes.ang,S.self]⟩
  obtain ⟨z,hz,e⟩ := P.cross ha.1 hb hne hx
  exact ⟨z,hz,by rwa [hm]⟩

theorem Patch.domMove (P : S.Patch W H) (hh : h ∈ H) (hd : S.domain W A x) :
    S.domain W (h • A) (h*x) := by
  obtain ⟨r,hr,er,z,hz,d⟩ := hd
  refine ⟨_,S.conj hr h,by simpa using er,_,P.act hh hz,?_⟩
  rw [mul_assoc, inv_mul_cancel_left, mul_assoc,S.move]
  exact d

theorem Patch.mulWord (P : S.Patch W H) (hh : h ∈ H) (hw : S.Word W H n g) :
    S.Word W H n (h*g) := by
  induction n generalizing g with
  | zero => exact H.mul_mem hh hw
  | succ n ih =>
    rw [Word] at hw ⊢
    obtain ⟨A,ha,r,hr,t,ht,rfl⟩ := hw
    exact ⟨_,P.shift ha hh,_,S.conj hr h,_,ih ht,by group⟩

theorem Patch.cat (P : S.Patch W H) {m} (a : S.Word W H n g) (b : S.Word W H m h) :
    S.Word W H (n+m) (g*h) := by
  induction n generalizing g with
  | zero => rw [zero_add]; exact P.mulWord a b
  | succ n ih =>
    rw [Word] at a
    obtain ⟨A,ha,r,hr,t,ht,rfl⟩ := a
    rw [Nat.succ_add,Word]
    exact ⟨_,ha,_,hr,_,ih ht,mul_assoc _ _ _⟩

theorem single (ha : S.active W H A) (hr : g ∈ S.R A) : S.Word W H 1 g :=
  ⟨A,ha,g,hr,1,H.one_mem,(mul_one g).symm⟩

theorem Patch.invWord (P : S.Patch W H) (a : S.Word W H n g) :
    S.Word W H n g⁻¹ := by
  induction n generalizing g with
  | zero => exact H.inv_mem a
  | succ n ih =>
    rw [Word] at a
    obtain ⟨A,ha,r,hr,t,ht,rfl⟩ := a
    rw [mul_inv_rev]
    exact P.cat (ih ht) (single ha ((S.R A).inv_mem hr))

def Patch.next (P : S.Patch W H) : Subgroup G where
  carrier := {g | ∃ n, S.Word W H n g}
  mul_mem' := by rintro x y ⟨n,a⟩ ⟨m,b⟩; exact ⟨_,P.cat a b⟩
  one_mem' := ⟨0,H.one_mem⟩
  inv_mem' := by rintro x ⟨n,a⟩; exact ⟨n,P.invWord a⟩

theorem Patch.le (P : S.Patch W H) : H ≤ P.next := fun _ hh => ⟨0,hh⟩

def Reduced (S : Spins G I) (W : Set G) (H : Subgroup G) (n : ℕ) (g : G) : Prop :=
  S.Word W H n g ∧ ∀ m < n, ¬ S.Word W H m g

theorem red {P : S.Patch W H} (hg : g ∈ P.next) : ∃ n, S.Reduced W H n g := by
  classical
  change ∃ n, S.Word W H n g at hg
  exact ⟨_,Nat.find_spec hg,fun _ => Nat.find_min hg⟩

structure Chain (S : Spins G I) (W : Set G) (H : Subgroup G)
    (A B : I) (t g : G) (n : ℕ) : Prop where
  first : S.active W H A
  last : S.active W H B
  back : ∃ s ∈ S.R B, ∃ u, S.Word W H n u ∧ g⁻¹ = s*u
  hits : ∀ x ∈ W, S.domain W A (g*x)
  sends : ∀ C, S.active W H C → B ≠ C → ∀ x, S.domain W C x → S.domain W A (g*x)
  shorter : A = B → t ∉ H → ∃ s ∈ S.R A, ∃ u m, m < n ∧ S.Word W H m u ∧ t⁻¹ = s*u
  tail : A = B → t ∈ H → t = 1

theorem Patch.chain (P : S.Patch W H) (h : S.Reduced W H (n+1) g) :
    ∃ A B r t, r ∈ S.R A ∧ S.Word W H n t ∧ g = r*t ∧ S.Chain W H A B t g n := by
  induction n using Nat.strong_induction_on generalizing g
  rename_i n ih
  obtain ⟨hw,hmin⟩ := h
  rw [Word] at hw
  obtain ⟨A,ha,r,hr,t,ht,rfl⟩ := hw
  have er : r ≠ 1 := by
    intro e
    rw [e,one_mul] at hmin
    exact hmin _ (Nat.lt_succ_self _) ht
  have tr : S.Reduced W H n t := by
    refine ⟨ht,fun m hm h' => hmin (m+1) (by omega) ?_⟩
    exact ⟨A,ha,r,hr,t,h',rfl⟩
  cases n with
  | zero =>
    change t ∈ H at ht
    have hi := H.inv_mem ht
    refine ⟨A,t⁻¹ • A,r,t,hr,ht,rfl,ha,P.shift ha hi,?_,?_,?_,?_,?_⟩
    · exact ⟨_,S.conj ((S.R A).inv_mem hr) t⁻¹, t⁻¹,hi,by group⟩
    · intro x hx
      rw [mul_assoc]
      exact P.push ha hr er (.inl (P.act ht hx))
    · intro C hc ne x hx
      rw [mul_assoc]
      refine P.push ha hr er (.inr ⟨_,P.shift hc ht,?_,P.domMove ht hx⟩)
      intro h
      exact ne (by rw [h,inv_smul_smul])
    · exact fun _ h => False.elim (h ht)
    · intro h _
      exact inv_eq_one.mp (P.disjoint ha hi h.symm)
  | succ n =>
    obtain ⟨C,B,s,u,hs,hu,he,c⟩ := ih n (by omega) tr
    have ne : A ≠ C := by
      rintro rfl
      apply hmin (n+1) (by omega)
      exact ⟨A,ha,_,(S.R A).mul_mem hr hs,u,hu,by rw [he,mul_assoc]⟩
    obtain ⟨v,hv,w,hw,ew⟩ := c.back
    refine ⟨A,B,r,t,hr,ht,rfl,ha,c.last,?_,?_,?_,?_,?_⟩
    · exact ⟨v,hv,_,P.cat hw (single ha ((S.R A).inv_mem hr)),by rw [mul_inv_rev,ew,mul_assoc]⟩
    · intro x hx
      rw [mul_assoc]
      exact P.push ha hr er (.inr ⟨C,c.first,ne,c.hits _ hx⟩)
    · intro D hd nd x hx
      rw [mul_assoc]
      exact P.push ha hr er (.inr ⟨C,c.first,ne,c.sends D hd nd x hx⟩)
    · rintro rfl _
      exact ⟨v,hv,w,n,by omega,hw,ew⟩
    · exact fun _ h => False.elim (tr.2 0 (by omega) h)

theorem Patch.lead (P : S.Patch W H) (hg : g ∈ P.next) (hn : g ∉ H) :
    ∃ A, S.active W H A ∧ ∀ x ∈ W, S.domain W A (g*x) := by
  obtain ⟨_|n,h⟩ := red hg
  · exact False.elim (hn h.1)
  obtain ⟨A,B,r,t,_,_,_,c⟩ := P.chain h
  exact ⟨A,c.first,c.hits⟩

theorem Patch.conjugate (P : S.Patch W H) (hg : g ∈ P.next) (hf : IsOfFinOrder g) :
    ∃ u ∈ P.next, u*g*u⁻¹ ∈ H := by
  classical
  let pred := fun n => ∃ u ∈ P.next, S.Word W H n (u*g*u⁻¹)
  obtain ⟨m,hm⟩ := red hg
  have ex : ∃ n, pred n := ⟨m,1,P.next.one_mem,by simpa using hm.1⟩
  have help (n) (hn : pred n) (mn : ∀ i < n, ¬ pred i) : ∃ u ∈ P.next, u*g*u⁻¹ ∈ H := by
    obtain ⟨u,hu,hw⟩ := hn
    cases n with
    | zero => exact ⟨u,hu,hw⟩
    | succ n =>
      obtain ⟨A,B,r,t,hr,ht,eq,c⟩ := P.chain (g := u*g*u⁻¹)
        (show S.Reduced W H (n+1) _ from ⟨hw,fun i hi h => mn i hi ⟨u,hu,h⟩⟩)
      obtain ⟨j,hj,ej⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
      have ef : (u*g*u⁻¹)^j = 1 := by rw [conj_pow,ej]; group
      by_cases ne : A = B
      · by_cases e : t ∈ H
        · rw [c.tail ne e,mul_one] at eq
          rw [eq] at ef
          have hh : r = 1 := by
            by_contra er
            obtain ⟨z,hz⟩ := S.drift (S.holds hr) er 1
              (Finset.univ.sup fun i : Fin j => S.ang A 1 (r^i.val*1))
            have hl := Finset.le_sup (f := fun i : Fin j => S.ang A 1 (r^i.val*1))
              (Finset.mem_univ (⟨z%j,Nat.mod_lt _ hj⟩ : Fin j))
            change S.ang A 1 (r^(z%j)*1) ≤ _ at hl
            rw [← pow_eq_pow_mod z ef] at hl
            exact (not_lt_of_ge hl) hz
          exact ⟨u,hu,by rw [eq,hh]; exact H.one_mem⟩
        obtain ⟨s,hs,v,i,hi,hv,ee⟩ := c.shorter ne e
        exfalso
        refine mn (i+1) (by omega) ⟨r⁻¹*u,P.next.mul_mem (P.next.inv_mem ⟨1,single c.first hr⟩) hu,?_⟩
        rw [show r⁻¹*u*g*(r⁻¹*u)⁻¹ = r⁻¹*(u*g*u⁻¹)*r by group,eq,inv_mul_cancel_left]
        have et : t = v⁻¹*s⁻¹ := by rw [← mul_inv_rev,← ee,inv_inv]
        rw [et,mul_assoc]
        exact P.cat (P.invWord hv) (single c.first ((S.R A).mul_mem ((S.R A).inv_mem hs) hr))
      · have dom (i : ℕ) : S.domain W A ((u*g*u⁻¹)^(i+1)*1) := by
          induction i with
          | zero => rw [pow_one]; exact c.hits 1 P.base
          | succ i ih => rw [pow_succ',mul_assoc]; exact c.sends A c.first (Ne.symm ne) _ ih
        have hh := dom (j-1)
        rw [Nat.sub_add_cancel hj,ef,one_mul] at hh
        have := P.apart c.first hh P.base
        simp [Axes.ang,S.self] at this
  exact help _ (Nat.find_spec ex) (fun _ => Nat.find_min ex)

theorem Patch.look (P : S.Patch W H) (hb : S.span W B S.M) (ha : S.active W H A)
    (ne : A ≠ B) (hy : S.domain W A y) :
    S.ang B y (S.p A 1) ≤ 5*S.k := by
  obtain ⟨z,hz,e⟩ := marker hb ne.symm (S.foot B y)
  have := P.apart ha hy hz
  have := S.add A y (S.p B y) z
  rw [S.rev] at e
  exact S.rightAngle (S.foot A 1) (S.foot B y) ne (by omega)

theorem Patch.stab (P : S.Patch W H) (hb : S.span W B S.M) (hg : g ∈ P.next)
    (he : g • B = B) : g ∈ H ∨ g ∈ S.R B := by
  obtain ⟨n,hn⟩ := red hg
  clear hg
  induction n generalizing g with
  | zero => exact .inl hn.1
  | succ n ih =>
    obtain ⟨A,C,r,t,hr,ht,rfl,c⟩ := P.chain hn
    by_cases h : A = B
    · subst A
      have et : t • B = B := by
        rw [mul_smul] at he
        exact (MulAction.injective r) (he.trans (S.holds hr).symm)
      have tr : S.Reduced W H n t :=
        ⟨ht,fun i hi a => hn.2 (i+1) (by omega) ⟨B,c.first,r,hr,t,a,rfl⟩⟩
      rcases ih et tr with e|e
      · rw [P.disjoint c.first e et,mul_one]
        exact .inr hr
      · exact .inr ((S.R B).mul_mem hr e)
    obtain ⟨x,hx,y,hy,d⟩ := hb
    have a := P.look (B := B) ⟨x,hx,y,hy,d⟩ c.first h (c.hits _ hx)
    have b := P.look (B := B) ⟨x,hx,y,hy,d⟩ c.first h (c.hits _ hy)
    have f := S.move (r*t) B x y
    rw [he] at f
    have := S.add B (r*t*x) (S.p A 1) (r*t*y)
    rw [S.rev] at b
    have := S.big
    omega

def orbit (H : Subgroup G) (W : Set G) : Set G := {y | ∃ h ∈ H, ∃ x ∈ W, h*x = y}

theorem orbit_move (hg : g ∈ H) (hx : x ∈ orbit H W) : g*x ∈ orbit H W := by
  obtain ⟨h,hh,z,hz,rfl⟩ := hx
  exact ⟨_,H.mul_mem hg hh,z,hz,mul_assoc _ _ _⟩

theorem Patch.focus (P : S.Patch W H) (b : G) :
    ∃ g ∈ P.next, ∀ A, S.active W H A → ∀ y, S.domain W A y → 5*S.k < S.ang A y (g*b) := by
  classical
  by_cases h : ∃ A, S.active W H A
  swap
  · exact ⟨1,P.next.one_mem,fun A ha => False.elim (h ⟨A,ha⟩)⟩
  let test := fun m => ∃ g ∈ P.next, ∃ A, S.active W H A ∧ S.ht A (g*b) = m
  obtain ⟨A,ha⟩ := h
  have ex : ∃ m, test m := ⟨_,1,P.next.one_mem,A,ha,rfl⟩
  obtain ⟨g,hg,C,hc,ec⟩ := Nat.find_spec ex
  have aux : ∃ r ∈ S.R C, ∀ y, S.domain W C y → 5*S.k < S.ang C y (r*(g*b)) := by
    by_cases z : ∃ y, S.domain W C y ∧ S.ang C y (g*b) ≤ 5*S.k
    · obtain ⟨y,⟨r,hr,er,x,hx,ey⟩,eb⟩ := z
      refine ⟨_,(S.R C).inv_mem hr,fun v hv => ?_⟩
      have e := S.move r C (r⁻¹*(g*b)) x
      rw [mul_inv_cancel_left,S.holds hr] at e
      have := P.apart hc hv hx
      have := S.add C v (r⁻¹*(g*b)) x
      have := S.add C (g*b) y (r*x)
      rw [S.rev] at eb
      omega
    · refine ⟨1,(S.R C).one_mem,fun y hy => ?_⟩
      rw [one_mul]
      exact lt_of_not_ge (fun e => z ⟨y,hy,e⟩)
  obtain ⟨r,hr,d⟩ := aux
  have he := P.next.mul_mem (show r ∈ P.next from ⟨1,single hc hr⟩) hg
  refine ⟨r*g,he,fun B hb y hy => ?_⟩
  by_cases eq : B = C
  · subst B
    rw [mul_assoc]
    exact d _ hy
  let a := r*g*b
  have f : S.ht C a = Nat.find ex := by
    have e := S.up r C (g*b)
    rw [S.holds hr,← mul_assoc] at e
    exact e.trans ec
  have lb : S.ht C a ≤ S.ht B a := f.le.trans (Nat.find_min' ex ⟨_,he,B,hb,rfl⟩)
  have bound : S.ang B a (S.p C a) ≤ 5*S.k := by
    by_contra! e
    have hd := S.far (show 2*S.k < S.ang B a (S.p C a) by omega)
    change _ ≤ S.ht C a + _ at hd
    omega
  obtain ⟨x,hx,fx⟩ := marker hc.1 (Ne.symm eq) (S.foot C a)
  have := S.add B a (S.p C a) x
  have := S.add B y a x
  rw [S.rev] at fx
  have := P.apart hb hy hx
  change 5*S.k < S.ang B y a
  omega

theorem Patch.wide (P : S.Patch W H) (d : S.span (orbit P.next W) B (S.M+20*S.k)) :
    ∃ g ∈ P.next, S.span W (g • B) S.M := by
  obtain ⟨g,hg,h⟩ := P.focus (S.p B 1)
  have eb := S.qm g (S.p B 1)
  rw [S.foot] at eb
  by_contra! bad
  let C := g • B
  have hc : ¬ S.span W C S.M := bad _ hg
  have near (v) (hv : v ∈ orbit P.next W) : ∃ x ∈ W, S.ang C v x ≤ 10*S.k := by
    obtain ⟨t,ht,z,hz,rfl⟩ := hv
    by_cases ht' : t ∈ H
    · exact ⟨_,P.act ht' hz,by simp [Axes.ang,S.self]⟩
    obtain ⟨A,ha,f⟩ := P.lead ht ht'
    have ne : A ≠ C := by rintro rfl; exact hc ha.1
    have e := S.rightAngle (S.foot A 1) eb ne (h A ha _ (f z hz))
    obtain ⟨x,hx,ex⟩ := marker ha.1 ne (S.foot A 1)
    rw [S.rev] at ex
    exact ⟨x,hx,(S.add C (t*z) (S.p A 1) x).trans ((add_le_add e ex).trans (by omega))⟩
  obtain ⟨x,hx,y,hy,t⟩ := d
  obtain ⟨u,hu,du⟩ := near (g*x) (orbit_move hg hx)
  obtain ⟨v,hv,dv⟩ := near (g*y) (orbit_move hg hy)
  apply hc
  refine ⟨u,hu,v,hv,?_⟩
  have := S.add C (g*x) u (g*y)
  have := S.add C u v (g*y)
  rw [S.rev] at dv
  have e : S.ang C (g*x) (g*y) = S.ang B x y := S.move _ _ _ _
  omega

def grow (S : Spins G I) (H : Subgroup G) (W : Set G) : Set G :=
  {x | ∃ y ∈ orbit H W, S.d x y ≤ 1}

theorem Patch.widen (P : S.Patch W H) : S.Patch (S.grow P.next W) P.next := by
  refine ⟨⟨1,⟨1,P.next.one_mem,1,P.base,one_mul _⟩,by simp [S.self]⟩,?_,?_⟩
  · rintro h x hh ⟨y,hy,d⟩
    exact ⟨_,orbit_move hh hy,by rwa [S.left]⟩
  intro B h
  obtain ⟨x,⟨u,hu,eu⟩,y,⟨v,hv,ev⟩,d⟩ := h
  have e : S.M + 20*S.k < S.ang B u v := by
    have := S.add B x u y
    have := S.add B u v y
    have := S.squeeze B x u
    have := S.squeeze B y v
    have := S.rev B v y
    have := S.pos
    omega
  obtain ⟨g,hg,ha⟩ := P.wide (B := B) ⟨u,hu,v,hv,e⟩
  have hh : S.R (g • B) ≤ P.next := by
    by_cases he : S.R (g • B) ≤ H
    · exact le_trans he P.le
    exact fun r hr => ⟨1,single ⟨ha,he⟩ hr⟩
  intro r hr
  simpa [mul_assoc] using P.next.mul_mem
    (P.next.mul_mem (P.next.inv_mem hg) (hh (S.conj hr g))) hg

def kernel (S : Spins G I) : Subgroup G := Subgroup.closure {r | ∃ A, r ∈ S.R A}

theorem rot (hr : g ∈ S.R A) : g ∈ S.kernel := Subgroup.subset_closure ⟨A,hr⟩

instance normal (S : Spins G I) : S.kernel.Normal := by
  constructor
  intro x hx g
  unfold kernel at *
  induction hx using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨A,ha⟩ := ha
    exact Subgroup.subset_closure ⟨_,S.conj ha g⟩
  | one => simp
  | mul a b _ _ ia ib =>
    rw [show g*(a*b)*g⁻¹ = (g*a*g⁻¹)*(g*b*g⁻¹) by group]
    exact Subgroup.mul_mem _ ia ib
  | inv a _ ih => simpa [mul_assoc] using Subgroup.inv_mem _ ih

theorem controls (hg : g ∈ S.kernel) :
    ∃ n : ℕ, ∀ {V : Set G} {U : Subgroup G}, S.Patch V U →
    (∀ x, S.d 1 x ≤ n → x ∈ V) → g ∈ U := by
  unfold kernel at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨B,hb⟩ := ha
    by_cases e : a = 1
    · exact ⟨0,fun {_} {U} _ _ => e.symm ▸ U.one_mem⟩
    refine ⟨S.d 1 (a*1), fun {_} {U} P d => P.tight B ?_ hb⟩
    have h : S.M + 500*S.k < S.ang B 1 (a*1) := S.long hb e 1
    exact ⟨1,P.base,_,d _ le_rfl,by omega⟩
  | one => exact ⟨0,fun {_} {U} _ _ => U.one_mem⟩
  | mul a b _ _ ia ib =>
    obtain ⟨i,hi⟩ := ia
    obtain ⟨j,hj⟩ := ib
    exact ⟨max i j,fun {_} {U} P d => U.mul_mem (hi P (fun x h => d _ (by omega)))
      (hj P (fun x h => d _ (by omega)))⟩
  | inv a _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,fun {_} {U} P d => U.inv_mem (hi P d)⟩

theorem Patch.exhaust (P : S.Patch W H) (J : Subgroup G → Prop) (init : J H)
    (step : ∀ {V : Set G} {U : Subgroup G} (Q : S.Patch V U), W ⊆ V → J U → J Q.next)
    (hg : g ∈ S.kernel) : ∃ U : Subgroup G, H ≤ U ∧ J U ∧ g ∈ U := by
  obtain ⟨n,hn⟩ := controls hg
  have ex (m : ℕ) : ∃ V U, S.Patch V U ∧ W ⊆ V ∧ H ≤ U ∧ J U ∧ ∀ x, S.d 1 x ≤ m → x ∈ V := by
    induction m with
    | zero =>
      exact ⟨W,H,P,Set.Subset.rfl,le_rfl,init,fun x hx => by rw [← S.eq (Nat.eq_zero_of_le_zero hx)]; exact P.base⟩
    | succ m ih =>
      obtain ⟨V,U,Q,sub,h,e,d⟩ := ih
      refine ⟨_,_,Q.widen,fun x hx => ⟨x,⟨1,Q.next.one_mem,x,sub hx,one_mul _⟩,by simp [S.self]⟩,h.trans Q.le,step Q sub e,fun x hx => ?_⟩
      obtain ⟨y,ey,hy⟩ := S.cut 1 x _ (min_le_right m _)
      exact ⟨y,⟨1,Q.next.one_mem,y,d _ (by omega),one_mul _⟩,by rw [S.sym]; omega⟩
  obtain ⟨V,U,Q,_,h,e,d⟩ := ex n
  exact ⟨U,h,e,hn Q d⟩

theorem Patch.avoid (P : S.Patch W H) (hg : g ∈ S.kernel) (h : g ∈ W) : g ∈ H := by
  obtain ⟨U,_,he,hu⟩ := P.exhaust (fun U => ∀ z ∈ U, z ∈ W → z ∈ H)
    (fun _ h _ => h) (by
      intro V U Q sub ih z hz hzw
      by_cases e : z ∈ U
      · exact ih _ e hzw
      obtain ⟨A,ha,f⟩ := Q.lead hz e
      have a := f 1 Q.base
      rw [mul_one] at a
      have := Q.apart ha a (sub hzw)
      simp [Axes.ang,S.self] at this) hg
  exact he g hu h

theorem shorten (S : Spins G I) (hh : ∀ A r, r ∈ S.R A → r ≠ 1 →
    2*S.M + 500*S.k < S.ang A 1 (r*1)) (hg : g ∈ S.kernel) (ne : g ≠ 1) :
    ∃ A, S.M < S.ang A 1 g ∧ ∃ r ∈ S.R A, S.d 1 (r*g) < S.d 1 g := by
  let J := fun (U : Subgroup G) => ∀ z ∈ U, z ≠ 1 →
    ∃ A, S.M < S.ang A 1 z ∧ ∃ r ∈ S.R A, S.d 1 (r*z) < S.d 1 z
  have P : S.Patch {1} ⊥ := by
    refine ⟨rfl,by simp,?_⟩
    rintro A ⟨x,rfl,y,rfl,h⟩
    simp [Axes.ang,S.self] at h
  have step {V : Set G} {U : Subgroup G} (Q : S.Patch V U) (_ : ({1} : Set G) ⊆ V)
      (e : J U) : J Q.next := by
    intro z hz nz
    by_cases a : z ∈ U
    · exact e z a nz
    obtain ⟨A,ha,f⟩ := Q.lead hz a
    obtain ⟨r,hr,er,x,hx,d⟩ := f 1 Q.base
    rw [mul_one] at d
    have t := S.move r A x 1
    rw [S.holds hr] at t
    have := Q.width ha hx Q.base
    have := S.add A z (r*x) (r*1)
    have := S.add A 1 z (r*1)
    have := hh A r hr er
    have := S.pos
    have hl : S.M < S.ang A 1 z := by omega
    refine ⟨A,hl,r⁻¹,(S.R A).inv_mem hr,?_⟩
    have hf := S.far (show 2*S.k < S.ang A 1 z by omega)
    have he := S.up r A 1
    rw [S.holds hr] at he
    have := S.route A (r*1) z
    have := S.rev A z (r*1)
    rw [← S.left r 1 (r⁻¹*z),mul_inv_cancel_left]
    omega
  obtain ⟨U,_,e,h⟩ := P.exhaust J (by simp [J]) step hg
  exact e _ h ne

variable {Y : Type} [Group Y] {f : G →* Y}

def under (f : G →* Y) (H : Subgroup G) (g : G) : Prop := ∃ h ∈ H, f g = f h

theorem under.mul (a : under f H g) (b : under f H h) : under f H (g*h) := by
  obtain ⟨u,hu,e⟩ := a
  obtain ⟨v,hv,d⟩ := b
  exact ⟨_,H.mul_mem hu hv,by rw [map_mul,e,d,map_mul]⟩

theorem Patch.descend (P : S.Patch W H) (hf : f.ker = S.kernel)
    (J : G → Prop) (base : ∀ h ∈ H, J h)
    (step : ∀ {V : Set G} {U : Subgroup G} (Q : S.Patch V U),
      (∀ x ∈ U, J x) → (∀ x ∈ Q.next, under f H x) → ∀ x ∈ Q.next, J x)
    (hg : under f H g) : J g := by
  obtain ⟨h,hh,eh⟩ := hg
  have e : g*h⁻¹ ∈ S.kernel := by
    rw [← hf, MonoidHom.mem_ker,map_mul,map_inv,eh,mul_inv_cancel]
  have promote {V : Set G} {U : Subgroup G} (Q : S.Patch V U)
      (u : ∀ x ∈ U, under f H x) : ∀ x ∈ Q.next, under f H x := by
    rintro x ⟨n,w⟩
    induction n generalizing x with
    | zero => exact u x w
    | succ n ih =>
      rw [Word] at w
      obtain ⟨A,_,r,hr,t,ht,rfl⟩ := w
      have fr : f r = 1 := by rw [← MonoidHom.mem_ker,hf]; exact rot hr
      exact under.mul ⟨1,H.one_mem,by rw [fr,map_one]⟩ (ih _ ht)
  obtain ⟨U,le,⟨_,d⟩,he⟩ := P.exhaust
    (fun U => (∀ x ∈ U, under f H x) ∧ ∀ x ∈ U, J x)
    ⟨fun x hx => ⟨x,hx,rfl⟩,base⟩
    (fun Q _ ih => ⟨promote Q ih.1,step Q ih.2 (promote Q ih.1)⟩) e
  exact d g (by simpa using U.mul_mem he (le hh))

theorem Patch.old (P : S.Patch W H) (hf : f.ker = S.kernel)
    (hg : under f H g) (ht : IsOfFinOrder g) : ∃ u, under f H u ∧ u*g*u⁻¹ ∈ H := by
  refine P.descend hf (fun x => IsOfFinOrder x → ∃ u, under f H u ∧ u*x*u⁻¹ ∈ H)
    (fun x hx _ => ⟨1,⟨1,H.one_mem,rfl⟩,by simpa⟩) ?_ hg ht
  intro V U Q ih sub x hx tx
  obtain ⟨u,hu,ex⟩ := Q.conjugate hx tx
  obtain ⟨n,hn,en⟩ := isOfFinOrder_iff_pow_eq_one.mp tx
  obtain ⟨v,hv,d⟩ := ih _ ex (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,by rw [conj_pow,en]; group⟩)
  exact ⟨_,hv.mul (sub _ hu),by simpa [mul_assoc] using d⟩

theorem Patch.fresh (P : S.Patch W H) (hf : f.ker = S.kernel)
    (ax : ∀ x ∈ H, ∀ B, x • B = B → x ≠ 1 → B = A)
    (hg : under f H g) (hb : g • B = B) (hn : g ∉ S.R B) :
    ∃ t, under f H t ∧ t • B = A := by
  refine P.descend hf (fun x => ∀ C, x • C = C → x ∉ S.R C →
    ∃ t, under f H t ∧ t • C = A) ?_ ?_ hg B hb hn
  · intro x hx C he e
    exact ⟨1,⟨1,H.one_mem,rfl⟩,by rw [one_smul]; exact ax x hx _ he (fun h => e (by rw [h]; exact (S.R C).one_mem))⟩
  intro V U Q ih sub x hx C he e
  obtain ⟨n,hn⟩ := S.drift he (by rintro rfl; exact e (S.R C).one_mem)
    1 (S.M+20*S.k)
  obtain ⟨t,ht,d⟩ := Q.wide (B := C)
    ⟨1,⟨1,Q.next.one_mem,1,Q.base,one_mul _⟩,
      x^n*1,⟨_,Q.next.pow_mem hx n,1,Q.base,rfl⟩,hn⟩
  have f₁ : t*x*t⁻¹ ∈ Q.next := Q.next.mul_mem (Q.next.mul_mem ht hx) (Q.next.inv_mem ht)
  have f₂ : (t*x*t⁻¹) • (t • C) = t • C := by rw [mul_smul,inv_smul_smul,mul_smul,he]
  have f₃ : t*x*t⁻¹ ∉ S.R (t • C) := by
    intro h
    exact e (by simpa [mul_assoc] using S.conj h t⁻¹)
  obtain ⟨v,hv,dv⟩ := ih _ ((Q.stab d f₁ f₂).resolve_right f₃) _ f₂ f₃
  exact ⟨_,hv.mul (sub _ ht),by rw [mul_smul,dv]⟩

end Spins

variable {Y : Type} [Group Y] {f : G →* Y}

theorem Road.balls (Q : Road Y) (left : ∀ a b c, Q.d (a*b) (a*c) = Q.d b c)
    (one : {x | Q.d 1 x ≤ 1}.Finite) (n) : {x | Q.d 1 x ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : Y)).subset
    exact fun x h => (Q.eq (Nat.eq_zero_of_le_zero h)).symm
  | succ n ih =>
    apply ((ih.prod one).image (fun p => p.1*p.2)).subset
    intro x h
    change Q.d 1 x ≤ n+1 at h
    obtain ⟨u,eu,hu⟩ := Q.cut 1 x _ (min_le_right n _)
    refine ⟨(u,u⁻¹*x),⟨show Q.d 1 u ≤ n by omega,show Q.d 1 (u⁻¹*x) ≤ 1 by
      rw [← left u 1 (u⁻¹*x),mul_one,mul_inv_cancel_left]; omega⟩,mul_inv_cancel_left u x⟩

structure ImageRoad (E : Road G) (Q : Road Y) (f : G →* Y) : Prop where
  le : ∀ x y, Q.d (f x) (f y) ≤ E.d x y
  hit : ∀ x y, ∃ z, f z = y ∧ E.d x z = Q.d (f x) y
  left : ∀ a b c, Q.d (a*b) (a*c) = Q.d b c

theorem roadImage (E : Road G) (e : ∀ a b c, E.d (a*b) (a*c) = E.d b c)
    (sf : Function.Surjective f) : ∃ Q, ImageRoad E Q f := by
  let R (a b : Y) := ∃ x y, f x = a ∧ f y = b ∧ E.d x y ≤ 1
  have sy : ∀ a b, R a b → R b a := by
    rintro _ _ ⟨x,y,rfl,rfl,h⟩
    exact ⟨y,x,rfl,rfl,by rwa [E.sym]⟩
  have c (x y) : Walk R (E.d x y) (f x) (f y) := by
    induction hn : E.d x y generalizing x with
    | zero => rw [E.eq hn]; exact .nil _
    | succ n ih =>
      obtain ⟨z,hz,he⟩ := E.cut x y 1 (by omega)
      exact .step ⟨x,z,rfl,rfl,hz.le⟩ (ih z (by omega))
  have co : ∀ a b, ∃ n, Walk R n a b := by
    intro a b
    obtain ⟨x,rfl⟩ := sf a
    obtain ⟨y,rfl⟩ := sf b
    exact ⟨_,c x y⟩
  obtain ⟨Q,w,l⟩ := Walk.road R sy co
  have le (x y) := l (c x y)
  have lift {a b n} (h : Walk R n a b) (x) (hx : f x = a) :
      ∃ z, f z = b ∧ E.d x z ≤ n := by
    induction h generalizing x with
    | nil => exact ⟨x,hx,(E.self x).le⟩
    | step h _ ih =>
      obtain ⟨u,v,hu,hv,he⟩ := h
      obtain ⟨z,hz,ez⟩ := ih (x*u⁻¹*v) (by rw [map_mul,map_mul,map_inv,hx,hu,mul_inv_cancel,one_mul,hv])
      have := E.tri x (x*u⁻¹*v) z
      have := e (x*u⁻¹) u v
      rw [inv_mul_cancel_right] at this
      exact ⟨z,hz,by omega⟩
  have hit (x y) : ∃ z, f z = y ∧ E.d x z = Q.d (f x) y := by
    obtain ⟨z,rfl,ez⟩ := lift (w (f x) y) x rfl
    exact ⟨z,rfl,le_antisymm ez (le _ _)⟩
  have mv (a b c : Y) : Q.d (a*b) (a*c) ≤ Q.d b c := by
    obtain ⟨x,rfl⟩ := sf a
    obtain ⟨y,rfl⟩ := sf b
    obtain ⟨z,rfl,h⟩ := hit y c
    rw [← map_mul,← map_mul,← h,← e x y z]
    exact le _ _
  exact ⟨Q,le,hit,fun a b c => le_antisymm (mv _ _ _) (by simpa using mv a⁻¹ (a*b) (a*c))⟩

namespace Spins
variable {S : Spins G I} {E : Road G} {Q : Road Y}

theorem fourImage (e : S.Electric E) (im : ImageRoad E Q f) (hf : f.ker = S.kernel)
    (hh : ∀ A r, r ∈ S.R A → r ≠ 1 → 2*S.M + 500*S.k < S.ang A 1 (r*1))
    (turn : ∀ {x y : G} {A : I}, S.M < 4*S.ang A x y →
      ∀ g : G, g • A = A → E.d x (g*y) ≤ E.d x y) : ∃ k, Q.Four k := by
  obtain ⟨k,hk⟩ := e.short.hyper
  refine ⟨k, ?_⟩
  intro a b c d
  have aux (x y z t : G) (ht : f t = 1) :
      Q.d 1 (f y) + Q.d (f x) (f z) ≤
        max (E.d 1 x + E.d y z) (E.d z t + E.d x y) + k := by
    induction he : S.d 1 t using Nat.strong_induction_on generalizing x y z t with
    | h n ih =>
      by_cases h : t = 1
      · subst t
        have := hk 1 x y z
        have h₁ := im.le 1 y
        rw [map_one] at h₁
        rw [E.sym z 1]
        exact (Nat.add_le_add h₁ (im.le x z)).trans this
      have hn : t ∈ S.kernel := by rw [← hf]; exact ht
      obtain ⟨A,ha,r,hr,d⟩ := S.shorten hh hn h
      have er : f r = 1 := by rw [← MonoidHom.mem_ker,hf]; exact rot hr
      have next := ih _ (d.trans_eq he) (t := r*t)
      have eq : f (r*t) = 1 := by rw [map_mul,er,ht,one_mul]
      by_cases h₁ : S.M < 4*S.ang A 1 x
      · have hh' := next (r*x) (r*y) (r*z) eq rfl
        simp only [map_mul,er,one_mul,e.left] at hh'
        have := turn h₁ r (S.holds hr)
        omega
      by_cases h₂ : S.M < 4*S.ang A x y
      · have hh' := next x (r*y) (r*z) eq rfl
        simp only [map_mul,er,one_mul,e.left] at hh'
        have := turn h₂ r (S.holds hr)
        omega
      by_cases h₃ : S.M < 4*S.ang A y z
      · have hh' := next x y (r*z) eq rfl
        simp only [map_mul,er,one_mul,e.left] at hh'
        have := turn h₃ r (S.holds hr)
        omega
      have := S.add A 1 x t
      have := S.add A x y t
      have := S.add A y z t
      have hh' := next x y z eq rfl
      have := turn (show S.M < 4*S.ang A z t by omega) r (S.holds hr)
      omega
  obtain ⟨x,ex,hx⟩ := im.hit 1 (a⁻¹*b)
  obtain ⟨y,ey,hy⟩ := im.hit x (a⁻¹*c)
  obtain ⟨z,ez,hz⟩ := im.hit y (a⁻¹*d)
  obtain ⟨t,et,ht⟩ := im.hit z 1
  have h := aux x y z t et
  rw [hx,hy,hz,ht,ex,ey,ez,map_one] at h
  have tr (u : Y) : Q.d 1 (a⁻¹*u) = Q.d a u := by simpa using (im.left a 1 (a⁻¹*u)).symm
  rw [Q.sym (a⁻¹*d) 1, tr,tr,tr,im.left,im.left,im.left] at h
  exact h

end Spins

namespace Grid
variable (D : Grid G)

def len (x : G) := D.d 1 x

theorem delta (x y : G) : D.d x y = D.len (x⁻¹*y) := by
  unfold len
  simpa using (D.left x⁻¹ x y).symm

theorem inv (x : G) : D.len x⁻¹ = D.len x := by
  simpa [len,D.sym x 1] using (D.left x 1 x⁻¹).symm

theorem mul (a b : G) : D.len (a*b) ≤ D.len a + D.len b := by
  have h := D.tri 1 a (a*b)
  rw [D.delta a,inv_mul_cancel_left] at h
  exact h

theorem len_zpow (x : G) (n : ℤ) : D.len (x^n) = D.len (x^n.natAbs) := by
  cases n with
  | ofNat => simp
  | negSucc n => simp [zpow_negSucc,D.inv]

theorem bound (x : G) (n : ℕ) : D.len (x^n) ≤ n * D.len x := by
  induction n with
  | zero => simp [len,D.self]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (D.mul _ _).trans (Nat.add_le_add_right ih _)

theorem unbounded {x} (hx : ¬ IsOfFinOrder x) (m : ℕ) : ∃ n : ℕ, m < D.len (x^n) := by
  by_contra! h
  apply hx
  have fin : (Submonoid.powers x : Set G).Finite := by
    apply (D.ball m).subset
    rintro _ ⟨n,rfl⟩
    exact h n
  exact finite_powers.mp fin

def Linear (x : G) : Prop :=
  ∃ c : ℕ, ∀ n m : ℕ, D.len (x^n) + D.len (x^m) ≤ D.len (x^(n+m)) + c

def Fast (k : ℕ) (x : G) : Prop :=
  10*k < D.len x ∧ 2*D.len x ≤ D.len (x*x) + 2*k

variable {D} {x : G} {k : ℕ}

theorem advance (F : D.toRoad.Four k) (h : D.Fast k x) (n : ℕ) :
    D.len (x^n) + D.len x ≤ D.len (x^(n+1)) + 3*k := by
  induction n with
  | zero => simp [len,D.self]
  | succ n ih =>
    have a := F 1 x (x*x) (x^(n+2))
    rw [D.delta x,D.delta (x*x),D.delta x (x*x)] at a
    rw [show x^(n+2) = x*(x^(n+1)) by rw [pow_succ'], inv_mul_cancel_left,
      show (x*x)⁻¹*(x*x^(n+1)) = x^n by rw [pow_succ']; group,
      inv_mul_cancel_left,← pow_succ'] at a
    change D.len (x*x) + D.len (x^(n+1)) ≤
      max (D.len x + D.len (x^n)) (D.len (x^(n+1+1)) + D.len x) + k at a
    unfold Fast at h
    omega

theorem straight (F : D.toRoad.Four k) (h : D.Fast k x) (n m : ℕ) :
    D.len (x^n) + D.len (x^m) ≤ D.len (x^(n+m)) + 4*k := by
  cases n with
  | zero => simp [len,D.self]
  | succ n =>
    have a := F 1 (x^n) (x^(n+1)) (x^(n+1+m))
    have eq (i j : ℕ) : D.d (x^i) (x^(i+j)) = D.len (x^j) := by
      rw [D.delta,pow_add,inv_mul_cancel_left]
    rw [eq (n+1) m,eq n 1,show n+1+m = n+(m+1) by omega,eq n (m+1),pow_one] at a
    have := advance F h n
    have := advance F h m
    rw [show n+1+m = n+(m+1) by omega]
    unfold Fast len at *
    omega

theorem minimal_fast (F : D.toRoad.Four k) (hk : 1 ≤ k) (h : 10*k < D.len x)
    (min : ∀ u, D.len x ≤ D.d u (x*u)) : D.Fast k x := by
  refine ⟨h,?_⟩
  unfold len at *
  obtain ⟨a,e,ha⟩ := D.cut 1 x (2*k+1) (by omega)
  have m := min a
  have f := F 1 a x (x*a)
  have g := F 1 x (x*a) (x*x)
  have ex := D.left x 1 a
  have ey := D.left x a x
  have ez := D.left x 1 x
  rw [mul_one] at ex ez
  omega

theorem disp (F : D.toRoad.Four k) (a b v g : G) (l s)
    (ha : D.d a (g*a) ≤ l) (hb : D.d b (g*b) ≤ l)
    (hv : D.d a v + D.d v b ≤ D.d a b + s) :
    D.d v (g*v) ≤ l+s+k := by
  have h := F a v b (g*v)
  have u := D.tri a (g*a) (g*v)
  have t := D.tri b (g*b) (g*v)
  rw [D.left] at u t
  rw [D.sym b v] at t
  omega

theorem partner (F : D.toRoad.Four k) (hx : ¬ IsOfFinOrder x) :
    ∃ a y : G, D.Fast k y ∧ Commute y (a⁻¹*x*a) := by
  classical
  let t := 11*k+1
  let s := {a | D.d 1 a ≤ D.len x+k} ×ˢ {a | D.d 1 a ≤ t}
  let : Fintype s := ((D.ball (D.len x+k)).prod (D.ball t)).fintype
  let m := Fintype.card s
  obtain ⟨n,hn⟩ := D.unbounded hx ((m+1)*t)
  let b := x^n
  change _ < D.d 1 b at hn
  obtain ⟨V,hV⟩ := D.arc 1 b
  have choose (i : Fin (m+1)) : ∃ u ∈ V, ∃ v ∈ V, D.d 1 u = i.val*t ∧
      D.d 1 v = i.val*t+t := by
    have := Nat.mul_le_mul_right t i.isLt
    rw [Nat.succ_mul] at this
    obtain ⟨u,hu,eu⟩ := hV.2.2.2.1 (i.val*t) (by omega)
    obtain ⟨v,hv,ev⟩ := hV.2.2.2.1 (i.val*t+t) (by omega)
    exact ⟨u,hu,v,hv,eu,ev⟩
  choose u hu v hv eu ev using choose
  have uv (i) : D.d (u i) (v i) = t := by
    have h := hV.2.2.2.2 _ (hu i) _ (hv i) (by rw [eu,ev]; omega)
    unfold Road.Bet at h
    rw [eu,ev] at h
    omega
  have mem (i) : ((u i)⁻¹*x*u i, (u i)⁻¹*v i) ∈ s := by
    constructor
    · change D.len (_ * _) ≤ _
      rw [mul_assoc,← D.delta]
      have hb : D.d b (x*b) = D.len x := by
        rw [show x*b = b*x from (Commute.self_pow x n).eq,D.delta,inv_mul_cancel_left]
      have hh := disp F 1 b (u i) x (D.len x) 0 (by simp [len]) hb.le
        (by simpa using (hV.2.2.1 _ (hu i)).le)
      simpa using hh
    · change D.len ((u i)⁻¹*v i) ≤ _
      rw [← D.delta,uv]
  let col : Fin (m+1) → s := fun i => ⟨_,mem i⟩
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by rw [Fintype.card_fin]; exact Nat.lt_succ_self m)
  wlog hij : i < j generalizing i j
  · exact this j i ne.symm h.symm (lt_of_le_of_ne (le_of_not_gt hij) ne.symm)
  obtain ⟨hx',hy⟩ := Prod.mk.inj (congrArg Subtype.val h)
  dsimp [col] at hx' hy
  let y := (u i)⁻¹*u j
  let z := (u i)⁻¹*v i
  have ly : D.len y + D.d 1 (u i) = D.d 1 (u j) := by
    have hc := hV.2.2.2.2 _ (hu i) _ (hu j) (by rw [eu,eu]; exact Nat.mul_le_mul_right _ hij.le)
    unfold Road.Bet at hc
    rw [add_comm,show D.len y = D.d (u i) (u j) from (D.delta _ _).symm,hc]
  have lz : D.len z = t := (D.delta _ _).symm.trans (uv i)
  have lt : 10*k < D.len y := by
    have := Nat.mul_le_mul_right t (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at this
    rw [eu,eu] at ly
    unfold t at *
    omega
  have yz : y*z = (u i)⁻¹*v j := by
    change _ * ((u i)⁻¹*v i) = _
    rw [hy]; unfold y; group
  have lyz : D.len (y*z) = D.len y + t := by
    have ht := hV.2.2.2.2 _ (hu i) _ (hv j) (by rw [eu,ev]; have := Nat.mul_le_mul_right t (show i.val ≤ j.val from hij.le); omega)
    unfold Road.Bet at ht
    rw [yz,← D.delta]
    rw [eu,eu] at ly
    rw [eu,ev] at ht
    omega
  have zz : D.d z y + t = D.len y := by
    have ht := hV.2.2.2.2 _ (hv i) _ (hu j) (by
      rw [ev,eu,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hij)
    unfold Road.Bet at ht
    rw [ev,eu] at ht
    rw [eu,eu] at ly
    rw [show D.d z y = D.d (v i) (u j) from D.left _ _ _]
    omega
  refine ⟨u i,y,⟨lt,?_⟩,?_⟩
  · have a := F 1 y (y*z) (y*y)
    rw [D.left y z y, D.delta y (y*y),D.delta y (y*z),inv_mul_cancel_left,inv_mul_cancel_left] at a
    unfold len at *
    unfold t at *
    omega
  · show y * ((u i)⁻¹*x*u i) = _ * y
    calc
      _ = y * ((u j)⁻¹*x*u j) := by rw [hx']
      _ = _ := by unfold y; group

def Convex (D : Grid G) (P : Subgroup G) (r : ℕ) : Prop :=
  ∀ x y, x⁻¹*y ∈ P → ∀ u, D.Bet x u y → ∃ a, x⁻¹*a ∈ P ∧ D.d u a ≤ r

theorem Linear.convex (lin : D.Linear x) (F : D.toRoad.Four k) :
    ∃ r, D.Convex (Subgroup.zpowers x) r := by
  obtain ⟨c,hc⟩ := lin
  refine ⟨D.len x+c+k, ?_⟩
  have aux (a b u) (h : D.Bet a u b) (n : ℕ) (e : a⁻¹*b = x^n) :
      ∃ z, a⁻¹*z ∈ Subgroup.zpowers x ∧ D.d u z ≤ D.len x+c+k := by
    have f (i : ℕ) (hi : i ≤ n) : D.d a (a*x^i) + D.d (a*x^i) b ≤ D.d a b + c := by
      have hb : b = a*x^i*x^(n-i) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hi,← e,mul_inv_cancel_left]
      rw [D.delta a b,e,D.delta a (a*x^i),inv_mul_cancel_left,hb,D.delta,inv_mul_cancel_left]
      simpa [Nat.add_sub_of_le hi] using hc i (n-i)
    have hn : D.d a b = D.len (x^n) := by rw [D.delta,e]
    have find (m : ℕ) (hm : D.d a u ≤ D.len (x^m)) :
        ∃ i ≤ m, D.len (x^i) ≤ D.d a u ∧ D.d a u ≤ D.len (x^i) + D.len x := by
      induction m with
      | zero =>
        refine ⟨0,le_rfl,by simp [len,D.self],by omega⟩
      | succ m ih =>
        by_cases e : D.d a u ≤ D.len (x^m)
        · obtain ⟨i,hi,f⟩ := ih e; exact ⟨i,by omega,f⟩
        rw [pow_succ] at hm
        exact ⟨m,by omega,by omega,hm.trans (D.mul _ _)⟩
    unfold Road.Bet at h
    obtain ⟨i,hi,lo,up⟩ := find n (by omega)
    have hp := f i hi
    have hh := F a u b (a*x^i)
    rw [D.sym b (a*x^i)] at hh
    have ea : D.d a (a*x^i) = D.len (x^i) := by rw [D.delta,inv_mul_cancel_left]
    exact ⟨a*x^i,by rw [inv_mul_cancel_left]; exact Subgroup.npow_mem_zpowers _ _,by omega⟩
  rintro a b ⟨i,hi⟩ u hu
  cases i with
  | ofNat n => exact aux a b u hu n (by simpa using hi.symm)
  | negSucc n =>
    obtain ⟨z,hz,d⟩ := aux b a u (D.flip hu) (n+1)
      (by simpa [zpow_negSucc] using (congrArg Inv.inv hi).symm)
    refine ⟨z,?_,d⟩
    rw [← show a⁻¹*b*(b⁻¹*z) = a⁻¹*z by group]
    exact Subgroup.mul_mem _ ⟨_,hi⟩ hz

theorem central_near (F : D.toRoad.Four k) (lin : D.Linear x) (hx : ¬ IsOfFinOrder x) :
    ∃ r, ∀ g, Commute g x → ∃ a ∈ Subgroup.zpowers x, D.d g a ≤ r := by
  obtain ⟨r,hr⟩ := lin.convex F
  obtain ⟨c,hc⟩ := lin
  refine ⟨r+c+4*k,fun g hg => ?_⟩
  obtain ⟨n,hn⟩ := D.unbounded hx (D.len g+c)
  let b := x^n
  let a := b⁻¹
  have hab : 2*D.len b ≤ D.d a b + c := by
    rw [D.delta,show a⁻¹*b = x^(n+n) by simp [a,b,pow_add]]
    simpa [two_mul,b] using hc n n
  have ag : D.d a (g*a) = D.len g := by
    rw [((hg.pow_right n).inv_right).eq,D.delta,inv_mul_cancel_left]
  have bg : D.d b (g*b) = D.len g := by
    rw [(hg.pow_right n).eq,D.delta,inv_mul_cancel_left]
  have fa := F a (g*a) g (g*b)
  have fb := F b (g*b) g (g*a)
  have fc := F a (g*a) (g*b) b
  have ga : D.d g (g*a) = D.len b := by
    rw [D.delta,inv_mul_cancel_left]; exact D.inv b
  have gb : D.d g (g*b) = D.len b := by rw [D.delta,inv_mul_cancel_left]
  rw [D.left,ag,gb,D.sym (g*a) g,ga] at fa
  rw [D.left,D.sym b a,D.sym b g,bg,ga,D.sym (g*b) g,gb] at fb
  rw [ag,D.sym (g*b) b,bg,D.left,D.sym (g*a) b] at fc
  change D.len g + c < D.len b at hn
  have h₁ := D.tri a (g*b) b
  rw [D.sym (g*b) b,bg] at h₁
  have h₂ := D.tri b (g*a) a
  rw [D.sym b a,D.sym (g*a) a,ag] at h₂
  obtain ⟨z,hz,ez⟩ := D.near F (show D.d a g + D.d g b ≤ D.d a b + (c+3*k) by omega)
  have ha : a ∈ Subgroup.zpowers x := Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)
  obtain ⟨w,hw,ew⟩ := hr a b (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha)
    (Subgroup.npow_mem_zpowers _ _)) z hz
  have := D.tri g z w
  exact ⟨w,by simpa using (Subgroup.zpowers x).mul_mem ha hw,by omega⟩

theorem Linear.powers (l : D.Linear x) (i : ℕ) : D.Linear (x^i) := by
  obtain ⟨a,h⟩ := l
  exact ⟨a,fun n m => by simpa only [← pow_mul,mul_add] using h (i*n) (i*m)⟩

theorem Linear.root (i : ℕ) (hi : 0 < i) (l : D.Linear (x^i)) : D.Linear x := by
  obtain ⟨a,h⟩ := l
  let r := i*D.len x
  have aux (n : ℕ) :
      D.len (x^n) ≤ D.len ((x^i)^(n/i)) + r ∧
      D.len ((x^i)^(n/i)) ≤ D.len (x^n) + r := by
    have e : (x^i)^(n/i) * x^(n%i) = x^n := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
    have hr : D.len (x^(n%i)) ≤ r := (D.bound _ _).trans (Nat.mul_le_mul_right _ (Nat.mod_lt n hi).le)
    have u := D.mul ((x^i)^(n/i)) (x^(n%i))
    rw [e] at u
    have v := D.mul (x^n) (x^(n%i))⁻¹
    rw [D.inv,← e,mul_inv_cancel_right,e] at v
    omega
  refine ⟨a+4*r, fun n m => ?_⟩
  have e := h (n/i) (m/i)
  have d : D.len ((x^i)^(n/i + m/i)) ≤ D.len (x^(n+m)) + 2*r := by
    have hu := D.mul (x^(n+m)) (x^(n%i + m%i))⁻¹
    rw [D.inv,show x^(n+m) * (x^(n%i + m%i))⁻¹ = (x^i)^(n/i + m/i) by
      rw [← pow_mul,mul_inv_eq_iff_eq_mul,← pow_add,mul_add]
      congr 1
      have := Nat.div_add_mod n i
      have := Nat.div_add_mod m i
      omega] at hu
    have hb := (D.bound x (n%i+m%i)).trans (Nat.mul_le_mul_right (D.len x)
      (show n%i+m%i ≤ 2*i by have := Nat.mod_lt n hi; have := Nat.mod_lt m hi; omega))
    rw [mul_assoc] at hb
    exact hu.trans (Nat.add_le_add_left hb _)
  have := aux n
  have := aux m
  omega

end Grid

def Strict (G : Type) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g → g ≠ 1 →
    (∃ n : ℕ, g ^ 3 ^ n = 1) ∧ {x : G | Commute x g}.Finite

def Cent (x : G) := Subgroup.centralizer ({x} : Set G)

theorem cent {x g : G} : g ∈ Cent x ↔ Commute g x := Subgroup.mem_centralizer_singleton_iff

theorem Strict.free (h : Strict G) {x g : G} (hx : ¬ IsOfFinOrder x)
    (e : Commute g x) (hg : IsOfFinOrder g) : g = 1 := by
  by_contra ne
  apply hx
  apply finite_powers.mp
  apply (h g hg ne).2.subset
  rintro _ ⟨n,rfl⟩
  exact e.symm.pow_left n

theorem Strict.odd (h : Strict G) (x : G) (e : x^2 = 1) : x = 1 := by
  by_contra ne
  obtain ⟨n,hn⟩ := (h x (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,e⟩) ne).1
  have hp : 3^n % 2 = 1 := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [pow_eq_pow_mod _ e,hp,pow_one] at hn
  exact ne hn

namespace Grid

variable {D : Grid G} {x : G} {k : ℕ}

theorem cindex (F : D.toRoad.Four k) (l : D.Linear x) (hx : ¬ IsOfFinOrder x) :
    (Subgroup.zpowers (⟨x,cent.mpr (Commute.refl _)⟩ : Cent x)).FiniteIndex := by
  let y : Cent x := ⟨x,cent.mpr (Commute.refl _)⟩
  let H := Subgroup.zpowers y
  obtain ⟨r,hr⟩ := central_near F l hx
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  let s : Set (Cent x) := {a | D.len a.val ≤ r}
  have fs : s.Finite := (D.ball r).preimage (f := (Cent x).subtype)
    ((Cent x).subtype_injective.injOn)
  apply Set.finite_univ_iff.mp
  apply (fs.image (fun a : Cent x => (a : Cent x ⧸ H))).subset
  rintro b -
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨z,⟨i,rfl⟩,d⟩ := hr (a.val)⁻¹ (cent.mp ((Cent x).inv_mem a.property))
  refine ⟨a*y^i,?_,?_⟩
  · change D.len ((a*y^i : Cent x) : G) ≤ r
    rw [D.delta, inv_inv] at d
    simpa [y] using d
  · apply QuotientGroup.eq.mpr
    simpa using H.inv_mem (show y^i ∈ H from ⟨i,rfl⟩)

open scoped IsMulCommutative in
theorem central (F : D.toRoad.Four k) (s : Strict G) (l : D.Linear x) (hx : ¬ IsOfFinOrder x) :
    IsCyclic (Cent x) ∧ ∀ g : G, Commute g x → ∃ n : ℕ, 0 < n ∧ g^n ∈ Subgroup.zpowers x := by
  let y : Cent x := ⟨x,cent.mpr (Commute.refl _)⟩
  let H := Subgroup.zpowers y
  have : H.FiniteIndex := cindex F l hx
  have key (g : Cent x) (n : ℕ) (u : Cent x) (h : u⁻¹*g^n*u ∈ H) : u⁻¹*g^n*u = g^n := by
    have e : Commute u y := Subtype.ext (cent.mp u.property).eq
    obtain ⟨i,hi⟩ := h
    have h' := (e.zpow_right i).eq
    dsimp only at hi
    rw [hi] at h'
    exact mul_right_cancel (show u⁻¹*g^n*u*u = g^n*u by simpa [mul_assoc] using h'.symm)
  have hp : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp (inferInstance : H.FiniteIndex))
  constructor
  · let t := MonoidHom.transfer (MonoidHom.id H)
    apply isCyclic_of_injective t
    apply (injective_iff_map_eq_one t).mpr
    intro g hg
    have he : g^H.index = 1 := by
      unfold t at hg
      rw [MonoidHom.transfer_eq_pow _ g (key g)] at hg
      exact congrArg Subtype.val hg
    apply Subtype.ext
    apply s.free hx (cent.mp g.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hp,congrArg Subtype.val he⟩
  · intro g h
    let u : Cent x := ⟨g,cent.mpr h⟩
    obtain ⟨i,hi⟩ := MonoidHom.transfer_eq_pow_aux u (key u)
    exact ⟨_,hp,i,by simpa [u,y] using congrArg Subtype.val hi⟩

theorem Fast.inf (F : D.toRoad.Four k) (h : D.Fast k x) : ¬ IsOfFinOrder x := by
  intro hf
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have t := advance F h m
  rw [e,show D.len 1 = 0 from D.self _] at t
  have := h.1
  omega

theorem Linear.integer (l : D.Linear x) (i : ℤ) : D.Linear (x^i) := by
  cases i with
  | ofNat n => simpa using l.powers n
  | negSucc n =>
    obtain ⟨c,h⟩ := l.powers (n+1)
    exact ⟨c,fun a b => by simpa only [zpow_negSucc,inv_pow,D.inv] using h a b⟩

theorem Linear.conjugate (l : D.Linear x) (a : G) : D.Linear (a*x*a⁻¹) := by
  obtain ⟨c,hc⟩ := l
  have d (g) : D.len (a*g*a⁻¹) ≤ D.len g + 2*D.len a ∧
      D.len g ≤ D.len (a*g*a⁻¹) + 2*D.len a := by
    have := D.mul (a*g) a⁻¹
    have := D.mul a g
    have := D.inv a
    have := D.mul a⁻¹ (a*g*a⁻¹)
    have h := D.mul (a⁻¹*(a*g*a⁻¹)) a
    rw [show a⁻¹*(a*g*a⁻¹)*a = g by group] at h
    omega
  refine ⟨c+6*D.len a, fun n m => ?_⟩
  rw [conj_pow,conj_pow,conj_pow]
  have := d (x^n)
  have := d (x^m)
  have := d (x^(n+m))
  have := hc n m
  omega

theorem linear (F : D.toRoad.Four k) (s : Strict G) (hx : ¬ IsOfFinOrder x) :
    D.Linear x := by
  obtain ⟨a,y,h,e⟩ := partner F hx
  have l : D.Linear y := ⟨4*k,straight F h⟩
  obtain ⟨n,hn,i,hi⟩ := (central F s l (h.inf F)).2 _ e.symm
  have l' := (l.integer i).conjugate a
  dsimp only at hi
  rw [hi] at l'
  have u : a*(a⁻¹*x*a)^n*a⁻¹ = x^n := by
    rw [show a⁻¹*x*a = a⁻¹*x*(a⁻¹)⁻¹ by rw [inv_inv],conj_pow]; group
  rw [u] at l'
  exact Linear.root n hn l'

theorem cent_comm (F : D.toRoad.Four k) (s : Strict G) (hx : ¬ IsOfFinOrder x)
    {a b : G} (ha : Commute a x) (hb : Commute b x) : Commute a b := by
  have := (central F s (linear F s hx) hx).1
  exact setLike_mul_comm (cent.mpr ha) (cent.mpr hb)

def Isolated (e : G) : Prop :=
  ¬ IsOfFinOrder e ∧ ∀ a ∈ Subgroup.zpowers e, a ≠ 1 → ∀ g : G,
    g*a*g⁻¹ ∈ Subgroup.zpowers e → g ∈ Subgroup.zpowers e

theorem isolate (F : D.toRoad.Four k) (s : Strict G) (hx : ¬ IsOfFinOrder x) :
    ∃ e : G, Isolated e ∧ x ∈ Subgroup.zpowers e := by
  have := (central F s (linear F s hx) hx).1
  obtain ⟨e,he⟩ := (Cent x).isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  have he' : Subgroup.zpowers e = Cent x := le_antisymm he.le he.ge
  have ex : x ∈ Subgroup.zpowers e := he'.symm ▸ (show x ∈ Cent x from cent.mpr (Commute.refl _))
  have ie : ¬IsOfFinOrder e := fun h => hx (h.of_mem_zpowers ex)
  have reg {a} (ha : a ∈ Subgroup.zpowers e) (ne : a ≠ 1) : ¬ IsOfFinOrder a :=
    fun h => ne (s.free hx (cent.mp (he' ▸ ha)) h)
  have aux {a g : G} (ha : a ∈ Subgroup.zpowers e) (ne : a ≠ 1)
      (hb : g*a*g⁻¹ ∈ Subgroup.zpowers e) : g*e*g⁻¹ ∈ Subgroup.zpowers e := by
    have nn : g*a*g⁻¹ ≠ 1 := by
      intro h
      apply ne
      calc
        a = g⁻¹*(g*a*g⁻¹)*g := by group
        _ = 1 := by rw [h]; group
    have e₁ : Commute e a := by
      obtain ⟨i,rfl⟩ := ha
      exact (Commute.refl _).zpow_right _
    rw [he']
    exact cent.mpr (cent_comm F s (reg hb nn) (e₁.map (MulAut.conj g))
      (cent.mp (he' ▸ hb)).symm)
  refine ⟨e,⟨ie,?_⟩,ex⟩
  intro a ha ne g hb
  have h₁ := aux ha ne hb
  have h₂ := aux (g := g⁻¹) hb (by
    intro h
    apply ne
    simpa [mul_assoc] using congrArg (fun y => g⁻¹*y*g) h)
    (by simpa [mul_assoc] using ha)
  have eq : Subgroup.zpowers e = Subgroup.zpowers (g*e*g⁻¹) := by
    refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr h₁)
    obtain ⟨i,hi⟩ := h₂
    dsimp only at hi
    exact ⟨i,by dsimp only; rw [conj_zpow,hi]; group⟩
  have ec (z) (h : z*e*z⁻¹ = e) : z ∈ Subgroup.zpowers e := by
    rw [he']
    exact cent.mpr (cent_comm F s ie (show Commute z e from mul_inv_eq_iff_eq_mul.mp h)
      (cent.mp (he'.le (Subgroup.mem_zpowers _))).symm)
  rcases (Subgroup.zpowers_eq_zpowers_iff ie).mp eq with h|h
  · exact ec g h.symm
  have hg : g^2 ∈ Subgroup.zpowers e := ec _ (by
    calc
      g^2*e*(g^2)⁻¹ = g*(g*e*g⁻¹)*g⁻¹ := by rw [sq]; group
      _ = g*e⁻¹*g⁻¹ := by rw [← h]
      _ = (g*e*g⁻¹)⁻¹ := by group
      _ = e := by rw [← h,inv_inv])
  by_cases h' : g^2 = 1
  · rw [s.odd g h']; exact Subgroup.one_mem _
  rw [he']
  exact cent.mpr (cent_comm F s (reg hg h') (Commute.self_pow _ _)
    (cent.mp (he'.le hg)).symm)

end Grid

structure Shadow (G I : Type) [Group G] [MulAction G I] extends Grid G where
  k : ℕ
  pos : 1 ≤ k
  four : toRoad.Four k
  q : G → I
  p : I → G → G
  qm : ∀ g x, q (g*x) = g • q x
  pm : ∀ g A x, p (g • A) (g*x) = g*p A x
  foot : ∀ A x, q (p A x) = A
  best : ∀ {A x y}, q y = A → d x (p A x) ≤ d x y
  close : ∀ {x y}, q x = q y → ∀ v, toRoad.Bet x v y → ∃ a, q a = q x ∧ d v a ≤ k

namespace Shadow
variable (T : Shadow G I)

theorem gate {A : I} {x y : G} (hy : T.q y = A) :
    T.d x (T.p A x) + T.d (T.p A x) y ≤ T.d x y + 5*T.k := by
  let a := T.p A x
  have ha : T.q a = A := T.foot _ _
  have e : T.d x a ≤ T.d x y := T.best hy
  obtain ⟨u,eu,hu⟩ := T.cut a y _ (min_le_right (2*T.k+1) _)
  obtain ⟨z,hz,d⟩ := T.close (ha.trans hy.symm) _ hu
  have f : T.d x a ≤ T.d x z := T.best (hz.trans ha)
  have := T.tri x u z
  have hh := T.four a x y u
  rw [T.sym a x, T.sym y u] at hh
  change T.d x a + T.d a y ≤ _
  have := T.pos
  omega

theorem nearSide {A : I} {x y v} (hv : T.Bet x v (T.p A x))
    (hy : T.q y = A) (d : T.d v y ≤ 5*T.k) :
    T.d v (T.p A x) ≤ 5*T.k := by
  have e : T.d x (T.p A x) ≤ T.d x y := T.best hy
  have := T.tri x v y
  unfold Road.Bet at hv
  omega

theorem strip {A : I} {x y u} (hu : T.Bet (T.p A x) u (T.p A y))
    (ex : 10*T.k < T.d (T.p A x) u) (ey : 10*T.k < T.d u (T.p A y)) :
    ∃ v, T.Bet x v y ∧ T.d u v ≤ 4*T.k := by
  obtain ⟨z,hz,ez⟩ := T.close ((T.foot A x).trans (T.foot A y).symm) _ hu
  rw [T.foot] at hz
  obtain ⟨v,hv,ev⟩ := T.slim T.four hu x
  rcases hv with h|h
  · have := T.tri v u z
    have := T.sym v u
    have := T.nearSide (T.flip h) hz (by omega)
    have := T.tri u v (T.p A x)
    rw [T.sym] at ex
    omega
  obtain ⟨w,hw,ew⟩ := T.slim T.four h y
  have := T.tri u v w
  rcases hw with h|h
  · exact ⟨w,h,by omega⟩
  have := T.tri w u z
  have := T.sym w u
  have := T.nearSide h hz (by omega)
  have := T.tri u w (T.p A y)
  omega

theorem narrow (r : ℕ) : ∃ N, ∀ (A : I) (x y : G) (B : Set G),
    (∀ v, T.Bet x v y → ∃ b ∈ B, T.d v b ≤ r) →
    (∀ a a' b b', T.q a = A → T.q a' = A → b ∈ B → b' ∈ B →
      a⁻¹*b = a'⁻¹*b' → a = a') →
    T.d (T.p A x) (T.p A y) ≤ N := by
  classical
  let s := {a | T.d 1 a ≤ 5*T.k + r}
  let : Fintype s := (T.ball (5*T.k+r)).fintype
  let n := Fintype.card s
  let l := 11*T.k
  refine ⟨(n+2)*l, ?_⟩
  intro A x y B c e
  by_contra! d
  have pick (i : Fin (n+1)) : ∃ a b, T.q a = A ∧ b ∈ B ∧ T.len (a⁻¹*b) ≤ 5*T.k+r ∧
      T.d (T.p A x) a ≤ (i.val+1)*l+T.k ∧ (i.val+1)*l ≤ T.d (T.p A x) a + T.k := by
    have h := Nat.mul_le_mul_right l (show i.val+2 ≤ n+2 by omega)
    rw [show i.val+2 = i.val+1+1 by omega,Nat.succ_mul] at h
    obtain ⟨u,eu,hu⟩ := T.cut (T.p A x) (T.p A y) ((i.val+1)*l) (by omega)
    have low : 10*T.k < T.d (T.p A x) u := by
      rw [eu,Nat.succ_mul i.val]
      have := T.pos
      unfold l at *
      omega
    have high : 10*T.k < T.d u (T.p A y) := by
      have : l = 11*T.k := rfl
      omega
    obtain ⟨v,hv,ev⟩ := T.strip hu low high
    obtain ⟨a,ha,ea⟩ := T.close ((T.foot A x).trans (T.foot A y).symm) _ hu
    rw [T.foot] at ha
    obtain ⟨b,hb,eb⟩ := c _ hv
    have := T.tri u v b
    have := T.tri a u b
    have := T.tri (T.p A x) u a
    have := T.tri (T.p A x) a u
    have := T.sym a u
    exact ⟨a,b,ha,hb,by rw [← T.delta]; omega,by omega,by omega⟩
  choose a b ha hb ec hi lo using pick
  let col : Fin (n+1) → s := fun i => ⟨_,ec i⟩
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by rw [Fintype.card_fin]; exact Nat.lt_succ_self n)
  have eq := e _ _ _ _ (ha i) (ha j) (hb i) (hb j) (congrArg Subtype.val h)
  have lt (u v : Fin (n+1)) (h : u < v) (g : a u = a v) : False := by
    have hp := hi u
    rw [g] at hp
    have hq := lo v
    have f := Nat.mul_le_mul_right l (show u.val+1+1 ≤ v.val+1 by omega)
    rw [Nat.succ_mul (u.val+1)] at f
    have : l = 11*T.k := rfl
    have := T.pos
    omega
  rcases lt_or_gt_of_ne ne with f|f
  · exact lt i j f eq
  · exact lt j i f eq.symm

end Shadow

namespace Grid
variable {D : Grid G} {x : G} {k : ℕ}

theorem shadow (F : D.toRoad.Four k) {P : Subgroup G} {r} (c : D.Convex P r) :
    ∃ T : Shadow G (G ⧸ P), T.toGrid = D ∧ T.q = QuotientGroup.mk := by
  classical
  have pick (A : G ⧸ P) : ∃ a : G, (a : G ⧸ P) = A ∧ ∀ b : G, (b : G ⧸ P) = A → D.len a ≤ D.len b := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective A
    let t := fun n => ∃ a : G, (a : G ⧸ P) = x ∧ D.len a = n
    have ex : ∃ n, t n := ⟨_,x,rfl,rfl⟩
    obtain ⟨a,ha,ea⟩ := Nat.find_spec ex
    exact ⟨a,ha,fun b hb => ea.le.trans (Nat.find_min' ex ⟨b,hb,rfl⟩)⟩
  choose z hz least using pick
  let p := fun (A : G ⧸ P) (x : G) => x*z (x⁻¹ • A)
  refine ⟨⟨D,k+r+1,by omega,fun a b c d => (F a b c d).trans (by omega),QuotientGroup.mk,
    p,fun _ _ => rfl,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro g A x
    simp [p,mul_smul,mul_assoc]
  · intro A x
    change x • (↑(z (x⁻¹ • A)) : G ⧸ P) = A
    rw [hz,smul_inv_smul]
  · intro A x y e
    subst A
    rw [D.delta,D.delta]
    unfold p
    rw [inv_mul_cancel_left]
    exact least _ _ rfl
  · intro a b he u hu
    obtain ⟨v,hv,d⟩ := c _ _ (QuotientGroup.eq.mp he) u hu
    exact ⟨v,(QuotientGroup.eq.mpr hv).symm,by omega⟩

theorem isolatedAxes (F : D.toRoad.Four k) (s : Strict G) (ie : Isolated x) :
    ∃ L : Axes G (G ⧸ Subgroup.zpowers x), L.toGrid = D ∧ L.q = QuotientGroup.mk ∧
      ∀ y : G, (∀ g : G, g*y*g⁻¹ ∉ Subgroup.zpowers x) → ¬ IsOfFinOrder y →
        ∃ n, ∀ A, ∀ a ∈ Subgroup.zpowers y, ∀ b ∈ Subgroup.zpowers y, L.ang A a b ≤ n := by
  let P := Subgroup.zpowers x
  obtain ⟨r,cr⟩ := (linear F s ie.1).convex F
  obtain ⟨T,eT,eq⟩ := shadow F cr
  have rel (a b : G) : T.q a = T.q b ↔ a⁻¹*b ∈ P := by rw [eq]; exact QuotientGroup.eq
  have fv {A u} (h : T.q u = A) : T.p A u = u := by
    have := T.best (x := u) h
    rw [T.self] at this
    exact (T.eq (Nat.eq_zero_of_le_zero this)).symm
  obtain ⟨N,nw⟩ := T.narrow T.k
  let l := 5*T.k+N
  have sep {A a b} (h : T.q a = T.q b) (ne : T.q a ≠ A) :
      T.d (T.p A a) (T.p A b) ≤ l := by
    refine le_trans (nw A a b {v | T.q v = T.q a} (T.close h) ?_) (by unfold l; omega)
    intro u v m n hu hv hm hn e
    change T.q m = T.q a at hm
    change T.q n = T.q a at hn
    have f : u⁻¹*v ∈ P := (rel _ _).mp (hu.trans hv.symm)
    by_contra d
    apply ne
    have mem : m⁻¹*n ∈ P := (rel _ _).mp (hm.trans hn.symm)
    have nn : m⁻¹*n ≠ 1 := by
      intro ee
      have em := inv_mul_eq_one.mp ee
      subst n
      exact d (inv_injective (mul_right_cancel e))
    have he : u⁻¹*m ∈ P := ie.2 _ mem nn _ (by
      have : (u⁻¹*m)*(m⁻¹*n)*(u⁻¹*m)⁻¹ = u⁻¹*v := by
        calc
          _ = u⁻¹*n*(u⁻¹*m)⁻¹ := by group
          _ = _ := by rw [e]; group
      rwa [this])
    exact hm.symm.trans (((rel _ _).mpr he).symm.trans hu)
  let L : Axes G (G ⧸ P) := ⟨T.toGrid,l,by have := T.pos; unfold l; omega,
    fun a b c d => (T.four a b c d).trans (by have := T.pos; unfold l; omega),
    T.q,T.p,T.qm,T.pm,T.foot,fv,fun h => (T.gate h).trans (by unfold l; omega),sep⟩
  refine ⟨L,eT,eq,?_⟩
  intro y miss inf
  obtain ⟨t,ct⟩ := (linear F s inf).convex F
  obtain ⟨n,hw⟩ := T.narrow t
  refine ⟨n,fun A a ha b hb => hw A a b (Subgroup.zpowers y) ?_ ?_⟩
  · intro v h
    have h0 : D.Bet a v b := by rw [← eT]; exact h
    obtain ⟨z,hz,d⟩ := ct a b ((Subgroup.zpowers y).mul_mem
      ((Subgroup.zpowers y).inv_mem ha) hb) v h0
    exact ⟨z,by simpa using (Subgroup.zpowers y).mul_mem ha hz,by rw [← eT] at d; exact d⟩
  · intro u v m n hu hv hm hn e
    have f := (rel _ _).mp (hu.trans hv.symm)
    by_contra ne
    have nz : u⁻¹*v ≠ 1 := fun h => ne (inv_mul_eq_one.mp h)
    have hmn := (Subgroup.zpowers y).mul_mem ((Subgroup.zpowers y).inv_mem hm) hn
    obtain ⟨i,hi⟩ := hmn
    dsimp only at hi
    let g := u⁻¹*m
    apply miss g
    apply ie.2 _ f nz
    have eg : g*(m⁻¹*n)*g⁻¹ = u⁻¹*v := by
      unfold g
      calc
        _ = u⁻¹*n*(u⁻¹*m)⁻¹ := by group
        _ = _ := by rw [e]; group
    have cc : Commute (g*y*g⁻¹) (u⁻¹*v) := by
      rw [← eg,← hi]
      exact ((Commute.refl y).zpow_right i).map (MulAut.conj g)
    rw [cc.eq,mul_inv_cancel_right]
    exact f

end Grid

namespace Axes
variable {L : Axes G I} {A : I} {x y g : G} {l : ℕ}

theorem slide (a : L.d x (g*x) = l) (b : L.d y (g*y) = l)
    (f : L.d (g*x) y + l ≤ L.d x y + 3*L.k) (h : 2*L.k < L.ang A x y) :
    L.d (L.p A y) (g*L.p A x) + min l (L.ang A x y) ≤ max l (L.ang A x y) + 11*L.k := by
  have e := L.far h
  unfold ht ang at *
  have u := L.four (g*x) y (g*y) (g*L.p A x)
  rw [L.left,L.left,L.left] at u
  have v := L.four x (L.p A y) y (g*L.p A x)
  have r := L.tri x (g*x) (g*L.p A x)
  rw [L.left] at r
  have := L.tri x (L.p A x) (L.p A y)
  have := L.tri y (L.p A y) (L.p A x)
  have := L.sym (L.p A y) y
  have := L.sym (L.p A y) (L.p A x)
  omega

theorem foot_disp (a : L.d x (g*x) = l) (b : L.d y (g*y) = l)
    (h : 2*L.k < L.ang A x y) : L.d (L.p A x) (g*L.p A x) ≤ l+4*L.k := by
  have e := L.far h
  unfold ht ang at *
  have := L.tri (L.p A x) (L.p A y) y
  rw [L.sym (L.p A y) y] at this
  exact (Grid.disp L.four x y (L.p A x) g l (3*L.k) a.le b.le (by omega)).trans (by omega)

theorem slide_bound (a : L.d x (g*x) = l) (b : L.d y (g*y) = l)
    (f : L.d (g*x) y + l ≤ L.d x y + 3*L.k) (h : 2*L.k < L.ang A x y)
    (hn : g • A ≠ A) (d : l ≤ L.ang A x y) : L.ang A x y ≤ l+40*L.k := by
  let p := L.p A x
  let q := L.p A y
  let t := g⁻¹*q
  let u := L.p A t
  have h' : 2*L.k < L.ang A y x := by rwa [L.rev]
  have inv (z) : L.d z (g⁻¹*z) = L.d z (g*z) := by rw [← L.left g _ (g⁻¹*z),mul_inv_cancel_left,L.sym]
  have dp : L.d p t + l ≤ L.d p q + 11*L.k := by
    have h₁ := slide ((inv y).trans b) ((inv x).trans a) (by
      rw [← L.left g (g⁻¹*y) x,mul_inv_cancel_left,L.sym y (g*x),L.sym y x]; exact f) h'
    rw [L.rev A y x,min_eq_left d,max_eq_right d] at h₁
    exact h₁
  have tq : L.d t q ≤ l+4*L.k := by
    unfold t
    rw [L.sym,inv]
    exact foot_disp b a h'
  have pu : L.d t u + L.d u p ≤ L.d t p + L.k := L.gate (L.foot A x)
  have qu : L.d t u + L.d u q ≤ L.d t q + L.k := L.gate (L.foot A y)
  have small : L.d t u ≤ 10*L.k := by
    rw [L.sym t p,L.sym u p] at pu
    have := L.tri p u q
    omega
  have h₁ : L.ang A p (g*p) ≤ l+7*L.k :=
    (L.squeeze A _ _).trans ((Nat.add_le_add_right (foot_disp a b h) _).trans (by omega))
  have h₂ : L.ang A (g*p) (g*u) ≤ L.k := by
    apply L.sep
    · rw [L.qm,L.qm,show L.q p = A from L.foot _ _,show L.q u = A from L.foot _ _]
    rw [L.qm,show L.q p = A from L.foot _ _]
    exact hn
  have h₃ : L.ang A q (g*u) ≤ 13*L.k := by
    have he : L.d q (g*u) = L.d t u := by unfold t; rw [← L.left g (g⁻¹*q) u,mul_inv_cancel_left]
    have := L.squeeze A q (g*u)
    omega
  have := L.add A p (g*p) (g*u)
  have := L.add A p (g*u) q
  rw [L.rev] at h₃
  change L.d p q ≤ _
  have eq : L.d p q = L.ang A p q := by
    unfold ang
    rw [L.fix (show L.q p = A from L.foot _ _), L.fix (show L.q q = A from L.foot _ _)]
  omega

theorem orbit_bound (hfast : L.Fast L.k g) (nh : ∀ A : I, g • A ≠ A)
    (n : ℕ) (A : I) (h : 2*L.k < L.ang A 1 (g^n)) :
    L.d (L.p A (g^n)) (g*L.p A 1) + L.ang A 1 (g^n) ≤ L.len g + 91*L.k := by
  cases n with
  | zero => simp [ang,L.self] at h
  | succ n =>
    have a : L.d 1 (g*1) = L.len g := by rw [mul_one]; rfl
    have b : L.d (g^(n+1)) (g*g^(n+1)) = L.len g := by
      rw [(Commute.self_pow g _).eq,L.delta,inv_mul_cancel_left]
    have f : L.d (g*1) (g^(n+1)) + L.len g ≤ L.d 1 (g^(n+1)) + 3*L.k := by
      rw [mul_one,L.delta g,pow_succ',inv_mul_cancel_left,← pow_succ']
      exact Grid.advance L.four hfast n
    have := slide a b f h
    by_cases d : L.len g ≤ L.ang A 1 (g^(n+1))
    · have := slide_bound a b f h (nh A) d
      omega
    omega

end Axes

namespace Axes
variable (L : Axes G I)

def rolls (v : G) (A : I) : Subgroup G where
  carrier := {r | ∃ j : ℤ, ∀ a, L.q a = A → r*a = a*v^j}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,fun a h => by rw [zpow_add,mul_assoc,hj a h,← mul_assoc,hi a h,mul_assoc]⟩
  inv_mem' := by
    rintro x ⟨j,hj⟩
    refine ⟨-j,fun a h => ?_⟩
    rw [zpow_neg,inv_mul_eq_iff_eq_mul,← mul_assoc,hj a h,mul_inv_cancel_right]

variable {L} {e : G}

structure Track (L : Axes G I) (e : G) : Prop where
  rel : ∀ a b, L.q a = L.q b ↔ a⁻¹*b ∈ Subgroup.zpowers e
  iso : Grid.Isolated e

namespace Track
variable (T : Track L e)
include T

theorem holds {A : I} {g : G} {n : ℕ} (hr : g ∈ L.rolls (e^n) A) : g • A = A := by
  obtain ⟨j,h⟩ := hr
  let a := L.p A 1
  have ha : L.q a = A := L.foot _ _
  have eq : L.q (g*a) = L.q a := by
    rw [h _ ha,eq_comm,T.rel,inv_mul_cancel_left]
    exact Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers _ _) _
  rwa [L.qm,ha] at eq

theorem action (A : I) (a : G) (ha : L.q a = A) (g : G) :
    g • A = A ↔ a⁻¹*g*a ∈ Subgroup.zpowers e := by
  rw [mul_assoc,← T.rel,L.qm,ha,eq_comm]

theorem roll (n : ℕ) (a : G) (j : ℤ) :
    a*(e^n)^j*a⁻¹ ∈ L.rolls (e^n) (L.q a) := by
  refine ⟨j,fun b hb => ?_⟩
  have h : Commute ((e^n)^j) (a⁻¹*b) := by
    obtain ⟨i,hi⟩ := (T.rel _ _).mp hb.symm
    dsimp only at hi
    rw [← hi]
    exact (((Commute.refl e).pow_left n).zpow_left j).zpow_right i
  rw [mul_assoc,mul_assoc,h.eq]
  group

theorem inf {g} (hg : g ∈ Subgroup.zpowers e) (ne : g ≠ 1) : ¬IsOfFinOrder g := by
  obtain ⟨i,rfl⟩ := hg
  intro h
  obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr T.iso.1
  have hi : i*(n : ℤ) = 0 := inj (by change e^(i*(n : ℤ)) = e^(0 : ℤ); rw [zpow_mul,zpow_natCast,zpow_zero]; exact he)
  have := (mul_eq_zero.mp hi).resolve_right (by omega)
  exact ne (by simp [this])

theorem drift {A : I} {g : G} (h : g • A = A) (ne : g ≠ 1) (x : G) (b : ℕ) :
    ∃ n : ℕ, b < L.ang A x (g^n*x) := by
  let a := L.p A x
  have ha : L.q a = A := L.foot _ _
  have f := (T.action A a ha g).mp h
  have e : a⁻¹*g*a ≠ 1 := by intro d; exact ne (by simpa [mul_assoc] using congrArg (fun z => a*z*a⁻¹) d)
  obtain ⟨n,d⟩ := L.unbounded (T.inf f e) b
  have hh : g^n • A = A := by
    clear d
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,h,ih]
  refine ⟨n,?_⟩
  unfold ang
  rw [show L.p A (g^n*x) = g^n*a from by simpa [hh] using L.pm (g^n) A x,L.delta]
  rwa [show (a⁻¹*g*a)^n = a⁻¹*(g^n*a) by
    rw [show a⁻¹*g*a = a⁻¹*g*(a⁻¹)⁻¹ by rw [inv_inv],conj_pow,inv_inv,mul_assoc]] at d

theorem unique {a b g : G} (h : g • L.q a = L.q a) (e' : g • L.q b = L.q b) (ne : g ≠ 1) :
    L.q a = L.q b := by
  have ha := (T.action _ _ rfl g).mp h
  have hb := (T.action _ _ rfl g).mp e'
  rw [T.rel]
  apply T.iso.2 _ hb
  · intro f
    exact ne (by simpa [mul_assoc] using congrArg (fun z => b*z*b⁻¹) f)
  · convert ha using 1
    group

end Track

def High (L : Axes G I) (e : G) (n M : ℕ) : Prop :=
  1000*L.k ≤ M ∧
  (∀ A r, r ∈ L.rolls (e^n) A → r ≠ 1 → ∀ x, M + 500*L.k < L.ang A x (r*x)) ∧
  ∀ a b, L.q a = L.q b → M < L.d a b → ∃ r ∈ L.rolls (e^n) (L.q a),
    L.d a (r*b) + 91*L.k < L.d a b

theorem Track.high (T : L.Track e) (lin : L.Linear e) (bound : ℕ) :
    ∃ m M : ℕ, bound ≤ M ∧ L.High e (3^m) M := by
  obtain ⟨c,hc⟩ := lin
  let t := bound+1000*L.k+c+1
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 10*t < L.len (e^(3^m : ℕ)) := by
    by_contra! h
    obtain ⟨i,j,hij,he⟩ := (L.ball (10*t)).exists_lt_map_eq_of_forall_mem
      (f := fun m : ℕ => e^(3^m : ℕ)) h
    exact (ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) hij))
      (injective_pow_iff_not_isOfFinOrder.mpr T.iso.1 he)
  let n : ℕ := 3^m
  let M := L.len (e^n) - 2*t
  change 10*t < L.len (e^n) at hm
  have ht : t = bound+1000*L.k+c+1 := rfl
  have hm' : M + 2*t = L.len (e^n) := Nat.sub_add_cancel (by omega)
  refine ⟨m,M,by omega,by omega,?_,?_⟩
  · intro A r hr er x
    obtain ⟨j,hj⟩ := hr
    have jn : j ≠ 0 := by
      rintro h
      specialize hj (L.p A x) (L.foot _ _)
      rw [h,zpow_zero,mul_one] at hj
      exact er (mul_right_cancel (hj.trans (one_mul _).symm))
    have h := L.pm r A x
    rw [T.holds (n := n) (A := A) (g := r) ⟨j,hj⟩,hj _ (L.foot _ _)] at h
    unfold ang
    rw [h,L.delta,inv_mul_cancel_left,L.len_zpow,← pow_mul]
    have hle : n ≤ n*j.natAbs := Nat.le_mul_of_pos_right _ (by omega)
    have aux := hc n (n*j.natAbs-n)
    rw [Nat.add_sub_of_le hle] at aux
    change M + 500*L.k < L.len (e^(n*j.natAbs))
    omega
  · intro a b hab d
    obtain ⟨j,hj⟩ := (T.rel a b).mp hab
    dsimp only at hj
    rw [L.delta,← hj,L.len_zpow] at d
    let i : ℤ := if 0 ≤ j then -1 else 1
    refine ⟨_,T.roll n a i,?_⟩
    have eq : a⁻¹*(a*(e^n)^i*a⁻¹*b) = e^((n : ℤ)*i+j) := by
      rw [zpow_add,zpow_mul,zpow_natCast,hj]; group
    rw [L.delta,eq,L.len_zpow,L.delta a b,← hj,L.len_zpow]
    by_cases he : j.natAbs ≤ n
    · have f : ((n : ℤ)*i+j).natAbs = n-j.natAbs := by
        unfold i; split <;> simp only [mul_neg_one,mul_one] <;> omega
      rw [f]
      have := hc j.natAbs (n-j.natAbs)
      rw [Nat.add_sub_of_le he] at this
      omega
    · have f : ((n : ℤ)*i+j).natAbs = j.natAbs-n := by
        unfold i; split <;> simp only [mul_neg_one,mul_one] <;> omega
      rw [f]
      have := hc n (j.natAbs-n)
      rw [Nat.add_sub_of_le (by omega : n ≤ j.natAbs)] at this
      omega

def Track.spin (T : L.Track e) {n M : ℕ} (h : L.High e n M) : Spins G I where
  toAxes := L
  R := L.rolls (e^n)
  M := M
  big := h.1
  conj := by
    rintro A r ⟨j,hj⟩ g
    refine ⟨j,fun a ha => ?_⟩
    have e := hj (g⁻¹*a) (by rw [L.qm,ha,inv_smul_smul])
    rw [mul_assoc,mul_assoc,e]; group
  holds := T.holds
  long := fun hr => h.2.1 _ _ hr
  drift := T.drift

end Axes

def Tiny (x : G) : Prop :=
  ∃ a : G, ∃ n : ℕ, a ^ 3 ^ n = 1 ∧ ∀ y : G, Commute y x → y ∈ Subgroup.zpowers a

def Kind (G : Type) [Group G] : Prop :=
  ∀ x : G, IsOfFinOrder x → x ≠ 1 → Tiny x

def Covers (f : G →* Y) (x : G) : Prop :=
  ∀ y : Y, Commute y (f x) → ∃ z, Commute z x ∧ f z = y

theorem finZ {a : G} (h : IsOfFinOrder a) : (Subgroup.zpowers a : Set G).Finite := by
  rw [← h.powers_eq_zpowers]
  exact h.finite_powers

namespace Tiny
variable {x : G}

theorem power (h : Tiny x) : ∃ n : ℕ, x ^ 3 ^ n = 1 := by
  obtain ⟨a,n,e,t⟩ := h
  obtain ⟨i,rfl⟩ := t x (Commute.refl _)
  exact ⟨n,by simpa [← zpow_natCast,← zpow_mul,mul_comm i] using
    (show (a^(3^n : ℕ))^i = 1 by rw [e,one_zpow])⟩

theorem finite (h : Tiny x) : {g | Commute g x}.Finite := by
  obtain ⟨a,n,e,t⟩ := h
  exact (finZ (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,e⟩)).subset (fun y => t y)

theorem commute (h : Tiny x) {u v} (a : Commute u x) (b : Commute v x) : Commute u v := by
  obtain ⟨w,_,_,t⟩ := h
  exact setLike_mul_comm (t _ a) (t _ b)

theorem map (h : Tiny x) (c : Covers f x) : Tiny (f x) := by
  obtain ⟨a,n,e,t⟩ := h
  refine ⟨f a,n,by rw [← map_pow,e,map_one],fun y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := c y hy
  obtain ⟨i,rfl⟩ := t z hz
  exact ⟨i,(map_zpow f a i).symm⟩

theorem conj (h : Tiny x) (a : G) : Tiny (a*x*a⁻¹) := by
  apply h.map (f := (MulAut.conj a).toMonoidHom)
  intro y hy
  refine ⟨(MulAut.conj a).symm y,?_,(MulAut.conj a).apply_symm_apply _⟩
  simpa [mul_assoc] using hy.map (MulAut.conj a).symm

end Tiny

theorem Kind.strict (h : Kind G) : Strict G :=
  fun x ht ne => ⟨(h x ht ne).power,(h x ht ne).finite⟩

theorem finiteBound {s : Set X} (hs : s.Finite) (J : X → ℕ → Prop)
    (h : ∀ x ∈ s, ∃ n, J x n) : ∃ N, ∀ x ∈ s, ∃ n ≤ N, J x n := by
  classical
  let : Fintype s := hs.fintype
  choose m hm using fun i : s => h i i.property
  exact ⟨Finset.univ.sup m,fun x hx => ⟨m ⟨x,hx⟩,Finset.le_sup (f := m)
    (Finset.mem_univ _),hm ⟨x,hx⟩⟩⟩

namespace Axes
variable {L : Axes G I} {e : G}

def FreeAt (_L : Axes G I) (x : G) : Prop := ∀ A : I, x • A ≠ A

def CloseOrbit (L : Axes G I) (x : G) (n : ℕ) : Prop :=
  ∀ A, ∀ a ∈ Subgroup.zpowers x, ∀ b ∈ Subgroup.zpowers x, L.ang A a b ≤ n

theorem Track.miss (T : L.Track e) {x : G} (h : L.FreeAt x) (g : G) :
    g*x*g⁻¹ ∉ Subgroup.zpowers e := by
  intro hg
  apply h (L.q g⁻¹)
  apply (T.action _ _ rfl x).mpr
  rwa [inv_inv]

theorem shortOrbits (T : L.Track e) (h : ∀ y : G, (∀ g : G, g*y*g⁻¹ ∉ Subgroup.zpowers e) →
    ¬ IsOfFinOrder y → ∃ n, L.CloseOrbit y n) :
    ∃ M, ∀ x, L.len x ≤ 10*L.k → L.FreeAt x → L.CloseOrbit x M := by
  have hs := (L.ball (10*L.k)).inter_of_left {x | L.FreeAt x}
  have hx (x) (a : x ∈ {x | L.d 1 x ≤ 10*L.k} ∩ {x | L.FreeAt x}) : ∃ n, L.CloseOrbit x n := by
    by_cases hf : IsOfFinOrder x
    · obtain ⟨m,hm⟩ := finiteBound (finZ hf) (fun y n => L.len y = n) (fun _ _ => ⟨_,rfl⟩)
      refine ⟨2*m+3*L.k,fun A a ha b hb => ?_⟩
      obtain ⟨_,da,ra⟩ := hm a ha
      obtain ⟨_,db,rb⟩ := hm b hb
      have := L.tri a 1 b
      rw [L.sym a 1] at this
      unfold Grid.len at ra rb
      have := L.squeeze A a b
      omega
    exact h _ (T.miss a.2) hf
  obtain ⟨m,hm⟩ := finiteBound hs L.CloseOrbit hx
  refine ⟨m,fun x hl ha => ?_⟩
  obtain ⟨n,hn,t⟩ := hm x ⟨hl,ha⟩
  exact fun A a h b e => (t A a h b e).trans hn

end Axes

namespace Spins
variable {S : Spins G I}

def Ready (S : Spins G I) : Prop :=
  (∀ x, S.len x ≤ 10*S.k → S.FreeAt x → S.CloseOrbit x S.M) ∧
  ∀ a b, S.q a = S.q b → S.M < S.d a b → ∃ r ∈ S.R (S.q a),
    S.d a (r*b) + 91*S.k < S.d a b

theorem plain (S : Spins G I) {W : Set G} (hw : (1 : G) ∈ W)
    (h : ∀ A, ∀ a ∈ W, ∀ b ∈ W, S.ang A a b ≤ S.M) : S.Patch W ⊥ := by
  refine ⟨hw,?_,?_⟩
  · intro g x hg hx
    rw [Subgroup.mem_bot.mp hg,one_mul]; exact hx
  rintro A ⟨a,ha,b,hb,d⟩
  have := h A a ha b hb
  omega

theorem short_inj (hf : f.ker = S.kernel) (g : G) (h : S.len g + 3*S.k ≤ S.M)
    (e : f g = 1) : g = 1 := by
  have p : S.Patch {1,g} ⊥ := by
    refine S.plain (by simp) (fun A a ha b hb => ?_)
    have := S.squeeze A 1 g
    have := S.rev A g 1
    unfold Grid.len at h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | omega | simp [Axes.ang,S.self]
  exact p.avoid (by rw [← hf]; exact e) (by simp)

theorem injectiveOn (hf : f.ker = S.kernel) {x : G} (c : S.CloseOrbit x S.M) :
    Set.InjOn f (Subgroup.zpowers x) := by
  have p := S.plain (W := Subgroup.zpowers x) (Subgroup.one_mem _) c
  intro a ha b hb e
  apply mul_inv_eq_one.mp
  exact p.avoid (g := a*b⁻¹) (by rw [← hf,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel])
    ((Subgroup.zpowers x).mul_mem ha ((Subgroup.zpowers x).inv_mem hb))

theorem old_lift (hf : f.ker = S.kernel) (sf : Function.Surjective f)
    {x : G} (c : S.CloseOrbit x S.M) (ht : IsOfFinOrder x) : Covers f x := by
  let H := Subgroup.zpowers x
  have p : S.Patch (H : Set G) H := by
    refine ⟨H.one_mem,fun {_ _} hh hx => H.mul_mem hh hx,?_⟩
    rintro A ⟨a,ha,b,hb,d⟩
    have := c A _ ha _ hb
    omega
  intro y h
  obtain ⟨g,rfl⟩ := sf y
  have hx : x ∈ H := Subgroup.mem_zpowers x
  have eu : f (g*x*g⁻¹) = f x := by rw [map_mul,map_mul,map_inv,h.eq,mul_inv_cancel_right]
  have fi : IsOfFinOrder (g*x*g⁻¹) := by
    obtain ⟨n,hn,en⟩ := ht.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [conj_pow,en]; group⟩
  obtain ⟨u,⟨v,hv,ev⟩,e⟩ := p.old hf ⟨x,hx,eu⟩ fi
  have cm : Commute v x := setLike_mul_comm hv hx
  have ex : u*(g*x*g⁻¹)*u⁻¹ = x := by
    apply injectiveOn hf c e hx
    rw [map_mul,map_mul,eu,map_inv,ev,(cm.map f).eq,mul_inv_cancel_right]
  have hu : Commute (u*g) x := by
    apply mul_inv_eq_iff_eq_mul.mp
    simpa [mul_assoc] using ex
  exact ⟨v⁻¹*(u*g),cm.inv_left.mul_left hu,by rw [map_mul,map_mul,map_inv,ev,inv_mul_cancel_left]⟩

theorem small_fix (d : S.Ready) (hf : f.ker = S.kernel) (sf : Function.Surjective f)
    {x : G} (ht : IsOfFinOrder x) (ne : x ≠ 1) :
    f x ≠ 1 ∧ Covers f x := by
  classical
  let t := fun n => ∃ a, S.len (a*x*a⁻¹) = n
  have ex : ∃ n, t n := ⟨_,1,rfl⟩
  obtain ⟨a,ea⟩ := Nat.find_spec ex
  let y := a*x*a⁻¹
  have ny : y ≠ 1 := by
    intro h
    apply ne
    simpa [y,mul_assoc] using congrArg (fun z => a⁻¹*z*a) h
  have ty : IsOfFinOrder y := by
    obtain ⟨n,hn,en⟩ := ht.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by unfold y; rw [conj_pow,en]; group⟩
  have fy : S.FreeAt y := by
    intro A he
    obtain ⟨n,hn,en⟩ := ty.exists_pow_eq_one
    obtain ⟨i,hi⟩ := S.drift he ny 1 (Finset.univ.sup fun j : Fin n => S.ang A 1 (y^j.val*1))
    have hl := Finset.le_sup (f := fun j : Fin n => S.ang A 1 (y^j.val*1))
      (Finset.mem_univ (⟨i%n,Nat.mod_lt _ hn⟩ : Fin n))
    change S.ang A 1 (y^(i%n)*1) ≤ _ at hl
    rw [← pow_eq_pow_mod i en] at hl
    exact (not_lt_of_ge hl) hi
  have ly : S.len y ≤ 10*S.k := by
    by_contra! h
    apply (Grid.minimal_fast S.four S.pos h ?_).inf S.four ty
    intro u
    rw [S.delta]
    exact ea.le.trans (Nat.find_min' ex ⟨u⁻¹*a,by unfold y; simp [mul_assoc]⟩)
  have c := d.1 y ly fy
  have hy : f y = f a*f x*(f a)⁻¹ := by simp [y]
  constructor
  · intro he
    apply ny
    apply injectiveOn hf c (Subgroup.mem_zpowers _) (Subgroup.one_mem _)
    rw [hy,he,map_one]; group
  intro z hz
  have e : Commute ((MulAut.conj (f a)) z) (f y) := by
    rw [hy]
    exact hz.map (MulAut.conj (f a))
  obtain ⟨w,hw,ew⟩ := old_lift hf sf c ty _ e
  refine ⟨a⁻¹*w*a,?_,?_⟩
  · simpa [MulAut.conj_apply,y,mul_assoc] using hw.map (MulAut.conj a⁻¹)
  · simp [ew,MulAut.conj_apply,mul_assoc]

theorem fresh_tiny (hf : f.ker = S.kernel) (sf : Function.Surjective f)
    {e : G} (T : S.toAxes.Track e) {m : ℕ} (he : f e ^ 3 ^ m = 1)
    {x : G} (hx : x ∈ Subgroup.zpowers e) (nx : f x ≠ 1) : Tiny (f x) := by
  let P := Subgroup.zpowers e
  let A := S.q 1
  have rel (a) : S.q a = A ↔ a ∈ P := by
    unfold A P
    rw [eq_comm,T.rel,inv_one,one_mul]
  have fix (a : G) : a • A = A ↔ a ∈ P := by
    simpa [A] using T.action (S.q 1) 1 rfl a
  have p : S.Patch (P : Set G) P := by
    refine ⟨P.one_mem,fun {_ _} a b => P.mul_mem a b,?_⟩
    intro B d
    by_cases h : B = A
    · subst B; exact fun _ hr => (fix _).mp (S.holds hr)
    obtain ⟨a,ha,b,hb,u⟩ := d
    have hl : S.ang B a b ≤ S.k := S.sep (((rel a).mpr ha).trans ((rel b).mpr hb).symm)
      (by rw [(rel a).mpr ha]; exact Ne.symm h)
    omega
  have ax : ∀ a ∈ P, ∀ B, a • B = B → a ≠ 1 → B = A := by
    intro a ha B h n
    rw [← S.foot B 1] at h ⊢
    exact T.unique h ((fix a).mpr ha) n
  refine ⟨f e,m,he,fun y hy => ?_⟩
  obtain ⟨g,rfl⟩ := sf y
  have u : f (g*x*g⁻¹) = f x := by rw [map_mul,map_mul,map_inv,hy.eq,mul_inv_cancel_right]
  have h : (g*x*g⁻¹) • (g • A) = g • A := by
    rw [mul_smul,inv_smul_smul,mul_smul,(fix x).mpr hx]
  have n : g*x*g⁻¹ ∉ S.R (g • A) := by
    intro r
    exact nx (u.symm.trans (show f (g*x*g⁻¹) = 1 by rw [← MonoidHom.mem_ker,hf]; exact rot r))
  obtain ⟨t,⟨a,ha,ea⟩,et⟩ := p.fresh hf ax ⟨x,hx,u⟩ h n
  rw [← mul_smul] at et
  obtain ⟨i,hi⟩ := P.mul_mem (P.inv_mem ha) ((fix _).mp et)
  dsimp only at hi
  exact ⟨i,by dsimp only; rw [← map_zpow,hi,map_mul,map_inv,map_mul,ea,inv_mul_cancel_left]⟩

theorem cyclic_bound (d : S.Ready) (hf : f.ker = S.kernel) {x : G}
    (free : S.FreeAt x) (minimal : ∀ a r, f r = 1 → S.len x ≤ S.d a (r*x*a)) :
    S.CloseOrbit x S.M := by
  by_cases h : S.len x ≤ 10*S.k
  · exact d.1 x h free
  have fast := Grid.minimal_fast S.four S.pos (lt_of_not_ge h)
    (fun u => by simpa using minimal u 1 (map_one f))
  have aux (n : ℕ) (A : I) : S.ang A 1 (x^n) ≤ S.M := by
    by_contra! e
    have := S.big
    have u := Axes.orbit_bound fast free n A (by omega)
    let a := S.p A 1
    let b := S.p A (x^n)
    obtain ⟨r,hr,er⟩ := d.2 a b (by unfold a b; rw [S.foot,S.foot]) e
    have h' := minimal a r (by rw [← MonoidHom.mem_ker,hf]; exact rot hr)
    rw [mul_assoc] at h'
    have hd := S.tri a (r*b) (r*(x*a))
    rw [S.left] at hd
    change S.d b (x*a) + S.d a b ≤ _ at u
    omega
  have pair (i j : ℤ) (hij : i ≤ j) (A : I) : S.ang A (x^i) (x^j) ≤ S.M := by
    have e := S.move (x^i) ((x^i)⁻¹ • A) 1 (x^(j-i).toNat)
    have u := e.le.trans (aux _ _)
    rw [smul_inv_smul,mul_one,← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_add,
      show i+(j-i) = j by omega] at u
    exact u
  rintro A _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rcases le_total i j with h|h
  · exact pair _ _ h A
  · rw [S.rev]; exact pair _ _ h A

theorem kindImage (d : S.Ready) (hf : f.ker = S.kernel) (sf : Function.Surjective f)
    (sg : Kind G) {e : G} (T : S.toAxes.Track e) {m : ℕ} (he : f e ^ 3 ^ m = 1) :
    Kind Y := by
  classical
  intro y ht ny
  let prop := fun n => ∃ x a : G, S.len x = n ∧ f (a*x*a⁻¹) = y
  have ex : ∃ n, prop n := by
    obtain ⟨u,hu⟩ := sf y
    exact ⟨_,u,1,rfl,by simpa⟩
  obtain ⟨x,a,ex',ey⟩ := Nat.find_spec ex
  have ne : f x ≠ 1 := by intro h; exact ny (by rw [← ey,map_mul,map_mul,map_inv,h]; group)
  have goal : Tiny (f x) → Tiny y := fun h => by
    rw [← ey,map_mul,map_mul,map_inv]
    exact h.conj _
  apply goal
  by_cases h : S.FreeAt x
  · have mn (b r) (hr : f r = 1) : S.len x ≤ S.d b (r*x*b) := by
      rw [S.delta]
      refine ex'.le.trans (Nat.find_min' ex ⟨_,a*b,rfl,?_⟩)
      rw [← ey]
      simp only [map_mul,map_inv,hr]
      group
    have c := cyclic_bound d hf h mn
    have ftx : IsOfFinOrder (f x) := by
      rw [← ey,map_mul,map_mul,map_inv] at ht
      obtain ⟨n,hn,en⟩ := ht.exists_pow_eq_one
      rw [conj_pow] at en
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
        simpa [mul_assoc] using congrArg (fun z => (f a)⁻¹*z*f a) en⟩
    obtain ⟨n,hn,en⟩ := ftx.exists_pow_eq_one
    have tx : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n,hn,injectiveOn hf c (Subgroup.npow_mem_zpowers _ _) (Subgroup.one_mem _)
        (by rw [map_pow,en,map_one])⟩
    exact (sg x tx (fun e => ne (by rw [e,map_one]))).map (old_lift hf sf c tx)
  unfold Axes.FreeAt at h
  push Not at h
  obtain ⟨A,ha⟩ := h
  let u := S.p A 1
  have mem := (T.action A u (S.foot _ _) x).mp ha
  have nu : f (u⁻¹*x*u) ≠ 1 := by
    intro h
    rw [map_mul,map_mul,map_inv] at h
    exact ne (by simpa [mul_assoc] using congrArg (fun z => f u*z*(f u)⁻¹) h)
  simpa [mul_assoc] using (fresh_tiny hf sf T he mem nu).conj (f u)

theorem gridImage (sf : Function.Surjective f) (hf : f.ker = S.kernel)
    {e : G} (T : S.toAxes.Track e) {m : ℕ} (he : f e ^ 3 ^ m = 1)
    {E : Road G} (el : S.Electric E) {t : ℕ}
    (turn : ∀ {x y : G} {A : I}, t < S.ang A x y →
      ∀ g : G, g • A = A → E.d x (g*y) ≤ E.d x y)
    (ht : 2*(1000*S.k + 4*t) ≤ S.M) : ∃ D : Grid Y, ∃ k, D.Four k := by
  let l := 1000*S.k + 4*t
  have h : 2*l ≤ S.M := ht
  let S' : Spins G I := { S with
    M := l
    big := by unfold l; omega
    long := fun hr ne x => lt_of_le_of_lt (Nat.add_le_add_right (by omega : l ≤ S.M) _) (S.long hr ne x) }
  obtain ⟨Q,im⟩ := roadImage E el.left sf
  have hlong : ∀ A r, r ∈ S'.R A → r ≠ 1 → 2*S'.M + 500*S'.k < S'.ang A 1 (r*1) := by
    intro A r hr er
    exact lt_of_le_of_lt (Nat.add_le_add_right h _) (S.long hr er 1)
  obtain ⟨K,hK⟩ := fourImage (S := S') el im hf hlong
    (fun {x y A} d => turn (by change l < 4*S.ang A x y at d; unfold l at d; omega))
  have fin : {x | Q.d 1 x ≤ 1}.Finite := by
    have hh := finZ (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,he⟩)
    apply (((S.ball 1).image f).union hh).subset
    intro x hx
    obtain ⟨a,rfl,ea⟩ := im.hit 1 x
    rw [map_one] at ea
    rcases (el.unit 1 a).mp (ea.le.trans hx) with d|d
    · exact Or.inl ⟨a,d,rfl⟩
    · rw [T.rel,inv_one,one_mul] at d
      obtain ⟨i,rfl⟩ := d
      exact Or.inr ⟨i,(map_zpow f e i).symm⟩
  exact ⟨⟨Q,im.left,Q.balls im.left fin⟩,K,hK⟩

end Spins

def Fit (G : Type) [Group G] := Kind G ∧ ∃ D : Grid G, ∃ k, D.Four k

def Retains (f : G →* Y) : Prop :=
  ∀ g, IsOfFinOrder g → g ≠ 1 → f g ≠ 1 ∧ Covers f g

def Ppower (x : G) := ∃ n : ℕ, x ^ 3 ^ n = 1

theorem Ppower.map {x : G} (h : Ppower x) (f : G →* Y) : Ppower (f x) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,by rw [← map_pow,e,map_one]⟩

theorem Ppower.fin {x : G} (h : Ppower x) : IsOfFinOrder x := by
  obtain ⟨n,e⟩ := h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,e⟩

theorem filling (h : Fit G) (x a b : G) (na : a ≠ 1) (nb : b ≠ 1) :
    ∃ (Y : Type) (_ : Group Y) (f : G →* Y), Function.Surjective f ∧
      Fit Y ∧ Retains f ∧ Ppower (f x) ∧ f a ≠ 1 ∧ f b ≠ 1 := by
  by_cases hx : IsOfFinOrder x
  · have p : Ppower x := by
      by_cases e : x = 1
      · exact ⟨0,by simp [e]⟩
      exact (h.1 x hx e).power
    exact ⟨G,inferInstance,MonoidHom.id G,Function.surjective_id,h,
      fun g _ n => ⟨n,fun y e => ⟨y,e,rfl⟩⟩,p,na,nb⟩
  obtain ⟨sg,D,k,F⟩ := h
  obtain ⟨e,ie,ex⟩ := Grid.isolate F sg.strict hx
  obtain ⟨L,hD,hq,orbits⟩ := Grid.isolatedAxes F sg.strict ie
  have T : L.Track e := ⟨fun a b => by rw [hq]; exact QuotientGroup.eq,ie⟩
  obtain ⟨r,hr⟩ := Axes.shortOrbits T orbits
  obtain ⟨E,el⟩ := L.electrify
  obtain ⟨t,turn⟩ := el.turn
  have le : L.Linear e := by rw [hD]; exact Grid.linear F sg.strict ie.1
  obtain ⟨m,M,hM,hi⟩ := T.high le
    (2*(1000*L.k+4*t)+r+L.len a+L.len b+3*L.k)
  let S := T.spin hi
  have d : S.Ready := by
    refine ⟨?_,hi.2.2⟩
    intro y l f A u hu v hv
    exact (hr y l f A u hu v hv).trans (by change r ≤ M; omega)
  let f := QuotientGroup.mk' S.kernel
  have hf : f.ker = S.kernel := QuotientGroup.ker_mk' _
  have sf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have he : f e ^ 3 ^ m = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,hf]
    apply Spins.rot (A := L.q 1)
    change e ^ 3 ^ m ∈ L.rolls (e^(3^m : ℕ)) (L.q 1)
    simpa using T.roll (3^m) 1 1
  have grid := Spins.gridImage sf hf T he el turn (by change 2*(1000*L.k + 4*t) ≤ M; omega)
  refine ⟨G ⧸ S.kernel,inferInstance,f,sf,⟨Spins.kindImage d hf sf sg T he,grid⟩,
    fun g => Spins.small_fix d hf sf,?_,?_,?_⟩
  · obtain ⟨i,rfl⟩ := ex
    refine ⟨m,?_⟩
    change f (e^i) ^ 3 ^ m = 1
    rw [map_zpow,← zpow_natCast,← zpow_mul,mul_comm i,zpow_mul,zpow_natCast,he,one_zpow]
  · exact fun z => na (Spins.short_inj hf a (by change L.len a + 3*L.k ≤ M; omega) z)
  · exact fun z => nb (Spins.short_inj hf b (by change L.len b + 3*L.k ≤ M; omega) z)

namespace Tree
open FreeGroup
abbrev F := FreeGroup Bool
abbrev Letter := Bool × Bool

theorem between (x y : F) : FreeGroup.norm (x⁻¹*y) ≤ FreeGroup.norm x + FreeGroup.norm y := by
  simpa using norm_mul_le x⁻¹ y

theorem full {x y : F} {a b : Letter} {u v : List Letter}
    (hx : x.toWord = a::u) (hy : y.toWord = b::v) (h : a ≠ b) :
    FreeGroup.norm (x⁻¹*y) = FreeGroup.norm x + FreeGroup.norm y := by
  have ix := isReduced_toWord (x := x⁻¹)
  have iy := isReduced_toWord (x := y)
  rw [toWord_inv,hx,invRev_cons] at ix
  rw [hy] at iy
  have hh : IsReduced (invRev (a::u) ++ b::v) := by
    rw [invRev_cons,List.append_assoc]
    change List.IsChain (fun c d : Letter => c.1 = d.1 → c.2 = d.2)
      (invRev u ++ (a.1,!a.2)::b::v)
    rw [List.isChain_append_cons_cons]
    refine ⟨ix,?_,iy⟩
    rcases a with ⟨i,j⟩
    rcases b with ⟨p,q⟩
    intro e
    have ne : j ≠ q := fun t => h (Prod.ext e t)
    cases j <;> cases q <;> simp_all
  simp only [FreeGroup.norm,toWord_mul,toWord_inv,hx,hy,hh.reduce_eq,List.length_append,invRev_length]

theorem headStep {x : F} {a : Letter} {u} (e : x.toWord = a::u) :
    x = mk [a] * mk u ∧ (mk u).toWord = u ∧ FreeGroup.norm x = FreeGroup.norm (mk u)+1 := by
  have h := isReduced_toWord (x := x)
  rw [e] at h
  have h' : IsReduced u := by
    cases u with
    | nil => exact IsReduced.nil
    | cons => exact (isReduced_cons_cons.mp h).2
  have eu : (mk u).toWord = u := by rw [toWord_mk,h'.reduce_eq]
  exact ⟨by rw [mul_mk,List.singleton_append,← e,mk_toWord],eu,by simp [FreeGroup.norm,e,eu]⟩

theorem sameHead (x y : F) (b : Letter) (v : List Letter) (hy : y.toWord = b::v)
    (h : FreeGroup.norm (x⁻¹*y) < FreeGroup.norm x + FreeGroup.norm y) :
    ∃ u, x.toWord = b::u := by
  cases hx : x.toWord with
  | nil =>
    rw [toWord_eq_nil_iff.mp hx] at h
    simp at h
  | cons a u =>
    by_cases he : a = b
    · exact ⟨u,by rw [he]⟩
    exact False.elim (h.ne (full hx hy he))

theorem tripod (x y z : F) : FreeGroup.norm y + FreeGroup.norm (x⁻¹*z) ≤
    max (FreeGroup.norm x + FreeGroup.norm (y⁻¹*z)) (FreeGroup.norm z + FreeGroup.norm (x⁻¹*y)) := by
  have := between x z
  by_cases h : FreeGroup.norm (x⁻¹*y) < FreeGroup.norm x + FreeGroup.norm y
  swap
  · omega
  by_cases d : FreeGroup.norm (z⁻¹*y) < FreeGroup.norm z + FreeGroup.norm y
  swap
  · rw [show z⁻¹*y = (y⁻¹*z)⁻¹ by simp,norm_inv_eq] at d
    omega
  cases hy : y.toWord with
  | nil => rw [toWord_eq_nil_iff.mp hy] at h; simp at h
  | cons b v =>
    obtain ⟨u,hx⟩ := sameHead x y b v hy h
    obtain ⟨w,hz⟩ := sameHead z y b v hy d
    obtain ⟨ex,_,nx⟩ := headStep hx
    obtain ⟨ey,_,ny⟩ := headStep hy
    obtain ⟨ez,_,nz⟩ := headStep hz
    have ih := tripod (mk u) (mk v) (mk w)
    have eq (p q : F) : (mk [b]*p)⁻¹*(mk [b]*q) = p⁻¹*q := by group
    rw [nx,ny,nz,ex,ey,ez,eq,eq,eq]
    omega
termination_by FreeGroup.norm y
decreasing_by omega

def road : Road F where
  d x y := FreeGroup.norm (x⁻¹*y)
  self x := by simp
  eq := by intro x y e; exact inv_mul_eq_one.mp (norm_eq_zero.mp e)
  sym x y := by rw [show y⁻¹*x = (x⁻¹*y)⁻¹ by simp,norm_inv_eq]
  tri x y z := by simpa [mul_assoc] using norm_mul_le (x⁻¹*y) (y⁻¹*z)
  cut x y i hi := by
    let l := (x⁻¹*y).toWord
    let a := mk (l.take i)
    let b := mk (l.drop i)
    have e : a*b = x⁻¹*y := by unfold a b l; rw [mul_mk,List.take_append_drop,mk_toWord]
    have le : FreeGroup.norm a ≤ i := norm_mk_le.trans (by simp)
    have lb : FreeGroup.norm b ≤ FreeGroup.norm (x⁻¹*y) - i := norm_mk_le.trans
      (by simp [l,FreeGroup.norm])
    have lt := norm_mul_le a b
    rw [e] at lt
    refine ⟨x*a,?_,?_⟩
    · rw [inv_mul_cancel_left]; omega
    · rw [inv_mul_cancel_left,show (x*a)⁻¹*y = b by rw [inv_mul_eq_iff_eq_mul,mul_assoc,e,mul_inv_cancel_left]]
      omega

theorem left (g x y : F) : road.d (g*x) (g*y) = road.d x y := by
  change FreeGroup.norm _ = FreeGroup.norm _
  rw [show (g*x)⁻¹*(g*y) = x⁻¹*y by group]

theorem fit : Fit F := by
  have fin : {x | road.d 1 x ≤ 1}.Finite := by
    apply ((Set.finite_range (fun a : Letter => mk [a])).insert 1).subset
    intro x hx
    change FreeGroup.norm ((1 : F)⁻¹*x) ≤ 1 at hx
    simp only [inv_one,one_mul,FreeGroup.norm] at hx
    cases e : x.toWord with
    | nil => exact Or.inl (toWord_eq_nil_iff.mp e)
    | cons a l =>
      rw [e,List.length_cons] at hx
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      exact Or.inr ⟨a,by dsimp only; rw [show [a] = x.toWord from e.symm,mk_toWord]⟩
  refine ⟨?_,⟨road,left,road.balls left fin⟩,0,?_⟩
  · intro x ht ne
    obtain ⟨n,hn,en⟩ := ht.exists_pow_eq_one
    exact False.elim (ne (pow_left_injective hn.ne' (by rwa [one_pow] : x^n = 1^n)))
  · intro a b c d
    have h := tripod (a⁻¹*b) (a⁻¹*c) (a⁻¹*d)
    have e (u v : F) : (a⁻¹*u)⁻¹*(a⁻¹*v) = u⁻¹*v := by group
    rw [e,e,e] at h
    exact h

end Tree

open _root_.PowerFilling.Tree

def cube : F := (FreeGroup.of false)^3
def witness : F := (FreeGroup.of false * FreeGroup.of true) *
  (FreeGroup.of true * FreeGroup.of false)⁻¹

structure Stage where
  carrier : Type
  [grp : Group carrier]
  p : F →* carrier
  onto : Function.Surjective p
  fit : Fit carrier
  a : p cube ≠ 1
  b : p witness ≠ 1

instance (s : Stage) : Group s.carrier := s.grp

namespace Stage

def start : Stage where
  carrier := F
  grp := inferInstance
  p := MonoidHom.id _
  onto := Function.surjective_id
  fit := Tree.fit
  a := by
    change (FreeGroup.of false)^3 ≠ 1
    intro h
    have e := congrArg FreeGroup.norm h
    simp at e
  b := by
    change witness ≠ 1
    unfold witness
    intro h
    have e := congrArg FreeGroup.toWord (mul_inv_eq_one.mp h)
    have e' : [(false,true),(true,true)] = [(true,true),(false,true)] := e
    contradiction

def after (s t : Stage) (x : F) : Prop :=
  Ppower (t.p x) ∧ ∃ f : s.carrier →* t.carrier, Retains f ∧ ∀ y, t.p y = f (s.p y)

theorem extend (s : Stage) (x : F) : ∃ t : Stage, s.after t x := by
  obtain ⟨Y,grp,f,sf,fit,r,hx,ha,hb⟩ := filling s.fit (s.p x) (s.p cube) (s.p witness) s.a s.b
  exact ⟨⟨Y,f.comp s.p,sf.comp s.onto,fit,ha,hb⟩,hx,f,r,fun _ => rfl⟩

theorem build : ∃ S : ℕ → Stage, (∀ i, ∃ f : (S i).carrier →* (S (i+1)).carrier,
    Retains f ∧ ∀ y, (S (i+1)).p y = f ((S i).p y)) ∧
    ∀ x : F, ∃ i, Ppower ((S i).p x) := by
  have : Countable F := (FreeGroup.toWord_injective (α := Bool)).countable
  obtain ⟨e,he⟩ := exists_surjective_nat F
  choose step h using extend
  let S : ℕ → Stage := Nat.rec start (fun i s => step s (e i))
  refine ⟨S,fun i => (h (S i) (e i)).2,fun x => ?_⟩
  obtain ⟨i,rfl⟩ := he x
  exact ⟨i+1,(h (S i) (e i)).1⟩

end Stage

structure Tower where
  s : ℕ → Stage
  f : ∀ i, (s i).carrier →* (s (i+1)).carrier
  retain : ∀ i, Retains (f i)
  eq : ∀ i y, (s (i+1)).p y = f i ((s i).p y)
  periodic : ∀ x : F, ∃ i, Ppower ((s i).p x)

namespace Tower
variable (T : Tower)

theorem mono {x y : F} {i j : ℕ} (h : i ≤ j) (e : (T.s i).p x = (T.s i).p y) :
    (T.s j).p x = (T.s j).p y := by
  induction j, h using Nat.le_induction with
  | base => exact e
  | succ j _ ih => rw [T.eq,T.eq,ih]

theorem down {x y : F} {i j : ℕ} (h : i ≤ j)
    (p : Ppower ((T.s i).p x)) (ne : ∀ k, (T.s k).p x ≠ 1)
    (c : Commute ((T.s j).p y) ((T.s j).p x)) :
    ∃ z : F, Commute ((T.s i).p z) ((T.s i).p x) ∧ (T.s j).p z = (T.s j).p y := by
  induction j, h using Nat.le_induction generalizing y with
  | base => exact ⟨y,c,rfl⟩
  | succ j hj ih =>
    have pp : Ppower ((T.s j).p x) := by
      obtain ⟨n,en⟩ := p
      refine ⟨n,?_⟩
      have d := T.mono (x := x^3^n) (y := 1) hj (by rw [map_pow,en,map_one])
      rwa [map_pow,map_one] at d
    rw [T.eq j x] at c
    obtain ⟨a,ca,ea⟩ := (T.retain j _ pp.fin (ne j)).2 _ c
    obtain ⟨u,rfl⟩ := (T.s j).onto a
    obtain ⟨z,cz,ez⟩ := ih ca
    exact ⟨z,cz,by rw [T.eq j z,ez,ea]⟩

def ker : Subgroup F where
  carrier := {x | ∃ i, (T.s i).p x = 1}
  one_mem' := ⟨0,map_one _⟩
  mul_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨max i j,?_⟩
    rw [map_mul,T.mono (x := x) (y := 1) (le_max_left i j) (by rwa [map_one]),
      T.mono (x := y) (y := 1) (le_max_right i j) (by rwa [map_one]),map_one,one_mul]
  inv_mem' := by
    rintro x ⟨i,hi⟩
    exact ⟨i,by rw [map_inv,hi,inv_one]⟩

instance normal : T.ker.Normal := by
  constructor
  rintro x ⟨i,hi⟩ y
  exact ⟨i,by rw [map_mul,map_mul,map_inv,hi,mul_one,mul_inv_cancel]⟩

def q : F →* F ⧸ T.ker := QuotientGroup.mk' T.ker

theorem equal (x y : F) :
    T.q x = T.q y ↔ ∃ i, (T.s i).p x = (T.s i).p y := by
  change (x : F ⧸ T.ker) = y ↔ _
  rw [QuotientGroup.eq]
  change (∃ i, (T.s i).p (x⁻¹*y) = 1) ↔ _
  simp only [map_mul,map_inv,inv_mul_eq_one]

theorem killed (x : F) : T.q x = 1 ↔ ∃ i, (T.s i).p x = 1 := by
  simpa using T.equal x 1

theorem pg : IsPGroup 3 (F ⧸ T.ker) := by
  intro g
  obtain ⟨x,rfl⟩ := (show Function.Surjective T.q from QuotientGroup.mk'_surjective _) g
  obtain ⟨i,n,hn⟩ := T.periodic x
  exact ⟨n,by rw [← map_pow,T.killed]; exact ⟨i,by rw [map_pow,hn]⟩⟩

theorem tiny (g : F ⧸ T.ker) (ng : g ≠ 1) : Tiny g := by
  have sf : Function.Surjective T.q := QuotientGroup.mk'_surjective _
  obtain ⟨x,rfl⟩ := sf g
  have nx (i) : (T.s i).p x ≠ 1 := fun e => ng ((T.killed x).mpr ⟨i,e⟩)
  obtain ⟨i,hp⟩ := T.periodic x
  obtain ⟨b,n,en,hb⟩ := (T.s i).fit.1 _ hp.fin (nx i)
  obtain ⟨a,rfl⟩ := (T.s i).onto b
  refine ⟨T.q a,n,?_,?_⟩
  · rw [← map_pow,T.killed]
    exact ⟨i,by rw [map_pow,en]⟩
  intro h ch
  obtain ⟨y,rfl⟩ := sf h
  have e := ch.eq
  rw [← map_mul,← map_mul,T.equal] at e
  obtain ⟨j,hj⟩ := e
  have d := T.mono (le_max_right i j) hj
  rw [map_mul,map_mul] at d
  obtain ⟨z,hz,ez⟩ := T.down (le_max_left i j) hp nx (y := y) d
  obtain ⟨l,hl⟩ := hb _ hz
  dsimp only at hl
  have he := T.mono (x := a^l) (y := z) (le_max_left i j) (by rw [map_zpow,hl])
  exact ⟨l,by dsimp only; rw [← map_zpow,T.equal]; exact ⟨max i j,he.trans ez⟩⟩

theorem noncomm : ¬ ∀ a b : F ⧸ T.ker, a*b = b*a := by
  intro h
  have e : T.q witness = 1 := by
    unfold witness
    rw [map_mul,map_inv,map_mul,map_mul,h (T.q (FreeGroup.of false)),mul_inv_cancel]
  obtain ⟨i,hi⟩ := (T.killed witness).mp e
  exact (T.s i).b hi

theorem bigOrder : ∃ g : F ⧸ T.ker, 9 ≤ orderOf g := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let a := FreeGroup.of false
  obtain ⟨n,h⟩ := T.pg.exists_orderOf_eq_pow (T.q a)
  refine ⟨T.q a,?_⟩
  have ne : (T.q a)^3 ≠ 1 := by
    rw [← map_pow]
    intro e
    obtain ⟨i,hi⟩ := (T.killed cube).mp e
    exact (T.s i).a hi
  rw [h]
  have hn : 2 ≤ n := by
    by_contra! e
    apply ne
    rw [← orderOf_dvd_iff_pow_eq_one,h]
    interval_cases n <;> decide
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hn

theorem inf : Infinite (F ⧸ T.ker) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have nt : Nontrivial (F ⧸ T.ker) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact T.noncomm fun _ _ => Subsingleton.elim _ _
  refine ⟨fun h => ?_⟩
  have := T.pg.center_nontrivial
  obtain ⟨a,ha⟩ := exists_ne (1 : Subgroup.center (F ⧸ T.ker))
  have t := T.tiny a (fun e => ha (Subtype.ext e))
  apply T.noncomm
  intro x y
  exact (t.commute (u := x) (v := y)
    (Subgroup.mem_center_iff.mp a.property x) (Subgroup.mem_center_iff.mp a.property y)).eq

theorem noAbelian (H : Subgroup (F ⧸ T.ker)) (hi : Infinite H)
    (hc : ∀ a ∈ H, ∀ b ∈ H, a*b = b*a) : False := by
  obtain ⟨a,ha⟩ := exists_ne (1 : H)
  have fin : (H : Set (F ⧸ T.ker)).Finite :=
    (T.tiny a (fun e => ha (Subtype.ext e))).finite.subset
      (fun b hb => hc _ hb _ a.property)
  exact hi.not_finite fin.to_subtype

end Tower

theorem existsTower : Nonempty Tower := by
  obtain ⟨s,h,d⟩ := Stage.build
  choose f hf he using h
  exact ⟨s,f,hf,he,d⟩

end
end PowerFilling

open PowerFilling

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148854.main) := by
  intro h
  obtain ⟨T⟩ := existsTower
  have := T.inf
  obtain ⟨H,hi,hc⟩ := h (PowerFilling.Tree.F ⧸ T.ker) T.pg T.noncomm T.bigOrder
  exact T.noAbelian H hi hc
