import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1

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
namespace Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A X Y : Type} [AddCommGroup A]

/-- A list of representatives for H modulo K. -/
structure Chart (K H : AddSubgroup A) (f : X → A) : Prop where
  le : K ≤ H
  within : ∀ i, f i ∈ H
  full : ∀ x ∈ H, ∃ i, x - f i ∈ K
  apart : ∀ i j, f i - f j ∈ K → i = j

namespace Chart

variable {K H L : AddSubgroup A} {f : X → A} {g : Y → A}

theorem reindex (h : Chart K H f) (e : Y ≃ X) :
    Chart K H (fun j => f (e j)) := by
  refine ⟨h.le,fun j => h.within _,?_,fun i j he => e.injective (h.apart _ _ he)⟩
  intro x hx
  obtain ⟨i,hi⟩ := h.full x hx
  exact ⟨e.symm i,by simpa using hi⟩

theorem adjust (h : Chart K H f) {g : X → A} (small : ∀ i, g i - f i ∈ K) :
    Chart K H g := by
  refine ⟨h.le,?_,?_,?_⟩
  · intro i
    simpa using H.add_mem (h.le (small i)) (h.within i)
  · intro x hx
    obtain ⟨i,hi⟩ := h.full x hx
    exact ⟨i,by simpa using K.sub_mem hi (small i)⟩
  intro i j eq
  apply h.apart
  convert K.add_mem (K.sub_mem eq (small i)) (small j) using 1
  abel

theorem translate (h : Chart K H f) {u : A} (hu : u ∈ H) :
    Chart K H (fun i => f i + u) := by
  refine ⟨h.le,fun i => H.add_mem (h.within i) hu,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := h.full _ (H.sub_mem hx hu)
    exact ⟨i,by convert hi using 1; abel⟩
  intro i j e
  exact h.apart i j (by simpa using e)

theorem neg (h : Chart K H f) : Chart K H (fun i => -f i) := by
  refine ⟨h.le,fun i => H.neg_mem (h.within i),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := h.full _ (H.neg_mem hx)
    exact ⟨i,by convert K.neg_mem hi using 1; abel⟩
  intro i j e
  exact h.apart i j (by convert K.neg_mem e using 1; abel)

theorem bind (h : Chart H L f) {g : X → Y → A}
    (inner : ∀ i, Chart K H (g i)) (le : K ≤ H) :
    Chart K L (fun z : X × Y => f z.1 + g z.1 z.2) := by
  refine ⟨le.trans h.le,fun z => L.add_mem (h.within _) (h.le ((inner _).within _)),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := h.full _ hx
    obtain ⟨j,hj⟩ := (inner i).full _ hi
    exact ⟨(i,j),by simpa [sub_add_eq_sub_sub] using hj⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have eq : i = j := by
    apply h.apart
    convert H.sub_mem (le e) (H.sub_mem ((inner i).within u) ((inner j).within v)) using 1
    abel
  subst j
  have := (inner i).apart u v (by simpa using e)
  exact congrArg (Prod.mk i) this

end Chart

def period (K : AddSubgroup A) (u : A) : ℕ := addOrderOf (QuotientAddGroup.mk' K u)

theorem period_mem (K : AddSubgroup A) (u : A) : period K u • u ∈ K := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' K _ = _
  rw [map_nsmul,period,addOrderOf_nsmul_eq_zero]

theorem period_pos [Finite A] (K : AddSubgroup A) (u : A) : 0 < period K u :=
  addOrderOf_pos _

theorem digit [Finite A] (K : AddSubgroup A) (u : A) :
    Chart K (K ⊔ AddSubgroup.zmultiples u) (fun i : Fin (period K u) => i.val • u) := by
  let q := QuotientAddGroup.mk' K
  have test (x y : A) : x - y ∈ K ↔ q x = q y := by
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).symm
  refine ⟨le_sup_left,fun i =>
    AddSubgroup.mem_sup_right ((AddSubgroup.zmultiples u).nsmul_mem (AddSubgroup.mem_zmultiples _) _),?_,?_⟩
  · intro x hx
    obtain ⟨k,hk,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hx
    have mem : q (k+y) ∈ AddSubgroup.zmultiples (q u) := by
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      rw [map_add,map_zsmul,show q k = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hk,zero_add]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨_,rfl⟩
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zmultiples_iff_mem_range_addOrderOf.mp mem)
    exact ⟨⟨i,Finset.mem_range.mp hi⟩,(test _ _).mpr (by rw [map_nsmul]; exact e.symm)⟩
  intro i j h
  have e := (test _ _).mp h
  rw [map_nsmul,map_nsmul] at e
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x := q u) i.isLt j.isLt e)

end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open scoped Classical
noncomputable section

def pulse (m n : ℕ) := n/m + (n%m)%2
def down (m n : ℕ) := (n%m)%2 = 1

@[simp] theorem pulse_zero (m : ℕ) : pulse m 0 = 0 := by simp [pulse]
@[simp] theorem not_down_zero (m : ℕ) : ¬down m 0 := by simp [down]

theorem residue_next {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (n+1)%m = if m ∣ n+1 then 0 else n%m+1 := by
  split
  · exact Nat.mod_eq_zero_of_dvd ‹_›
  rename_i h
  have k := Nat.mod_lt n hm
  have e : n%m+1 ≠ m := by
    intro e
    exact h (Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_add_mod,e,Nat.mod_self]))
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : n%m+1 < m)]

theorem end_residue {m n : ℕ} (hm : 0 < m) (e : m ∣ n+1) : n%m+1 = m := by
  have k := Nat.mod_lt n hm
  by_contra! h
  have p := Nat.mod_eq_zero_of_dvd e
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : n%m+1 < m)] at p
  omega

theorem end_up {m n : ℕ} (odd : Odd m) (e : m ∣ n+1) : ¬down m n := by
  rw [Nat.odd_iff] at odd
  have := end_residue (by omega) e
  unfold down
  omega

theorem pulse_next {m : ℕ} (odd : Odd m) (n : ℕ) :
    if down m n then pulse m n = pulse m (n+1) + 1 else pulse m (n+1) = pulse m n + 1 := by
  rw [Nat.odd_iff] at odd
  unfold pulse down
  rw [residue_next (by omega : 0 < m) n,Nat.succ_div]
  by_cases h : m ∣ n+1
  · have := end_residue (by omega) h
    rw [if_pos h,if_pos h]
    split <;> omega
  rw [if_neg h,if_neg h]
  split <;> omega

variable {A : Type} [AddCommGroup A]

def sweep (u v : A) (m n : ℕ) : A := n • u + pulse m n • v

@[simp] theorem sweep_zero (u v : A) (m : ℕ) : sweep u v m 0 = 0 := by simp [sweep]

theorem sweep_next (u v : A) {m : ℕ} (odd : Odd m) (n : ℕ) :
    sweep u v m (n+1) = sweep u v m n + u + if down m n then -v else v := by
  have h := pulse_next odd n
  unfold sweep
  split
  · rw [if_pos ‹_›] at h
    rw [h,add_smul,add_smul,one_smul,one_smul]
    abel
  rw [if_neg ‹_›] at h
  rw [h,add_smul,add_smul,one_smul,one_smul]
  abel

theorem sweep_end (u v : A) {m : ℕ} (hm : 0 < m) (periodic : m • u = 0) (n : ℕ) :
    sweep u v m (n*m) = n • v := by simp [sweep,pulse,mul_smul,periodic,Nat.mul_div_left _ hm]

theorem sweep_split (u v : A) {m : ℕ} (periodic : m • u = 0) (n : ℕ) :
    sweep u v m n = (n%m) • u + ((n/m) • v + ((n%m)%2) • v) := by
  have e : n • u = (n%m) • u := by
    calc
      _ = (n%m + m*(n/m)) • u := by rw [Nat.mod_add_div]
      _ = _ := by rw [add_smul,Nat.mul_comm,mul_smul,periodic,smul_zero,add_zero]
  unfold sweep pulse
  rw [e,add_smul]

variable [Finite A]

theorem sweep_chart {K : AddSubgroup A} {u v : A} {I L : ℕ}
    (i : I = period K v) (l : L = period (K ⊔ AddSubgroup.zmultiples v) u)
    (periodic : L • u = 0) :
    Chart K ((K ⊔ AddSubgroup.zmultiples v) ⊔ AddSubgroup.zmultiples u)
      (fun n : Fin (I*L) => sweep u v L n) := by
  subst I L
  let J := K ⊔ AddSubgroup.zmultiples v
  have p := digit K v
  have q := digit J u
  have j : v ∈ J := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  let e : Fin (period K v * period J u) ≃ Fin (period J u) × Fin (period K v) :=
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  have w := (q.bind (fun n => p.translate (J.nsmul_mem j (n.val%2))) le_sup_left).reindex e
  convert w using 1
  ext n
  rw [sweep_split u v periodic]
  rfl

omit [Finite A] in
theorem chart_shift {K H : AddSubgroup A} {n : ℕ} {f : ℕ → A}
    (hn : 0 < n) (p : Chart K H (fun i : Fin n => f i)) (wrap : f n - f 0 ∈ K) :
    Chart K H (fun i : Fin n => f (i+1)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  apply (p.reindex (Equiv.addRight 1)).adjust
  intro i
  have w : ((Equiv.addRight (1 : Fin n) i).val) = (i.val+1)%n := by
    change (i+1 : Fin n).val = _
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  change f (i.val+1) - f _ ∈ K
  rw [w]
  by_cases e : i.val+1 = n
  · rwa [e,Nat.mod_self]
  rw [Nat.mod_eq_of_lt (by omega : i.val+1<n),sub_self]
  exact K.zero_mem

end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A]

theorem odd_divides {m n : ℕ} (h : m ∣ n) (v : Odd n) : Odd m := by
  obtain ⟨k,rfl⟩ := h
  by_contra nh
  have hn := Nat.odd_iff.not.mp nh
  have even := Nat.even_iff.mpr (by omega : m%2 = 0)
  have := Nat.even_iff.mp (even.mul_right k)
  rw [Nat.odd_iff] at v
  omega

theorem no_double (odd : Odd (Nat.card A)) {x : A} (h : x = -x) : x = 0 := by
  have td : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h)
  have bound := Nat.le_of_dvd (by decide : 0 < 2) td
  have u := Nat.odd_iff.mp (odd_divides (addOrderOf_dvd_natCard x) odd)
  simpa [show addOrderOf x = 1 by omega] using addOrderOf_nsmul_eq_zero x

def minus (σ : A →+ A) : AddSubgroup A := (σ + AddMonoidHom.id A).ker

theorem in_minus {σ : A →+ A} {x : A} : x ∈ minus σ ↔ σ x = -x :=
  (eq_neg_iff_add_eq_zero).symm

theorem period_fixed [Finite A] (odd : Odd (Nat.card A)) {K : AddSubgroup A}
    {σ : A →+ A} {x : A} (invert : K ≤ minus σ) (fix : σ x = x) :
    period K x = addOrderOf x := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  have h := in_minus.mp (invert (period_mem K x))
  rw [map_nsmul,fix] at h
  exact no_double odd h

structure System (A : Type) [AddCommGroup A] where
  P : A
  U : A
  V : A
  N : A
  T : A
  α : A →+ A
  β : A →+ A
  θ : A →+ A
  aP : α P = P - (T+T)
  aU : α U = U
  aV : α V = V
  aN : α N = -N
  aT : α T = -T
  bP : β P = -P
  bU : β U = U
  bV : β V = -V
  bN : β N = -N
  bT : β T = -T
  tP : θ P = -P
  tU : θ U = -U
  tV : θ V = -V
  tN : θ N = N
  tT : θ T = -T
  odd : Odd (Nat.card A)
  order : U ≠ 0 ∨ N = 0
  full : ∀ L : AddSubgroup A, P ∈ L → U ∈ L → V ∈ L → N ∈ L → T ∈ L → L = ⊤

namespace System

variable (d : System A)

def K0 := AddSubgroup.zmultiples d.P
def K1 := d.K0 ⊔ AddSubgroup.zmultiples d.V
def K2 := d.K1 ⊔ AddSubgroup.zmultiples d.T
def K3 := d.K2 ⊔ AddSubgroup.zmultiples d.N
def K4 := d.K3 ⊔ AddSubgroup.zmultiples d.U

theorem le01 : d.K0 ≤ d.K1 := le_sup_left
theorem le12 : d.K1 ≤ d.K2 := le_sup_left
theorem le23 : d.K2 ≤ d.K3 := le_sup_left
theorem le34 : d.K3 ≤ d.K4 := le_sup_left
theorem le13 : d.K1 ≤ d.K3 := d.le12.trans d.le23

theorem p0 : d.P ∈ d.K0 := AddSubgroup.mem_zmultiples _
theorem v1 : d.V ∈ d.K1 := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
theorem t2 : d.T ∈ d.K2 := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
theorem n3 : d.N ∈ d.K3 := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
theorem u4 : d.U ∈ d.K4 := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)

theorem top : d.K4 = ⊤ := d.full _ (d.le34 (d.le13 (d.le01 d.p0))) d.u4
  (d.le34 (d.le13 d.v1)) (d.le34 d.n3) (d.le34 (d.le23 d.t2))

theorem inv3 : d.K3 ≤ minus d.β := by
  simp only [K3,K2,K1,K0,sup_le_iff,AddSubgroup.zmultiples_le,in_minus]
  exact ⟨⟨⟨d.bP,d.bV⟩,d.bT⟩,d.bN⟩

theorem inv2 : d.K2 ≤ minus d.θ := by
  simp only [K2,K1,K0,sup_le_iff,AddSubgroup.zmultiples_le,in_minus]
  exact ⟨⟨d.tP,d.tV⟩,d.tT⟩

def L := addOrderOf d.U
def I := period d.K0 d.V
def J := addOrderOf d.N
def H := period d.K1 d.T

theorem L_zero : d.L • d.U = 0 := addOrderOf_nsmul_eq_zero _
theorem J_zero : d.J • d.N = 0 := addOrderOf_nsmul_eq_zero _
theorem I_mem : d.I • d.V ∈ d.K0 := period_mem _ _
theorem H_mem : d.H • d.T ∈ d.K1 := period_mem _ _

theorem L_odd : Odd d.L := odd_divides (addOrderOf_dvd_natCard d.U) d.odd
theorem J_odd : Odd d.J := odd_divides (addOrderOf_dvd_natCard d.N) d.odd

variable [Finite A]
theorem L_eq : d.L = period d.K3 d.U := (period_fixed d.odd d.inv3 d.bU).symm
theorem J_eq : d.J = period d.K2 d.N := (period_fixed d.odd d.inv2 d.tN).symm

theorem L_pos : 0 < d.L := addOrderOf_pos _
theorem I_pos : 0 < d.I := period_pos _ _
theorem J_pos : 0 < d.J := addOrderOf_pos _
theorem H_pos : 0 < d.H := period_pos _ _

end System
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis.System
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] (d : System A)

def W := d.N+d.T
def Z := d.V+d.W
def Q := d.U-d.V
def Y := d.V-d.W
def C := (d.I-1) • d.V
def B (k : ℕ) := sweep d.N d.T d.J k + k • d.C
def phase (s : ℕ) := sweep d.U d.V d.L s
def shift (k : ℕ) := if down d.J k then d.P else 0
def pinch (s : ℕ) := if down d.L s then 0 else d.Z
def evenLabel (k s : ℕ) := d.B k + d.phase s
def oddStem (k s : ℕ) := d.evenLabel k s + d.pinch s - d.shift k
def oddLabel (k s : ℕ) := d.α (d.oddStem k s)

theorem aW : d.α d.W = -d.W := by simp only [W,map_add,d.aN,d.aT]; abel
theorem aZ : d.α d.Z = d.Y := by simp only [Z,Y,map_add,d.aV,d.aW,sub_eq_add_neg]
theorem aC : d.α d.C = d.C := by simp only [C,map_nsmul,d.aV]
theorem aPhase (s : ℕ) : d.α (d.phase s) = d.phase s := by
  simp only [phase,sweep,map_add,map_nsmul,d.aU,d.aV]

theorem w3 : d.W ∈ d.K3 := d.K3.add_mem d.n3 (d.le23 d.t2)
theorem z3 : d.Z ∈ d.K3 := d.K3.add_mem (d.le13 d.v1) d.w3
theorem y3 : d.Y ∈ d.K3 := d.K3.sub_mem (d.le13 d.v1) d.w3
theorem c1 : d.C ∈ d.K1 := d.K1.nsmul_mem d.v1 _
theorem b3 (k : ℕ) : d.B k ∈ d.K3 := d.K3.add_mem
  (d.K3.add_mem (d.K3.nsmul_mem d.n3 _) (d.K3.nsmul_mem (d.le23 d.t2) _))
  (d.K3.nsmul_mem (d.le13 d.c1) _)

theorem B_next (k : ℕ) :
    d.B (k+1) = d.B k + d.C + d.W - if down d.J k then d.T+d.T else 0 := by
  unfold B W
  rw [sweep_next _ _ d.J_odd,add_smul,one_smul]
  split <;> abel

theorem phase_next (s : ℕ) :
    d.phase (s+1) = d.phase s + d.Q + d.pinch s + d.α (d.pinch s) := by
  unfold phase Q pinch
  rw [sweep_next _ _ d.L_odd]
  split
  · rw [map_zero]; abel
  rw [d.aZ,Y,Z]; abel

theorem phase_end [Finite A] : d.phase (d.I*d.L) = d.I • d.V := sweep_end _ _ d.L_pos d.L_zero d.I

theorem B_end [Finite A] : d.B (d.H*d.J) - d.B 0 ∈ d.K1 := by
  simp only [B,sweep_zero,zero_smul,add_zero,sub_zero,sweep_end _ _ d.J_pos d.J_zero]
  exact d.K1.add_mem d.H_mem (d.K1.nsmul_mem d.c1 _)

theorem B_odd (k : ℕ) : d.α (d.B k) - -d.B k ∈ d.K1 := by
  simp only [B,sweep,map_add,map_nsmul,d.aN,d.aT,d.aC,smul_neg]
  convert d.K1.add_mem (d.K1.nsmul_mem d.c1 k) (d.K1.nsmul_mem d.c1 k) using 1
  abel

def correction (r : ℕ) := (if r%2 = 1 then 0 else d.Y) - d.C + d.W

theorem correction3 (r : ℕ) : d.correction r ∈ d.K3 := by
  apply d.K3.add_mem _ d.w3
  apply d.K3.sub_mem _ (d.le13 d.c1)
  split
  · exact d.K3.zero_mem
  exact d.y3

theorem odd_adjust (k s : ℕ) :
    d.oddLabel k s - (d.α (d.B (k+1)) + d.phase s + d.correction (s%d.L)) ∈ d.K0 := by
  simp only [oddLabel,oddStem,evenLabel,shift,pinch,d.B_next,correction,map_add,map_sub,
    d.aPhase,d.aW,d.aC]
  by_cases h : down d.J k
  · rw [if_pos h,if_pos h,map_add,d.aT,d.aP]
    have p : d.α (if down d.L s then 0 else d.Z) =
        if (s%d.L)%2 = 1 then 0 else d.Y := by
      unfold down
      split <;> simp only [map_zero,d.aZ]
    rw [p]
    convert d.K0.neg_mem d.p0 using 1
    abel
  rw [if_neg h,if_neg h,map_zero]
  have p : d.α (if down d.L s then 0 else d.Z) =
      if (s%d.L)%2 = 1 then 0 else d.Y := by
    unfold down
    split <;> simp only [map_zero,d.aZ]
  rw [p]
  convert d.K0.zero_mem using 1
  abel

abbrev Rows := Fin (d.H*d.J) × Fin (d.I*d.L)

variable [Finite A]

theorem B_chart : Chart d.K1 d.K3 (fun k : Fin (d.H*d.J) => d.B k) := by
  have p := sweep_chart (I := d.H) rfl d.J_eq d.J_zero
  apply p.adjust
  intro k
  simp only [B,add_sub_cancel_left]
  exact d.K1.nsmul_mem d.c1 _

theorem odd_B_chart : Chart d.K1 d.K3 (fun k : Fin (d.H*d.J) => d.α (d.B (k.val+1))) := by
  have p := chart_shift (f := d.B) (Nat.mul_pos d.H_pos d.J_pos) d.B_chart d.B_end
  exact p.neg.adjust (fun _ => d.B_odd _)

theorem chart {f : Fin (d.H*d.J) → A} {g : ℕ → A}
    (p : Chart d.K1 d.K3 f) (small : ∀r, g r ∈ d.K3) :
    Chart d.K0 d.K4 (fun w : d.Rows => f w.1 + d.phase w.2 + g (w.2.val%d.L)) := by
  have u : Chart d.K3 d.K4 (fun i : Fin d.L => i.val • d.U) := by
    rw [d.L_eq]
    exact digit _ _
  have s := u.bind (fun i => p.translate (small i.val)) d.le13
  have v := digit d.K0 d.V
  have t := s.bind (fun z => v.translate (d.K1.nsmul_mem d.v1 (z.1.val%2))) d.le01
  let e : d.Rows ≃ (Fin d.L × Fin (d.H*d.J)) × Fin d.I :=
    { toFun := fun w => ((w.2.modNat,w.1),w.2.divNat)
      invFun := fun w => (w.1.2,finProdFinEquiv (w.2,w.1.1))
      left_inv := fun w => Prod.ext rfl (finProdFinEquiv.apply_symm_apply _)
      right_inv := by
        rintro ⟨⟨r,k⟩,i⟩
        have h := finProdFinEquiv.symm_apply_apply (i,r)
        rw [finProdFinEquiv_symm_apply] at h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2 rfl) h.1 }
  convert t.reindex e using 1
  ext w
  rw [phase,sweep_split _ _ d.L_zero]
  change _ = (w.2.val%d.L) • d.U + (f w.1 + g (w.2.val%d.L)) +
    ((w.2.val/d.L) • d.V + ((w.2.val%d.L)%2) • d.V)
  abel

theorem even_chart : Chart d.K0 d.K4 (fun w : d.Rows => d.evenLabel w.1 w.2) := by
  simpa only [evenLabel,add_zero] using d.chart (g := fun _ => 0) d.B_chart (fun _ => d.K3.zero_mem)

theorem odd_chart : Chart d.K0 d.K4 (fun w : d.Rows => d.oddLabel w.1 w.2) :=
  (d.chart d.odd_B_chart d.correction3).adjust (fun _ => d.odd_adjust _ _)

end
end Gillibert.Clique.Axis.System
end

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
/- An Euler trail argument on edge *labels*.  Repeated endpoints, loops
and parallel edges are all allowed and use no multigraph library. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A}

def Step (l r : E → A) (e : E) (x y : A) : Prop :=
  (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

def Touch (l r : E → A) (e : E) (x : A) : Prop := l e = x ∨ r e = x

inductive Trace (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trace l r x x []
  | cons {x y z : A} {e : E} {s : List E} :
      Step l r e x y → Trace l r y z s → Trace l r x z (e :: s)

variable {x y z : A} {e : E} {s t : List E}

theorem Step.left (h : Step l r e x y) : Touch l r e x :=
  h.elim (fun a => .inl a.1) (fun b => .inr b.1)

theorem Step.right (h : Step l r e x y) : Touch l r e y :=
  h.elim (fun a => .inr a.2) (fun b => .inl b.2)

theorem Trace.append (h : Trace l r x y s) (h' : Trace l r y z t) :
    Trace l r x z (s ++ t) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Trace.split (p : A) (h : Trace l r x y s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ a b : List E, s = a ++ b ∧ Trace l r x p a ∧ Trace l r p y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · have hxy : p = x ∨ p = y := by unfold Step at hu; unfold Touch at hp; grind
      rcases hxy with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.cons hu h⟩
      · exact ⟨[e],_,rfl,.cons hu (.nil _),h⟩
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.rotate (p : A) (h : Trace l r x x s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ t, Trace l r p p t ∧ s.Perm t := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split p he hp
  exact ⟨b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.boundary [DecidableEq E] (h : Trace l r x y s) (hn : s.Nodup) (f : A → Bit) :
    ∑ e ∈ s.toFinset, (f (l e) + f (r e)) = f x + f y := by
  induction h with
  | nil => simp [bit_add]
  | @cons x y z e s he _ ih =>
    obtain ⟨he',hs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he'),ih hs]
    have hxy : f (l e) + f (r e) = f x + f y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [hxy,add_assoc,← add_assoc (f y),bit_add,zero_add]

theorem Trace.chain {R : E → E → Prop}
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → R i j)
    (h : Trace l r x y s) (hn : s.Nodup) : s.IsChain R := by
  induction h with
  | nil => simp
  | @cons x y z e s he hs ih =>
    obtain ⟨he',hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | nil => simp
    | cons i t =>
      have hi : Touch l r i y := by cases hs with | cons a _ => exact a.left
      exact List.isChain_cons_cons.mpr ⟨adj y e i he.right hi
        (fun h => he' (List.mem_cons.mpr (.inl h))),ih hn'⟩

variable [Fintype E] [Nonempty E]

/-- Every connected even collection of indexed edges can be exhausted by one trail. -/
theorem euler (h : Linked l r) (b : Balanced l r) :
    ∃ x s, Trace l r x x s ∧ s.Nodup ∧ ∀ e, e ∈ s := by
  let T := {s : Finset E // ∃ x y t, Trace l r x y t ∧ t.Nodup ∧ t.toFinset = s}
  let e₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l e₀,l e₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,hs,hn,hse⟩ := u.property
  have maximal : ∀ {p q t}, Trace l r p q t → t.Nodup → t.toFinset.card ≤ s.toFinset.card :=
    fun {p q t} ht nt => by rw [hse]; exact hu ⟨_,p,q,t,ht,nt,rfl⟩
  have start : ∀ {p q t}, Trace l r p q t → s.Perm t →
      ∀ e, Touch l r e p → e ∈ s := by
    intro p q t ht perm e he
    by_contra hn'
    have hnt : e ∉ t := fun h' => hn' (perm.mem_iff.mpr h')
    obtain ⟨a,ha⟩ : ∃ a, Step l r e a p := by
      rcases he with he|he
      · exact ⟨r e,.inr ⟨rfl,he⟩⟩
      · exact ⟨l e,.inl ⟨rfl,he⟩⟩
    have nd := perm.nodup_iff.mp hn
    have le := maximal (.cons ha ht) (List.nodup_cons.mpr ⟨hnt,nd⟩)
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnt,nd⟩),
        List.toFinset_card_of_nodup hn,List.length_cons,perm.length_eq] at le
    omega
  have hx : ∀ e, Touch l r e x → e ∈ s := start hs (.refl s)
  have heq : y = x := by
    by_contra ne
    let f : A → Bit := fun p => if p = x then 1 else 0
    have hf := b f
    have red : ∑ e ∈ s.toFinset, (f (l e) + f (r e)) =
        ∑ e, (f (l e) + f (r e)) := by
      apply Finset.sum_subset (subset_univ _)
      intro e _ hn'
      have hn'' : e ∉ s := fun he => hn' (List.mem_toFinset.mpr he)
      have hl : l e ≠ x := fun a => hn'' (hx e (.inl a))
      have hr : r e ≠ x := fun a => hn'' (hx e (.inr a))
      simp [f,hl,hr]
    have bz := (hs.boundary hn f).symm.trans (red.trans hf)
    simp [f,ne] at bz
  subst y
  let used (a : A) := ∃ i ∈ s, Touch l r i a
  have all_inc : ∀ a, used a → ∀ e, Touch l r e a → e ∈ s := by
    rintro a ⟨i,hi,ha⟩
    obtain ⟨t,ht,pt⟩ := hs.rotate a hi ha
    exact start ht pt
  have used_some : ∃ a, used a := by
    have le := maximal (Trace.cons (.inl ⟨rfl,rfl⟩ : Step l r e₀ (l e₀) (r e₀))
      (.nil _)) (by simp)
    have pos : 0 < s.toFinset.card := by simpa using le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨_,i,List.mem_toFinset.mp hi,.inl rfl⟩
  let f : A → Bit := fun a => if used a then 1 else 0
  have hconstant : ∀ x y, f x = f y := by
    apply h f
    intro i
    have he : used (l i) ↔ used (r i) := by
      constructor
      · intro hl
        exact ⟨i,all_inc _ hl i (.inl rfl),.inr rfl⟩
      · intro hr
        exact ⟨i,all_inc _ hr i (.inr rfl),.inl rfl⟩
    simp [f,he]
  refine ⟨x,s,hs,hn,?_⟩
  intro i
  obtain ⟨a,ha⟩ := used_some
  have hli : used (l i) := by
    by_contra hn'
    have eq := hconstant a (l i)
    simp [f,ha,hn'] at eq
  exact all_inc _ hli i (.inl rfl)

theorem path_of_incidence [Finite A] [Nonempty A] [DecidableEq E]
    (H : E → A → Prop) (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,r,hl,hr,he⟩ := representatives H hn hb
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A} {x y : A} {s : List E}

theorem Trace.splitEdge {e : E} (h : Trace l r x y s) (he : e ∈ s) :
    ∃ a b p q, s = a ++ e :: b ∧ Trace l r x p a ∧ Trace l r q y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · exact ⟨[],s,x,y,rfl,.nil x,h⟩
    · obtain ⟨a,b,p,q,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,p,q,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.dropEdge {e : E} (h : Trace l r x x s) (he : e ∈ s) :
    ∃ a b t, Trace l r a b t ∧ s.Perm (e :: t) := by
  obtain ⟨a,b,p,q,rfl,ha,hb⟩ := h.splitEdge he
  exact ⟨q,p,b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.option_to_list {f g : Option E → A} {t : List (Option E)}
    (h : Trace f g x y t) (hn : none ∉ t) :
    ∃ u : List E, t = u.map some ∧ Trace (fun e => f (some e)) (fun e => g (some e)) x y u := by
  induction h with
  | nil => exact ⟨[],rfl,.nil _⟩
  | @cons x y z e s he _ ih =>
    rw [List.mem_cons,not_or] at hn
    obtain ⟨hne,hn'⟩ := hn
    cases e with
    | none => exact (hne rfl).elim
    | some i =>
      obtain ⟨u,hu,ut⟩ := ih hn'
      exact ⟨i :: u,by rw [hu]; rfl,.cons he ut⟩

variable [Fintype E]

def Boundary (l r : E → A) (x y : A) :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = f x + f y

theorem euler_any (hl : Linked l r) (hb : Boundary l r x y) :
    ∃ a b t, Trace l r a b t ∧ t.Nodup ∧ ∀ e, e ∈ t := by
  let L : Option E → A := fun o => o.elim x l
  let R : Option E → A := fun o => o.elim y r
  have hc : Linked L R := by
    intro f hf
    exact hl f (fun e => hf (some e))
  have bal : Balanced L R := by
    intro f
    rw [Fintype.sum_option]
    exact (congrArg (fun z => f x + f y + z) (hb f)).trans (bit_add _)
  obtain ⟨a,t,ht,nd,cover⟩ := euler hc bal
  obtain ⟨b,c,u,hu,perm⟩ := ht.dropEdge (cover none)
  obtain ⟨ne,d⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨v,hv,trace⟩ := hu.option_to_list ne
  subst u
  refine ⟨b,c,v,trace,d.of_map _,?_⟩
  intro e
  have he := perm.mem_iff.mp (cover (some e))
  simpa using he

theorem path_of_open [Nonempty E] [DecidableEq E] (Γ : SimpleGraph E)
    (hl : Linked l r) (hb : Boundary l r x y)
    (ha : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨x,y,s,hs,nd,cover⟩ := euler_any hl hb
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E))) (hs.chain ha nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} [Fintype E] [Fintype A]

def Pairs (J : E → A → Prop) : Prop :=
  ∀ e x, J e x → ∃ y, y ≠ x ∧ ∀ z, J e z ↔ z = x ∨ z = y

def EvenAt (J : E → A → Prop) : Prop :=
  ∀ x, ∑ e, (if J e x then (1 : Bit) else 0) = 0

def LinksAll (J : E → A → Prop) : Prop :=
  ∀ f : A → Bit, (∀ e x y, J e x → J e y → f x = f y) → ∀ x y, f x = f y

lemma two_sum {I : Type} [Fintype I] (p : I → Prop) (x y : I) (h : y ≠ x)
    (hp : ∀ i, p i ↔ i = x ∨ i = y) (f : I → Bit) :
    ∑ i, (if p i then f i else 0) = f x + f y := by
  calc
    _ = ∑ i ∈ ({x,y} : Finset I), (if p i then f i else 0) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i _ hi
      have h' : ¬ p i := fun e => hi (by simpa using (hp i).mp e)
      exact if_neg h'
    _ = _ := by simp [hp,h.symm]

theorem path_of_even [Nonempty E] [DecidableEq E] (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  have pick : ∀ e, ∃ x y, H e x ∧ H e y ∧
      (∀ f : A → Bit, (∑ z, if J e z then f z else 0) = f x + f y) ∧
      ∀ z, J e z → z = x ∨ z = y := by
    intro e
    by_cases h : ∃ z, J e z
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hne,hxy⟩ := pair e x hx
      exact ⟨x,y,hj e x hx,hj e y ((hxy _).mpr (.inr rfl)),two_sum _ x y hne hxy,
        fun z => (hxy z).mp⟩
    · push Not at h
      obtain ⟨x,hx⟩ := hn e
      exact ⟨x,x,hx,hx,fun f => by simp [h,bit_add],fun z hz => (h z hz).elim⟩
  choose l r he using pick
  have hl : Linked l r := by
    intro f hf
    apply linked f
    intro e x y hx hy
    rcases (he e).2.2.2 x hx with rfl|rfl <;>
      rcases (he e).2.2.2 y hy with rfl|rfl <;> simp [hf]
  have hr : Balanced l r := by
    intro f
    calc
      _ = ∑ e, ∑ z, if J e z then f z else 0 := by
        exact Finset.sum_congr rfl fun e _ => ((he e).2.2.1 f).symm
      _ = 0 := by
        rw [sum_comm]
        apply Finset.sum_eq_zero
        intro z _
        simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2.1
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
/- At most two Euler components suffice when every edge is either wholly
active or wholly unused. A crossing unused edge contributes the two odd ends. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type}

def Respects (J : E → A → Prop) (f : A → Bit) : Prop :=
  ∀ e x y, J e x → J e y → f x = f y

def AtMostTwo (J : E → A → Prop) : Prop :=
  ∃ p : A → Bit, Respects J p ∧ ∀ f, Respects J f → ∀ x y, p x = p y → f x = f y

theorem bit_split (a b : Bit) (h : a ≠ b) (c : Bit) : c = a ∨ c = b :=
  (by decide : ∀ a b : Bit, a ≠ b → ∀ c : Bit, c = a ∨ c = b) a b h c

theorem control_of_card [Fintype A] [Nonempty A] (C : Finset (A → Bit))
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (hc : ∀ f ∈ C, f + 1 ∈ C) (small : C.card ≤ 4) :
    ∃ p ∈ C, ∀ f ∈ C, ∀ x y, p x = p y → f x = f y := by
  by_cases hn : ∃ f ∈ C, ∃ x y, f x ≠ f y
  · obtain ⟨p,hp,x,y,ne⟩ := hn
    have d0 : p ≠ 0 := by intro h; exact ne (by rw [h]; rfl)
    have d1 : p ≠ 1 := by intro h; exact ne (by rw [h]; rfl)
    have a0 : p + 1 ≠ 0 := by intro h; exact ne (add_right_cancel
      ((congrFun h x).trans (congrFun h y).symm) : p x = p y)
    have a1 : p + 1 ≠ 1 := by simpa using d0
    have ap : p + 1 ≠ p := by simp
    have sub : ({p + 1,p,0,1} : Finset (A → Bit)) ⊆ C := by
      intro f hf
      simp only [mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl|rfl
      · exact hc _ hp
      · exact hp
      · exact h0
      · exact h1
    have eq := eq_of_subset_of_card_le sub (by simpa [ap,a0,a1,d0,d1] using small)
    refine ⟨p,hp,?_⟩
    intro f hf u v huv
    rw [← eq,mem_insert,mem_insert,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> simp [huv]
  · push Not at hn
    exact ⟨0,h0,fun f hf u v _ => hn f hf u v⟩

variable [Fintype E] [Fintype A]

theorem path_of_atMostTwo [Nonempty E] [Nonempty A] [DecidableEq E]
    (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (sat : ∀ e x y, J e x → H e y → J e y)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll H) (two : AtMostTwo J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨p,hp,controller⟩ := two
  by_cases good : Respects H p
  · exact path_of_even H J hn hj pair even
      (fun f hf x y => controller f hf x y (linked p good x y)) Γ adj
  unfold Respects at good
  push Not at good
  obtain ⟨e,x,y,hx,hy,hxy⟩ := good
  have off : ∀ z, ¬ J e z := fun z h =>
    hxy (hp e x y (sat e z x h hx) (sat e z y h hy))
  have pick : ∀ i, ∃ u v, H i u ∧ H i v ∧
      (i = e → u = x ∧ v = y) ∧
      (∀ f : A → Bit, f u + f v =
        (∑ z, if J i z then f z else 0) + if i = e then f x + f y else 0) ∧
      ∀ z, J i z → z = u ∨ z = v := by
    intro i
    by_cases hie : i = e
    · subst i
      exact ⟨x,y,hx,hy,fun _ => ⟨rfl,rfl⟩,fun f => by simp [off],fun z h => (off z h).elim⟩
    by_cases h : ∃ z, J i z
    · obtain ⟨z,hz⟩ := h
      obtain ⟨w,hne,hzw⟩ := pair i z hz
      refine ⟨z,w,hj i z hz,hj i w ((hzw _).mpr (.inr rfl)),by simp [hie],?_,fun a => (hzw a).mp⟩
      intro f
      rw [two_sum _ z w hne hzw,if_neg hie,add_zero]
    · push Not at h
      obtain ⟨z,hz⟩ := hn i
      exact ⟨z,z,hz,hz,by simp [hie],fun f => by simp [h,hie,bit_add],fun z h' => (h z h').elim⟩
  choose l r he using pick
  have link : Linked l r := by
    intro f hf
    have jf : Respects J f := by
      intro i a b ha hb
      rcases (he i).2.2.2.2 a ha with rfl|rfl <;>
        rcases (he i).2.2.2.2 b hb with rfl|rfl <;> simp [hf]
    obtain ⟨he1,he2⟩ := (he e).2.2.1 rfl
    have heq : f x = f y := by simpa [he1,he2] using hf e
    have const : ∀ z, f z = f x := by
      intro z
      rcases bit_split _ _ hxy (p z) with h|h
      · exact controller f jf _ _ h
      · exact (controller f jf _ _ h).trans heq.symm
    exact fun a b => (const a).trans (const b).symm
  have bound : Boundary l r x y := by
    intro f
    have clear : (∑ i, ∑ z, if J i z then f z else 0) = 0 := by
      rw [sum_comm]
      apply Finset.sum_eq_zero
      intro z _
      simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
    calc
      _ = ∑ i, ((∑ z, if J i z then f z else 0) + if i = e then f x + f y else 0) :=
        Finset.sum_congr rfl fun i _ => (he i).2.2.2.1 f
      _ = _ := by rw [sum_add_distrib,clear]; simp
  have hit : ∀ i a, Touch l r i a → H i a := by
    intro i a hi
    rcases hi with rfl|rfl
    · exact (he i).1
    · exact (he i).2.1
  exact path_of_open Γ link bound (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj))

end
end Gillibert.Clique
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def moveSignals (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (moveSignals g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (moveSignals g).toLinearMap (moveSignals g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
/- A parity exchange on a square factor.  A perfect matching between
the squares can be joined to a choice of one pairing inside each square
so as to give connected support. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {A : Type}

structure Swap (f : A → A) : Prop where
  inv : Function.Involutive f
  ne : ∀ x, f x ≠ x

def Locks (a b : A → A) (s : A → Bool) : Prop := ∀ x, s (a x) = s x ∧ s (b x) = s x
def choosePair (a b : A → A) (s : A → Bool) (x : A) := if s x then a x else b x

variable {a b c : A → A}

theorem swap_of_locks (ha : Swap a) (hb : Swap b) {s : A → Bool} (hs : Locks a b s) :
    Swap (choosePair a b s) := by
  constructor
  · intro x
    cases t : s x <;> simp [choosePair,t,(hs x).1,(hs x).2,hb.inv x,ha.inv x]
  · intro x
    unfold choosePair
    split
    · exact ha.ne x
    · exact hb.ne x

def square (a b : A → A) (x : A) : Finset A := {x,a x,b x,a (b x)}

theorem square_closed (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    (x z : A) : (a z ∈ square a b x ↔ z ∈ square a b x) ∧
                  (b z ∈ square a b x ↔ z ∈ square a b x) := by
  have h : ∀ w ∈ square a b x, a w ∈ square a b x ∧ b w ∈ square a b x := by
    intro w hw
    simp only [square,mem_insert,mem_singleton] at hw ⊢
    rcases hw with rfl|rfl|rfl|rfl <;>
      simp [ha.inv _,hb.inv _,← comm _]
  constructor
  · exact ⟨fun hz => ha.inv z ▸ (h _ hz).1,fun hz => (h _ hz).1⟩
  · exact ⟨fun hz => hb.inv z ▸ (h _ hz).2,fun hz => (h _ hz).2⟩

def toggle (a b : A → A) (s : A → Bool) (x z : A) : Bool :=
  if z ∈ square a b x then !(s z) else s z

theorem locks_toggle (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    {s : A → Bool} (hs : Locks a b s) (x : A) : Locks a b (toggle a b s x) := by
  intro z
  simp [toggle,(square_closed ha hb comm x z).1,(square_closed ha hb comm x z).2,
    (hs z).1,(hs z).2]

theorem square_distinct (ha : Swap a) (hb : Swap b) (diff : ∀ x, a x ≠ b x) (x : A) :
    x ≠ a x ∧ x ≠ b x ∧ x ≠ a (b x) ∧ a x ≠ b x ∧ a x ≠ a (b x) ∧ b x ≠ a (b x) := by
  refine ⟨(ha.ne _).symm,(hb.ne _).symm,?_,diff x,?_,(ha.ne _).symm⟩
  · intro h
    exact diff x ((congrArg a h).trans (ha.inv _))
  · exact fun h => hb.ne x (ha.inv.injective h).symm

variable [Fintype A]

theorem sum_swap (hc : Swap c) {g : A → Bit} (h : ∀ x, g (c x) = g x) :
    ∑ x, g x = 0 := by
  exact sum_ninvolution c (fun x => by rw [h]; exact bit_add _)
    (fun x _ => hc.ne x) (fun _ => mem_univ _) hc.inv

theorem square_sum (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    (g : A → Bit) (gc : ∀ z, g (c z) = g z)
    (gm : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z) :
    g x + (g (a x) + (g (b x) + g (a (b x)))) = 0 := by
  let Q := square a b x
  let g' := fun z => if z ∈ Q then 0 else g z
  have hpair : ∀ z, g' (choosePair a b s z) = g' z := by
    intro z
    have iff : choosePair a b s z ∈ Q ↔ z ∈ Q := by
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1
      · exact (square_closed ha hb comm x z).2
    by_cases hz : z ∈ Q
    · simp [g',hz,iff]
    · simp [g',hz,iff,gm z hz]
  have hsum : ∑ z ∈ Q, g z = 0 := by
    calc
      _ = ∑ z ∈ Q, (g z + g' z) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [g',hz]
      _ = ∑ z, (g z + g' z) := by
        apply Finset.sum_subset (subset_univ _)
        intro z _ hz
        simpa [g',hz] using bit_add (g z)
      _ = 0 := by rw [sum_add_distrib,sum_swap hc gc,sum_swap (swap_of_locks ha hb hs) hpair,zero_add]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := square_distinct ha hb diff x
  simpa [Q,square,h1,h2,h3,h4,h5,h6] using hsum

def Obs (c m : A → A) : Finset (A → Bit) :=
  univ.filter (fun f => (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z)

@[simp] theorem mem_obs {m : A → A} {f : A → Bit} :
    f ∈ Obs c m ↔ (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z := by
  simp [Obs]

theorem obs_decrease (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    {f : A → Bit} (hf : f ∈ Obs c (choosePair a b s)) (ne : f (a x) ≠ f (b x)) :
    Obs c (choosePair a b (toggle a b s x)) ⊂ Obs c (choosePair a b s) := by
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  let t := toggle a b s x
  have tx : t x = !(s x) := by simp [t,toggle,square]
  constructor
  · intro g hg
    obtain ⟨gc,gm⟩ := mem_obs.mp hg
    have hout : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z := by
      intro z hz
      simpa [choosePair,toggle,hz] using gm z
    let w := fun z => if f z = f x then g z else 0
    have wc : ∀ z, w (c z) = w z := fun z => by simp [w,fc,gc]
    have wm : ∀ z, z ∉ square a b x → w (choosePair a b s z) = w z := by
      intro z hz
      simp [w,fm,hout z hz]
    have eq := square_sum ha hb hc comm diff hs x w wc wm
    have wx := fm x
    have wa := fm (a x)
    have wb := fm (b x)
    have gx := gm x
    have ga := gm (a x)
    have gb := gm (b x)
    have ht := locks_toggle ha hb comm hs x
    change g (choosePair a b t x) = _ at gx
    change g (choosePair a b t (a x)) = _ at ga
    change g (choosePair a b t (b x)) = _ at gb
    have ht' : Locks a b t := ht
    have all : g (a x) = g x ∧ g (b x) = g x ∧ g (a (b x)) = g x := by
      cases h : s x
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_false, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (a x) ≠ f x := wx ▸ ne
        simp only [w,wa,wx,hn,if_false,if_true,zero_add,add_zero] at eq
        have he : g (b x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨gx,he,gb.trans he⟩
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_true, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (b x) ≠ f x := wx ▸ ne.symm
        simp only [w,wb,wx,hn,if_false,if_true,add_zero] at eq
        have he : g (a x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨he,gx,ga.trans he⟩
    have const : ∀ z ∈ square a b x, g z = g x := by
      intro z hz
      simp only [square,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h|h <;> rw [h]
      · exact all.1
      · exact all.2.1
      · exact all.2.2
    refine mem_obs.mpr ⟨gc,?_⟩
    intro z
    by_cases hz : z ∈ square a b x
    · apply Eq.trans _ (const z hz).symm
      apply const
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1.mpr hz
      · exact (square_closed ha hb comm x z).2.mpr hz
    · exact hout z hz
  · intro hin
    have ht := (mem_obs.mp (hin hf)).2 x
    change f (choosePair a b t x) = _ at ht
    have hx := fm x
    cases e : s x <;> simp [choosePair,tx,e] at ht hx <;> exact ne (by rw [ht,hx])

theorem square_linked (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    (joint : ∀ f : A → Bit, (∀ z, f (c z) = f z) → (∀ z, f (a z) = f z) →
      (∀ z, f (b z) = f z) → ∀ x y, f x = f y) :
    ∃ s : A → Bool, Locks a b s ∧ ∀ f ∈ Obs c (choosePair a b s), ∀ x y, f x = f y := by
  let T := {s : A → Bool // Locks a b s}
  have : Nonempty T := ⟨⟨fun _ => true,fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨s,hs⟩ := Finite.exists_min (fun s : T => (Obs c (choosePair a b s.val)).card)
  refine ⟨s.val,s.property,?_⟩
  intro f hf
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  have same : ∀ x, f (a x) = f (b x) := by
    intro x
    by_contra hn
    have lt := card_lt_card (obs_decrease ha hb hc comm diff s.property x hf hn)
    exact lt.not_ge (hs ⟨_,locks_toggle ha hb comm s.property x⟩)
  apply joint f fc
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem point_step (s : S) (x : G) : point s x = point s (s * x) := by
  rw [pt_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem point_pair [Finite G] (s : S) (hs : orderOf (s : G) = 2)
    (x z : G) (hz : point s x = point s z) : z = x ∨ z = s * x := by
  have hh := (pt_eq s x z).mp hz
  obtain ⟨i,hi⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hh)
  rw [← pow_mod_orderOf,hs] at hi
  have aux : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have he := (congrArg (· * x) hi).symm
  rw [inv_mul_cancel_right] at he
  rcases aux with h|h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

def byTag (s : S) (x : G) := (s : G) * x

theorem swap_tag (s : S) (hs : orderOf (s : G) = 2) : Swap (byTag s) := by
  constructor
  · intro x
    have hh := pow_orderOf_eq_one (s : G)
    rw [hs,pow_two] at hh
    simp [byTag,← mul_assoc,hh]
  · intro x he
    have h : (s : G) = 1 := mul_right_cancel (he.trans (one_mul x).symm)
    have h' := orderOf_eq_one_iff.mpr h
    omega

variable [Finite G]

theorem tags_observe (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2)
    (same : ∀ x, a (byTag (a x) x) = a x)
    (x : G) :
    ∃ y, y ≠ x ∧ ∀ z, (point (a x) x = point (a z) z ∨ point (a x) x = point (b z) z) ↔
      z = x ∨ z = y := by
  refine ⟨byTag (a x) x,(swap_tag _ (ha x)).ne x,?_⟩
  intro z
  constructor
  · rintro (h|h)
    · have he : a x = a z := congrArg Sigma.fst h
      rw [← he] at h
      exact point_pair _ (ha x) x z h
    · have he : a x = b z := congrArg Sigma.fst h
      rw [← he] at h
      rcases point_pair _ (ha x) x z h with rfl|rfl
      · exact (ne _ he.symm).elim
      · exact (ne _ (he.symm.trans (same x).symm)).elim
  · rintro (rfl|rfl)
    · exact .inl rfl
    · left
      rw [same]
      exact point_step _ _

/-- Two pointwise distinct labels per point yield a tour if both choices
give involutions on points and their joint orbit is all of G. -/
theorem path_of_pairings (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2) (hb : ∀ x, orderOf (b x : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (joint : ∀ f : G → Bit, (∀ x, f (byTag (a x) x) = f x) →
      (∀ x, f (byTag (b x) x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  refine path_of_even hit J pt_covers ?_ ?_ ?_ ?_ _ hit_adj
  · intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  · intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne ha sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) hb sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  · intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  · intro f hf
    apply joint f
    · intro x
      apply hf (point (a x) x) _ x _ (.inl rfl)
      exact .inl (by rw [sa]; exact point_step _ _)
    · intro x
      apply hf (point (b x) x) _ x _ (.inr rfl)
      exact .inr (by rw [sb]; exact point_step _ _)

theorem path_of_square_system (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : orderOf (a : G) = 2) (hb : orderOf (b : G) = 2) (hc : orderOf (c : G) = 2)
    (comm : Commute (a : G) (b : G))
    (joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
       (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have com : Function.Commute (byTag a) (byTag b) := by
    intro x
    simp only [byTag,← mul_assoc,comm.eq]
  have diff : ∀ x, byTag a x ≠ byTag b x := fun _ h => ab (Subtype.ext (mul_right_cancel h))
  obtain ⟨s,hs,obs⟩ := square_linked (swap_tag a ha) (swap_tag b hb) (swap_tag c hc)
    com diff joint
  let m := fun x => if s x then a else b
  refine path_of_pairings (fun _ => c) m ?_ (fun _ => hc) ?_ (fun _ => rfl) ?_ ?_
  · intro x
    unfold m
    split <;> assumption
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]
  · intro f fc fm
    apply obs f
    refine mem_obs.mpr ⟨fc,?_⟩
    intro x
    cases t : s x <;> simpa [choosePair,m,t] using fm x

omit [Finite G] in
theorem coloring_constant (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (f : G → Bit) (keep : ∀ s : S, ∀ x, f (byTag s x) = f x) :
    ∀ x y, f x = f y := by
  let K : Subgroup G :=
    { carrier := {g | ∀ x, f (g*x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc,ha _,hb _]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹*x)).symm }
  have eq := generated_by hs hc K (fun a ha => keep ⟨a,ha⟩)
  intro x y
  have h : x*y⁻¹ ∈ K := eq.ge (Subgroup.mem_top _)
  simpa using h y

/-- Three distinct involutions with a commuting pair. -/
theorem square_tags (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (orders : ∀ s : S, orderOf (s : G) = 2)
    (comm : Commute (a : G) (b : G)) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_square_system a b c ab ac bc (orders a) (orders b) (orders c) comm
  intro f fc fa fb
  apply coloring_constant (S := S) ⟨(a : G),a.property⟩ hc f
  intro s
  rcases all s with h|h|h <;> rw [h] <;> assumption


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Fintype G]

theorem path_of_cover (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ord : ∀ s : S, orderOf (s : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (connected : (gGraph G S).Connected)
    (count : (Obs (fun x => byTag (a x) x) (fun x => byTag (b x) x)).card ≤ 4) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  have sub : ∀ v x, J v x → hit v x := by
    intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  have pairs : Pairs J := by
    intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne (fun x => ord _) sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) (fun x => ord _) sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  have sat : ∀ e x y, J e x → hit e y → J e y := by
    intro e x y hx hy
    obtain ⟨u,hne,hxu⟩ := pairs e x hx
    have hu := sub e u ((hxu u).mpr (.inr rfl))
    have hu' := point_pair e.1 (ord _) x u ((sub e x hx).trans hu.symm)
    have hy' := point_pair e.1 (ord _) x y ((sub e x hx).trans hy.symm)
    exact (hxu y).mpr (hy'.imp_right (fun h => h.trans (hu'.resolve_left hne).symm))
  have even : EvenAt J := by
    intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  have link : LinksAll (hit (G := G) (S := S)) := by
    intro f hf
    apply coloring_constant (S := S) ⟨_,(a 1).property⟩ connected f
    intro s x
    exact hf (point s x) _ x (point_step s x).symm rfl
  have two : AtMostTwo J := by
    let C := Obs (fun x => byTag (a x) x) (fun x => byTag (b x) x)
    have iff : ∀ f, f ∈ C ↔ Respects J f := by
      intro f
      constructor
      · intro hf e x y hx hy
        have hxy := point_pair e.1 (ord _) x y ((sub e x hx).trans (sub e y hy).symm)
        rcases hxy with h|h
        · rw [h]
        rw [h]
        rcases hx with rfl|rfl
        · exact ((mem_obs.mp hf).1 x).symm
        · exact ((mem_obs.mp hf).2 x).symm
      · intro h
        refine mem_obs.mpr ⟨?_,?_⟩ <;> intro x
        · apply h (point (a x) x) _ x _ (.inl rfl)
          exact .inl (by rw [sa]; exact point_step _ _)
        · apply h (point (b x) x) _ x _ (.inr rfl)
          exact .inr (by rw [sb]; exact point_step _ _)
    have add : ∀ f ∈ C, f + 1 ∈ C := by
      intro f hf
      apply (iff _).mpr
      intro e x y hx hy
      exact congrArg (· + 1) ((iff _).mp hf e x y hx hy)
    obtain ⟨p,hp,hc⟩ := control_of_card C ((iff _).mpr (fun _ _ _ _ _ => rfl))
      ((iff _).mpr (fun _ _ _ _ _ => rfl)) add count
    exact ⟨p,(iff _).mp hp,fun f hf => hc f ((iff _).mpr hf)⟩
  exact path_of_atMostTwo hit J pt_covers sub sat pairs even link two _ hit_adj

/-- On each alternating a,b-cycle choose the a- or b-matching.
The other fixed color c joins those edges. Even two components suffice. -/
theorem turns (a b c : S) (ac : a ≠ c) (bc : b ≠ c)
    (ord : ∀ s : S, orderOf (s : G) = 2)
    (connected : (gGraph G S).Connected)
    (s : G → Bool) (hs : Locks (byTag a) (byTag b) s)
    (count : (Obs (byTag c) (choosePair (byTag a) (byTag b) s)).card ≤ 4) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let m := fun x => if s x then a else b
  apply path_of_cover (fun _ => c) m _ ord (fun _ => rfl) _ connected
  · have eq : (fun x => byTag (m x) x) = choosePair (byTag a) (byTag b) s := by
      ext x
      cases t : s x <;> simp [m,choosePair,t]
    rw [eq]
    exact count
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open Module LinearMap
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

namespace Surface
variable {A : Type}

/-- Binary functions constant on each cycle of a permutation. -/
def fixed (p : A → A) : Submodule Bit (A → Bit) where
  carrier := {f | ∀ x, f (p x) = f x}
  zero_mem' := fun _ => rfl
  add_mem' := fun {_ _} hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := fun c _ hf x => congrArg (c • ·) (hf x)

theorem mem_fixed (p : A → A) (f : A → Bit) : f ∈ fixed p ↔ ∀ x, f (p x) = f x := Iff.rfl

variable [Fintype A]

def pairing (A : Type) [Fintype A] : BilinForm Bit (A → Bit) :=
  LinearMap.mk₂ Bit (fun (f g : A → Bit) => ∑ x, f x * g x)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_assoc])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm])

theorem pairing_ker : (pairing A).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext x
  have h : ∑ y, f y * (if y = x then 1 else 0) = (0 : Bit) :=
    LinearMap.congr_fun hf (fun y => if y = x then 1 else 0)
  simpa using h

theorem pair_zero {p : A → A} (hp : Swap p) {f g : A → Bit}
    (hf : f ∈ fixed p) (hg : g ∈ fixed p) : pairing A f g = 0 :=
  sum_swap hp (g := fun x => f x * g x) (fun x =>
    congrArg₂ (· * ·) ((mem_fixed _ _).mp hf x) ((mem_fixed _ _).mp hg x))

/-- The three pairs of a triple of fixed-point-free involutions define three
families of alternating circuits.  Their total size satisfies the surface Euler
inequality, with two units of slack per common component. -/
theorem euler_bound {p q r : A → A} (hp : Swap p) (hq : Swap q) (hr : Swap r) :
    2 * (finrank Bit (fixed p ⊓ fixed q : Submodule Bit (A → Bit)) +
         finrank Bit (fixed p ⊓ fixed r : Submodule Bit (A → Bit)) +
         finrank Bit (fixed q ⊓ fixed r : Submodule Bit (A → Bit))) ≤
      Fintype.card A + 4 * finrank Bit (fixed p ⊓ fixed q ⊓ fixed r : Submodule Bit (A → Bit)) := by
  let P := fixed p ⊓ fixed q
  let Q := fixed p ⊓ fixed r
  let R := fixed q ⊓ fixed r
  let L := P ⊔ Q ⊔ R
  have iso : L ≤ (pairing A).orthogonal L := by
    intro f hf
    apply BilinForm.mem_orthogonal_iff.mpr
    intro g hg
    obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨x',hx',z',hz',rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨u',hu',v',hv',rfl⟩ := Submodule.mem_sup.mp hx'
    simp only [map_add,LinearMap.add_apply]
    rw [pair_zero hp hu'.1 hu.1,pair_zero hp hu'.1 hv.1,pair_zero hq hu'.2 hz.1,
        pair_zero hp hv'.1 hu.1,pair_zero hp hv'.1 hv.1,pair_zero hr hv'.2 hz.2,
        pair_zero hq hz'.1 hu.2,pair_zero hr hz'.2 hv.2,pair_zero hr hz'.2 hz.2]
    simp
  have lo := Submodule.finrank_mono iso
  have hi := BilinForm.finrank_add_finrank_orthogonal' (B := pairing A) L
  rw [pairing_ker,inf_bot_eq,finrank_bot,Module.finrank_pi] at hi
  have a := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have b := Submodule.finrank_sup_add_finrank_inf_eq (P ⊔ Q) R
  have e : P ⊓ Q ≤ fixed p ⊓ fixed q ⊓ fixed r :=
    le_inf inf_le_left (inf_le_right.trans inf_le_right)
  have f : (P ⊔ Q) ⊓ R ≤ fixed p ⊓ fixed q ⊓ fixed r := by
    have le : P ⊔ Q ≤ fixed p := sup_le inf_le_left inf_le_left
    exact le_inf (le_inf (inf_le_left.trans le) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)
  have := Submodule.finrank_mono e
  have := Submodule.finrank_mono f
  change 2 * (finrank Bit P + finrank Bit Q + finrank Bit R) ≤ _
  change finrank Bit L + _ = _ at b
  omega

theorem card_obs (p q : A → A) :
    (Obs p q).card = 2 ^ finrank Bit (fixed p ⊓ fixed q : Submodule Bit (A → Bit)) := by
  let e : (Obs p q) ≃ (fixed p ⊓ fixed q : Submodule Bit (A → Bit)) :=
    { toFun := fun f => ⟨f.val,mem_obs.mp f.property⟩
      invFun := fun f => ⟨f.val,mem_obs.mpr f.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq := Fintype.card_congr e
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := Bit),ZMod.card] at eq
  exact eq

end Surface
end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Surface
open Module LinearMap
open scoped Classical
noncomputable section

variable {G : Type} [Group G]

def step (a : G) : G → G := (a * ·)

theorem by_inv {x : G} (hx : orderOf x = 2) : x * x = 1 := by
  rw [← pow_two,← hx,pow_orderOf_eq_one]

def orbit (a b : G) (x y : G) : Prop :=
  ∃ z ∈ Subgroup.zpowers (a * b), y = z*x ∨ y = a*(z*x)

def chosen (a b : G) (T : Finset G) (y : G) : Prop :=
  ∃ x ∈ T, orbit a b x y

theorem on_a {a b : G} {T : Finset G} (ha : orderOf a = 2) {y : G} :
    chosen a b T (a * y) ↔ chosen a b T y := by
  have keep : ∀u, chosen a b T u → chosen a b T (a * u) := by
    rintro u ⟨x,hx,z,hz,rfl|rfl⟩
    · exact ⟨x,hx,z,hz,Or.inr rfl⟩
    exact ⟨x,hx,z,hz,Or.inl (by rw [← mul_assoc,by_inv ha,one_mul])⟩
  exact ⟨fun h => by simpa [← mul_assoc,by_inv ha] using keep _ h,keep _⟩

theorem orbit_on_b {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    {x y : G} (h : orbit a b x y) : orbit a b x (b*y) := by
  let R := Subgroup.zpowers (a * b)
  have r : a * b ∈ R := Subgroup.mem_zpowers _
  have s : b * a ∈ R := by
    rw [show b*a = (a*b)⁻¹ from inv_eq_of_mul_eq_one_left
      (by rw [mul_assoc, ← mul_assoc a,by_inv ha,one_mul,by_inv hb]) |>.symm]
    exact R.inv_mem r
  rcases h with ⟨z,hz,rfl|rfl⟩
  · exact ⟨_,R.mul_mem r hz,Or.inr (by simp only [← mul_assoc,by_inv ha,one_mul])⟩
  exact ⟨_,R.mul_mem s hz,Or.inl (by simp only [mul_assoc])⟩

theorem on_b {a b : G} {T : Finset G} (ha : orderOf a = 2) (hb : orderOf b = 2) {y : G} :
    chosen a b T (b * y) ↔ chosen a b T y := by
  have keep : ∀u, chosen a b T u → chosen a b T (b * u) := by
    rintro u ⟨x,hx,e⟩
    exact ⟨x,hx,orbit_on_b ha hb e⟩
  exact ⟨fun h => by simpa [← mul_assoc,by_inv hb] using keep _ h,keep _⟩

def policy (a b : G) (T : Finset G) (y : G) := decide (¬chosen a b T y)

theorem locked {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (T : Finset G) :
    Locks (step a) (step b) (policy a b T) := by
  intro y
  simp only [policy,step,on_a ha,on_b ha hb,and_self]

def turn (a b : G) (T : Finset G) := choosePair (step a) (step b) (policy a b T)

theorem turn_in {a b : G} {T : Finset G} {y : G} (h : chosen a b T y) :
    turn a b T y = b*y := by simp [turn,choosePair,policy,h,step]

theorem turn_out {a b : G} {T : Finset G} {y : G} (h : ¬chosen a b T y) :
    turn a b T y = a*y := by simp [turn,choosePair,policy,h,step]

theorem turn_char [Finite G] {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    {T : Finset G} {f : G → Bit} (fa : f ∈ fixed (step a)) :
    f ∈ fixed (turn a b T) ↔
      ∀x ∈ T, ∀z ∈ Subgroup.zpowers (a * b), f (z*x) = f x := by
  have fa' : ∀y, f (a*y) = f y := fa
  rw [mem_fixed]
  constructor
  · intro ht x hx z hz
    obtain ⟨n,rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hz)
    clear hz
    induction n with
    | zero => simp
    | succ n ih =>
      have h : chosen a b T ((a*b)^n * x) :=
        ⟨x,hx,_,(Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) n,Or.inl rfl⟩
      rw [pow_succ',mul_assoc,mul_assoc,fa',← turn_in h,ht,ih]
  · intro eq y
    by_cases h : chosen a b T y
    · rw [turn_in h]
      obtain ⟨x,hx,e⟩ := h
      have fix : ∀u, orbit a b x u → f u = f x := by
        rintro u ⟨z,hz,rfl|rfl⟩
        · exact eq x hx z hz
        exact (fa' _).trans (eq x hx z hz)
      exact (fix _ (orbit_on_b ha hb e)).trans (fix _ e).symm
    rw [turn_out h,fa']

variable [Fintype G]

theorem index_le (K : Subgroup G) {a c : G} (ha : a ∈ K) (hc : c ∈ K) :
    K.index ≤ finrank Bit (fixed (step a) ⊓ fixed (step c) : Submodule Bit (G → Bit)) := by
  let _ := Fintype.ofFinite (G ⧸ K)
  let π := fun x : G => (↑x⁻¹ : G ⧸ K)
  have eq (b : G) (hb : b ∈ K) (x : G) : π (b*x) = π x := by
    apply QuotientGroup.eq.mpr
    simpa using hb
  let F : ((G ⧸ K) → Bit) →ₗ[Bit] (fixed (step a) ⊓ fixed (step c) : Submodule Bit (G → Bit)) :=
    { toFun := fun f => ⟨fun x => f (π x),fun x => congrArg f (eq a ha x),
        fun x => congrArg f (eq c hc x)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective F := by
    intro f g h
    funext y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    have e : f (π x⁻¹) = g (π x⁻¹) := congrFun (congrArg Subtype.val h) x⁻¹
    simpa [π] using e
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card] at lo
  exact lo

theorem half_le {a : G} (ha : orderOf a = 2) :
    Fintype.card G ≤ 2 * finrank Bit (fixed (step a)) := by
  let H := Subgroup.zpowers a
  have lo := index_le H (Subgroup.mem_zpowers a) (Subgroup.mem_zpowers a)
  rw [inf_idem] at lo
  have hi := H.index_mul_card
  rw [Nat.card_zpowers,ha,Nat.card_eq_fintype_card] at hi
  omega

theorem turn_rank {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (T : Finset G) :
    Fintype.card G ≤ 2 * (finrank Bit (fixed (step a) ⊓ fixed (turn a b T) :
      Submodule Bit (G → Bit)) + T.card * (orderOf (a * b) - 1)) := by
  let R := Subgroup.zpowers (a * b)
  let H := fixed (step a)
  let M := H ⊓ fixed (turn a b T)
  let _ := Fintype.ofFinite R
  let I := T × {z : R // z ≠ 1}
  have eq : Fintype.card I = T.card * (orderOf (a * b) - 1) := by
    have e : Fintype.card {z : R // z ≠ 1} = orderOf (a*b) - 1 := by
      rw [Fintype.card_subtype_compl (fun z : R => z = 1),← Nat.card_eq_fintype_card,
        Nat.card_zpowers]
      simp
    rw [Fintype.card_prod,Fintype.card_coe,e]
  let F : H →ₗ[Bit] (I → Bit) :=
    { toFun := fun f u => f.val (u.2.val.val * u.1.val) - f.val u.1.val
      map_add' := by intros; funext; simp only [Submodule.coe_add,Pi.add_apply]; abel
      map_smul' := by intros; funext; simp [mul_sub] }
  have le : ∀u : H, u ∈ F.ker → u.val ∈ M := by
    intro u hu
    refine ⟨u.property,(turn_char ha hb u.property).mpr ?_⟩
    intro x hx z hz
    by_cases h : z = 1
    · rw [h,one_mul]
    exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hu)
      ((⟨x,hx⟩,⟨⟨z,hz⟩,fun e => h (congrArg Subtype.val e)⟩) : I))
  let J : F.ker →ₗ[Bit] M := (H.subtype.comp F.ker.subtype).codRestrict M
    (fun u => le u.val u.property)
  have inj : Function.Injective J := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : M => z.val) e))
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  have aux := F.finrank_range_add_finrank_ker
  have hi := F.range.finrank_le
  rw [Module.finrank_pi,eq] at hi
  change Fintype.card G ≤ 2 * (finrank Bit M + _)
  have := half_le ha
  change Fintype.card G ≤ 2 * finrank Bit H at this
  omega

end
end Gillibert.Clique.Surface
end

section
namespace Gillibert.Clique
open Module LinearMap OMA.S_gillibert_ggraph_lovasz
open scoped Classical Pointwise
noncomputable section

namespace Surface
variable {G : Type} [Group G]

def base (a c : G) : Subgroup G := Subgroup.zpowers a ⊔ Subgroup.zpowers c

/-- The selected alternating a,b cycles join the a,c cycles to a family
of components, each containing at least one of the marked elements. -/
def Joined (a b c : G) (T D : Finset G) : Prop :=
  ∀ U : Set G, (D : Set G) ⊆ U →
    (∀ k ∈ base a c, ∀ x ∈ U, k*x ∈ U) →
    (∀ t ∈ T, ∀ z ∈ Subgroup.zpowers (a*b), ∀ w ∈ Subgroup.zpowers (a*b),
      z*t ∈ U → w*t ∈ U) → U = Set.univ

theorem base_keep {a c : G} {f : G → Bit}
    (fa : f ∈ fixed (step a)) (fc : f ∈ fixed (step c)) :
    ∀ k ∈ base a c, ∀ x, f (k*x) = f x := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x, f (g*x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro u v hu hv x
        rw [mul_assoc,hu _,hv _]
      inv_mem' := by
        intro u hu x
        simpa using (hu (u⁻¹*x)).symm }
  have le : base a c ≤ L :=
    sup_le (Subgroup.zpowers_le.mpr fa) (Subgroup.zpowers_le.mpr fc)
  exact fun _ hk => le hk

variable [Fintype G]

theorem joined_rank {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    {T D : Finset G} (con : Joined a b c T D) :
    finrank Bit (fixed (step a) ⊓ fixed (step c) ⊓ fixed (turn a b T) :
      Submodule Bit (G → Bit)) ≤ D.card := by
  let L := fixed (step a) ⊓ fixed (step c) ⊓ fixed (turn a b T)
  let F : L →ₗ[Bit] (D → Bit) :=
    { toFun := fun f x => f.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective F := by
    intro f g e
    let U : Set G := {x | f.val x = g.val x}
    have eq : U = Set.univ := by
      apply con
      · intro x hx
        exact congrFun e ⟨x,hx⟩
      · intro k hk x hx
        change f.val (k*x) = g.val (k*x)
        rw [base_keep f.property.1.1 f.property.1.2 k hk x,
            base_keep g.property.1.1 g.property.1.2 k hk x]
        exact hx
      · intro t ht z hz w hw h
        have hf := (turn_char ha hb f.property.1.1).mp f.property.2 t ht
        have hg := (turn_char ha hb g.property.1.1).mp g.property.2 t ht
        change f.val (z*t) = g.val (z*t) at h
        change f.val (w*t) = g.val (w*t)
        rw [hf z hz,hg z hz] at h
        rw [hf w hw,hg w hw,h]
    exact Subtype.ext (funext fun x => show x ∈ U by rw [eq]; exact Set.mem_univ _)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_pi,Fintype.card_coe] at this

theorem index_base (a c : G) :
    (base a c).index ≤ finrank Bit (fixed (step a) ⊓ fixed (step c) :
      Submodule Bit (G → Bit)) :=
  index_le _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers a))
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))

theorem count {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    (pa : Swap (step a)) (pb : Swap (step b)) (pc : Swap (step c))
    {T D : Finset G} (con : Joined a b c T D)
    (small : T.card * (orderOf (a*b) - 1) + 2 * D.card ≤ (base a c).index + 2) :
    (Obs (step c) (turn a b T)).card ≤ 4 := by
  rw [card_obs]
  refine Nat.pow_le_pow_right (by decide : 0 < 2) (show _ ≤ 2 from ?_)
  have e := euler_bound pa pc (show Swap (turn a b T) from
    swap_of_locks pa pb (locked ha hb T))
  have p := index_base a c
  have q := turn_rank ha hb T
  have j := joined_rank ha hb con
  omega

end Surface

open Surface
variable {G : Type} [Group G] [Fintype G] {S : Set G}

/-- A family of alternating cycles which joins enough components with at
most one redundant incidence yields a spanning trail in the line graph. -/
theorem surface_tags (hc : (gGraph G S).Connected)
    (a b c : S) (ac : a ≠ c) (bc : b ≠ c)
    (ord : ∀ t : S, orderOf (t : G) = 2)
    (T D : Finset G) (con : Joined (a:G) b c T D)
    (small : T.card * (orderOf ((a:G)*b) - 1) + 2 * D.card ≤ (base (a:G) c).index + 2) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian :=
  turns a b c ac bc ord hc _ (locked (ord a) (ord b) T)
    (count (ord a) (ord b) (swap_tag a (ord a)) (swap_tag b (ord b))
      (swap_tag c (ord c)) con small)



end
end Gillibert.Clique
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
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

section
variable {E A : Type} [Finite E] (H : E → A → Prop) (Γ : SimpleGraph E)
  (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j)

def twoHere (U : Set E) (x y : A) :=
  ∃ e ∈ U, ∀ z, H e z ↔ z = x ∨ z = y

include adj in
theorem point_order (x : A) (l : List A) (U : Set E)
    (nd : (x::l).Nodup) (chain : (x::l).IsChain (twoHere H U))
    (cover : ∀ e ∈ U, ∃ z ∈ x::l, H e z) :
    ∃ w : List E, w.Nodup ∧ w.IsChain Γ.Adj ∧ (∀ e, e ∈ w ↔ e ∈ U) ∧
      ∀ e ∈ w.head?, H e x := by
  induction l generalizing x U with
  | nil =>
    let w := U.toFinite.toFinset.toList
    have mem (e : E) : e ∈ w ↔ e ∈ U := by simp [w]
    have atx (e : E) (he : e ∈ w) : H e x := by
      obtain ⟨z,hz,h⟩ := cover e ((mem e).mp he)
      simpa using List.mem_singleton.mp hz ▸ h
    have wn : w.Nodup := Finset.nodup_toList _
    refine ⟨w,wn,?_,mem,fun e he => atx e (List.mem_of_mem_head? he)⟩
    exact (show w.Pairwise (· ≠ ·) from wn).isChain.imp_of_mem_imp
      (fun a b ha hb => adj x a b (atx a ha) (atx b hb))
  | cons y l ih =>
    obtain ⟨e,he,h⟩ := chain.rel
    let B := {u | u ∈ U ∧ H u x}
    let D := {u | u ∈ U ∧ ¬H u x}
    let p := (B.toFinite.toFinset.erase e).toList ++ [e]
    have ep : e ∈ B := ⟨he,(h x).mpr (.inl rfl)⟩
    have pn : p.Nodup := by
      simp [p,List.nodup_append,Finset.nodup_toList]
      exact fun _ h _ => h
    have pm (i : E) : i ∈ p ↔ i ∈ B := by
      by_cases ie : i = e
      · simp [ie,p,ep]
      · simp [p,ie]
    have pt : p.getLast? = some e := by simp [p]
    have pc : p.IsChain Γ.Adj := (show p.Pairwise (· ≠ ·) from pn).isChain.imp_of_mem_imp
      (fun a b ha hb => adj x a b ((pm a).mp ha).2 ((pm b).mp hb).2)
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    have ch : (y::l).IsChain (twoHere H D) := by
      apply chain.of_cons.imp_of_mem_imp
      rintro a b ha hb ⟨i,hi,ihit⟩
      refine ⟨i,⟨hi,?_⟩,ihit⟩
      intro hx
      rcases (ihit x).mp hx with rfl|rfl <;> contradiction
    have cv (i : E) (hi : i ∈ D) : ∃ z ∈ y::l, H i z := by
      obtain ⟨z,hz,k⟩ := cover i hi.1
      exact ⟨z,(List.mem_cons.mp hz).resolve_left (fun f => hi.2 (f ▸ k)),k⟩
    obtain ⟨q,qn,qc,qm,qh⟩ := ih y D nt ch cv
    refine ⟨p++q,List.nodup_append.mpr ⟨pn,qn,?_⟩,pc.append qc ?_,?_,?_⟩
    · rintro a ha b hb rfl
      exact ((qm a).mp hb).2 ((pm a).mp ha).2
    · intro a ha b hb
      simp only [pt,Option.mem_def,Option.some.injEq] at ha
      subst a
      apply adj y e b ((h y).mpr (.inr rfl)) (qh _ hb)
      exact fun eq => ((qm b).mp (List.mem_of_mem_head? hb)).2 (eq ▸ ep.2)
    · intro i
      rw [List.mem_append,pm,qm]
      simp only [B,D,Set.mem_ofPred_eq]
      tauto
    · intro i hi
      have pn' : p ≠ [] := List.ne_nil_of_mem ((pm e).mpr ep)
      have hd : i ∈ p.head? := by
        cases hp : p with
        | nil => exact (pn' hp).elim
        | cons a t => rw [hp] at hi; exact hi
      exact ((pm i).mp (List.mem_of_mem_head? hd)).2

end

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- A Hamilton path in the underlying Cayley graph lifts through the
order-two labels. Any extra tagged cosets can be inserted at their
first meeting point. -/
theorem path_of_involution_lists (T : Set G) (sub : T ⊆ S)
    (ord : ∀ t ∈ T, orderOf t = 2) (path : Core.Lists T Set.univ) (hs : S.Nonempty) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (G := G) (S := S)
  obtain ⟨l,nd,ch,mem⟩ := path
  have all (x : G) : x ∈ l := (mem x).mpr (Set.mem_univ _)
  cases l with
  | nil => exact (List.not_mem_nil (all 1)).elim
  | cons x l =>
    have st : (x::l).IsChain (twoHere hit (Set.univ : Set (Vertex G S))) := by
      apply ch.imp
      rintro a b ⟨t,ht,rfl⟩
      let s : S := ⟨t,sub ht⟩
      refine ⟨point s a,Set.mem_univ _,?_⟩
      intro z
      change point s z = point s a ↔ z = a ∨ z = (s:G)*a
      constructor
      · exact fun hz => point_pair s (ord _ ht) a z hz.symm
      · rintro (rfl|rfl)
        · rfl
        · exact (point_step s a).symm
    obtain ⟨w,wn,wc,wm,_⟩ := point_order hit (gGraph G S) hit_adj x l Set.univ nd st
      (fun e _ => by obtain ⟨z,hz⟩ := pt_covers e; exact ⟨z,all z,hz⟩)
    have cover (e : Vertex G S) : e ∈ w := (wm e).mpr (Set.mem_univ _)
    obtain ⟨s,h⟩ := hs
    exact path_of_order w (List.ne_nil_of_mem (cover (point ⟨s,h⟩ 1))) wc wn cover


end
end Gillibert.Clique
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

variable {G : Type} [Group G] {C X : Set G} {H J : Subgroup G} {l w : List G}

/-- A list of representatives for distinct left cosets of H in X. -/
structure Rows (X : Set G) (H : Subgroup G) (l : List G) : Prop where
  separate : l.Pairwise (fun x y => x⁻¹*y ∉ H)
  inside : ∀ x ∈ l, x ∈ X
  cover : ∀ x ∈ X, ∃ y ∈ l, y⁻¹*x ∈ H

theorem Rows.nodup (r : Rows X H l) : l.Nodup := by
  apply r.separate.imp
  intro x y he e
  apply he
  simp [e]

theorem Rows.mem (r : Rows X ⊥ l) (x : G) : x ∈ l ↔ x ∈ X := by
  refine ⟨r.inside x,fun hx => ?_⟩
  obtain ⟨y,hy,h⟩ := r.cover x hx
  rwa [← inv_mul_eq_one.mp (Subgroup.mem_bot.mp h)]

/-- Concatenation of the translates of l by successive entries in w. -/
def repeatRows (l w : List G) : List G := w.flatMap (fun x => l.map (· * x))

theorem mem_repeatRows {x : G} :
    x ∈ repeatRows l w ↔ ∃ z ∈ w, ∃ y ∈ l, y*z = x := by
  simp [repeatRows]

theorem Rows.repeatRows (r : Rows X H l) (s : Rows (H : Set G) J w)
    (jk : J ≤ H) (stable : ∀ x ∈ X, ∀ h ∈ H, x*h ∈ X) :
    Rows X J (Two.repeatRows l w) where
  separate := by
    refine List.pairwise_flatMap.mpr ⟨?_,s.separate.imp_of_mem ?_⟩
    · intro z hz
      have zh : z ∈ H := s.inside _ hz
      apply List.pairwise_map.mpr
      refine r.separate.imp ?_
      intro x y h e
      apply h
      simpa [mul_assoc] using H.mul_mem (H.mul_mem zh (jk e)) (H.inv_mem zh)
    · intro a b ha hb h x hx y hy he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have ah : a ∈ H := s.inside _ ha
      have bh : b ∈ H := s.inside _ hb
      have e : u⁻¹*v ∈ H := by
        simpa [mul_assoc] using H.mul_mem (H.mul_mem ah (jk he)) (H.inv_mem bh)
      have eq : u = v := by
        let : Std.Symm (fun x y : G => x⁻¹*y ∉ H) :=
          ⟨fun _ _ h t => h (by simpa using H.inv_mem t)⟩
        by_contra ne
        exact r.separate.forall hu hv ne e
      subst v
      exact h (by simpa [mul_assoc] using he)
  inside := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := mem_repeatRows.mp hx
    exact stable y (r.inside y hy) z (s.inside z hz)
  cover := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := r.cover x hx
    obtain ⟨z,hz,hzy⟩ := s.cover _ hyx
    exact ⟨y*z,mem_repeatRows.mpr ⟨z,hz,y,hy,rfl⟩,by simpa [mul_assoc] using hzy⟩

theorem repeat_head {a u : G} (ha : l.head? = some a) (hu : w.head? = some u) :
    (repeatRows l w).head? = some (a*u) := by
  cases w with
  | nil => simp at hu
  | cons z zs =>
    simp at hu
    subst z
    rw [repeatRows,List.flatMap_cons,List.head?_append,List.head?_map,ha]
    rfl

theorem repeat_last {b v : G} (hb : l.getLast? = some b) (hv : w.getLast? = some v) :
    (repeatRows l w).getLast? = some (b*v) := by
  rw [← List.head?_reverse] at hv
  rw [repeatRows,List.getLast?_flatMap]
  cases h : w.reverse with
  | nil => simp [h] at hv
  | cons z zs =>
    simp [h] at hv
    subst z
    simp [hb]

theorem repeat_chain {R : G → G → Prop}
    (act : ∀ {x y}, R x y → ∀ z, R (x*z) (y*z))
    (chain : l.IsChain R) {a b : G} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (links : ∀ c ∈ C, R b (a*c)) (steps : w.IsChain (Core.Step C)) :
    (repeatRows l w).IsChain R := by
  induction w with
  | nil => simp [repeatRows]
  | cons x w ih =>
    change ((l.map (· * x)) ++ repeatRows l w).IsChain R
    apply List.isChain_append.mpr
    refine ⟨?_,ih steps.of_cons,?_⟩
    · rw [List.isChain_map]
      exact chain.imp (fun {_ _} h => act h x)
    intro p hp q hq
    cases w with
    | nil => simp [repeatRows] at hq
    | cons y w =>
      simp only [List.getLast?_map,hb,Option.map_some,Option.mem_def,Option.some.injEq] at hp
      have h := repeat_head ha (show (y::w).head? = some y from rfl)
      simp only [h,Option.mem_def,Option.some.injEq] at hq
      subst p q
      obtain ⟨c,hc,rfl⟩ := steps.rel
      rw [← mul_assoc]
      exact act (links c hc) x

theorem step_action {x y : G} (h : Core.Step C x y) (z : G) : Core.Step C (x*z) (y*z) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,hc,mul_assoc _ _ _⟩

theorem join_action {S : Set G} {s : S} {x y : G} (h : Core.CanJoin s x y) (z : G) :
    Core.CanJoin s (x*z) (y*z) := by
  obtain ⟨t,ne,e⟩ := h
  refine ⟨t,ne,(Core.adj_product _ _ _ _).mpr ⟨ne.symm,?_⟩⟩
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact ((Core.adj_product _ _ _ _).mp e).2

/-- A directed Cayley path in H can order the translates of a common seed. -/
theorem path_of_seed {S : Set G} [Finite S] [Nontrivial S]
    (s : S) (tr : Core.Transversal S X)
    (stable : ∀ x ∈ X, ∀ h ∈ H, x*h ∈ X) (r : Rows X H l)
    (chain : l.IsChain (Core.CanJoin s))
    {a b : G} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (links : ∀ c ∈ C, Core.CanJoin s b (a*c)) (path : Core.Lists C H) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨w,nd,ch,m⟩ := path
  have rw : Rows (H : Set G) ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (m x).mp,fun x hx => ⟨x,(m x).mpr hx,by simp⟩⟩
    intro x y ne eq
    exact ne (inv_mul_eq_one.mp (Subgroup.mem_bot.mp eq))
  have p := r.repeatRows rw bot_le stable
  exact Core.lift_blocks s tr _ p.nodup (repeat_chain join_action chain ha hb links ch) p.mem

end Gillibert.Two
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two Gillibert.Core Gillibert.Clique.Surface
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G]

def Segment (C U : Set G) (z : G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Core.Step C) ∧ (∀ x, x ∈ l ↔ x ∈ U) ∧
    l.head? = some 1 ∧ l.getLast? = some z

theorem segment_step {C : Set G} {H : Subgroup G} {b c : G}
    (path : Segment C H b) (hc : c ∈ C) (n : ℕ)
    (diff : ∀ i j : ℕ, i < j → j < n+1 → (c*b)^j * ((c*b)^i)⁻¹ ∉ H) :
    Segment C ((H : Set G) * (Set.range fun i : Fin (n+1) => (c*b)^i.val)) (b*(c*b)^n) := by
  obtain ⟨l,nd,ch,mem,hd,tl⟩ := path
  let d := c*b
  let w := (List.range (n+1)).map (d ^ ·)
  have link : w.IsChain (Core.Step ({d} : Set G)) := by
    rw [show w = (List.range (n+1)).map (d ^ ·) from rfl, List.isChain_map]
    exact (List.isChain_range _ _).mpr (fun i _ => ⟨d,rfl,pow_succ' _ _⟩)
  have hdw : w.head? = some 1 := by simp [w,List.head?_range]
  have tlw : w.getLast? = some (d^n) := by simp [w,List.getLast?_range]
  refine ⟨repeatRows l w,?_,repeat_chain step_action ch hd tl ?_ link,?_,
    by simpa using repeat_head hd hdw,repeat_last tl tlw⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun z _ => nd.map (Equiv.mulRight z).injective,?_⟩
    unfold w
    apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j _ hj lt x hx y hy eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    apply diff i j lt (List.mem_range.mp hj)
    have h := H.mul_mem (H.inv_mem ((mem v).mp hv)) ((mem u).mp hu)
    have e : d^j * (d^i)⁻¹ = v⁻¹*u := by
      calc
        _ = v⁻¹*(v*d^j)*(d^i)⁻¹ := by rw [inv_mul_cancel_left]
        _ = _ := by rw [← eq,mul_assoc,mul_inv_cancel_right]
    exact e.symm ▸ h
  · rintro _ rfl
    exact ⟨c,hc,one_mul _⟩
  · intro x
    rw [mem_repeatRows]
    constructor
    · rintro ⟨z,hz,y,hy,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact ⟨y,(mem y).mp hy,_,⟨⟨i,List.mem_range.mp hi⟩,rfl⟩,rfl⟩
    · rintro ⟨y,hy,z,⟨i,rfl⟩,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,y,(mem y).mpr hy,rfl⟩

variable [Finite G]

theorem path_of_factor {C : Set G} {H : Subgroup G} {b c : G}
    (path : Segment C H b) (hc : c ∈ C)
    (full : (H : Set G) * (Subgroup.zpowers (c*b) : Set G) = Set.univ) :
    Core.Lists C Set.univ := by
  let d := c*b
  let X := Quotient (QuotientGroup.rightRel H)
  let π := fun i : ℕ => Quotient.mk (QuotientGroup.rightRel H) (d^i)
  have onto : Function.Surjective π := by
    intro x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep x
    obtain ⟨h,hh,z,hz,rfl⟩ := (show y ∈ (H : Set G) * (Subgroup.zpowers d : Set G)
        by rw [show (H : Set G) * (Subgroup.zpowers d : Set G) = Set.univ from full]; trivial)
    obtain ⟨i,rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hz)
    exact ⟨i,(Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using hh))).symm⟩
  have act : ∀i j k, π i = π j → π (i+k) = π (j+k) := by
    intro i j k e
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [pow_add,pow_add,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  have : Nonempty X := ⟨π 0⟩
  let n := Nat.card X - 1
  have len : n + 1 = Nat.card X := Nat.sub_add_cancel Nat.card_pos
  have bij := orbit_bijective π onto act len
  have diff : ∀i j, i < j → j < n+1 → d^j * (d^i)⁻¹ ∉ H := by
    intro i j lt hj h
    have e : π i = π j := Quotient.sound (QuotientGroup.rightRel_apply.mpr h)
    exact lt.ne (congrArg Fin.val (bij.injective (a₁ := ⟨i,lt.trans hj⟩) (a₂ := ⟨j,hj⟩) e))
  obtain ⟨l,nd,ch,mem,_⟩ := segment_step path hc n diff
  refine ⟨l,nd,ch,fun x => ⟨fun _ => Set.mem_univ _,fun _ => (mem x).mpr ?_⟩⟩
  obtain ⟨i,e⟩ := bij.surjective (Quotient.mk _ x)
  exact ⟨x*(d^i.val)⁻¹,QuotientGroup.rightRel_apply.mp (Quotient.exact e),
    _,⟨i,rfl⟩,inv_mul_cancel_right _ _⟩

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface
open scoped Classical Pointwise
noncomputable section

namespace Strip
variable {G : Type} [Group G] [Finite G]

theorem two_mem {a x : G} (ha : orderOf a = 2) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · intro hx
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hx)
    rw [Finset.mem_range,ha] at hi
    interval_cases i <;> simp [← e]
  · rintro (rfl|rfl)
    · exact (Subgroup.zpowers _).one_mem
    exact Subgroup.mem_zpowers _

omit [Finite G] in
theorem two_nontrivial {a : G} (ha : orderOf a = 2) : a ≠ 1 :=
  fun h => by rw [h,orderOf_one] at ha; contradiction

theorem out {a c : G} (ha : orderOf a = 2) (hc : orderOf c = 2) :
    c ∉ Subgroup.zpowers (a*c) := by
  intro h
  have eq : a*c * c = c * (a*c) := by
    obtain ⟨n,e⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr h)
    simpa only [e] using (Commute.refl (a*c)).pow_right n |>.eq
  have ac : a*c = c*a := mul_right_cancel (by simpa only [mul_assoc] using eq)
  have short : (a*c)^2 = 1 := by
    rw [pow_two,mul_assoc,← mul_assoc c,← ac,mul_assoc a,by_inv hc,mul_one,by_inv ha]
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
  rw [Finset.mem_range] at hi
  have bound := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.mpr short)
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact two_nontrivial hc (by simpa using e.symm)
  exact two_nontrivial ha (mul_right_cancel (by simpa using e : a*c = 1*c))

theorem base_mul {a c : G} (ha : orderOf a = 2) (hc : orderOf c = 2) :
    (base a c : Set G) = (Subgroup.zpowers c : Set G) * (Subgroup.zpowers (a*c) : Set G) := by
  let R := Subgroup.zpowers (a*c)
  let H := Subgroup.zpowers c
  have r : a*c ∈ R := Subgroup.mem_zpowers _
  have s : c*a ∈ R := by
    have e : c*a = (a*c)⁻¹ := (inv_eq_of_mul_eq_one_left
      (by rw [mul_assoc, ← mul_assoc a,by_inv ha,one_mul,by_inv hc])).symm
    rw [e]
    exact R.inv_mem r
  apply Set.Subset.antisymm
  · rw [base,sup_comm]
    refine cover_of_closed (H := H) ⟨1,H.one_mem,1,R.one_mem,one_mul _⟩ ?_ ?_
    · rintro y hy x ⟨w,hw,z,hz,rfl⟩
      exact ⟨y*w,H.mul_mem hy hw,z,hz,mul_assoc _ _ _⟩
    · rintro x ⟨w,hw,z,hz,rfl⟩
      rcases (two_mem hc).mp hw with rfl|rfl
      · exact ⟨c,Subgroup.mem_zpowers _,_,R.mul_mem s hz,
          by simp only [← mul_assoc,by_inv hc,one_mul]⟩
      exact ⟨1,H.one_mem,_,R.mul_mem r hz,by simp only [one_mul,mul_assoc]⟩
  · have hc' : H ≤ base a c := le_sup_right
    have hr : R ≤ base a c := Subgroup.zpowers_le.mpr ((base a c).mul_mem
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (hc' (Subgroup.mem_zpowers _)))
    rintro x ⟨u,hu,v,hv,rfl⟩
    exact (base a c).mul_mem (hc' hu) (hr hv)

theorem alternating {C : Set G} {a c : G} (ha : orderOf a = 2) (hc : orderOf c = 2)
    (ma : a ∈ C) (mc : c ∈ C) : Segment C (base a c) a := by
  have start : Segment C (Subgroup.zpowers c) c := by
    refine ⟨[1,c],by simp [Ne.symm (two_nontrivial hc)],?_,?_,rfl,rfl⟩
    · exact List.isChain_cons_cons.mpr ⟨⟨c,mc,(mul_one c).symm⟩,by simp⟩
    intro x
    simp [two_mem hc]
  let n := orderOf (a*c) - 1
  have len : n + 1 = orderOf (a*c) := Nat.sub_add_cancel (orderOf_pos _)
  let R := Subgroup.zpowers (a*c)
  have diff : ∀ i j : ℕ, i < j → j < n+1 → (a*c)^j * ((a*c)^i)⁻¹ ∉ Subgroup.zpowers c := by
    intro i j lt hj h
    rw [len] at hj
    rcases (two_mem hc).mp h with e|e
    · exact lt.ne (pow_injOn_Iio_orderOf (x := a*c) (lt.trans hj) hj
        (mul_inv_eq_one.mp e).symm)
    have ct : c ∈ R := by
      rw [← e]
      exact R.mul_mem (R.pow_mem (Subgroup.mem_zpowers _) j)
        (R.inv_mem (R.pow_mem (Subgroup.mem_zpowers _) i))
    exact out ha hc ct
  have cover : Set.range (fun i : Fin (n+1) => (a*c)^i.val) = (R : Set G) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact R.pow_mem (Subgroup.mem_zpowers _) _
    · intro hx
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hx)
      exact ⟨⟨i,by rw [len];exact Finset.mem_range.mp hi⟩,e⟩
  have fin : c*(a*c)^n = a := by
    apply mul_left_cancel (a := a)
    rw [← mul_assoc,← pow_succ',len,pow_orderOf_eq_one,by_inv ha]
  have p := segment_step start ma n diff
  rw [cover,fin,← base_mul ha hc] at p
  exact p

end Strip

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- A cyclic product of two alternating systems yields a Hamilton path on G. -/
theorem dihedral_lists (a b c : S) (ord : ∀ s : S, orderOf (s:G) = 2)
    (prod : (base (a:G) c : Set G) * (Subgroup.zpowers ((b:G)*a) : Set G) = Set.univ) :
    Core.Lists S Set.univ :=
  Strip.path_of_factor (Strip.alternating (ord a) (ord c) a.property c.property) b.property prod

theorem dihedral_tags (a b c : S) (ord : ∀ s : S, orderOf (s:G) = 2)
    (prod : (base (a:G) c : Set G) * (Subgroup.zpowers ((b:G)*a) : Set G) = Set.univ) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian :=
  path_of_involution_lists S (Set.Subset.refl _) (fun x hx => ord ⟨x,hx⟩)
    (dihedral_lists a b c ord prod) ⟨a,a.property⟩



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem inv_of_order_two {a : G} (ha : orderOf a = 2) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_left (by_inv ha)

theorem base_rotation {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) :
    a ∈ Subgroup.normalizer (Subgroup.zpowers (b*a) : Set G) := by
  have inv : MulAut.conj a (b*a) = (b*a)⁻¹ := by
    rw [MulAut.conj_apply,mul_inv_rev,inv_of_order_two ha,inv_of_order_two hb,
      mul_assoc,mul_assoc,by_inv ha,mul_one]
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
  simp only [MonoidHom.coe_coe,inv,Subgroup.zpowers_inv]

variable [Finite G]

theorem normalized_lists (hc : (gGraph G S).Connected)
    (a b c : S) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (normal : (c:G) ∈ Subgroup.normalizer (Subgroup.zpowers ((b:G)*a) : Set G) ∨
      (b:G) ∈ Subgroup.normalizer (base (a:G) c : Set G)) :
    Core.Lists S Set.univ := by
  let R := Subgroup.zpowers ((b:G)*a)
  let H := base (a:G) c
  have ha : (a:G) ∈ H := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hc' : (c:G) ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have top : H ⊔ R = ⊤ := by
    have p : H ≤ H ⊔ R := le_sup_left
    have q : R ≤ H ⊔ R := le_sup_right
    apply generated_by (S := S) ⟨_,a.2⟩ hc
    intro x hx
    change (⟨x,hx⟩ : S).val ∈ H ⊔ R
    rcases all ⟨x,hx⟩ with e|e|e
    · exact (congrArg Subtype.val e).symm ▸ p ha
    · have h : (b:G) ∈ H ⊔ R := by
        simpa [mul_assoc,by_inv (ord a)] using
          (H ⊔ R).mul_mem (q (Subgroup.mem_zpowers _)) (p ha)
      exact (congrArg Subtype.val e).symm ▸ h
    · exact (congrArg Subtype.val e).symm ▸ p hc'
  apply dihedral_lists a b c ord
  rcases normal with h|h
  · have le : H ≤ Subgroup.normalizer (R : Set G) := sup_le
      (Subgroup.zpowers_le.mpr (base_rotation (ord a) (ord b))) (Subgroup.zpowers_le.mpr h)
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right H R le,top]
    rfl
  · have le : R ≤ Subgroup.normalizer (H : Set G) :=
      Subgroup.zpowers_le.mpr ((Subgroup.normalizer _).mul_mem h (Subgroup.le_normalizer ha))
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left H R le,top]
    rfl

theorem commuting_rotation_lists (hc : (gGraph G S).Connected)
    (a b c : S) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (cm : Commute (c:G) ((b:G)*a)) :
    Core.Lists S Set.univ := by
  apply normalized_lists hc a b c all ord
  left
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
  simp [MulAut.conj_apply,cm.eq]




end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] {S : Set G} {D : Subgroup G} {R : A → A → Prop}

/-- Rows are disjoint right cosets with a state-dependent choice of which endpoint to use. -/
structure Stages (S : Set G) (D : Subgroup G) (R : A → A → Prop)
    (row valid : A → Set G) : Prop where
  cover : ∀ g, ∃ a, g ∈ row a
  disjoint : ∀ a b g, g ∈ row a → g ∈ row b → a = b
  start : ∀ a, ∃ x, x ∈ valid a
  eq : ∀ a x, x ∈ valid a → ∀g, g ∈ row a ↔ g*x⁻¹ ∈ D
  last : ∃ b, Segment S D b
  leg : ∀ a x, x ∈ valid a → ∀ b, R a b →
    ∃ z, Segment S D z ∧ ∃ c ∈ S, c*(z*x) ∈ valid b

variable {row valid : A → Set G}

theorem Stages.segment (q : Stages S D R row valid) {a : A} {x z : G} (hx : x ∈ valid a)
    (hz : Segment S D z) :
    ∃ l : List G, l.Nodup ∧ l.IsChain (Core.Step S) ∧ (∀ g, g ∈ l ↔ g ∈ row a) ∧
      l.head? = some x ∧ l.getLast? = some (z*x) := by
  obtain ⟨l,nd,ch,mem,hd,tl⟩ := hz
  refine ⟨l.map (·*x),nd.map (Equiv.mulRight x).injective,?_,?_,by simp [hd],by simp [tl]⟩
  · rw [List.isChain_map]
    exact ch.imp (fun {_ _} h => step_action h x)
  intro g
  rw [List.mem_map,q.eq a x hx]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using (mem y).mp hy
  exact fun h => ⟨g*x⁻¹,(mem _).mpr h,inv_mul_cancel_right _ _⟩

theorem Stages.expand (q : Stages S D R row valid)
    {a : A} {l : List A} (nd : (a::l).Nodup) (ch : (a::l).IsChain R)
    {x : G} (hx : x ∈ valid a) :
    ∃ m : List G, m.Nodup ∧ m.IsChain (Core.Step S) ∧
      (∀g, g ∈ m ↔ ∃ b ∈ a::l, g ∈ row b) ∧ m.head? = some x := by
  induction l generalizing a x with
  | nil =>
    obtain ⟨z,hz⟩ := q.last
    obtain ⟨m,n,c,m',h,_⟩ := q.segment hx hz
    exact ⟨m,n,c,by simpa using m',h⟩
  | cons b l ih =>
    obtain ⟨z,hz,c,hc,next⟩ := q.leg a x hx b ch.rel
    obtain ⟨m,mn,mc,mm,mh,mt⟩ := q.segment hx hz
    obtain ⟨n,nn,nc,nm,nh⟩ := ih nd.of_cons ch.of_cons next
    refine ⟨m++n,?_,mc.append nc ?_,?_,by rw [List.head?_append,mh];rfl⟩
    · refine List.nodup_append.mpr ⟨mn,nn,?_⟩
      intro g hg h hh e
      subst h
      obtain ⟨v,hv,hg'⟩ := (nm g).mp hh
      exact nd.notMem ((q.disjoint a v g ((mm _).mp hg) hg').symm ▸ hv)
    · intro u hu v hv
      simp only [mt,nh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact ⟨c,hc,rfl⟩
    intro g
    simp [mm,nm]

theorem Stages.lists (q : Stages S D R row valid)
    {l : List A} (nd : l.Nodup) (ch : l.IsChain R) (all : ∀a, a ∈ l) :
    Core.Lists S Set.univ := by
  cases l with
  | nil =>
    obtain ⟨a,_⟩ := q.cover 1
    exact (List.not_mem_nil (all a)).elim
  | cons a l =>
    obtain ⟨x,hx⟩ := q.start a
    obtain ⟨m,mn,mc,mm,_⟩ := q.expand nd ch hx
    refine ⟨m,mn,mc,fun g => ⟨fun _ => Set.mem_univ _,fun _ => (mm _).mpr ?_⟩⟩
    obtain ⟨b,hb⟩ := q.cover g
    exact ⟨b,all b,hb⟩

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] [Group A] {S : Set G} {D X : Subgroup G} {U : Set G}

def Blocks (U : Set G) (π : X →* A) (a : A) : Set G :=
  { g | ∃ d ∈ U, ∃ z : X, π z = a ∧ g = d*z }

theorem blocks_eq {π : X →* A}
    (ker : ∀ z : X, π z = 1 ↔ (z:G) ∈ D)
    {x : G} {a : A} (hx : x ∈ Blocks D π a) (g : G) :
    g ∈ Blocks D π a ↔ g*x⁻¹ ∈ D := by
  obtain ⟨d,hd,z,rfl,rfl⟩ := hx
  constructor
  · rintro ⟨e,he,w,eq,rfl⟩
    have h : (w:G)*(z:G)⁻¹ ∈ D := (ker (w*z⁻¹)).mp (by rw [map_mul,map_inv,eq,mul_inv_cancel])
    simpa [mul_assoc] using D.mul_mem he (D.mul_mem h (D.inv_mem hd))
  intro h
  exact ⟨_,D.mul_mem h hd,z,rfl,by simp [mul_assoc]⟩

theorem rolling {π : X →* A} {T : Set X}
    (onto : Function.Surjective π) (ker : ∀ z : X, π z = 1 ↔ (z:G) ∈ D)
    (everything : (D : Set G) * (X : Set G) = Set.univ) (inside : U ⊆ D) (one : 1 ∈ U)
    (last : ∃ b, Segment S D b)
    (move : ∀ d ∈ U, ∀ z ∈ T, ∃ b, Segment S D b ∧ ∃ c ∈ S, ∃ d' ∈ U, c*(b*d) = d'*z.val)
    (path : Core.Lists (π '' T) Set.univ) :
    Core.Lists S Set.univ := by
  have q : Stages S D (Core.Step (π '' T)) (Blocks D π) (Blocks U π) := by
    refine ⟨?_,?_,?_,?_,last,?_⟩
    · intro g
      obtain ⟨d,hd,z,hz,rfl⟩ := (show g ∈ (D:Set G)*(X:Set G) by rw [everything]; trivial)
      exact ⟨π ⟨z,hz⟩,d,hd,⟨z,hz⟩,rfl,rfl⟩
    · rintro a b _ ⟨d,hd,z,rfl,rfl⟩ ⟨e,he,w,rfl,eq⟩
      have h : (z:G)*(w:G)⁻¹ ∈ D := by
        have h' : (z:G)*(w:G)⁻¹ = d⁻¹*e := by
          calc
            _ = d⁻¹*(d*(z:G))*(w:G)⁻¹ := by simp
            _ = _ := by rw [eq,mul_assoc,mul_inv_cancel_right]
        exact h'.symm ▸ D.mul_mem (D.inv_mem hd) he
      have := (ker (z*w⁻¹)).mpr h
      rw [map_mul,map_inv] at this
      exact mul_inv_eq_one.mp this
    · intro a
      obtain ⟨z,rfl⟩ := onto a
      exact ⟨_,1,one,z,rfl,rfl⟩
    · rintro a _ ⟨d,hd,z,rfl,rfl⟩ g
      exact blocks_eq ker ⟨d,inside hd,z,rfl,rfl⟩ g
    · rintro a _ ⟨d,hd,w,rfl,rfl⟩ b ⟨_,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨u,hu,c,hc,e,he,eq⟩ := move d hd z hz
      exact ⟨u,hu,c,hc,e,he,z*w,map_mul _ _ _,by simpa [mul_assoc] using congrArg (·*(w:G)) eq⟩
  obtain ⟨_,nd,ch,m⟩ := path
  exact q.lists nd ch (fun a => (m a).mpr trivial)

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] {S J U : Set G} {D : Subgroup G} {R : A → A → Prop} {b x z : G}

def Hits (J : Set G) (b : G) (l : List G) (g : G) :=
  g ∈ l ∨ g ∈ J ∧ b*g ∈ l

def Gate (S J : Set G) (b : G) (U : Set G) (x z : G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Core.Step S) ∧ (∀g ∈ l, g ∈ U) ∧
    (∀g ∈ U, Hits J b l g) ∧ l.head? = some x ∧ l.getLast? = some z

structure Pruned (S J : Set G) (b : G) (R : A → A → Prop)
    (row valid : A → Set G) : Prop where
  disjoint : ∀ a d g, g ∈ row a → g ∈ row d → a = d
  last : ∀ a x, x ∈ valid a → ∃ z, Gate S J b (row a) x z
  leg : ∀ a d, R a d → ∀x ∈ valid a,
    ∃ z, Gate S J b (row a) x z ∧ ∃ c ∈ S, c*z ∈ valid d

variable {row valid : A → Set G}

theorem Pruned.expand (q : Pruned S J b R row valid)
    {a : A} {l : List A} (nd : (a::l).Nodup) (ch : (a::l).IsChain R)
    {x : G} (hx : x ∈ valid a) :
    ∃ m : List G, m.Nodup ∧ m.IsChain (Core.Step S) ∧
      (∀g ∈ m, ∃ d ∈ a::l, g ∈ row d) ∧
      (∀d ∈ a::l, ∀g ∈ row d, Hits J b m g) ∧ m.head? = some x := by
  induction l generalizing a x with
  | nil =>
    obtain ⟨_,m,n,c,m',g,h,_⟩ := q.last a x hx
    exact ⟨m,n,c,by simpa using m',by simpa using g,h⟩
  | cons d l ih =>
    obtain ⟨z,⟨m,mn,mc,mm,mv,mh,mt⟩,c,hc,next⟩ := q.leg a d ch.rel x hx
    obtain ⟨n,nn,nc,nm,nv,nh⟩ := ih nd.of_cons ch.of_cons next
    refine ⟨m++n,?_,mc.append nc ?_,?_,?_,by rw [List.head?_append,mh];rfl⟩
    · refine List.nodup_append.mpr ⟨mn,nn,?_⟩
      intro g hg h hh e
      subst h
      obtain ⟨v,hv,hg'⟩ := nm g hh
      exact nd.notMem ((q.disjoint a v g (mm _ hg) hg').symm ▸ hv)
    · intro u hu v hv
      simp only [mt,nh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact ⟨c,hc,rfl⟩
    · intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact ⟨a,List.mem_cons_self,mm _ h⟩
      obtain ⟨v,hv,k⟩ := nm _ h
      exact ⟨v,List.mem_cons_of_mem _ hv,k⟩
    intro v hv g hg
    rcases List.mem_cons.mp hv with rfl|h
    · have h := mv _ hg
      simp only [Hits,List.mem_append] at h ⊢
      tauto
    have h' := nv _ h _ hg
    simp only [Hits,List.mem_append] at h' ⊢
    tauto

theorem Pruned.lists (q : Pruned S J b R row valid)
    {l : List A} (nd : l.Nodup) (ch : l.IsChain R) (all : ∀a, a ∈ l)
    (cover : ∀ g, ∃ a, g ∈ row a)
    (start : ∀ a, ∃ x, x ∈ valid a) :
    ∃ m : List G, m.Nodup ∧ m.IsChain (Core.Step S) ∧ ∀ g, Hits J b m g := by
  cases l with
  | nil =>
    obtain ⟨a,_⟩ := cover 1
    exact (List.not_mem_nil (all a)).elim
  | cons a l =>
    obtain ⟨x,hx⟩ := start a
    obtain ⟨m,mn,mc,_,mv,_⟩ := q.expand nd ch hx
    refine ⟨m,mn,mc,?_⟩
    intro g
    obtain ⟨d,hd⟩ := cover g
    exact mv d (all d) g hd

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S J U V : Set G} {D : Subgroup G} {a b x z : G}

theorem shorten [Finite G] (ha : orderOf a = 2) (hb : orderOf b = 2) (ab : a ≠ b)
    (ma : a ∈ S) (mb : b ∈ S) :
    Segment S ((base a b : Set G) \ {b}) (a*b) := by
  let C := ({a,b} : Set G)
  have f : Segment C (base a b) b := by
    simpa only [base,sup_comm] using alternating hb ha (by simp [C] : b ∈ C) (by simp [C] : a ∈ C)
  obtain ⟨l,nd,ch,mem,hd,tl⟩ := f
  obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp tl
  have aw : a ∈ w :=
    (List.mem_append.mp ((mem a).mpr (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))).resolve_right
      (by simp [ab])
  have ne := List.ne_nil_of_mem aw
  let v := w.getLast ne
  have wv : w.getLast? = some v := List.getLast?_eq_some_getLast ne
  have wh : w.head? = some 1 := by
    cases w with
    | nil => contradiction
    | cons h t => exact hd
  have nz : v ≠ 1 := by
    intro e
    rw [e] at wv
    obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp wv
    have ag : a ∈ q := (List.mem_append.mp aw).resolve_right (by simp [two_nontrivial ha])
    have hq : q.head? = some 1 := by
      cases q with
      | nil => contradiction
      | cons h t => exact wh
    exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 1 (List.mem_of_mem_head? hq)
      1 (by simp) rfl
  have eq : v = a*b := by
    obtain ⟨u,hu,eq⟩ := (List.isChain_append.mp ch).2.2 v wv b rfl
    rcases (show u = a ∨ u = b from hu) with rfl|rfl
    · exact (by rw [eq,← mul_assoc,by_inv ha,one_mul])
    exact (nz (mul_left_cancel (by simpa using eq.symm : u*v = u*1))).elim
  refine ⟨w,(List.nodup_append.mp nd).1,(List.isChain_append.mp ch).1.imp ?_,?_,wh,wv.trans (congrArg _ eq)⟩
  · rintro p q ⟨u,hu,e⟩
    exact ⟨u,by rcases (show u = a ∨ u = b from hu) with rfl|rfl <;> assumption,e⟩
  intro g
  constructor
  · intro hg
    exact ⟨(mem _).mp (List.mem_append_left _ hg),(List.nodup_append.mp nd).2.2 _ hg b (by simp)⟩
  rintro ⟨h,n⟩
  exact (List.mem_append.mp ((mem _).mpr h)).resolve_right (fun k => n (List.mem_singleton.mp k))

theorem gate_of_segment (path : Segment S U z)
    (sub : U ⊆ D) (skip : (D : Set G) \ {b} ⊆ U) (bb : b*b = 1)
    (row : ∀g, g ∈ V ↔ g*x⁻¹ ∈ D) (inside : b*x ∈ J) :
    Gate S J b V x (z*x) := by
  obtain ⟨l,nd,ch,mem,hd,tl⟩ := path
  refine ⟨l.map (·*x),nd.map (Equiv.mulRight x).injective,?_,?_,?_,by simp [hd],by simp [tl]⟩
  · rw [List.isChain_map]
    exact ch.imp (fun {_ _} h => step_action h x)
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    exact (row _).mpr (by simpa using sub ((mem _).mp hu))
  intro g hg
  by_cases e : g*x⁻¹ = b
  · have e' : g = b*x := by rw [← e,inv_mul_cancel_right]
    rw [e']
    refine Or.inr ⟨inside,List.mem_map.mpr ⟨1,List.mem_of_mem_head? hd,?_⟩⟩
    rw [← mul_assoc,bb]
  exact Or.inl (List.mem_map.mpr ⟨_,(mem _).mpr (skip ⟨(row _).mp hg,e⟩),inv_mul_cancel_right g x⟩)

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Strip Gillibert.Clique.Surface Gillibert.Two
open scoped Classical
noncomputable section

inductive Exit
  | full
  | skipB
  | skipA
  deriving DecidableEq

variable {G X : Type} [Group G] {S : Set G} {a b c : G}

def Exit.leave (e : Exit) (a b x : G) : G :=
  match e with
  | full => a*x
  | skipB => a*b*x
  | skipA => b*a*x

def Exit.miss (e : Exit) (a b x y : G) : Prop :=
  match e with
  | full => False
  | skipB => y = b*x
  | skipA => y = a*x

theorem Exit.path [Finite G] (ha : orderOf a = 2) (hb : orderOf b = 2) (ab : a ≠ b)
    (ma : a ∈ S) (mb : b ∈ S) (e : Exit) (x : G) :
    ∃ l : List G, l.Nodup ∧ l.IsChain (Core.Step S) ∧
      (∀ y, y ∈ l ↔ y*x⁻¹ ∈ base a b ∧ ¬ e.miss a b x y) ∧
      l.head? = some x ∧ l.getLast? = some (e.leave a b x) := by
  let U := {z | z ∈ base a b ∧ ¬e.miss a b 1 z}
  have path : Segment S U (e.leave a b 1) := by
    unfold U
    cases e with
    | full => simpa [leave,miss] using alternating ha hb ma mb
    | skipB => simpa [leave,miss] using! shorten ha hb ab ma mb
    | skipA =>
      simpa [leave,miss,base,sup_comm] using! shorten hb ha ab.symm mb ma
  obtain ⟨l,nd,ch,m,hd,tl⟩ := path
  refine ⟨l.map (·*x),nd.map (Equiv.mulRight x).injective,?_,?_,by simp [hd],?_⟩
  · rw [List.isChain_map]
    exact ch.imp (fun {_ _} h => step_action h x)
  · intro y
    have r : e.miss a b 1 (y*x⁻¹) ↔ e.miss a b x y := by
      cases e <;> simp [miss,mul_inv_eq_iff_eq_mul]
    rw [List.mem_map,← r]
    change (∃ z ∈ l, z*x=y) ↔ y*x⁻¹ ∈ U
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using (m z).mp hz
    exact fun h => ⟨_,(m _).mpr h,inv_mul_cancel_right y x⟩
  cases e <;> simp [tl,leave]

theorem flat_chain {Y : Type} {R : Y → Y → Prop} (l : X → List Y)
    (p q : X → Y) (ch : ∀ i, (l i).IsChain R)
    (hd : ∀ i, (l i).head? = some (p i)) (tl : ∀ i, (l i).getLast? = some (q i))
    {w : List X} (steps : w.IsChain (fun i j => R (q i) (p j))) :
    (w.flatMap l).IsChain R := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.flatMap_cons]
    apply (ch i).append (ih steps.of_cons)
    intro x hx y hy
    cases w with
    | nil => simp at hy
    | cons j w =>
      simp only [List.flatMap_cons,List.head?_append,tl,hd,Option.mem_def] at hx hy
      have ex : q i = x := Option.some.inj hx
      have ey : p j = y := Option.some.inj hy
      rw [← ex,← ey]
      exact steps.rel

theorem ordered [Finite G] (ha : orderOf a = 2) (hb : orderOf b = 2) (ab : a ≠ b)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (p : X → G) (e : X → Exit) {w : List X} (nd : w.Nodup) (all : ∀i, i ∈ w)
    (ch : w.IsChain (fun i j => c*((e i).leave a b (p i)) = p j))
    (cover : ∀ g, ∃i, g*(p i)⁻¹ ∈ base a b)
    (apart : ∀ i j, p i*(p j)⁻¹ ∈ base a b → i = j) :
    ∃ l : List G, l.Nodup ∧ l.IsChain (Core.Step S) ∧
      ∀g ∉ l, ∃i, (e i).miss a b (p i) g := by
  choose L n t m h z using fun i => Exit.path ha hb ab ma mb (e i) (p i)
  refine ⟨w.flatMap L,?_,flat_chain L p (fun i => (e i).leave a b (p i)) t h z
    (ch.imp (fun {_ _} e => ⟨c,mc,e.symm⟩)),?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => n i,List.Pairwise.imp ?_ nd⟩
    intro i j ne g hg u hu eq
    subst u
    apply ne
    apply apart
    have x := ((m i g).mp hg).1
    have y := ((m j g).mp hu).1
    simpa [mul_assoc] using (base a b).mul_mem ((base a b).inv_mem x) y
  intro g ng
  obtain ⟨i,hi⟩ := cover g
  exact ⟨i,by
    by_contra no
    exact ng (List.mem_flatMap.mpr ⟨i,all i,(m i g).mpr ⟨hi,no⟩⟩)⟩

end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Strip Gillibert.Clique.Surface Gillibert.Two
open scoped Classical
noncomputable section

def schedule (m n : ℕ) : List ((Fin m × Fin n) × Bool) :=
  (List.ofFn finProdFinEquiv.symm).flatMap (fun x => [(x,false),(x,true)])

theorem scheduled {m n : ℕ} (i : (Fin m × Fin n) × Bool) :
    i ∈ schedule m n := by
  apply List.mem_flatMap.mpr
  refine ⟨i.1,List.mem_ofFn.mpr ⟨_,finProdFinEquiv.symm_apply_apply _⟩,?_⟩
  rcases i with ⟨x,b⟩
  cases b <;> simp

theorem schedule_nd {m n : ℕ} : (schedule m n).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by change [_,_].Nodup; simp,?_⟩
  have p := List.nodup_ofFn_ofInjective (f := (finProdFinEquiv (m := m) (n := n)).symm)
    (Equiv.injective _)
  apply List.Pairwise.imp _ p
  intro i j ne x hx y hy e
  simp at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [ne] at e

theorem schedule_chain {m n : ℕ} (hn : 0 < n)
    {R : ((Fin m × Fin n) × Bool) → ((Fin m × Fin n) × Bool) → Prop}
    (pair : ∀ i, R (i,false) (i,true))
    (step : ∀ i j k, j.val+1 = k.val → R ((i,j),true) ((i,k),false))
    (wrap : ∀ i j t z, i.val+1 = j.val → t.val+1=n → z.val=0 →
      R ((i,t),true) ((j,z),false)) :
    (schedule m n).IsChain R := by
  unfold schedule
  apply flat_chain _ (fun i => (i,false)) (fun i => (i,true))
    (fun i => List.isChain_cons_cons.mpr ⟨pair i,by simp⟩)
    (fun _ => rfl) (fun _ => rfl)
  apply List.isChain_ofFn.mpr
  intro i hi
  rw [finProdFinEquiv_symm_apply,finProdFinEquiv_symm_apply]
  by_cases e : n ∣ i+1
  · apply wrap
    · exact (Nat.succ_div_of_dvd e).symm
    · exact end_residue hn e
    exact Nat.mod_eq_zero_of_dvd e
  have eq : (⟨i+1,hi⟩ : Fin (m*n)).divNat = (⟨i,by omega⟩ : Fin (m*n)).divNat := by
    apply Fin.ext
    change (i+1)/n = i/n
    rw [Nat.succ_div,if_neg e,Nat.add_zero]
  rw [eq]
  apply step
  change i%n + 1 = (i+1)%n
  rw [residue_next hn,if_neg e]

variable {G : Type} [Group G] [Finite G] {S : Set G}

theorem dominated (ord : ∀s : S, orderOf (s:G) = 2) (hs : S.Nonempty)
    {l : List G} (nd : l.Nodup) (ch : l.IsChain (Core.Step S))
    (hitall : ∀s : S, ∀g ∉ l, (s:G)*g ∈ l) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (G := G) (S := S)
  have cover (e : Vertex G S) : ∃ z ∈ l, hit e z := by
    obtain ⟨z,hz⟩ := pt_covers e
    by_cases h : z ∈ l
    · exact ⟨_,h,hz⟩
    exact ⟨_,hitall e.1 z h,(point_step e.1 z).symm.trans hz⟩
  obtain ⟨t,ht⟩ := hs
  cases l with
  | nil =>
    obtain ⟨z,h,_⟩ := cover (point ⟨t,ht⟩ 1)
    exact (List.not_mem_nil h).elim
  | cons x l =>
    have st : (x::l).IsChain (twoHere hit (Set.univ : Set (Vertex G S))) := by
      apply ch.imp
      rintro a b ⟨s,h,rfl⟩
      let u : S := ⟨s,h⟩
      refine ⟨point u a,Set.mem_univ _,?_⟩
      intro z
      change point u z = point u a ↔ z = a ∨ z = (u:G)*a
      constructor
      · exact fun hz => point_pair u (ord u) a z hz.symm
      rintro (rfl|rfl)
      · rfl
      exact (point_step u a).symm
    obtain ⟨w,wn,wc,wm,_⟩ := point_order hit (gGraph G S) hit_adj x l Set.univ nd st
      (fun e _ => cover e)
    have all (e : Vertex G S) : e ∈ w := (wm e).mpr (Set.mem_univ _)
    exact path_of_order w (List.ne_nil_of_mem (all (point ⟨t,ht⟩ 1))) wc wn all

end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G]

structure Model (d : System A) (a b c : G) where
  ha : orderOf a = 2
  hb : orderOf b = 2
  hc : orderOf c = 2
  ab : a ≠ b
  ι : A → G
  zero : ι 0 = 1
  add : ∀u v, ι (u+v) = ι u * ι v
  alpha : ∀u, c*a*ι u = ι (d.α u)*(c*a)
  beta : ∀u, b*ι u = ι (d.β u)*b
  P : ι d.P = (a*b)^2
  Q : ι d.Q = c*a*(c*a)
  Z : c*a*b = b*(c*a)*ι d.Z
  inD : ∀t, ι t ∈ base a b ↔ t ∈ d.K0
  spans : ∀g, ∃t, g*(ι t)⁻¹ ∈ base a b ∨ g*(ι t*(c*a))⁻¹ ∈ base a b
  line : Subgroup G
  lineD : base a b ≤ line
  lineM : ∀t, ι t ∈ line
  cross : c*a ∉ line
  band : Subgroup G
  bandB : b ∈ band
  bandX : c*a ∈ band
  bandM : ∀t, ι t ∈ band
  opposite : c ∉ band

namespace Model

variable {a b c : G} {d : System A} (m : Model d a b c)

theorem neg (u : A) : m.ι (-u) = (m.ι u)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [← m.add,neg_add_cancel,m.zero]) |>.symm

theorem sub (u v : A) : m.ι (u-v) = m.ι u * (m.ι v)⁻¹ := by
  rw [sub_eq_add_neg,m.add,m.neg]

theorem minusB : c*(b*a) = c*a*b*m.ι (-d.P) := by
  rw [m.neg,m.P,pow_two]
  simp only [mul_inv_rev,inv_of_order_two m.ha,inv_of_order_two m.hb]
  calc
    _ = c*a*b*((a*b)⁻¹*(a*b)⁻¹) := by
      rw [mul_assoc c a b,mul_assoc c (a*b),← mul_assoc (a*b),mul_inv_cancel,one_mul,
        mul_inv_rev,inv_of_order_two m.ha,inv_of_order_two m.hb]
    _ = _ := by rw [mul_inv_rev,inv_of_order_two m.ha,inv_of_order_two m.hb]

def evenStem (d : System A) (k s : ℕ) :=
  d.evenLabel k s - if s = 0 then 0 else d.shift k

def useB (d : System A) (s : ℕ) : Prop := s ≠ 0 ∧ ¬down d.L (s-1)

def g (k s : ℕ) := (if useB d s then b else 1) * m.ι (evenStem d k s)
def h (k s : ℕ) := (if down d.L s then 1 else b) * (c*a) * m.ι (d.oddStem k s)

def evenExit (d : System A) (k s : ℕ) :=
  if s = 0 ∧ down d.J k then Exit.skipA
  else if (useB d s ↔ ¬down d.L s) then Exit.full else Exit.skipB

def oddExit (d : System A) (k s : ℕ) :=
  if s+1 = d.I*d.L then (if down d.J k then Exit.skipA else Exit.skipB) else Exit.full

theorem g_zero (k : ℕ) : m.g k 0 = m.ι (d.B k) := by
  simp [g,useB,evenStem,System.evenLabel,System.phase]

theorem g_mem (k s : ℕ) : m.g k s ∈ m.band := by
  apply m.band.mul_mem _ (m.bandM _)
  split
  · exact m.bandB
  exact m.band.one_mem

theorem h_mem (k s : ℕ) : m.h k s ∈ m.band := by
  apply m.band.mul_mem _ (m.bandM _)
  apply m.band.mul_mem _ m.bandX
  split
  · exact m.band.one_mem
  exact m.bandB

theorem next_pair (k s : ℕ) : c*((evenExit d k s).leave a b (m.g k s)) = m.h k s := by
  by_cases z : s = 0
  · subst s
    rw [m.g_zero]
    by_cases f : down d.J k
    · simp only [evenExit,h,not_down_zero,if_false,true_and,if_pos f,Exit.leave]
      rw [← mul_assoc,m.minusB,m.Z]
      simp only [System.oddStem,System.evenLabel,System.phase,sweep_zero,add_zero,
        System.pinch,not_down_zero,if_false,System.shift,if_pos f]
      rw [show d.B k + d.Z - d.P = d.Z + (-d.P + d.B k) by abel]
      simp only [m.add,mul_assoc]
    simp only [evenExit,useB,h,not_down_zero,f,false_and,true_and,ne_eq,not_true_eq_false,
      iff_true,not_false_eq_true,if_false,Exit.leave]
    rw [← mul_assoc,← mul_assoc,m.Z]
    simp only [System.oddStem,System.evenLabel,System.phase,sweep_zero,add_zero,
      System.pinch,not_down_zero,if_false,System.shift,f,sub_zero]
    rw [add_comm,m.add]
    simp only [mul_assoc]
  have o : d.oddStem k s = d.pinch s + evenStem d k s := by
    simp only [System.oddStem,evenStem,if_neg z]
    abel
  have r : c*((evenExit d k s).leave a b (m.g k s)) =
      (c*a)*(if down d.L s then 1 else b)*m.ι (evenStem d k s) := by
    by_cases u : useB d s <;> by_cases p : down d.L s <;>
      simp [evenExit,z,u,p,Exit.leave,g,mul_assoc,by_inv m.hb,← mul_assoc b b]
  rw [r,h,o,m.add]
  by_cases p : down d.L s
  · simp [System.pinch,p,m.zero]
  simp only [System.pinch,if_neg p,m.Z,mul_assoc]

end Model
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

namespace System

variable {A : Type} [AddCommGroup A] (d : System A)

theorem last_up {s : ℕ} (e : s+1=d.I*d.L) : ¬down d.L s :=
  end_up d.L_odd (by rw [e];exact dvd_mul_left _ _)

theorem next_stem (k s : ℕ) :
    Model.evenStem d k (s+1) = d.α (d.pinch s) + d.Q + d.oddStem k s := by
  simp only [Model.evenStem, Nat.succ_ne_zero,if_false,oddStem,evenLabel,d.phase_next]
  abel

variable [Finite A]

theorem Cplus : d.C + d.V = d.I • d.V := by
  rw [C,← succ_nsmul,Nat.sub_add_cancel d.I_pos]

theorem final_stem (k : ℕ) {s : ℕ} (e : s+1=d.I*d.L) :
    d.Y + d.Q + d.oddStem k s = d.B k + d.I • d.V - d.shift k := by
  have p := d.next_stem k s
  rw [pinch,if_neg (d.last_up e),d.aZ] at p
  rw [← p,Model.evenStem,if_neg (Nat.succ_ne_zero _),evenLabel,e,d.phase_end]

theorem final_move (k : ℕ) {s : ℕ} (e : s+1=d.I*d.L) :
    d.B (k+1) = (if down d.J k then d.α d.P else 0) + d.Q + d.oddStem k s := by
  have p := d.final_stem k e
  rw [← d.Cplus,Y,shift] at p
  rw [d.B_next,d.aP]
  split <;> rename_i h
  · rw [if_pos h] at p
    rw [show d.B k = d.V-d.W + d.Q + d.oddStem k s - (d.C+d.V)+d.P by
      rw [p];abel]
    abel
  rw [if_neg h] at p
  rw [show d.B k = d.V-d.W + d.Q + d.oddStem k s - (d.C+d.V) by rw [p];abel]
  abel

end System

namespace Model

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G} {d : System A}
  (m : Model d a b c)

theorem xbx : c*a*b*(c*a) = b*m.ι (d.Y+d.Q) := by
  rw [m.Z,mul_assoc b (c*a),m.alpha,d.aZ,m.add,m.Q]
  simp only [mul_assoc]

theorem next_step (k s : ℕ) (e : s+1≠d.I*d.L) :
    c*((oddExit d k s).leave a b (m.h k s)) = m.g k (s+1) := by
  rw [oddExit,if_neg e,Exit.leave,← mul_assoc,h,g,d.next_stem]
  by_cases p : down d.L s
  · simp [p,useB,System.pinch,m.add,m.Q,mul_assoc]
  simp only [p,if_false,System.pinch,d.aZ,useB,Nat.add_sub_cancel,ne_eq,Nat.succ_ne_zero,
    not_false_eq_true,and_self,if_true,m.add]
  rw [← mul_assoc,← mul_assoc,m.xbx,m.add]
  simp only [mul_assoc]

variable [Finite A]

omit [Finite A] in
theorem minusB_b : c*a*b*m.ι (-d.P)*b = c*a*m.ι d.P := by
  rw [mul_assoc (c*a) b,m.beta,map_neg,d.bP,neg_neg,mul_assoc (c*a),mul_assoc (m.ι d.P),by_inv m.hb,mul_one]

theorem next_wrap (k : ℕ) {s : ℕ} (e : s+1=d.I*d.L) :
    c*((oddExit d k s).leave a b (m.h k s)) = m.g (k+1) 0 := by
  rw [oddExit,if_pos e,h,if_neg (d.last_up e),m.g_zero,d.final_move k e]
  split
  · rw [Exit.leave,← mul_assoc,m.minusB,← mul_assoc,← mul_assoc,m.minusB_b,
      m.alpha,m.add,m.add,m.Q]
    simp only [mul_assoc]
  rw [Exit.leave,← mul_assoc,← mul_assoc c,← mul_assoc,← mul_assoc,
    mul_assoc (c*a) b b,by_inv m.hb,mul_one,zero_add,m.add,m.Q]

abbrev Orders (d : System A) := d.Rows × Bool

def start (w : Orders d) : G :=
  if w.2 then m.h w.1.1 w.1.2 else m.g w.1.1 w.1.2

def finish (d : System A) (w : Orders d) : Exit :=
  if w.2 then oddExit d w.1.1 w.1.2 else evenExit d w.1.1 w.1.2

theorem steps : (schedule (d.H*d.J) (d.I*d.L)).IsChain
    (fun i j => c*((finish d i).leave a b (m.start i)) = m.start j) := by
  refine schedule_chain (Nat.mul_pos d.I_pos d.L_pos) (fun i => m.next_pair i.1 i.2) ?_ ?_
  · intro i j k e
    change c*((oddExit d i j).leave a b (m.h i j)) = m.g i k
    rw [← e]
    exact m.next_step i j (e ▸ k.isLt |>.ne)
  intro i j t z e h u
  change c*((oddExit d i t).leave a b (m.h i t)) = m.g j z
  rw [← e,u]
  exact m.next_wrap i h

end Model
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G]

def Same (D : Subgroup G) (x y : G) := x*y⁻¹ ∈ D

namespace Same

variable {D H : Subgroup G} {x y z : G}

theorem symm (p : Same D x y) : Same D y x := by
  simpa [Same] using D.inv_mem p

theorem trans (p : Same D x y) (q : Same D y z) : Same D x z := by
  simpa [Same,mul_assoc] using D.mul_mem p q

theorem strip (p : Same D (x*z) (y*z)) : Same D x y := by
  simpa [Same,← mul_assoc] using p

theorem right (p : Same D x y) (z : G) : Same D (x*z) (y*z) := by
  simpa [Same,← mul_assoc] using p

theorem mem (p : Same D x y) (le : D ≤ H) (hy : y ∈ H) : x ∈ H := by
  simpa using H.mul_mem (le p) hy

theorem left {u : G} (h : u ∈ D) (x : G) : Same D (u*x) x := by
  simpa [Same] using h

end Same

namespace Model

variable {a b c : G} {d : System A} (m : Model d a b c)

theorem same_iff (u v : A) :
    Same (base a b) (m.ι u) (m.ι v) ↔ u-v ∈ d.K0 := by
  rw [← m.inD,m.sub];rfl

theorem g_seat (k s : ℕ) :
    Same (base a b) (m.g k s) (m.ι (d.evenLabel k s)) := by
  apply (Same.left (D := base a b) (u := if useB d s then b else 1)
    (x := m.ι (evenStem d k s)) ?_).trans
  · rw [m.same_iff,evenStem,sub_right_comm,sub_self,zero_sub]
    apply d.K0.neg_mem
    unfold System.shift
    split
    · exact d.K0.zero_mem
    split
    · exact d.p0
    exact d.K0.zero_mem
  split
  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  exact (base a b).one_mem

theorem h_seat (k s : ℕ) :
    Same (base a b) (m.h k s) (m.ι (d.oddLabel k s)*(c*a)) := by
  rw [h,mul_assoc,m.alpha,System.oddLabel]
  apply Same.left
  split
  · exact (base a b).one_mem
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

theorem g_line (k s : ℕ) : m.g k s ∈ m.line :=
  (m.g_seat k s).mem m.lineD (m.lineM _)

theorem h_line (k s : ℕ) : m.h k s ∉ m.line := by
  intro h
  have p := (m.h_seat k s).symm.mem m.lineD h
  apply m.cross
  simpa using m.line.mul_mem (m.line.inv_mem (m.lineM (d.oddLabel k s))) p

variable [Finite A]

theorem seats (g : G) : ∃i, Same (base a b) g (m.start i) := by
  obtain ⟨t,h|h⟩ := m.spans g
  · obtain ⟨i,hi⟩ := d.even_chart.full t (by rw [d.top];trivial)
    exact ⟨(i,false),(Same.trans h ((m.same_iff _ _).mpr hi)).trans (m.g_seat _ _).symm⟩
  obtain ⟨i,hi⟩ := d.odd_chart.full t (by rw [d.top];trivial)
  exact ⟨(i,true),(Same.trans h (((m.same_iff _ _).mpr hi).right (c*a))).trans (m.h_seat _ _).symm⟩

theorem apart (i j : Orders d) (p : Same (base a b) (m.start i) (m.start j)) : i = j := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · have h := (m.g_seat i.1 i.2).symm.trans (p.trans (m.g_seat j.1 j.2))
    exact congrArg (·,false) (d.even_chart.apart i j ((m.same_iff _ _).mp h))
  · exact (m.h_line j.1 j.2 (p.symm.mem m.lineD (m.g_line i.1 i.2))).elim
  · exact (m.h_line i.1 i.2 (p.mem m.lineD (m.g_line j.1 j.2))).elim
  have h := (m.h_seat i.1 i.2).symm.trans (p.trans (m.h_seat j.1 j.2))
  exact congrArg (·,true) (d.odd_chart.apart i j ((m.same_iff _ _).mp h.strip))

end Model
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

namespace System

variable {A : Type} [AddCommGroup A] (d : System A)

theorem aB3 (k : ℕ) : d.α (d.B k) ∈ d.K3 := by
  simpa using d.K3.add_mem (d.le13 (d.B_odd k)) (d.K3.neg_mem (d.b3 k))

theorem down_out {k : ℕ} (f : down d.J k) : d.U ∉ d.K3 := by
  intro u
  have h := in_minus.mp (d.inv3 u)
  rw [d.bU] at h
  have z := no_double d.odd h
  have n := d.order.resolve_left (not_not.mpr z)
  simp [down,J,n,Nat.mod_one] at f

theorem last_out [Finite A] {k s : ℕ} (f : down d.J k) (e : s+1=d.I*d.L)
    (j : ℕ) : d.oddLabel j s ∉ d.K3 := by
  intro h
  have p := d.odd_adjust j s
  have t := d.K3.sub_mem h (d.le13 (d.le01 p))
  rw [sub_sub_cancel] at t
  have z := d.K3.sub_mem (d.K3.sub_mem t (d.correction3 (s%d.L))) (d.aB3 (j+1))
  rw [add_sub_cancel_right,add_sub_cancel_left] at z
  apply d.down_out f
  have r := d.phase_next s
  rw [e,d.phase_end,Q,pinch,if_neg (d.last_up e),d.aZ,Y,Z] at r
  convert d.K3.sub_mem (d.le13 (d.le01 d.I_mem)) (d.K3.add_mem z (d.le13 d.v1)) using 1
  rw [r]
  abel

end System

namespace Model

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G} {d : System A}
  (m : Model d a b c)

theorem start_band (i : Orders d) : m.start i ∈ m.band := by
  unfold start
  split
  · exact m.h_mem _ _
  exact m.g_mem _ _

theorem first_odd_seat (k : ℕ) :
    Same (base a b) (b*(c*a)*m.g k 0) (m.ι (d.α (d.B k))*(c*a)) := by
  rw [m.g_zero,mul_assoc,m.alpha]
  exact Same.left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) _

variable [Finite A]

theorem final_even_seat (k : ℕ) {s : ℕ} (e : s+1=d.I*d.L) :
    Same (base a b) (b*(c*a)*m.h k s) (m.g k 0) := by
  rw [h,if_neg (d.last_up e),m.g_zero]
  have eq : b*(c*a)*(b*(c*a)*m.ι (d.oddStem k s)) = m.ι (d.Y+d.Q+d.oddStem k s) := by
    rw [m.add,← mul_assoc (b*(c*a)),← mul_assoc (b*(c*a)) b (c*a),mul_assoc b (c*a) b,
      mul_assoc b _ (c*a),m.xbx,← mul_assoc b b,by_inv m.hb,one_mul]
  rw [eq,m.same_iff,d.final_stem k e]
  have t : d.shift k ∈ d.K0 := by
    unfold System.shift
    split
    · exact d.p0
    exact d.K0.zero_mem
  convert d.K0.sub_mem d.I_mem t using 1
  abel

theorem safe (i j : Orders d) (p : finish d i = Exit.skipA)
    (q : finish d j = Exit.skipB) (eq : m.start j = b*(c*a)*m.start i) : False := by
  rcases i with ⟨⟨k,s⟩,_|_⟩
  · change evenExit d k s = _ at p
    have e : s.val = 0 ∧ down d.J k := by
      by_contra t
      simp only [evenExit,if_neg t] at p
      split at p <;> contradiction
    change m.start j = b*(c*a)*m.g k s at eq
    rw [e.1] at eq
    have seat := m.first_odd_seat k
    rw [← eq] at seat
    rcases j with ⟨⟨l,u⟩,_|_⟩
    · have h := seat.symm.mem m.lineD (m.g_line l u)
      exact m.cross (by simpa using m.line.mul_mem (m.line.inv_mem (m.lineM (d.α (d.B k)))) h)
    change oddExit d l u = _ at q
    have t : u.val+1 = d.I*d.L := by
      by_contra h
      simp [oddExit,h] at q
    have r := (m.h_seat l u).symm.trans seat
    have h := (m.same_iff _ _).mp r.strip
    exact d.last_out e.2 t l (by simpa using d.K3.add_mem (d.le13 (d.le01 h)) (d.aB3 k))
  change oddExit d k s = _ at p
  have z : s.val+1=d.I*d.L ∧ down d.J k := by
    unfold oddExit at p
    split at p
    · split at p
      · exact ⟨‹_›,‹_›⟩
      contradiction
    contradiction
  let t : Fin (d.I*d.L) := ⟨0,Nat.mul_pos d.I_pos d.L_pos⟩
  have e : j = ((k,t),false) := by
    apply m.apart
    rw [eq]
    exact m.final_even_seat k z.1
  rw [e] at q
  change evenExit d k 0 = _ at q
  simp [evenExit,z.2] at q

end Model
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis.Model
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G} {d : System A}
  (m : Model d a b c)

theorem miss_row {i : Orders d} {g : G} (p : (finish d i).miss a b (m.start i) g) :
    Same (base a b) g (m.start i) := by
  cases h : finish d i with
  | full => rw [h] at p; contradiction
  | skipB =>
    rw [h,Exit.miss] at p
    rw [p]
    exact Same.left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) _
  | skipA =>
    rw [h,Exit.miss] at p
    rw [p]
    exact Same.left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) _

theorem a_out : a ∉ m.band := by
  intro h
  apply m.opposite
  simpa using m.band.mul_mem m.bandX (m.band.inv_mem h)

variable [Finite A]

theorem miss_near {i j : Orders d} {g s : G} (p : (finish d i).miss a b (m.start i) g)
    (q : (finish d j).miss a b (m.start j) (s*g)) (hs : s ∈ base a b)
    (ne : orderOf s = 2) : False := by
  have e : j = i := m.apart _ _
    ((m.miss_row q).symm.trans ((Same.left hs g).trans (m.miss_row p)))
  subst j
  have f : s*g = g := by
    cases t : finish d i <;> rw [t,Exit.miss] at p q
    · contradiction
    · exact q.trans p.symm
    exact q.trans p.symm
  exact two_nontrivial ne (mul_right_cancel (f.trans (one_mul g).symm))

theorem miss_c {i j : Orders d} {g : G} (p : (finish d i).miss a b (m.start i) g)
    (q : (finish d j).miss a b (m.start j) (c*g)) : False := by
  have x := m.start_band i
  have y := m.start_band j
  cases r : finish d i <;> cases t : finish d j <;> rw [r,Exit.miss] at p <;>
    rw [t,Exit.miss] at q <;> try contradiction
  · have h := m.band.mul_mem m.bandB y
    rw [← q] at h
    have hg : g ∈ m.band := p.symm ▸ m.band.mul_mem m.bandB x
    exact m.opposite (by simpa using m.band.mul_mem h (m.band.inv_mem hg))
  · apply m.safe j i t r
    rw [mul_assoc b, mul_assoc c,← q,← mul_assoc c,by_inv m.hc,one_mul,p,
      ← mul_assoc,by_inv m.hb,one_mul]
  · apply m.safe i j r t
    rw [mul_assoc b,mul_assoc c,← p,q,← mul_assoc,by_inv m.hb,one_mul]
  have h := m.band.mul_mem m.bandX x
  rw [mul_assoc,← p,q] at h
  exact m.a_out (by simpa using m.band.mul_mem h (m.band.inv_mem y))

include m in
theorem solve [Finite G] {S : Set G} (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (all : ∀s ∈ S, s = a ∨ s = b ∨ s = c)
    (ord : ∀s : S, orderOf (s:G) = 2) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨l,nd,ch,miss⟩ := ordered m.ha m.hb m.ab ma mb mc m.start (finish d) schedule_nd
    scheduled m.steps m.seats m.apart
  apply dominated ord ⟨a,ma⟩ nd ch
  intro s g ng
  by_contra ng'
  obtain ⟨i,p⟩ := miss _ ng
  obtain ⟨j,q⟩ := miss _ ng'
  rcases all s s.property with e|e|e
  · exact m.miss_near p q (by rw [e]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (ord s)
  · exact m.miss_near p q (by rw [e]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (ord s)
  rw [e] at q
  exact m.miss_c p q



end
end Gillibert.Clique.Axis.Model
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] [Group A] {S : Set G} {D X : Subgroup G} {U : Set G}

theorem comm_base {x y : G} (cm : Commute x y) : IsMulCommutative ↥(base x y) := by
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  rw [base,Subgroup.zpowers_eq_closure,Subgroup.zpowers_eq_closure,← Subgroup.closure_union,
    Subgroup.centralizer_closure,Subgroup.closure_le]
  intro a ha
  apply Subgroup.mem_centralizer_iff.mpr
  intro b hb
  simp at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · exact cm.eq
  · exact cm.symm.eq
  · rfl

theorem base_inside {x y : G} {u v : X} (b : X = base x y) (hu : (u:G) = x)
    (hv : (v:G) = y) : base u v = ⊤ := by
  apply Subgroup.map_injective X.subtype_injective
  rw [base,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
  have top := Subgroup.map_subgroupOf_eq_of_le (le_refl X)
  rw [Subgroup.subgroupOf_self] at top
  rw [top]
  exact (by change base (u:G) (v:G) = X; rw [hu,hv,b])

theorem abelian_path [Finite A] [IsMulCommutative A] {u v : A} (gen : base u v = ⊤) :
    Core.Lists ({u,v} : Set A) Set.univ := by
  change Core.Lists ({u,v} : Set A) (↑(⊤ : Subgroup A) : Set A)
  apply Core.lists_of_chain _ _ (by simp)
  intro H h
  have out : u ∉ H ∨ v ∉ H := by
    by_contra! h'
    have h'' : base u v ≤ H := sup_le (Subgroup.zpowers_le.mpr h'.1) (Subgroup.zpowers_le.mpr h'.2)
    rw [gen] at h''
    exact h.not_ge h''
  rw [Subgroup.normalizer_eq_top]
  rcases out with h|h
  · exact ⟨u,by simp,h,Subgroup.mem_top _⟩
  exact ⟨v,by simp,h,Subgroup.mem_top _⟩

theorem abelian_roll [Finite G] [IsMulCommutative X] {u v : X}
    (gen : base u v = ⊤)
    (everything : (D : Set G) * (X : Set G) = Set.univ) (inside : U ⊆ D) (one : 1 ∈ U)
    (last : ∃ b, Segment S D b)
    (move : ∀ d ∈ U, ∀ z ∈ ({u,v} : Set X),
      ∃ b, Segment S D b ∧ ∃ c ∈ S, ∃ d' ∈ U, c*(b*d) = d'*z.val) :
    Core.Lists S Set.univ := by
  let L := D.subgroupOf X
  let π := QuotientGroup.mk' L
  have onto := QuotientGroup.mk'_surjective L
  apply rolling (π := π) onto (fun z => QuotientGroup.eq_one_iff z) everything inside one last move
  have gen' : base (π u) (π v) = ⊤ := by
    rw [base,← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,← Subgroup.map_sup,
      show Subgroup.zpowers u ⊔ Subgroup.zpowers v = ⊤ from gen,Subgroup.map_top_of_surjective π onto]
  rw [Set.image_insert_eq,Set.image_singleton]
  have : IsMulCommutative (↥X ⧸ L) := by
    apply isMulCommutative_iff.mpr
    intro a b
    obtain ⟨i,rfl⟩ := onto a
    obtain ⟨j,rfl⟩ := onto b
    rw [← map_mul,← map_mul,isMulCommutative_iff.mp (inferInstance : IsMulCommutative X) i j]
  exact abelian_path gen'

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {a b c x y t : G}

def twin (x t : G) : G := t⁻¹*x*t

theorem twin_swap (cm : Commute x (t^2)) :
    MulAut.conj t x = twin x t ∧ MulAut.conj t (twin x t) = x := by
  refine ⟨?_,by simp [MulAut.conj_apply,twin,mul_assoc]⟩
  have e := cm.eq
  rw [pow_two] at e
  rw [MulAut.conj_apply,twin]
  calc
    _ = t⁻¹*(t*t*x)*t⁻¹ := by group
    _ = _ := by rw [← e];group

theorem twin_normal (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (cm : Commute (c*a) ((a*b)^2)) :
    base a b ≤ Subgroup.normalizer (base (c*a) (twin (c*a) (a*b)) : Set G) := by
  let x := c*a
  let t := a*b
  let u := twin x t
  let N := Subgroup.normalizer (base x u : Set G)
  have sw : MulAut.conj t x = u ∧ MulAut.conj t u = x := twin_swap cm
  have ht : t ∈ N := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,base,Subgroup.map_sup,
      MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    simp only [MonoidHom.coe_coe,sw.1,sw.2,sup_comm]
  have ix : MulAut.conj a x = x⁻¹ := by
    simp [MulAut.conj_apply,x,inv_of_order_two ha,inv_of_order_two hc,mul_assoc,by_inv ha]
  have it : MulAut.conj a t = t⁻¹ := by
    simp [MulAut.conj_apply,t,inv_of_order_two ha,inv_of_order_two hb,← mul_assoc,by_inv ha]
  have iu : MulAut.conj a u = u⁻¹ := by
    change MulAut.conj a (t⁻¹*x*t) = _
    rw [map_mul,map_mul,map_inv,it,ix,inv_inv,← sw.1,MulAut.conj_apply]
    group
  have h : a ∈ N := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,base,Subgroup.map_sup,
      MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    simp only [MonoidHom.coe_coe,ix,iu,Subgroup.zpowers_inv]
  exact sup_le (Subgroup.zpowers_le.mpr h) (Subgroup.zpowers_le.mpr
    (by simpa [t] using N.mul_mem (N.inv_mem h) ht : b ∈ N))

theorem twin_roll [Finite G] (cm : Commute x (t^2)) (d : G) (hd : d ∈ Subgroup.zpowers t) :
    (x*d = d*x ∧ x*(t*d) = t*d*twin x t) ∨
    (x*d = d*twin x t ∧ x*(t*d) = t*d*x) := by
  obtain ⟨n,rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hd)
  clear hd
  induction n with
  | zero =>
    left
    simp [twin,mul_assoc]
  | succ n ih =>
    have e : x*(t*(t*t^n)) = t*(t*(x*t^n)) := by
      rw [← mul_assoc t,← mul_assoc x,← pow_two,cm.eq]
      simp only [pow_two,mul_assoc]
    rw [pow_succ']
    rcases ih with ⟨p,q⟩|⟨p,q⟩
    · exact Or.inr ⟨q,by rw [e,p];simp only [mul_assoc]⟩
    exact Or.inl ⟨q,by rw [e,p];simp only [mul_assoc]⟩

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical Pointwise commutatorElement
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- Consecutive alternating rows, representing elements of a two-generator abelian quotient.
The final port on each row can be chosen to realize either generator independently. -/
theorem twin_lists (hc : (gGraph G S).Connected)
    (a b c : S) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (cm : Commute ((c:G)*a) (((a:G)*b)^2))
    (cu : Commute ((c:G)*a) (twin ((c:G)*a) ((a:G)*b))) :
    Core.Lists S Set.univ := by
  let D := base (a:G) b
  let t := (a:G)*b
  let x := (c:G)*a
  let y := twin x t
  let X := base x y
  let R := Subgroup.zpowers t
  have ha : (a:G) ∈ D := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hb : (b:G) ∈ D := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hx : x ∈ X := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hy : y ∈ X := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have prod : (D : Set G)*(X : Set G) = Set.univ := by
    have d := twin_normal (ord a) (ord b) (ord c) cm
    have top : D ⊔ X = ⊤ := by
      have ha' : (a:G) ∈ D ⊔ X := Subgroup.mem_sup_left ha
      have hb' : (b:G) ∈ D ⊔ X := Subgroup.mem_sup_left hb
      have hc' : (c:G) ∈ D ⊔ X := by
        simpa [x] using (D ⊔ X).mul_mem (Subgroup.mem_sup_right hx) ((D ⊔ X).inv_mem ha')
      apply generated_by (S := S) ⟨_,a.2⟩ hc
      intro g hg
      change (⟨g,hg⟩ : S).val ∈ D ⊔ X
      rcases all ⟨g,hg⟩ with e|e|e
      · exact (congrArg Subtype.val e).symm ▸ ha'
      · exact (congrArg Subtype.val e).symm ▸ hb'
      exact (congrArg Subtype.val e).symm ▸ hc'
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right D X d,top]
    rfl
  have sa : Segment S D (a:G) := alternating (ord a) (ord b) a.property b.property
  have sb : Segment S D (b:G) := by
    simpa only [D,base,sup_comm] using alternating (ord b) (ord a) b.property a.property
  have : IsMulCommutative X := comm_base cu
  apply abelian_roll (D := D) (X := X) (U := R) (u := ⟨x,hx⟩) (v := ⟨y,hy⟩)
    (base_inside rfl rfl rfl) prod (show R ≤ D from Subgroup.zpowers_le.mpr (D.mul_mem ha hb))
      R.one_mem ⟨_,sa⟩
  intro d hd z hz
  have td : t*d ∈ R := R.mul_mem (Subgroup.mem_zpowers _) hd
  have step : (c:G)*(b*d) = x*(t*d) := by
    unfold x t
    rw [mul_assoc (c:G),← mul_assoc (a:G),← mul_assoc (a:G),by_inv (ord a),one_mul]
  have step' : (c:G)*(a*d) = x*d := (mul_assoc _ _ _).symm
  have h := twin_roll cm d hd
  rcases h with ⟨p,q⟩|⟨p,q⟩ <;> rcases (show z = ⟨x,hx⟩ ∨ z = ⟨y,hy⟩ from hz) with rfl|rfl
  · exact ⟨_,sa,c,c.2,d,hd,step'.trans p⟩
  · exact ⟨_,sb,c,c.2,t*d,td,step.trans q⟩
  · exact ⟨_,sb,c,c.2,t*d,td,step.trans q⟩
  exact ⟨_,sa,c,c.2,d,hd,step'.trans p⟩

omit [Finite G] in
theorem square_commutator {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) :
    (a*b)^2 ∈ commutator G := by
  have h : ⁅a,b⁆ ∈ commutator G := Subgroup.commutator_mem_commutator
    (Subgroup.mem_top _) (Subgroup.mem_top _)
  simpa only [commutatorElement_def,inv_of_order_two ha,inv_of_order_two hb,pow_two,mul_assoc] using h

/-- Two colors coincide in the abelianization of a metabelian group. -/
theorem metabelian_repeat (hc : (gGraph G S).Connected)
    (a b c : S) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (met : IsMulCommutative ↥(commutator G))
    (same : (c:G)*a ∈ commutator G) :
    Core.Lists S Set.univ := by
  apply twin_lists hc a b c all ord
  · exact setLike_mul_comm same (square_commutator (ord a) (ord b))
  exact setLike_mul_comm same
    ((inferInstance : (commutator G).Normal).conj_mem' _ same _)



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical commutatorElement
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G]

theorem normal_above {H : Subgroup G} (h : commutator G ≤ H) : H.Normal := by
  refine ⟨?_⟩
  intro x hx g
  have p : ⁅g,x⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  simpa [commutatorElement_def] using H.mul_mem (h p) hx

structure Ambient (A G : Type) [AddCommGroup A] [Group G] where
  ι : A → G
  add : ∀u v, ι (u+v) = ι u * ι v
  inj : Function.Injective ι
  mem : ∀g, g ∈ commutator G ↔ ∃u, ι u = g
  τ : G → A →+ A
  conj : ∀g u, ι (τ g u) = g*ι u*g⁻¹
  odd : Odd (Nat.card A)

namespace Ambient

variable (m : Ambient A G)

theorem exists_model (G : Type) [Group G] [Finite G]
    (met : IsMulCommutative ↥(commutator G)) (card : Odd (Nat.card ↥(commutator G))) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A), Nonempty (Ambient A G) := by
  let M := commutator G
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := isMulCommutative_iff.mp met }
  let A := Additive ↥M
  let f (g : G) : A →+ A :=
    (MulEquiv.toAdditive (MulAut.conjNormal (H := M) g)).toAddMonoidHom
  refine ⟨A,inferInstance,inferInstance,⟨fun u => u.toMul.val,fun _ _ => rfl,
    fun _ _ e => Additive.toMul.injective (Subtype.ext e),?_,f,?_,?_⟩⟩
  · intro g
    exact ⟨fun h => ⟨Additive.ofMul ⟨g,h⟩,rfl⟩,fun ⟨u,e⟩ => e ▸ u.toMul.property⟩
  · intro g u
    exact MulAut.conjNormal_apply g u.toMul
  rw [Nat.card_congr (Additive.toMul : A ≃ ↥M)]
  exact card

theorem zero : m.ι 0 = 1 := by
  exact mul_left_cancel (by rw [← m.add,zero_add,mul_one] : m.ι 0 * m.ι 0 = m.ι 0 * 1)

theorem neg (u : A) : m.ι (-u) = (m.ι u)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← m.add,neg_add_cancel,m.zero])).symm

theorem mem' (u : A) : m.ι u ∈ commutator G := (m.mem _).mpr ⟨u,rfl⟩

theorem comm (u v : A) : m.ι u * m.ι v = m.ι v * m.ι u := by
  rw [← m.add,← m.add,add_comm]

theorem twist (g : G) (u : A) : g*m.ι u = m.ι (m.τ g u)*g := by
  rw [m.conj,inv_mul_cancel_right]

theorem mul (g h : G) (u : A) : m.τ (g*h) u = m.τ g (m.τ h u) := by
  apply m.inj
  simp only [m.conj,mul_inv_rev,mul_assoc]

theorem unit (u : A) : m.τ 1 u = u := by
  apply m.inj
  simp [m.conj]

theorem idle {g : G} (hg : g ∈ commutator G) (u : A) : m.τ g u = u := by
  obtain ⟨v,rfl⟩ := (m.mem g).mp hg
  apply m.inj
  rw [m.conj,m.comm,mul_inv_cancel_right]

theorem commute (g h : G) (u : A) : m.τ g (m.τ h u) = m.τ h (m.τ g u) := by
  have p : ⁅g,h⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [← m.mul,← m.mul]
  conv_lhs => rw [show g*h = ⁅g,h⁆*(h*g) by rw [commutatorElement_def];group,
    m.mul,m.idle p]

theorem invol {g : G} (hg : orderOf g = 2) (u : A) : m.τ g (m.τ g u) = u := by
  rw [← m.mul,by_inv hg,m.unit]

theorem inv_square {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    {u : A} (hu : m.ι u = (a*b)^2) :
    m.τ a u = -u ∧ m.τ b u = -u := by
  have p : MulAut.conj a (a*b) = (a*b)⁻¹ := by
    simp [MulAut.conj_apply,inv_of_order_two ha,inv_of_order_two hb,← mul_assoc,by_inv ha]
  have q : MulAut.conj b (a*b) = (a*b)⁻¹ := by
    simp [MulAut.conj_apply,inv_of_order_two ha,inv_of_order_two hb,mul_assoc,by_inv hb]
  constructor
  · apply m.inj
    rw [m.conj,m.neg,hu,← MulAut.conj_apply,map_pow,p,inv_pow]
  apply m.inj
  rw [m.conj,m.neg,hu,← MulAut.conj_apply,map_pow,q,inv_pow]

include m

theorem double_inj : Function.Injective (fun u : A => u+u) := by
  intro u v e
  have h : u-v = -(u-v) := by
    rw [eq_neg_iff_add_eq_zero]
    change u+u=v+v at e
    rw [show u-v+(u-v) = (u+u)-(v+v) by abel,e,sub_self]
  exact sub_eq_zero.mp (no_double m.odd h)

theorem half_exists [Finite A] (u : A) : ∃ v, v+v=u :=
  Finite.surjective_of_injective m.double_inj u

end Ambient

end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G]

def half (u : A) := (Nat.card A/2+1) • u

theorem half_double (odd : Odd (Nat.card A)) (u : A) : half u + half u = u := by
  rw [Nat.odd_iff] at odd
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard u)
  unfold half
  rw [← add_smul,show Nat.card A/2+1+(Nat.card A/2+1) = Nat.card A+1 by omega,
    add_smul,h,one_smul,zero_add]

theorem half_map (f : A →+ A) (u : A) : f (half u) = half (f u) := by
  simp only [half,map_nsmul]

theorem half_neg (u : A) : half (-u) = -half u := by simp only [half,smul_neg]

structure Raw (m : Ambient A G) (a b c : G) where
  ha : orderOf a = 2
  hb : orderOf b = 2
  hc : orderOf c = 2
  P : A
  Q : A
  R : A
  ip : m.ι P = (a*b)^2
  iq : m.ι Q = (c*a)^2
  ir : m.ι R = (c*b)^2

namespace Raw

variable {m : Ambient A G} {a b c : G} (p : Raw m a b c)

def make (m : Ambient A G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2) :
    Raw m a b c :=
  let hp := (m.mem _).mp (square_commutator ha hb)
  let hq := (m.mem _).mp (square_commutator hc ha)
  let hr := (m.mem _).mp (square_commutator hc hb)
  ⟨ha,hb,hc,hp.choose,hq.choose,hr.choose,hp.choose_spec,hq.choose_spec,hr.choose_spec⟩

def swap : Raw m b a c :=
  ⟨p.hb,p.ha,p.hc,-p.P,p.R,p.Q,by
    rw [m.neg,p.ip,← inv_pow,mul_inv_rev,inv_of_order_two p.ha,inv_of_order_two p.hb],
    p.ir,p.iq⟩

def Z := p.P + m.τ a p.R
def U := half (p.Q + m.τ b p.Q)
def V := p.U - p.Q
def N := half (p.R + m.τ a p.R)
def T := half (p.P - m.τ (c*a) p.P)

theorem swapU : p.swap.U = p.N := rfl
theorem swapN : p.swap.N = p.U := rfl

theorem invP : m.τ a p.P = -p.P ∧ m.τ b p.P = -p.P :=
  m.inv_square p.ha p.hb p.ip

theorem invQ : m.τ c p.Q = -p.Q ∧ m.τ a p.Q = -p.Q :=
  m.inv_square p.hc p.ha p.iq

theorem invR : m.τ c p.R = -p.R ∧ m.τ b p.R = -p.R :=
  m.inv_square p.hc p.hb p.ir

theorem aQ : m.τ (c*a) p.Q = p.Q := by rw [m.mul,p.invQ.2,map_neg,p.invQ.1,neg_neg]

theorem iZ : c*a*b = b*(c*a)*m.ι p.Z := by
  rw [Z,add_comm,m.add,m.conj,p.ip,p.ir,inv_of_order_two p.ha,pow_two,pow_two]
  simp only [mul_assoc, ← mul_assoc b b, ← mul_assoc a a, ← mul_assoc c c,
    by_inv p.ha,by_inv p.hb,by_inv p.hc,one_mul]

theorem aZ : m.τ (c*a) p.Z = m.τ (c*a) p.P - p.R := by
  rw [Z,map_add,m.mul c a (m.τ a _),m.invol p.ha,p.invR.1,sub_eq_add_neg]

theorem bQ : m.τ b p.Q = p.Q + p.Z + m.τ (c*a) p.Z := by
  apply m.inj
  have e : b*(c*a)*b = (c*a)*m.ι p.Z := by
    rw [mul_assoc b,p.iZ,← mul_assoc,← mul_assoc,by_inv p.hb,one_mul]
  rw [m.conj,p.iq,pow_two,inv_of_order_two p.hb]
  calc
    _ = (b*(c*a)*b)*(b*(c*a)*b) := by
      simp only [mul_assoc,← mul_assoc b b,by_inv p.hb,one_mul]
    _ = _ := by
      rw [e,← mul_assoc (c*a*m.ι p.Z),m.twist (c*a) p.Z,mul_assoc (m.ι _) (c*a),
        ← pow_two,← p.iq,← m.add,← m.add]
      congr 1
      abel

theorem Z_split : p.Z = p.V + (p.N+p.T) := by
  apply m.double_inj
  change p.Z+p.Z = _+_
  rw [show p.V+(p.N+p.T)+(p.V+(p.N+p.T)) =
    (p.U+p.U)-(p.Q+p.Q)+(p.N+p.N)+(p.T+p.T) by rw [V];abel]
  rw [U,N,T,half_double m.odd,half_double m.odd,half_double m.odd,p.bQ,p.aZ,Z]
  abel

theorem R_split : p.R = p.P + p.N - p.T - p.V := by
  have h : p.R + m.τ a p.R = p.N+p.N := (half_double m.odd _).symm
  have z : p.P + m.τ a p.R = p.V + (p.N+p.T) := p.Z_split
  calc
    _ = p.P + (p.R + m.τ a p.R) - (p.P+m.τ a p.R) := by abel
    _ = _ := by rw [h,z];abel

end Raw
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis.Raw
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Ambient A G} {a b c : G}
  (p : Raw m a b c)

theorem aP : m.τ (c*a) p.P = p.P-(p.T+p.T) := by
  rw [T,half_double m.odd]
  abel

theorem aU : m.τ (c*a) p.U = p.U := by
  rw [U,half_map,map_add,m.commute (c*a) b,p.aQ]

theorem bU : m.τ b p.U = p.U := by
  rw [U,half_map,map_add,m.invol p.hb,add_comm]

theorem tU : m.τ a p.U = -p.U := by
  rw [U,half_map,map_add,m.commute a b,p.invQ.2,map_neg,← half_neg]
  congr 1
  abel

theorem aV : m.τ (c*a) p.V = p.V := by rw [V,map_sub,p.aU,p.aQ]

theorem bV : m.τ b p.V = -p.V := by
  have e : p.U+p.U = p.Q+m.τ b p.Q := half_double m.odd _
  rw [V,map_sub,p.bU,show m.τ b p.Q = p.U+p.U-p.Q by rw [e];abel]
  abel

theorem tV : m.τ a p.V = -p.V := by
  rw [V,map_sub,p.tU,p.invQ.2]
  abel

theorem tN : m.τ a p.N = p.N := p.swap.bU

theorem bN : m.τ b p.N = -p.N := p.swap.tU

theorem aN : m.τ (c*a) p.N = -p.N := by
  rw [m.mul,p.tN,N,half_map,map_add,m.commute c a,p.invR.1,map_neg,← half_neg]
  congr 1
  abel

theorem bT : m.τ b p.T = -p.T := by
  rw [T,half_map,map_sub,m.commute b (c*a),p.invP.2,map_neg,← half_neg]
  congr 1
  abel

theorem tT : m.τ a p.T = -p.T := by
  rw [T,half_map,map_sub,m.commute a (c*a),p.invP.1,map_neg,← half_neg]
  congr 1
  abel

theorem aT : m.τ (c*a) p.T = -p.T := by
  have e : (c*a)*(c*a) ∈ commutator G := by simpa [pow_two] using square_commutator p.hc p.ha
  rw [T,half_map,map_sub,← m.mul,m.idle e,← half_neg]
  congr 1
  abel

end
end Gillibert.Clique.Axis.Raw
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S J : Set G} {b : G}

/-- A point path may miss independent vertices. Here every missed vertex lies in J, and
the b-neighbor is known to be present. -/
theorem path_of_hits (ord : ∀ s : S, orderOf (s:G) = 2)
    (path : ∃ m : List G, m.Nodup ∧ m.IsChain (Core.Step S) ∧ ∀ g, Hits J b m g)
    (safe : ∀s ∈ S, ∀g ∈ J, s*g ∈ J → s = b)
    (hs : S.Nonempty) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (G := G) (S := S)
  obtain ⟨l,nd,ch,hits⟩ := path
  have cover (e : Vertex G S) : ∃ z ∈ l, hit e z := by
    obtain ⟨z,hz⟩ := pt_covers e
    have hz' : hit e ((e.1:G)*z) := (point_step e.1 z).symm.trans hz
    rcases hits z with h|⟨j,hb⟩
    · exact ⟨z,h,hz⟩
    rcases hits ((e.1:G)*z) with h|⟨k,_⟩
    · exact ⟨_,h,hz'⟩
    rw [← safe e.1 e.1.property z j k] at hb
    exact ⟨_,hb,hz'⟩
  obtain ⟨t,ht⟩ := hs
  cases l with
  | nil =>
    obtain ⟨z,h,_⟩ := cover (point ⟨t,ht⟩ 1)
    exact (List.not_mem_nil h).elim
  | cons x l =>
    have st : (x::l).IsChain (twoHere hit (Set.univ : Set (Vertex G S))) := by
      apply ch.imp
      rintro a b ⟨s,h,rfl⟩
      let u : S := ⟨s,h⟩
      refine ⟨point u a,Set.mem_univ _,?_⟩
      intro z
      change point u z = point u a ↔ z = a ∨ z = (u:G)*a
      constructor
      · exact fun hz => point_pair u (ord u) a z hz.symm
      rintro (rfl|rfl)
      · rfl
      exact (point_step u a).symm
    obtain ⟨w,wn,wc,wm,_⟩ := point_order hit (gGraph G S) hit_adj x l Set.univ nd st
      (fun e _ => cover e)
    have all (e : Vertex G S) : e ∈ w := (wm e).mpr (Set.mem_univ _)
    exact path_of_order w (List.ne_nil_of_mem (all (point ⟨t,ht⟩ 1))) wc wn all



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G A : Type} [Group G] [Finite G] {S J : Set G} {D : Subgroup G} {R : A → A → Prop} {a b c : G}

theorem tandem {row valid : A → Set G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (ab : a ≠ b)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (apart : ∀ i j g, g ∈ row i → g ∈ row j → i = j)
    (orbit : ∀i x, x ∈ valid i → ∀g, g ∈ row i ↔ g*x⁻¹ ∈ base a b)
    (thin : ∀i x, x ∈ valid i → b*x ∈ J)
    (move : ∀ i j, R i j → ∀ x ∈ valid i, c*a*x ∈ valid j ∨ c*a*(b*x) ∈ valid j) :
    Pruned S J b R row valid := by
  have full : ∀ i x, x ∈ valid i → Gate S J b (row i) x (a*x) := fun i x hx =>
    gate_of_segment (alternating ha hb ma mb) (Set.Subset.refl _)
      Set.sdiff_subset (by_inv hb) (orbit i x hx) (thin i x hx)
  refine ⟨apart,fun i x hx => ⟨_,full i x hx⟩,?_⟩
  intro i j h x hx
  rcases move i j h x hx with e|e
  · exact ⟨_,full i x hx,c,mc,by rwa [← mul_assoc]⟩
  exact ⟨_,gate_of_segment (shorten ha hb ab ma mb) Set.sdiff_subset (Set.Subset.refl _)
    (by_inv hb) (orbit i x hx) (thin i x hx),c,mc,by simpa only [mul_assoc] using e⟩

theorem tandem_quotient {X : Subgroup G} [Group A] {π : X →* A} {T : Set X}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (ab : a ≠ b)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (onto : Function.Surjective π) (ker : ∀ z : X, π z = 1 ↔ (z:G) ∈ base a b)
    (all : (base a b : Set G)*(X : Set G) = Set.univ)
    (inside : (Subgroup.zpowers b : Set G)*(X : Set G) ⊆ J)
    (move : ∀ d ∈ Subgroup.zpowers b, ∀ z ∈ T,
      ∃ e ∈ Subgroup.zpowers b, c*a*d = e*z.val ∨ c*a*(b*d) = e*z.val)
    (path : Core.Lists (π '' T) Set.univ) :
    ∃ m : List G, m.Nodup ∧ m.IsChain (Core.Step S) ∧ ∀ g, Hits J b m g := by
  let D := base a b
  let B := Subgroup.zpowers b
  let R := Core.Step (π '' T)
  have bd : B ≤ D := le_sup_right
  have q : Pruned S J b R (Blocks D π) (Blocks B π) := by
    refine tandem ha hb ab ma mb mc ?_ ?_ ?_ ?_
    · rintro i j _ ⟨d,hd,z,rfl,rfl⟩ ⟨e,he,w,rfl,eq⟩
      have h : (z:G)*(w:G)⁻¹ ∈ D := by
        have h' : (z:G)*(w:G)⁻¹ = d⁻¹*e := by
          calc
            _ = d⁻¹*(d*(z:G))*(w:G)⁻¹ := by simp
            _ = _ := by rw [eq,mul_assoc,mul_inv_cancel_right]
        exact h'.symm ▸ D.mul_mem (D.inv_mem hd) he
      have := (ker (z*w⁻¹)).mpr h
      rw [map_mul,map_inv] at this
      exact mul_inv_eq_one.mp this
    · rintro i _ ⟨d,hd,z,rfl,rfl⟩ g
      exact blocks_eq ker ⟨d,bd hd,z,rfl,rfl⟩ g
    · rintro i _ ⟨d,hd,z,rfl,rfl⟩
      exact inside ⟨_,B.mul_mem (Subgroup.mem_zpowers _) hd,_,z.property,mul_assoc _ _ _⟩
    · rintro i j ⟨_,⟨z,hz,rfl⟩,rfl⟩ _ ⟨d,hd,w,rfl,rfl⟩
      obtain ⟨e,he,h|h⟩ := move d hd z hz
      · exact Or.inl ⟨e,he,z*w,map_mul _ _ _,by simpa [mul_assoc] using congrArg (·*(w:G)) h⟩
      exact Or.inr ⟨e,he,z*w,map_mul _ _ _,by simpa [mul_assoc] using congrArg (·*(w:G)) h⟩
  obtain ⟨_,nd,ch,m⟩ := path
  refine q.lists nd ch (fun i => (m i).mpr trivial) ?_ ?_
  · intro g
    obtain ⟨d,hd,z,hz,rfl⟩ := (show g ∈ (D:Set G)*(X:Set G) by rw [show (D:Set G)*(X:Set G) = _ from all]; trivial)
    exact ⟨π ⟨z,hz⟩,d,hd,⟨z,hz⟩,rfl,rfl⟩
  intro i
  obtain ⟨z,rfl⟩ := onto i
  exact ⟨_,1,B.one_mem,z,rfl,rfl⟩

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : G}

theorem inv_norm {H : Subgroup G} (ha : orderOf a = 2)
    (le : H.map ↑(MulAut.conj a) ≤ H) : a ∈ Subgroup.normalizer (H : Set G) := by
  have move (x : G) (hx : x ∈ H) : a*x*a⁻¹ ∈ H := le ⟨x,hx,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  exact ⟨move x,fun hx => by
    simpa only [inv_of_order_two ha,← mul_assoc,by_inv ha,one_mul,mul_assoc x a a,mul_one] using
      move _ hx⟩

theorem triad_norm (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2) :
    base a b ≤ Subgroup.normalizer
      ((Subgroup.zpowers ((a*b)^2) ⊔ base (b*c*a) (c*a*b) : Subgroup G) : Set G) := by
  let P := (a*b)^2
  let u := b*c*a
  let v := c*a*b
  let K := Subgroup.zpowers P ⊔ base u v
  have p : P ∈ K := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have q : u ∈ K := Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
  have r : v ∈ K := Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have ca' : MulAut.conj a (a*b) = (a*b)⁻¹ := by
    simp [MulAut.conj_apply,inv_of_order_two ha,inv_of_order_two hb,← mul_assoc,by_inv ha]
  have bt : MulAut.conj b (a*b) = (a*b)⁻¹ := by
    simp [MulAut.conj_apply,inv_of_order_two ha,inv_of_order_two hb,mul_assoc,by_inv hb]
  have ap : MulAut.conj a P = P⁻¹ := by simp only [P,map_pow,ca',inv_pow]
  have bp : MulAut.conj b P = P⁻¹ := by simp only [P,map_pow,bt,inv_pow]
  have au : MulAut.conj a u = P*v⁻¹ := by
    simp only [u,v,P,MulAut.conj_apply,pow_two,mul_inv_rev,inv_of_order_two ha,
      inv_of_order_two hb,inv_of_order_two hc,← mul_assoc,mul_assoc (_*a) b b,by_inv hb,
      mul_one,mul_assoc (_*b) a a,by_inv ha]
    rw [mul_assoc,by_inv ha,mul_one]
  have av : MulAut.conj a v = u⁻¹*P⁻¹ := by
    simp only [u,v,P,MulAut.conj_apply,pow_two,mul_inv_rev,inv_of_order_two ha,
      inv_of_order_two hb,inv_of_order_two hc,← mul_assoc,mul_assoc (_*c) b b,by_inv hb,mul_one]
  have bu : MulAut.conj b u = v := by simp [u,v,MulAut.conj_apply,inv_of_order_two hb,← mul_assoc,by_inv hb]
  have bv : MulAut.conj b v = u := by simp [u,v,MulAut.conj_apply,inv_of_order_two hb,mul_assoc,by_inv hb]
  have an : a ∈ Subgroup.normalizer (K : Set G) := by
    apply inv_norm ha
    rw [show K = Subgroup.zpowers P ⊔ (Subgroup.zpowers u ⊔ Subgroup.zpowers v) from rfl,
      Subgroup.map_sup,Subgroup.map_sup]
    simp only [MonoidHom.map_zpowers,MonoidHom.coe_coe,ap,au,av,sup_le_iff,Subgroup.zpowers_le]
    exact ⟨K.inv_mem p,K.mul_mem p (K.inv_mem r),K.mul_mem (K.inv_mem q) (K.inv_mem p)⟩
  have bn : b ∈ Subgroup.normalizer (K : Set G) := by
    apply inv_norm hb
    rw [show K = Subgroup.zpowers P ⊔ (Subgroup.zpowers u ⊔ Subgroup.zpowers v) from rfl,
      Subgroup.map_sup,Subgroup.map_sup]
    simp only [MonoidHom.map_zpowers,MonoidHom.coe_coe,bp,bu,bv,sup_le_iff,Subgroup.zpowers_le]
    exact ⟨K.inv_mem p,r,q⟩
  exact sup_le (Subgroup.zpowers_le.mpr an) (Subgroup.zpowers_le.mpr bn)

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G Y : Type} [AddCommGroup A] [Group G] [Group Y] {a b c : G}

def Generates (a b c : G) := ∀ H : Subgroup G, a ∈ H → b ∈ H → c ∈ H → H = ⊤

theorem Generates.all_comm (gen : Generates a b c) (q : G →* Y) (onto : Function.Surjective q)
    (ab : Commute (q a) (q b)) (ca : Commute (q c) (q a)) (cb : Commute (q c) (q b)) :
    ∀u v : Y, u*v = v*u := by
  have test (u : Y) (ha : u*q a = q a*u) (hb : u*q b = q b*u) (hc : u*q c = q c*u) :
      ∀ v, u*v = v*u := by
    let H := Subgroup.centralizer ({u} : Set Y)
    have h (z : Y) (e : u*z=z*u) : z ∈ H := by
      exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl;exact e)
    have top := gen (H.comap q) (h _ ha) (h _ hb) (h _ hc)
    intro v
    obtain ⟨x,rfl⟩ := onto v
    have e : q x ∈ H := (show x ∈ H.comap q by rw [top];trivial)
    exact Subgroup.mem_centralizer_iff.mp e u rfl
  intro u
  exact test u (test _ rfl ab.eq ca.symm.eq u).symm (test _ ab.symm.eq rfl cb.symm.eq u).symm
    (test _ ca.eq cb.eq rfl u).symm

theorem commute_pair {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    (q : G →* Y) (e : q ((a*b)^2) = 1) : Commute (q a) (q b) := by
  rw [map_pow,pow_two] at e
  have p := inv_eq_of_mul_eq_one_left e
  rw [map_mul,mul_inv_rev,← map_inv,← map_inv,inv_of_order_two ha,inv_of_order_two hb] at p
  exact p.symm

theorem Generates.normal_span (gen : Generates a b c)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    {H : Subgroup G} [H.Normal] (p : (a*b)^2 ∈ H) (q : (c*a)^2 ∈ H) (r : (c*b)^2 ∈ H) :
    commutator G ≤ H := by
  let f := QuotientGroup.mk' H
  have cm := gen.all_comm f (QuotientGroup.mk'_surjective H)
    (commute_pair ha hb f ((QuotientGroup.eq_one_iff _).mpr p))
    (commute_pair hc ha f ((QuotientGroup.eq_one_iff _).mpr q))
    (commute_pair hc hb f ((QuotientGroup.eq_one_iff _).mpr r))
  let _ : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := cm }
  intro x hx
  exact (QuotientGroup.eq_one_iff _).mp (Abelianization.commutator_subset_ker f hx)

namespace Ambient

variable (m : Ambient A G)

def lift (L : AddSubgroup A) : Subgroup G where
  carrier := {g | ∃u∈L, m.ι u=g}
  one_mem' := ⟨0,L.zero_mem,m.zero⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,L.add_mem hu hv,m.add _ _⟩
  inv_mem' := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,L.neg_mem hu,m.neg _⟩

theorem mem_lift {L : AddSubgroup A} {u : A} : m.ι u ∈ m.lift L ↔ u ∈ L := by
  constructor
  · rintro ⟨v,hv,e⟩
    exact m.inj e ▸ hv
  intro hu
  exact ⟨_,hu,rfl⟩

theorem norm_lift {L : AddSubgroup A} (ha : orderOf a = 2) (stable : ∀u∈L, m.τ a u ∈ L) :
    a ∈ Subgroup.normalizer (m.lift L : Set G) := by
  apply inv_norm ha
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨_,stable u hu,m.conj _ _⟩

end Ambient
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis.Raw
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Ambient A G} {a b c : G}
  (p : Raw m a b c)

def space : AddSubgroup A :=
  AddSubgroup.zmultiples p.P ⊔ AddSubgroup.zmultiples p.U ⊔ AddSubgroup.zmultiples p.V ⊔
    AddSubgroup.zmultiples p.N ⊔ AddSubgroup.zmultiples p.T

theorem space_le {L : AddSubgroup A} :
    p.space ≤ L ↔ p.P ∈ L ∧ p.U ∈ L ∧ p.V ∈ L ∧ p.N ∈ L ∧ p.T ∈ L := by
  simp only [space,sup_le_iff,AddSubgroup.zmultiples_le,and_assoc]

theorem fixed : p.P ∈ p.space ∧ p.U ∈ p.space ∧ p.V ∈ p.space ∧ p.N ∈ p.space ∧ p.T ∈ p.space :=
  p.space_le.mp le_rfl

theorem space_top (gen : Generates a b c) : p.space = ⊤ := by
  obtain ⟨hp,hu,hv,hn,ht⟩ := p.fixed
  have ha : p.space ≤ p.space.comap (m.τ a) := by
    simp only [p.space_le,AddSubgroup.mem_comap,p.invP.1,p.tU,p.tV,p.tN,p.tT,
      AddSubgroup.neg_mem_iff]
    exact p.fixed
  have hb : p.space ≤ p.space.comap (m.τ b) := by
    simp only [p.space_le,AddSubgroup.mem_comap,p.invP.2,p.bU,p.bV,p.bN,p.bT,
      AddSubgroup.neg_mem_iff]
    exact p.fixed
  have hx : p.space ≤ p.space.comap (m.τ (c*a)) := by
    simp only [p.space_le,AddSubgroup.mem_comap,p.aP,p.aU,p.aV,p.aN,p.aT,
      AddSubgroup.neg_mem_iff]
    exact ⟨p.space.sub_mem hp (p.space.add_mem ht ht),hu,hv,hn,ht⟩
  have hc : p.space ≤ p.space.comap (m.τ c) := by
    intro u h
    have q : m.τ (c*a) (m.τ a u) ∈ p.space := hx (ha h)
    rw [m.mul,m.invol p.ha] at q
    exact q
  have normal : (m.lift p.space).Normal := Subgroup.normalizer_eq_top_iff.mp
    (gen _ (m.norm_lift p.ha (fun _ => @ha _)) (m.norm_lift p.hb (fun _ => @hb _))
      (m.norm_lift p.hc (fun _ => @hc _)))
  have hq : p.Q ∈ p.space := by
    simpa [V] using p.space.sub_mem hu hv
  have hr : p.R ∈ p.space := by
    rw [p.R_split]
    exact p.space.sub_mem (p.space.sub_mem (p.space.add_mem hp hn) ht) hv
  have f : commutator G ≤ m.lift p.space :=
    gen.normal_span p.ha p.hb p.hc (by rw [← p.ip,m.mem_lift];exact hp)
      (by rw [← p.iq,m.mem_lift];exact hq) (by rw [← p.ir,m.mem_lift];exact hr)
  exact top_unique fun u _ => m.mem_lift.mp (f (m.mem' u))

def system (gen : Generates a b c) (order : p.U ≠ 0 ∨ p.N = 0) : System A where
  P := p.P
  U := p.U
  V := p.V
  N := p.N
  T := p.T
  α := m.τ (c*a)
  β := m.τ b
  θ := m.τ a
  aP := p.aP
  aU := p.aU
  aV := p.aV
  aN := p.aN
  aT := p.aT
  bP := p.invP.2
  bU := p.bU
  bV := p.bV
  bN := p.bN
  bT := p.bT
  tP := p.invP.1
  tU := p.tU
  tV := p.tV
  tN := p.tN
  tT := p.tT
  odd := m.odd
  order := order
  full := fun L a b c d e => top_unique (by
    rw [← p.space_top gen]
    exact p.space_le.mpr ⟨a,b,c,d,e⟩)

theorem system_Z (gen : Generates a b c) (order : p.U ≠ 0 ∨ p.N = 0) :
    (p.system gen order).Z = p.Z := p.Z_split.symm

theorem system_Q (gen : Generates a b c) (order : p.U ≠ 0 ∨ p.N = 0) :
    (p.system gen order).Q = p.Q := by
  change p.U-(p.U-p.Q) = p.Q
  abel

end
end Gillibert.Clique.Axis.Raw
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G}

structure Independent (a b c : G) : Prop where
  a0 : a ∉ commutator G
  b0 : b ∉ commutator G
  c0 : c ∉ commutator G
  ab : a*b ∉ commutator G
  ca : c*a ∉ commutator G
  cb : c*b ∉ commutator G
  cab : c*a*b ∉ commutator G

theorem flip_out {u v : G} (h : u*v ∉ commutator G) : v*u ∉ commutator G := by
  intro p
  apply h
  simpa [mul_assoc] using (inferInstance : (commutator G).Normal).conj_mem _ p u

namespace Independent

theorem swap (u : Independent a b c) (ha : orderOf a = 2) (hb : orderOf b = 2) :
    Independent b a c := by
  refine ⟨u.b0,u.a0,u.c0,flip_out u.ab,u.cb,u.ca,?_⟩
  intro h
  apply u.cab
  have p := (commutator G).mul_mem h (square_commutator ha hb)
  simpa only [pow_two,mul_assoc,← mul_assoc a a,← mul_assoc b b,by_inv ha,by_inv hb,one_mul] using p

end Independent

def rowGroup (a b : G) := commutator G ⊔ Subgroup.zpowers b ⊔ Subgroup.zpowers a
def armGroup (a b c : G) := commutator G ⊔ Subgroup.zpowers b ⊔ Subgroup.zpowers (c*a)

theorem row_le (a b : G) : base a b ≤ rowGroup a b :=
  sup_le le_sup_right (le_sup_right.trans le_sup_left)

theorem row_mem (a b : G) : commutator G ≤ rowGroup a b := le_sup_left.trans le_sup_left

theorem row_normal (a b : G) : (rowGroup a b).Normal := normal_above (row_mem _ _)

theorem two_cases [Finite G] {H : Subgroup G} [h : H.Normal] {x : G}
    (sq : x*x ∈ H) {y : G} (hy : y ∈ H ⊔ Subgroup.zpowers x) : y ∈ H ∨ y*x ∈ H := by
  let U := {z | z ∈ H ∨ z*x ∈ H}
  apply cover_of_closed (U := U) (h := x) (.inl H.one_mem) _ _ hy
  · rintro w hw z (hz|hz)
    · exact Or.inl (H.mul_mem hw hz)
    exact Or.inr (by rw [mul_assoc];exact H.mul_mem hw hz)
  rintro z (hz|hz)
  · exact Or.inr (by simpa [mul_assoc] using H.mul_mem (h.conj_mem _ hz x) sq)
  exact Or.inl (by simpa [mul_assoc] using h.conj_mem _ hz x)

namespace Raw

variable [Finite G] {m : Ambient A G} (p : Raw m a b c)

include p

theorem cross (u : Independent a b c) : c*a ∉ rowGroup a b := by
  intro h
  let H := commutator G ⊔ Subgroup.zpowers b
  have : H.Normal := normal_above le_sup_left
  have e := two_cases (H := H) (x := a) (by rw [by_inv p.ha]; exact H.one_mem) h
  rw [mul_assoc,by_inv p.ha,mul_one] at e
  have b2 : b*b ∈ commutator G := by rw [by_inv p.hb];exact (commutator G).one_mem
  rcases e with q|q
  · exact (two_cases b2 q).elim u.ca u.cab
  exact (two_cases b2 q).elim u.c0 u.cb

theorem opposite (u : Independent a b c) : c ∉ armGroup a b c := by
  intro h
  let H := commutator G ⊔ Subgroup.zpowers b
  have : H.Normal := normal_above le_sup_left
  have sq : (c*a)*(c*a) ∈ H :=
    Subgroup.mem_sup_left (by rw [← pow_two]; exact square_commutator p.hc p.ha)
  have e := two_cases sq h
  rw [← mul_assoc,by_inv p.hc,one_mul] at e
  have b2 : b*b ∈ commutator G := by rw [by_inv p.hb];exact (commutator G).one_mem
  rcases e with q|q
  · exact (two_cases b2 q).elim u.c0 u.cb
  exact (two_cases b2 q).elim u.a0 u.ab

theorem row_covered (gen : Generates a b c) (g : G) :
    ∃t, g*(m.ι t)⁻¹ ∈ base a b ∨ g*(m.ι t*(c*a))⁻¹ ∈ base a b := by
  let H := rowGroup a b
  let D := base a b
  have : H.Normal := row_normal _ _
  have top : H ⊔ Subgroup.zpowers (c*a) = ⊤ := by
    have a1 : a ∈ H ⊔ Subgroup.zpowers (c*a) :=
      Subgroup.mem_sup_left (row_le a b (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
    apply gen _ a1 (Subgroup.mem_sup_left (row_le a b (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))))
    simpa using (H ⊔ Subgroup.zpowers (c*a)).mul_mem
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers (c*a)))
      ((H ⊔ Subgroup.zpowers (c*a)).inv_mem a1)
  have eq : H = D ⊔ commutator G := by
    unfold H rowGroup D base
    ac_rfl
  have prod : (H:Set G) = (D:Set G)*(commutator G:Set G) := by
    rw [eq,Subgroup.coe_mul_of_left_le_normalizer_right _ _ Subgroup.le_normalizer_of_normal]
  have rep (y : G) (hy : y ∈ H) : ∃ t, y*(m.ι t)⁻¹ ∈ D := by
    obtain ⟨d,hd,z,hz,rfl⟩ := (show y ∈ (D:Set G)*(commutator G:Set G) from prod ▸ hy)
    obtain ⟨t,rfl⟩ := (m.mem z).mp hz
    exact ⟨t,by simpa using hd⟩
  have sq : (c*a)*(c*a) ∈ H := row_mem a b (by rw [← pow_two];exact square_commutator p.hc p.ha)
  rcases two_cases sq (show g ∈ H ⊔ Subgroup.zpowers (c*a) by rw [top];trivial) with h|h
  · obtain ⟨t,ht⟩ := rep _ h
    exact ⟨t,.inl ht⟩
  have h' : g*(c*a)⁻¹ ∈ H := by simpa [mul_assoc] using H.mul_mem h (H.inv_mem sq)
  obtain ⟨t,ht⟩ := rep _ h'
  exact ⟨t,.inr (by rwa [mul_inv_rev,← mul_assoc])⟩

end Raw
end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G}

theorem Ambient.nsmul (m : Ambient A G) (u : A) (n : ℕ) : m.ι (n • u) = (m.ι u)^n := by
  induction n with
  | zero => simp [m.zero]
  | succ n ih => rw [succ_nsmul,m.add,ih,pow_succ]

theorem Ambient.cyclic [Finite G] [Finite A] (m : Ambient A G) (u v : A) :
    m.ι v ∈ Subgroup.zpowers (m.ι u) ↔ v ∈ AddSubgroup.zmultiples u := by
  rw [← mem_powers_iff_mem_zpowers,Submonoid.mem_powers_iff,
    ← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,m.inj ((m.nsmul u n).trans h)⟩
  rintro ⟨n,rfl⟩
  exact ⟨n,(m.nsmul _ _).symm⟩

variable [Finite G]

theorem cyclic_pair {x t : G} (h : x ∈ Subgroup.zpowers t) :
    x ∈ Subgroup.zpowers (t^2) ∨ ∃z ∈ Subgroup.zpowers (t^2), x=t*z := by
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h)
  let H := Subgroup.zpowers (t^2)
  have f : (t^2)^(n/2) ∈ H := H.pow_mem (Subgroup.mem_zpowers _) _
  by_cases e : n%2=0
  · exact Or.inl (by rw [← pow_mul,show 2*(n/2) = n by omega] at f;exact f)
  exact Or.inr ⟨_,f,by rw [← pow_mul,← pow_succ',show 2*(n/2)+1=n by omega]⟩

namespace Raw

variable {m : Ambient A G} (p : Raw m a b c)

theorem row_kernel [Finite A] (u : Independent a b c) (t : A) :
    m.ι t ∈ base a b ↔ t ∈ AddSubgroup.zmultiples p.P := by
  rw [← m.cyclic,p.ip]
  have ad : a ∈ base a b := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have bd : b ∈ base a b := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  let M := commutator G
  let P := Subgroup.zpowers ((a*b)^2)
  have le : P ≤ M := Subgroup.zpowers_le.mpr (square_commutator p.ha p.hb)
  refine ⟨?_,fun h => Subgroup.zpowers_le.mpr ((base a b).pow_mem ((base a b).mul_mem ad bd) 2) h⟩
  intro h
  have e := base_mul p.ha p.hb
  obtain ⟨w,hw,z,hz,eq⟩ := (show m.ι t ∈ (Subgroup.zpowers b : Set G)*Subgroup.zpowers (a*b)
    by rw [← e];exact h)
  change w*z = m.ι t at eq
  have k : w*z ∈ M := eq.symm ▸ m.mem' t
  rw [← eq]
  rcases cyclic_pair hz with h|⟨y,hy,rfl⟩
  · have wm : w ∈ M := by simpa using M.mul_mem k (M.inv_mem (le h))
    rcases (two_mem p.hb).mp hw with e|e
    · rwa [e,one_mul]
    exact (u.b0 (e ▸ wm)).elim
  have wm : w*(a*b) ∈ M := by simpa [← mul_assoc] using M.mul_mem k (M.inv_mem (le hy))
  rcases (two_mem p.hb).mp hw with e|e
  · exact (u.ab (by rwa [e,one_mul] at wm)).elim
  rw [e,← mul_assoc] at wm
  exact (u.a0 (by simpa [mul_assoc,← mul_assoc b b,inv_of_order_two p.hb,by_inv p.hb] using
    (inferInstance : M.Normal).conj_mem _ wm b)).elim

end Raw

end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Whole
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A]

def adjoin (K : AddSubgroup A) (u : A) := K ⊔ AddSubgroup.zmultiples u

theorem take (K : AddSubgroup A) (u : A) : u ∈ adjoin K u :=
  AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)

theorem lift {K : AddSubgroup A} {u : A} (v : A) (h : u ∈ K) : u ∈ adjoin K v :=
  AddSubgroup.mem_sup_left h

theorem write [Finite A] {K : AddSubgroup A} {u z : A} (h : z ∈ adjoin K u) :
    ∃ n : ℕ, z - n • u ∈ K := by
  obtain ⟨k,hk,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨n,rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp (mem_multiples_iff_mem_zmultiples.mpr hy)
  exact ⟨n,by simpa using hk⟩

theorem odd_step {K : AddSubgroup A} {u : A} {n : ℕ} (odd : Odd n)
    (multiple : n • u ∈ K) (two : 2 • u ∈ K) : u ∈ K := by
  obtain ⟨k,rfl⟩ := odd
  rw [Nat.mul_comm,add_smul,mul_smul,one_smul] at multiple
  simpa using K.sub_mem multiple (K.nsmul_mem two k)

theorem odd_power {K : AddSubgroup A} {u : A} {n e : ℕ} (odd : Odd n)
    (multiple : n • u ∈ K) (power : (2^e : ℕ) • u ∈ K) : u ∈ K := by
  induction e with
  | zero => simpa using power
  | succ e ih =>
    apply ih
    rw [pow_succ',mul_smul] at power
    exact odd_step odd (by rw [smul_comm]; exact K.nsmul_mem multiple _) power

theorem inner_delta {u v : A} {l k t : ℕ} (e : 2*k=l+t)
    (zero : l • (u+u+v) = 0) : 2 • (l • u + k • v) = t • v := by
  rw [nsmul_add,← mul_smul 2 k,e,add_smul,smul_comm (2:ℕ),two_smul,
    ← add_assoc,← nsmul_add,zero,zero_add]

theorem inner_choice [Finite A] {K : AddSubgroup A} {u v : A} {l : ℕ} (lo : 3 ≤ l)
    (inside : l • u ∈ adjoin K v) (zero : l • (u+u+v) = 0) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ l ∧ v ∈ adjoin K (l • u + k • v) ∧
      4 • v ∈ AddSubgroup.zmultiples (l • u + k • v) := by
  by_cases odd : l%2=1
  · let k := l/2+1
    have e := inner_delta (k := k) (t := 1) (by unfold k;omega) zero
    rw [one_smul] at e
    have h : v ∈ AddSubgroup.zmultiples (l • u + k • v) :=
      by
        have q := (AddSubgroup.zmultiples (l • u + k • v)).nsmul_mem (AddSubgroup.mem_zmultiples _) 2
        rwa [e] at q
    exact ⟨k,by unfold k;omega,by unfold k;omega,AddSubgroup.mem_sup_right h,
      (AddSubgroup.zmultiples _).nsmul_mem h _⟩
  let k := l/2+1
  let w := l • u + k • v
  have double : 2 • w = (2:ℕ) • v := inner_delta (by unfold k;omega) zero
  have hw : w ∈ adjoin K v :=
    (adjoin K v).add_mem inside ((adjoin K v).nsmul_mem (take K v) _)
  obtain ⟨n,hn⟩ := write hw
  by_cases p : n%2=1
  · have h : 2 • v ∈ AddSubgroup.zmultiples w :=
      (AddSubgroup.zmultiples w).nsmul_mem (AddSubgroup.mem_zmultiples w) 2 |>
        (fun h => by rwa [double] at h)
    refine ⟨k,by unfold k;omega,by unfold k;omega,?_,?_⟩
    · have h' : n • v ∈ adjoin K w := by
        simpa using (adjoin K w).sub_mem (take K w) (lift w hn)
      exact odd_step (Nat.odd_iff.mpr p) h' (AddSubgroup.mem_sup_right h)
    exact (by simpa [← mul_smul] using (AddSubgroup.zmultiples w).nsmul_mem h 2)
  have succ : l • u + (k+1) • v = w+v := by rw [succ_nsmul,← add_assoc]
  have d : 2 • (w+v) = (4:ℕ) • v := by rw [nsmul_add,double,← add_smul]
  have h : 4 • v ∈ AddSubgroup.zmultiples (w+v) := by
    rw [← d]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  refine ⟨k+1,by omega,by unfold k;omega,?_,by rw [succ];exact h⟩
  rw [succ]
  have h' : (n+1) • v ∈ adjoin K (w+v) := by
    rw [succ_nsmul]
    convert (adjoin K (w+v)).sub_mem (take K _) (lift (w+v) hn) using 1
    abel
  exact odd_power (e := 2) (Nat.odd_iff.mpr (by omega)) h' (AddSubgroup.mem_sup_right h)

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A]

theorem outer_delta {K : AddSubgroup A} {J j d : ℕ} {W T : A}
    (high : 4 • (J • (W+W-T)) ∈ K) (e : J=2*j+d) :
    (4*d) • T ∈ adjoin K (J • W - j • T) := by
  let D := J • W - j • T
  have t : J • (W+W-T) = D+D-d • T := by
    have eq : J • T = j • T + j • T + d • T := by
      rw [e,add_smul,mul_smul,two_smul]
    rw [smul_sub,nsmul_add,eq]
    unfold D
    abel
  rw [t,smul_sub] at high
  let B := adjoin K D
  have b : 4 • (D+D) ∈ B := B.nsmul_mem (B.add_mem (take K _) (take K _)) _
  rw [mul_smul]
  simpa using B.sub_mem b (lift D high)

theorem outer_power {K : AddSubgroup A} {J j d : ℕ} {W T : A}
    (high : 4 • (J • (W+W-T)) ∈ K) (e : J=2*j+d) (small : d=1 ∨ d=2 ∨ d=4) :
    (2^4:ℕ) • T ∈ adjoin K (J • W - j • T) := by
  have m := outer_delta high e
  have dvd : 4*d ∣ (2^4:ℕ) := by rcases small with rfl|rfl|rfl <;> decide
  obtain ⟨r,h⟩ := dvd
  rw [h,Nat.mul_comm,mul_smul]
  exact (adjoin K _).nsmul_mem m _

theorem outer_choice [Finite A] {K : AddSubgroup A} {W T : A} {J : ℕ}
    (pos : 0 < J) (inside : J • W ∈ adjoin K T) (high : 4 • (J • (W+W-T)) ∈ K)
    (bounds : Odd (addOrderOf T) ∨ (2 • T = 0 ∧ 2 ≤ J) ∨ (Even J ∧ 4 ≤ J)) :
    ∃ j : ℕ, 2*j ≤ J ∧ T ∈ adjoin K (J • W - j • T) := by
  obtain ⟨n,hn⟩ := write inside
  let z := n+2*J*addOrderOf T
  have big : J ≤ z := by
    have p := Nat.le_mul_of_pos_right (2*J) (addOrderOf_pos T)
    unfold z
    omega
  have hz : J • W - z • T ∈ K := by
    unfold z
    rw [add_smul,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero,add_zero]
    exact hn
  have reduce {j : ℕ} (hj : 2*j ≤ J) :
      (z-j) • T ∈ adjoin K (J • W-j • T) := by
    have e : (z-j) • T = z • T - j • T := by
      rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel (by omega)]
    rw [e]
    convert (adjoin K (J • W-j • T)).sub_mem (take K _) (lift _ hz) using 1
    abel
  rcases bounds with odd|⟨t,two⟩|⟨even,four⟩
  · let j := (J-1)/2
    let d := J - 2*j
    have e : J = 2*j+d := by unfold d j;omega
    have s : d=1 ∨ d=2 ∨ d=4 := by unfold d j;omega
    exact ⟨j,by omega,odd_power odd (by rw [addOrderOf_nsmul_eq_zero]; exact AddSubgroup.zero_mem _)
      (outer_power high e s)⟩
  · let j := if z%2 = 1 then 0 else 1
    have x : 2*j ≤ J := by unfold j;split <;> omega
    have odd : Odd (z-j) := Nat.odd_iff.mpr (by unfold j;split <;> omega)
    exact ⟨j,x,odd_step odd (reduce x) (by rw [t];exact AddSubgroup.zero_mem _)⟩
  rw [Nat.even_iff] at even
  let j := if (z-(J/2-1))%2 = 1 then J/2-1 else J/2-2
  have x : 2*j ≤ J := by unfold j;split <;> omega
  have odd : Odd (z-j) := Nat.odd_iff.mpr (by unfold j;split <;> omega)
  let d := J - 2*j
  have e : J = 2*j+d := by unfold d;omega
  have s : d=1 ∨ d=2 ∨ d=4 := by unfold d j;split <;> omega
  exact ⟨j,x,odd_power odd (reduce x) (outer_power high e s)⟩

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical commutatorElement
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G]

structure Action (A G : Type) [AddCommGroup A] [Group G] where
  ι : A → G
  add : ∀u v, ι (u+v) = ι u * ι v
  inj : Function.Injective ι
  mem : ∀g, g ∈ commutator G ↔ ∃u, ι u = g
  τ : G → A →+ A
  conj : ∀g u, ι (τ g u) = g*ι u*g⁻¹

namespace Action

variable (m : Action A G)

theorem exists_model (G : Type) [Group G] [Finite G]
    (met : IsMulCommutative ↥(commutator G)) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A), Nonempty (Action A G) := by
  let M := commutator G
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := isMulCommutative_iff.mp met }
  let A := Additive ↥M
  let f (g : G) : A →+ A :=
    (MulEquiv.toAdditive (MulAut.conjNormal (H := M) g)).toAddMonoidHom
  refine ⟨A,inferInstance,inferInstance,⟨fun u => u.toMul.val,fun _ _ => rfl,
    fun _ _ e => Additive.toMul.injective (Subtype.ext e),?_,f,?_⟩⟩
  · intro g
    exact ⟨fun h => ⟨Additive.ofMul ⟨g,h⟩,rfl⟩,fun ⟨u,e⟩ => e ▸ u.toMul.property⟩
  · intro g u
    exact MulAut.conjNormal_apply g u.toMul

theorem zero : m.ι 0 = 1 := by
  exact mul_left_cancel (by rw [← m.add,zero_add,mul_one] : m.ι 0 * m.ι 0 = m.ι 0 * 1)

theorem neg (u : A) : m.ι (-u) = (m.ι u)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← m.add,neg_add_cancel,m.zero])).symm

theorem mem' (u : A) : m.ι u ∈ commutator G := (m.mem _).mpr ⟨u,rfl⟩

theorem comm (u v : A) : m.ι u * m.ι v = m.ι v * m.ι u := by
  rw [← m.add,← m.add,add_comm]

theorem twist (g : G) (u : A) : g*m.ι u = m.ι (m.τ g u)*g := by
  rw [m.conj,inv_mul_cancel_right]

theorem mul (g h : G) (u : A) : m.τ (g*h) u = m.τ g (m.τ h u) := by
  apply m.inj
  simp only [m.conj,mul_inv_rev,mul_assoc]

theorem unit (u : A) : m.τ 1 u = u := by
  apply m.inj
  simp [m.conj]

theorem idle {g : G} (hg : g ∈ commutator G) (u : A) : m.τ g u = u := by
  obtain ⟨v,rfl⟩ := (m.mem g).mp hg
  apply m.inj
  rw [m.conj,m.comm,mul_inv_cancel_right]

theorem commute (g h : G) (u : A) : m.τ g (m.τ h u) = m.τ h (m.τ g u) := by
  have p : ⁅g,h⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [← m.mul,← m.mul]
  conv_lhs => rw [show g*h = ⁅g,h⁆*(h*g) by rw [commutatorElement_def];group,
    m.mul,m.idle p]

theorem invol {g : G} (hg : orderOf g = 2) (u : A) : m.τ g (m.τ g u) = u := by
  rw [← m.mul,by_inv hg,m.unit]

theorem inv_square {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    {u : A} (hu : m.ι u = (a*b)^2) :
    m.τ a u = -u ∧ m.τ b u = -u := by
  have p : MulAut.conj a (a*b) = (a*b)⁻¹ := by
    simp [MulAut.conj_apply,inv_of_order_two ha,inv_of_order_two hb,← mul_assoc,by_inv ha]
  have q : MulAut.conj b (a*b) = (a*b)⁻¹ := by
    simp [MulAut.conj_apply,inv_of_order_two ha,inv_of_order_two hb,mul_assoc,by_inv hb]
  constructor
  · apply m.inj
    rw [m.conj,m.neg,hu,← MulAut.conj_apply,map_pow,p,inv_pow]
  apply m.inj
  rw [m.conj,m.neg,hu,← MulAut.conj_apply,map_pow,q,inv_pow]
def lift (L : AddSubgroup A) : Subgroup G where
  carrier := {g | ∃u∈L, m.ι u=g}
  one_mem' := ⟨0,L.zero_mem,m.zero⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,L.add_mem hu hv,m.add _ _⟩
  inv_mem' := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,L.neg_mem hu,m.neg _⟩

theorem mem_lift {L : AddSubgroup A} {u : A} : m.ι u ∈ m.lift L ↔ u ∈ L := by
  constructor
  · rintro ⟨v,hv,e⟩
    exact m.inj e ▸ hv
  intro hu
  exact ⟨_,hu,rfl⟩

theorem norm_lift {a : G} {L : AddSubgroup A} (ha : orderOf a = 2) (stable : ∀u∈L, m.τ a u ∈ L) :
    a ∈ Subgroup.normalizer (m.lift L : Set G) := by
  apply inv_norm ha
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨_,stable u hu,m.conj _ _⟩


end Action

theorem Action.nsmul (m : Action A G) (u : A) (n : ℕ) : m.ι (n • u) = (m.ι u)^n := by
  induction n with
  | zero => simp [m.zero]
  | succ n ih => rw [succ_nsmul,m.add,ih,pow_succ]

theorem Action.cyclic [Finite G] [Finite A] (m : Action A G) (u v : A) :
    m.ι v ∈ Subgroup.zpowers (m.ι u) ↔ v ∈ AddSubgroup.zmultiples u := by
  rw [← mem_powers_iff_mem_zpowers,Submonoid.mem_powers_iff,
    ← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,m.inj ((m.nsmul u n).trans h)⟩
  rintro ⟨n,rfl⟩
  exact ⟨n,(m.nsmul _ _).symm⟩

structure Axes (m : Action A G) (a b c : G) where
  ha : orderOf a = 2
  hb : orderOf b = 2
  hc : orderOf c = 2
  P : A
  Q : A
  R : A
  ip : m.ι P = (a*b)^2
  iq : m.ι Q = (c*a)^2
  ir : m.ι R = (c*b)^2

namespace Axes

variable {m : Action A G} {a b c : G} (p : Axes m a b c)

def make (m : Action A G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2) :
    Axes m a b c :=
  let hp := (m.mem _).mp (square_commutator ha hb)
  let hq := (m.mem _).mp (square_commutator hc ha)
  let hr := (m.mem _).mp (square_commutator hc hb)
  ⟨ha,hb,hc,hp.choose,hq.choose,hr.choose,hp.choose_spec,hq.choose_spec,hr.choose_spec⟩

def swap : Axes m b a c :=
  ⟨p.hb,p.ha,p.hc,-p.P,p.R,p.Q,by
    rw [m.neg,p.ip,← inv_pow,mul_inv_rev,inv_of_order_two p.ha,inv_of_order_two p.hb],
    p.ir,p.iq⟩

def Z := p.P + m.τ a p.R
def U := p.Q + m.τ b p.Q
def N := p.R + m.τ a p.R
def T := p.P - m.τ (c*a) p.P
def Y := m.τ (c*a) p.Z
def E := p.Z + p.Y

theorem invP : m.τ a p.P = -p.P ∧ m.τ b p.P = -p.P :=
  m.inv_square p.ha p.hb p.ip

theorem invQ : m.τ c p.Q = -p.Q ∧ m.τ a p.Q = -p.Q :=
  m.inv_square p.hc p.ha p.iq

theorem invR : m.τ c p.R = -p.R ∧ m.τ b p.R = -p.R :=
  m.inv_square p.hc p.hb p.ir

theorem aQ : m.τ (c*a) p.Q = p.Q := by rw [m.mul,p.invQ.2,map_neg,p.invQ.1,neg_neg]

theorem iZ : c*a*b = b*(c*a)*m.ι p.Z := by
  rw [Z,add_comm,m.add,m.conj,p.ip,p.ir,inv_of_order_two p.ha,pow_two,pow_two]
  simp only [mul_assoc, ← mul_assoc b b, ← mul_assoc a a, ← mul_assoc c c,
    by_inv p.ha,by_inv p.hb,by_inv p.hc,one_mul]

theorem aZ : m.τ (c*a) p.Z = m.τ (c*a) p.P - p.R := by
  rw [Z,map_add,m.mul c a (m.τ a _),m.invol p.ha,p.invR.1,sub_eq_add_neg]

theorem bQ : m.τ b p.Q = p.Q + p.Z + m.τ (c*a) p.Z := by
  apply m.inj
  have e : b*(c*a)*b = (c*a)*m.ι p.Z := by
    rw [mul_assoc b,p.iZ,← mul_assoc,← mul_assoc,by_inv p.hb,one_mul]
  rw [m.conj,p.iq,pow_two,inv_of_order_two p.hb]
  calc
    _ = (b*(c*a)*b)*(b*(c*a)*b) := by
      simp only [mul_assoc,← mul_assoc b b,by_inv p.hb,one_mul]
    _ = _ := by
      rw [e,← mul_assoc (c*a*m.ι p.Z),m.twist (c*a) p.Z,mul_assoc (m.ι _) (c*a),
        ← pow_two,← p.iq,← m.add,← m.add]
      congr 1
      abel

end Axes

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole.Axes
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Action A G} {a b c : G}
  (p : Axes m a b c)

theorem T_def : p.T = p.P + m.τ c p.P := by rw [T,m.mul,p.invP.1,map_neg,sub_neg_eq_add]

theorem U_def : p.U = p.Q + p.Q + p.E := by rw [U,p.bQ,E,Y]; abel

theorem N_def : p.N = p.Z - p.Y - p.T := by rw [N,Y,p.aZ,T,Z]; abel

theorem R_def : p.R = m.τ (c*a) p.P - p.Y := by rw [Y,p.aZ]; abel

theorem aY : m.τ (c*a) p.Y = p.Z := by
  have sq : (c*a)*(c*a) ∈ commutator G := by simpa [pow_two] using square_commutator p.hc p.ha
  rw [Y,← m.mul,m.idle sq]

theorem aE : m.τ (c*a) p.E = p.E := by
  rw [E,map_add,p.aY,add_comm]
  rfl

theorem aT : m.τ (c*a) p.T = -p.T := by
  have sq : (c*a)*(c*a) ∈ commutator G := by simpa [pow_two] using square_commutator p.hc p.ha
  rw [T,map_sub,← m.mul,m.idle sq]
  abel

theorem bT : m.τ b p.T = -p.T := by
  rw [T,map_sub,m.commute b (c*a),p.invP.2,map_neg]
  abel

theorem tT : m.τ a p.T = -p.T := by
  rw [T,map_sub,m.commute a (c*a),p.invP.1,map_neg]
  abel

theorem bZ : m.τ b p.Z = -p.Z := by
  rw [Z,map_add,p.invP.2,m.commute b a,p.invR.2,map_neg]
  abel

theorem bY : m.τ b p.Y = -p.Y := by
  rw [Y,m.commute b (c*a),p.bZ,map_neg]

theorem tZ : m.τ a p.Z = -p.Y - p.T := by
  rw [Y,p.aZ,T,Z,map_add,p.invP.1,m.invol p.ha]
  abel

theorem tY : m.τ a p.Y = -p.Z + p.T := by
  rw [Y,m.commute a (c*a),p.tZ,map_sub,map_neg,p.aY,p.aT]
  abel

theorem tE : m.τ a p.E = -p.E := by
  rw [E,map_add,p.tZ,p.tY]
  abel

def rev : Axes m c b a :=
  ⟨p.hc,p.hb,p.ha,p.R,-p.Q,p.P,p.ir,by
    rw [m.neg,p.iq,← inv_pow,mul_inv_rev,inv_of_order_two p.ha,inv_of_order_two p.hc],
    p.ip⟩

theorem revU : p.rev.U = -p.U := by
  change -p.Q + m.τ b (-p.Q) = -(p.Q+m.τ b p.Q)
  rw [map_neg];abel

theorem revN : p.rev.N = p.T := p.T_def.symm

theorem revT : p.rev.T = p.N := p.rev.T_def

theorem swapU : p.swap.U = p.N := rfl
theorem swapN : p.swap.N = p.U := rfl
theorem swapT : p.swap.T = -p.T := by
  rw [p.swap.T_def,p.T_def]
  change -p.P + m.τ c (-p.P) = _
  rw [map_neg];abel

end
end Gillibert.Clique.Whole.Axes
end

section
namespace Gillibert.Clique.Whole.Axes
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Action A G} {a b c : G}
  (p : Axes m a b c)

def K0 := AddSubgroup.zmultiples p.P
def base3 := adjoin (adjoin p.K0 p.T) p.Y
def K3 := adjoin p.base3 p.E
def K4 := adjoin p.K3 p.Q
def L := period p.K3 p.Q

def Good : Prop :=
  3 ≤ addOrderOf p.U ∧ (Odd (addOrderOf p.T) ∨ (2 • p.T = 0 ∧ 2 ≤ addOrderOf p.N) ∨
    (Even (addOrderOf p.N) ∧ 4 ≤ addOrderOf p.N))

theorem p0 : p.P ∈ p.K0 := AddSubgroup.mem_zmultiples _
theorem t3 : p.T ∈ p.K3 := lift _ (lift _ (take _ _))
theorem y3 : p.Y ∈ p.K3 := lift _ (take _ _)
theorem e3 : p.E ∈ p.K3 := take _ _
theorem z3 : p.Z ∈ p.K3 := by simpa [E] using p.K3.sub_mem p.e3 p.y3
theorem le03 : p.K0 ≤ p.K3 := fun _ h => lift _ (lift _ (lift _ h))
theorem p3 : p.P ∈ p.K3 := p.le03 p.p0
theorem le34 : p.K3 ≤ p.K4 := le_sup_left
theorem q4 : p.Q ∈ p.K4 := take _ _
theorem aP : m.τ (c*a) p.P = p.P - p.T := by rw [T];abel
theorem aP3 : m.τ (c*a) p.P ∈ p.K3 := by rw [p.aP];exact p.K3.sub_mem p.p3 p.t3

theorem space_le {S : AddSubgroup A} :
    p.K4 ≤ S ↔ p.P ∈ S ∧ p.T ∈ S ∧ p.Y ∈ S ∧ p.E ∈ S ∧ p.Q ∈ S := by
  simp only [K4,K3,base3,K0,adjoin,sup_le_iff,AddSubgroup.zmultiples_le,and_assoc]

theorem inv3 : p.K3 ≤ minus (m.τ b) := by
  simp only [K3,base3,K0,adjoin,sup_le_iff,AddSubgroup.zmultiples_le,in_minus]
  exact ⟨⟨⟨p.invP.2,p.bT⟩,p.bY⟩,by rw [E,map_add,p.bZ,p.bY];abel⟩

theorem L_zero : p.L • p.U = 0 := by
  have h := in_minus.mp (p.inv3 (period_mem p.K3 p.Q))
  rw [map_nsmul] at h
  rw [U,L,nsmul_add,h,add_neg_cancel]

theorem L_large [Finite A] (good : p.Good) : 3 ≤ p.L :=
  good.1.trans (Nat.le_of_dvd (period_pos _ _) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr p.L_zero))

theorem top (gen : Generates a b c) : p.K4 = ⊤ := by
  have le := p.le34
  have ha : p.K4 ≤ p.K4.comap (m.τ a) := by
    simp only [p.space_le,AddSubgroup.mem_comap,p.invP.1,p.tT,p.tY,p.tE,p.invQ.2,
      AddSubgroup.neg_mem_iff]
    exact ⟨le p.p3,le p.t3,le (p.K3.add_mem (p.K3.neg_mem p.z3) p.t3),le p.e3,p.q4⟩
  have bE : m.τ b p.E ∈ p.K3 := by
    rw [E,map_add,p.bZ,p.bY]
    exact p.K3.add_mem (p.K3.neg_mem p.z3) (p.K3.neg_mem p.y3)
  have hb : p.K4 ≤ p.K4.comap (m.τ b) := by
    simp only [p.space_le,AddSubgroup.mem_comap,p.invP.2,p.bT,p.bY,p.bQ,AddSubgroup.neg_mem_iff]
    exact ⟨le p.p3,le p.t3,le p.y3,le bE,
      p.K4.add_mem (p.K4.add_mem p.q4 (le p.z3)) (le p.y3)⟩
  have hx : p.K4 ≤ p.K4.comap (m.τ (c*a)) := by
    simp only [p.space_le,AddSubgroup.mem_comap,p.aY,p.aT,p.aE,p.aQ,AddSubgroup.neg_mem_iff]
    exact ⟨le p.aP3,le p.t3,le p.z3,le p.e3,p.q4⟩
  have hc : p.K4 ≤ p.K4.comap (m.τ c) := by
    intro u h
    have q : m.τ (c*a) (m.τ a u) ∈ p.K4 := hx (ha h)
    rw [m.mul,m.invol p.ha] at q
    exact q
  have normal : (m.lift p.K4).Normal := Subgroup.normalizer_eq_top_iff.mp
    (gen _ (m.norm_lift p.ha (fun _ => @ha _)) (m.norm_lift p.hb (fun _ => @hb _))
      (m.norm_lift p.hc (fun _ => @hc _)))
  have hr : p.R ∈ p.K4 := by
    rw [p.R_def]
    exact le (p.K3.sub_mem p.aP3 p.y3)
  have f : commutator G ≤ m.lift p.K4 :=
    gen.normal_span p.ha p.hb p.hc (by rw [← p.ip,m.mem_lift];exact le p.p3)
      (by rw [← p.iq,m.mem_lift];exact p.q4) (by rw [← p.ir,m.mem_lift];exact hr)
  exact top_unique fun u _ => m.mem_lift.mp (f (m.mem' u))

end
end Gillibert.Clique.Whole.Axes
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Action A G} {a b c : G}

structure Inner (p : Axes m a b c) where
  k : ℕ
  two : 2 ≤ k
  bound : k ≤ p.L
  generate : p.E ∈ adjoin p.base3 (p.L • p.Q + k • p.E)
  control : 4 • p.E ∈ AddSubgroup.zmultiples (p.L • p.Q + k • p.E)

namespace Inner

variable {p : Axes m a b c} (i : Inner p)

theorem exists_inner [Finite A] (good : p.Good) : Nonempty (Inner p) := by
  obtain ⟨k,two,le,generate,ctrl⟩ := inner_choice (K := p.base3) (u := p.Q) (v := p.E) (p.L_large good)
    (period_mem p.K3 p.Q) (by rw [← p.U_def];exact p.L_zero)
  exact ⟨k,two,le,generate,ctrl⟩

def V := p.L • p.Q + i.k • p.E
def K1 := adjoin p.K0 i.V
def K2 := adjoin i.K1 p.T
def W := i.V - p.Y
def J := period i.K2 i.W
def I := period p.K0 i.V
def C := (i.I-1) • i.V

theorem le01 : p.K0 ≤ i.K1 := le_sup_left
theorem le12 : i.K1 ≤ i.K2 := le_sup_left
theorem v1 : i.V ∈ i.K1 := take _ _
theorem t2 : p.T ∈ i.K2 := take _ _
theorem c1 : i.C ∈ i.K1 := i.K1.nsmul_mem i.v1 _
theorem v3 : i.V ∈ p.K3 := p.K3.add_mem (period_mem _ _) (p.K3.nsmul_mem p.e3 _)
theorem le13 : i.K1 ≤ p.K3 := sup_le p.le03 (AddSubgroup.zmultiples_le.mpr i.v3)
theorem le23 : i.K2 ≤ p.K3 := sup_le i.le13 (AddSubgroup.zmultiples_le.mpr p.t3)
theorem w3 : i.W ∈ p.K3 := p.K3.sub_mem i.v3 p.y3

theorem row_layers : p.K3 = adjoin i.K2 i.W := by
  refine le_antisymm ?_ (sup_le i.le23 (AddSubgroup.zmultiples_le.mpr i.w3))
  let S := adjoin i.K2 i.W
  have v : i.V ∈ S := lift _ (i.le12 i.v1)
  have y : p.Y ∈ S := by simpa [W] using S.sub_mem v (take i.K2 i.W)
  have t : p.T ∈ S := lift _ i.t2
  have r : p.base3 ≤ S := sup_le
    (sup_le ((i.le01.trans i.le12).trans le_sup_left) (AddSubgroup.zmultiples_le.mpr t))
      (AddSubgroup.zmultiples_le.mpr y)
  have h : adjoin p.base3 i.V ≤ S := sup_le r (AddSubgroup.zmultiples_le.mpr v)
  exact sup_le r (AddSubgroup.zmultiples_le.mpr (h i.generate))

theorem aV : m.τ (c*a) i.V = i.V := by rw [V,map_add,map_nsmul,map_nsmul,p.aQ,p.aE]
theorem tV : m.τ a i.V = -i.V := by
  rw [V,map_add,map_nsmul,map_nsmul,p.invQ.2,p.tE,smul_neg,smul_neg]
  abel

theorem inv1 : i.K1 ≤ minus (m.τ a) := by
  simp only [K1,Axes.K0,adjoin,sup_le_iff,AddSubgroup.zmultiples_le,in_minus]
  exact ⟨p.invP.1,i.tV⟩

theorem inv2 : i.K2 ≤ minus (m.τ a) := sup_le i.inv1
  (AddSubgroup.zmultiples_le.mpr (in_minus.mpr p.tT))

theorem W_sum : i.W + m.τ a i.W = p.N := by rw [W,map_sub,i.tV,p.tY,p.N_def];abel

theorem J_zero : i.J • p.N = 0 := by
  have h := in_minus.mp (i.inv2 (period_mem i.K2 i.W))
  rw [map_nsmul] at h
  rw [J,← i.W_sum,nsmul_add,h,add_neg_cancel]

theorem high : 4 • (i.J • (i.W+i.W-p.T)) ∈ i.K1 := by
  have e : i.W+i.W-p.T = p.N+(i.V+i.V)-p.E := by rw [W,p.N_def,Axes.E];abel
  have h : 4 • p.E ∈ i.K1 := AddSubgroup.mem_sup_right i.control
  rw [e,smul_sub,nsmul_add,i.J_zero,zero_add,smul_sub,smul_comm (4:ℕ) i.J p.E]
  exact i.K1.sub_mem (i.K1.nsmul_mem (i.K1.nsmul_mem (i.K1.add_mem i.v1 i.v1) _) _)
    (i.K1.nsmul_mem h _)

theorem theta_alpha_W : m.τ a (m.τ (c*a) i.W) = -i.W+p.T := by
  rw [W,map_sub,i.aV,p.aY,map_sub,i.tV,p.tZ]
  abel

variable [Finite A]

theorem I_pos : 0 < i.I := period_pos _ _
theorem J_pos : 0 < i.J := period_pos _ _

theorem choices (good : p.Good) :
    ∃ j : ℕ, 2*j ≤ i.J ∧ p.T ∈ adjoin i.K1 (i.J • i.W - j • p.T) := by
  apply outer_choice i.J_pos (period_mem _ _) i.high
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr i.J_zero
  have le := Nat.le_of_dvd i.J_pos dvd
  rcases good.2 with odd|⟨t,two⟩|⟨even,four⟩
  · exact .inl odd
  · exact .inr (.inl ⟨t,two.trans le⟩)
  obtain ⟨z,hz⟩ := dvd
  exact .inr (.inr ⟨hz.symm ▸ even.mul_right z,four.trans le⟩)

end Inner

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

def ticks (m w r n : ℕ) := n/m*w + min (n%m) r

@[simp] theorem ticks_zero (m w r : ℕ) : ticks m w r 0 = 0 := by simp [ticks]

theorem ticks_end {m : ℕ} (hm : 0 < m) (w r t : ℕ) :
    ticks m w r (t*m) = t*w := by simp [ticks,Nat.mul_div_left _ hm]

theorem ticks_split {A : Type} [AddCommGroup A] (u v : A) (m w r n : ℕ) :
    n • u + ticks m w r n • v =
      (n%m) • u + min (n%m) r • v + (n/m) • (m • u + w • v) := by
  have e : n • u = (n%m) • u + (n/m) • (m • u) := by
    rw [← mul_smul,Nat.mul_comm,← add_smul,Nat.mod_add_div]
  unfold ticks
  rw [e,add_smul,mul_smul,nsmul_add]
  abel

theorem ticks_inner {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) (le : k ≤ m) (n : ℕ) :
    ticks m k (k-1) (n+1) =
      ticks m k (k-1) n + if k-1 ≤ n%m ∧ n%m+1 < m then 0 else 1 := by
  unfold ticks
  rw [Nat.succ_div,residue_next hm]
  by_cases h : m ∣ n+1
  · have := end_residue hm h
    rw [if_pos h,if_pos h,Nat.add_mul,Nat.one_mul]
    split <;> omega
  rw [if_neg h,if_neg h,Nat.add_zero]
  have low := Nat.mod_lt n hm
  have ne : n%m+1 ≠ m := fun e => h
    (Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_add_mod,e,Nat.mod_self]))
  split <;> omega

theorem ticks_outer {m j : ℕ} (hm : 0 < m) (le : j ≤ m) (n : ℕ) :
    ticks m j j (n+1) = ticks m j j n + if n%m < j then 1 else 0 := by
  unfold ticks
  rw [Nat.succ_div,residue_next hm]
  by_cases h : m ∣ n+1
  · have := end_residue hm h
    rw [if_pos h,if_pos h,Nat.add_mul,Nat.one_mul]
    split <;> omega
  rw [if_neg h,if_neg h,Nat.add_zero]
  split <;> omega

variable {A : Type} [AddCommGroup A] [Finite A]

theorem mixed_chart {K B C : AddSubgroup A} {m n : ℕ} {u v : A} {F : ℕ → A}
    (i : n = period K v) (j : m = period B u)
    (b : B = adjoin K v) (c : C = adjoin B u)
    (small : ∀r, F r ∈ B) :
    Chart K C (fun k : Fin (n*m) =>
      (k.val%m) • u + F (k.val%m) + (k.val/m) • v) := by
  subst n m C
  have p := digit K v
  have q := digit B u
  let e : Fin (period K v * period B u) ≃ Fin (period B u) × Fin (period K v) :=
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  have pv : Chart K B (fun i : Fin (period K v) => i.val • v) := by rw [b];exact p
  have w := (q.bind (fun k => pv.translate (small k.val))
    (by rw [b];exact le_sup_left)).reindex e
  apply w.adjust
  intro x
  change (x.val%(period B u)) • u + F (x.val%(period B u)) + (x.val/(period B u)) • v -
    ((x.val%(period B u)) • u + ((x.val/(period B u)) • v + F (x.val%(period B u)))) ∈ K
  convert K.zero_mem using 1
  abel

omit [Finite A] in
theorem map_theta {K H : AddSubgroup A} {f : A →+ A} (invol : ∀u, f (f u) = u)
    (small : ∀u∈K, f u∈K) (large : ∀u∈H, f u∈H) {X : Type} {v : X→A}
    (p : Chart K H (fun x => f (v x))) : Chart K H v := by
  refine ⟨p.le,fun i => ?_,?_,?_⟩
  · simpa only [invol] using large _ (p.within i)
  · intro x hx
    obtain ⟨i,hi⟩ := p.full _ (large x hx)
    exact ⟨i,by simpa only [map_sub,invol] using small _ hi⟩
  intro i j h
  exact p.apart i j (by rw [← map_sub];exact small _ h)

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Action A G} {a b c : G}

structure Layout (p : Axes m a b c) extends Inner p where
  j : ℕ
  boundJ : 2*j ≤ toInner.J
  outer : p.T ∈ adjoin toInner.K1 (toInner.J • toInner.W - j • p.T)

namespace Layout

variable {p : Axes m a b c} (r : Layout p)

theorem exists_layout [Finite A] (good : p.Good) : Nonempty (Layout p) := by
  obtain ⟨i⟩ := Inner.exists_inner good
  obtain ⟨j,h,q⟩ := i.choices good
  exact ⟨i,j,h,q⟩

def D := r.J • r.W - r.j • p.T
def H := period r.K1 r.D
def Fe (u : ℕ) := ticks r.J r.j r.j u
def Fo (u : ℕ) := ticks r.J (r.J-r.j) (r.J-r.j) u
def fe (u : ℕ) := u%r.J < r.j
def fo (u : ℕ) := u%r.J < r.J-r.j
def B (u : ℕ) :=
  u • (r.C+r.W) - r.Fo u • p.P + r.Fe u • (m.τ (c*a) p.P)
def BE (u : ℕ) := u • r.W + r.Fe u • (-p.T)
def BO (u : ℕ) := u • (r.W-p.T) + r.Fo u • p.T

theorem j_le : r.j ≤ r.J := by have := r.boundJ;omega
theorem nesting (u : ℕ) (h : r.fe u) : r.fo u := by
  have := r.boundJ
  unfold fe at h
  unfold fo
  omega

theorem d2 : r.D ∈ r.K2 := r.K2.sub_mem (period_mem r.K2 r.W) (r.K2.nsmul_mem r.t2 _)

theorem cone : r.K2 = adjoin r.K1 r.D := by
  apply le_antisymm
  · exact sup_le le_sup_left (AddSubgroup.zmultiples_le.mpr r.outer)
  exact sup_le r.le12 (AddSubgroup.zmultiples_le.mpr r.d2)

theorem b3 (u : ℕ) : r.B u ∈ p.K3 :=
  p.K3.add_mem
    (p.K3.sub_mem (p.K3.nsmul_mem (p.K3.add_mem (r.le13 r.c1) r.w3) _) (p.K3.nsmul_mem p.p3 _))
    (p.K3.nsmul_mem p.aP3 _)

theorem be_adjust (u : ℕ) : r.B u - r.BE u ∈ r.K1 := by
  unfold B BE
  rw [p.aP,smul_sub,nsmul_add,smul_neg]
  convert r.K1.add_mem (r.K1.nsmul_mem r.c1 u)
    (r.K1.sub_mem (r.K1.nsmul_mem (r.le01 p.p0) (r.Fe u))
      (r.K1.nsmul_mem (r.le01 p.p0) (r.Fo u))) using 1
  abel

theorem bo_adjust (u : ℕ) : m.τ a (m.τ (c*a) (r.B u)) - -r.BO u ∈ r.K1 := by
  have v : m.τ a (m.τ (c*a) r.C) = -r.C := by
    simp only [Inner.C,map_nsmul,r.aV,r.tV,smul_neg]
  have z : m.τ a (m.τ (c*a) p.P) = -p.P + p.T := by
    rw [p.aP,map_sub,p.invP.1,p.tT];abel
  have h : m.τ (c*a) (m.τ (c*a) p.P) = p.P := by
    rw [← m.mul,m.idle (by rw [← pow_two]; exact square_commutator p.hc p.ha)]
  unfold B BO
  simp only [map_add,map_sub,map_nsmul,h,v,z,r.theta_alpha_W,p.invP.1,
    nsmul_add,smul_sub,smul_neg]
  convert r.K1.sub_mem
    (r.K1.sub_mem (r.K1.nsmul_mem (r.le01 p.p0) (r.Fo u))
      (r.K1.nsmul_mem (r.le01 p.p0) (r.Fe u))) (r.K1.nsmul_mem r.c1 u) using 1
  abel

theorem odd_delta : r.J • (r.W-p.T) + (r.J-r.j) • p.T = r.D := by
  have e : (r.J-r.j) • p.T + r.j • p.T = r.J • p.T := by
    rw [← add_smul,Nat.sub_add_cancel r.j_le]
  rw [smul_sub,← e,D]
  abel

theorem even_delta : r.J • r.W + r.j • (-p.T) = r.D := by rw [smul_neg,← sub_eq_add_neg];rfl

variable [Finite A]

theorem H_pos : 0 < r.H := period_pos _ _

theorem BE_chart : Chart r.K1 p.K3 (fun k : Fin (r.H*r.J) => r.BE k) := by
  have f (n : ℕ) : min n r.j • (-p.T) ∈ r.K2 := r.K2.nsmul_mem (r.K2.neg_mem r.t2) _
  apply (mixed_chart (n := r.H) (m := r.J) (u := r.W) (v := r.D) rfl rfl r.cone r.row_layers f).adjust
  intro k
  rw [BE,Fe,ticks_split,r.even_delta,sub_self]
  exact r.K1.zero_mem

theorem BO_chart : Chart r.K1 p.K3 (fun k : Fin (r.H*r.J) => r.BO k) := by
  have f (n : ℕ) : min n (r.J-r.j) • p.T - n • p.T ∈ r.K2 :=
    r.K2.sub_mem (r.K2.nsmul_mem r.t2 _) (r.K2.nsmul_mem r.t2 _)
  apply (mixed_chart (n := r.H) (m := r.J) (u := r.W) (v := r.D) rfl rfl r.cone r.row_layers f).adjust
  intro k
  rw [BO,Fo,ticks_split,r.odd_delta,smul_sub]
  convert r.K1.zero_mem using 1
  abel

theorem B_chart : Chart r.K1 p.K3 (fun k : Fin (r.H*r.J) => r.B k) :=
  r.BE_chart.adjust (fun _ => r.be_adjust _)

theorem odd_chart : Chart r.K1 p.K3 (fun k : Fin (r.H*r.J) => m.τ (c*a) (r.B (k.val+1))) := by
  have wrap : r.BO (r.H*r.J) - r.BO 0 ∈ r.K1 := by
    simp only [BO,Fo,ticks_zero,ticks_end r.J_pos,mul_smul,zero_smul,add_zero,sub_zero,
      ← nsmul_add,r.odd_delta]
    exact period_mem _ _
  have f := chart_shift (f := r.BO) (Nat.mul_pos r.H_pos r.J_pos) r.BO_chart wrap
  have t3 (u : A) (hu : u ∈ p.K3) : m.τ a u ∈ p.K3 := by
    have le : p.K3 ≤ p.K3.comap (m.τ a) := by
      simp only [Axes.K3,Axes.base3,Axes.K0,adjoin,sup_le_iff,AddSubgroup.zmultiples_le,
        AddSubgroup.mem_comap,p.tY,p.tE,p.invP.1,p.tT,AddSubgroup.neg_mem_iff]
      exact ⟨⟨⟨p.p3,p.t3⟩,p.K3.add_mem (p.K3.neg_mem p.z3) p.t3⟩,p.e3⟩
    exact le hu
  apply map_theta (f := m.τ a) (m.invol p.ha) _ t3
  · exact f.neg.adjust (fun _ => r.bo_adjust _)
  intro u hu
  rw [in_minus.mp (r.inv1 hu)]
  exact r.K1.neg_mem hu

end Layout
end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole.Layout
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Action A G} {a b c : G}
  {p : Axes m a b c} (r : Layout p)

def lo (s : ℕ) := r.k-1 ≤ s%p.L ∧ s%p.L+1 < p.L
def phase (s : ℕ) := s • p.Q + ticks p.L r.k (r.k-1) s • p.E
def shift (u : ℕ) := if r.fo u then p.P else 0
def pinch (s : ℕ) := if r.lo s then 0 else p.Z
def evenLabel (u s : ℕ) := r.B u + r.phase s
def oddStem (u s : ℕ) := r.evenLabel u s + r.pinch s - r.shift u
def oddLabel (u s : ℕ) := m.τ (c*a) (r.oddStem u s)
def evenStem (u s : ℕ) := r.evenLabel u s - if s = 0 then 0 else r.shift u

@[simp] theorem not_lo_zero : ¬r.lo 0 := by
  have := r.two
  simp only [lo,Nat.zero_mod]
  omega

@[simp] theorem phase_zero : r.phase 0 = 0 := by simp [phase]
@[simp] theorem even_zero (u : ℕ) : r.evenStem u 0 = r.B u := by simp [evenStem,evenLabel]

include r in
theorem L_pos : 0 < p.L := by have := r.bound;have := r.two;omega

theorem last_up {s : ℕ} (e : s+1=r.I*p.L) : ¬r.lo s := by
  have h := end_residue r.L_pos (show p.L ∣ s+1 by rw [e];exact dvd_mul_left _ _)
  unfold lo
  omega

theorem phase_next (s : ℕ) :
    r.phase (s+1) = r.phase s + p.Q + r.pinch s + m.τ (c*a) (r.pinch s) := by
  rw [phase,ticks_inner r.L_pos r.two r.bound,add_smul,add_smul,one_smul,phase,pinch,lo]
  split
  · rw [zero_smul,map_zero];abel
  rw [one_smul,Axes.E]
  change _ = _ + p.Y
  abel

theorem phase_end : r.phase (r.I*p.L) = r.I • r.V := by
  rw [phase,ticks_end r.L_pos,mul_smul,mul_smul,← nsmul_add];rfl

theorem aPhase (s : ℕ) : m.τ (c*a) (r.phase s) = r.phase s := by
  rw [phase,map_add,map_nsmul,map_nsmul,p.aQ,p.aE]

theorem next_stem (u s : ℕ) :
    r.evenStem u (s+1) = m.τ (c*a) (r.pinch s) + p.Q + r.oddStem u s := by
  simp only [evenStem,Nat.succ_ne_zero,if_false,oddStem,evenLabel,r.phase_next]
  abel

theorem final_stem (u : ℕ) {s : ℕ} (e : s+1=r.I*p.L) :
    p.Y + p.Q + r.oddStem u s = r.B u + r.I • r.V - r.shift u := by
  have h := r.next_stem u s
  rw [pinch,if_neg (r.last_up e)] at h
  change _ = p.Y + _ + _ at h
  rw [← h,evenStem,if_neg (Nat.succ_ne_zero _),evenLabel,e,r.phase_end]

theorem aB3 (u : ℕ) : m.τ (c*a) (r.B u) ∈ p.K3 := by
  have le : p.K3 ≤ p.K3.comap (m.τ (c*a)) := by
    simp only [Axes.K3,Axes.base3,Axes.K0,adjoin,sup_le_iff,AddSubgroup.zmultiples_le,
      AddSubgroup.mem_comap,p.aY,p.aE,p.aT,AddSubgroup.neg_mem_iff]
    exact ⟨⟨⟨p.aP3,p.t3⟩,p.z3⟩,p.e3⟩
  exact le (r.b3 u)

variable [Finite A]

theorem B_next (u : ℕ) :
    r.B (u+1) = r.B u + r.C + r.W - r.shift u + if r.fe u then m.τ (c*a) p.P else 0 := by
  unfold B Fo Fe shift fo fe
  rw [ticks_outer r.J_pos (Nat.sub_le ..),ticks_outer r.J_pos r.j_le,
    add_smul,add_smul,add_smul,one_smul]
  split <;> split <;> simp only [zero_smul,one_smul] <;> abel

theorem Cplus : r.C + r.V = r.I • r.V := by
  rw [Inner.C,← succ_nsmul,Nat.sub_add_cancel r.I_pos]

theorem final_move (u : ℕ) {s : ℕ} (e : s+1=r.I*p.L) :
    r.B (u+1) = (if r.fe u then m.τ (c*a) p.P else 0) + p.Q + r.oddStem u s := by
  have h := r.final_stem u e
  rw [← r.Cplus] at h
  rw [r.B_next,Inner.W]
  rw [show r.B u = p.Y + p.Q + r.oddStem u s - (r.C+r.V) + r.shift u by rw [h];abel]
  abel

theorem odd_adjust (u s : ℕ) :
    r.oddLabel u s - (m.τ (c*a) (r.B (u+1)) + r.phase s + m.τ (c*a) (r.pinch s) -
      m.τ (c*a) (r.C+r.W)) ∈ p.K0 := by
  have sq : (c*a)*(c*a) ∈ commutator G := by simpa [pow_two] using square_commutator p.hc p.ha
  rw [oddLabel,oddStem,evenLabel,r.B_next]
  simp only [map_add,map_sub,r.aPhase]
  by_cases f : r.fe u
  · rw [if_pos f,← m.mul,m.idle sq]
    convert p.K0.neg_mem p.p0 using 1
    abel
  rw [if_neg f,map_zero]
  convert p.K0.zero_mem using 1
  abel

end
end Gillibert.Clique.Whole.Layout
end

section
namespace Gillibert.Clique.Whole.Layout
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {m : Action A G} {a b c : G}
  {p : Axes m a b c} (r : Layout p)

abbrev Rows := Fin (r.H*r.J) × Fin (r.I*p.L)

def correction (n : ℕ) :=
  (if r.k-1 ≤ n ∧ n+1 < p.L then 0 else p.Y) - m.τ (c*a) (r.C+r.W)

theorem correction3 (n : ℕ) : r.correction n ∈ p.K3 := by
  apply p.K3.sub_mem
  · split
    · exact p.K3.zero_mem
    exact p.y3
  rw [map_add,Inner.C,map_nsmul,r.aV,Inner.W,map_sub,r.aV,p.aY]
  exact p.K3.add_mem (p.K3.nsmul_mem r.v3 _) (p.K3.sub_mem r.v3 p.z3)

variable [Finite A]

theorem chart {f : Fin (r.H*r.J) → A} {g : ℕ → A}
    (b : Chart r.K1 p.K3 f) (small : ∀u, g u ∈ p.K3) :
    Chart p.K0 p.K4 (fun w : r.Rows => f w.1 + r.phase w.2 + g (w.2.val%p.L)) := by
  have q : Chart p.K3 p.K4 (fun i : Fin p.L => i.val • p.Q) := digit _ _
  have s := q.bind (fun i => b.translate
    (p.K3.add_mem (p.K3.nsmul_mem p.e3 (min i.val (r.k-1))) (small i.val))) r.le13
  have v := digit p.K0 r.V
  have t := s.bind (fun _ => v) r.le01
  let e : r.Rows ≃ (Fin p.L × Fin (r.H*r.J)) × Fin r.I :=
    { toFun := fun w => ((w.2.modNat,w.1),w.2.divNat)
      invFun := fun w => (w.1.2,finProdFinEquiv (w.2,w.1.1))
      left_inv := fun w => Prod.ext rfl (finProdFinEquiv.apply_symm_apply _)
      right_inv := by
        rintro ⟨⟨j,k⟩,i⟩
        have h := finProdFinEquiv.symm_apply_apply (i,j)
        rw [finProdFinEquiv_symm_apply] at h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2 rfl) h.1 }
  apply (t.reindex e).adjust
  intro w
  rw [phase,ticks_split]
  change f w.1 + ((w.2.val%p.L) • p.Q + min (w.2.val%p.L) (r.k-1) • p.E +
    (w.2.val/p.L) • r.V) + g (w.2.val%p.L) -
    ((w.2.val%p.L) • p.Q + (f w.1 + (min (w.2.val%p.L) (r.k-1) • p.E + g (w.2.val%p.L))) +
      (w.2.val/p.L) • r.V) ∈ p.K0
  convert p.K0.zero_mem using 1
  abel

theorem even_chart : Chart p.K0 p.K4 (fun w : r.Rows => r.evenLabel w.1 w.2) := by
  simpa only [evenLabel,add_zero] using r.chart (g := fun _ => 0) r.B_chart (fun _ => p.K3.zero_mem)

theorem second_chart : Chart p.K0 p.K4 (fun w : r.Rows => r.oddLabel w.1 w.2) := by
  apply (r.chart r.odd_chart r.correction3).adjust
  intro w
  have h := r.odd_adjust w.1 w.2
  rw [sub_eq_add_neg (m.τ (c*a) (r.B (w.1.val+1)) + r.phase w.2 + m.τ (c*a) (r.pinch w.2)),add_assoc (m.τ (c*a) (r.B (w.1.val+1)) + r.phase w.2)
    (m.τ (c*a) (r.pinch w.2)) (-m.τ (c*a) (r.C+r.W))] at h
  have e : m.τ (c*a) (r.pinch w.2) = if r.k-1 ≤ w.2.val%p.L ∧ w.2.val%p.L+1 < p.L
      then 0 else p.Y := by
    unfold pinch lo
    split
    · exact map_zero _
    rfl
  rw [e,← sub_eq_add_neg] at h
  exact h

theorem last_out {s : ℕ} (e : s+1=r.I*p.L)
    (j : ℕ) : r.oddLabel j s ∉ p.K3 := by
  intro h
  have t := p.K3.sub_mem h (p.le03 (r.odd_adjust j s))
  rw [sub_sub_cancel] at t
  have hit : m.τ (c*a) (r.pinch s) - m.τ (c*a) (r.C+r.W) ∈ p.K3 := by
    have q := r.correction3 (s%p.L)
    unfold pinch lo correction at *
    split <;> rename_i s'
    · rw [if_pos s'] at q
      rwa [map_zero]
    rw [if_neg s'] at q
    exact q
  have z : r.phase s ∈ p.K3 := by
    convert p.K3.sub_mem (p.K3.sub_mem t hit) (r.aB3 (j+1)) using 1
    abel
  have a : p.Q ∈ p.K3 := by
    have t' := r.phase_next s
    rw [e,r.phase_end,pinch,if_neg (r.last_up e)] at t'
    change _ = _ + p.Y at t'
    convert p.K3.sub_mem (p.K3.sub_mem (p.K3.sub_mem (p.K3.nsmul_mem r.v3 r.I)
      p.y3) p.z3) z using 1
    rw [t']
    abel
  have u : QuotientAddGroup.mk' p.K3 p.Q = 0 := (QuotientAddGroup.eq_zero_iff _).mpr a
  have l : p.L = 1 := by rw [Axes.L,period,u,addOrderOf_zero]
  have hi := r.bound
  have lo := r.two
  omega

end
end Gillibert.Clique.Whole.Layout
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical Pointwise
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G}

namespace Axes

variable [Finite G] {m : Action A G} (p : Axes m a b c)

include p

theorem cross (u : Independent a b c) : c*a ∉ rowGroup a b := by
  intro h
  let H := commutator G ⊔ Subgroup.zpowers b
  have : H.Normal := normal_above le_sup_left
  have e := two_cases (H := H) (x := a) (by rw [by_inv p.ha]; exact H.one_mem) h
  rw [mul_assoc,by_inv p.ha,mul_one] at e
  have b2 : b*b ∈ commutator G := by rw [by_inv p.hb];exact (commutator G).one_mem
  rcases e with q|q
  · exact (two_cases b2 q).elim u.ca u.cab
  exact (two_cases b2 q).elim u.c0 u.cb

theorem opposite (u : Independent a b c) : c ∉ armGroup a b c := by
  intro h
  let H := commutator G ⊔ Subgroup.zpowers b
  have : H.Normal := normal_above le_sup_left
  have sq : (c*a)*(c*a) ∈ H :=
    Subgroup.mem_sup_left (by rw [← pow_two]; exact square_commutator p.hc p.ha)
  have e := two_cases sq h
  rw [← mul_assoc,by_inv p.hc,one_mul] at e
  have b2 : b*b ∈ commutator G := by rw [by_inv p.hb];exact (commutator G).one_mem
  rcases e with q|q
  · exact (two_cases b2 q).elim u.c0 u.cb
  exact (two_cases b2 q).elim u.a0 u.ab

theorem row_covered (gen : Generates a b c) (g : G) :
    ∃t, g*(m.ι t)⁻¹ ∈ base a b ∨ g*(m.ι t*(c*a))⁻¹ ∈ base a b := by
  let H := rowGroup a b
  let D := base a b
  have : H.Normal := row_normal _ _
  have top : H ⊔ Subgroup.zpowers (c*a) = ⊤ := by
    have a1 : a ∈ H ⊔ Subgroup.zpowers (c*a) :=
      Subgroup.mem_sup_left (row_le a b (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
    apply gen _ a1 (Subgroup.mem_sup_left (row_le a b (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))))
    simpa using (H ⊔ Subgroup.zpowers (c*a)).mul_mem
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers (c*a)))
      ((H ⊔ Subgroup.zpowers (c*a)).inv_mem a1)
  have eq : H = D ⊔ commutator G := by
    unfold H rowGroup D base
    ac_rfl
  have prod : (H:Set G) = (D:Set G)*(commutator G:Set G) := by
    rw [eq,Subgroup.coe_mul_of_left_le_normalizer_right _ _ Subgroup.le_normalizer_of_normal]
  have rep (y : G) (hy : y ∈ H) : ∃ t, y*(m.ι t)⁻¹ ∈ D := by
    obtain ⟨d,hd,z,hz,rfl⟩ := (show y ∈ (D:Set G)*(commutator G:Set G) from prod ▸ hy)
    obtain ⟨t,rfl⟩ := (m.mem z).mp hz
    exact ⟨t,by simpa using hd⟩
  have sq : (c*a)*(c*a) ∈ H := row_mem a b (by rw [← pow_two];exact square_commutator p.hc p.ha)
  rcases two_cases sq (show g ∈ H ⊔ Subgroup.zpowers (c*a) by rw [top];trivial) with h|h
  · obtain ⟨t,ht⟩ := rep _ h
    exact ⟨t,.inl ht⟩
  have h' : g*(c*a)⁻¹ ∈ H := by simpa [mul_assoc] using H.mul_mem h (H.inv_mem sq)
  obtain ⟨t,ht⟩ := rep _ h'
  exact ⟨t,.inr (by rwa [mul_inv_rev,← mul_assoc])⟩

theorem row_kernel [Finite A] (u : Independent a b c) (t : A) :
    m.ι t ∈ base a b ↔ t ∈ AddSubgroup.zmultiples p.P := by
  rw [← m.cyclic,p.ip]
  have ad : a ∈ base a b := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have bd : b ∈ base a b := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  let M := commutator G
  let P := Subgroup.zpowers ((a*b)^2)
  have le : P ≤ M := Subgroup.zpowers_le.mpr (square_commutator p.ha p.hb)
  refine ⟨?_,fun h => Subgroup.zpowers_le.mpr ((base a b).pow_mem ((base a b).mul_mem ad bd) 2) h⟩
  intro h
  have e := base_mul p.ha p.hb
  obtain ⟨w,hw,z,hz,eq⟩ := (show m.ι t ∈ (Subgroup.zpowers b : Set G)*Subgroup.zpowers (a*b)
    by rw [← e];exact h)
  change w*z = m.ι t at eq
  have k : w*z ∈ M := eq.symm ▸ m.mem' t
  rw [← eq]
  rcases cyclic_pair hz with h|⟨y,hy,rfl⟩
  · have wm : w ∈ M := by simpa using M.mul_mem k (M.inv_mem (le h))
    rcases (two_mem p.hb).mp hw with e|e
    · rwa [e,one_mul]
    exact (u.b0 (e ▸ wm)).elim
  have wm : w*(a*b) ∈ M := by simpa [← mul_assoc] using M.mul_mem k (M.inv_mem (le hy))
  rcases (two_mem p.hb).mp hw with e|e
  · exact (u.ab (by rwa [e,one_mul] at wm)).elim
  rw [e,← mul_assoc] at wm
  exact (u.a0 (by simpa [mul_assoc,← mul_assoc b b,inv_of_order_two p.hb,by_inv p.hb] using
    (inferInstance : M.Normal).conj_mem _ wm b)).elim


end Axes

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G}
  {ρ : Action A G} {χ : Axes ρ a b c}

structure Ride (d : Layout χ) where
  ha : orderOf a = 2
  hb : orderOf b = 2
  hc : orderOf c = 2
  ab : a ≠ b
  ι : A → G
  zero : ι 0 = 1
  add : ∀u v, ι (u+v) = ι u * ι v
  alpha : ∀u, c*a*ι u = ι (ρ.τ (c*a) u)*(c*a)
  beta : ∀u, b*ι u = ι (ρ.τ b u)*b
  P : ι χ.P = (a*b)^2
  Q : ι χ.Q = c*a*(c*a)
  Z : c*a*b = b*(c*a)*ι χ.Z
  inD : ∀t, ι t ∈ base a b ↔ t ∈ χ.K0
  spans : ∀g, ∃t, g*(ι t)⁻¹ ∈ base a b ∨ g*(ι t*(c*a))⁻¹ ∈ base a b
  line : Subgroup G
  lineD : base a b ≤ line
  lineM : ∀t, ι t ∈ line
  cross : c*a ∉ line
  band : Subgroup G
  bandB : b ∈ band
  bandX : c*a ∈ band
  bandM : ∀t, ι t ∈ band
  opposite : c ∉ band

namespace Ride

variable {d : Layout χ} (m : Ride d)

theorem neg (u : A) : m.ι (-u) = (m.ι u)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [← m.add,neg_add_cancel,m.zero]) |>.symm

theorem sub (u v : A) : m.ι (u-v) = m.ι u * (m.ι v)⁻¹ := by
  rw [sub_eq_add_neg,m.add,m.neg]

theorem minusB : c*(b*a) = c*a*b*m.ι (-χ.P) := by
  rw [m.neg,m.P,pow_two]
  simp only [mul_inv_rev,inv_of_order_two m.ha,inv_of_order_two m.hb]
  calc
    _ = c*a*b*((a*b)⁻¹*(a*b)⁻¹) := by
      rw [mul_assoc c a b,mul_assoc c (a*b),← mul_assoc (a*b),mul_inv_cancel,one_mul,
        mul_inv_rev,inv_of_order_two m.ha,inv_of_order_two m.hb]
    _ = _ := by rw [mul_inv_rev,inv_of_order_two m.ha,inv_of_order_two m.hb]

def useB (d : Layout χ) (s : ℕ) : Prop := s ≠ 0 ∧ ¬d.lo (s-1)

def g (k s : ℕ) := (if useB d s then b else 1) * m.ι (d.evenStem k s)
def h (k s : ℕ) := (if d.lo s then 1 else b) * (c*a) * m.ι (d.oddStem k s)

def evenExit (d : Layout χ) (k s : ℕ) :=
  if s = 0 ∧ d.fo k then Exit.skipA
  else if (useB d s ↔ ¬d.lo s) then Exit.full else Exit.skipB

def oddExit (d : Layout χ) (k s : ℕ) :=
  if s+1 = d.I*χ.L then (if d.fe k then Exit.skipA else Exit.skipB) else Exit.full

theorem g_zero (k : ℕ) : m.g k 0 = m.ι (d.B k) := by
  simp [g,useB]

theorem g_mem (k s : ℕ) : m.g k s ∈ m.band := by
  apply m.band.mul_mem _ (m.bandM _)
  split
  · exact m.bandB
  exact m.band.one_mem

theorem h_mem (k s : ℕ) : m.h k s ∈ m.band := by
  apply m.band.mul_mem _ (m.bandM _)
  apply m.band.mul_mem _ m.bandX
  split
  · exact m.band.one_mem
  exact m.bandB

theorem next_pair (k s : ℕ) : c*((evenExit d k s).leave a b (m.g k s)) = m.h k s := by
  by_cases z : s = 0
  · subst s
    rw [m.g_zero]
    by_cases f : d.fo k
    · simp only [evenExit,h,d.not_lo_zero,if_false,true_and,if_pos f,Exit.leave]
      rw [← mul_assoc,m.minusB,m.Z]
      simp only [Layout.oddStem,Layout.evenLabel,d.phase_zero,add_zero,
        Layout.pinch,d.not_lo_zero,if_false,Layout.shift,if_pos f]
      rw [show d.B k + χ.Z - χ.P = χ.Z + (-χ.P + d.B k) by abel]
      simp only [m.add,mul_assoc]
    simp only [evenExit,useB,h,d.not_lo_zero,f,false_and,true_and,ne_eq,not_true_eq_false,
      iff_true,not_false_eq_true,if_false,Exit.leave]
    rw [← mul_assoc,← mul_assoc,m.Z]
    simp only [Layout.oddStem,Layout.evenLabel,d.phase_zero,add_zero,
      Layout.pinch,d.not_lo_zero,if_false,Layout.shift,f,sub_zero]
    rw [add_comm,m.add]
    simp only [mul_assoc]
  have o : d.oddStem k s = d.pinch s + d.evenStem k s := by
    simp only [Layout.oddStem,Layout.evenStem,if_neg z]
    abel
  have r : c*((evenExit d k s).leave a b (m.g k s)) =
      (c*a)*(if d.lo s then 1 else b)*m.ι (d.evenStem k s) := by
    by_cases u : useB d s <;> by_cases p : d.lo s <;>
      simp [evenExit,z,u,p,Exit.leave,g,mul_assoc,by_inv m.hb,← mul_assoc b b]
  rw [r,h,o,m.add]
  by_cases p : d.lo s
  · simp [Layout.pinch,p,m.zero]
  simp only [Layout.pinch,if_neg p,m.Z,mul_assoc]

end Ride
end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

namespace Ride

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G} {ρ : Action A G}
  {χ : Axes ρ a b c} {d : Layout χ}
  (m : Ride d)

theorem xbx : c*a*b*(c*a) = b*m.ι (χ.Y+χ.Q) := by
  rw [m.Z,mul_assoc b (c*a),m.alpha,show ρ.τ (c*a) χ.Z = χ.Y from rfl,m.add,m.Q]
  simp only [mul_assoc]

theorem next_step (k s : ℕ) (e : s+1≠d.I*χ.L) :
    c*((oddExit d k s).leave a b (m.h k s)) = m.g k (s+1) := by
  rw [oddExit,if_neg e,Exit.leave,← mul_assoc,h,g,d.next_stem]
  by_cases p : d.lo s
  · simp [p,useB,Layout.pinch,m.add,m.Q,mul_assoc]
  simp only [p,if_false,Layout.pinch,show ρ.τ (c*a) χ.Z = χ.Y from rfl,useB,Nat.add_sub_cancel,ne_eq,Nat.succ_ne_zero,
    not_false_eq_true,and_self,if_true,m.add]
  rw [← mul_assoc,← mul_assoc,m.xbx,m.add]
  simp only [mul_assoc]

variable [Finite A]

omit [Finite A] in
theorem minusB_b : c*a*b*m.ι (-χ.P)*b = c*a*m.ι χ.P := by
  rw [mul_assoc (c*a) b,m.beta,map_neg,χ.invP.2,neg_neg,mul_assoc (c*a),mul_assoc (m.ι χ.P),by_inv m.hb,mul_one]

theorem next_wrap (k : ℕ) {s : ℕ} (e : s+1=d.I*χ.L) :
    c*((oddExit d k s).leave a b (m.h k s)) = m.g (k+1) 0 := by
  rw [oddExit,if_pos e,h,if_neg (d.last_up e),m.g_zero,d.final_move k e]
  split
  · rw [Exit.leave,← mul_assoc,m.minusB,← mul_assoc,← mul_assoc,m.minusB_b,
      m.alpha,m.add,m.add,m.Q]
    simp only [mul_assoc]
  rw [Exit.leave,← mul_assoc,← mul_assoc c,← mul_assoc,← mul_assoc,
    mul_assoc (c*a) b b,by_inv m.hb,mul_one,zero_add,m.add,m.Q]

abbrev Orders (d : Layout χ) := d.Rows × Bool

def start (w : Orders d) : G :=
  if w.2 then m.h w.1.1 w.1.2 else m.g w.1.1 w.1.2

def finish (d : Layout χ) (w : Orders d) : Exit :=
  if w.2 then oddExit d w.1.1 w.1.2 else evenExit d w.1.1 w.1.2

theorem steps : (schedule (d.H*d.J) (d.I*χ.L)).IsChain
    (fun i j => c*((finish d i).leave a b (m.start i)) = m.start j) := by
  refine schedule_chain (Nat.mul_pos d.I_pos d.L_pos) (fun i => m.next_pair i.1 i.2) ?_ ?_
  · intro i j k e
    change c*((oddExit d i j).leave a b (m.h i j)) = m.g i k
    rw [← e]
    exact m.next_step i j (e ▸ k.isLt |>.ne)
  intro i j t z e h u
  change c*((oddExit d i t).leave a b (m.h i t)) = m.g j z
  rw [← e,u]
  exact m.next_wrap i h

end Ride
end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G]

namespace Ride

variable {a b c : G} {ρ : Action A G} {χ : Axes ρ a b c} {d : Layout χ}
  (m : Ride d)

theorem same_iff (u v : A) :
    Same (base a b) (m.ι u) (m.ι v) ↔ u-v ∈ χ.K0 := by
  rw [← m.inD,m.sub];rfl

theorem g_seat (k s : ℕ) :
    Same (base a b) (m.g k s) (m.ι (d.evenLabel k s)) := by
  apply (Same.left (D := base a b) (u := if useB d s then b else 1)
    (x := m.ι (d.evenStem k s)) ?_).trans
  · rw [m.same_iff,Layout.evenStem,sub_right_comm,sub_self,zero_sub]
    apply χ.K0.neg_mem
    unfold Layout.shift
    split
    · exact χ.K0.zero_mem
    split
    · exact χ.p0
    exact χ.K0.zero_mem
  split
  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  exact (base a b).one_mem

theorem h_seat (k s : ℕ) :
    Same (base a b) (m.h k s) (m.ι (d.oddLabel k s)*(c*a)) := by
  rw [h,mul_assoc,m.alpha,Layout.oddLabel]
  apply Same.left
  split
  · exact (base a b).one_mem
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

theorem g_line (k s : ℕ) : m.g k s ∈ m.line :=
  (m.g_seat k s).mem m.lineD (m.lineM _)

theorem h_line (k s : ℕ) : m.h k s ∉ m.line := by
  intro h
  have p := (m.h_seat k s).symm.mem m.lineD h
  apply m.cross
  simpa using m.line.mul_mem (m.line.inv_mem (m.lineM (d.oddLabel k s))) p

variable [Finite A]

theorem seats (full : χ.K4 = ⊤) (g : G) : ∃i, Same (base a b) g (m.start i) := by
  obtain ⟨t,h|h⟩ := m.spans g
  · obtain ⟨i,hi⟩ := d.even_chart.full t (by rw [full];trivial)
    exact ⟨(i,false),(Same.trans h ((m.same_iff _ _).mpr hi)).trans (m.g_seat _ _).symm⟩
  obtain ⟨i,hi⟩ := d.second_chart.full t (by rw [full];trivial)
  exact ⟨(i,true),(Same.trans h (((m.same_iff _ _).mpr hi).right (c*a))).trans (m.h_seat _ _).symm⟩

theorem apart (i j : Orders d) (p : Same (base a b) (m.start i) (m.start j)) : i = j := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · have h := (m.g_seat i.1 i.2).symm.trans (p.trans (m.g_seat j.1 j.2))
    exact congrArg (·,false) (d.even_chart.apart i j ((m.same_iff _ _).mp h))
  · exact (m.h_line j.1 j.2 (p.symm.mem m.lineD (m.g_line i.1 i.2))).elim
  · exact (m.h_line i.1 i.2 (p.mem m.lineD (m.g_line j.1 j.2))).elim
  have h := (m.h_seat i.1 i.2).symm.trans (p.trans (m.h_seat j.1 j.2))
  exact congrArg (·,true) (d.second_chart.apart i j ((m.same_iff _ _).mp h.strip))

end Ride
end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

namespace Ride

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G} {ρ : Action A G} {χ : Axes ρ a b c} {d : Layout χ}
  (m : Ride d)

theorem start_band (i : Orders d) : m.start i ∈ m.band := by
  unfold start
  split
  · exact m.h_mem _ _
  exact m.g_mem _ _

theorem first_odd_seat (k : ℕ) :
    Same (base a b) (b*(c*a)*m.g k 0) (m.ι (ρ.τ (c*a) (d.B k))*(c*a)) := by
  rw [m.g_zero,mul_assoc,m.alpha]
  exact Same.left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) _

variable [Finite A]

omit [Finite A] in
theorem final_even_seat (k : ℕ) {s : ℕ} (e : s+1=d.I*χ.L) :
    Same (base a b) (b*(c*a)*m.h k s) (m.g k 0) := by
  rw [h,if_neg (d.last_up e),m.g_zero]
  have eq : b*(c*a)*(b*(c*a)*m.ι (d.oddStem k s)) = m.ι (χ.Y+χ.Q+d.oddStem k s) := by
    rw [m.add,← mul_assoc (b*(c*a)),← mul_assoc (b*(c*a)) b (c*a),mul_assoc b (c*a) b,
      mul_assoc b _ (c*a),m.xbx,← mul_assoc b b,by_inv m.hb,one_mul]
  rw [eq,m.same_iff,d.final_stem k e]
  have t : d.shift k ∈ χ.K0 := by
    unfold Layout.shift
    split
    · exact χ.p0
    exact χ.K0.zero_mem
  have h : d.I • d.V ∈ χ.K0 := period_mem _ _
  convert χ.K0.sub_mem h t using 1
  abel

theorem safe (i j : Orders d) (p : finish d i = Exit.skipA)
    (q : finish d j = Exit.skipB) (eq : m.start j = b*(c*a)*m.start i) : False := by
  rcases i with ⟨⟨k,s⟩,_|_⟩
  · change evenExit d k s = _ at p
    have e : s.val = 0 ∧ d.fo k := by
      by_contra t
      simp only [evenExit,if_neg t] at p
      split at p <;> contradiction
    change m.start j = b*(c*a)*m.g k s at eq
    rw [e.1] at eq
    have seat := m.first_odd_seat k
    rw [← eq] at seat
    rcases j with ⟨⟨l,u⟩,_|_⟩
    · have h := seat.symm.mem m.lineD (m.g_line l u)
      exact m.cross (by simpa using m.line.mul_mem (m.line.inv_mem (m.lineM (ρ.τ (c*a) (d.B k)))) h)
    change oddExit d l u = _ at q
    have t : u.val+1 = d.I*χ.L := by
      by_contra h
      simp [oddExit,h] at q
    have r := (m.h_seat l u).symm.trans seat
    have h := (m.same_iff _ _).mp r.strip
    exact d.last_out t l (by simpa using χ.K3.add_mem (χ.le03 h) (d.aB3 k))
  change oddExit d k s = _ at p
  have z : s.val+1=d.I*χ.L ∧ d.fe k := by
    unfold oddExit at p
    split at p
    · split at p
      · exact ⟨‹_›,‹_›⟩
      contradiction
    contradiction
  let t : Fin (d.I*χ.L) := ⟨0,Nat.mul_pos d.I_pos d.L_pos⟩
  have e : j = ((k,t),false) := by
    apply m.apart
    rw [eq]
    exact m.final_even_seat k z.1
  rw [e] at q
  change evenExit d k 0 = _ at q
  simp [evenExit,d.nesting k z.2] at q

end Ride
end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole.Ride
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G} {ρ : Action A G} {χ : Axes ρ a b c} {d : Layout χ}
  (m : Ride d)

theorem miss_row {i : Orders d} {g : G} (p : (finish d i).miss a b (m.start i) g) :
    Same (base a b) g (m.start i) := by
  cases h : finish d i with
  | full => rw [h] at p; contradiction
  | skipB =>
    rw [h,Exit.miss] at p
    rw [p]
    exact Same.left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) _
  | skipA =>
    rw [h,Exit.miss] at p
    rw [p]
    exact Same.left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) _

theorem a_out : a ∉ m.band := by
  intro h
  apply m.opposite
  simpa using m.band.mul_mem m.bandX (m.band.inv_mem h)

variable [Finite A]

theorem miss_near {i j : Orders d} {g s : G} (p : (finish d i).miss a b (m.start i) g)
    (q : (finish d j).miss a b (m.start j) (s*g)) (hs : s ∈ base a b)
    (ne : orderOf s = 2) : False := by
  have e : j = i := m.apart _ _
    ((m.miss_row q).symm.trans ((Same.left hs g).trans (m.miss_row p)))
  subst j
  have f : s*g = g := by
    cases t : finish d i <;> rw [t,Exit.miss] at p q
    · contradiction
    · exact q.trans p.symm
    exact q.trans p.symm
  exact two_nontrivial ne (mul_right_cancel (f.trans (one_mul g).symm))

theorem miss_c {i j : Orders d} {g : G} (p : (finish d i).miss a b (m.start i) g)
    (q : (finish d j).miss a b (m.start j) (c*g)) : False := by
  have x := m.start_band i
  have y := m.start_band j
  cases r : finish d i <;> cases t : finish d j <;> rw [r,Exit.miss] at p <;>
    rw [t,Exit.miss] at q <;> try contradiction
  · have h := m.band.mul_mem m.bandB y
    rw [← q] at h
    have hg : g ∈ m.band := p.symm ▸ m.band.mul_mem m.bandB x
    exact m.opposite (by simpa using m.band.mul_mem h (m.band.inv_mem hg))
  · apply m.safe j i t r
    rw [mul_assoc b, mul_assoc c,← q,← mul_assoc c,by_inv m.hc,one_mul,p,
      ← mul_assoc,by_inv m.hb,one_mul]
  · apply m.safe i j r t
    rw [mul_assoc b,mul_assoc c,← p,q,← mul_assoc,by_inv m.hb,one_mul]
  have h := m.band.mul_mem m.bandX x
  rw [mul_assoc,← p,q] at h
  exact m.a_out (by simpa using m.band.mul_mem h (m.band.inv_mem y))

include m in
theorem solve [Finite G] (full : χ.K4=⊤) {S : Set G} (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (all : ∀s ∈ S, s = a ∨ s = b ∨ s = c)
    (ord : ∀s : S, orderOf (s:G) = 2) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨l,nd,ch,miss⟩ := ordered m.ha m.hb m.ab ma mb mc m.start (finish d) schedule_nd
    scheduled m.steps (m.seats full) m.apart
  apply dominated ord ⟨a,ma⟩ nd ch
  intro s g ng
  by_contra ng'
  obtain ⟨i,p⟩ := miss _ ng
  obtain ⟨j,q⟩ := miss _ ng'
  rcases all s s.property with e|e|e
  · exact m.miss_near p q (by rw [e]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (ord s)
  · exact m.miss_near p q (by rw [e]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (ord s)
  rw [e] at q
  exact m.miss_c p q



end
end Gillibert.Clique.Whole.Ride
end

section
namespace Gillibert.Clique.Whole
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] [Finite A] [Finite G]
  {m : Action A G} {a b c : G}

def Axes.ride (p : Axes m a b c) (u : Independent a b c) (gen : Generates a b c)
    (r : Layout p) : Ride r where
  ha := p.ha
  hb := p.hb
  hc := p.hc
  ab := by
    intro e
    apply u.ab
    rw [← e,by_inv p.ha]
    exact (commutator G).one_mem
  ι := m.ι
  zero := m.zero
  add := m.add
  alpha := m.twist _
  beta := m.twist _
  P := p.ip
  Q := by rw [p.iq,pow_two]
  Z := p.iZ
  inD := p.row_kernel u
  spans := p.row_covered gen
  line := rowGroup a b
  lineD := row_le _ _
  lineM := fun _ => row_mem _ _ (m.mem' _)
  cross := p.cross u
  band := armGroup a b c
  bandB := Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  bandX := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  bandM := fun _ => Subgroup.mem_sup_left (Subgroup.mem_sup_left (m.mem' _))
  opposite := p.opposite u


omit [Finite G] in
theorem Axes.sort (p : Axes m a b c) (large : 3 ≤ addOrderOf p.U) :
    p.Good ∨ p.rev.Good := by
  have large' : 3 ≤ addOrderOf p.rev.U := by rw [p.revU,addOrderOf_neg]; exact large
  by_cases t : Odd (addOrderOf p.T)
  · exact Or.inl ⟨large,Or.inl t⟩
  by_cases n : Odd (addOrderOf p.N)
  · exact Or.inr ⟨large',Or.inl (by rw [p.revT];exact n)⟩
  have te : Even (addOrderOf p.T) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at t;omega)
  have ne : Even (addOrderOf p.N) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at n;omega)
  by_cases e : 4 ≤ addOrderOf p.N
  · exact Or.inl ⟨large,Or.inr (Or.inr ⟨ne,e⟩)⟩
  by_cases h : 4 ≤ addOrderOf p.T
  · exact Or.inr ⟨large',Or.inr (Or.inr (by rw [p.revN];exact ⟨te,h⟩))⟩
  have pt := addOrderOf_pos p.T
  have pn := addOrderOf_pos p.N
  rw [Nat.even_iff] at ne te
  have two : addOrderOf p.T = 2 := by omega
  exact Or.inl ⟨large,Or.inr (Or.inl ⟨by rw [← two,addOrderOf_nsmul_eq_zero],by omega⟩)⟩

omit [Finite G] [Finite A] in
theorem Axes.ind_rev (p : Axes m a b c) (u : Independent a b c) : Independent c b a := by
  refine ⟨u.c0,u.b0,u.a0,u.cb,flip_out u.ca,u.ab,?_⟩
  intro h
  apply u.cab
  have q := (commutator G).mul_mem (square_commutator p.hc p.ha) h
  simpa only [pow_two,mul_assoc,← mul_assoc a a,← mul_assoc c c,by_inv p.ha,by_inv p.hc,one_mul] using q

variable {S : Set G}

theorem Axes.of_U (p : Axes m a b c) (u : Independent a b c) (gen : Generates a b c)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S) (all : ∀s∈S,s=a ∨ s=b ∨ s=c)
    (ord : ∀s : S, orderOf (s:G) = 2) (large : 3 ≤ addOrderOf p.U) :
    ∃ (v w : Vertex G S) (path : (gGraph G S).Walk v w), path.IsHamiltonian := by
  rcases p.sort large with good|good
  · obtain ⟨r⟩ := Layout.exists_layout good
    exact (p.ride u gen r).solve (p.top gen) ma mb mc all ord
  obtain ⟨r⟩ := Layout.exists_layout good
  have gen' : Generates c b a := fun H i j k => gen H k j i
  exact (p.rev.ride (p.ind_rev u) gen' r).solve (p.rev.top gen') mc mb ma
    (fun s hs => by have := all s hs;tauto) ord

theorem Axes.large (p : Axes m a b c) (u : Independent a b c) (gen : Generates a b c)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S) (all : ∀s∈S,s=a ∨ s=b ∨ s=c)
    (ord : ∀s : S, orderOf (s:G) = 2)
    (big : 3 ≤ addOrderOf p.U ∨ 3 ≤ addOrderOf p.N ∨ 3 ≤ addOrderOf p.T) :
    ∃ (v w : Vertex G S) (path : (gGraph G S).Walk v w), path.IsHamiltonian := by
  rcases big with h|h|h
  · exact p.of_U u gen ma mb mc all ord h
  · have gen' : Generates b a c := fun H i j k => gen H j i k
    exact p.swap.of_U (u.swap p.ha p.hb) gen' mb ma mc
      (fun s hs => by have := all s hs;tauto) ord h
  have gen' : Generates b c a := fun H i j k => gen H k i j
  exact p.rev.swap.of_U ((p.ind_rev u).swap p.hc p.hb) gen' mb mc ma
    (fun s hs => by have := all s hs;tauto) ord (by rw [p.rev.swapU,p.revN];exact h)



end
end Gillibert.Clique.Whole
end

section
open scoped Pointwise Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {C : Set G} {K H J : Subgroup G} {l w : List G}

def CircuitAt (C : Set G) (K H : Subgroup G) (a : G) : Prop :=
  ∃ (l : List G) (b c : G), Rows K H l ∧ l.IsChain (Core.Step C) ∧
    l.head? = some a ∧ l.getLast? = some b ∧ c ∈ C ∧ a⁻¹*(c*b) ∈ H

def Circuit (C : Set G) (K H : Subgroup G) : Prop :=
  ∃ a, CircuitAt C K H a

theorem CircuitAt.lists {a : G} (p : CircuitAt C K ⊥ a) : Core.Lists C K := by
  obtain ⟨l,_,_,r,ch,_⟩ := p
  exact ⟨l,r.nodup,ch,r.mem⟩

theorem Circuit.lists (p : Circuit C K ⊥) : Core.Lists C K := by
  obtain ⟨a,ha⟩ := p
  exact ha.lists

theorem Circuit.mono {D : Set G} (p : Circuit C K H) (sub : C ⊆ D) : Circuit D K H := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  exact ⟨a,l,b,c,r,ch.imp (fun {_ _} ⟨x,hx,e⟩ => ⟨x,sub hx,e⟩),hd,tl,sub hc,h⟩

theorem separate_map {m : G} (hm : m ∈ H)
    (sep : l.Pairwise (fun x y => x⁻¹*y ∉ H)) :
    (l.map (· * m)).Pairwise (fun x y => x⁻¹*y ∉ H) := by
  refine List.pairwise_map.mpr (sep.imp ?_)
  intro x y he e
  apply he
  simpa [mul_assoc] using H.mul_mem (H.mul_mem hm e) (H.inv_mem hm)

theorem Rows.shift (r : Rows K H l) (hk : H ≤ K) {m : G} (hm : m ∈ H) :
    Rows K H (l.map (· * m)) where
  separate := separate_map hm r.separate
  inside := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact K.mul_mem (r.inside y hy) (hk hm)
  cover := by
    intro x hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    exact ⟨y*m,List.mem_map.mpr ⟨y,hy,rfl⟩,by simpa [mul_assoc] using H.mul_mem (H.inv_mem hm) h⟩

theorem CircuitAt.shift (hk : H ≤ K) {a m : G} (p : CircuitAt C K H a) (hm : m ∈ H) :
    CircuitAt C K H (a*m) := by
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ := p
  refine ⟨l.map (· * m),b*m,c,r.shift hk hm,?_,?_,?_,hc,?_⟩
  · rw [List.isChain_map]
    exact ch.imp (fun {_ _} e => step_action e m)
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl
  · simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hm) h) hm

theorem Rows.rotate (r : Rows K H (l ++ w)) (hk : H ≤ K) {m : G} (hm : m ∈ H) :
    Rows K H (w ++ l.map (· * m)) where
  separate := by
    obtain ⟨hl,hw,h⟩ := List.pairwise_append.mp r.separate
    refine List.pairwise_append.mpr ⟨hw,separate_map hm hl,?_⟩
    intro x hx y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    apply h z hz x hx
    simpa [mul_assoc] using H.inv_mem (H.mul_mem e (H.inv_mem hm))
  inside := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact r.inside x (List.mem_append_right _ hx)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact K.mul_mem (r.inside z (List.mem_append_left _ hz)) (hk hm)
  cover := by
    intro x hx
    obtain ⟨y,hy,h⟩ := r.cover x hx
    rcases List.mem_append.mp hy with hy|hy
    · exact ⟨y*m,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),
        by simpa [mul_assoc] using H.mul_mem (H.inv_mem hm) h⟩
    · exact ⟨y,List.mem_append_left _ hy,h⟩

/-- Cut a directed circuit of cosets at an arbitrary point. The prefix after
the cut must be translated by the original seam element. -/
theorem Circuit.start (p : Circuit C K H) (hk : H ≤ K) {x : G} (hx : x ∈ K) :
    CircuitAt C K H x := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  obtain ⟨y,hy,e⟩ := r.cover x hx
  suffices q : CircuitAt C K H y by simpa using q.shift hk e
  obtain ⟨u,v,rfl,_⟩ := List.eq_append_cons_of_mem hy
  by_cases hu : u = []
  · subst u
    simp at hd
    subst a
    exact ⟨_,b,c,r,ch,rfl,tl,hc,h⟩
  let m := a⁻¹*(c*b)
  let d := u.getLast hu
  have ud : u.getLast? = some d := List.getLast?_eq_some_getLast hu
  have ua : u.head? = some a := by
    rw [List.head?_append,List.head?_eq_some_head hu] at hd
    rw [List.head?_eq_some_head hu]
    exact hd
  have vb : (y::v).getLast? = some b := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil y v)] at tl
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y v)]
    exact tl
  obtain ⟨p,q,z⟩ := List.isChain_append.mp ch
  obtain ⟨f,hf,ef⟩ := z d ud y rfl
  refine ⟨(y::v) ++ u.map (· * m),d*m,f,r.rotate hk h,?_,?_,?_,hf,?_⟩
  · apply q.append
    · rw [List.isChain_map]
      exact p.imp (fun {_ _} e => step_action e m)
    · intro i hi j hj
      simp only [vb,List.head?_map,ua,Option.map_some,Option.mem_def,Option.some.injEq] at hi hj
      subst i j
      exact ⟨c,hc,mul_inv_cancel_left _ _⟩
  · rw [List.head?_append]; rfl
  · rw [List.getLast?_append,List.getLast?_map,ud]; rfl
  · rw [← mul_assoc f,← ef,inv_mul_cancel_left]
    exact h

end Gillibert.Two

namespace Gillibert.Two

variable {G : Type} [Group G] {C : Set G} {K H J : Subgroup G}

/-- A conjugate of the arc-forcing subgroup, with left multiplication as our arc convention. -/
def arc (C : Set G) (g : G) : Subgroup G :=
  Subgroup.closure {z | ∃ c ∈ C, ∃ d ∈ C, z = g*(c*d⁻¹)*g⁻¹}

theorem arc_mem {g c d : G} (hc : c ∈ C) (hd : d ∈ C) :
    g*(c*d⁻¹)*g⁻¹ ∈ arc C g :=
  Subgroup.subset_closure ⟨c,hc,d,hd,rfl⟩

theorem arc_le {g : G} :
    arc C g ≤ H ↔ ∀ c ∈ C, ∀ d ∈ C, g*(c*d⁻¹)*g⁻¹ ∈ H := by
  refine ⟨fun h _ hc _ hd => h (arc_mem hc hd),fun h => (Subgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨c,hc,d,hd,rfl⟩
  exact h c hc d hd

/-- All connected directed Cayley graphs on this section have a Hamilton circuit. -/
def EveryCircuit (K H : Subgroup G) : Prop :=
  ∀ C : Set G, C.Nonempty → C ⊆ K → K ≤ H ⊔ Subgroup.closure C → Circuit C K H

theorem Circuit.lift (p : Circuit C K H) (hk : H ≤ K) (jk : J ≤ H) {g : G} (hg : g ∈ K)
    (gen : H = J ⊔ arc C g) (solve : EveryCircuit H J) : Circuit C K J := by
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ := p.start hk (K.inv_mem hg)
  rw [inv_inv] at h
  let D := {x | ∃ d ∈ C, x = g*(d*b)}
  have dh : D ⊆ H := by
    rintro _ ⟨d,hdr,rfl⟩
    have le : arc C g ≤ H := gen ▸ le_sup_right
    have w := H.mul_mem (le (arc_mem hdr hc)) h
    simpa [mul_assoc] using w
  have gen' : H ≤ J ⊔ Subgroup.closure D := by
    rw [gen]
    apply sup_le_sup_left
    apply arc_le.mpr
    intro x hx y hy
    have e (u : G) (hu : u ∈ C) : g*(u*b) ∈ Subgroup.closure D :=
      Subgroup.subset_closure ⟨u,hu,rfl⟩
    simpa [mul_assoc] using (Subgroup.closure D).mul_mem (e x hx)
      ((Subgroup.closure D).inv_mem (e y hy))
  obtain ⟨u,w,v,z,s,sw,wh,wt,⟨d,hdr,rfl⟩,endw⟩ := solve D ⟨g*(c*b),c,hc,rfl⟩ dh gen'
  have links : ∀ t ∈ D, Core.Step C b (g⁻¹*t) := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,inv_mul_cancel_left _ _⟩
  refine ⟨g⁻¹*u,repeatRows l w,b*v,d,
    r.repeatRows s jk (fun _ hx _ hy => K.mul_mem hx (hk hy)),
    repeat_chain step_action ch hd tl links sw,repeat_head hd wh,repeat_last tl wt,hdr,?_⟩
  simpa [mul_assoc] using endw

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G V : Type} [Group G] [Group V] {K H : Subgroup G} {C : Set G}

theorem lift_chain (f : G →* V) {a : G} {w : List V}
    (p : (f a::w).IsChain (Core.Step (f '' C))) :
    ∃ l : List G, (a::l).IsChain (Core.Step C) ∧ l.map f = w := by
  induction w generalizing a with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y w ih =>
    obtain ⟨_,⟨c,hc,rfl⟩,e⟩ := p.rel
    rw [← map_mul] at e
    subst y
    obtain ⟨l,ch,m⟩ := ih p.of_cons
    exact ⟨c*a::l,List.isChain_cons_cons.mpr ⟨⟨c,hc,rfl⟩,ch⟩,by rw [List.map_cons,m]⟩

theorem Circuit.comap {f : G →* V}
    (p : Circuit (f '' C) ⊤ ⊥) (sur : Function.Surjective f) :
    Circuit C ⊤ f.ker := by
  obtain ⟨a,w,b,_,r,ch,hd,tl,⟨c,hc,rfl⟩,h⟩ := p
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := sur b
  cases w with
  | nil => simp at hd
  | cons z w =>
    simp at hd
    subst z
    obtain ⟨l,cl,m⟩ := lift_chain f ch
    let u := x::l
    let d := u.getLast (List.cons_ne_nil x l)
    have ud : u.getLast? = some d := List.getLast?_eq_some_getLast _
    have mapu : u.map f = f x::w := by rw [show u = x::l from rfl,List.map_cons,m]
    have fd : f d = f y := by
      rw [← mapu,List.getLast?_map,ud] at tl
      exact Option.some.inj tl
    refine ⟨x,u,d,c,?_,cl,rfl,ud,hc,?_⟩
    · have nd := r.nodup
      rw [← mapu] at nd
      refine ⟨?_,fun _ _ => Subgroup.mem_top _,?_⟩
      · change List.Pairwise (· ≠ ·) (u.map f) at nd
        refine (List.pairwise_map.mp nd).imp ?_
        intro a b ne e
        apply ne
        exact inv_mul_eq_one.mp (by simpa using MonoidHom.mem_ker.mp e)
      · intro a _
        have hm : f a ∈ u.map f := by
          rw [mapu,r.mem]
          exact Subgroup.mem_top _
        obtain ⟨b,hb,e⟩ := List.mem_map.mp hm
        exact ⟨b,hb,MonoidHom.mem_ker.mpr (by simp [e])⟩
    · apply MonoidHom.mem_ker.mpr
      simpa [fd] using Subgroup.mem_bot.mp h

theorem EveryCircuit.comap {f : G →* V}
    (p : EveryCircuit (⊤ : Subgroup V) ⊥) (sur : Function.Surjective f) :
    EveryCircuit ⊤ f.ker := by
  intro C ne _ gen
  apply Circuit.comap _ sur
  refine p _ (ne.image f) (fun _ _ => Subgroup.mem_top _) ?_
  rw [bot_sup_eq]
  let L := Subgroup.closure (f '' C)
  have le : f.ker ⊔ Subgroup.closure C ≤ L.comap f := by
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · intro x hx
      change f x ∈ L
      rw [MonoidHom.mem_ker.mp hx]
      exact L.one_mem
    · intro x hx
      exact Subgroup.subset_closure (show f x ∈ f '' C from ⟨x,hx,rfl⟩)
  intro x _
  obtain ⟨y,rfl⟩ := sur x
  exact le (gen (Subgroup.mem_top y))

theorem Circuit.subgroup {D : Set K} (p : Circuit D ⊤ (H.subgroupOf K))
    (sub : ∀ x ∈ D, (x:G) ∈ C) : Circuit C K H := by
  obtain ⟨a,l,b,c,r,ch,hd,tl,hc,h⟩ := p
  refine ⟨a,l.map K.subtype,b,c,?_,?_,?_,?_,sub c hc,h⟩
  · refine ⟨List.pairwise_map.mpr r.separate,?_,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.2
    · intro x hx
      obtain ⟨y,hy,e⟩ := r.cover ⟨x,hx⟩ (Subgroup.mem_top _)
      exact ⟨y,List.mem_map.mpr ⟨y,hy,rfl⟩,e⟩
  · rw [List.isChain_map]
    refine ch.imp ?_
    rintro x y ⟨d,hdr,rfl⟩
    exact ⟨d,sub d hdr,rfl⟩
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

theorem EveryCircuit.subgroup (p : EveryCircuit ⊤ (H.subgroupOf K)) (hk : H ≤ K) :
    EveryCircuit K H := by
  intro C ne sub gen
  let D := K.subtype ⁻¹' C
  have ne' : D.Nonempty := by
    obtain ⟨c,hc⟩ := ne
    exact ⟨⟨c,sub hc⟩,hc⟩
  let U := H.subgroupOf K ⊔ Subgroup.closure D
  have ku : K ≤ U.map K.subtype := by
    refine gen.trans (sup_le ?_ ((Subgroup.closure_le _).mpr ?_))
    · intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,hk hx⟩,(show H.subgroupOf K ≤ U from le_sup_left) hx,rfl⟩
    · intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,sub hx⟩,(show Subgroup.closure D ≤ U from le_sup_right)
        (Subgroup.subset_closure hx),rfl⟩
  have ut : ⊤ ≤ U := by
    intro x _
    obtain ⟨y,hy,h⟩ := Subgroup.mem_map.mp (ku x.2)
    exact (show y = x from Subtype.ext h) ▸ hy
  exact (p D ne' (fun _ _ => Subgroup.mem_top _) ut).subgroup (fun _ hx => hx)

theorem EveryCircuit.section (hk : H ≤ K) [(H.subgroupOf K).Normal]
    (p : EveryCircuit (⊤ : Subgroup (K ⧸ H.subgroupOf K)) ⊥) :
    EveryCircuit K H := by
  have h := p.comap (QuotientGroup.mk'_surjective (H.subgroupOf K))
  rw [QuotientGroup.ker_mk'] at h
  exact h.subgroup hk

end Gillibert.Two
end

section
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {K H : Subgroup G} {C : Set G}

/-- A generator of a finite cyclic group spells out a directed circuit. -/
theorem circuit_of_generator [Finite G] {c : G} (hc : c ∈ C)
    (gen : ∀ x : G, x ∈ Subgroup.zpowers c) : Circuit C ⊤ ⊥ := by
  let n := orderOf c - 1
  have hn : n + 1 = orderOf c := Nat.sub_add_cancel (orderOf_pos c)
  let l := (List.range (n+1)).map (c ^ ·)
  refine ⟨1,l,c^n,c,?_,?_,?_,?_,hc,?_⟩
  · refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem ?_),
      fun _ _ => Subgroup.mem_top _,?_⟩
    · intro i j hi hj lt e
      rw [List.mem_range,hn] at hi hj
      exact lt.ne (pow_injOn_Iio_orderOf (x := c) hi hj (inv_mul_eq_one.mp (Subgroup.mem_bot.mp e)))
    · intro x _
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (gen x))
      exact ⟨x,List.mem_map.mpr ⟨i,List.mem_range.mpr (hn.symm ▸ Finset.mem_range.mp hi),e⟩,
        by simp⟩
  · unfold l
    rw [List.isChain_map]
    exact (List.isChain_range _ _).mpr (fun i _ => ⟨c,hc,pow_succ' _ _⟩)
  · simp [l,List.head?_range]
  · simp [l,List.getLast?_range]
  · rw [← pow_succ',hn,pow_orderOf_eq_one]
    simp

theorem quotient_generated [H.Normal] (gen : ⊤ ≤ Subgroup.closure C) {c : G}
    (incl : ∀ x ∈ C, (QuotientGroup.mk' H) x ∈ Subgroup.zpowers ((QuotientGroup.mk' H) c)) :
    ∀ x : G ⧸ H, x ∈ Subgroup.zpowers ((QuotientGroup.mk' H) c) := by
  let f := QuotientGroup.mk' H
  have le : Subgroup.closure C ≤ (Subgroup.zpowers (f c)).comap f :=
    (Subgroup.closure_le _).mpr (fun x hx => incl x hx)
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
  exact le (gen (Subgroup.mem_top y))

/-- If every arc has the same image, the quotient is cyclic. -/
theorem circuit_normal [Finite G] [H.Normal] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C) (le : arc C 1 ≤ H) : Circuit C ⊤ H := by
  obtain ⟨c,hc⟩ := ne
  let f := QuotientGroup.mk' H
  have incl (x : G) (hx : x ∈ C) : f x ∈ Subgroup.zpowers (f c) := by
    have d : x*c⁻¹ ∈ H := by simpa using arc_le.mp le x hx c hc
    have e : f x = f c := mul_inv_eq_one.mp (by rw [← map_inv,← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr d)
    rw [e]
    exact Subgroup.mem_zpowers _
  have p := circuit_of_generator (C := f '' C) (show f c ∈ f '' C from ⟨c,hc,rfl⟩)
    (quotient_generated gen incl)
  have q := p.comap (QuotientGroup.mk'_surjective H)
  rwa [QuotientGroup.ker_mk'] at q

variable {p : ℕ} [Fact p.Prime] [Finite G]

theorem indicator_hom (gp : IsPGroup p G) (gen : ⊤ ≤ Subgroup.closure C)
    (c : G) (essential : Subgroup.closure (C \ {c}) ≠ ⊤) :
    ∃ f : G →* Multiplicative (ZMod p),
      f c = Multiplicative.ofAdd 1 ∧ ∀ x ∈ C, x ≠ c → f x = 1 := by
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left essential
  have : Group.IsNilpotent G := gp.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  let q := QuotientGroup.mk' M
  have others (x : G) (hx : x ∈ C) (ne : x ≠ c) : x ∈ M :=
    le (Subgroup.subset_closure (show x ∈ C \ {c} from ⟨hx,ne⟩))
  have outside : c ∉ M := by
    intro inside
    apply co.1
    apply top_unique
    refine gen.trans ((Subgroup.closure_le _).mpr ?_)
    intro x hx
    by_cases ne : x = c
    · exact ne.symm ▸ inside
    · exact others x hx ne
  have non : q c ≠ 1 := fun e => outside ((QuotientGroup.eq_one_iff _).mp e)
  have oth (x : G) (hx : x ∈ C) (ne : x ≠ c) : q x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (others x hx ne)
  have all : ∀ x : G ⧸ M, x ∈ Subgroup.zpowers (q c) := by
    apply quotient_generated gen
    intro x hx
    by_cases h : x = c
    · subst x
      exact Subgroup.mem_zpowers _
    · change q x ∈ Subgroup.zpowers (q c)
      rw [oth x hx h]
      exact Subgroup.one_mem _
  have dvd : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf (q c) := by
    change addOrderOf (1 : ZMod p) ∣ orderOf (q c)
    rw [ZMod.addOrderOf_one]
    exact (gp.to_quotient M).dvd_orderOf non
  let f := monoidHomOfForallMemZpowers all dvd
  exact ⟨f.comp q,monoidHomOfForallMemZpowers_apply_gen all dvd,
    fun x hx ne => by simp [oth x hx ne]⟩

/-- A minimal generating family of a p-group admits a common nontrivial image
in a cyclic group of order p. In particular its arc subgroup is proper. -/
theorem proper_arc (gp : IsPGroup p G) (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (ess : ∀ c ∈ C, Subgroup.closure (C \ {c}) ≠ ⊤) :
    arc C 1 < ⊤ := by
  let _ := Fintype.ofFinite C
  have h (c : C) := indicator_hom gp gen c (ess c c.2)
  choose f fc fo using h
  let g := ∏ c : C, f c
  have hg (x : G) (hx : x ∈ C) : g x = Multiplicative.ofAdd 1 := by
    unfold g
    rw [MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem (⟨x,hx⟩ : C) (Finset.mem_univ _)]
    · exact fc ⟨x,hx⟩
    · intro y _ hne
      exact fo y x hx (fun e => hne (Subtype.ext e.symm))
  have le : arc C 1 ≤ g.ker := by
    refine arc_le.mpr ?_
    intro x hx y hy
    apply MonoidHom.mem_ker.mpr
    simp [hg x hx,hg y hy]
  refine lt_top_iff_ne_top.mpr ?_
  intro htop
  obtain ⟨c,hc⟩ := ne
  have h1 := MonoidHom.mem_ker.mp (le (show c ∈ arc C 1 from htop ▸ Subgroup.mem_top c))
  have bad : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective ((hg c hc).symm.trans h1)
  exact one_ne_zero bad

end Gillibert.Two
end

section
/-!
The lifting argument follows D. Witte Morris, "2-generated Cayley digraphs on
nilpotent groups have hamiltonian paths", arXiv:1103.5293v3, Lemmas 2.3 and
2.5 and Proposition 3.1. Our cycles multiply on the left. To obtain the
prime-power step we choose a Sylow subgroup inside the larger normalizer.
-/

open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K H : Subgroup G} {C : Set G}

theorem sylow_outside (strict : H < K) :
    ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G) (x : G), x ∈ P ∧ x ∈ K ∧ x ∉ H := by
  have ne : (H.subgroupOf K).index ≠ 1 :=
    fun e => strict.not_ge (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp e))
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p K := Classical.choice inferInstance
  have bad : ¬ (Q : Subgroup K) ≤ H.subgroupOf K :=
    fun le => Q.not_dvd_index (dvd.trans (Subgroup.index_dvd_of_le le))
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp bad
  obtain ⟨P,hP⟩ := (Q.isPGroup'.map K.subtype).exists_le_sylow
  exact ⟨p,hp,P,x,hP (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩),x.2,he⟩

omit [Finite G] in
theorem section_pgroup {p : ℕ} {P : Subgroup G} [P.Normal] (gp : IsPGroup p P)
    (hk : H ≤ K) [(H.subgroupOf K).Normal] (le : K ≤ H ⊔ P) :
    IsPGroup p (K ⧸ H.subgroupOf K) := by
  let f := QuotientGroup.mk' (H.subgroupOf K)
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf K) x
  obtain ⟨h,hh,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp (le y.2)
  have zk : z ∈ K := (K.mul_mem_cancel_left (hk hh)).mp (by rw [e]; exact y.2)
  let t : K := ⟨z,zk⟩
  let u : K := ⟨h,hk hh⟩
  have m : y = u*t := Subtype.ext e.symm
  have fu : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hh
  obtain ⟨n,hn⟩ := gp ⟨z,hz⟩
  have ht : t^(p^n) = 1 := Subtype.ext (congrArg P.subtype hn)
  refine ⟨n,?_⟩
  change f y ^ (p^n) = 1
  rw [m,map_mul,fu,one_mul,← map_pow,ht,map_one]

/-- Every generator of H can be taken from an arc subgroup contained in H. -/
def FromArcs (C : Set G) (H : Subgroup G) : Prop :=
  ∀ L : Subgroup G, (∀ g : G, arc C g ≤ H → arc C g ≤ L) → H ≤ L

omit [Finite G] in
theorem FromArcs.sup (h : FromArcs C H) (g : G) : FromArcs C (H ⊔ arc C g) := by
  intro L hL
  exact sup_le (h L (fun x hx => hL x (hx.trans le_sup_left))) (hL g le_sup_right)

theorem FromArcs.outside (h : FromArcs C H) {x : G}
    (outside : x ∉ Subgroup.normalizer (H : Set G)) :
    ∃ g : G, arc C g ≤ H ∧ ¬ arc C (x*g) ≤ H := by
  by_contra! hbad
  have le : H ≤ H.comap (MulAut.conj x).toMonoidHom := by
    refine h _ (fun g hg => arc_le.mpr ?_)
    intro c hc d hd
    change x * (g*(c*d⁻¹)*g⁻¹) * x⁻¹ ∈ H
    simpa [mul_assoc] using arc_le.mp (hbad g hg) c hc d hd
  let f : H → H := fun y => ⟨x*y*x⁻¹,le y.2⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))
  apply outside
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  refine ⟨fun hy => le hy,fun hy => ?_⟩
  obtain ⟨z,e⟩ := Finite.surjective_of_injective inj ⟨_,hy⟩
  have zy : (z:G) = y := mul_left_cancel (mul_right_cancel (congrArg Subtype.val e))
  exact zy ▸ z.2

theorem FromArcs.extend [Group.IsNilpotent G] (h : FromArcs C H) (hn : ¬H.Normal) :
    ∃ (g : G) (K : Subgroup G), H < K ∧ K = H ⊔ arc C g ∧
      ∃ (_ : (H.subgroupOf K).Normal) (p : ℕ), p.Prime ∧ IsPGroup p (K ⧸ H.subgroupOf K) := by
  let N := Subgroup.normalizer (H : Set G)
  have n : N < ⊤ := lt_top_iff_ne_top.mpr (fun e => hn (Subgroup.normalizer_eq_top_iff.mp e))
  obtain ⟨p,hp,P,x,hx,hnn,out⟩ :=
    sylow_outside (Group.normalizerCondition_of_isNilpotent N n)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,bad⟩ := h.outside out
  let K := H ⊔ arc C (x*g)
  have hk : H < K := lt_of_le_of_ne le_sup_left (fun e => bad (e.symm ▸ le_sup_right))
  have kn : K ≤ N := by
    refine sup_le Subgroup.le_normalizer (arc_le.mpr ?_)
    intro c hc d hd
    have mem : g*(c*d⁻¹)*g⁻¹ ∈ N := Subgroup.le_normalizer (arc_le.mp hg c hc d hd)
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hnn _).mp mem
  have norm : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer kn
  refine ⟨x*g,K,hk,rfl,norm,p,hp,section_pgroup P.isPGroup' hk.le ?_⟩
  let U := H ⊔ (P : Subgroup G)
  have pu : (P : Subgroup G) ≤ U := le_sup_right
  have hu : H ≤ U := le_sup_left
  refine sup_le hu (arc_le.mpr ?_)
  intro c hc d hd
  have u := U.mul_mem (U.mul_mem (pu hx) (hu (arc_le.mp hg c hc d hd))) (U.inv_mem (pu hx))
  simpa [mul_assoc] using u

theorem section_card_lt (hk : H ≤ K) (ne : H ≠ ⊥) :
    Nat.card (K ⧸ H.subgroupOf K) < Nat.card G := by
  have pos : 1 < Nat.card (H.subgroupOf K) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv]
    have lt := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr (bot_lt_iff_ne_bot.mpr ne))
    simpa [← Nat.card_coe_set_eq] using lt
  have bound : Nat.card K ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card
  apply lt_of_lt_of_le _ bound
  rw [← Subgroup.index_eq_card,← (H.subgroupOf K).card_mul_index]
  exact lt_mul_of_one_lt_left (by rw [Subgroup.index_eq_card]; exact Nat.card_pos) pos

end Gillibert.Two
end

section
/-!
Directed Hamilton circuits in p-groups, after D. Witte, JCTB 40 (1986),
107–112, via D. Witte Morris, arXiv:1103.5293v3, Proposition 3.1 and Remark.
-/

open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K H : Subgroup G} {C : Set G}

def SmallPGroups (n : ℕ) : Prop :=
  ∀ (V : Type) [Group V] [Finite V], Nat.card V < n →
    ∀ p : ℕ, p.Prime → IsPGroup p V → EveryCircuit (⊤ : Subgroup V) ⊥

theorem circuit_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C) (ind : SmallPGroups (Nat.card G)) :
    Circuit C ⊤ (arc C 1) := by
  by_contra fail
  let Bad := fun H : Subgroup G => arc C 1 ≤ H ∧ FromArcs C H ∧ ¬ Circuit C ⊤ H
  have b : Bad (arc C 1) := ⟨le_rfl,fun _ h => h 1 le_rfl,fail⟩
  obtain ⟨H,_,⟨le,fr,f⟩,max⟩ := Finite.exists_le_maximal (p := Bad) b
  have nn : ¬ H.Normal := fun _ => f (circuit_normal ne gen le)
  obtain ⟨g,K,lt,e,norm,p,hp,gp⟩ := fr.extend nn
  have cyc : Circuit C ⊤ K := by
    by_contra bad
    exact lt.not_ge (max (y := K) ⟨le.trans lt.le,e.symm ▸ fr.sup g,bad⟩ lt.le)
  have nb : H ≠ ⊥ := fun h => nn (h.symm ▸ Subgroup.normal_bot)
  have small := section_card_lt lt.le nb
  exact f (cyc.lift le_top lt.le (Subgroup.mem_top g) e
    (EveryCircuit.section lt.le (ind _ small p hp gp)))

theorem p_circuit_step {p : ℕ} (hp : p.Prime) (gp : IsPGroup p G)
    (ind : SmallPGroups (Nat.card G)) : EveryCircuit (⊤ : Subgroup G) ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := gp.isNilpotent
  intro C ne _ gen
  rw [bot_sup_eq] at gen
  rcases subsingleton_or_nontrivial G with sub|non
  · obtain ⟨c,hc⟩ := ne
    exact circuit_of_generator hc (fun x => by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _)
  let family := {D : Set G | D ⊆ C ∧ ⊤ ≤ Subgroup.closure D}
  obtain ⟨D,⟨dc,dg⟩,min⟩ := (Set.toFinite family).exists_minimal
    (show family.Nonempty from ⟨C,Set.Subset.rfl,gen⟩)
  have dn : D.Nonempty := by
    by_contra! h
    rw [h,Subgroup.closure_empty] at dg
    exact top_ne_bot (le_antisymm dg bot_le)
  have ess (d : G) (hd : d ∈ D) : Subgroup.closure (D \ {d}) ≠ ⊤ := by
    intro e
    have le := min (y := D \ {d}) ⟨Set.sdiff_subset.trans dc,e.ge⟩ Set.sdiff_subset
    exact (le hd).2 rfl
  have strict := proper_arc gp dn dg ess
  have lt : Nat.card (arc D 1) < Nat.card G := by
    have h := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr strict)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at h
    exact lt_of_lt_of_eq (show Nat.card (arc D 1) < Nat.card (⊤ : Subgroup G) from h) Subgroup.card_top
  have all : EveryCircuit (arc D 1) ⊥ := by
    have t := ind _ lt p hp (gp.to_subgroup (arc D 1))
    have e : (⊥ : Subgroup G).subgroupOf (arc D 1) = ⊥ :=
      Subgroup.subgroupOf_eq_bot.mpr disjoint_bot_left
    exact EveryCircuit.subgroup (by rw [e]; exact t) bot_le
  have path := circuit_arc dn dg ind
  exact (path.lift le_top bot_le (Subgroup.mem_top 1) (bot_sup_eq _).symm all).mono dc

theorem smaller_p_circuits (n : ℕ) : SmallPGroups n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ lt p hp gp
    exact p_circuit_step hp gp (ih _ lt)

/-- Every nonempty generating set of a finite p-group gives a directed tour. -/
theorem p_circuits {p : ℕ} (hp : p.Prime) (gp : IsPGroup p G) :
    EveryCircuit (⊤ : Subgroup G) ⊥ :=
  p_circuit_step hp gp (smaller_p_circuits _)


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {S : Set G}

theorem p_subgroup_circuits {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) :
    EveryCircuit K ⊥ := by
  have e : (⊥ : Subgroup G).subgroupOf K = ⊥ :=
    Subgroup.subgroupOf_eq_bot.mpr disjoint_bot_left
  exact EveryCircuit.subgroup (by rw [e]; exact p_circuits hp gp) bot_le

theorem path_of_p_transversal [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Core.Transversal S K) (s : S)
    {p : ℕ} (hp : p.Prime) (gp : IsPGroup p K) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let C := Core.moves s K
  obtain ⟨t,nt⟩ := exists_ne s
  have ne : C.Nonempty :=
    ⟨1,K.one_mem,t,nt.symm,1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩
  have sub : C ⊆ K := fun _ h => h.1
  have gen : K ≤ ⊥ ⊔ Subgroup.closure C := by
    rw [bot_sup_eq]
    exact Core.moves_generate hc tr s _ ((Subgroup.closure_le _).mpr sub) Subgroup.subset_closure
  obtain ⟨l,nd,ch,m⟩ := (p_subgroup_circuits hp gp C ne sub gen).lists
  exact Core.lift_blocks s tr l nd (ch.imp (fun {_ _} e => Core.move_joins _ e)) m

theorem transversal_of_card
    (card : ∀ s : S, Nat.card K = Nat.card (Cycles (s:G)))
    (disj : ∀ s : S, Disjoint K (Subgroup.zpowers (s:G))) :
    Core.Transversal S K := by
  have uniq (s : S) {x y : G} (hx : x ∈ K) (hy : y ∈ K)
      (e : point s x = point s y) : x = y := by
    have d : y*x⁻¹ ∈ K ⊓ Subgroup.zpowers (s:G) :=
      ⟨K.mul_mem hy (K.inv_mem hx),(pt_eq s _ _).mp e⟩
    rw [disjoint_iff.mp (disj s),Subgroup.mem_bot] at d
    exact (mul_inv_eq_one.mp d).symm
  refine ⟨?_,uniq⟩
  intro s x
  let f : K → Cycles (s:G) := fun y => Quotient.mk _ y.1
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (uniq s a.2 b.2 (congrArg (fun z => (⟨s,z⟩ : Vertex G S)) e))
  obtain ⟨a,ha⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,card s⟩).2 (Quotient.mk _ x)
  exact ⟨a,a.2,congrArg (fun z => (⟨s,z⟩ : Vertex G S)) ha⟩

/-- Prime-power size of each layer suffices when it is coprime to the tag order. -/
theorem path_of_prime_power_classes [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S)) (s : S)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n)
    (cop : ¬ p ∣ orderOf (s:G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Fact p.Prime := ⟨hp⟩
  have dvd : p^n ∣ Nat.card G := by
    rw [← General.classes_mul_order (s:G),card]
    exact dvd_mul_right _ _
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime p dvd
  refine path_of_p_transversal hc (transversal_of_card ?_ ?_) s hp (IsPGroup.of_card hK)
  · intro t
    rw [hK,← General.equal_classes vt s t,card]
  · intro t
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hK,Nat.card_zpowers,← General.equal_orders vt s t]
    exact (hp.coprime_iff_not_dvd.mpr cop).pow_left _


end Gillibert.Two
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p : ℕ}

theorem pgroup_of_tags [Group.IsNilpotent G] (hp : p.Prime)
    (gen : Subgroup.closure S = ⊤) (ord : ∀ s ∈ S, orderOf s = p) :
    IsPGroup p G := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  let H := (P : Subgroup G)
  have : H.Normal := inferInstanceAs (P : Subgroup G).Normal
  have cop : p.Coprime (Nat.card (G ⧸ H)) := by
    rw [← Subgroup.index_eq_card]
    exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index
  have incl : S ⊆ H := by
    intro x hx
    have pow : x ^ p = 1 := by rw [← ord x hx]; exact pow_orderOf_eq_one x
    have z : (x : G ⧸ H) ^ p.gcd (Nat.card (G ⧸ H)) = 1 :=
      pow_gcd_eq_one.mpr ⟨by rw [← QuotientGroup.mk_pow,pow];rfl,pow_card_eq_one'⟩
    rw [cop.gcd_eq_one,pow_one] at z
    exact (QuotientGroup.eq_one_iff _).mp z
  have le : ⊤ ≤ H := gen ▸ (Subgroup.closure_le _).mpr incl
  intro x
  obtain ⟨n,h⟩ := P.isPGroup' ⟨x,le (Subgroup.mem_top x)⟩
  exact ⟨n,congrArg Subtype.val h⟩

theorem nilpotent_involutions [Group.IsNilpotent G] (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = 2) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨a,_⟩ := hc.nonempty.some
  have ne : S.Nonempty := ⟨a,a.2⟩
  have all (s : G) (h : s ∈ S) : orderOf s = 2 := ord ⟨s,h⟩
  have pg := pgroup_of_tags Nat.prime_two (Core.generates hc) all
  have cycle := Two.p_circuits Nat.prime_two pg S ne (fun _ _ => Subgroup.mem_top _)
    (by rw [Core.generates hc,sup_top_eq])
  exact path_of_involution_lists S Set.Subset.rfl all cycle.lists ne

theorem p_transversal [Nontrivial S] (hc : (gGraph G S).Connected)
    {K : Subgroup G} (tr : Core.Transversal S K) (hp : p.Prime) (gp : IsPGroup p K) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  exact Two.path_of_p_transversal hc tr (Classical.arbitrary S) hp gp



end
end Gillibert.Clique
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
/-!
Morris, arXiv:1103.5293v3, Theorem 1.1 and Corollary 3.2.
-/

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {C : Set G}

/-- Once the circuit reaches the arc subgroup, a path inside the subgroup
suffices for the last expansion. -/
theorem lists_of_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (solve : ∀ D : Set G, D.Nonempty → D ⊆ arc C 1 → arc C 1 ≤ Subgroup.closure D →
      Core.Lists D (arc C 1)) : Core.Lists C ((⊤ : Subgroup G) : Set G) := by
  let H := arc C 1
  obtain ⟨l,b,c,r,ch,hd,tl,hc,h⟩ :=
    (circuit_arc ne gen (smaller_p_circuits _)).start le_top (Subgroup.one_mem _)
  let D := {x | ∃ d ∈ C, x = d*b}
  have dh : D ⊆ H := by
    rintro _ ⟨d,hdr,rfl⟩
    have e : d*c⁻¹ ∈ H := by simpa using arc_mem (g := (1:G)) hdr hc
    simpa [mul_assoc] using H.mul_mem e h
  have gen' : H ≤ Subgroup.closure D := by
    apply arc_le.mpr
    intro x hx y hy
    have e (u : G) (hu : u ∈ C) : u*b ∈ Subgroup.closure D :=
      Subgroup.subset_closure ⟨u,hu,rfl⟩
    simpa [mul_assoc] using (Subgroup.closure D).mul_mem (e x hx)
      ((Subgroup.closure D).inv_mem (e y hy))
  obtain ⟨w,nd,sw,mem⟩ := solve D ⟨c*b,c,hc,rfl⟩ dh gen'
  have links : ∀ t ∈ D, Core.Step C b (1*t) := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,one_mul _⟩
  have s : Rows (H : Set G) ⊥ w := by
    refine ⟨List.Pairwise.imp ?_ nd,fun x => (mem x).mp,fun x hx => ⟨x,(mem x).mpr hx,by simp⟩⟩
    intro x y e t
    exact e (inv_mul_eq_one.mp (Subgroup.mem_bot.mp t))
  have p := r.repeatRows s bot_le (fun _ _ _ _ => Subgroup.mem_top _)
  exact ⟨_,p.nodup,repeat_chain step_action ch hd tl links sw,p.mem⟩

theorem lists_of_commutative_arc [Group.IsNilpotent G] (ne : C.Nonempty)
    (gen : ⊤ ≤ Subgroup.closure C)
    (comm : ∀ x ∈ arc C 1, ∀ y ∈ arc C 1, x*y = y*x) :
    Core.Lists C ((⊤ : Subgroup G) : Set G) := by
  refine lists_of_arc ne gen ?_
  intro D _ dh closure
  refine Core.lists_of_chain _ _ dh ?_
  intro J lt
  have bad : ¬ D ⊆ J := fun d => lt.not_ge (closure.trans ((Subgroup.closure_le _).mpr d))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp bad
  refine ⟨x,hx,out,Subgroup.mem_normalizer_iff.mpr ?_⟩
  intro y
  constructor
  · intro hy
    rw [comm x (dh hx) y (lt.le hy),mul_inv_cancel_right]
    exact hy
  · intro hy
    have yg : y ∈ arc C 1 := by
      have z := (arc C 1).mul_mem ((arc C 1).mul_mem ((arc C 1).inv_mem (dh hx)) (lt.le hy)) (dh hx)
      simpa [mul_assoc] using z
    rwa [comm x (dh hx) y yg,mul_inv_cancel_right] at hy

theorem lists_of_two_nilpotent [Group.IsNilpotent G] (x y : G)
    (gen : ⊤ ≤ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    Core.Lists ({x,y} : Set G) ((⊤ : Subgroup G) : Set G) := by
  let C := ({x,y} : Set G)
  have gen' : ⊤ ≤ Subgroup.closure C := by
    refine gen.trans (sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure ?_))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure ?_))) <;> simp [C]
  let Z := Subgroup.zpowers (x*y⁻¹)
  have le : arc C 1 ≤ Z := by
    have xy : x*y⁻¹ ∈ Z := Subgroup.mem_zpowers _
    have yx : y*x⁻¹ ∈ Z := by simpa using Z.inv_mem xy
    apply arc_le.mpr
    intro a ha b hb
    simp [C] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
  exact lists_of_commutative_arc ⟨x,by simp⟩ gen'
    (fun _ hx _ hy => setLike_mul_comm (le hx) (le hy))

omit [Finite G] in
theorem subgroup_lists {D : Set K} (path : Core.Lists D ((⊤ : Subgroup K) : Set K))
    (sub : ∀ x ∈ D, (x:G) ∈ C) : Core.Lists C K := by
  obtain ⟨l,nd,ch,m⟩ := path
  refine ⟨l.map K.subtype,nd.map Subtype.val_injective,?_,?_⟩
  · rw [List.isChain_map]
    refine ch.imp ?_
    rintro x y ⟨d,hdr,rfl⟩
    exact ⟨d,sub d hdr,rfl⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.2
    · intro hx
      exact List.mem_map.mpr ⟨⟨x,hx⟩,(m _).mpr (Subgroup.mem_top _),rfl⟩

theorem two_nilpotent_subgroup [Group.IsNilpotent K] {x y : G}
    (gen : K = Subgroup.zpowers x ⊔ Subgroup.zpowers y)
    (hx : x ∈ C) (hy : y ∈ C) : Core.Lists C K := by
  have xk : x ∈ K := (show Subgroup.zpowers x ≤ K from gen ▸ le_sup_left) (Subgroup.mem_zpowers _)
  have yk : y ∈ K := (show Subgroup.zpowers y ≤ K from gen ▸ le_sup_right) (Subgroup.mem_zpowers _)
  let X : K := ⟨x,xk⟩
  let Y : K := ⟨y,yk⟩
  let L := Subgroup.zpowers X ⊔ Subgroup.zpowers Y
  have kg : L.map K.subtype = K := by
    unfold L
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    exact gen.symm
  have top : ⊤ ≤ L := by
    intro z _
    obtain ⟨u,hu,e⟩ := Subgroup.mem_map.mp (show (z:G) ∈ L.map K.subtype by rw [kg]; exact z.2)
    exact (show u = z from Subtype.ext e) ▸ hu
  refine subgroup_lists (lists_of_two_nilpotent X Y top) ?_
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact hx
  · exact hy


end Gillibert.Two
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {K : Subgroup G}

theorem even_transversal (hc : (gGraph G S).Connected)
    (ord : ∀ t : S, orderOf (t : G) = 2)
    (inside : ∀ s t : S, (s:G) * t ∈ K) (proper : K ≠ ⊤) :
    Core.Transversal S K := by
  have out (t : S) : (t:G) ∉ K := by
    intro ht
    refine proper (top_unique ((Core.generates hc).ge.trans ((Subgroup.closure_le _).mpr ?_)))
    intro x hx
    exact (K.mul_mem_cancel_right ht).mp (inside ⟨x,hx⟩ t)
  constructor
  · intro s x
    let U := {z | z ∈ K ∨ ∀ t : S, (t:G) * z ∈ K}
    have keep (t : S) (h : G) (hh : h ∈ Subgroup.zpowers (t:G)) (y : G) (hy : y ∈ U) :
        h*y ∈ U := by
      have z := (pt_eq t y (h*y)).mpr (by rwa [mul_inv_cancel_right])
      rcases point_pair t (ord t) y (h*y) z with eq|eq
      · rwa [eq]
      rw [eq]
      rcases hy with hy|hy
      · exact Or.inr (fun u => by rw [← mul_assoc];exact K.mul_mem (inside u t) hy)
      · exact Or.inl (hy t)
    rcases Core.mem_of_connected hc U (.inl K.one_mem) keep x with hx|hx
    · exact ⟨x,hx,rfl⟩
    · exact ⟨_,hx s,(point_step s x).symm⟩
  · intro s x y hx hy e
    rcases point_pair s (ord s) x y e with rfl|rfl
    · rfl
    · exact (out s ((K.mul_mem_cancel_right hx).mp hy)).elim

def rotations (a b c : G) := Subgroup.zpowers (a*b) ⊔ Subgroup.zpowers (a*c)

/-- For three involutions, the even subgroup is generated by two products.
If this subgroup is nilpotent, a directed path in it suffices. -/
theorem nilpotent_rotations (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ t : S, orderOf (t : G) = 2)
    (nilp : Group.IsNilpotent (rotations (a:G) b c)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let K := rotations (a:G) b c
  by_cases top : K = ⊤
  · have : Group.IsNilpotent G := Group.isNilpotent_top.mp (top ▸ (show Group.IsNilpotent K from nilp))
    exact nilpotent_involutions hc ord
  have sq (s : S) : (s:G) * s = 1 := by rw [← pow_two,← ord s,pow_orderOf_eq_one]
  have inv (s : S) : (s:G)⁻¹ = s := inv_eq_of_mul_eq_one_left (sq s)
  have incl (s : S) : (a:G) * s ∈ K := by
    rcases all s with rfl|rfl|rfl
    · rw [sq];exact K.one_mem
    · exact (show Subgroup.zpowers ((a:G)*s) ≤ K from le_sup_left) (Subgroup.mem_zpowers _)
    · exact (show Subgroup.zpowers ((a:G)*s) ≤ K from le_sup_right) (Subgroup.mem_zpowers _)
  have inside (s t : S) : (s:G) * t ∈ K := by
    simpa [mul_assoc,inv s] using K.mul_mem (K.inv_mem (incl s)) (incl t)
  have tr := even_transversal hc ord inside top
  have : Nontrivial S := ⟨a,b,ab⟩
  have step (s : S) (ne : a ≠ s) : (a:G)*s ∈ Core.moves a K :=
    ⟨incl s,s,ne,a,Subgroup.mem_zpowers _,s,Subgroup.mem_zpowers _,rfl⟩
  obtain ⟨l,nd,ch,mem⟩ := Two.two_nilpotent_subgroup (K := K) rfl (step b ab) (step c ac)
  exact Core.lift_blocks a tr l nd (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Whole
open Gillibert.Clique.Axis
open scoped Classical commutatorElement
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G}

namespace Action

variable (m : Action A G)

def fixed : AddSubgroup A where
  carrier := {u | ∀g, m.τ g u = u}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx g,hy g]
  neg_mem' := by
    intro x hx g
    rw [map_neg,hx g]

def stabilizer (u : A) : Subgroup G where
  carrier := {g | m.τ g u = u}
  one_mem' := m.unit _
  mul_mem' := by
    intro g h hg hh
    change m.τ (g*h) u = u
    rw [m.mul,show m.τ h u = u from hh]; exact hg
  inv_mem' := by
    intro g hg
    change m.τ g⁻¹ u = u
    calc
      _ = m.τ g⁻¹ (m.τ g u) := by rw [show m.τ g u = u from hg]
      _ = _ := by rw [← m.mul,inv_mul_cancel,m.unit]

theorem fixed_of (gen : Generates a b c) {u : A}
    (a1 : m.τ a u = u) (b1 : m.τ b u = u) (c1 : m.τ c u = u) :
    u ∈ m.fixed := by
  have top := gen (m.stabilizer u) a1 b1 c1
  intro g
  exact (show g ∈ m.stabilizer u by rw [top];trivial)

def delta (g : G) : AddSubgroup A := m.fixed.comap (m.τ g - AddMonoidHom.id A)

theorem mem_delta {u : A} {g : G} : u ∈ m.delta g ↔ m.τ g u - u ∈ m.fixed := Iff.rfl

theorem fixed_le_delta (g : G) : m.fixed ≤ m.delta g := by
  intro u hu
  rw [m.mem_delta,hu g,sub_self]
  exact m.fixed.zero_mem

def mild : Subgroup G where
  carrier := {g | ∀u : A, u ∈ m.delta g}
  one_mem' := by intro u; rw [m.mem_delta,m.unit,sub_self];exact m.fixed.zero_mem
  mul_mem' := by
    intro g h hg hh u
    rw [m.mem_delta,m.mul]
    simpa using m.fixed.add_mem (m.mem_delta.mp (hg (m.τ h u))) (m.mem_delta.mp (hh u))
  inv_mem' := by
    intro g hg u
    have t := m.mem_delta.mp (hg (m.τ g⁻¹ u))
    rw [← m.mul,mul_inv_cancel,m.unit] at t
    rw [m.mem_delta]
    simpa using m.fixed.neg_mem t

theorem nilpotent {H : Subgroup G} (mild : H ≤ m.mild) : Group.IsNilpotent H := by
  have h1 : H.lowerCentralSeries 1 ≤ commutator G :=
    Subgroup.lowerCentralSeries_mono 1 le_top
  have h2 : H.lowerCentralSeries 2 ≤ m.lift m.fixed := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨u,rfl⟩ := (m.mem x).mp (h1 hx)
    have v := m.mem_delta.mp ((show ∀u, u ∈ m.delta y from mild hy) u)
    exact ⟨_,m.fixed.neg_mem v,by
      rw [neg_sub,sub_eq_add_neg,m.add,m.neg,m.conj,commutatorElement_def]
      group⟩
  apply (Subgroup.isNilpotent_iff_lowerCentralSeries H).mpr
  refine ⟨3,bot_unique (Subgroup.commutator_le.mpr ?_)⟩
  intro x hx y _
  obtain ⟨u,hu,rfl⟩ := h2 hx
  have eq := m.twist y u
  rw [hu y] at eq
  rw [Subgroup.mem_bot,commutatorElement_def,← eq,mul_inv_cancel_right,mul_inv_cancel]

end Action

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Whole
open Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] {a b c : G}

theorem Action.sum_fixed (m : Action A G) {u : A}
    (gen : Generates a b c) (hc : orderOf c = 2)
    (ar : m.τ a u = -u) (br : m.τ b u = -u)
    (two : 2 • (u + m.τ c u) = 0) : u + m.τ c u ∈ m.fixed := by
  rw [two_smul,← eq_neg_iff_add_eq_zero] at two
  apply m.fixed_of gen
  · rw [map_add,m.commute a c,ar,map_neg,← neg_add]
    simpa [add_comm] using two.symm
  · rw [map_add,m.commute b c,br,map_neg,← neg_add]
    simpa [add_comm] using two.symm
  rw [map_add,m.invol hc,add_comm]

namespace Axes

variable {m : Action A G} (p : Axes m a b c)

theorem mild_of (gen : Generates a b c) (hn : p.N ∈ m.fixed) (ht : p.T ∈ m.fixed)
    {g : G} (hp : p.P ∈ m.delta g) (hq : p.Q ∈ m.delta g) (hr : p.R ∈ m.delta g) :
    g ∈ m.mild := by
  let D := m.delta g
  have t := m.fixed_le_delta g ht
  have y : p.Y ∈ D := by
    rw [Y,p.aZ,p.aP]
    exact D.sub_mem (D.sub_mem hp t) hr
  have z : p.Z ∈ D := by
    rw [Z]
    apply D.add_mem hp
    simpa [N] using D.sub_mem (m.fixed_le_delta g hn) hr
  have s := p.space_le.mpr ⟨hp,t,y,D.add_mem z y,hq⟩
  rw [p.top gen] at s
  exact fun _ => s (AddSubgroup.mem_top _)

theorem mild (gen : Generates a b c) (hu : p.U ∈ m.fixed) (hn : p.N ∈ m.fixed)
    (ht : p.T ∈ m.fixed) : rotations a b c ≤ m.mild := by
  apply sup_le <;> apply Subgroup.zpowers_le.mpr
  · apply p.mild_of gen hn ht
    · rw [m.mem_delta,m.mul,p.invP.2,map_neg,p.invP.1,neg_neg,sub_self]
      exact m.fixed.zero_mem
    · rw [m.mem_delta,m.mul]
      have h := hu a
      rw [U,map_add,p.invQ.2] at h
      rw [show m.τ a (m.τ b p.Q) - p.Q = p.U by rw [U,← h];abel]
      exact hu
    rw [m.mem_delta,m.mul,p.invR.2,map_neg]
    convert m.fixed.neg_mem hn using 1
    rw [N]
    abel
  apply p.mild_of gen hn ht
  · rw [m.mem_delta,m.mul,m.commute a c,← m.mul,p.aP]
    simpa using m.fixed.neg_mem ht
  · rw [m.mem_delta,m.mul,p.invQ.1,map_neg,p.invQ.2,neg_neg,sub_self]
    exact m.fixed.zero_mem
  rw [m.mem_delta,m.mul,p.invR.1,map_neg]
  convert m.fixed.neg_mem hn using 1
  rw [N]
  abel

theorem small [Finite A] (gen : Generates a b c)
    (hu : addOrderOf p.U < 3) (hn : addOrderOf p.N < 3) (ht : addOrderOf p.T < 3) :
    Group.IsNilpotent (rotations a b c) := by
  have two {x : A} (small : addOrderOf x < 3) : 2 • x = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    have := addOrderOf_pos x
    interval_cases addOrderOf x <;> decide
  apply m.nilpotent
  apply p.mild gen
  · exact m.sum_fixed (fun H hc ha hb => gen H ha hb hc) p.hb
      p.invQ.1 p.invQ.2 (two hu)
  · exact m.sum_fixed (fun H hc hb ha => gen H ha hb hc) p.ha
      p.invR.1 p.invR.2 (two hn)
  rw [p.T_def] at ht ⊢
  exact m.sum_fixed gen p.hc p.invP.1 p.invP.2 (two ht)



end Axes

end
end Gillibert.Clique.Whole
end

section
namespace Gillibert.Clique.Axis
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical
noncomputable section

variable {A G : Type} [AddCommGroup A] [Group G] [Finite A] [Finite G]
  {m : Ambient A G} {a b c : G}

def Raw.model (p : Raw m a b c) (u : Independent a b c) (gen : Generates a b c)
    (order : p.U ≠ 0 ∨ p.N = 0) : Model (p.system gen order) a b c where
  ha := p.ha
  hb := p.hb
  hc := p.hc
  ab := by
    intro e
    apply u.ab
    rw [← e,by_inv p.ha]
    exact (commutator G).one_mem
  ι := m.ι
  zero := m.zero
  add := m.add
  alpha := m.twist _
  beta := m.twist _
  P := p.ip
  Q := by rw [p.system_Q,p.iq,pow_two]
  Z := by rw [p.system_Z]; exact p.iZ
  inD := p.row_kernel u
  spans := p.row_covered gen
  line := rowGroup a b
  lineD := row_le _ _
  lineM := fun _ => row_mem _ _ (m.mem' _)
  cross := p.cross u
  band := armGroup a b c
  bandB := Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  bandX := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  bandM := fun _ => Subgroup.mem_sup_left (Subgroup.mem_sup_left (m.mem' _))
  opposite := p.opposite u

variable {S : Set G}

theorem independent (hc : (gGraph G S).Connected)
    (a b c : S) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (met : IsMulCommutative ↥(commutator G))
    (card : Odd (Nat.card ↥(commutator G)))
    (u : Independent (a:G) b c) :
    ∃ (v w : Vertex G S) (path : (gGraph G S).Walk v w), path.IsHamiltonian := by
  obtain ⟨B,add,fin,⟨r⟩⟩ := Ambient.exists_model G met card
  let p := Raw.make r (ord a) (ord b) (ord c)
  have every (g : G) (hg : g ∈ S) : g = a ∨ g = b ∨ g = c := by
    rcases all ⟨g,hg⟩ with e|e|e
    · exact .inl (congrArg Subtype.val e)
    · exact .inr (.inl (congrArg Subtype.val e))
    exact .inr (.inr (congrArg Subtype.val e))
  have gen : Generates (a:G) b c := by
    intro H ha hb hc'
    apply generated_by ⟨_,a.2⟩ hc
    intro g hg
    rcases every g hg with e|e|e
    · rwa [e]
    · rwa [e]
    rwa [e]
  by_cases h : p.U ≠ 0 ∨ p.N = 0
  · exact (p.model u gen h).solve a.2 b.2 c.2 every ord
  have gen' : Generates (b:G) a c := fun H hb ha hc' => gen H ha hb hc'
  have order : p.swap.U ≠ 0 ∨ p.swap.N = 0 :=
    Or.inl (show p.N ≠ 0 from fun e => h (.inr e))
  exact (p.swap.model (u.swap (ord a) (ord b)) gen' order).solve b.2 a.2 c.2
    (fun g hg => by have := every g hg; tauto) ord



end
end Gillibert.Clique.Axis
end

section
namespace Gillibert.Clique.Strip
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : G}

theorem internal_norm {M : Subgroup G} [IsMulCommutative M] {H K : Subgroup G}
    (h : H ≤ M) (k : K ≤ M) : H ≤ Subgroup.normalizer (K : Set G) := by
  intro x hx
  have move : ∀u ∈ M, ∀v ∈ K, u*v*u⁻¹ ∈ K := by
    intro u hu v hv
    rw [setLike_mul_comm hu (k hv),mul_inv_cancel_right]
    exact hv
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  exact ⟨move x (h hx) y,fun h' => by
    simpa [mul_assoc] using move _ (M.inv_mem (h hx)) _ h'⟩

theorem triad_product [Finite G] (hc : (gGraph G S).Connected)
    (a b c : S) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    {M : Subgroup G} [IsMulCommutative M]
    (p : ((a:G)*b)^2 ∈ M)
    (q : (b:G)*c*a ∈ M) (r : (c:G)*a*b ∈ M) :
    (base (a:G) b : Set G) * (base ((b:G)*c*a) ((c:G)*a*b) : Set G) = Set.univ := by
  let D := base (a:G) b
  let P := Subgroup.zpowers (((a:G)*b)^2)
  let X := base ((b:G)*c*a) ((c:G)*a*b)
  let K := P ⊔ X
  have ha : (a:G) ∈ D := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hb : (b:G) ∈ D := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have pk : P ≤ D := Subgroup.zpowers_le.mpr (D.pow_mem (D.mul_mem ha hb) _)
  have kn : P ≤ Subgroup.normalizer (X : Set G) :=
    internal_norm (Subgroup.zpowers_le.mpr p)
      (sup_le (Subgroup.zpowers_le.mpr q) (Subgroup.zpowers_le.mpr r))
  have dn : D ≤ Subgroup.normalizer (K : Set G) := triad_norm (ord a) (ord b) (ord c)
  have top : D ⊔ K = ⊤ := by
    have ha' : (a:G) ∈ D ⊔ K := Subgroup.mem_sup_left ha
    have hb' : (b:G) ∈ D ⊔ K := Subgroup.mem_sup_left hb
    have hc' : (c:G) ∈ D ⊔ K := by
      have u : (b:G)*c*a ∈ D ⊔ K := Subgroup.mem_sup_right (Subgroup.mem_sup_right
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
      simpa [mul_assoc] using (D ⊔ K).mul_mem ((D ⊔ K).inv_mem hb')
        ((D ⊔ K).mul_mem u ((D ⊔ K).inv_mem ha'))
    apply generated_by (S := S) ⟨_,a.2⟩ hc
    intro g hg
    change (⟨g,hg⟩ : S).val ∈ D ⊔ K
    rcases all ⟨g,hg⟩ with e|e|e
    · exact (congrArg Subtype.val e).symm ▸ ha'
    · exact (congrArg Subtype.val e).symm ▸ hb'
    exact (congrArg Subtype.val e).symm ▸ hc'
  have full : (D : Set G)*(K : Set G) = Set.univ := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right D K dn,top]
    rfl
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨d,hd,z,hz,rfl⟩ := (show g ∈ (D:Set G)*(K:Set G) by rw [full]; trivial)
  have e : (K : Set G) = (P : Set G)*(X : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right P X kn
  obtain ⟨u,hu,v,hv,rfl⟩ := (show z ∈ (P : Set G)*(X : Set G) from e ▸ hz)
  exact ⟨_,D.mul_mem hd (pk hu),v,hv,mul_assoc _ _ _⟩

end
end Gillibert.Clique.Strip
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Core Gillibert.Clique.Surface Gillibert.Clique.Strip
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- Three distinct nonidentity classes in an elementary abelianization of rank two.
Shortened alternating rows permit the two independent quotient directions. -/
theorem metabelian_triad (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (met : IsMulCommutative ↥(commutator G))
    (nz : (a:G) ∉ commutator G) (diff : (b:G)*a ∉ commutator G)
    (triad : (c:G)*a*b ∈ commutator G) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let M := commutator G
  let u := (b:G)*c*a
  let v := (c:G)*a*b
  let D := base (a:G) b
  let X := base u v
  let B := Subgroup.zpowers (b:G)
  let J := B ⊔ M
  have b2 := by_inv (ord b)
  have bin : (b:G) ∈ B := Subgroup.mem_zpowers _
  have bj : (b:G) ∈ J := Subgroup.mem_sup_left bin
  have out : (a:G) ∉ J := by
    intro h
    have e : (J : Set G) = (B:Set G)*(M:Set G) :=
      Subgroup.coe_mul_of_left_le_normalizer_right B M Subgroup.le_normalizer_of_normal
    obtain ⟨d,hd,z,hz,eq⟩ := (show (a:G) ∈ (B:Set G)*(M:Set G) from e ▸ h)
    rcases (two_mem (ord b)).mp hd with rfl|e'
    · exact nz (by simpa [← eq] using hz)
    rw [e'] at eq
    exact diff (by rwa [← eq,← mul_assoc,b2,one_mul])
  have out' : (c:G) ∉ J := by
    intro h
    apply out
    have vv : v ∈ J := Subgroup.mem_sup_right triad
    simpa [v,mul_assoc] using J.mul_mem (J.inv_mem h) (J.mul_mem vv (J.inv_mem bj))
  have sub : X ≤ M := by
    have q : u ∈ M := by
      simpa [u,mul_assoc,inv_of_order_two (ord b),b2] using
        (inferInstance : M.Normal).conj_mem _ triad (b:G)
    exact sup_le (Subgroup.zpowers_le.mpr q) (Subgroup.zpowers_le.mpr triad)
  have ux : u ∈ X := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have vx : v ∈ X := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have prod : (D : Set G)*(X : Set G) = Set.univ :=
    triad_product hc a b c all ord (square_commutator (ord a) (ord b)) (sub ux) (sub vx)
  let i : X := ⟨u,ux⟩
  let j : X := ⟨v,vx⟩
  have : IsMulCommutative X := comm_base (setLike_mul_comm (sub ux) (sub vx))
  let L := D.subgroupOf X
  let π := QuotientGroup.mk' L
  have onto := QuotientGroup.mk'_surjective L
  have gen : base i j = ⊤ := base_inside rfl rfl rfl
  have gen' : base (π i) (π j) = ⊤ := by
    rw [base,← MonoidHom.map_zpowers,← MonoidHom.map_zpowers,← Subgroup.map_sup,
      show Subgroup.zpowers i ⊔ Subgroup.zpowers j = ⊤ from gen,Subgroup.map_top_of_surjective π onto]
  have : IsMulCommutative (↥X ⧸ L) := by
    apply isMulCommutative_iff.mpr
    intro x y
    obtain ⟨d,rfl⟩ := onto x
    obtain ⟨e,rfl⟩ := onto y
    rw [← map_mul,← map_mul,isMulCommutative_iff.mp (inferInstance : IsMulCommutative X) d e]
  have path : Core.Lists (π '' ({i,j} : Set X)) Set.univ := by
    rw [Set.image_insert_eq,Set.image_singleton]
    exact abelian_path gen'
  apply path_of_hits (J := J) (b := (b:G)) ord _ _ ⟨_,a.2⟩
  · apply tandem_quotient (ord a) (ord b) (fun h => ab (Subtype.ext h))
      a.property b.property c.property onto (fun z => QuotientGroup.eq_one_iff z) prod _ _ path
    · rintro _ ⟨d,hd,z,hz,rfl⟩
      exact J.mul_mem (Subgroup.mem_sup_left hd) (Subgroup.mem_sup_right (sub hz))
    intro d hd z hz
    have e : (b:G)*u = (c:G)*a := by simp [u,← mul_assoc,b2]
    rcases (two_mem (ord b)).mp hd with h|h <;> rw [h] <;>
      rcases (show z = i ∨ z = j from hz) with rfl|rfl
    · exact ⟨_,bin,.inl (by rw [mul_one];exact e.symm)⟩
    · exact ⟨_,B.one_mem,.inr (by rw [mul_one,one_mul])⟩
    · exact ⟨_,bin,.inr (by rw [b2,mul_one];exact e.symm)⟩
    exact ⟨_,B.one_mem,.inl (by rw [one_mul])⟩
  intro s hs g hg h
  have sj : s ∈ J := by simpa using J.mul_mem h (J.inv_mem hg)
  change (⟨s,hs⟩ : S).val ∈ J at sj
  rcases all ⟨s,hs⟩ with e|e|e
  · exact (out (e ▸ sj)).elim
  · exact congrArg Subtype.val e
  exact (out' (e ▸ sj)).elim



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Lamp
open Gillibert.Clique.Surface Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G]

structure Ground (a b c : G) (D N : Subgroup G) : Prop where
  ring : D = base b c
  center : a ∈ N
  two : ∀u ∈ N, u*u = 1
  norm : D ≤ Subgroup.normalizer (N : Set G)
  gen : D ⊔ Subgroup.zpowers a = ⊤

variable {a b c : G} {D N H : Subgroup G}

def key (a d : G) := d⁻¹ * a * d

def side (b c : G) (i : Bool) := if i then b else c

theorem key_mul (a d u : G) : key a (d*u) = key (key a d) u := by
  simp [key,mul_assoc]

theorem key_step (a d : G) : a*d = d*key a d := by
  simp [key,mul_assoc]

namespace Ground
variable (h : Ground a b c D N)
include h

theorem memB : b ∈ D := h.ring.symm ▸ (Subgroup.mem_sup_left (Subgroup.mem_zpowers b))
theorem memC : c ∈ D := h.ring.symm ▸ (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))

def port (i : Bool) : D :=
  ⟨side b c i,by unfold side; split; exact h.memB; exact h.memC⟩

theorem inv {x : G} (hx : x ∈ N) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (h.two x hx)

theorem comm {x y : G} (hx : x ∈ N) (hy : y ∈ N) : x*y = y*x := by
  rw [← h.inv (N.mul_mem hx hy),mul_inv_rev,h.inv hx,h.inv hy]

theorem stable {d x : G} (hd : d ∈ D) (hx : x ∈ N) : key x d ∈ N := by
  unfold key
  simpa using (Subgroup.mem_normalizer_iff.mp (h.norm (D.inv_mem hd)) x).mp hx

theorem key_mem {d : G} (hd : d ∈ D) : key a d ∈ N := h.stable hd h.center

theorem dir {d x : G} (hd : d ∈ D) (hx : x ∈ N) : key a (d*x) = key a d := by
  rw [key_mul]
  change x⁻¹ * key a d * x = _
  rw [mul_assoc,h.comm (h.key_mem hd) hx,inv_mul_cancel_left]

variable [Finite G]

theorem cover (H : Subgroup G)
    (all : ∀d ∈ D, key a d ∈ H) : (D : Set G) * (H : Set G) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have step : (↑(D ⊔ Subgroup.zpowers a) : Set G) ⊆ (D : Set G) * (H : Set G) := by
    refine cover_of_closed ⟨1,D.one_mem,1,H.one_mem,one_mul _⟩ ?_ ?_
    · rintro w hw z ⟨d,hd,y,hy,rfl⟩
      exact ⟨w*d,D.mul_mem hw hd,y,hy,mul_assoc _ _ _⟩
    · rintro z ⟨d,hd,y,hy,rfl⟩
      exact ⟨d,hd,_,H.mul_mem (all d hd) hy,by simp [← mul_assoc,← key_step]⟩
  exact step (h.gen.symm ▸ Subgroup.mem_top x)

theorem decompose (x : G) : ∃d ∈ D, ∃y ∈ N, x = d*y := by
  obtain ⟨d,hd,y,hy,e⟩ := (show x ∈ (D : Set G) * (N : Set G) by
    rw [h.cover N (fun _ hd => h.key_mem hd)];trivial)
  exact ⟨d,hd,y,hy,e.symm⟩

theorem connects (P : D → Prop)
    (step : ∀d i, P d → P (h.port i * d)) (x : D) (hx : P x) : ∀y, P y := by
  let L : Subgroup G :=
    { carrier := {u | ∀z : D, P z → ∃w : D, P w ∧ w.val = u*z.val}
      one_mem' := fun z hz => ⟨z,hz,(one_mul _).symm⟩
      mul_mem' := by
        intro u v hu hv z hz
        obtain ⟨w,hw,e⟩ := hv z hz
        obtain ⟨t,ht,f⟩ := hu w hw
        exact ⟨t,ht,by rw [f,e,mul_assoc]⟩
      inv_mem' := by
        intro u hu
        let U : Set G := {g | ∃z : D, P z ∧ z.val = g}
        have keep : ∀g ∈ U, u*g ∈ U := by
          rintro g ⟨z,hz,rfl⟩
          exact hu z hz
        exact fun z hz => inverse_closed keep z.val ⟨z,hz,rfl⟩ }
  have le : D ≤ L := by
    rw [h.ring]
    exact sup_le (Subgroup.zpowers_le.mpr (fun z hz => ⟨_,step z true hz,rfl⟩))
      (Subgroup.zpowers_le.mpr (fun z hz => ⟨_,step z false hz,rfl⟩))
  intro y
  obtain ⟨w,hw,e⟩ := (show y.val*x.val⁻¹ ∈ L from le (D.mul_mem y.2 (D.inv_mem x.2))) x hx
  have : w = y := Subtype.ext (by simpa using e)
  exact this ▸ hw

end Ground
end
end Gillibert.Clique.Lamp
end

section
/- A rank-two term in a generic alternating form has two adjacent positions.
The arguments use only additive changes of coordinates preserving orthogonality. -/
namespace Gillibert.Clique.Polar
open LinearMap Module
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]

theorem radical {B : BilinForm K V} {v : V} :
    v ∈ B.ker ↔ ∀ w, B v w = 0 := by
  rw [mem_ker]
  exact ⟨fun h w => LinearMap.congr_fun h w,fun h => LinearMap.ext h⟩

theorem ker_le {B : BilinForm K V} (alt : B.IsAlt) (J : Submodule K V) :
    B.ker ≤ B.orthogonal J := by
  intro v hv
  exact BilinForm.mem_orthogonal_iff.mpr (fun w _ => alt.eq_iff.mpr (radical.mp hv w))

structure Transfer (B C : BilinForm K V) (Q : E → BilinForm K V) (σ : E ≃ E)
    (t : V ≃+ V) : Prop where
  zero : ∀ v w, B v w = 0 ↔ C (t v) (t w) = 0
  core : ∀ i v, v ∈ (Q i).ker ↔ t v ∈ (Q (σ i)).ker

variable {B C : BilinForm K V} {Q : E → BilinForm K V} {σ : E ≃ E} {t : V ≃+ V}

theorem Transfer.ker (h : Transfer B C Q σ t) (v : V) :
    v ∈ B.ker ↔ t v ∈ C.ker := by
  rw [radical,radical]
  constructor
  · intro hv w
    obtain ⟨y,rfl⟩ := t.surjective w
    exact (h.zero v y).mp (hv y)
  · exact fun hv y => (h.zero v y).mpr (hv (t y))

theorem Transfer.sup (h : Transfer B C Q σ t) (i : E) (v : V) :
    v ∈ B.ker ⊔ (Q i).ker ↔ t v ∈ C.ker ⊔ (Q (σ i)).ker := by
  rw [Submodule.mem_sup,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,(h.ker x).mp hx,_,(h.core i y).mp hy,(map_add _ _ _).symm⟩
  · rintro ⟨x,hx,y,hy,eq⟩
    obtain ⟨a,rfl⟩ := t.surjective x
    obtain ⟨b,rfl⟩ := t.surjective y
    exact ⟨_,(h.ker a).mpr hx,_,(h.core i b).mpr hy,t.injective ((map_add _ _ _).trans eq)⟩

theorem Transfer.orth (h : Transfer B C Q σ t) (i : E) (v : V) :
    v ∈ B.orthogonal (Q i).ker ↔ t v ∈ C.orthogonal (Q (σ i)).ker := by
  rw [BilinForm.mem_orthogonal_iff,BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv w hw
    obtain ⟨y,rfl⟩ := t.surjective w
    exact (h.zero _ _).mp (hv _ ((h.core i y).mpr hw))
  · exact fun hv y hy => (h.zero _ _).mpr (hv _ ((h.core i y).mp hy))

structure Regular (B : BilinForm K V) (Q : E → BilinForm K V) : Prop where
  alt : B.IsAlt
  altQ : ∀ i, (Q i).IsAlt
  codim : ∀ i, finrank K (Q i).ker + 2 = finrank K V
  active : ∀ i, ¬B.ker ≤ (Q i).ker
  shift : ∀ i, ∃ t, Transfer B (B + Q i) Q (Equiv.refl E) t

variable [FiniteDimensional K V]

theorem polar_twice (alt : B.IsAlt) (J : Submodule K V) :
    B.orthogonal (B.orthogonal J) = B.ker ⊔ J := by
  have hh : B.ker ⊔ J ≤ B.orthogonal (B.orthogonal J) := by
    refine sup_le (ker_le alt _) ?_
    intro x hx
    exact BilinForm.mem_orthogonal_iff.mpr (fun y hy =>
      alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp hy x hx))
  apply (Submodule.eq_of_le_of_finrank_le hh _).symm
  have a := BilinForm.finrank_add_finrank_orthogonal' (B := B) J
  have b := BilinForm.finrank_add_finrank_orthogonal' (B := B) (B.orthogonal J)
  rw [inf_eq_right.mpr (ker_le alt _)] at b
  rw [sup_comm]
  have c := Submodule.finrank_sup_add_finrank_inf_eq J B.ker
  omega

theorem Regular.polar (h : Regular B Q) (i : E) :
    B.orthogonal (Q i).ker = B.ker ⊔ (B + Q i).ker ∧
      finrank K (B.orthogonal (Q i).ker) = finrank K B.ker + 1 := by
  have le : B.ker ⊔ (B + Q i).ker ≤ B.orthogonal (Q i).ker := by
    refine sup_le (ker_le h.alt _) ?_
    intro v hv
    apply BilinForm.mem_orthogonal_iff.mpr
    intro w hw
    have hh := (h.alt.add (h.altQ i)).eq_iff.mpr (radical.mp hv w)
    change B w v + Q i w v = 0 at hh
    rwa [radical.mp hw v,add_zero] at hh
  have lt : B.ker < B.ker ⊔ (B + Q i).ker := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro hn
    obtain ⟨t,ht⟩ := h.shift i
    apply h.active i
    intro x hx
    have k := (ht.ker x).mp hx
    have l := hn (Submodule.mem_sup_right k)
    apply (ht.core i x).mpr
    apply radical.mpr
    intro y
    have hh := radical.mp k y
    change B (t x) y + Q i (t x) y = 0 at hh
    rw [radical.mp l y,zero_add] at hh
    exact hh
  have lo := Submodule.finrank_lt_finrank_of_lt lt
  have hi := Submodule.finrank_mono le
  have hk : (Q i).ker ⊓ B.ker < B.ker :=
    lt_of_le_not_ge inf_le_right (fun k => h.active i (k.trans inf_le_left))
  have hr := Submodule.finrank_lt_finrank_of_lt hk
  have hf := BilinForm.finrank_add_finrank_orthogonal' (B := B) (Q i).ker
  have := h.codim i
  exact ⟨(Submodule.eq_of_le_of_finrank_le le (by omega)).symm,by omega⟩

theorem Regular.plane (h : Regular B Q) (i : E) :
    finrank K (B.ker ⊔ (Q i).ker : Submodule K V) + 1 = finrank K V := by
  have hp := BilinForm.finrank_add_finrank_orthogonal' (B := B) (B.orthogonal (Q i).ker)
  rw [polar_twice h.alt,inf_eq_right.mpr (ker_le h.alt _),(h.polar i).2] at hp
  omega

def Pair (B : BilinForm K V) (Q : E → BilinForm K V) (i j : E) : Prop :=
  ¬ B.orthogonal (Q i).ker ≤ B.ker ⊔ (Q j).ker

omit [FiniteDimensional K V] in
theorem Transfer.pair (h : Transfer B C Q σ t) (i j : E) :
    Pair B Q i j ↔ Pair C Q (σ i) (σ j) := by
  apply not_congr
  constructor
  · intro hl y hy
    obtain ⟨x,rfl⟩ := t.surjective y
    exact (h.sup j x).mp (hl ((h.orth i x).mpr hy))
  · exact fun hl x hx => (h.sup j x).mpr (hl ((h.orth i x).mp hx))

theorem pair_symm (alt : B.IsAlt) {i j : E} (h : Pair B Q i j) : Pair B Q j i := by
  unfold Pair at *
  rw [← polar_twice alt] at h ⊢
  intro hl
  apply h
  intro x hx
  exact BilinForm.mem_orthogonal_iff.mpr (fun y hy =>
    alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp (hl hy) x hx))

theorem Regular.cross (h : Regular B Q) {i j : E} (p : Pair B Q i j)
    {v : V} (a : v ∈ B.ker ⊔ (Q j).ker) (b : v ∈ (B + Q i).ker ⊔ (Q j).ker) :
    v ∈ (Q j).ker := by
  let T := B.ker ⊔ (Q j).ker
  let S := (B + Q i).ker ⊔ (Q j).ker
  have ne : ¬S ≤ T := by
    intro hs
    apply p
    rw [(h.polar i).1]
    exact sup_le le_sup_left (le_sup_left.trans hs)
  have st : T ⊔ S = ⊤ := by
    have lt := lt_of_le_not_ge (le_sup_left : T ≤ T ⊔ S) (fun l => ne (le_sup_right.trans l))
    have hi := Submodule.finrank_lt_finrank_of_lt lt
    have e : finrank K T + 1 = finrank K V := h.plane j
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top]; omega)
  have ss : S < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro hs
    obtain ⟨t,ht⟩ := h.shift i
    have eq : T = ⊤ := top_unique (fun x _ => (ht.sup j x).mpr (hs (Submodule.mem_top)))
    have e : finrank K T + 1 = finrank K V := h.plane j
    rw [eq,finrank_top] at e
    omega
  have eq : (Q j).ker = T ⊓ S := by
    apply Submodule.eq_of_le_of_finrank_le (le_inf le_sup_right le_sup_right)
    have t : finrank K T + 1 = finrank K V := h.plane j
    have s := Submodule.finrank_lt_finrank_of_lt ss
    have r := Submodule.finrank_sup_add_finrank_inf_eq T S
    rw [st,finrank_top] at r
    rw [finrank_top] at s
    have := h.codim j
    change finrank K ↥(T ⊓ S) ≤ finrank K (Q j).ker
    omega
  rw [eq]
  exact ⟨a,b⟩

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Relation
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  {B C : BilinForm K V} {Q : E → BilinForm K V} {σ : E ≃ E} {t : V ≃+ V}

def part (B : BilinForm K V) (Q : E → BilinForm K V) (i : E) : Set E :=
  {j | ReflTransGen (Pair B Q) i j}

theorem mem_part {i j : E} : j ∈ part B Q i ↔ ReflTransGen (Pair B Q) i j := Iff.rfl
theorem self_part (i : E) : i ∈ part B Q i := ReflTransGen.refl
theorem next_part {a i j : E} (h : i ∈ part B Q a) (p : Pair B Q i j) :
    j ∈ part B Q a := (mem_part.mp h).tail p

theorem Transfer.part (h : Transfer B C Q σ t) (i j : E) :
    j ∈ part B Q i ↔ σ j ∈ part C Q (σ i) := by
  constructor
  · intro p
    rw [mem_part] at p
    induction p with
    | refl => exact self_part _
    | tail _ q ih => exact next_part ih ((h.pair _ _).mp q)
  · intro p
    have le : Pair C Q ≤ Function.onFun (Pair B Q) σ.symm := by
      intro a b hab
      apply (h.pair _ _).mpr
      simpa using hab
    have hp : ReflTransGen (Pair B Q) (σ.symm (σ i)) (σ.symm (σ j)) :=
      ReflTransGen.lift σ.symm le (σ i) (σ j) p
    simpa [mem_part] using hp

def core (Q : E → BilinForm K V) (S : Set E) : Submodule K V := ⨅ i ∈ S, (Q i).ker

theorem mem_core {S : Set E} {v : V} :
    v ∈ Polar.core Q S ↔ ∀ i ∈ S, v ∈ (Q i).ker := by
  simp only [core,Submodule.mem_iInf]

theorem Transfer.wide (h : Transfer B C Q (Equiv.refl E) t) (S : Set E) (x : V) :
    x ∈ B.orthogonal (Polar.core Q S) ↔ t x ∈ C.orthogonal (Polar.core Q S) := by
  have hh : ∀ y, y ∈ Polar.core Q S ↔ t y ∈ Polar.core Q S := by
    intro y
    rw [mem_core,mem_core]
    exact forall_congr' (fun i => forall_congr' (fun _ => h.core i y))
  rw [BilinForm.mem_orthogonal_iff,BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx w hw
    obtain ⟨y,rfl⟩ := t.surjective w
    exact (h.zero _ _).mp (hx _ ((hh y).mpr hw))
  · exact fun hx y hy => (h.zero _ _).mpr (hx _ ((hh y).mp hy))

theorem stay {I : Submodule K V} {i : E} {x : V}
    (hx : x ∈ B.orthogonal I) (hi : x ∈ (Q i).ker) (alt : (Q i).IsAlt) :
    x ∈ (B + Q i).orthogonal I := by
  apply BilinForm.mem_orthogonal_iff.mpr
  intro v hv
  change B v x + Q i v x = 0
  rw [BilinForm.mem_orthogonal_iff.mp hx v hv,zero_add]
  exact alt.eq_iff.mpr (radical.mp hi v)

variable [FiniteDimensional K V]

theorem part_symm (alt : B.IsAlt) {i j : E} (q : j ∈ part B Q i) : i ∈ part B Q j := by
  rw [mem_part] at q
  induction q with
  | refl => exact self_part _
  | tail _ p ih => exact ReflTransGen.head (pair_symm alt p) ih

theorem part_eq (alt : B.IsAlt) {i j : E} (q : j ∈ part B Q i) : part B Q i = part B Q j := by
  ext k
  exact ⟨fun h => (mem_part.mp (part_symm alt q)).trans h,fun h => (mem_part.mp q).trans h⟩

theorem Regular.pair_diff (h : Regular B Q) {i j : E} (p : Pair B Q i j) :
    (Q i).ker ≠ (Q j).ker := by
  intro eq
  have hil : ¬B.orthogonal (Q i).ker ≤ B.ker := by
    intro le
    have t := Submodule.finrank_mono le
    rw [(h.polar i).2] at t
    omega
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp hil
  have za : B.orthogonal (Q i).ker = B.ker ⊔ Submodule.span K {z} := by
    have le : B.ker ⊔ Submodule.span K {z} ≤ B.orthogonal (Q i).ker :=
      sup_le (ker_le h.alt _) ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    have lt : B.ker < B.ker ⊔ Submodule.span K {z} :=
      lt_of_le_not_ge le_sup_left (fun hn => nz ((Submodule.span_singleton_le_iff_mem _ _).mp
        (le_sup_right.trans hn)))
    exact (Submodule.eq_of_le_of_finrank_le le (by
      have := Submodule.finrank_lt_finrank_of_lt lt
      rw [(h.polar i).2]
      omega)).symm
  apply p
  rw [← eq,← polar_twice h.alt,za]
  refine sup_le (ker_le h.alt _) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  apply BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,radical.mp ha z,
    h.alt z,smul_zero,zero_add]

theorem Regular.propagate (h : Regular B Q) (i : E) (S : Set E)
    (bounds : ∀ j ∈ part B Q i, B.orthogonal (core Q S) ≤ B.ker ⊔ (Q j).ker) :
    B.orthogonal (core Q S) ≤ B.ker ⊔ core Q (part B Q i) := by
  let I := core Q S
  intro v hv
  obtain ⟨a,ha,x,hx,rfl⟩ := Submodule.mem_sup.mp (bounds i (self_part _) hv)
  have he : x ∈ B.orthogonal I :=
    (add_mem_cancel_left (ker_le h.alt _ ha)).mp hv
  refine Submodule.mem_sup.mpr ⟨a,ha,x,mem_core.mpr ?_,rfl⟩
  intro j hj
  rw [mem_part] at hj
  induction hj with
  | refl => exact hx
  | @tail k j path p ih =>
    obtain ⟨t,ht⟩ := h.shift k
    obtain ⟨y,rfl⟩ := t.surjective x
    have hy : y ∈ B.orthogonal I :=
      (ht.wide S y).mpr (stay he ih (h.altQ k))
    have hj' := bounds j (next_part path p)
    exact h.cross p (hj' he) ((ht.sup j y).mp (hj' hy))

theorem Regular.single_out (h : Regular B Q) {i j : E} (outside : j ∉ part B Q i) :
    B.orthogonal (Q j).ker ≤ B.ker ⊔ core Q (part B Q i) := by
  have e : core Q {j} = (Q j).ker := by ext x; simp [mem_core]
  rw [← e]
  apply h.propagate
  intro k hk
  rw [e]
  by_contra hn
  exact outside (next_part hk (pair_symm h.alt hn))

theorem Regular.disjoint (h : Regular B Q) {i j : E} (ne : part B Q i ≠ part B Q j) :
    B.orthogonal (core Q (part B Q j)) ≤ B.ker ⊔ core Q (part B Q i) := by
  apply h.propagate
  intro k hk
  have nk : k ∉ part B Q j := fun hj => ne ((part_eq h.alt hk).trans (part_eq h.alt hj).symm)
  have sl := h.single_out nk
  rw [← polar_twice h.alt] at sl ⊢
  intro x hx
  exact BilinForm.mem_orthogonal_iff.mpr (fun y hy =>
    h.alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp (sl hy) x hx))

theorem Regular.one_direction (h : Regular B Q) (i : E) :
    B.ker ⊓ (Q i).ker ≤ core Q (part B Q i) := by
  intro x hx
  apply mem_core.mpr
  intro j hj
  rw [mem_part] at hj
  induction hj with
  | refl => exact hx.2
  | @tail k j path p ih =>
    have hv : x ∈ (B + Q k).ker := by
      rw [mem_ker,LinearMap.add_apply,mem_ker.mp hx.1,mem_ker.mp ih,zero_add]
    exact h.cross p (Submodule.mem_sup_left hx.1) (Submodule.mem_sup_left hv)

theorem Regular.dim_direction (h : Regular B Q) (i : E) :
    finrank K B.ker ≤ finrank K ↥(core Q (part B Q i) ⊓ B.ker) + 1 := by
  have le : B.ker ⊓ (Q i).ker ≤ core Q (part B Q i) ⊓ B.ker :=
    le_inf (h.one_direction i) inf_le_left
  have ht := Submodule.finrank_mono le
  have s := Submodule.finrank_sup_add_finrank_inf_eq B.ker (Q i).ker
  have a := h.plane i
  have b := h.codim i
  omega

end
end Gillibert.Clique.Polar
end

section
/- A dimension estimate for mutually orthogonal classes of interactions. -/
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

def fan (L : E → Submodule K V) (S : Finset E) : Submodule K V := ⨆ i ∈ S, L i

theorem fan_bound (L : E → Submodule K V) (F : Finset E)
    (alt : B.IsAlt) (cross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → L i ≤ B.orthogonal (L j)) :
    let M := fan L F
    let T := M ⊓ B.orthogonal M
    (∑ i ∈ F, finrank K (L i)) + finrank K T ≤
      finrank K M + ∑ i ∈ F, finrank K ↥(L i ⊓ T) := by
  intro M T
  have inside : ∀ i ∈ F, L i ≤ M := fun i hi => le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  have aux : ∀ S ⊆ F, (∑ i ∈ S, finrank K (L i)) + finrank K T ≤
      finrank K ↥(T ⊔ fan L S) + ∑ i ∈ S, finrank K ↥(L i ⊓ T) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp only [sum_empty,zero_add,add_zero]; exact Submodule.finrank_mono le_sup_left
    | @insert i S hn ih =>
      intro sub
      have hi := sub (mem_insert_self i S)
      have hs := (insert_subset_iff.mp sub).2
      have subset : L i ⊓ (T ⊔ fan L S) ≤ L i ⊓ T := by
        intro x hx
        refine ⟨hx.1,inside i hi hx.1,?_⟩
        have ax : x ∈ B.orthogonal (L i) := by
          have le : T ⊔ fan L S ≤ B.orthogonal (L i) := by
            refine sup_le ?_ (iSup_le (fun j => iSup_le (fun hj => cross j (hs hj) i hi
              (fun h => hn (h ▸ hj)))))
            exact fun y hy => BilinForm.mem_orthogonal_iff.mpr (fun z hz =>
              BilinForm.mem_orthogonal_iff.mp hy.2 z (inside i hi hz))
          exact le hx.2
        have e : M ≤ B.orthogonal (Submodule.span K {x}) := by
          refine iSup_le (fun j => iSup_le (fun hj => ?_))
          have h : x ∈ B.orthogonal (L j) := by
            by_cases he : i = j
            · exact he ▸ ax
            · exact cross i hi j hj he hx.1
          intro z hz
          apply BilinForm.mem_orthogonal_iff.mpr
          intro y hy
          obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
          simp only [map_smul,LinearMap.smul_apply,alt.eq_iff.mpr
            (BilinForm.mem_orthogonal_iff.mp h z hz),smul_zero]
        exact BilinForm.mem_orthogonal_iff.mpr (fun y hy => alt.eq_iff.mpr
          (BilinForm.mem_orthogonal_iff.mp (e hy) _ (Submodule.subset_span (Set.mem_singleton x))))
      have eq : T ⊔ fan L (insert i S) = L i ⊔ (T ⊔ fan L S) := by
        have e : fan L (insert i S) = L i ⊔ fan L S := by
          apply le_antisymm
          · refine iSup_le (fun j => iSup_le (fun hj => ?_))
            rcases mem_insert.mp hj with rfl|hj
            · exact le_sup_left
            · exact (le_iSup_of_le j (le_iSup_of_le hj le_rfl) : L j ≤ fan L S).trans le_sup_right
          · refine sup_le (le_iSup_of_le i (le_iSup_of_le (mem_insert_self _ _) le_rfl))
              (iSup_le (fun j => iSup_le (fun hj => ?_)))
            exact le_iSup_of_le j (le_iSup_of_le (mem_insert_of_mem hj) le_rfl)
        rw [e,sup_left_comm]
      rw [sum_insert hn,sum_insert hn,eq]
      have ht := Submodule.finrank_mono subset
      have add := Submodule.finrank_sup_add_finrank_inf_eq (L i) (T ⊔ fan L S)
      have := ih hs
      omega
  have e : T ⊔ fan L F = M := sup_eq_right.mpr inf_le_left
  have h := aux F (Subset.refl _)
  rw [e] at h
  exact h

/-- Sample independent coordinates detecting the quotient by U. -/
theorem sample (q : A → V →ₗ[K] K) (U : Submodule K V)
    (det : ∀ v, v ∈ U ↔ ∀ a, q a v = 0)
    (T : Submodule K V) (le : U ≤ T) :
    ∃ F : Finset A, F.card + finrank K U ≤ finrank K T ∧
      ∀ v ∈ T, (∀ a ∈ F, q a v = 0) → v ∈ U := by
  suffices ∀ n : ℕ, ∀ T : Submodule K V, U ≤ T → finrank K T ≤ n →
      ∃ F : Finset A, F.card + finrank K U ≤ finrank K T ∧
        ∀ v ∈ T, (∀ a ∈ F, q a v = 0) → v ∈ U from this _ T le le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T ht hn
    by_cases h : T ≤ U
    · exact ⟨∅,by simpa using Submodule.finrank_mono ht,fun _ hv _ => h hv⟩
    obtain ⟨v,hv,nv⟩ := Set.not_subset.mp h
    change v ∉ U at nv
    rw [det v] at nv
    push Not at nv
    obtain ⟨a,ha⟩ := nv
    let P := T ⊓ (q a).ker
    have hu : U ≤ P := le_inf ht (fun x hx => mem_ker.mpr ((det x).mp hx a))
    have lt : P < T := lt_of_le_not_ge inf_le_left (fun h => ha (mem_ker.mp (h hv).2))
    have sl := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨F,hF,hs⟩ := ih _ (lt_of_lt_of_le sl hn) P hu le_rfl
    refine ⟨insert a F,?_,fun w hw hz => hs w ⟨hw,mem_ker.mpr (hz a (mem_insert_self _ _))⟩
      (fun b hb => hz b (mem_insert_of_mem hb))⟩
    have := card_insert_le a F
    omega

theorem test_rank (q : A → V →ₗ[K] K) (F : Finset A) (L U : Submodule K V)
    (test : ∀ v ∈ L, (∀ a ∈ F, q a v = 0) → v ∈ U) :
    finrank K L ≤ F.card + finrank K U := by
  let m : L →ₗ[K] (↥F → K) :=
    { toFun := fun v a => q a.val v.val
      map_add' := by intro x y; ext; simp
      map_smul' := by intro r x; ext; simp }
  let g : m.ker →ₗ[K] U :=
    { toFun := fun v => ⟨v.val.val,test _ v.val.property (fun a ha =>
        congrFun (mem_ker.mp v.property) ⟨a,ha⟩)⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : U => x.val) h))
  have hk := LinearMap.finrank_le_finrank_of_injective inj
  have hr := m.range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at hr
  rw [← m.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hr hk

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

theorem incidence (F : Finset E) (S : E → Finset A) (d : ℕ)
    (degree : ∀ a, (F.filter (fun i => a ∈ S i)).card = d) (P : Finset A) :
    ∑ i ∈ F, (P ∩ S i).card = P.card * d := by
  have eq : ∀ i, (P ∩ S i).card = ∑ a ∈ P, if a ∈ S i then (1 : ℕ) else 0 := by
    intro i
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  simp_rw [eq]
  rw [sum_comm]
  have e : ∀ a, (∑ i ∈ F, if a ∈ S i then (1 : ℕ) else 0) = d := by
    intro a
    rw [← sum_filter]
    simpa using degree a
  simp [e]

theorem incompatible [Fintype A] (dim : finrank K V = Fintype.card A)
    (alt : B.IsAlt) (pos : 0 < finrank K B.ker)
    (F : Finset E) (ne : F.Nonempty) (L : E → Submodule K V)
    (contains : ∀ i ∈ F, B.ker ≤ L i)
    (cross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → L i ≤ B.orthogonal (L j))
    (q : A → V →ₗ[K] K) (det : ∀ v, v ∈ B.ker ↔ ∀ a, q a v = 0)
    (S : E → Finset A) (d : ℕ) (large : 2 ≤ d)
    (degree : ∀ a, (F.filter (fun i => a ∈ S i)).card = d)
    (support : ∀ i ∈ F, ∀ v ∈ L i, ∀ a ∉ S i, q a v = 0)
    (lb : ∀ i ∈ F, (S i).card + 2 * finrank K B.ker ≤ 2 * finrank K (L i)) : False := by
  let M := fan L F
  let T := M ⊓ B.orthogonal M
  have tm : T ≤ M := inf_le_left
  obtain ⟨j,hj⟩ := ne
  have um : B.ker ≤ M := (contains j hj).trans (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  have ut : B.ker ≤ T := le_inf um (ker_le alt _)
  have st : finrank K M + finrank K T ≤ Fintype.card A + finrank K B.ker := by
    have e := BilinForm.finrank_add_finrank_orthogonal' (B := B) M
    rw [dim,inf_eq_right.mpr um] at e
    exact (Nat.add_le_add_left (Submodule.finrank_mono
      (show T ≤ B.orthogonal M from inf_le_right)) _).trans e.le
  obtain ⟨P,hP,hp⟩ := sample q _ det T ut
  have lower : Fintype.card A * d + F.card * (2 * finrank K B.ker) ≤
      2 * ∑ i ∈ F, finrank K (L i) := by
    have s := incidence F S d degree univ
    simp only [univ_inter,card_univ] at s
    have le := sum_le_sum lb
    rw [sum_add_distrib,s,sum_const,smul_eq_mul,← mul_sum] at le
    exact le
  have upper : (∑ i ∈ F, finrank K ↥(L i ⊓ T)) ≤ P.card * d + F.card * finrank K B.ker := by
    rw [← incidence F S d degree P,← smul_eq_mul (a := F.card),← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    apply test_rank q
    intro v hv ht
    apply hp v hv.2
    intro a ha
    by_cases h : a ∈ S i
    · exact ht a (mem_inter.mpr ⟨ha,h⟩)
    · exact support i hi v hv.1 a h
  have sum : (∑ i ∈ F, finrank K (L i)) + finrank K T ≤
      finrank K M + ∑ i ∈ F, finrank K ↥(L i ⊓ T) := fan_bound L F alt cross
  have mt := Submodule.finrank_mono tm
  have left : 2 * P.card + finrank K B.ker ≤ Fintype.card A := by omega
  have inc : 2 * (Fintype.card A - 2 * P.card) ≤ d * (Fintype.card A - 2 * P.card) :=
    Nat.mul_le_mul_right _ large
  let z := Fintype.card A - 2 * P.card
  have ez : Fintype.card A = 2 * P.card + z := by unfold z; omega
  have mul : Fintype.card A * d = 2 * (P.card * d) + z * d := by
    conv_lhs => rw [ez]
    ring
  change 2 * z ≤ d * z at inc
  rw [mul_comm d] at inc
  rw [mul,show F.card * (2 * finrank K B.ker) = 2 * (F.card * finrank K B.ker) by ring] at lower
  omega

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Param
open scoped Classical
noncomputable section

abbrev FieldOf (E k : Type) [Field k] := FractionRing (MvPolynomial E k)

variable {E k : Type} [Field k]

def coord (i : E) : FieldOf E k := algebraMap (MvPolynomial E k) _ (MvPolynomial.X i)

theorem coord_injective : Function.Injective (coord (E := E) (k := k)) :=
  (IsFractionRing.injective (MvPolynomial E k) (FieldOf E k)).comp MvPolynomial.X_injective

theorem coord_ne {i j : E} (h : i ≠ j) : coord (k := k) i ≠ coord j :=
  coord_injective.ne h

theorem coord_ne_zero (i : E) : coord (k := k) i ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero i ((IsFractionRing.injective (MvPolynomial E k) (FieldOf E k))
    (h.trans (map_zero _).symm))

def rename (σ : E ≃ E) : FieldOf E k ≃+* FieldOf E k :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv k σ).toRingEquiv

@[simp] theorem rename_coord (σ : E ≃ E) (i : E) :
    rename (k := k) σ (coord i) = coord (σ i) := by
  unfold rename coord
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [MvPolynomial.renameEquiv_apply]

def translatePoly (s : E → Prop) : MvPolynomial E k ≃ₐ[k] MvPolynomial E k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i => if s i then MvPolynomial.X i + 1 else MvPolynomial.X i))
    (MvPolynomial.aeval (fun i => if s i then MvPolynomial.X i - 1 else MvPolynomial.X i))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases h : s i <;> simp [h])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases h : s i <;> simp [h])

def translate (s : E → Prop) : FieldOf E k ≃+* FieldOf E k :=
  IsFractionRing.ringEquivOfRingEquiv (translatePoly (k := k) s).toRingEquiv

@[simp] theorem translate_coord (s : E → Prop) (i : E) :
    translate (k := k) s (coord i) = if s i then coord i + 1 else coord i := by
  unfold translate coord
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (MvPolynomial E k) _ ((MvPolynomial.aeval (R := k)
    (fun j => if s j then MvPolynomial.X j + 1 else MvPolynomial.X j)) (MvPolynomial.X i)) = _
  by_cases h : s i <;> simp [h]

def shift (i : E) : FieldOf E k ≃+* FieldOf E k := translate (fun j => j = i)

@[simp] theorem shift_coord (i j : E) :
    shift (k := k) i (coord j) = if j = i then coord j + 1 else coord j :=
  translate_coord _ _

end
end Gillibert.Clique.Param
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

/-- Ordered triples. Different indices may represent the same triple. -/
structure Tri (A E : Type) where
  x : E → A
  y : E → A
  z : E → A
  xy : ∀ i, x i ≠ y i
  xz : ∀ i, x i ≠ z i
  yz : ∀ i, y i ≠ z i

namespace Tri
variable {A E K : Type} [Field K] (t : Tri A E)

def cells (i : E) : Finset A := {t.x i,t.y i,t.z i}

@[simp] theorem mem_cells {a : A} {i : E} :
    a ∈ t.cells i ↔ a = t.x i ∨ a = t.y i ∨ a = t.z i := by simp [cells]

@[simp] theorem card_cells (i : E) : (t.cells i).card = 3 := by
  simp [cells,t.xy i,t.xz i,t.yz i]

def Connected : Prop := ∀ P : A → Prop, (∀ i, P (t.x i) ↔ P (t.y i)) → ∀ a b, P a ↔ P b

def Cyclic : Prop := ∀ i, (∃ j, t.x j = t.y i ∧ t.y j = t.z i) ∧
  ∃ k, t.x k = t.z i ∧ t.y k = t.x i

def Auto (σ : E ≃ E) (τ : A ≃ A) : Prop :=
  (∀ i, t.x (σ i) = τ (t.x i)) ∧ (∀ i, t.y (σ i) = τ (t.y i)) ∧
    ∀ i, t.z (σ i) = τ (t.z i)

def Uniform : Prop :=
  Function.Surjective t.x ∧ ∀ i j, ∃ σ τ, t.Auto σ τ ∧ σ i = j

theorem Connected.const (hc : t.Connected) {D : Type} (f : A → D)
    (h : ∀ i, f (t.x i) = f (t.y i)) (a b : A) : f a = f b :=
  (hc (fun u => f a = f u) (fun i => by rw [h i]) a b).mp rfl

def delta (a : A) : A → K := fun b => if b = a then 1 else 0

def plane (i : E) : BilinForm K (A → K) :=
  { toFun := fun f =>
      { toFun := fun g => (f (t.x i) - f (t.y i)) * (g (t.x i) - g (t.z i)) -
          (f (t.x i) - f (t.z i)) * (g (t.x i) - g (t.y i))
        map_add' := by intro u v; simp; ring
        map_smul' := by intro c v; simp; ring }
    map_add' := by intro u v; ext; simp; ring
    map_smul' := by intro c v; ext; simp; ring }

theorem plane_apply (i : E) (f g : A → K) :
    t.plane i f g = (f (t.x i) - f (t.y i)) * (g (t.x i) - g (t.z i)) -
      (f (t.x i) - f (t.z i)) * (g (t.x i) - g (t.y i)) := rfl

theorem alt (i : E) : (t.plane (K := K) i).IsAlt := by
  intro f
  rw [plane_apply]
  ring

theorem inker (i : E) (f : A → K) :
    f ∈ (t.plane i).ker ↔ f (t.x i) = f (t.y i) ∧ f (t.x i) = f (t.z i) := by
  rw [radical]
  constructor
  · intro h
    have a := h (delta (t.z i))
    have b := h (delta (t.y i))
    simp [plane_apply,delta,t.xy i,t.xz i,t.yz i,(t.yz i).symm] at a b
    exact ⟨(sub_eq_zero.mp a).symm,sub_eq_zero.mp b⟩
  · rintro ⟨a,b⟩ g
    simp [plane_apply,← a,← b]

theorem inker' (i : E) (f : A → K) :
    f ∈ (t.plane i).ker ↔ ∀ a ∈ t.cells i, ∀ b ∈ t.cells i, f a = f b := by
  simp only [inker,mem_cells]
  grind

variable [Fintype A]

theorem codim (i : E) : finrank K (t.plane (K := K) i).ker + 2 = finrank K (A → K) := by
  let L : (A → K) →ₗ[K] (K × K) :=
    { toFun := fun f => (f (t.y i) - f (t.x i),f (t.z i) - f (t.x i))
      map_add' := by intro u v; ext <;> simp <;> ring
      map_smul' := by intro c v; ext <;> simp [mul_sub] }
  have ker : L.ker = (t.plane i).ker := by
    ext f
    rw [inker,mem_ker]
    change (f (t.y i) - f (t.x i),f (t.z i) - f (t.x i)) = ((0 : K),(0 : K)) ↔ _
    rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero]
    exact and_congr eq_comm eq_comm
  have onto : Function.Surjective L := by
    rintro ⟨u,v⟩
    refine ⟨fun a => if a = t.y i then u else if a = t.z i then v else 0,?_⟩
    simp [L,t.xy i,t.xz i,(t.yz i).symm]
  have e := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_self,ker] at e
  omega

theorem delta_sum (f : A → K) : ∑ a, f a • delta a = f := by
  ext a
  simp [Finset.sum_apply,delta]

def observe (B : BilinForm K (A → K)) (a : A) : (A → K) →ₗ[K] K := B (delta a)

theorem observe_ker {B : BilinForm K (A → K)} (alt : B.IsAlt) (f : A → K) :
    f ∈ B.ker ↔ ∀ a, observe B a f = 0 := by
  rw [radical]
  constructor
  · exact fun h a => alt.eq_iff.mpr (h (delta a))
  · intro h g
    rw [← delta_sum g,map_sum]
    exact sum_eq_zero (fun a _ => by rw [map_smul,alt.eq_iff.mpr (h a),smul_zero])

def support (S : Set E) : Finset A := univ.filter (fun a => ∃ i ∈ S, a ∈ t.cells i)

@[simp] theorem mem_support {a : A} {S : Set E} :
    a ∈ t.support S ↔ ∃ i ∈ S, a ∈ t.cells i := by simp [support]

theorem outside {B : BilinForm K (A → K)} (S : Set E) (v : A → K)
    (hv : v ∈ B.orthogonal (core t.plane S)) (a : A) (ha : a ∉ t.support S) :
    observe B a v = 0 := by
  apply BilinForm.mem_orthogonal_iff.mp hv
  apply mem_core.mpr
  intro i hi
  apply (t.inker' _ _).mpr
  have hn : ∀ x ∈ t.cells i, x ≠ a := fun x hx e => ha ((t.mem_support).mpr ⟨i,hi,e ▸ hx⟩)
  intro x hx y hy
  simp [delta,hn x hx,hn y hy]

omit [Fintype A]
variable [Fintype E]

def weighted (r : E → K) : BilinForm K (A → K) := ∑ i, r i • t.plane i

theorem weighted_apply (r : E → K) (f g : A → K) :
    t.weighted r f g = ∑ i, r i * t.plane i f g := by
  simp [weighted,LinearMap.sum_apply]

theorem weighted_alt (r : E → K) : (t.weighted r).IsAlt := by
  intro f
  simp [weighted_apply,t.alt (K := K) _ f]

end Tri
end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K k : Type} [Field K] [Field k]
  {t : Tri A E} {σ : E ≃ E} {τ : A ≃ A}

def transport (τ : A ≃ A) (φ : K ≃+* K) : (A → K) ≃+ (A → K) where
  toFun := fun f a => φ (f (τ.symm a))
  invFun := fun f a => φ.symm (f (τ a))
  left_inv := by intro f; ext a; simp
  right_inv := by intro f; ext a; simp
  map_add' := by intro f g; ext a; simp

@[simp] theorem transport_apply (τ : A ≃ A) (φ : K ≃+* K) (f : A → K) (a : A) :
    transport τ φ f (τ a) = φ (f a) := by simp [transport]

variable [Fintype E]

theorem Auto.transfer (h : t.Auto σ τ) (φ : K ≃+* K) (r s : E → K)
    (eq : ∀ i, s (σ i) = φ (r i)) :
    Transfer (t.weighted r) (t.weighted s) t.plane σ (transport τ φ) := by
  constructor
  · intro f g
    have e : t.weighted s (transport τ φ f) (transport τ φ g) = φ (t.weighted r f g) := by
      rw [weighted_apply,weighted_apply,map_sum,← Equiv.sum_comp σ]
      apply sum_congr rfl
      intro i _
      simp [plane_apply,h.1,h.2.1,h.2.2,eq]
    rw [e]
    simp
  · intro i f
    rw [inker,inker]
    simp [h.1,h.2.1,h.2.2]

def generic (k : Type) [Field k] (t : Tri A E) : BilinForm (FieldOf E k) (A → FieldOf E k) :=
  t.weighted coord

theorem Auto.generic (h : t.Auto σ τ) :
    Transfer (t.generic k) (t.generic k) t.plane σ (transport τ (rename σ)) :=
  h.transfer _ _ _ (fun i => (rename_coord σ i).symm)

theorem shift_generic (t : Tri A E) (i : E) :
    Transfer (t.generic k) (t.generic k + t.plane i) t.plane (Equiv.refl E)
      (transport (Equiv.refl A) (shift i)) := by
  let s : E → FieldOf E k := fun j => shift i (coord j)
  have he : t.weighted s = t.generic k + t.plane i := by
    unfold generic weighted
    have h : ∀ j, s j • t.plane (K := FieldOf E k) j =
        coord (k := k) j • t.plane j + (if j = i then t.plane j else 0) := by
      intro j
      by_cases hj : j = i <;> simp [s,hj,add_smul]
    simp_rw [h]
    rw [sum_add_distrib]
    simp
  rw [← he]
  exact Auto.transfer ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ _ _ _ (fun _ => rfl)

omit [Fintype E] in
theorem Auto.cells (h : t.Auto σ τ) (i : E) (a : A) :
    a ∈ t.cells i ↔ τ a ∈ t.cells (σ i) := by
  simp [mem_cells,h.1,h.2.1,h.2.2]

variable [Fintype A]

omit [Fintype E] in
theorem ker_small (t : Tri A E) (hc : t.Connected) (i : E)
    (B : BilinForm K (A → K)) (sub : B.ker ≤ core t.plane Set.univ) : finrank K B.ker ≤ 1 := by
  let q := fun a => LinearMap.proj (R := K) (φ := fun _ : A => K) a
  have ht : ∀ f ∈ B.ker, (∀ a ∈ ({t.x i} : Finset A), q a f = 0) → f ∈ (⊥ : Submodule K (A → K)) := by
    intro f hf hz
    have hv : ∀ j, f (t.x j) = f (t.y j) :=
      fun j => ((t.inker j f).mp ((mem_core.mp (sub hf)) j (Set.mem_univ _))).1
    rw [Submodule.mem_bot]
    ext a
    exact (hc.const t f hv a (t.x i)).trans (hz _ (mem_singleton_self _))
  simpa using test_rank q _ B.ker _ ht

theorem separated (t : Tri A E) (hc : t.Connected) (hu : t.Uniform)
    (big : 1 < finrank (FieldOf E k) (t.generic k).ker) (i : E) :
    ∃ f ∈ (t.generic k).ker, f (t.x i) ≠ f (t.y i) := by
  have ex : ∃ f ∈ (t.generic k).ker, ∃ j, f (t.x j) ≠ f (t.y j) := by
    by_contra hn
    push Not at hn
    apply (not_le_of_gt big)
    apply t.ker_small hc i
    intro f hf
    apply mem_core.mpr
    intro j _
    exact (t.inker _ _).mpr ⟨hn _ hf _,hc.const t f (hn f hf) _ _⟩
  obtain ⟨f,hf,j,hj⟩ := ex
  obtain ⟨σ,τ,h,rfl⟩ := hu.2 j i
  exact ⟨_,(h.generic.ker _).mp hf,by
    rw [h.1,h.2.1,transport_apply,transport_apply]
    exact (rename σ).injective.ne hj⟩

theorem regular (t : Tri A E) (hc : t.Connected) (hu : t.Uniform)
    (big : 1 < finrank (FieldOf E k) (t.generic k).ker) :
    Regular (t.generic k) t.plane := by
  refine ⟨weighted_alt _ _,alt _,codim _,?_,fun i => ⟨_,t.shift_generic i⟩⟩
  intro i hi
  obtain ⟨f,hf,hne⟩ := t.separated hc hu big i
  exact hne ((t.inker i f).mp (hi hf)).1

end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K : Type} [Fintype A] [Field K]
  (t : Tri A E) {B : BilinForm K (A → K)}

theorem component_count (S : Set E) :
    ∃ d : ℕ, 3 * d ≤ (t.support S).card ∧
      finrank K (core (t.plane (K := K)) S) + (t.support S).card ≤ Fintype.card A + d := by
  let L := core (t.plane (K := K)) S
  let P := t.support S
  let q : A → L →ₗ[K] K := fun a => (LinearMap.proj a).domRestrict L
  let R := P.image q
  refine ⟨R.card,?_,?_⟩
  · have lower : ∀ p ∈ R, 3 ≤ (P.filter (fun a => q a = p)).card := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨i,hi,hx⟩ := (t.mem_support).mp ha
      rw [← t.card_cells i]
      apply card_le_card
      intro b hb
      refine mem_filter.mpr ⟨(t.mem_support).mpr ⟨i,hi,hb⟩,?_⟩
      apply LinearMap.ext
      intro f
      exact (t.inker' i f.val).mp ((mem_core.mp f.property) i hi) b hb a hx
    have e := sum_fiberwise_of_maps_to (g := q) (s := P) (t := R)
      (fun a ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))
    have l := sum_le_sum lower
    simp only [sum_const,smul_eq_mul,mul_one] at e l
    rw [mul_comm]
    exact l.trans e.le
  · let m : L →ₗ[K] ((↥R → K) × (↥Pᶜ → K)) :=
      { toFun := fun f => (fun r => r.val f,fun a => f.val a)
        map_add' := by intro f g; ext <;> simp
        map_smul' := by intro c f; ext <;> simp }
    have inj : Function.Injective m := by
      intro f g h
      apply Subtype.ext
      ext a
      by_cases ha : a ∈ P
      · exact congrFun (congrArg Prod.fst h) ⟨q a,mem_image_of_mem _ ha⟩
      · exact congrFun (congrArg Prod.snd h) ⟨a,mem_compl.mpr ha⟩
    have l := LinearMap.finrank_le_finrank_of_injective inj
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe] at l
    have eq := card_add_card_compl P
    change finrank K L + P.card ≤ Fintype.card A + R.card
    omega

theorem support_large (h : Regular B t.plane) {i j : E} (p : Pair B t.plane i j) :
    4 ≤ (t.support (part B t.plane i)).card := by
  let S := t.support (part B t.plane i)
  have sub : ∀ a ∈ part B t.plane i, t.cells a ⊆ S :=
    fun a ha b hb => (t.mem_support).mpr ⟨a,ha,hb⟩
  by_contra hn
  have eq : ∀ a ∈ part B t.plane i, t.cells a = S := by
    intro a ha
    apply eq_of_subset_of_card_le (sub a ha)
    rw [card_cells]
    unfold S
    omega
  have he := (eq i (self_part _)).trans (eq j (next_part (self_part _) p)).symm
  apply h.pair_diff p
  ext f
  rw [inker',inker',he]

theorem lower (h : Regular B t.plane) {i j : E} (p : Pair B t.plane i j) :
    (t.support (part B t.plane i)).card + 2 * finrank K B.ker ≤
      2 * finrank K (B.orthogonal (core t.plane (part B t.plane i))) := by
  have lo := t.support_large h p
  obtain ⟨d,hd,le⟩ := t.component_count (K := K) (part B t.plane i)
  have dir := h.dim_direction i
  have e := BilinForm.finrank_add_finrank_orthogonal' (B := B) (core t.plane (part B t.plane i))
  rw [finrank_pi] at e
  omega

end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K k : Type} [Fintype A] [Field K] [Field k]
  (t : Tri A E) {B : BilinForm K (A → K)}

theorem small_test [Nonempty E] (hc : t.Connected) (P : Submodule K (A → K))
    (rule : ∀ f ∈ P, ∀ i,
      (f (t.x i) = 0 → f (t.y i) = 0 → f (t.z i) = 0) ∧
      (f (t.x i) = 0 → f (t.z i) = 0 → f (t.y i) = 0) ∧
      (f (t.y i) = 0 → f (t.z i) = 0 → f (t.x i) = 0)) :
    2 * finrank K P ≤ Fintype.card A + 1 := by
  let T := {p : Finset A × Finset A // p.1.Nonempty ∧ 2 * p.2.card ≤ p.1.card + 1 ∧
    ∀ f ∈ P, (∀ a ∈ p.2, f a = 0) → ∀ a ∈ p.1, f a = 0}
  let a := t.x (Classical.arbitrary E)
  have : Nonempty T := ⟨⟨({a},{a}),singleton_nonempty _,by simp,fun _ _ h => h⟩⟩
  obtain ⟨p,hp⟩ := Finite.exists_max (fun p : T => p.val.1.card)
  let S := p.val.1
  let M := p.val.2
  obtain ⟨ne,le,test⟩ := p.property
  have grow : ∀ i, (t.x i ∈ S ↔ t.y i ∈ S) := by
    intro i
    suffices ∀ x y, x ∈ S → y ∉ S → t.z i ≠ y →
        (∀ f ∈ P, f x = 0 → f (t.z i) = 0 → f y = 0) →
        (∀ f ∈ P, f x = 0 → f y = 0 → f (t.z i) = 0) → False by
      exact ⟨fun h => by_contra (fun hn => this _ _ h hn (t.yz i).symm
          (fun f hf => (rule _ hf i).2.1) (fun f hf => (rule _ hf i).1)),
        fun h => by_contra (fun hn => this _ _ h hn (t.xz i).symm
          (fun f hf => (rule _ hf i).2.2) (fun f hf hy hx => (rule _ hf i).1 hx hy))⟩
    intro x y hx ny nz fy fz
    change 2 * M.card ≤ S.card + 1 at le
    by_cases hz : t.z i ∈ S
    · have h : ∀ f ∈ P, (∀ a ∈ M, f a = 0) → ∀ a ∈ insert y S, f a = 0 := by
        intro f hf h a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact fy f hf (test f hf h _ hx) (test f hf h _ hz)
        · exact test f hf h _ ha
      have l := hp ⟨(insert y S,M),insert_nonempty _ _,by
        change 2 * M.card ≤ (insert y S).card + 1
        rw [card_insert_of_notMem ny]; omega,h⟩
      change (insert y S).card ≤ S.card at l
      rw [card_insert_of_notMem ny] at l
      omega
    · have hz' : t.z i ∉ insert y S := by simp [hz,nz]
      have h : ∀ f ∈ P, (∀ a ∈ insert y M, f a = 0) →
          ∀ a ∈ insert (t.z i) (insert y S), f a = 0 := by
        intro f hf h a ha
        have first := test f hf (fun b hb => h b (mem_insert_of_mem hb))
        have second := h y (mem_insert_self _ _)
        rcases mem_insert.mp ha with rfl|ha
        · exact fz f hf (first _ hx) second
        rcases mem_insert.mp ha with rfl|ha
        · exact second
        · exact first _ ha
      have l := hp ⟨(insert (t.z i) (insert y S),insert y M),insert_nonempty _ _,by
        change 2 * (insert y M).card ≤ (insert (t.z i) (insert y S)).card + 1
        rw [card_insert_of_notMem hz',card_insert_of_notMem ny]
        have := card_insert_le y M
        omega,h⟩
      change (insert (t.z i) (insert y S)).card ≤ S.card at l
      rw [card_insert_of_notMem hz',card_insert_of_notMem ny] at l
      omega
  obtain ⟨b,hb⟩ := ne
  have all : ∀ c, c ∈ S := fun c => (hc (· ∈ S) grow b c).mp hb
  let q := fun c => LinearMap.proj (R := K) (φ := fun _ : A => K) c
  have ht := test_rank q M P ⊥ (fun f hf h => by
    rw [Submodule.mem_bot]
    exact funext fun c => test f hf h c (all c))
  rw [finrank_bot,add_zero] at ht
  change 2 * M.card ≤ S.card + 1 at le
  have := card_le_univ S
  omega

variable [Fintype E]

theorem inactive_bound [Nonempty E] (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic)
    (big : 1 < finrank (FieldOf E k) (t.generic k).ker)
    (none : ∀ i j, ¬Pair (t.generic k) t.plane i j) : False := by
  let K := FieldOf E k
  let B := t.generic k
  let L := fun i => B.orthogonal (t.plane i).ker
  let M := ⨆ i, L i
  let P := B.orthogonal M
  have h := t.regular hc hu big
  have le : M ≤ P := by
    apply iSup_le
    intro i x hx
    have ex : M ≤ B.orthogonal (Submodule.span K {x}) := by
      apply iSup_le
      intro j y hy
      have q : L i ≤ B.ker ⊔ (t.plane j).ker := not_not.mp (none i j)
      rw [← polar_twice h.alt] at q
      apply BilinForm.mem_orthogonal_iff.mpr
      intro z hz
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      have e : B x y = 0 := h.alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp (q hx) y hy)
      rw [map_smul,LinearMap.smul_apply,e,smul_zero]
    exact BilinForm.mem_orthogonal_iff.mpr (fun y hy => h.alt.eq_iff.mpr
      (BilinForm.mem_orthogonal_iff.mp (ex hy) _ (Submodule.subset_span (Set.mem_singleton x))))
  have u : B.ker ≤ M := (ker_le h.alt _).trans (le_iSup L (Classical.arbitrary E))
  have iso : ∀ f ∈ P, ∀ i, ∀ g ∈ (B + t.plane i).ker, t.plane i g f = 0 := by
    intro f hf i g hg
    have m : g ∈ M := by
      apply (show L i ≤ M from le_iSup L i)
      unfold L
      rw [(h.polar i).1]
      exact Submodule.mem_sup_right hg
    have a := radical.mp hg f
    change B g f + t.plane i g f = 0 at a
    rwa [BilinForm.mem_orthogonal_iff.mp hf g m,zero_add] at a
  have sep : ∀ i j, ∃ g ∈ (B + t.plane i).ker, g (t.x j) ≠ g (t.y j) := by
    intro i j
    obtain ⟨g,hg,d⟩ := t.separated hc hu big j
    exact ⟨_,((t.shift_generic i).ker g).mp hg,fun eq => d ((shift i).injective eq)⟩
  have bound : 2 * finrank K P ≤ Fintype.card A + 1 := by
    apply t.small_test hc P
    intro f hf i
    obtain ⟨⟨j,hj,hj'⟩,⟨m,hm,hm'⟩⟩ := cy i
    refine ⟨?_,?_,?_⟩
    · intro hx hy
      obtain ⟨g,hg,ne⟩ := sep i i
      have a := iso f hf i g hg
      simpa [plane_apply,hx,hy,sub_ne_zero.mpr ne] using a
    · intro hx hz
      obtain ⟨g,hg,ne⟩ := sep i m
      rw [hm,hm'] at ne
      have a := iso f hf i g hg
      simpa [plane_apply,hx,hz,sub_ne_zero.mpr ne.symm] using a
    · intro hy hz
      obtain ⟨g,hg,ne⟩ := sep i j
      rw [hj,hj'] at ne
      have a := iso f hf i g hg
      rw [plane_apply,hy,hz,sub_zero,← sub_mul] at a
      have n : g (t.x i) - g (t.y i) - (g (t.x i) - g (t.z i)) ≠ 0 := by
        rw [show g (t.x i) - g (t.y i) - (g (t.x i) - g (t.z i)) =
          g (t.z i) - g (t.y i) by ring]
        exact sub_ne_zero.mpr ne.symm
      exact (mul_eq_zero.mp a).resolve_left n
  have eq := BilinForm.finrank_add_finrank_orthogonal' (B := B) M
  rw [finrank_pi,inf_eq_right.mpr u] at eq
  have mt : finrank K M ≤ finrank K P := Submodule.finrank_mono le
  change finrank K M + finrank K P = Fintype.card A + finrank K B.ker at eq
  change 1 < finrank K B.ker at big
  omega

end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E k : Type} [Fintype A] [Fintype E] [Field k]
  {t : Tri A E} {σ : E ≃ E} {τ : A ≃ A}

def families (k : Type) [Field k] (t : Tri A E) : Finset (Set E) :=
  univ.image (part (t.generic k) t.plane)

omit [Fintype A] in
theorem part_mem (t : Tri A E) (i : E) :
    part (t.generic k) t.plane i ∈ t.families k := mem_image_of_mem _ (mem_univ i)

omit [Fintype A] in
theorem Auto.move (h : t.Auto σ τ) (i : E) :
    σ '' part (t.generic k) t.plane i = part (t.generic k) t.plane (σ i) := by
  ext j
  obtain ⟨x,rfl⟩ := σ.surjective j
  simp only [Set.mem_image,EmbeddingLike.apply_eq_iff_eq,exists_eq_right]
  exact h.generic.part _ _

theorem degree_le (hu : t.Uniform) (a b : A) :
    ((t.families k).filter (fun S => a ∈ t.support S)).card ≤
    ((t.families k).filter (fun S => b ∈ t.support S)).card := by
  obtain ⟨i,rfl⟩ := hu.1 a
  obtain ⟨j,rfl⟩ := hu.1 b
  obtain ⟨σ,τ,h,rfl⟩ := hu.2 i j
  refine card_le_card_of_injOn (fun S => σ '' S) ?_ (Set.image_injective.mpr σ.injective).injOn
  intro S hs
  obtain ⟨f,s⟩ := mem_filter.mp hs
  obtain ⟨a,_,rfl⟩ := mem_image.mp f
  apply mem_filter.mpr
  dsimp only
  rw [h.move]
  refine ⟨t.part_mem _,?_⟩
  obtain ⟨r,hr,hx⟩ := (t.mem_support).mp s
  rw [h.1]
  exact (t.mem_support).mpr ⟨σ r,(h.generic.part _ _).mp hr,(h.cells _ _).mp hx⟩

theorem overlap (hc : t.Connected)
    (big : 2 < finrank (FieldOf E k) (t.generic k).ker)
    (hr : Regular (t.generic k) t.plane) (i : E) :
    ∃ a : A, 2 ≤ ((t.families k).filter (fun S => a ∈ t.support S)).card := by
  let C := part (t.generic k) t.plane i
  have sm : ∃ j, j ∉ C := by
    by_contra hn
    push Not at hn
    have e : C = Set.univ := Set.eq_univ_of_forall hn
    have low : finrank (FieldOf E k) ↥(core t.plane C ⊓ (t.generic k).ker) ≤ 1 := by
      let F := (core t.plane C ⊓ (t.generic k).ker)
      let q := fun a => LinearMap.proj (R := FieldOf E k) (φ := fun _ : A => FieldOf E k) a
      have test : ∀ f ∈ F, (∀ a ∈ ({t.x i} : Finset A), q a f = 0) →
          f ∈ (⊥ : Submodule (FieldOf E k) (A → FieldOf E k)) := by
        intro f hf hx
        have hxy : ∀ j, f (t.x j) = f (t.y j) :=
          fun j => ((t.inker _ _).mp ((mem_core.mp hf.1) j (hn _))).1
        rw [Submodule.mem_bot]
        exact funext fun a => (hc.const t f hxy a (t.x i)).trans (hx _ (mem_singleton_self _))
      simpa using test_rank q _ F _ test
    exact (not_le_of_gt big) ((hr.dim_direction i).trans (Nat.add_le_add_right low 1))
  by_contra h
  push Not at h
  have same : ∀ a ∈ t.support C, ∀ j, a ∈ t.cells j → j ∈ C := by
    intro a ha j hj
    by_contra hn
    let D := part (t.generic k) t.plane j
    have ne : C ≠ D := fun he => hn (he.symm ▸ self_part j)
    have sub : ({C,D} : Finset (Set E)) ⊆ (t.families k).filter (fun S => a ∈ t.support S) := by
      intro S hS
      rcases mem_insert.mp hS with rfl|hs
      · exact mem_filter.mpr ⟨t.part_mem i,ha⟩
      · rw [mem_singleton.mp hs]
        exact mem_filter.mpr ⟨t.part_mem j,(t.mem_support).mpr ⟨j,self_part _,hj⟩⟩
    have le := card_le_card sub
    rw [card_pair ne] at le
    exact (not_le_of_gt (h a)) le
  have eq : ∀ j, t.x j ∈ t.support C ↔ t.y j ∈ t.support C := by
    intro j
    have hx : t.x j ∈ t.cells j := by simp
    have hy : t.y j ∈ t.cells j := by simp
    exact ⟨fun h => (t.mem_support).mpr ⟨j,same _ h _ hx,hy⟩,
      fun h => (t.mem_support).mpr ⟨j,same _ h _ hy,hx⟩⟩
  obtain ⟨j,hj⟩ := sm
  have hi : t.x i ∈ t.support C := (t.mem_support).mpr ⟨i,self_part _,by simp⟩
  exact hj (same (t.x j) ((hc (· ∈ t.support C) eq _ _).mp hi) j (by simp))

/-- The generic alternating form of a connected flag-transitive triple
system has nullity at most two, counting constant functions. -/
theorem rank [Nonempty E] (t : Tri A E) (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic) :
    finrank (FieldOf E k) (t.generic k).ker ≤ 2 := by
  by_contra hn
  have big := lt_of_not_ge hn
  have big' : 1 < finrank (FieldOf E k) (t.generic k).ker := by omega
  have h := t.regular hc hu big'
  obtain ⟨i,j,p⟩ : ∃ i j, Pair (t.generic k) t.plane i j := by
    by_contra! h'
    exact t.inactive_bound hc hu cy big' h'
  obtain ⟨a,ha⟩ := overlap hc big h i
  let L := fun S => (t.generic k).orthogonal (core t.plane S)
  refine incompatible (finrank_pi _ (ι := A)) h.alt (by omega) (t.families k) ⟨_,t.part_mem i⟩
    L (fun _ _ => ker_le h.alt _) ?_ (observe (t.generic k)) (observe_ker h.alt) t.support _
    ha (fun b => le_antisymm (degree_le hu b a) (degree_le hu a b))
    (fun S _ => t.outside S) ?_
  · intro S hS D hD ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hS
    obtain ⟨v,_,rfl⟩ := mem_image.mp hD
    unfold L
    rw [polar_twice h.alt]
    exact h.disjoint ne.symm
  · intro S hS
    obtain ⟨u,_,rfl⟩ := mem_image.mp hS
    obtain ⟨σ,τ,move,rfl⟩ := hu.2 i u
    exact t.lower h ((move.generic.pair _ _).mp p)


end
end Gillibert.Clique.Polar.Tri
end

section
/- Trace pivoting for sums of rank-two alternating forms in characteristic zero. -/
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  {B Q : BilinForm K V}

theorem generalized_inverse {W : Type} [AddCommGroup W] [Module K W] (B : V →ₗ[K] W) :
    ∃ J : W →ₗ[K] V, ∀ x, B (J (B x)) = B x := by
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨f,hf⟩ := B.range.subtype.exists_leftInverse_of_injective B.range.ker_subtype
  refine ⟨g.comp f,?_⟩
  intro x
  have eq : f (B x) = B.rangeRestrict x := LinearMap.congr_fun hf (B.rangeRestrict x)
  rw [LinearMap.comp_apply,eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (B.rangeRestrict x))

variable [FiniteDimensional K V]

theorem range_alt (h : B.IsAlt) : B.range = B.ker.dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (fun x hx => h.eq_iff.mpr (radical.mp hx v))
  · have := B.finrank_range_add_finrank_ker
    have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq B.ker
    exact le_of_eq (Nat.add_left_cancel (eq.trans (by rw [add_comm]; exact this.symm)))

theorem two_dimensions (alt : B.IsAlt) (M N : Submodule K V)
    (orth : M ≤ B.orthogonal N) (ne : ¬ M ≤ B.orthogonal M) :
    finrank K ↥(M ⊓ N) + 2 ≤ finrank K M := by
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp ne
  have l : M ⊓ N < M ⊓ B.orthogonal (Submodule.span K {x}) := by
    refine lt_of_le_not_ge (inf_le_inf_left M ?_) ?_
    · intro v hv
      apply BilinForm.mem_orthogonal_iff.mpr
      intro y hy
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,LinearMap.smul_apply,alt.eq_iff.mpr
        (BilinForm.mem_orthogonal_iff.mp (orth hx) v hv),smul_zero]
    · intro rev
      have hh : x ∈ B.orthogonal (Submodule.span K {x}) := by
        apply BilinForm.mem_orthogonal_iff.mpr
        intro y hy
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul,LinearMap.smul_apply,alt x,smul_zero]
      have hN := (rev ⟨hx,hh⟩).2
      exact nx (BilinForm.mem_orthogonal_iff.mpr (fun z hz => alt.eq_iff.mpr
        (BilinForm.mem_orthogonal_iff.mp (orth hz) x hN)))
  have r : M ⊓ B.orthogonal (Submodule.span K {x}) < M := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro rev
    exact nx (BilinForm.mem_orthogonal_iff.mpr (fun z hz => alt.eq_iff.mpr
      (BilinForm.mem_orthogonal_iff.mp (rev hz).2 x (Submodule.subset_span (Set.mem_singleton x)))))
  have := Submodule.finrank_lt_finrank_of_lt l
  have := Submodule.finrank_lt_finrank_of_lt r
  omega

theorem pivot_bound (alt : B.IsAlt) (aq : Q.IsAlt)
    (rank : finrank K Q.ker + 2 = finrank K V)
    (J : Dual K V →ₗ[K] V) (hj : ∀ x, B (J (B x)) = B x)
    (nz : trace K V (J.comp Q) ≠ 0) :
    finrank K ↥(B.orthogonal Q.ker ⊓ Q.ker) ≤ finrank K B.ker := by
  have eq := BilinForm.finrank_add_finrank_orthogonal' (B := B) Q.ker
  by_cases sub : B.ker ≤ Q.ker
  · have ne : ¬ B.orthogonal Q.ker ≤ B.orthogonal (B.orthogonal Q.ker) := by
      rw [polar_twice alt,sup_eq_right.mpr sub]
      intro h
      have nil : IsNilpotent (J.comp Q) := by
        refine ⟨2,?_⟩
        rw [pow_two]
        apply LinearMap.ext
        intro x
        have hi : Q x ∈ B.range := by
          rw [range_alt alt]
          exact (Submodule.mem_dualAnnihilator _).mpr (fun z hz =>
            aq.eq_iff.mpr (radical.mp (sub hz) x))
        obtain ⟨y,hy⟩ := hi
        have ha : J (Q x) ∈ B.orthogonal Q.ker := by
          apply BilinForm.mem_orthogonal_iff.mpr
          intro z hz
          apply alt.eq_iff.mpr
          rw [← hy,hj,hy]
          exact aq.eq_iff.mpr (radical.mp hz x)
        change J (Q (J (Q x))) = 0
        rw [mem_ker.mp (h ha),map_zero]
      exact nz (isNilpotent_trace_of_isNilpotent nil).eq_zero
    have b := two_dimensions alt _ _ (le_refl (B.orthogonal Q.ker)) ne
    rw [inf_eq_right.mpr sub] at eq
    omega
  · have l : Q.ker ⊓ B.ker < B.ker :=
      lt_of_le_not_ge inf_le_right (fun k => sub (k.trans inf_le_left))
    have r : B.orthogonal Q.ker ⊓ Q.ker < B.orthogonal Q.ker :=
      lt_of_le_not_ge inf_le_left (fun k => sub ((ker_le alt _).trans (k.trans inf_le_right)))
    have := Submodule.finrank_lt_finrank_of_lt l
    have := Submodule.finrank_lt_finrank_of_lt r
    omega

theorem pivot [CharZero K] [Fintype E] (alt : B.IsAlt) (ne : B ≠ 0)
    (q : E → BilinForm K V) (aq : ∀ i, (q i).IsAlt)
    (rank : ∀ i, q i ≠ 0 → finrank K (q i).ker + 2 = finrank K V)
    (r : E → K) (sum : B = ∑ i, r i • q i) :
    ∃ i, q i ≠ 0 ∧ finrank K ↥(B.orthogonal (q i).ker ⊓ (q i).ker) ≤ finrank K B.ker := by
  obtain ⟨J,hj⟩ := generalized_inverse B
  have idm : IsIdempotentElem (J.comp B) := by
    apply LinearMap.ext
    intro x
    exact congrArg J (hj x)
  have nz : trace K V (J.comp B) ≠ 0 := by
    intro h
    have e := (LinearMap.IsIdempotentElem.trace_eq_zero_iff idm).mp h
    apply ne
    apply LinearMap.ext
    intro x
    have hx : J (B x) = 0 := LinearMap.congr_fun e x
    simpa [hx] using (hj x).symm
  have eq : J.comp B = ∑ i, r i • J.comp (q i) := by
    apply LinearMap.ext
    intro x
    rw [sum]
    simp [LinearMap.sum_apply]
  rw [eq,map_sum] at nz
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero nz
  have h : trace K V (J.comp (q i)) ≠ 0 := fun h => hi (by rw [map_smul,h,smul_zero])
  have n : q i ≠ 0 := fun he => h (by rw [he]; simp)
  exact ⟨i,n,pivot_bound alt (aq i) (rank i n) J hj h⟩


end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  {B Q : BilinForm K V}

theorem lift_polar (B : BilinForm K V) (D : Submodule K V) (L : Submodule K D) :
    (((B.restrict D).orthogonal L ⊓ L : Submodule K D).map D.subtype) =
      B.orthogonal (L.map D.subtype) ⊓ L.map D.subtype := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hL⟩,rfl⟩
    refine ⟨BilinForm.mem_orthogonal_iff.mpr ?_,⟨y,hL,rfl⟩⟩
    rintro z ⟨a,ha,rfl⟩
    exact BilinForm.mem_orthogonal_iff.mp hy a ha
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨BilinForm.mem_orthogonal_iff.mpr (fun z hz =>
      BilinForm.mem_orthogonal_iff.mp hx _ ⟨z,hz,rfl⟩),hy⟩,rfl⟩

theorem lift_ker (alt : B.IsAlt) (D : Submodule K V) :
    (B.restrict D).ker.map D.subtype = B.orthogonal D ⊓ D := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨BilinForm.mem_orthogonal_iff.mpr (fun y hy => alt.eq_iff.mpr
      (radical.mp hv ⟨y,hy⟩)),v.property⟩
  · rintro ⟨hx,hD⟩
    exact ⟨⟨x,hD⟩,radical.mpr (fun y =>
      alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp hx y.val y.property)),rfl⟩

variable [FiniteDimensional K V]

theorem rank_alt (alt : B.IsAlt) (ne : B ≠ 0) :
    finrank K B.ker + 2 ≤ finrank K V := by
  have n : ¬ (⊤ : Submodule K V) ≤ B.orthogonal ⊤ := by
    intro h
    apply ne
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact BilinForm.mem_orthogonal_iff.mp (h (Submodule.mem_top : w ∈ (⊤ : Submodule K V)))
      v Submodule.mem_top
  have l := two_dimensions alt ⊤ B.ker (fun v _ => BilinForm.mem_orthogonal_iff.mpr
    (fun z hz => radical.mp hz v)) n
  rw [top_inf_eq,finrank_top] at l
  exact l

theorem rank_cut (alt : Q.IsAlt) (dim : finrank K Q.ker + 2 = finrank K V)
    (D : Submodule K V) (ne : Q.restrict D ≠ 0) :
    finrank K (Q.restrict D).ker + 2 = finrank K D ∧
      (Q.restrict D).ker.map D.subtype = D ⊓ Q.ker := by
  have le : D ⊓ Q.ker ≤ (Q.restrict D).ker.map D.subtype := by
    rintro v ⟨hv,hq⟩
    exact ⟨⟨v,hv⟩,radical.mpr (fun y => radical.mp hq y.val),rfl⟩
  have top := (D ⊔ Q.ker : Submodule K V).finrank_le
  have sup := Submodule.finrank_sup_add_finrank_inf_eq D Q.ker
  have hi := rank_alt (B := Q.restrict D) (fun v => alt v.val) ne
  have low := Submodule.finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at low
  exact ⟨by omega,(Submodule.eq_of_le_of_finrank_le le (by
    rw [Submodule.finrank_map_subtype_eq]
    omega)).symm⟩

theorem restrict_pivot [CharZero K] [Fintype E] (alt : B.IsAlt)
    (q : E → BilinForm K V) (aq : ∀ i, (q i).IsAlt)
    (dim : ∀ i, finrank K (q i).ker + 2 = finrank K V)
    (r : E → K) (sum : B = ∑ i, r i • q i) (D : Submodule K V)
    (lt : finrank K ↥(B.orthogonal D ⊓ D) < finrank K D) :
    ∃ i, (q i).restrict D ≠ 0 ∧ finrank K ↥(D ⊓ (q i).ker) + 2 = finrank K D ∧
      finrank K ↥(B.orthogonal (D ⊓ (q i).ker) ⊓ (D ⊓ (q i).ker)) ≤
        finrank K ↥(B.orthogonal D ⊓ D) := by
  have nr : B.restrict D ≠ 0 := by
    intro h
    rw [← lift_ker alt D,h,LinearMap.ker_zero,Submodule.finrank_map_subtype_eq,finrank_top] at lt
    omega
  have eq : B.restrict D = ∑ i, r i • (q i).restrict D := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [sum,LinearMap.sum_apply,LinearMap.sum_apply]
    change (∑ i, r i • q i) x.val y.val = ∑ i, r i • q i x.val y.val
    simp [LinearMap.sum_apply]
  obtain ⟨i,hi,hb⟩ := pivot (B := B.restrict D) (fun x => alt x.val) nr
    (fun i => (q i).restrict D) (fun i x => aq i x.val)
    (fun i hn => (rank_cut (aq i) (dim i) D hn).1) r eq
  obtain ⟨rk,kr⟩ := rank_cut (aq i) (dim i) D hi
  refine ⟨i,hi,?_,?_⟩
  · rw [← kr,Submodule.finrank_map_subtype_eq,rk]
  · rw [← kr,← lift_polar,← lift_ker alt D,Submodule.finrank_map_subtype_eq,
      Submodule.finrank_map_subtype_eq]
    exact hb

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K : Type} [Field K] (t : Tri A E)

/-- Repeatedly merge triples meeting three different current components. -/
inductive Loose : Submodule K (A → K) → Prop
  | done {D : Submodule K (A → K)} (small : finrank K D ≤ 2) : Loose D
  | step {D : Submodule K (A → K)} (i : E) (sep : ∀ a ∈ t.cells i, ∀ b ∈ t.cells i,
        a ≠ b → ∃ f ∈ D, f a ≠ f b)
      (rest : Loose (D ⊓ (t.plane i).ker)) : Loose D

theorem separate (D : Submodule K (A → K)) (i : E) (h : (t.plane i).restrict D ≠ 0) :
    ∀ a ∈ t.cells i, ∀ b ∈ t.cells i, a ≠ b → ∃ f ∈ D, f a ≠ f b := by
  intro a ha b hb ne
  by_contra hn
  push Not at hn
  apply h
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  change t.plane i f.val g.val = 0
  rw [plane_apply]
  have x := hn f.val f.property
  have y := hn g.val g.property
  rcases (t.mem_cells).mp ha with rfl|rfl|rfl <;>
    rcases (t.mem_cells).mp hb with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | rw [x,y]; ring

variable [Fintype A] [Fintype E] [CharZero K]

theorem reduce (r : E → K) (D : Submodule K (A → K))
    (ok : finrank K ↥((t.weighted r).orthogonal D ⊓ D) ≤ 2) : t.Loose D := by
  suffices ∀ n : ℕ, ∀ L : Submodule K (A → K), finrank K L ≤ n →
      finrank K ↥((t.weighted r).orthogonal L ⊓ L) ≤ 2 → t.Loose L from
    this _ D le_rfl ok
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hn hl
    by_cases small : finrank K L ≤ 2
    · exact .done small
    obtain ⟨i,hi,lt,le⟩ := restrict_pivot (t.weighted_alt r) t.plane t.alt t.codim r rfl L
      (lt_of_le_of_lt hl (lt_of_not_ge small))
    exact .step i (t.separate L i hi) (ih _ (by omega : finrank K ↥(L ⊓ (t.plane i).ker) < n)
      _ le_rfl (le.trans hl))

/-- A connected flag-transitive triple system admits a loose spanning
forest with at most two components. -/
theorem loose_forest [Nonempty E] (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic) :
    t.Loose (⊤ : Submodule (FieldOf E ℚ) (A → FieldOf E ℚ)) := by
  have h := t.rank (k := ℚ) hc hu cy
  apply t.reduce coord
  have eq : (t.generic ℚ).orthogonal ⊤ = (t.generic ℚ).ker := by
    ext x
    rw [BilinForm.mem_orthogonal_iff,radical]
    have a : (t.generic ℚ).IsAlt := weighted_alt _ _
    exact ⟨fun hx y => a.eq_iff.mpr (hx y Submodule.mem_top),fun hx y _ => a.eq_iff.mpr (hx y)⟩
  rw [inf_top_eq]
  exact eq.symm ▸ h


end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique
open Polar Param Module Finset
open scoped Classical
noncomputable section

variable {G A : Type}

/-- The six ports of an alternating a,b-cycle are three a-pairs. The
quotient map t.x identifies the a,c-cycles of the initial state. -/
structure Hex (t : Tri A G) (a b c : G → G) : Prop where
  sa : Swap a
  sb : Swap b
  sc : Swap c
  xa : ∀ z, t.x (a z) = t.x z
  xc : ∀ z, t.x (c z) = t.x z
  y : ∀ z, t.x (a (b z)) = t.y z
  z : ∀ z, t.x (a (b (a (b z)))) = t.z z
  third : ∀ z, a (b (a (b (a (b z))))) = z

namespace Hex
variable {t : Tri A G} {a b c : G → G} (h : Hex t a b c)

def ports (a b : G → G) (i : G) : Finset G := {i, a (b i), a (b (a (b i)))}
def inside (a b : G → G) (i z : G) : Prop := z ∈ ports a b i ∨ a z ∈ ports a b i
def change (a b : G → G) (s : G → Bool) (i z : G) := if inside a b i z then false else s z

theorem anchor (a b : G → G) (i : G) : inside a b i i := .inl (by simp [ports])

include h

theorem cycle {i z : G} (hz : z ∈ ports a b i) : a (b z) ∈ ports a b i := by
  simp only [ports,mem_insert,mem_singleton] at hz ⊢
  rcases hz with rfl|rfl|rfl <;> simp [h.third _]

theorem closedA (i z : G) : inside a b i (a z) ↔ inside a b i z := by
  simp only [inside,h.sa.inv z]
  exact or_comm

theorem closedB (i z : G) : inside a b i (b z) ↔ inside a b i z := by
  have one : ∀ x, inside a b i x → inside a b i (b x) := by
    intro x hx
    rcases hx with hx|hx
    · exact .inr (h.cycle hx)
    · have eq : a (b (a (b (a x)))) = b x := by
        apply h.sb.inv.injective
        apply h.sa.inv.injective
        rw [h.third,h.sb.inv x]
      exact .inl (eq ▸ h.cycle (h.cycle hx))
  exact ⟨fun hz => h.sb.inv z ▸ one _ hz,one _⟩

theorem locks {s : G → Bool} (hs : Locks a b s) (i : G) : Locks a b (change a b s i) := by
  intro z
  simp only [change,h.closedA,h.closedB,(hs z).1,(hs z).2,true_and]

theorem cell {i z : G} (hz : inside a b i z) : t.x z ∈ t.cells i := by
  have aux : ∀ w ∈ ports a b i, t.x w ∈ t.cells i := by
    intro w hw
    simp only [ports,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact (t.mem_cells).mpr (.inl rfl)
    · exact (t.mem_cells).mpr (.inr (.inl (h.y _)))
    · exact (t.mem_cells).mpr (.inr (.inr (h.z _)))
  exact hz.elim (aux z) (fun u => h.xa z ▸ aux _ u)

theorem fibers {i z w : G} (hz : inside a b i z) (hw : inside a b i w)
    (eq : t.x w = t.x z) : w = z ∨ w = a z := by
  have inj : ∀ u ∈ ports a b i, ∀ v ∈ ports a b i, t.x u = t.x v → u = v := by
    intro u hu v hv e
    simp only [ports,mem_insert,mem_singleton] at hu hv
    have := h.y i
    have := h.z i
    have := t.xy i
    have := t.xz i
    have := t.yz i
    grind
  rcases hz with hz|hz <;> rcases hw with hw|hw
  · exact .inl (inj _ hw _ hz eq)
  · have e := inj _ hw _ hz ((h.xa _).trans eq)
    exact .inr ((h.sa.inv _).symm.trans (congrArg a e))
  · exact .inr (inj _ hw _ hz (eq.trans (h.xa _).symm))
  · exact .inl (h.sa.inv.injective (inj _ hw _ hz ((h.xa _).trans (eq.trans (h.xa _).symm))))

theorem different (z : G) : t.x z ≠ t.x (b z) := by
  rw [← h.xa (b z),h.y z]
  exact t.xy z

omit h in
theorem parity [Fintype G] {m : G → G} (hc : Swap c) (hm : Swap m)
    (x : G) (w : G → Bit) (wc : ∀ z, w (c z) = w z)
    (wm : ∀ z, z ≠ x → z ≠ m x → w (m z) = w z) : w (m x) = w x := by
  let d := fun z => if z = m x ∨ z = x then 0 else w z
  have hd : ∀ z, d (m z) = d z := by
    intro z
    have h1 : m z = x ↔ z = m x := ⟨fun e => (hm.inv _).symm.trans (congrArg m e),
      fun e => e.symm ▸ hm.inv x⟩
    by_cases h : z = m x ∨ z = x
    · simp only [d,hm.inv.injective.eq_iff,h1,if_pos h,if_pos h.symm]
    · obtain ⟨a,b⟩ := not_or.mp h
      simp [d,hm.inv.injective.eq_iff,h1,a,b,wm z b a]
  have sum : ∑ z ∈ ({m x,x} : Finset G), (w z + d z) = 0 := by
    calc
      _ = ∑ z, (w z + d z) := by
        apply sum_subset (subset_univ _)
        intro z _ hz
        have hn : ¬(z = m x ∨ z = x) := by simpa using hz
        simp [d,hn,bit_add]
      _ = 0 := by rw [sum_add_distrib,sum_swap hc wc,sum_swap hm hd,zero_add]
  simp [d,hm.ne x] at sum
  exact add_right_cancel (sum.trans (bit_add _).symm)

end Hex
end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Lamp
open scoped Classical
noncomputable section

variable {G : Type} [Group G]
  {a b c : G} {D N H : Subgroup G} {l r : G → G}

structure Track (a b : G) (H : Subgroup G) (l : G → G) : Prop where
  swap : Swap l
  pick : ∀x, l x = b*x ∨ (l x = a*x ∧ key a x ∈ H)

def same (D H : Subgroup G) (x y : G) : Prop := ∃p ∈ D, ∃u ∈ H, y = p*x*u

theorem same_refl (D H : Subgroup G) (x : G) : same D H x x :=
  ⟨1,D.one_mem,1,H.one_mem,by simp⟩

theorem Track.keep (t : Track a b H l) (hb : b ∈ D) (x y : G) :
    same D H x (l y) ↔ same D H x y := by
  have step : ∀z, same D H x z → same D H x (l z) := by
    rintro z ⟨p,hp,u,hu,rfl⟩
    rcases t.pick (p*x*u) with e|⟨e,hm⟩
    · exact ⟨_,D.mul_mem hb hp,u,hu,by rw [e];simp only [mul_assoc]⟩
    exact ⟨p,hp,_,H.mul_mem hu hm,by rw [e,key_step a, mul_assoc (p*x)]⟩
  exact ⟨fun h => by simpa only [t.swap.inv y] using step _ h,step _⟩

theorem Track.old (t : Track a b H l) {x : G} (hx : key a x ∉ H) : l x = b*x :=
  (t.pick x).resolve_right (fun k => hx k.2)

theorem Track.extend {J : Subgroup G} (t : Track a b H l) (le : H ≤ J) :
    Track a b J l :=
  ⟨t.swap,fun x => (t.pick x).imp_right (fun h => ⟨h.1,le h.2⟩)⟩

def replace (a : G) (l : G → G) (U : Set G) (x : G) := if x ∈ U then a*x else l x

theorem Track.updated {J : Subgroup G} (t : Track a b H l) (le : H ≤ J)
    (sa : Swap (Surface.step a)) (U : Set G) (closed : ∀x ∈ U, a*x ∈ U)
    (lb : ∀x ∈ U, b*x ∈ U) (out : ∀x ∈ U, key a x ∉ H) (ins : ∀x ∈ U, key a x ∈ J) :
    Track a b J (replace a l U) := by
  constructor
  · constructor
    · intro x
      by_cases hx : x ∈ U
      · simp only [Lamp.replace,if_pos hx,if_pos (closed _ hx)]
        exact sa.inv x
      have ex : l x ∉ U := by
        intro h
        have k := lb _ h
        rw [← t.old (out _ h),t.swap.inv] at k
        exact hx k
      simp only [Lamp.replace,if_neg hx,if_neg ex,t.swap.inv x]
    · intro x
      by_cases hx : x ∈ U
      · simp only [Lamp.replace,if_pos hx]
        exact sa.ne x
      simp only [Lamp.replace,if_neg hx]
      exact t.swap.ne x
  · intro x
    by_cases hx : x ∈ U
    · exact .inr ⟨if_pos hx,ins x hx⟩
    simp only [Lamp.replace,if_neg hx]
    exact (t.extend le).pick x

variable [Fintype G]

theorem Track.recover (tl : Track a b H l) (tr : Track a c H r)
    (hb : b ∈ D) (hc : c ∈ D) (U : Set G)
    (single : ∀x ∈ U, ∀y ∈ U, same D H x y → y = x ∨ y = l x)
    {f : G → Bit} (hf : f ∈ Obs (replace a l U) r) : f ∈ Obs l r := by
  obtain ⟨hn,hr⟩ := mem_obs.mp hf
  refine mem_obs.mpr ⟨?_,hr⟩
  intro x
  by_cases hx : x ∈ U
  · let g := fun y => if same D H x y then f y else 0
    have gr : ∀y, g (r y) = g y := by
      intro y
      simp only [g,tr.keep hc,hr]
    have gl (y : G) (e : y ≠ x) (t : y ≠ l x) : g (l y) = g y := by
      by_cases s : same D H x y
      · have out : y ∉ U := fun h => (single _ hx _ h s).elim e t
        have eq : f (l y) = f y := by simpa [replace,out] using hn y
        simp only [g,tl.keep hb,if_pos s,eq]
      simp only [g,tl.keep hb,if_neg s]
    have k := Hex.parity tr.swap tl.swap x g gr gl
    simpa only [g,tl.keep hb,if_pos (same_refl _ _ _)] using k
  simpa [replace,hx] using hn x

structure Routing (a b c : G) (D H : Subgroup G) (l r : G → G) : Prop where
  first : Track a b H l
  second : Track a c H r
  ne : ∀x, l x ≠ r x
  know : ∀ f ∈ Obs l r, (∀d ∈ D, ∀x, f (d*x) = f x) ∧ (∀u ∈ H, ∀x, f (x*u) = f x)

theorem Routing.symm (p : Routing a b c D H l r) : Routing a c b D H r l :=
  ⟨p.second,p.first,fun x => (p.ne x).symm,fun f hf =>
    p.know f (mem_obs.mpr (mem_obs.mp hf).symm)⟩

def rightFix (f : G → Bit) : Subgroup G where
  carrier := {u | ∀x, f (x*u) = f x}
  one_mem' := fun x => by rw [mul_one]
  mul_mem' := by
    intro u v hu hv x
    rw [← mul_assoc,hv _,hu _]
  inv_mem' := by
    intro u hu x
    simpa using (hu (x*u⁻¹)).symm

end
end Gillibert.Clique.Lamp
end

section
namespace Gillibert.Clique.Lamp
open Gillibert.Core
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G]
  {a b c : G} {D N H L : Subgroup G}

namespace Ground
variable (h : Ground a b c D N)
include h

theorem span_cases (hL : L ≤ N) {x z : G} (hx : x ∈ N)
    (hz : z ∈ L ⊔ Subgroup.zpowers x) : z ∈ L ∨ ∃w ∈ L, z = x*w := by
  let U := {t | t ∈ L ∨ ∃w ∈ L, t = x*w}
  have sub : (↑(L ⊔ Subgroup.zpowers x) : Set G) ⊆ U := by
    refine cover_of_closed (.inl L.one_mem) ?_ ?_
    · rintro y hy u (hu|⟨w,hw,rfl⟩)
      · exact .inl (L.mul_mem hy hu)
      exact .inr ⟨y*w,L.mul_mem hy hw,by rw [← mul_assoc,h.comm (hL hy) hx,mul_assoc]⟩
    · rintro u (hu|⟨w,hw,rfl⟩)
      · exact .inr ⟨u,hu,rfl⟩
      exact .inl (by rw [← mul_assoc,h.two x hx,one_mul]; exact hw)
  exact sub hz

theorem complement (_hH : H ≤ N) (hL : L ≤ N) (disj : Disjoint H L) :
    ∃R : Subgroup G, L ≤ R ∧ R ≤ N ∧ Disjoint H R ∧
      ∀x ∈ N, ∃y ∈ H, ∃z ∈ R, x = y*z := by
  let P (R : Subgroup G) := R ≤ N ∧ Disjoint H R
  obtain ⟨R,le,⟨rN,ds⟩,max⟩ := Finite.exists_le_maximal (p := P) (show P L from ⟨hL,disj⟩)
  refine ⟨R,le,rN,ds,?_⟩
  intro x hx
  by_contra no
  have keep : P (R ⊔ Subgroup.zpowers x) := by
    refine ⟨sup_le rN (Subgroup.zpowers_le.mpr hx),disjoint_iff.mpr ?_⟩
    apply eq_bot_iff.mpr
    intro w hw
    rcases h.span_cases rN hx hw.2 with m|⟨z,hz,e⟩
    · exact ds.le_bot (show w ∈ H ⊓ R from ⟨hw.1,m⟩)
    exact (no ⟨w,hw.1,z⁻¹,R.inv_mem hz,by rw [e,mul_inv_cancel_right]⟩).elim
  have xr : x ∈ R := max keep le_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  exact no ⟨1,H.one_mem,x,xr,(one_mul x).symm⟩

theorem two_complement (hH : H ≤ N) {v w : G} (hv : v ∈ N) (hw : w ∈ N)
    (nv : v ∉ H) (nw : w ∉ H) (nvw : v*w ∉ H) :
    ∃R : Subgroup G, v ∈ R ∧ w ∈ R ∧ R ≤ N ∧ Disjoint H R ∧
      ∀x ∈ N, ∃y ∈ H, ∃z ∈ R, x = y*z := by
  let L := Subgroup.zpowers v ⊔ Subgroup.zpowers w
  have le : L ≤ N := sup_le (Subgroup.zpowers_le.mpr hv) (Subgroup.zpowers_le.mpr hw)
  have ds : Disjoint H L := by
    apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    intro x hx
    have mem : ∀u ∈ Subgroup.zpowers v, u = 1 ∨ u = v := by
      intro u hu
      rcases h.span_cases (L := ⊥) bot_le hv (Subgroup.mem_sup_right hu) with e|⟨z,hz,e⟩
      · exact .inl (Subgroup.mem_bot.mp e)
      exact .inr (by rw [e,Subgroup.mem_bot.mp hz,mul_one])
    rcases h.span_cases (Subgroup.zpowers_le.mpr hv) hw hx.2 with e|⟨z,hz,e⟩
    · rcases mem x e with he|he
      · exact Subgroup.mem_bot.mpr he
      exact (nv (he ▸ hx.1)).elim
    · have h' : w*z ∈ H := e ▸ hx.1
      rcases mem z hz with rfl|rfl
      · exact (nw (by simpa using h')).elim
      exact (nvw (by rwa [h.comm hw hv] at h')).elim
  obtain ⟨R,rL,hR,dis,cov⟩ := h.complement hH le ds
  exact ⟨R,rL (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)),
    rL (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)),hR,dis,cov⟩

theorem one_complement (hH : H ≤ N) {v : G} (hv : v ∈ N) (nv : v ∉ H) :
    ∃R : Subgroup G, H ≤ R ∧ R ≤ N ∧ v ∉ R ∧ ∀x ∈ N, x ∈ R ∨ v*x ∈ R := by
  have mem : ∀u ∈ Subgroup.zpowers v, u = 1 ∨ u = v := by
    intro u hu
    rcases h.span_cases (L := ⊥) bot_le hv (Subgroup.mem_sup_right hu) with e|⟨z,hz,e⟩
    · exact .inl (Subgroup.mem_bot.mp e)
    exact .inr (by rw [e,Subgroup.mem_bot.mp hz,mul_one])
  have ds : Disjoint (Subgroup.zpowers v) H := by
    apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    intro x hx
    rcases mem _ hx.1 with e|e
    · exact Subgroup.mem_bot.mpr e
    exact (nv (e ▸ hx.2)).elim
  obtain ⟨R,le,rN,dis,cov⟩ := h.complement (Subgroup.zpowers_le.mpr hv) hH ds
  have out : v ∉ R := by
    intro vr
    have e : v = 1 := Subgroup.mem_bot.mp (dis.le_bot
      (show v ∈ Subgroup.zpowers v ⊓ R from ⟨Subgroup.mem_zpowers _,vr⟩))
    exact nv (e.symm ▸ H.one_mem)
  refine ⟨R,le,rN,out,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := cov x hx
  rcases mem _ hy with rfl|rfl
  · exact .inl (by simpa using hz)
  exact .inr (by rw [← mul_assoc,h.two _ hv,one_mul]; exact hz)

end Ground
end
end Gillibert.Clique.Lamp
end

section
namespace Gillibert.Clique.Lamp
open scoped Classical
noncomputable section

variable {G : Type} [Group G]
  {a b c d : G} {D N H R : Subgroup G} {l r : G → G}

def gap (b d : G) (R : Subgroup G) : Set G :=
  {x | ∃u ∈ R, x = d*u ∨ x = (b*d)*u}

theorem gap_closed_b (hb : b*b = 1) (d : G) (R : Subgroup G) :
    ∀ x ∈ gap b d R, b*x ∈ gap b d R := by
  rintro x ⟨u,hu,rfl|rfl⟩
  · exact ⟨u,hu,Or.inr (mul_assoc _ _ _).symm⟩
  exact ⟨u,hu,Or.inl (by simp only [← mul_assoc,hb,one_mul])⟩

theorem gap_closed_a (v : key a d ∈ R) (w : key a (b*d) ∈ R) :
    ∀ x ∈ gap b d R, a*x ∈ gap b d R := by
  rintro x ⟨u,hu,rfl|rfl⟩
  · exact ⟨_,R.mul_mem v hu,Or.inl (by rw [← mul_assoc,key_step a d,mul_assoc])⟩
  exact ⟨_,R.mul_mem w hu,Or.inr (by rw [← mul_assoc,key_step a (b*d),mul_assoc])⟩

namespace Ground
variable (h : Ground a b c D N)
include h

theorem gap_key (hd : d ∈ D) (rn : R ≤ N) :
    ∀x ∈ gap b d R, key a x = key a d ∨ key a x = key a (b*d) := by
  rintro x ⟨u,hu,rfl|rfl⟩
  · exact .inl (h.dir hd (rn hu))
  exact .inr (h.dir (D.mul_mem h.memB hd) (rn hu))

theorem unique {p q u v : G} (hp : p ∈ D) (hq : q ∈ D) (hu : u ∈ R) (hv : v ∈ R)
    (lo : D ⊓ N ≤ H) (hi : H ≤ N) (rn : R ≤ N) (ds : Disjoint H R)
    (s : same D H (p*u) (q*v)) : v = u := by
  obtain ⟨z,hz,w,hw,e⟩ := s
  have eq : v*u⁻¹ = (q⁻¹*z*p)*w := by
    calc
      _ = q⁻¹*(q*v)*u⁻¹ := by rw [inv_mul_cancel_left]
      _ = q⁻¹*(z*(p*u)*w)*u⁻¹ := by rw [e]
      _ = _ := by
        rw [mul_assoc z,mul_assoc p,h.comm (rn hu) (hi hw)]
        group
  have vn : v*u⁻¹ ∈ N := N.mul_mem (rn hv) (N.inv_mem (rn hu))
  have dn : q⁻¹*z*p ∈ N := by
    rw [eq] at vn
    simpa using N.mul_mem vn (N.inv_mem (hi hw))
  have dd : q⁻¹*z*p ∈ D := D.mul_mem (D.mul_mem (D.inv_mem hq) hz) hp
  have mem : v*u⁻¹ ∈ H := by rw [eq]; exact H.mul_mem (lo ⟨dd,dn⟩) hw
  exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp
    (ds.le_bot (show v*u⁻¹ ∈ H ⊓ R from ⟨mem,R.mul_mem hv (R.inv_mem hu)⟩)))

theorem gap_single (hd : d ∈ D) (hb : b*b = 1) (lo : D ⊓ N ≤ H)
    (hi : H ≤ N) (rn : R ≤ N) (ds : Disjoint H R)
    (tl : Track a b H l) (out : ∀x ∈ gap b d R, key a x ∉ H) :
    ∀x ∈ gap b d R, ∀y ∈ gap b d R, same D H x y → y = x ∨ y = l x := by
  intro x hx y hy k
  rw [tl.old (out _ hx)]
  obtain ⟨u,hu,rfl|rfl⟩ := hx <;> obtain ⟨v,hv,rfl|rfl⟩ := hy
  · rw [h.unique hd hd hu hv lo hi rn ds k]
    exact .inl rfl
  · rw [h.unique hd (D.mul_mem h.memB hd) hu hv lo hi rn ds k]
    exact .inr (mul_assoc _ _ _)
  · rw [h.unique (D.mul_mem h.memB hd) hd hu hv lo hi rn ds k]
    exact .inr (by simp only [← mul_assoc,hb,one_mul])
  · rw [h.unique (D.mul_mem h.memB hd) (D.mul_mem h.memB hd) hu hv lo hi rn ds k]
    exact .inl rfl

variable [Finite G]

theorem right_step (hd : d ∈ D) (hi : H ≤ N) (rn : R ≤ N)
    (cov : ∀ x ∈ N, ∃y ∈ H, ∃z ∈ R, x = y*z)
    (f : G → Bit) (fd : ∀t ∈ D, ∀x, f (t*x) = f x) (fh : ∀u ∈ H, ∀x, f (x*u) = f x)
    (use : ∀z ∈ R, f (a*(d*z)) = f (d*z)) :
    key a d ∈ rightFix f := by
  have hd' := h.key_mem hd
  intro x
  obtain ⟨t,ht,u,hu,rfl⟩ := h.decompose x
  obtain ⟨w,hw,z,hz,rfl⟩ := cov u hu
  have k := use z hz
  rw [← mul_assoc,key_step a d,mul_assoc,fd d hd,fd d hd] at k
  rw [mul_assoc,fd t ht,fd t ht,h.comm (hi hw) (rn hz),
    mul_assoc,h.comm (hi hw) hd',← mul_assoc,fh w hw,fh w hw,h.comm (rn hz) hd',k]

end Ground
end
end Gillibert.Clique.Lamp
end

section
/- Rank-two pivoting in arbitrary characteristic. -/
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem pivot_essential {B Q : BilinForm K V} (alt : B.IsAlt) (aq : Q.IsAlt)
    (rank : finrank K Q.ker + 2 = finrank K V)
    {r : K} (lt : finrank K B.ker < finrank K (B - r • Q).ker) :
    finrank K ↥(B.orthogonal Q.ker ⊓ Q.ker) ≤ finrank K B.ker := by
  have eq := BilinForm.finrank_add_finrank_orthogonal' (B := B) Q.ker
  by_cases sub : B.ker ≤ Q.ker
  · have ne : ¬ B.orthogonal Q.ker ≤ B.orthogonal (B.orthogonal Q.ker) := by
      rw [polar_twice alt,sup_eq_right.mpr sub]
      intro h
      have le : (B - r • Q).ker ≤ B.ker := by
        intro x hx
        have hit (y : V) : B x y = r * Q x y := sub_eq_zero.mp (radical.mp hx y)
        have hq : x ∈ Q.ker := by
          apply h
          apply BilinForm.mem_orthogonal_iff.mpr
          intro y hy
          change B y x = 0
          have ah : Q x y = 0 := aq.eq_iff.mpr (radical.mp hy x)
          apply alt.eq_iff.mpr
          rw [hit,ah,mul_zero]
        exact radical.mpr (fun z => by rw [hit,radical.mp hq z,mul_zero])
      exact lt.not_ge (Submodule.finrank_mono le)
    have b := two_dimensions alt _ _ (le_refl (B.orthogonal Q.ker)) ne
    rw [inf_eq_right.mpr sub] at eq
    omega
  · have l : Q.ker ⊓ B.ker < B.ker :=
      lt_of_le_not_ge inf_le_right (fun k => sub (k.trans inf_le_left))
    have r : B.orthogonal Q.ker ⊓ Q.ker < B.orthogonal Q.ker :=
      lt_of_le_not_ge inf_le_left (fun k => sub ((ker_le alt _).trans (k.trans inf_le_right)))
    have := Submodule.finrank_lt_finrank_of_lt l
    have := Submodule.finrank_lt_finrank_of_lt r
    omega

variable [Fintype E]

def blend (q : E → BilinForm K V) (r : E → K) : BilinForm K V :=
  ∑ i, r i • q i

omit [FiniteDimensional K V] in
theorem blend_apply (q : E → BilinForm K V) (r : E → K) (x y : V) :
    blend q r x y = ∑ i, r i * q i x y := by
  simp [blend,LinearMap.sum_apply]

omit [FiniteDimensional K V] in
theorem blend_alt {q : E → BilinForm K V} (aq : ∀ i, (q i).IsAlt)
    (r : E → K) : (blend q r).IsAlt := by
  intro x
  simp [blend_apply,fun i => aq i x]

theorem minimal_pivot (q : E → BilinForm K V) (aq : ∀ i, (q i).IsAlt)
    (dim : ∀ i, q i ≠ 0 → finrank K (q i).ker + 2 = finrank K V)
    (r : E → K) (hi : finrank K (blend q r).ker < finrank K V) :
    ∃ (r' : E → K) (i : E), q i ≠ 0 ∧
      finrank K ↥((blend q r').orthogonal (q i).ker ⊓ (q i).ker) ≤
        finrank K (blend q r).ker := by
  let I (s : Finset E) := fun i => if i ∈ s then r i else 0
  let P (s : Finset E) := finrank K (blend q (I s)).ker ≤ finrank K (blend q r).ker
  have init : P univ := by
    have e : I univ = r := funext (fun i => if_pos (mem_univ i))
    unfold P
    rw [e]
  obtain ⟨s,_,hs,mini⟩ := Finite.exists_le_minimal (p := P) init
  have ne : s.Nonempty := by
    by_contra e
    have empty := not_nonempty_iff_eq_empty.mp e
    have e : blend q (I s) = 0 := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp [blend_apply,I,empty]
    unfold P at hs
    rw [e,LinearMap.ker_zero,finrank_top] at hs
    exact hi.not_ge hs
  obtain ⟨i,hi'⟩ := ne
  have lt : ¬ P (s.erase i) := fun h =>
    notMem_erase i s (mini (y := s.erase i) h (erase_subset _ _) hi')
  let B := blend q (I s)
  have cut : blend q (I (s.erase i)) = B - r i • q i := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change blend q (I (s.erase i)) x y = blend q (I s) x y - r i * q i x y
    rw [blend_apply,blend_apply,← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => I s j * q j x y) (mem_univ i),
      show I s i = r i by simp [I,hi'],show I (s.erase i) i = 0 by simp [I],
      zero_mul,zero_add,add_sub_cancel_left]
    apply sum_congr rfl
    intro j hj
    simp [I,(mem_erase.mp hj).1]
  unfold P at lt
  rw [cut] at lt
  have strict := lt_of_le_of_lt hs (lt_of_not_ge lt)
  have nz : q i ≠ 0 := by
    intro hz
    have he : blend q (I s) - r i • q i = blend q (I s) := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change blend q (I s) x y - r i * q i x y = _
      rw [hz]
      simp
    rw [he] at strict
    exact strict.false
  exact ⟨I s,i,nz,(pivot_essential (blend_alt aq (I s)) (aq i) (dim i nz) strict).trans hs⟩

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]

def enough (q : E → BilinForm K V) (D : Submodule K V) : Prop :=
  ∃ r : E → K, finrank K ↥((blend q r).orthogonal D ⊓ D) ≤ 1

theorem restrict_blend (q : E → BilinForm K V) (r : E → K) (D : Submodule K V) :
    (blend q r).restrict D = blend (fun i => (q i).restrict D) r := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [blend_apply]
  exact blend_apply q r x.val y.val

theorem enough_step [FiniteDimensional K V] (q : E → BilinForm K V)
    (aq : ∀ i, (q i).IsAlt)
    (dim : ∀ i, q i ≠ 0 → finrank K (q i).ker + 2 = finrank K V)
    (D : Submodule K V) (h : enough q D) (lt : 1 < finrank K D) :
    ∃ i, (q i).restrict D ≠ 0 ∧ finrank K ↥(D ⊓ (q i).ker) + 2 = finrank K D ∧
      enough q (D ⊓ (q i).ker) := by
  obtain ⟨r,h⟩ := h
  rw [← lift_ker (blend_alt aq r) D,Submodule.finrank_map_subtype_eq,restrict_blend] at h
  have act (i : E) (hn : (q i).restrict D ≠ 0) : q i ≠ 0 := by
    intro e
    apply hn
    rw [e]
    rfl
  obtain ⟨s,i,hi,hb⟩ := minimal_pivot (fun i => (q i).restrict D) (fun i x => aq i x.val)
    (fun i hn => (rank_cut (aq i) (dim i (act i hn)) D hn).1) r (h.trans_lt lt)
  obtain ⟨rk,kr⟩ := rank_cut (aq i) (dim i (act i hi)) D hi
  refine ⟨i,hi,?_,s,?_⟩
  · rw [← kr,Submodule.finrank_map_subtype_eq,rk]
  · rw [← kr,← lift_polar,Submodule.finrank_map_subtype_eq,restrict_blend]
    exact hb.trans h

end
end Gillibert.Clique.Polar

namespace Gillibert.Clique.Coord
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K X : Type} [Field K]

def plane (x y : X) : BilinForm K (X → K) :=
  LinearMap.mk₂ K (fun (f g : X → K) => f x * g y - f y * g x)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem plane_apply (x y : X) (f g : X → K) :
    plane x y f g = f x * g y - f y * g x := rfl

theorem plane_alt (x y : X) : (plane (K := K) x y).IsAlt := by
  intro f
  simp [plane_apply,mul_comm]

theorem plane_ker {x y : X} (ne : x ≠ y) (f : X → K) :
    f ∈ (plane x y).ker ↔ f x = 0 ∧ f y = 0 := by
  rw [Polar.radical]
  constructor
  · intro h
    have a := h (fun z => if z = y then 1 else 0)
    have b := h (fun z => if z = x then 1 else 0)
    simp [plane_apply,ne,ne.symm] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩ g
    simp [plane_apply,a,b]

theorem plane_ne {x y : X} (h : plane (K := K) x y ≠ 0) : x ≠ y := by
  intro e
  apply h
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp [plane_apply,e]

theorem plane_rank [Fintype X] (x y : X) (ne : plane (K := K) x y ≠ 0) :
    finrank K (plane (K := K) x y).ker + 2 = finrank K (X → K) := by
  let L : (X → K) →ₗ[K] (K × K) :=
    { toFun := fun f => (f x,f y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ker : L.ker = (plane x y).ker := by
    ext f
    rw [plane_ker (plane_ne ne),mem_ker]
    exact iff_of_eq (Prod.mk.injEq (f x) (f y) 0 0)
  have onto : Function.Surjective L := by
    rintro ⟨u,v⟩
    refine ⟨fun z => if z = x then u else v,?_⟩
    simp [L,(plane_ne ne).symm]
  have e := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_self,ker] at e
  omega

end
end Gillibert.Clique.Coord
end

section
namespace Gillibert.Clique.Coord
open LinearMap Module Finset Param Polar
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {E k X A : Type} [Field k]


/-- A connected graph on coordinates, and a family of functions on the
coordinates preserved by transitive graph symmetries and scalar automorphisms. -/
structure Motion (X A E k : Type) [Field k] where
  key : A → X
  lo : E → A
  hi : E → A
  D : Submodule (FieldOf E k) (X → FieldOf E k)
  sep : ∀f ∈ D, (∀i, f (key i) = 0) → f = 0
  scalar : ∀ξ : FieldOf E k ≃+* FieldOf E k, ∀f ∈ D, (fun x => ξ (f x)) ∈ D
  conn : ∀ P : A → Prop, (∀i, P (lo i) → P (hi i)) → ∀x, P x → ∀y, P y
  trans : ∀ u v, ∃ (ρ : E ≃ E) (σ : X ≃ X),
    σ (key u) = key v ∧
    (∀ i, σ (key (lo i)) = key (lo (ρ i))) ∧
    (∀ i, σ (key (hi i)) = key (hi (ρ i))) ∧
    ∀ f, f ∈ D ↔ (fun x => f (σ x)) ∈ D

namespace Motion
variable [Fintype E] (M : Motion X A E k)

def planes (i : E) : BilinForm (FieldOf E k) (X → (FieldOf E k)) :=
  plane (M.key (M.lo i)) (M.key (M.hi i))

def B := blend M.planes coord
def U := M.B.orthogonal M.D ⊓ M.D

theorem flip {u : X → (FieldOf E k)} (hu : u ∈ M.U) (i : E) (v : X → (FieldOf E k)) (hv : v ∈ M.U) :
    M.planes i v (fun x => shift i (u x)) = 0 := by
  let ξ := shift (k := k) i
  let w := fun x => ξ (u x)
  let z := fun x => ξ.symm (v x)
  have hz : z ∈ M.D := M.scalar _ _ hv.2
  have hw : w ∈ M.D := M.scalar _ _ hu.2
  have h := congrArg ξ (BilinForm.mem_orthogonal_iff.mp hu.1 z hz)
  change ξ (blend M.planes coord z u) = ξ 0 at h
  have step (j : E) : ξ (M.planes j z u) = M.planes j v w := by
    simp [planes,plane_apply,w,z]
  rw [blend_apply,map_sum,map_zero] at h
  simp only [map_mul,step] at h
  have e (j : E) :
      ξ (coord j) * M.planes j v w = coord j * M.planes j v w +
        (if j = i then M.planes j v w else 0) := by
    by_cases hj : j = i
    · simp [ξ,shift_coord,hj,add_mul]
    simp [ξ,shift_coord,hj]
  simp_rw [e] at h
  rw [sum_add_distrib,← blend_apply] at h
  have h0 : blend M.planes coord v w = 0 :=
    (blend_alt (q := M.planes) (fun j => plane_alt _ _) coord).eq_iff.mpr
      (BilinForm.mem_orthogonal_iff.mp hv.1 w hw)
  rw [h0,zero_add] at h
  simpa using h

theorem move {u : X → (FieldOf E k)} (hu : u ∈ M.U) {i : A} (hi : u (M.key i) ≠ 0) (j : A) :
    ∃v ∈ M.U, v (M.key j) ≠ 0 := by
  obtain ⟨ρ,σ,e,lo,hi',act⟩ := M.trans i j
  let ξ := rename (k := k) ρ
  let v := fun x => ξ (u (σ.symm x))
  have hv : v ∈ M.D := (act v).mpr (by
    simp only [v,Equiv.symm_apply_apply]
    exact M.scalar ξ u hu.2)
  refine ⟨v,⟨BilinForm.mem_orthogonal_iff.mpr ?_,hv⟩,?_⟩
  · intro w hw
    let z := fun x => ξ.symm (w (σ x))
    have hz : z ∈ M.D := M.scalar _ _ ((act _).mp hw)
    have h := congrArg ξ (BilinForm.mem_orthogonal_iff.mp hu.1 z hz)
    change ξ (blend M.planes coord z u) = ξ 0 at h
    have step (l : E) : ξ (M.planes l z u) = M.planes (ρ l) w v := by
      simp only [planes,plane_apply,← lo,← hi',z,v,map_sub,map_mul,
        RingEquiv.apply_symm_apply,Equiv.symm_apply_apply]
    rw [blend_apply,map_sum,map_zero] at h
    have ec (l : E) : ξ (coord l) = coord (ρ l) := rename_coord ρ l
    simp only [map_mul,step,ec] at h
    change blend M.planes coord w v = 0
    rw [blend_apply,← Equiv.sum_comp ρ]
    exact h
  · simpa only [v,← e,Equiv.symm_apply_apply,map_ne_zero_iff ξ ξ.injective] using hi

theorem bounded [Fintype X] : enough M.planes M.D := by
  refine ⟨coord,?_⟩
  change finrank (FieldOf E k) M.U ≤ 1
  by_cases all : ∀u ∈ M.U, ∀i, u (M.key i) = 0
  · have eq : M.U = ⊥ := eq_bot_iff.mpr (fun u hu =>
      (M.sep u hu.2 (all u hu)))
    rw [eq,finrank_bot]
    decide
  push Not at all
  obtain ⟨u,hu,i,ne⟩ := all
  let L : M.U →ₗ[(FieldOf E k)] (FieldOf E k) :=
    { toFun := fun f => f.val (M.key i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply Subtype.ext
    apply M.sep _ f.property.2
    refine M.conn (fun j => f.val (M.key j) = 0) ?_ i hf
    intro j h
    obtain ⟨v,hv,nv⟩ := M.move hu ne (M.lo j)
    have ex := M.flip f.property j v hv
    change f.val (M.key (M.lo j)) = 0 at h
    change f.val (M.key (M.hi j)) = 0
    simp only [planes,plane_apply,h,map_zero,mul_zero,sub_zero] at ex
    exact (map_eq_zero_iff (shift (k := k) j) (shift (k := k) j).injective).mp
      ((mul_eq_zero.mp ex).resolve_left nv)
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj



end Motion
end
end Gillibert.Clique.Coord
end

section
namespace Gillibert.Clique.Lamp
open Module LinearMap Polar Coord Param
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {K : Type} [Field K]
  {a b c : G} {D N H : Subgroup G}

structure Vanishes (N H : Subgroup G) (f : G → K) : Prop where
  outside : ∀x ∉ N, f x = 0
  vanish : ∀x ∈ H, f x = 0
  add : ∀x ∈ N, ∀y ∈ N, f (x*y) = f x + f y

def space (N H : Subgroup G) : Submodule K (G → K) where
  carrier := {f | Vanishes N H f}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => (zero_add _).symm⟩
  add_mem' := by
    intro f g hf hg
    change Vanishes _ _ f at hf
    change Vanishes _ _ g at hg
    constructor
    · intro x hx; simp [hf.outside _ hx,hg.outside _ hx]
    · intro x hx; simp [hf.vanish _ hx,hg.vanish _ hx]
    · intro x hx y hy; simp [hf.add _ hx _ hy,hg.add _ hx _ hy]; abel
  smul_mem' := by
    intro c f hf
    change Vanishes _ _ f at hf
    constructor
    · intro x hx; simp [hf.outside _ hx]
    · intro x hx; simp [hf.vanish _ hx]
    · intro x hx y hy; simp [hf.add _ hx _ hy,mul_add]

theorem space_iff {f : G → K} : f ∈ space N H ↔ Vanishes N H f := Iff.rfl

theorem scalar (ξ : K ≃+* K) {f : G → K} (hf : f ∈ space N H) :
    (fun x => ξ (f x)) ∈ space N H := by
  obtain ⟨e,g,h⟩ := space_iff.mp hf
  exact space_iff.mpr ⟨fun x hx => by rw [e x hx,map_zero],fun x hx => by rw [g x hx,map_zero],
    fun x hx y hy => by rw [h _ hx _ hy,map_add]⟩

namespace Ground
variable (h : Ground a b c D N)
include h

def zeros {f : G → K} (hf : f ∈ space N H) : Subgroup G where
  carrier := {x | x ∈ N ∧ f x = 0}
  one_mem' := ⟨N.one_mem,(space_iff.mp hf).vanish _ H.one_mem⟩
  mul_mem' := by
    rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    exact ⟨N.mul_mem hu hv,by rw [(space_iff.mp hf).add _ hu _ hv,eu,ev,zero_add]⟩
  inv_mem' := by
    rintro u ⟨hu,eu⟩
    exact ⟨N.inv_mem hu,by rw [h.inv hu,eu]⟩

theorem conjugate (d : D) (f : G → K) (hf : f ∈ space N (D ⊓ N)) :
    (fun x => f (key x d.val)) ∈ space N (D ⊓ N) := by
  have t := space_iff.mp hf
  apply space_iff.mpr
  constructor
  · intro x hx
    apply t.outside
    intro k
    exact hx (by simpa [key,mul_assoc] using h.stable (D.inv_mem d.property) k)
  · intro x hx
    exact t.vanish _ ⟨D.mul_mem (D.mul_mem (D.inv_mem d.property) hx.1) d.property,
      h.stable d.property hx.2⟩
  · intro x hx y hy
    rw [← t.add _ (h.stable d.property hx) _ (h.stable d.property hy)]
    simp [key,mul_assoc]

variable [Finite G]

theorem zero_all {f : G → K} (hf : f ∈ space N (D ⊓ N))
    (eq : ∀ d : D, f (key a d.val) = 0) : f = 0 := by
  let L := h.zeros hf
  have all : ∀d ∈ D, key a d ∈ L := fun d hd => ⟨h.key_mem hd,eq ⟨d,hd⟩⟩
  have cov := h.cover L all
  funext x
  by_cases hx : x ∈ N
  · obtain ⟨d,hd,u,hu,rfl⟩ := (show x ∈ (D : Set G) * (L : Set G) by rw [cov]; trivial)
    have mem : d ∈ N := by simpa using N.mul_mem hx (N.inv_mem hu.1)
    change f (d*u) = 0
    rw [(space_iff.mp hf).add _ mem _ hu.1,(space_iff.mp hf).vanish d ⟨hd,mem⟩,hu.2,zero_add]
  exact (space_iff.mp hf).outside _ hx

omit [Finite G] in
theorem enlarged {x y : G} (hH : H ≤ N) (hx : x ∈ N) (hy : y ∈ N) (ne : x ≠ y) :
    space (K := K) N (H ⊔ (Subgroup.zpowers x ⊔ Subgroup.zpowers y)) =
      space N H ⊓ (plane x y).ker := by
  ext f
  rw [Submodule.mem_inf,plane_ker ne]
  constructor
  · intro hf
    have t := space_iff.mp hf
    exact ⟨space_iff.mpr ⟨t.outside,fun _ hu => t.vanish _ (Subgroup.mem_sup_left hu),t.add⟩,
      t.vanish _ (Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))),
      t.vanish _ (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))⟩
  · rintro ⟨hf,ex,ey⟩
    have t := space_iff.mp hf
    have le : H ⊔ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) ≤ h.zeros hf := by
      exact sup_le (fun z hz => ⟨hH hz,t.vanish z hz⟩)
        (sup_le (Subgroup.zpowers_le.mpr ⟨hx,ex⟩) (Subgroup.zpowers_le.mpr ⟨hy,ey⟩))
    exact space_iff.mpr ⟨t.outside,fun _ hz => (le hz).2,t.add⟩

end Ground
end
end Gillibert.Clique.Lamp
end

section
namespace Gillibert.Clique.Lamp
open Module LinearMap Polar Coord Param
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {a b c : G} {D N H : Subgroup G}

abbrev Coeff (D : Subgroup G) := FieldOf (D × Bool) Bit

namespace Ground
variable (h : Ground a b c D N)
include h

def motion : Motion G D (D × Bool) Bit where
  key := fun d => key a d.val
  lo := Prod.fst
  hi := fun i => h.port i.2 * i.1
  D := space N (D ⊓ N)
  sep := fun _ hf => h.zero_all hf
  scalar := fun ξ _ hf => scalar ξ hf
  conn := fun P step => h.connects P (fun d i => step (d,i))
  trans := by
    intro u v
    let d := u⁻¹*v
    let ρ := Equiv.prodCongr (Equiv.mulRight d) (Equiv.refl Bool)
    let σ := MulAut.conj d.val⁻¹
    have act (x : G) : σ x = key x d.val := by simp [σ,key]
    have eq (w : D) : σ (key a w.val) = key a (w*d).val := by
      rw [act]
      exact (key_mul _ _ _).symm
    refine ⟨ρ,σ.toEquiv,?_,?_,?_,?_⟩
    · change σ (key a u.val) = key a v.val
      rw [eq,show u*d = v by simp [d]]
    · intro i
      exact eq _
    · intro i
      change σ (key a (h.port i.2 * i.1).val) = key a (h.port i.2 * (i.1*d)).val
      rw [eq,mul_assoc]
    · intro f
      constructor
      · intro hf
        change (fun x => f (σ x)) ∈ _
        simp_rw [act]
        exact h.conjugate d f hf
      · intro hf
        have k := h.conjugate d⁻¹ _ hf
        change (fun x => f (σ (key x d.val⁻¹))) ∈ _ at k
        simpa [act,key,mul_assoc] using k

variable [Fintype D]

def good (H : Subgroup G) := enough h.motion.planes (space N H)

theorem initial [Fintype G] : h.good (D ⊓ N) := h.motion.bounded

theorem advance [Fintype G] (hH : H ≤ N) (hg : h.good H)
    (lt : 1 < finrank (Coeff D) (space N H : Submodule (Coeff D) (G → Coeff D))) :
    ∃ (d : D) (i : Bool),
      let x := key a d.val
      let y := key a (h.port i * d).val
      x ∉ H ∧ y ∉ H ∧ x*y ∉ H ∧ h.good (H ⊔ (Subgroup.zpowers x ⊔ Subgroup.zpowers y)) := by
  obtain ⟨⟨d,i⟩,nz,_,next⟩ := enough_step h.motion.planes (fun _ => plane_alt _ _)
    (fun _ => plane_rank _ _) (space N H) hg lt
  let x := key a d.val
  let y := key a (h.port i * d).val
  have hx : x ∈ N := h.key_mem d.property
  have hy : y ∈ N := h.key_mem (h.port i * d).property
  let L := space N H (K := Coeff D)
  change (plane x y).restrict L ≠ 0 at nz
  have sep : x ≠ y := by
    intro e
    apply nz
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro g
    change f.val x * g.val y - f.val y * g.val x = 0
    rw [e,sub_self]
  refine ⟨d,i,?_,?_,?_,?_⟩
  · intro hm
    apply nz
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro g
    change f.val x * g.val y - f.val y * g.val x = 0
    rw [(space_iff.mp f.property).vanish x hm,(space_iff.mp g.property).vanish x hm]
    ring
  · intro hm
    apply nz
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro g
    change f.val x * g.val y - f.val y * g.val x = 0
    rw [(space_iff.mp f.property).vanish y hm,(space_iff.mp g.property).vanish y hm]
    ring
  · intro hm
    have eq (f : L) : f.val y = -f.val x :=
      eq_neg_of_add_eq_zero_left (by
        rw [add_comm,← (space_iff.mp f.property).add _ hx _ hy,
          (space_iff.mp f.property).vanish _ hm])
    apply nz
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro g
    change f.val x * g.val y - f.val y * g.val x = 0
    rw [eq f,eq g]
    ring
  · unfold good
    rw [h.enlarged hH hx hy sep]
    exact next

end Ground
end
end Gillibert.Clique.Lamp
end

section
namespace Gillibert.Clique.Lamp
open Module LinearMap
open scoped Classical
noncomputable section

variable {G K : Type} [Group G] [Finite G] [Field K] [CharP K 2]
  {a b c : G} {D N H : Subgroup G}

namespace Ground
variable (h : Ground a b c D N)
include h

theorem character (hH : H ≤ N) {v : G} (hv : v ∈ N) (nv : v ∉ H) :
    ∃f ∈ space (K := K) N H, f v = 1 := by
  obtain ⟨R,hr,_,out,cv⟩ := h.one_complement hH hv nv
  let f (x : G) : K := if x ∈ N ∧ x ∉ R then 1 else 0
  refine ⟨f,space_iff.mpr ⟨?_,?_,?_⟩,by simp [f,hv,out]⟩
  · intro x hx
    simp [f,hx]
  · intro x hx
    simp [f,hr hx]
  intro x hx y hy
  have add := N.mul_mem hx hy
  by_cases xr : x ∈ R
  · have eq : x*y ∈ R ↔ y ∈ R := R.mul_mem_cancel_left xr
    simp [f,hx,hy,add,xr,eq]
  by_cases yr : y ∈ R
  · have eq : x*y ∈ R ↔ x ∈ R := R.mul_mem_cancel_right yr
    simp [f,hx,hy,add,yr,eq]
  have k := R.mul_mem ((cv x hx).resolve_left xr) ((cv y hy).resolve_left yr)
  rw [← mul_assoc, mul_assoc v x v,h.comm hx hv,← mul_assoc v v x,h.two v hv,one_mul] at k
  have two : (1:K)+1=0 := by
    simpa only [one_add_one_eq_two,Nat.cast_ofNat] using CharP.cast_eq_zero K 2
  simp [f,hx,hy,xr,yr,k,two]

theorem little (hH : H ≤ N)
    (lo : finrank K (space N H : Submodule K (G → K)) ≤ 1) :
    ∃v ∈ N, ∀x ∈ N, x ∈ H ∨ v*x ∈ H := by
  by_cases all : N ≤ H
  · exact ⟨1,N.one_mem,fun x hx => .inl (all hx)⟩
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp all
  obtain ⟨f,hf,ef⟩ := h.character (K := K) hH hv nv
  let M := space N H (K := K)
  let F : M →ₗ[K] K :=
    { toFun := fun f => f.val v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have top : F.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨x • ⟨f,hf⟩,by rw [map_smul]; change x * f v = x; rw [ef,mul_one]⟩
  have zero := F.finrank_range_add_finrank_ker
  rw [top,finrank_top,finrank_self] at zero
  have ker : F.ker = ⊥ := by
    change finrank K M ≤ 1 at lo
    exact Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨v,hv,?_⟩
  intro x hx
  by_contra no
  obtain ⟨nx,nvx⟩ := not_or.mp no
  let L := H ⊔ Subgroup.zpowers v
  have n : x ∉ L := by
    intro e
    rcases h.span_cases hH hv e with m|⟨w,hw,rfl⟩
    · exact nx m
    exact nvx (by rw [← mul_assoc,h.two v hv,one_mul]; exact hw)
  obtain ⟨g,hg,eg⟩ := h.character (K := K) (H := L) (sup_le hH (Subgroup.zpowers_le.mpr hv)) hx n
  have t := space_iff.mp hg
  have gm : g ∈ M := space_iff.mpr ⟨t.outside,fun _ e => t.vanish _ (Subgroup.mem_sup_left e),t.add⟩
  have e := LinearMap.ker_eq_bot'.mp ker ⟨g,gm⟩
    (t.vanish _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
  exact one_ne_zero (eg.symm.trans (congrFun (congrArg Subtype.val e) x))



end Ground
end
end Gillibert.Clique.Lamp
end

section
namespace Gillibert.Clique.Lamp
open Module LinearMap Polar Coord Param
open scoped Classical
noncomputable section

variable {G : Type} [Group G]
  {a b c d : G} {D N H : Subgroup G} {l r : G → G}

namespace Ground
variable (h : Ground a b c D N)
include h

theorem rev : Ground a c b D N :=
  ⟨by rw [h.ring,Surface.base,Surface.base,sup_comm],h.center,h.two,h.norm,h.gen⟩

variable [Fintype G]

theorem switch (sa : Swap (Surface.step a)) (hb : b*b = 1) (ac : a ≠ c)
    (lo : D ⊓ N ≤ H) (hi : H ≤ N) (p : Routing a b c D H l r)
    (hd : d ∈ D) (nv : key a d ∉ H) (nw : key a (b*d) ∉ H)
    (nvw : key a d * key a (b*d) ∉ H) :
    ∃l', Routing a b c D
      (H ⊔ (Subgroup.zpowers (key a d) ⊔ Subgroup.zpowers (key a (b*d)))) l' r := by
  let J := H ⊔ (Subgroup.zpowers (key a d) ⊔ Subgroup.zpowers (key a (b*d)))
  have le : H ≤ J := le_sup_left
  obtain ⟨R,v,w,rn,ds,cov⟩ := h.two_complement hi (h.key_mem hd)
    (h.key_mem (D.mul_mem h.memB hd)) nv nw nvw
  let U := gap b d R
  have out : ∀x ∈ U, key a x ∉ H := by
    intro x hx
    rcases h.gap_key hd rn x hx with e|e
    · rwa [e]
    rwa [e]
  have ins : ∀x ∈ U, key a x ∈ J := by
    intro x hx
    rcases h.gap_key hd rn x hx with e|e
    · rw [e]
      exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
    rw [e]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  refine ⟨replace a l U,p.first.updated le sa U (gap_closed_a v w)
    (gap_closed_b hb d R) out ins,p.second.extend le,?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · simp only [replace,if_pos hx,p.second.old (out x hx)]
      exact fun he => ac (mul_right_cancel he)
    simpa only [replace,if_neg hx] using p.ne x
  · intro f hf
    have old := p.first.recover p.second h.memB h.memC U (h.gap_single hd hb lo hi rn ds
      p.first out) hf
    obtain ⟨fd,fh⟩ := p.know f old
    have use : ∀x ∈ U, f (a*x) = f x := by
      intro x hx
      simpa only [replace,if_pos hx] using (mem_obs.mp hf).1 x
    have m1 := h.right_step hd hi rn cov f fd fh (fun z hz => use _ ⟨z,hz,Or.inl rfl⟩)
    have m2 := h.right_step (D.mul_mem h.memB hd) hi rn cov f fd fh
      (fun z hz => use _ ⟨z,hz,Or.inr rfl⟩)
    have incl : J ≤ rightFix f := sup_le (fun u hu => fh u hu)
      (sup_le (Subgroup.zpowers_le.mpr m1) (Subgroup.zpowers_le.mpr m2))
    exact ⟨fd,fun _ hu => incl hu⟩

theorem start (sb : Swap (Surface.step b)) (sc : Swap (Surface.step c)) (bc : b ≠ c) :
    Routing a b c D (D ⊓ N) (Surface.step b) (Surface.step c) := by
  refine ⟨⟨sb,fun _ => .inl rfl⟩,⟨sc,fun _ => .inl rfl⟩,fun _ e => bc (mul_right_cancel e),?_⟩
  intro f hf
  obtain ⟨fb,fc⟩ := mem_obs.mp hf
  have fd : ∀d ∈ D, ∀x, f (d*x) = f x := by
    rw [h.ring]
    exact Surface.base_keep fb fc
  refine ⟨fd,?_⟩
  intro u hu x
  obtain ⟨d,hd,y,hy,rfl⟩ := h.decompose x
  rw [mul_assoc,fd d hd,fd d hd,h.comm hy hu.2,fd u hu.1]

theorem finish (hH : H ≤ N) (p : Routing a b c D H l r)
    (lo : finrank (Coeff D) (space N H : Submodule (Coeff D) (G → Coeff D)) ≤ 1) :
    (Obs l r).card ≤ 4 := by
  obtain ⟨v,hv,cv⟩ := h.little hH lo
  let F : Obs l r → Bit × Bit := fun f => (f.val 1,f.val v)
  have inj : Function.Injective F := by
    intro f g e
    apply Subtype.ext
    have e1 : f.val 1 = g.val 1 := congrArg Prod.fst e
    have ev : f.val v = g.val v := congrArg Prod.snd e
    obtain ⟨fd,fh⟩ := p.know f.val f.property
    obtain ⟨gd,gh⟩ := p.know g.val g.property
    funext x
    obtain ⟨d,hd,y,hy,rfl⟩ := h.decompose x
    rw [fd d hd,gd d hd]
    rcases cv y hy with m|m
    · simpa only [one_mul] using (fh y m 1).trans (e1.trans (gh y m 1).symm)
    simpa only [← mul_assoc,h.two v hv,one_mul] using
      (fh _ m v).trans (ev.trans (gh _ m v).symm)
  have bound := Fintype.card_le_of_injective F inj
  rwa [Fintype.card_coe,Fintype.card_prod,ZMod.card] at bound

end Ground
end
end Gillibert.Clique.Lamp
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Module
open scoped Classical
noncomputable section

namespace Lamp
variable {G : Type} [Group G] [Fintype G]
  {a b c : G} {D N H : Subgroup G} {l r : G → G}

theorem Ground.solve (h : Ground a b c D N)
    (sa : Swap (Surface.step a)) (sb : Swap (Surface.step b)) (sc : Swap (Surface.step c))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ (H : Subgroup G) (l r : G → G), Routing a b c D H l r ∧ (Obs l r).card ≤ 4 := by
  let _ := Fintype.ofFinite D
  let P (J : Subgroup G) := J ≤ N ∧ h.good J ∧ ∃ l r, Routing a b c D J l r
  have init : P (D ⊓ N) := ⟨inf_le_right,h.initial,_,_,h.start sb sc bc⟩
  obtain ⟨L,lo,⟨hi,hg,l,r,p⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  refine ⟨L,l,r,p,h.finish hi p ?_⟩
  by_contra! lt
  obtain ⟨d,i,nv,nw,nvw,keep⟩ := h.advance hi hg lt
  let x := key a d.val
  let y := key a (h.port i * d).val
  let J := L ⊔ (Subgroup.zpowers x ⊔ Subgroup.zpowers y)
  have jn : J ≤ N := sup_le hi (sup_le (Subgroup.zpowers_le.mpr (h.key_mem d.property))
    (Subgroup.zpowers_le.mpr (h.key_mem (h.port i * d).property)))
  have hb : b*b = 1 := by simpa [Surface.step] using sb.inv 1
  have hc : c*c = 1 := by simpa [Surface.step] using sc.inv 1
  apply nv
  apply max (y := J) _ le_sup_left
  · exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
  refine ⟨jn,keep,?_⟩
  cases i with
  | false =>
    obtain ⟨r',p'⟩ := h.rev.switch sa hc ab lo hi p.symm d.property nv nw nvw
    exact ⟨l,r',p'.symm⟩
  | true =>
    obtain ⟨l',p'⟩ := h.switch sa hb ac lo hi p d.property nv nw nvw
    exact ⟨l',r,p'⟩

omit [Fintype G] in
theorem Track.as_tags {S : Set G} {u v : S}
    (t : Track (u:G) v H l) (ord : ∀s : S, orderOf (s:G) = 2) :
    ∃ p : G → S, (∀x, byTag (p x) x = l x) ∧ (∀x, p (byTag (p x) x) = p x) := by
  have use (x : G) : ∃s : S, byTag s x = l x := by
    rcases t.pick x with e|e
    · exact ⟨v,e.symm⟩
    exact ⟨u,e.1.symm⟩
  choose p hp using use
  refine ⟨p,hp,?_⟩
  intro x
  apply Subtype.ext
  apply mul_right_cancel (b := byTag (p x) x)
  change byTag (p (byTag (p x) x)) (byTag (p x) x) = byTag (p x) (byTag (p x) x)
  rw [hp (byTag _ _),(swap_tag _ (ord _)).inv x,hp x,t.swap.inv x]

end Lamp

open Lamp Surface
variable {G : Type} [Group G] [Fintype G] {S : Set G}

/-- A triple of involutions in which one lies in a normal elementary
abelian 2-subgroup.  The other two generate the alternating cycles. -/
theorem elementary_lamps (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀s : S, orderOf (s:G) = 2)
    (N : Subgroup G) [N.Normal] (ha : (a:G) ∈ N) (two : ∀x ∈ N, x*x = 1) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let D := base (b:G) c
  have h : Ground (a:G) b c D N := by
    refine ⟨rfl,ha,two,Subgroup.le_normalizer_of_normal,?_⟩
    apply generated_by (S := S) ⟨_,a.2⟩ hc
    intro x hx
    change (⟨x,hx⟩ : S).val ∈ D ⊔ Subgroup.zpowers (a:G)
    rcases all ⟨x,hx⟩ with e|e|e
    · rw [e]
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · rw [e]
      exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
    rw [e]
    exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  obtain ⟨H,l,r,p,count⟩ := h.solve (swap_tag a (ord a)) (swap_tag b (ord b)) (swap_tag c (ord c))
    (fun e => ab (Subtype.ext e)) (fun e => ac (Subtype.ext e)) (fun e => bc (Subtype.ext e))
  obtain ⟨u,hu,su⟩ := p.first.as_tags (u := a) (v := b) ord
  obtain ⟨v,hv,sv⟩ := p.second.as_tags (u := a) (v := c) ord
  apply path_of_cover u v _ ord su sv hc
  · simpa only [hu,hv] using count
  · intro x e
    exact p.ne x ((hu x).symm.trans ((congrArg (fun s => byTag s x) e.symm).trans (hv x)))



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Surface
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- A generator in any normal abelian subgroup is an elementary switch. -/
theorem abelian_lamps (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀s : S, orderOf (s:G) = 2)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (ha : (a:G) ∈ N) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let L : Subgroup G :=
    { carrier := {x | x ∈ N ∧ x*x = 1}
      one_mem' := ⟨N.one_mem,one_mul _⟩
      inv_mem' := fun {x} hx => ⟨N.inv_mem hx.1,by
        rw [← mul_inv_rev,hx.2,inv_one]⟩
      mul_mem' := fun {x y} hx hy => ⟨N.mul_mem hx.1 hy.1,by
        rw [mul_assoc, ← mul_assoc y, setLike_mul_comm hy.1 hx.1,mul_assoc x y y,
          hy.2,mul_one,hx.2]⟩ }
  have : L.Normal := by
    refine ⟨?_⟩
    intro x hx g
    obtain ⟨hn,two⟩ := hx
    refine ⟨(inferInstance : N.Normal).conj_mem _ hn _,?_⟩
    simpa [mul_assoc] using congrArg (fun z => g*z*g⁻¹) two
  let _ := Fintype.ofFinite G
  exact elementary_lamps hc a b c ab ac bc all ord L ⟨ha,by_inv (ord a)⟩ (fun _ hx => hx.2)



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- Three involutions in a metabelian group. Either the commutator is odd, or the three
abelianization classes are linearly dependent over F₂. -/
theorem metabelian_cases (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (met : IsMulCommutative ↥(commutator G))
    (cases' : Odd (Nat.card ↥(commutator G)) ∨ ¬ Independent (a:G) b c) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let M := commutator G
  have lift := fun (l : Core.Lists S Set.univ) =>
    path_of_involution_lists S (Set.Subset.refl _) (fun s hs => ord ⟨s,hs⟩) l ⟨_,a.2⟩
  by_cases h : Independent (a:G) b c
  · exact Axis.independent hc a b c all ord met (cases'.resolve_right (not_not.mpr h)) h
  by_cases ha : (a:G) ∈ M
  · exact abelian_lamps hc a b c ab ac bc all ord M ha
  by_cases hb : (b:G) ∈ M
  · exact abelian_lamps hc b a c ab.symm bc ac (fun t => by have := all t; tauto) ord M hb
  by_cases hc' : (c:G) ∈ M
  · exact abelian_lamps hc c a b ac.symm bc.symm ab (fun t => by have := all t; tauto) ord M hc'
  by_cases hab : (a:G)*b ∈ M
  · exact lift (metabelian_repeat hc b c a (fun t => by have := all t; tauto) ord met hab)
  by_cases hca : (c:G)*a ∈ M
  · exact lift (metabelian_repeat hc a b c all ord met hca)
  by_cases hcb : (c:G)*b ∈ M
  · exact lift (metabelian_repeat hc b a c (fun t => by have := all t; tauto) ord met hcb)
  have last : (c:G)*a*b ∈ M := by
    by_contra n
    exact h ⟨ha,hb,hc',hab,hca,hcb,n⟩
  exact metabelian_triad hc a b c ab all ord met ha (flip_out hab) last

theorem metabelian_odd (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (met : IsMulCommutative ↥(commutator G))
    (card : Odd (Nat.card ↥(commutator G))) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian :=
  metabelian_cases hc a b c ab ac bc all ord met (.inl card)




end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique.Axis Gillibert.Clique.Whole
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

/-- For any finite metabelian group generated by three involutions, the line
graph of its cubic Cayley graph has a Hamiltonian path. No transitivity
hypothesis on the line graph is needed. -/
theorem metabelian_involutions (hc : (gGraph G S).Connected)
    (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s:G) = 2)
    (met : IsMulCommutative ↥(commutator G)) :
    ∃ (v w : Vertex G S) (path : (gGraph G S).Walk v w), path.IsHamiltonian := by
  by_cases u : Independent (a:G) b c
  · obtain ⟨B,add,fin,⟨r⟩⟩ := Whole.Action.exists_model G met
    let p := Axes.make r (ord a) (ord b) (ord c)
    have every (g : G) (hg : g ∈ S) : g = a ∨ g = b ∨ g = c := by
      rcases all ⟨g,hg⟩ with e|e|e
      · exact .inl (congrArg Subtype.val e)
      · exact .inr (.inl (congrArg Subtype.val e))
      exact .inr (.inr (congrArg Subtype.val e))
    have gen : Generates (a:G) b c := by
      intro H ha hb hc'
      apply generated_by ⟨_,a.2⟩ hc
      intro g hg
      rcases every g hg with e|e|e
      · rwa [e]
      · rwa [e]
      rwa [e]
    by_cases h : 3 ≤ addOrderOf p.U ∨ 3 ≤ addOrderOf p.N ∨ 3 ≤ addOrderOf p.T
    · exact p.large u gen a.2 b.2 c.2 every ord h
    push Not at h
    exact nilpotent_rotations hc a b c ab ac all ord (p.small gen h.1 h.2.1 h.2.2)
  exact metabelian_cases hc a b c ab ac bc all ord met (.inr u)



end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Surface
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G] {S : Set G}

theorem one_block_join {a b c : G}
    (disj : Disjoint (base a c) (Subgroup.zpowers (a*b))) :
    ∃ D : Finset G, Joined a b c {1} D ∧
      D.card + orderOf (a*b) ≤ (base a c).index + 1 := by
  let K := base a c
  let R := Subgroup.zpowers (a*b)
  let _ := Fintype.ofFinite (G ⧸ K)
  let _ := Fintype.ofFinite R
  let π := fun x : G => (↑x⁻¹ : G ⧸ K)
  let p := fun x : R => π x.val
  have inj : Function.Injective p := by
    intro x y he
    have e : x.val * y.val⁻¹ ∈ K := by
      simpa using QuotientGroup.eq.mp he
    have k : x.val * y.val⁻¹ ∈ R := R.mul_mem x.property (R.inv_mem y.property)
    exact Subtype.ext (mul_inv_eq_one.mp
      (Subgroup.mem_bot.mp (disj.le_bot (show x.val*y.val⁻¹ ∈ K ⊓ R from ⟨e,k⟩))))
  have onto : Function.Surjective π := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨x⁻¹,by simp [π]⟩
  choose h hh using onto
  let P := Finset.univ.image p
  let D := insert (1:G) ((Finset.univ \ P).image h)
  refine ⟨D,?_,?_⟩
  · intro U uD uK uR
    have one : (1:G) ∈ U := uD (by simp [D])
    have reach : ∀x y, π x = π y → y ∈ U → x ∈ U := by
      intro x y e hy
      have hk : x*y⁻¹ ∈ K := by simpa using QuotientGroup.eq.mp e
      simpa using uK _ hk y hy
    apply Set.eq_univ_of_forall
    intro x
    by_cases hm : π x ∈ P
    · obtain ⟨y,_,he⟩ := Finset.mem_image.mp hm
      apply reach _ y.val he.symm
      simpa using uR 1 (by simp) 1 R.one_mem y.val y.property (by simpa using one)
    · apply reach _ (h (π x)) (hh _).symm
      exact uD (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩)))
  · have pc : P.card = orderOf (a*b) := by
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← Nat.card_eq_fintype_card,
        Nat.card_zpowers]
    have qc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    rw [pc,Finset.card_univ,← Nat.card_eq_fintype_card] at qc
    have di : D.card ≤ (Finset.univ \ P).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    change D.card + orderOf (a*b) ≤ Nat.card (G ⧸ K) + 1
    omega

/-- Switching one a,b block is enough when it meets all but at most one
a,c cycle, with no multiple incidences. -/
theorem one_block (hc : (gGraph G S).Connected)
    (a b c : S) (ac : a ≠ c) (bc : b ≠ c)
    (ord : ∀ t : S, orderOf (t : G) = 2)
    (disj : Disjoint (base (a:G) c) (Subgroup.zpowers ((a:G)*b)))
    (small : (base (a:G) c).index ≤ orderOf ((a:G)*b) + 1) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨D,con,le⟩ := one_block_join disj
  apply surface_tags hc a b c ac bc ord {1} D con
  rw [Finset.card_singleton,one_mul]
  have := orderOf_pos ((a:G)*b)
  omega



end
end Gillibert.Clique
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro G grp fin S hc ord h
  obtain ⟨a,b,c,ab,ac,bc,all,test⟩ := h
  rcases test with prod|un|vn|⟨dis,low⟩|⟨L,ln,la,al⟩|abelian
  · exact Clique.dihedral_tags a b c ord prod
  · exact Clique.path_of_involution_lists S (Set.Subset.refl _) (fun x hx => ord ⟨x,hx⟩)
      (Clique.normalized_lists hc a b c all ord (.inl un)) ⟨a,a.property⟩
  · exact Clique.path_of_involution_lists S (Set.Subset.refl _) (fun x hx => ord ⟨x,hx⟩)
      (Clique.normalized_lists hc a b c all ord (.inr vn)) ⟨a,a.property⟩
  · let _ := Fintype.ofFinite G
    exact Clique.one_block hc a b c ac bc ord dis low
  · exact Clique.abelian_lamps hc a b c ab ac bc all ord L al
  exact Clique.metabelian_involutions hc a b c ab ac bc all ord abelian
end
