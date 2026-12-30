import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-!
# Coordinate transport of a shared transversal

The carrier and frame lemmas are adapted from the proof of H1 of
g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1, based on the statement by
@thatoneguy006 and lemmas by @drdedge. Here the defect and concentration
bounds are assumed separately. In addition to preserving lower bounds
on the number of transversals, the chosen chart maps one transversal
through three distinct exterior nodes to a common arithmetic solution.
-/

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
def SevenTrace (X A : Finset Point) : Prop := IsLine X A ∧ A.card = 7
structure SevenTriple (X : Finset Point) (D : Finset (Finset Point)) : Prop where
  size : D.card = 3
  seven : ∀ L ∈ D, SevenTrace X L
  apart : ∀ L ∈ D, ∀ K ∈ D, L ≠ K → Disjoint L K
private theorem covered_away {X K xset : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (line : IsLine X K)
    (absent : K ∉ W) (T : Finset (Finset Point))
    (sub : xset ⊆ K) (away : x ∉ xset)
    (miss : ∀ M ∈ W, M ∈ T → Disjoint K M) :
    xset.card ≤ (W \ T).card := by
  have inside : xset ⊆ (W \ T).biUnion (fun M => K ∩ M) := by
    intro y hy
    have yk := sub hy
    have yw : y ∈ W.biUnion id := by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨fun e => away (e ▸ hy),line.sub yk⟩
    obtain ⟨M,hm,ym⟩ := mem_biUnion.mp yw
    have nt : M ∉ T := fun mt => disjoint_left.mp (miss M hm mt) yk ym
    exact mem_biUnion.mpr ⟨M,mem_sdiff.mpr ⟨hm,nt⟩,mem_inter.mpr ⟨yk,ym⟩⟩
  have ones : ∀ M ∈ W \ T, (K ∩ M).card ≤ 1 := by
    intro M hm
    have m := (mem_sdiff.mp hm).1
    exact line.overlap (cov.2.1 M m) (fun e => absent (e.symm ▸ m))
  have c := ((card_le_card inside).trans card_biUnion_le).trans (sum_le_sum ones)
  simpa using c
theorem cover_avoids {X M : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (hm : M ∈ W) : x ∉ M := by
  intro hx
  have m : x ∈ W.biUnion id := mem_biUnion.mpr ⟨M,hm,hx⟩
  rw [cov.2.2] at m
  exact notMem_erase _ _ m
private theorem hits_seven {X K M : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (k : SevenTrace X K)
    (absent : K ∉ W) (off : x ∉ K) (hm : M ∈ W) : ∃ y ∈ K, y ∈ M := by
  by_contra! missing
  have b := covered_away cov k.1 absent {M} (Subset.refl K) off
    (fun N _ hn => by
      rw [mem_singleton.mp hn]
      exact disjoint_left.mpr missing)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hm),cov.1,card_singleton,k.2] at b
  omega
theorem SevenTriple.inside_hits {X K : Finset Point} {x : Point}
    {D W : Finset (Finset Point)} (d : SevenTriple X D)
    (cov : IsCover X x W) (hk : K ∈ D) (hx : x ∈ K) :
    Disjoint W D ∧ ∀ M ∈ W, 2 ≤ (M ∩ D.biUnion id).card := by
  have nk : K ∉ W := fun kw => cover_avoids cov kw hx
  have b := covered_away cov (d.seven _ hk).1 nk D (erase_subset x K) (notMem_erase x K)
    (fun M hm md => d.apart K hk M md (fun e => nk (e.symm ▸ hm)))
  rw [card_erase_of_mem hx,(d.seven _ hk).2] at b
  have cap := card_sdiff_add_card_inter W D
  rw [cov.1] at cap
  have up : (W ∩ D).card ≤ 1 := by omega
  have count : 1 < (D.erase K).card := by rw [card_erase_of_mem hk,d.size]; decide
  obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp count
  obtain ⟨ak,ad⟩ := mem_erase.mp ha
  obtain ⟨bk,bd⟩ := mem_erase.mp hb
  have ab := d.apart A ad B bd ne
  have xa : x ∉ A := disjoint_left.mp (d.apart K hk A ad ak.symm) hx
  have xb : x ∉ B := disjoint_left.mp (d.apart K hk B bd bk.symm) hx
  have na : A ∉ W := by
    intro aw
    have nb : B ∉ W := fun bw => ne (card_le_one.mp up A (mem_inter.mpr ⟨aw,ad⟩)
      B (mem_inter.mpr ⟨bw,bd⟩))
    obtain ⟨y,yb,ya⟩ := hits_seven cov (d.seven B bd) nb xb aw
    exact disjoint_left.mp ab ya yb
  have dis : Disjoint W D := by
    apply disjoint_left.mpr
    intro M mw md
    obtain ⟨y,ya,ym⟩ := hits_seven cov (d.seven A ad) na xa mw
    exact disjoint_left.mp (d.apart A ad M md (fun e => na (e.symm ▸ mw))) ya ym
  refine ⟨dis,?_⟩
  intro M mw
  have nb : B ∉ W := fun bw => disjoint_left.mp dis bw bd
  obtain ⟨y,ya,ym⟩ := hits_seven cov (d.seven A ad) na xa mw
  obtain ⟨z,zb,zm⟩ := hits_seven cov (d.seven B bd) nb xb mw
  exact one_lt_card.mpr ⟨y,mem_inter.mpr ⟨ym,mem_biUnion.mpr ⟨A,ad,ya⟩⟩,
    z,mem_inter.mpr ⟨zm,mem_biUnion.mpr ⟨B,bd,zb⟩⟩,
    fun e => disjoint_left.mp ab ya (e.symm ▸ zb)⟩
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩

variable {X M : Finset Point}
theorem IsLine.meet_once {L : Finset Point} (hl : IsLine X L) (hm : IsLine X M) (ne : L ≠ M)
    {p q : Point} (pl : p ∈ L) (pm : p ∈ M) (ql : q ∈ L) (qm : q ∈ M) : p = q :=
  card_le_one.mp (hl.overlap hm ne) p (mem_inter.mpr ⟨pl,pm⟩) q (mem_inter.mpr ⟨ql,qm⟩)
def ev (u : Equation) (p : Point) : ℝ := u.1*p.1+u.2.1*p.2+u.2.2
theorem slide {w : Equation} (hw : proper w) {a b : Point} (ha : ev w a = 0) (hb : ev w b = 0) :
    ∃ s : ℝ, ∀ u, ev u b = ev u a + s*(u.1*w.2.1-u.2.1*w.1) := by
  unfold ev at *
  have pos : w.1^2+w.2.1^2 ≠ 0 := by rcases hw with h | h <;> positivity
  refine ⟨((b.1-a.1)*w.2.1-(b.2-a.2)*w.1)/(w.1^2+w.2.1^2),fun u => ?_⟩
  field_simp
  linear_combination (u.1*w.1+u.2.1*w.2.1)*(hb-ha)
theorem same_of_two {α η : Equation} (hα : proper α) {p q : Point} (ne : p ≠ q)
    (ap : ev α p = 0) (aq : ev α q = 0) (hp : ev η p = 0) (hq : ev η q = 0) :
    ∃ c : ℝ, η = (c*α.1,c*α.2.1,c*α.2.2) := by
  unfold ev at *
  have det : η.1*α.2.1-η.2.1*α.1 = 0 := by
    by_contra det
    apply ne
    have a : (η.1*α.2.1-η.2.1*α.1)*(p.1-q.1) = 0 := by linear_combination α.2.1*(hp-hq)-η.2.1*(ap-aq)
    have b : (η.1*α.2.1-η.2.1*α.1)*(p.2-q.2) = 0 := by linear_combination η.1*(ap-aq)-α.1*(hp-hq)
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left det))
      (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left det))
  obtain ⟨c,a,b⟩ : ∃ c : ℝ, η.1 = c*α.1 ∧ η.2.1 = c*α.2.1 := by
    rcases hα with h | h
    · exact ⟨η.1/α.1,(div_mul_cancel₀ _ h).symm,by field_simp; linarith⟩
    · exact ⟨η.2.1/α.2.1,by field_simp; linarith,(div_mul_cancel₀ _ h).symm⟩
  refine ⟨c,Prod.ext a (Prod.ext b ?_)⟩
  rw [a,b] at hp
  change η.2.2 = c*α.2.2
  linear_combination hp-c*ap
def det3 (a b c : Equation) : ℝ := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
  + a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem det_dep {a b c : Equation} (h : det3 a b c = 0) : ∃ r s t : ℝ, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) ∧
    ∀ p, r * ev a p + s * ev b p + t * ev c p = 0 := by
  have e : Matrix.det !![a.1,a.2.1,a.2.2;b.1,b.2.1,b.2.2;c.1,c.2.1,c.2.2] = 0 := by
    rw [Matrix.det_fin_three]
    simp [det3] at h ⊢
    linarith
  obtain ⟨v,nv,hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨v 0,v 1,v 2,?_,fun p => ?_⟩
  · by_contra! no
    exact nv (by ext i; fin_cases i; exacts [no.1,no.2.1,no.2.2])
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  have h₂ := congrFun hv 2
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  unfold ev
  linear_combination p.1*h₀+p.2*h₁+h₂
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X : Finset Point} {D T : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {u : Finset Point → Equation} {K L M N N' A B P Q R : Finset Point} {x y p q : Point}
  {w v α β γ δ κ : Equation}
def tip (w α : Equation) : ℝ := w.1*α.2.1 - w.2.1*α.1
theorem det3_point (hw : ev w p = 0) (ha : ev α p = 0) (β : Equation) :
    det3 w α β = tip w α * ev β p := by
  unfold det3 tip ev at *
  linear_combination (α.1*β.2.1-α.2.1*β.1)*hw - (w.1*β.2.1-w.2.1*β.1)*ha
theorem det3_flip (w α β : Equation) : det3 w α β = -det3 w β α := by unfold det3; ring
theorem tip_ne (ha : proper α) (hw : ev w p = 0) (ap : ev α p = 0) (aq : ev α q = 0)
    (wq : ev w q ≠ 0) : tip w α ≠ 0 := by
  intro z
  obtain ⟨s,hs⟩ := slide ha ap aq
  refine wq ?_
  rw [hs w,hw,show w.1*α.2.1-w.2.1*α.1 = 0 from z]
  ring
theorem exists_third (kp : ev κ p = 0) (ap : ev α p ≠ 0) (kq : ev κ q ≠ 0) :
    ∃ δ, det3 κ α δ ≠ 0 := by
  by_contra! z
  have a := z (0,0,1)
  have b := z (0,1,0)
  have c := z (1,0,0)
  apply mul_ne_zero kq ap
  unfold det3 at a b c
  unfold ev at *
  simp only [mul_zero,mul_one,zero_sub,sub_zero,add_zero] at a b c
  linear_combination (α.1*q.1+α.2.1*q.2+α.2.2)*kp + (q.1*p.2-q.2*p.1)*a - (q.1-p.1)*b + (q.2-p.2)*c
def Sweep (u : Finset Point → Equation) (T : Finset (Finset Point)) (α : Equation)
    (P : Finset Point) : Prop :=
  ∃ f : Point → Finset Point, Set.InjOn f P ∧ P.image f = T ∧
    ∀ p ∈ P, ev (u (f p)) p = 0 ∧ ev α p = 0 ∧ tip (u (f p)) α ≠ 0
theorem Sweep.prod (s : Sweep u T α P) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ β, ∏ M ∈ T, det3 (u M) α β = t * ∏ p ∈ P, ev β p := by
  obtain ⟨f,inj,rfl,on⟩ := s
  refine ⟨∏ p ∈ P, tip (u (f p)) α,prod_ne_zero_iff.mpr fun p hp => (on p hp).2.2,fun β => ?_⟩
  rw [prod_image inj,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => det3_point (on p hp).1 (on p hp).2.1 β
theorem Sweep.sum (s : Sweep u T α P) (δ β : Equation) :
    ∑ M ∈ T, det3 (u M) α δ / det3 (u M) α β = ∑ p ∈ P, ev δ p / ev β p := by
  obtain ⟨f,inj,rfl,on⟩ := s
  rw [sum_image inj]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨a,b,c⟩ := on p hp
  rw [det3_point a b,det3_point a b,mul_div_mul_left _ _ c]
theorem lines_law (a : Sweep u T α P) (b : Sweep u T β Q) (hN : N ∈ T) (c : Sweep u (T.erase N) γ R) :
    (∏ p ∈ P, ev β p) * (∏ p ∈ Q, ev γ p) * (∏ p ∈ R, ev α p) * det3 (u N) γ α =
      (-1)^T.card * ((∏ p ∈ P, ev γ p) * (∏ p ∈ Q, ev α p) * (∏ p ∈ R, ev β p) *
        det3 (u N) γ β) := by
  obtain ⟨r,r0,hr⟩ := a.prod
  obtain ⟨s,s0,hs⟩ := b.prod
  obtain ⟨t,t0,ht⟩ := c.prod
  have flip (v w : Equation) : ∏ M ∈ T, det3 (u M) v w = (-1)^T.card * ∏ M ∈ T, det3 (u M) w v := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun M _ => by rw [det3_flip]; ring
  have split (v : Equation) : ∏ M ∈ T, det3 (u M) γ v = det3 (u N) γ v * (t * ∏ p ∈ R, ev v p) := by
    rw [← ht,mul_prod_erase T (fun M => det3 (u M) γ v) hN]
  have e1 := flip α β
  have e2 := flip β γ
  have e3 := flip γ α
  rw [hr,hs] at e1
  rw [hs,split] at e2
  rw [split,hr] at e3
  have sq : ((-1 : ℝ)^T.card)*(-1)^T.card = 1 := by rw [← mul_pow]; norm_num
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero r0 s0) t0)
  linear_combination (s*(∏ p ∈ Q, ev γ p))*(det3 (u N) γ α*(t*∏ p ∈ R, ev α p))*e1 +
    ((-1)^T.card*(s*∏ p ∈ Q, ev α p))*(det3 (u N) γ α*(t*∏ p ∈ R, ev α p))*e2 +
    ((-1)^T.card*(s*∏ p ∈ Q, ev α p))*((-1)^T.card*(det3 (u N) γ β*(t*∏ p ∈ R, ev β p)))*e3 +
    ((-1)^T.card*(s*∏ p ∈ Q, ev α p)*(det3 (u N) γ β*(t*∏ p ∈ R, ev β p))*(r*∏ p ∈ P, ev γ p))*sq
theorem lines_law_add (a : Sweep u T α P) (b : Sweep u T β Q) (hN : N ∈ T)
    (c : Sweep u (T.erase N) γ R) (sum : ∀ p, ev α p + ev β p + ev γ p = 0) (δ : Equation) :
    ∑ p ∈ P, ev δ p / ev β p + ∑ p ∈ Q, ev δ p / ev γ p + ∑ p ∈ R, ev δ p / ev α p +
      det3 (u N) γ δ / det3 (u N) γ α = 0 := by
  have h3 := sum (0,0)
  have h1 := sum (1,0)
  have h2 := sum (0,1)
  simp only [ev,mul_zero,mul_one,zero_add,add_zero] at h1 h2 h3
  have g1 : γ.1 = -α.1-β.1 := by linarith
  have g2 : γ.2.1 = -α.2.1-β.2.1 := by linarith
  have g3 : γ.2.2 = -α.2.2-β.2.2 := by linarith
  have z (M : Finset Point) : det3 (u M) α δ / det3 (u M) α β + det3 (u M) β δ / det3 (u M) β γ +
      det3 (u M) γ δ / det3 (u M) γ α = 0 := by
    rw [show det3 (u M) β γ = det3 (u M) α β by unfold det3; rw [g1,g2,g3]; ring,
      show det3 (u M) γ α = det3 (u M) α β by unfold det3; rw [g1,g2,g3]; ring,← add_div,← add_div]
    rw [show det3 (u M) α δ + det3 (u M) β δ + det3 (u M) γ δ = 0 by
      unfold det3; rw [g1,g2,g3]; ring,zero_div]
  have all := sum_congr (rfl : T = T) fun M _ => z M
  rw [sum_const_zero,sum_add_distrib,sum_add_distrib,a.sum,b.sum,
    ← add_sum_erase T (fun M => det3 (u M) γ δ / det3 (u M) γ α) hN,c.sum] at all
  linarith
def Carries (κ : Equation) (K : Finset Point) : Prop := proper κ ∧ ∀ p ∈ K, ev κ p = 0
theorem Eqs.ev_zero (hu : Eqs X u) (hl : IsLine X L) (hp : p ∈ X) : ev (u L) p = 0 ↔ p ∈ L := by
  have e : p ∈ L ↔ p ∈ lineSet X (u L) := by
    exact congrArg (fun t => p ∈ t) (hu L hl).2 |>.to_iff
  rw [e, lineSet, mem_filter, and_iff_right hp]
  rfl
theorem Eqs.carries (hu : Eqs X u) (hl : IsLine X L) : Carries (u L) L :=
  ⟨(hu L hl).1,fun _ hp => (hu.ev_zero hl (hl.sub hp)).mpr hp⟩
theorem Carries.ne (c : Carries κ K) (hk : IsLine X K) (two : 2 ≤ K.card) (hp : p ∈ X)
    (pK : p ∉ K) : ev κ p ≠ 0 := by
  intro z
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  obtain ⟨v,pv,e⟩ := hk
  have on {q} (hq : q ∈ K) : ev v q = 0 := by
    rw [e] at hq; exact (mem_filter.mp hq).2
  refine pK ?_
  rw [e]
  exact mem_filter.mpr ⟨hp,through_of_shared c.1 ab (c.2 a ha) (c.2 b hb) (on ha) (on hb) z⟩
theorem sweep (hu : Eqs X u) (lines : ∀ M ∈ T, IsLine X M) (hl : IsLine X L) (two : 2 ≤ L.card)
    (out : L ∉ T) (PL : P ⊆ L) (c : Carries α L) (size : T.card = P.card)
    (hit : ∀ p ∈ P, ∃ M ∈ T, p ∈ M) : Sweep u T α P := by
  choose! f hf pf using hit
  have ne {p} (hp : p ∈ P) : L ≠ f p := fun e => out (e ▸ hf p hp)
  have inj : Set.InjOn f P := fun p hp q hq e =>
    hl.meet_once (lines _ (hf p hp)) (ne hp) (PL hp) (pf p hp) (PL hq) (e ▸ pf q hq)
  refine ⟨f,inj,eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    (by rw [card_image_of_injOn inj,size]),fun p hp => ?_⟩
  have lm := lines _ (hf p hp)
  have z := (hu.ev_zero lm (lm.sub (pf p hp))).mpr (pf p hp)
  obtain ⟨q,hq,qp⟩ := exists_mem_ne (show 1 < L.card from two) p
  exact ⟨z,c.2 p (PL hp),tip_ne c.1 z (c.2 p (PL hp)) (c.2 q hq) fun e => qp
    (hl.meet_once lm (ne hp) hq ((hu.ev_zero lm (hl.sub hq)).mp e) (PL hp) (pf p hp))⟩
def Extra (T : Finset (Finset Point)) (P N : Finset Point) : Prop :=
  N ∈ T ∧ ∀ p ∈ P, ∃ M ∈ T.erase N, p ∈ M
theorem extra_of_card (size : P.card < T.card) (hit : ∀ p ∈ P, ∃ M ∈ T, p ∈ M) :
    ∃ N, Extra T P N := by
  choose! f hf pf using hit
  obtain ⟨N,hN,out⟩ := exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt size : (P.image f).card < _)
  exact ⟨N,hN,fun p hp => ⟨f p,mem_erase.mpr ⟨fun e => out (e ▸ mem_image_of_mem f hp),hf p hp⟩,pf p hp⟩⟩
def cyc (K A B : Finset Point) (κ α β : Equation) : ℝ :=
  (∏ p ∈ K, ev α p) * (∏ p ∈ A, ev β p) * ∏ p ∈ B, ev κ p
def cyc_add (K A B : Finset Point) (κ α β δ : Equation) : ℝ :=
  ∑ p ∈ K, ev δ p / ev α p + ∑ p ∈ A, ev δ p / ev β p + ∑ p ∈ B, ev δ p / ev κ p
theorem det3_at (kp : ev κ p = 0) (w α β : Equation) :
    det3 w κ α * ev β p - det3 w κ β * ev α p = ev w p * det3 κ α β := by
  unfold det3 ev at *
  linear_combination -(w.1*(α.2.1*β.2.2-α.2.2*β.2.1) - w.2.1*(α.1*β.2.2-α.2.2*β.1)
    + w.2.2*(α.1*β.2.1-α.2.1*β.1))*kp
structure Frame (X K A B : Finset Point) (x : Point) (T : Finset (Finset Point))
    (N : Finset Point) : Prop where
  cov : IsCover X x T
  k : IsLine X K
  a : IsLine X A
  b : IsLine X B
  k6 : (K.erase x).card = 6
  a7 : A.card = 7
  b7 : B.card = 7
  ak : Disjoint A K
  bk : Disjoint B K
  ab : Disjoint A B
  xa : x ∉ A
  xb : x ∉ B
  ok : K ∉ T
  oa : A ∉ T
  ob : B ∉ T
  ex : Extra T (K.erase x) N
theorem IsCover.hit (c : IsCover X x T) (hl : IsLine X L) : ∀ p ∈ L.erase x, ∃ M ∈ T, p ∈ M := by
  intro p hp
  have : p ∈ T.biUnion id := by
    rw [c.2.2]; exact mem_erase.mpr ⟨(mem_erase.mp hp).1,hl.sub (mem_erase.mp hp).2⟩
  exact mem_biUnion.mp this
theorem Frame.swap (f : Frame X K A B x T N) : Frame X K B A x T N :=
  ⟨f.cov,f.k,f.b,f.a,f.k6,f.b7,f.a7,f.bk,f.ak,f.ab.symm,f.xb,f.xa,f.ok,f.ob,f.oa,f.ex⟩
theorem Frame.k2 (f : Frame X K A B x T N) : 2 ≤ K.card := by
  have := card_le_card (erase_subset x K)
  have := f.k6
  omega
theorem Frame.sweep_a (f : Frame X K A B x T N) (hu : Eqs X u) (ca : Carries α A) :
    Sweep u T α A := by
  refine sweep hu f.cov.2.1 f.a (by rw [f.a7]; decide) f.oa subset_rfl ca (by rw [f.cov.1,f.a7]) ?_
  have := f.cov.hit f.a
  rwa [erase_eq_of_notMem f.xa] at this
theorem Frame.sweep_k (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K) :
    Sweep u (T.erase N) κ (K.erase x) :=
  sweep hu (fun M hM => f.cov.2.1 M (mem_of_mem_erase hM)) f.k f.k2
    (fun h => f.ok (mem_of_mem_erase h)) (erase_subset ..) ck
    (by rw [card_erase_of_mem f.ex.1,f.cov.1,f.k6]) f.ex.2
theorem Frame.nz (f : Frame X K A B x T N) (ck : Carries κ K) (ca : Carries α A) :
    (∀ p ∈ K, ev α p ≠ 0) ∧ (∀ p ∈ A, ev κ p ≠ 0) ∧ ∀ p ∈ B, ev α p ≠ 0 ∧ ev κ p ≠ 0 :=
  have a2 : 2 ≤ A.card := by rw [f.a7]; decide
  ⟨fun _ h => ca.ne f.a a2 (f.k.sub h) (disjoint_right.mp f.ak h),
    fun _ h => ck.ne f.k f.k2 (f.a.sub h) (disjoint_left.mp f.ak h),
    fun _ h => ⟨ca.ne f.a a2 (f.b.sub h) (disjoint_right.mp f.ab h),
      ck.ne f.k f.k2 (f.b.sub h) (disjoint_left.mp f.bk h)⟩⟩
theorem Frame.det_ne (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) : det3 (u N) κ α ≠ 0 := by
  obtain ⟨g,_,im,on⟩ := f.sweep_a hu ca
  obtain ⟨p,hp,e⟩ := mem_image.mp (im ▸ f.ex.1)
  obtain ⟨a,b,c⟩ := on p hp
  rw [e] at a c
  rw [det3_flip,neg_ne_zero,det3_point a b]
  exact mul_ne_zero c ((f.nz ck ca).2.1 p hp)
theorem Frame.law (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K) (ca : Carries α A)
    (cb : Carries β B) : cyc (K.erase x) A B κ α β * det3 (u N) κ α =
      -(cyc (K.erase x) B A κ β α * det3 (u N) κ β) := by
  have l := lines_law (f.sweep_a hu ca) (f.swap.sweep_a hu cb) f.ex.1
    (f.sweep_k hu ck)
  rw [f.cov.1] at l
  unfold cyc
  linear_combination l
theorem Frame.law_add (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (δ : Equation) :
    det3 (u N) κ δ / det3 (u N) κ α = -cyc_add (K.erase x) A B κ α β δ := by
  have l := lines_law_add (f.sweep_a hu ca) (f.swap.sweep_a hu cb) f.ex.1
    (f.sweep_k hu ck) (fun p => by linarith [sum p]) δ
  unfold cyc_add
  linarith
theorem Frame.normal (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K) :
    ∃ α β, Carries α A ∧ Carries β B ∧
      (det3 κ α β ≠ 0 ∨ ∀ p, ev κ p + ev α p + ev β p = 0) := by
  have ca := hu.carries f.a
  have cb := hu.carries f.b
  by_cases det : det3 κ (u A) (u B) = 0
  swap
  · exact ⟨_,_,ca,cb,Or.inl det⟩
  obtain ⟨r,s,t,nz,rel⟩ := det_dep det
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by rw [f.a7]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by rw [f.b7]; decide)
  obtain ⟨_,ka,ob⟩ := f.nz ck ca
  obtain ⟨_,_,oa⟩ := f.swap.nz ck cb
  have ea := rel a
  have eb := rel b
  rw [ca.2 a ha] at ea
  rw [cb.2 b hb] at eb
  have r0 : r ≠ 0 := by
    rintro rfl
    have t0 : t = 0 := (mul_eq_zero.mp (show t * ev (u B) a = 0 by linarith)).resolve_right (oa a ha).1
    have s0 : s = 0 := (mul_eq_zero.mp (show s * ev (u A) b = 0 by linarith)).resolve_right (ob b hb).1
    simp [s0,t0] at nz
  have s0 : s ≠ 0 := by
    rintro rfl
    exact mul_ne_zero r0 (ob b hb).2 (by linarith)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero r0 (ka a ha) (by linarith)
  have sc {c : ℝ} (c0 : c ≠ 0) {L : Finset Point} {v : Equation} (h : Carries v L) :
      Carries (c*v.1,c*v.2.1,c*v.2.2) L :=
    ⟨h.1.imp (mul_ne_zero c0) (mul_ne_zero c0),fun p hp => by
      have := h.2 p hp
      unfold ev at *
      linear_combination c*this⟩
  refine ⟨_,_,sc (div_ne_zero s0 r0) ca,sc (div_ne_zero t0 r0) cb,Or.inr fun p => ?_⟩
  have := rel p
  apply mul_left_cancel₀ r0
  unfold ev at *
  field_simp
  linarith
theorem cyc_ne (a : ∀ p ∈ K, ev α p ≠ 0) (b : ∀ p ∈ A, ev β p ≠ 0) (c : ∀ p ∈ B, ev κ p ≠ 0) :
    cyc K A B κ α β ≠ 0 :=
  mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr a) (prod_ne_zero_iff.mpr b)) (prod_ne_zero_iff.mpr c)
variable {T' : Finset (Finset Point)}
theorem Frame.law_on (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) :
    cyc K A B κ α β * (det3 (u N) κ α * ev β x) =
      -(cyc K B A κ β α * (det3 (u N) κ β * ev α x)) := by
  have l := f.law hu ck ca cb
  unfold cyc at *
  rw [← mul_prod_erase K (ev α) hx,← mul_prod_erase K (ev β) hx]
  linear_combination (ev α x * ev β x) * l
theorem Frame.law_add_on (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (δ : Equation) :
    det3 (u N) κ δ / det3 (u N) κ α = ev δ x / ev α x - cyc_add K A B κ α β δ := by
  rw [f.law_add hu ck ca cb sum]
  unfold cyc_add
  rw [← add_sum_erase K (fun p => ev δ p / ev α p) hx]
  ring
theorem Frame.const_ne (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) (det : det3 κ α β ≠ 0) :
    cyc K A B κ α β + cyc K B A κ β α ≠ 0 := by
  intro z
  have c0 : cyc K A B κ α β ≠ 0 := cyc_ne (f.nz ck ca).1
    (fun p hp => ((f.swap.nz ck cb).2.2 p hp).1) fun p hp => ((f.nz ck ca).2.2 p hp).2
  have out : ev (u N) x ≠ 0 := fun e => cover_avoids f.cov f.ex.1
    ((hu.ev_zero (f.cov.2.1 N f.ex.1) (f.k.sub hx)).mp e)
  apply mul_ne_zero out det
  rw [← det3_at (ck.2 x hx)]
  apply mul_left_cancel₀ c0
  linear_combination f.law_on hx hu ck ca cb - det3 (u N) κ β * ev α x * z
theorem Frame.const_add_ne (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u)
    (ck : Carries κ K) (ca : Carries α A) (cb : Carries β B)
    (sum : ∀ p, ev κ p + ev α p + ev β p = 0) {δ : Equation} (det : det3 κ α δ ≠ 0) :
    cyc_add K A B κ α β δ ≠ 0 := by
  intro z
  have l := f.law_add_on hx hu ck ca cb sum δ
  rw [z,sub_zero,div_eq_div_iff (f.det_ne hu ck ca) ((f.nz ck ca).1 x hx)] at l
  have out : ev (u N) x ≠ 0 := fun e => cover_avoids f.cov f.ex.1
    ((hu.ev_zero (f.cov.2.1 N f.ex.1) (f.k.sub hx)).mp e)
  apply mul_ne_zero out det
  rw [← det3_at (ck.2 x hx)]
  linear_combination -l
theorem Frame.hits (f : Frame X K A B x T N) (hp : p ∈ K.erase x) :
    (T.filter (p ∈ ·)).card = if p ∈ N then 2 else 1 := by
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨g,_,im,on⟩ := f.sweep_k hu (hu.carries f.k)
  have mem {q} (hq : q ∈ K.erase x) : g q ∈ T.erase N ∧ q ∈ g q := by
    have h : g q ∈ T.erase N := im ▸ mem_image_of_mem g hq
    exact ⟨h,(hu.ev_zero (f.cov.2.1 _ (mem_of_mem_erase h)) (f.k.sub (mem_of_mem_erase hq))).mp
      (on q hq).1⟩
  have one : (T.erase N).filter (p ∈ ·) = {g p} := by
    ext M
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hM,pM⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (im ▸ hM)
      have hT := mem_of_mem_erase hM
      rw [f.k.meet_once (f.cov.2.1 _ hT) (fun e => f.ok (e ▸ hT)) (mem_of_mem_erase hq) (mem hq).2
        (mem_of_mem_erase hp) pM]
    · rintro rfl
      exact mem hp
  rw [← insert_erase f.ex.1,filter_insert,one]
  split_ifs with h
  · refine card_pair fun e => ?_
    exact notMem_erase N T (e ▸ (mem hp).1)
  · exact card_singleton _
section
variable (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (hx : x ∈ K)
include d cov hk hx
theorem SevenTriple.extra_exists : ∃ N, Extra (S x) (K.erase x) N :=
  have c := cov x ((d.seven K hk).1.sub hx)
  extra_of_card (by
    rw [card_erase_of_mem hx,(d.seven K hk).2,c.1]; decide) (c.hit (d.seven K hk).1)
theorem SevenTriple.frame (ha : A ∈ D) (hb : B ∈ D) (ak : A ≠ K) (bk : B ≠ K) (ab : A ≠ B)
    (ex : Extra (S x) (K.erase x) N) : Frame X K A B x (S x) N := by
  have c := cov x ((d.seven K hk).1.sub hx)
  have out {L} (hl : L ∈ D) : L ∉ S x := fun h => disjoint_left.mp (d.inside_hits c hk hx).1 h hl
  have da := d.apart A ha K hk ak
  have db := d.apart B hb K hk bk
  exact ⟨c,(d.seven K hk).1,(d.seven A ha).1,(d.seven B hb).1,
    by rw [card_erase_of_mem hx,(d.seven K hk).2],(d.seven A ha).2,(d.seven B hb).2,da,db,
    d.apart A ha B hb ab,disjoint_right.mp da hx,disjoint_right.mp db hx,out hk,out ha,out hb,ex⟩
end
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
variable {X K L M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {a p x : Point}
def through3 (X : Finset Point) (D : Finset (Finset Point)) (p : Point) : Finset (Finset Point) :=
  X.powerset.filter fun M => IsLine X M ∧ p ∈ M ∧ ∀ K ∈ D, ¬ Disjoint M K
theorem mem_through3 : M ∈ through3 X D p ↔ IsLine X M ∧ p ∈ M ∧ ∀ K ∈ D, ¬ Disjoint M K :=
  mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X K A B M N : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {u : Finset Point → Equation} {κ α β δ : Equation} {x y o : Point}
  {F : Fin 4 → Finset Point} {s : Fin 4 → Bool → Point}
def Back (S : Point → Finset (Finset Point)) (K : Finset Point) (y : Point) : Prop :=
  ∃ x ∈ K, x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card
def defect (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point)) (K : Finset Point) :
    ℕ := ∑ y ∈ K, (6+(if Back S K y then 1 else 0)-(through3 X D y).card)
namespace SevenTriple
section
variable (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (hx : x ∈ K) (hy : y ∈ K)
  (hu : Eqs X u) (ha : A ∈ D) (hb : B ∈ D) (ak : A ≠ K) (bk : B ≠ K) (ab : A ≠ B)
  (ck : Carries κ K) (ca : Carries α A) (cb : Carries β B)
include d cov hK hx hy hu ha hb ak bk ab
theorem twice_iff (ex : Extra (S x) (K.erase x) N) :
    (x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card) ↔ ev (u N) y = 0 := by
  have xX := (d.seven K hK).1.sub hx
  have c := cov x xX
  rw [hu.ev_zero (c.2.1 N ex.1) ((d.seven K hK).1.sub hy)]
  have f := d.frame cov hK hx ha hb ak bk ab ex
  constructor
  · rintro ⟨ne,t⟩
    rw [f.hits (mem_erase.mpr ⟨ne.symm,hy⟩)] at t
    by_contra n
    rw [if_neg n] at t
    omega
  · intro yN
    have ne : x ≠ y := fun e => cover_avoids c ex.1 (e ▸ yN)
    exact ⟨ne,by rw [f.hits (mem_erase.mpr ⟨ne.symm,hy⟩),if_pos yN]⟩
include ck ca cb
theorem twice_shift (det : det3 κ α β ≠ 0) : (x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card) ↔
    cyc K A B κ α β * (ev α y * ev β x) = -(cyc K B A κ β α * (ev β y * ev α x)) := by
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have f := d.frame cov hK hx ha hb ak bk ab ex
  rw [d.twice_iff cov hK hx hy hu ha hb ak bk ab ex]
  have l := f.law_on hx hu ck ca cb
  have e := det3_at (ck.2 y hy) (u N) α β
  constructor
  · intro z
    rw [z,zero_mul] at e
    apply mul_left_cancel₀ (f.det_ne hu ck ca)
    linear_combination ev α y * l + cyc K B A κ β α * ev α x * e
  · intro i
    have c0 : cyc K A B κ α β ≠ 0 := cyc_ne (f.nz ck ca).1
      (fun p hp => ((f.swap.nz ck cb).2.2 p hp).1) fun p hp => ((f.nz ck ca).2.2 p hp).2
    refine (mul_eq_zero.mp ?_).resolve_right det
    apply mul_left_cancel₀ (mul_ne_zero c0 ((f.swap.nz ck cb).1 x hx))
    linear_combination -(cyc K A B κ α β * ev β x) * e + ev β y * l - det3 (u N) κ β * i
theorem twice_shift_add (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (det : det3 κ α δ ≠ 0) :
    (x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card) ↔
      ev δ y / ev α y = ev δ x / ev α x - cyc_add K A B κ α β δ := by
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have f := d.frame cov hK hx ha hb ak bk ab ex
  rw [d.twice_iff cov hK hx hy hu ha hb ak bk ab ex,← f.law_add_on hx hu ck ca cb sum δ,
    div_eq_div_iff ((f.nz ck ca).1 y hy) (f.det_ne hu ck ca)]
  have e := det3_at (ck.2 y hy) (u N) α δ
  constructor
  · intro z
    rw [z,zero_mul] at e
    linear_combination e
  · intro i
    refine (mul_eq_zero.mp ?_).resolve_right det
    linear_combination i - e
omit hx in
theorem back_iff (det : det3 κ α β ≠ 0) : Back S K y ↔
    ∃ x ∈ K, cyc K A B κ α β * (ev α y * ev β x) = -(cyc K B A κ β α * (ev β y * ev α x)) :=
  exists_congr fun _ => and_congr_right fun hx =>
    d.twice_shift cov hK hx hy hu ha hb ak bk ab ck ca cb det
omit hx in
theorem back_add_iff (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (det : det3 κ α δ ≠ 0) : Back S K y ↔
    ∃ x ∈ K, ev δ y / ev α y = ev δ x / ev α x - cyc_add K A B κ α β δ :=
  exists_congr fun _ => and_congr_right fun hx =>
    d.twice_shift_add cov hK hx hy hu ha hb ak bk ab ck ca cb sum det
end
end SevenTriple
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def solCount (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) : ℕ := (B.filter fun b => ∃ c ∈ C, T a b c).card
def arithDefect (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : ℕ :=
  ∑ a ∈ A, (6+(if ∃ x ∈ A, Sh x a then 1 else 0)-solCount T B C a)
structure CarrierNumbers (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : Prop where
  seven : A.card = 7 ∧ B.card = 7 ∧ C.card = 7
  three : (∀ a ∈ A, 3 ≤ solCount T B C a) ∧ (∀ b ∈ B, 3 ≤ solCount T C A b) ∧ ∀ c ∈ C, 3 ≤ solCount T A B c
  nine : arithDefect T Sh A B C ≤ 9 ∧ arithDefect T Sh B C A ≤ 9 ∧ arithDefect T Sh C A B ≤ 9
variable {X K A B C M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {T : ℝ → ℝ → ℝ → Prop} {Sh : ℝ → ℝ → Prop} {f g k : Point → ℝ} {u : Finset Point → Equation}
  {w κ α β δ : Equation} {p q r z y : Point}
structure Chart (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point))
    (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset Point) (f g k : Point → ℝ) : Prop where
  mem : A ∈ D ∧ B ∈ D ∧ C ∈ D
  ne : A ≠ B ∧ B ≠ C ∧ C ≠ A
  inj : Set.InjOn f A ∧ Set.InjOn g B ∧ Set.InjOn k C
  on : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ C, T (f p) (g q) (k r) ↔ ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M ∧ r ∈ M
  back : (∀ y ∈ A, Back S A y ↔ ∃ x ∈ A, Sh (f x) (f y)) ∧ (∀ y ∈ B, Back S B y ↔ ∃ x ∈ B, Sh (g x) (g y)) ∧
    ∀ y ∈ C, Back S C y ↔ ∃ x ∈ C, Sh (k x) (k y)
  rot : ∀ a b c, T a b c ↔ T b c a
theorem line_through (hp : p ∈ X) (hq : q ∈ X) (ne : p ≠ q) : ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M := by
  refine ⟨lineSet X (p.2-q.2,q.1-p.1,p.1*q.2-p.2*q.1),⟨_,?_,rfl⟩,mem_filter.mpr ⟨hp,?_⟩,mem_filter.mpr ⟨hq,?_⟩⟩
  · by_contra n
    simp only [proper,not_or,not_not] at n
    exact ne (Prod.ext (by linarith [n.2]) (by linarith [n.1]))
  · simp only [through]; ring
  · simp only [through]; ring
namespace Chart
theorem rotate (c : Chart X D S T Sh A B C f g k) : Chart X D S T Sh B C A g k f :=
  ⟨⟨c.mem.2.1,c.mem.2.2,c.mem.1⟩,⟨c.ne.2.1,c.ne.2.2,c.ne.1⟩,⟨c.inj.2.1,c.inj.2.2,c.inj.1⟩,
    fun q hq r hr p hp => (c.rot _ _ _).symm.trans ((c.on p hp q hq r hr).trans
      (exists_congr fun _ => by tauto)),⟨c.back.2.1,c.back.2.2,c.back.1⟩,c.rot⟩
theorem all (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) {L : Finset Point} (hL : L ∈ D) :
    L = A ∨ L = B ∨ L = C := by
  have e : ({A,B,C} : Finset (Finset Point)) = D := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,c.mem.1,c.mem.2.1,c.mem.2.2])
    (by rw [d.size,card_eq_three.mpr ⟨A,B,C,c.ne.1,c.ne.2.2.symm,c.ne.2.1,rfl⟩])
  rw [← e] at hL
  simpa using hL
theorem count (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) (hp : p ∈ A) :
    solCount T (B.image g) (C.image k) (f p) = (through3 X D p).card := by
  have lB := (d.seven B c.mem.2.1).1
  have pB : p ∉ B := disjoint_left.mp (d.apart A c.mem.1 B c.mem.2.1 c.ne.1) hp
  unfold solCount
  rw [filter_image,card_image_of_injOn (c.inj.2.1.mono fun q hq => (mem_filter.mp hq).1)]
  have ex : ∀ M ∈ through3 X D p, ∃ q ∈ B, q ∈ M := fun M hM => by
    obtain ⟨q,qM,qB⟩ := not_disjoint_iff.mp ((mem_through3.mp hM).2.2 B c.mem.2.1)
    exact ⟨q,qB,qM⟩
  choose! t tB tM using ex
  symm
  refine card_nbij t (fun M hM => ?_) (fun M hM N hN e => ?_) fun q hq => ?_
  · obtain ⟨lM,pM,all⟩ := mem_through3.mp hM
    obtain ⟨r,rM,rC⟩ := not_disjoint_iff.mp (all C c.mem.2.2)
    exact mem_filter.mpr ⟨tB M hM,_,mem_image_of_mem k rC,(c.on p hp _ (tB M hM) r rC).mpr ⟨M,lM,pM,tM M hM,rM⟩⟩
  · obtain ⟨lM,pM,-⟩ := mem_through3.mp hM
    obtain ⟨lN,pN,-⟩ := mem_through3.mp hN
    by_contra n
    exact pB (lM.meet_once lN n pM pN (tM M hM) (e ▸ tM N hN) ▸ tB M hM)
  · obtain ⟨qB,v,hv,s⟩ := mem_filter.mp hq
    obtain ⟨r,rC,rfl⟩ := mem_image.mp hv
    obtain ⟨M,lM,pM,qM,rM⟩ := (c.on p hp q qB r rC).mp s
    have hM : M ∈ through3 X D p := mem_through3.mpr ⟨lM,pM,fun L hL => by
      rcases c.all d hL with rfl | rfl | rfl
      exacts [not_disjoint_iff.mpr ⟨p,pM,hp⟩,not_disjoint_iff.mpr ⟨q,qM,qB⟩,not_disjoint_iff.mpr ⟨r,rM,rC⟩]⟩
    exact ⟨M,hM,lM.meet_once lB (fun e => pB (e ▸ pM)) (tM M hM) (tB M hM) qM qB⟩
theorem defect_eq (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) :
    arithDefect T Sh (A.image f) (B.image g) (C.image k) = defect X D S A := by
  unfold arithDefect defect
  rw [sum_image c.inj.1]
  refine sum_congr rfl fun p hp => ?_
  rw [c.count d hp]
  have : (∃ x ∈ A.image f, Sh x (f p)) ↔ Back S A p := by
    rw [c.back.1 p hp]; simp
  simp only [this]
theorem numbers (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D)
    (low : ∀ K ∈ D, ∀ p ∈ K, 3 ≤ (through3 X D p).card) (nine : ∀ K ∈ D, defect X D S K ≤ 9) :
    CarrierNumbers T Sh (A.image f) (B.image g) (C.image k) := by
  have three {A B C f g k} (c : Chart X D S T Sh A B C f g k) :
      ∀ a ∈ A.image f, 3 ≤ solCount T (B.image g) (C.image k) a := fun a ha => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    rw [c.count d hp]
    exact low A c.mem.1 p hp
  refine ⟨⟨?_,?_,?_⟩,⟨three c,three c.rotate,three c.rotate.rotate⟩,?_,?_,?_⟩
  · rw [card_image_of_injOn c.inj.1,(d.seven A c.mem.1).2]
  · rw [card_image_of_injOn c.inj.2.1,(d.seven B c.mem.2.1).2]
  · rw [card_image_of_injOn c.inj.2.2,(d.seven C c.mem.2.2).2]
  · exact (c.defect_eq d).le.trans (nine A c.mem.1)
  · exact (c.rotate.defect_eq d).le.trans (nine B c.mem.2.1)
  · exact (c.rotate.rotate.defect_eq d).le.trans (nine C c.mem.2.2)
theorem point (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) {R : ℝ → ℝ → Prop}
    (hR : ∀ M, IsLine X M → z ∈ M → ∀ p ∈ A, p ∈ M → ∀ q ∈ B, q ∈ M → R (f p) (g q)) :
    (through3 X D z).card ≤ ((A.image f ×ˢ B.image g).filter fun t =>
      (∃ v ∈ C.image k, T t.1 t.2 v) ∧ R t.1 t.2).card := by
  have ex {L} (hL : L ∈ D) : ∀ M ∈ through3 X D z, ∃ q ∈ L, q ∈ M := fun M hM => by
    obtain ⟨q,qM,qB⟩ := not_disjoint_iff.mp ((mem_through3.mp hM).2.2 L hL)
    exact ⟨q,qB,qM⟩
  choose! a aA aM using ex c.mem.1
  choose! b bB bM using ex c.mem.2.1
  refine card_le_card_of_injOn (fun M => (f (a M),g (b M))) (fun M hM => ?_) fun M hM N hN e => ?_
  · obtain ⟨lM,zM,-⟩ := mem_through3.mp hM
    obtain ⟨r,rC,rM⟩ := ex c.mem.2.2 M hM
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f (aA M hM),mem_image_of_mem g (bB M hM)⟩,
      ⟨_,mem_image_of_mem k rC,(c.on _ (aA M hM) _ (bB M hM) r rC).mpr ⟨M,lM,aM M hM,bM M hM,rM⟩⟩,
      hR M lM zM _ (aA M hM) (aM M hM) _ (bB M hM) (bM M hM)⟩
  · obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have e1 := c.inj.1 (aA M hM) (aA N hN) e1
    have e2 := c.inj.2.1 (bB M hM) (bB N hN) e2
    by_contra n
    have := (mem_through3.mp hM).1.meet_once (mem_through3.mp hN).1 n (aM M hM) (e1 ▸ aM N hN) (bM M hM)
      (e2 ▸ bM N hN)
    exact disjoint_left.mp (d.apart A c.mem.1 B c.mem.2.1 c.ne.1) (aA M hM) (this ▸ bB M hM)
end Chart
theorem not_all_zero (hw : proper w) (z : ∀ p, ev w p = 0) : False := by
  have a := z (0,0)
  have b := z (1,0)
  have c := z (0,1)
  unfold ev at a b c
  norm_num at a b c
  rcases hw with h | h
  · exact h (by linarith)
  · exact h (by linarith)
theorem expand (w κ α β : Equation) (p : Point) : det3 κ α β * ev w p =
    det3 w β κ * ev α p + det3 w κ α * ev β p + det3 w α β * ev κ p := by unfold det3 ev; ring
theorem same_point (det : det3 κ α β ≠ 0) {t : ℝ} (e1 : ev α z = t*ev α p) (e2 : ev β z = t*ev β p)
    (e3 : ev κ z = t*ev κ p) : z = p := by
  have key (w : Equation) (h : ev w p = 0) : ev w z = 0 := by
    have a := expand w κ α β p
    have b := expand w κ α β z
    rw [h,mul_zero] at a
    rw [e1,e2,e3] at b
    exact (mul_eq_zero.mp (b.trans (by linear_combination -t*a))).resolve_left det
  have a := key (1,0,-p.1) (by unfold ev; ring)
  have b := key (0,1,-p.2) (by unfold ev; ring)
  unfold ev at a b
  exact Prod.ext (by linarith) (by linarith)
theorem mul_line (det : det3 κ α β ≠ 0) (hw : proper w) (wp : ev w p = 0) (wq : ev w q = 0) (ap : ev α p = 0)
    (bq : ev β q = 0) (bp : ev β p ≠ 0) (kp : ev κ p ≠ 0) (aq : ev α q ≠ 0) :
    ∃ x1 x2 x3 : ℝ, x1 ≠ 0 ∧ x3 ≠ 0 ∧ -ev β p/ev κ p = x1/x3 ∧ -ev κ q/ev α q = x2/x1 ∧
      ∀ z, ev w z = 0 ↔ x2*ev α z+x3*ev β z+x1*ev κ z = 0 := by
  have iff z : ev w z = 0 ↔ det3 w β κ*ev α z+det3 w κ α*ev β z+det3 w α β*ev κ z = 0 := by
    rw [← expand w κ α β z,mul_eq_zero,or_iff_right det]
  have h1 := (iff p).mp wp
  have h2 := (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n1 : det3 w α β ≠ 0 := fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y := (mul_eq_zero.mp h1).resolve_right bp
    have x := (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have n3 : det3 w κ α ≠ 0 := fun z => by
    rw [z,zero_mul,zero_add] at h1
    exact mul_ne_zero n1 kp h1
  refine ⟨_,_,_,n1,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff kp n3]; linear_combination -h1
  · rw [div_eq_div_iff aq n1]; linear_combination -h2
theorem add_line (det : det3 δ α β ≠ 0) (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (hw : proper w) (wp : ev w p = 0)
    (wq : ev w q = 0) (ap : ev α p = 0) (bq : ev β q = 0) (bp : ev β p ≠ 0) (aq : ev α q ≠ 0) :
    ∃ y1 y2 y3 : ℝ, y3 ≠ 0 ∧ ev δ p/ev β p = -y2/y3 ∧ ev δ q/ev κ q = y1/y3 ∧
      ∀ z, ev w z = 0 ↔ y1*ev α z+y2*ev β z+y3*ev δ z = 0 := by
  have iff z : ev w z = 0 ↔ det3 w β δ*ev α z+det3 w δ α*ev β z+det3 w α β*ev δ z = 0 := by
    rw [← expand w δ α β z,mul_eq_zero,or_iff_right det]
  have h1 := (iff p).mp wp
  have h2 := (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n3 : det3 w α β ≠ 0 := fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y := (mul_eq_zero.mp h1).resolve_right bp
    have x := (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have kq : ev κ q = -ev α q := by linarith [sum q]
  refine ⟨_,_,_,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff bp n3]; linear_combination h1
  · rw [kq,div_eq_div_iff (neg_ne_zero.mpr aq) n3]; linear_combination h2
theorem ratio_inj (det : det3 κ α β ≠ 0) (ck : ∀ p ∈ K, ev κ p = 0) (b0 : ∀ p ∈ K, ev β p ≠ 0) :
    Set.InjOn (fun p => -ev α p/ev β p) K := fun p hp z hz e => by
  have b1 := b0 p hp
  have b2 := b0 z hz
  have e : -ev α p/ev β p = -ev α z/ev β z := e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t := ev β p/ev β z) det ?_ (div_mul_cancel₀ _ b2).symm (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem shift_inj (det : det3 κ α δ ≠ 0) (ck : ∀ p ∈ K, ev κ p = 0) (a0 : ∀ p ∈ K, ev α p ≠ 0) :
    Set.InjOn (fun p => ev δ p/ev α p) K := fun p hp z hz e => by
  have b1 := a0 p hp
  have b2 := a0 z hz
  have e : ev δ p/ev α p = ev δ z/ev α z := e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t := ev α p/ev α z) det (div_mul_cancel₀ _ b2).symm ?_ (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem prod_ratio {a b : Point → ℝ} (h : K.card = 7) : ∏ p ∈ K, -a p/b p = -((∏ p ∈ K, a p)/∏ p ∈ K, b p) := by
  have : ∏ p ∈ K, -a p = ∏ p ∈ K, (-1)*a p := prod_congr rfl fun p _ => by ring
  rw [prod_div_distrib,this,prod_mul_distrib,prod_const,h]
  ring
section
variable (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hu : Eqs X u) (hA : A ∈ D) (hB : B ∈ D)
  (hK : K ∈ D) (AB : A ≠ B) (BK : B ≠ K) (KA : K ≠ A) (ca : Carries α A) (cb : Carries β B) (ck : Carries κ K)
include d hA hK KA ca
theorem carrier_off : ∀ p ∈ K, ev α p ≠ 0 := fun _ hp =>
  ca.ne (d.seven A hA).1 (by rw [(d.seven A hA).2]; decide) ((d.seven K hK).1.sub hp)
    (disjoint_left.mp (d.apart K hK A hA KA) hp)
include cov hu hB AB BK cb ck
omit cov hu AB BK KA ca cb ck in
theorem prod_cyc : (∏ p ∈ K, -ev α p/ev β p)*(∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p) =
    -(cyc K A B κ α β/cyc K B A κ β α) := by
  rw [prod_ratio (d.seven K hK).2,prod_ratio (d.seven A hA).2,prod_ratio (d.seven B hB).2]
  unfold cyc
  rw [show (∏ p ∈ K, ev β p)*(∏ p ∈ B, ev α p)*(∏ p ∈ A, ev κ p) =
    (∏ p ∈ K, ev β p)*(∏ p ∈ A, ev κ p)*(∏ p ∈ B, ev α p) by ring,← div_mul_div_comm,← div_mul_div_comm]
  ring
theorem mul_back (det : det3 κ α β ≠ 0) : ∀ y ∈ K, Back S K y ↔ ∃ x ∈ K, -ev α y/ev β y*
    ((∏ p ∈ K, -ev α p/ev β p)*(∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p)) = -ev α x/ev β x := by
  intro y hy
  rw [d.back_iff cov hK hy hu hA hB KA.symm BK AB ck ca cb det,
    prod_cyc d hA hB hK]
  have b0 := carrier_off d hB hK BK.symm cb
  have c0 : cyc K B A κ β α ≠ 0 := cyc_ne b0 (carrier_off d hA hB AB.symm ca) (carrier_off d hK hA KA.symm ck)
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have e : -ev α y/ev β y*-(cyc K A B κ α β/cyc K B A κ β α) =
      (ev α y*cyc K A B κ α β)/(ev β y*cyc K B A κ β α) := by rw [← div_mul_div_comm]; ring
  rw [e,div_eq_div_iff (mul_ne_zero (b0 y hy) c0) (b0 x hx)]
  constructor <;> intro h <;> linarith
theorem mul_const (det : det3 κ α β ≠ 0) :
    (∏ p ∈ K, -ev α p/ev β p)*(∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p) ≠ 1 := by
  rw [prod_cyc d hA hB hK]
  have c0 : cyc K B A κ β α ≠ 0 := cyc_ne (carrier_off d hB hK BK.symm cb) (carrier_off d hA hB AB.symm ca)
    (carrier_off d hK hA KA.symm ck)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [(d.seven K hK).2]; decide)
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have := (d.frame cov hK hx hA hB KA.symm BK AB ex).const_ne hx hu ck ca cb det
  intro e
  apply this
  have : cyc K A B κ α β/cyc K B A κ β α = -1 := by linarith
  rw [div_eq_iff c0] at this
  linarith
omit cov in
theorem mul_on (det : det3 κ α β ≠ 0) : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ K,
    -ev β p/ev κ p*(-ev κ q/ev α q)*(-ev α r/ev β r) = 1 ↔ ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M ∧ r ∈ M := by
  intro p hp q hq r hr
  have b0 := carrier_off d hB hK BK.symm cb r hr
  have key {M} (lM : IsLine X M) (pM : p ∈ M) (qM : q ∈ M) :
      -ev β p/ev κ p*(-ev κ q/ev α q)*(-ev α r/ev β r) = 1 ↔ r ∈ M := by
    have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
    obtain ⟨x1,x2,x3,n1,n3,e1,e2,iff⟩ := mul_line det (hu.carries lM).1 (w pM) (w qM) (ca.2 p hp) (cb.2 q hq)
      (carrier_off d hB hA AB cb p hp) (carrier_off d hK hA KA.symm ck p hp) (carrier_off d hA hB AB.symm ca q hq)
    rw [← hu.ev_zero lM ((d.seven K hK).1.sub hr),iff,e1,e2,ck.2 r hr]
    have : x1/x3*(x2/x1)*(-ev α r/ev β r) = -(x2*ev α r)/(x3*ev β r) := by field_simp
    rw [this,div_eq_one_iff_eq (mul_ne_zero n3 b0)]
    constructor <;> intro h <;> linarith
  constructor
  · intro e
    obtain ⟨M,lM,pM,qM⟩ := line_through ((d.seven A hA).1.sub hp) ((d.seven B hB).1.sub hq)
      fun e => disjoint_left.mp (d.apart A hA B hB AB) hp (e ▸ hq)
    exact ⟨M,lM,pM,qM,(key lM pM qM).mp e⟩
  · rintro ⟨M,lM,pM,qM,rM⟩
    exact (key lM pM qM).mpr rM
theorem mul_chart (det : det3 κ α β ≠ 0) : Chart X D S (fun a b c => a*b*c = 1)
    (fun x y => y*((∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p)*(∏ p ∈ K, -ev α p/ev β p)) = x) A B K
    (fun p => -ev β p/ev κ p) (fun p => -ev κ p/ev α p) fun p => -ev α p/ev β p := by
  have r1 : det3 α β κ ≠ 0 := by have : det3 α β κ = det3 κ α β := by unfold det3; ring
                                 rwa [this]
  have r2 : det3 β κ α ≠ 0 := by have : det3 β κ α = det3 κ α β := by unfold det3; ring
                                 rwa [this]
  refine ⟨⟨hA,hB,hK⟩,⟨AB,BK,KA⟩,⟨ratio_inj r1 ca.2 (carrier_off d hK hA KA.symm ck),
    ratio_inj r2 cb.2 (carrier_off d hA hB AB.symm ca),ratio_inj det ck.2 (carrier_off d hB hK BK.symm cb)⟩,
    mul_on d hu hA hB hK AB BK KA ca cb ck det,⟨?_,?_,?_⟩,fun a b c => by rw [show b*c*a = a*b*c by ring]⟩
  · exact mul_back d cov hu hB hK hA BK KA AB cb ck ca r1
  · intro y hy
    rw [mul_back d cov hu hK hA hB KA AB BK ck ca cb r2 y hy,mul_rotate (∏ p ∈ A, -ev β p/ev κ p)]
  · intro y hy
    rw [mul_back d cov hu hA hB hK AB BK KA ca cb ck det y hy,← mul_rotate (∏ p ∈ K, -ev α p/ev β p)]
theorem add_back (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 κ α δ ≠ 0) : ∀ y ∈ K, Back S K y ↔
    ∃ x ∈ K, ev δ y/ev α y+((∑ p ∈ K, ev δ p/ev α p)+(∑ p ∈ A, ev δ p/ev β p)+∑ p ∈ B, ev δ p/ev κ p) =
      ev δ x/ev α x := by
  intro y hy
  rw [d.back_add_iff cov hK hy hu hA hB KA.symm BK AB ck ca cb sum det]
  unfold cyc_add
  exact exists_congr fun x => and_congr_right fun _ => ⟨fun h => by linarith,fun h => by linarith⟩
theorem add_const (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 κ α δ ≠ 0) :
    (∑ p ∈ K, ev δ p/ev α p)+(∑ p ∈ A, ev δ p/ev β p)+(∑ p ∈ B, ev δ p/ev κ p) ≠ 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [(d.seven K hK).2]; decide)
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  exact (d.frame cov hK hx hA hB KA.symm BK AB ex).const_add_ne hx hu ck ca cb sum det
omit cov BK in
theorem add_on (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 δ α β ≠ 0) : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ K,
    ev δ p/ev β p+ev δ q/ev κ q+ev δ r/ev α r = 0 ↔ ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M ∧ r ∈ M := by
  intro p hp q hq r hr
  have a0 := carrier_off d hA hK KA ca r hr
  have key {M} (lM : IsLine X M) (pM : p ∈ M) (qM : q ∈ M) :
      ev δ p/ev β p+ev δ q/ev κ q+ev δ r/ev α r = 0 ↔ r ∈ M := by
    have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
    obtain ⟨y1,y2,y3,n3,e1,e2,iff⟩ := add_line det sum (hu.carries lM).1 (w pM) (w qM) (ca.2 p hp) (cb.2 q hq)
      (carrier_off d hB hA AB cb p hp) (carrier_off d hA hB AB.symm ca q hq)
    have br : ev β r = -ev α r := by linarith [sum r,ck.2 r hr]
    rw [← hu.ev_zero lM ((d.seven K hK).1.sub hr),iff,e1,e2,br]
    have : -y2/y3+y1/y3+ev δ r/ev α r = (y1*ev α r+y2*-ev α r+y3*ev δ r)/(y3*ev α r) := by field_simp; ring
    rw [this,div_eq_zero_iff,or_iff_left (mul_ne_zero n3 a0)]
  constructor
  · intro e
    obtain ⟨M,lM,pM,qM⟩ := line_through ((d.seven A hA).1.sub hp) ((d.seven B hB).1.sub hq)
      fun e => disjoint_left.mp (d.apart A hA B hB AB) hp (e ▸ hq)
    exact ⟨M,lM,pM,qM,(key lM pM qM).mp e⟩
  · rintro ⟨M,lM,pM,qM,rM⟩
    exact (key lM pM qM).mpr rM
omit d cov hu hA hB hK AB BK KA ca cb ck in
theorem det_sum (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (δ : Equation) :
    det3 α β δ = det3 κ α δ ∧ det3 β κ δ = det3 κ α δ ∧ det3 δ α β = det3 κ α δ := by
  have a := sum (0,0)
  have b := sum (1,0)
  have c := sum (0,1)
  unfold ev at a b c
  norm_num at a b c
  have k1 : κ.1 = -α.1-β.1 := by linarith
  have k2 : κ.2.1 = -α.2.1-β.2.1 := by linarith
  have k3 : κ.2.2 = -α.2.2-β.2.2 := by linarith
  unfold det3
  rw [k1,k2,k3]
  refine ⟨?_,?_,?_⟩ <;> ring
theorem add_chart (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 κ α δ ≠ 0) :
    Chart X D S (fun a b c => a+b+c = 0)
    (fun x y => y+((∑ p ∈ A, ev δ p/ev β p)+(∑ p ∈ B, ev δ p/ev κ p)+(∑ p ∈ K, ev δ p/ev α p)) = x) A B K
    (fun p => ev δ p/ev β p) (fun p => ev δ p/ev κ p) fun p => ev δ p/ev α p := by
  obtain ⟨e1,e2,e3⟩ := det_sum sum δ
  have r1 := e1 ▸ det
  have r2 := e2 ▸ det
  have r3 := e3 ▸ det
  refine ⟨⟨hA,hB,hK⟩,⟨AB,BK,KA⟩,⟨shift_inj r1 ca.2 (carrier_off d hB hA AB cb),
    shift_inj r2 cb.2 (carrier_off d hK hB BK ck),shift_inj det ck.2 (carrier_off d hA hK KA ca)⟩,
    add_on d hu hA hB hK AB KA ca cb ck sum r3,⟨?_,?_,?_⟩,fun a b c => by rw [show b+c+a = a+b+c by ring]⟩
  · exact add_back d cov hu hB hK hA BK KA AB cb ck ca (fun p => by linarith [sum p]) r1
  · intro y hy
    rw [add_back d cov hu hK hA hB KA AB BK ck ca cb (fun p => by linarith [sum p]) r2 y hy,
      add_rotate (∑ p ∈ A, ev δ p/ev β p)]
  · intro y hy
    rw [add_back d cov hu hA hB hK AB BK KA ca cb ck sum det y hy,← add_rotate (∑ p ∈ K, ev δ p/ev α p)]
end
end
end OMA.S_g_gasca_maeztu_7
end

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

variable {X A B C : Finset Point} {D : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)} {T : ℝ → ℝ → ℝ → Prop} {Sh : ℝ → ℝ → Prop}
    {f g k : Point → ℝ}

/-- A single chart preserves counts and, crucially, the common transversal. -/
theorem Chart.transfer (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D)
    (φ : Point → Point) (P : Point → Prop) (R : ℝ → ℝ → Point → Prop)
    (inj : Set.InjOn φ ↑(X \ D.biUnion id))
    (ok : ∀ p ∈ X \ D.biUnion id, P (φ p))
    (on : ∀ z ∈ X \ D.biUnion id, ∀ M, IsLine X M → z ∈ M → ∀ p ∈ A, p ∈ M →
      ∀ q ∈ B, q ∈ M → R (f p) (g q) (φ z))
    (cfg :
      let W := X \ D.biUnion id
      let Z := W.filter fun p => 5 ≤ (through3 X D p).card
      4 ≤ Z.card ∨ ∃ p ∈ Z, ∃ q ∈ Z, ∃ v ∈ W, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧
        3 ≤ (through3 X D v).card ∧ ∃ M ∈ through3 X D p, q ∈ M ∧ v ∈ M) :
    let U := fun p => (A.image f ×ˢ B.image g).filter fun t => (∃ w ∈ C.image k, T t.1 t.2 w) ∧ R t.1 t.2 p
    ((∃ Q : Finset Point, 4 ≤ Q.card ∧ ∀ p ∈ Q, P p ∧ 5 ≤ (U p).card) ∨
      ∃ p q v, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ P p ∧ P q ∧ P v ∧
        5 ≤ (U p).card ∧ 5 ≤ (U q).card ∧ 3 ≤ (U v).card ∧ ∃ t, t ∈ U p ∧ t ∈ U q ∧ t ∈ U v) := by
  intro U
  let W := X \ D.biUnion id
  let Z := W.filter fun p => 5 ≤ (through3 X D p).card
  have count (z) (hz : z ∈ W) : (through3 X D z).card ≤ (U (φ z)).card :=
    c.point d (R := fun a b => R a b (φ z)) (on z hz)
  rcases cfg with many | ⟨p,hp,q,hq,v,hv,pq,pv,qv,v3,M,hM,qM,vM⟩
  · refine Or.inl ⟨Z.image φ,?_,?_⟩
    · rw [card_image_of_injOn (inj.mono (show (↑Z : Set Point) ⊆ ↑W from fun z hz => (mem_filter.mp hz).1))]
      exact many
    · intro p h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨zw,high⟩ := mem_filter.mp hz
      exact ⟨ok z zw, high.trans (count z zw)⟩
  obtain ⟨pw,p5⟩ := mem_filter.mp hp
  obtain ⟨qw,q5⟩ := mem_filter.mp hq
  obtain ⟨lM,pM,hits⟩ := mem_through3.mp hM
  obtain ⟨a,aM,aA⟩ := not_disjoint_iff.mp (hits A c.mem.1)
  obtain ⟨b,bM,bB⟩ := not_disjoint_iff.mp (hits B c.mem.2.1)
  obtain ⟨r,rM,rC⟩ := not_disjoint_iff.mp (hits C c.mem.2.2)
  have common (z) (hz : z ∈ W) (zM : z ∈ M) : (f a,g b) ∈ U (φ z) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f aA,mem_image_of_mem g bB⟩,
      ⟨_,mem_image_of_mem k rC,(c.on a aA b bB r rC).mpr ⟨M,lM,aM,bM,rM⟩⟩,
      on z hz M lM zM a aA aM b bB bM⟩
  exact Or.inr ⟨φ p, φ q, φ v, fun e => pq (inj pw qw e), fun e => pv (inj pw hv e),
    fun e => qv (inj qw hv e), ok p pw, ok q qw, ok v hv,
    p5.trans (count p pw), q5.trans (count q qw), v3.trans (count v hv),
    _, common p pw pM, common q qw qM, common v hv vM⟩

theorem CarrierNumbers.unpack {A B C : Finset ℝ} {s : ℝ → ℝ}
    (n : CarrierNumbers T (fun x y => s y = x) A B C) :
    let d := fun A B C : Finset ℝ =>
      let r := fun a => (B.filter fun b => ∃ c ∈ C, T a b c).card
      A.card=7 ∧ (∀ a ∈ A, 3 ≤ r a) ∧ ∑ a ∈ A, (6+(if ∃ x ∈ A, s a=x then 1 else 0)-r a) ≤ 9
    d A B C ∧ d B C A ∧ d C A B :=
  ⟨⟨n.seven.1,n.three.1,n.nine.1⟩,⟨n.seven.2.1,n.three.2.1,n.nine.2.1⟩,n.seven.2.2,n.three.2.2,n.nine.2.2⟩

end
end OMA.S_g_gasca_maeztu_7
open OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro X line D size seven apart T budget cfg
  obtain ⟨S,cov,bd⟩ := budget
  have d : SevenTriple X D := ⟨size,seven,apart⟩
  have cov : ∀ x ∈ X, IsCover X x (S x) := cov
  have low : ∀ L ∈ D, ∀ y ∈ L, 3 ≤ (through3 X D y).card := fun L hL => (bd L hL).1
  have nine : ∀ L ∈ D, defect X D S L ≤ 9 := by
    intro L hL
    refine le_trans ?_ ((bd L hL).2)
    unfold defect Back
    refine sum_le_sum fun y _ => ?_
    split_ifs <;> exact le_rfl
  clear bd
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨A,B,K,AB,AK,BK,rfl⟩ := card_eq_three.mp d.size
  have hA : A ∈ ({A,B,K} : Finset (Finset Point)) := by simp
  have hB : B ∈ ({A,B,K} : Finset (Finset Point)) := by simp
  have hK : K ∈ ({A,B,K} : Finset (Finset Point)) := by simp
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [(d.seven K hK).2]; decide)
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have ck := hu.carries (d.seven K hK).1
  obtain ⟨α,β,ca,cb,pos⟩ := (d.frame cov hK hx hA hB AK BK AB ex).normal hu ck
  set κ := u K

  let D := ({A,B,K} : Finset (Finset Point))
  have node {L ρ} (hL : L ∈ D) (c : Carries ρ L) (p : Point) (hp : p ∈ X \ D.biUnion id) :
      ev ρ p ≠ 0 :=
    c.ne (d.seven L hL).1 (by rw [(d.seven L hL).2]; decide) (mem_sdiff.mp hp).1
      (fun z => (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨L,hL,z⟩))
  rcases pos with det | sum
  · have c := mul_chart d cov hu hA hB hK AB BK AK.symm ca cb ck det
    have nz {L : Finset Point} {a b : Point → ℝ} (ha : ∀ p ∈ L, a p ≠ 0) (hb : ∀ p ∈ L, b p ≠ 0) :
        (0:ℝ) ∉ L.image fun p => -a p/b p := fun m => by
      obtain ⟨p,hp,e⟩ := mem_image.mp m
      exact div_ne_zero (neg_ne_zero.mpr (ha p hp)) (hb p hp) e

    let f := fun p => -ev β p/ev κ p
    let g := fun p => -ev κ p/ev α p
    let k := fun p => -ev α p/ev β p
    let m := (∏ a ∈ A.image f, a)*(∏ b ∈ B.image g, b)*∏ r ∈ K.image k, r
    have sm : m = (∏ p ∈ A, f p)*(∏ p ∈ B, g p)*∏ p ∈ K, k p := by
      unfold m
      rw [prod_image c.inj.1,prod_image c.inj.2.1,prod_image c.inj.2.2]
    have N : CarrierNumbers (fun a b r => a*b*r = 1) (fun x y => y*m = x) (A.image f) (B.image g) (K.image k) :=
      by rw [sm]; exact c.numbers d low nine
    obtain ⟨aa,bb,kk⟩ := N.unpack (s := (· * m))
    refine ⟨A.image f,B.image g,K.image k,Or.inl ⟨
      nz (carrier_off d hB hA AB cb) (carrier_off d hK hA AK ck),
      nz (carrier_off d hK hB BK ck) (carrier_off d hA hB AB.symm ca),
      nz (carrier_off d hA hK AK.symm ca) (carrier_off d hB hK BK.symm cb),?_,aa,bb,kk,
      c.transfer d (fun p => (ev β p/ev α p,ev κ p/ev α p)) (fun p => p.1*p.2 ≠ 0)
        (fun a b p => a*b+a*p.2+p.1 = 0) ?_ ?_ ?_ cfg⟩⟩
    · change m ≠ 1
      rw [sm]
      have := mul_const d cov hu hA hB hK AB BK AK.symm ca cb ck det
      rwa [mul_rotate] at this
    · intro p hp q hq e
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      have a1 := node hA ca p hp
      have a2 := node hA ca q hq
      rw [div_eq_div_iff a1 a2] at e1 e2
      refine same_point (t := ev α p/ev α q) det (div_mul_cancel₀ _ a2).symm ?_ ?_ <;>
      · field_simp
        linarith
    · intro p hp
      have a0 := node hA ca p hp
      exact mul_ne_zero (div_ne_zero (node hB cb p hp) a0) (div_ne_zero (node hK ck p hp) a0)
    · intro z hz M lM zM a ha aM b hb bM
      have a0 := node hA ca z hz
      have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
      obtain ⟨x1,x2,x3,n1,n3,e1,e2,iff⟩ := mul_line det (hu.carries lM).1 (w aM) (w bM) (ca.2 a ha) (cb.2 b hb)
        (carrier_off d hB hA AB cb a ha) (carrier_off d hK hA AK ck a ha) (carrier_off d hA hB AB.symm ca b hb)
      have := (iff _).mp (w zM)
      show -ev β a/ev κ a*(-ev κ b/ev α b)+-ev β a/ev κ a*_+_ = 0
      rw [e1,e2]
      field_simp
      linarith
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by rw [(d.seven A hA).2]; decide)
    obtain ⟨δ,det⟩ := exists_third (ck.2 x hx) (carrier_off d hA hK AK.symm ca x hx) (carrier_off d hK hA AK ck y hy)
    have c := add_chart d cov hu hA hB hK AB BK AK.symm ca cb ck sum det
    have r3 := (det_sum sum δ).2.2 ▸ det

    let f := fun p => ev δ p/ev β p
    let g := fun p => ev δ p/ev κ p
    let k := fun p => ev δ p/ev α p
    let m := (∑ a ∈ A.image f, a)+(∑ b ∈ B.image g, b)+∑ r ∈ K.image k, r
    have sm : m = (∑ p ∈ A, f p)+(∑ p ∈ B, g p)+∑ p ∈ K, k p := by
      unfold m
      rw [sum_image c.inj.1,sum_image c.inj.2.1,sum_image c.inj.2.2]
    have N : CarrierNumbers (fun a b r => a+b+r = 0) (fun x y => y+m = x) (A.image f) (B.image g) (K.image k) :=
      by rw [sm]; exact c.numbers d low nine
    obtain ⟨aa,bb,kk⟩ := N.unpack (s := (· + m))
    refine ⟨A.image f,B.image g,K.image k,Or.inr ⟨?_,aa,bb,kk,
      c.transfer d (fun p => (ev β p/ev α p,ev δ p/ev α p)) (fun p => p.1 ≠ 0 ∧ p.1 ≠ -1)
        (fun a b p => b-a*p.1+p.2 = 0) ?_ ?_ ?_ cfg⟩⟩
    · change m ≠ 0
      rw [sm]
      have := add_const d cov hu hA hB hK AB BK AK.symm ca cb ck sum det
      rwa [add_rotate] at this
    · intro p hp q hq e
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      have a1 := node hA ca p hp
      have a2 := node hA ca q hq
      rw [div_eq_div_iff a1 a2] at e1 e2
      refine same_point (t := ev α p/ev α q) r3 (div_mul_cancel₀ _ a2).symm ?_ ?_ <;>
      · field_simp
        linarith
    · intro p hp
      have a0 := node hA ca p hp
      refine ⟨div_ne_zero (node hB cb p hp) a0,fun e => node hK ck p hp ?_⟩
      have e : ev β p/ev α p = -1 := e
      rw [div_eq_iff a0] at e
      linarith [sum p]
    · intro z hz M lM zM a ha aM b hb bM
      have a0 := node hA ca z hz
      have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
      obtain ⟨y1,y2,y3,n3,e1,e2,iff⟩ := add_line r3 sum (hu.carries lM).1 (w aM) (w bM) (ca.2 a ha) (cb.2 b hb)
        (carrier_off d hB hA AB cb a ha) (carrier_off d hA hB AB.symm ca b hb)
      have := (iff _).mp (w zM)
      show ev δ b/ev κ b-ev δ a/ev β a*_+_ = 0
      rw [e1,e2]
      field_simp
      linarith
