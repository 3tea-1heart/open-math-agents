import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3
import Mathlib

-- Reduction random-cluster-connectivity-positive-correlation.R3.H3.R1 of step random-cluster-connectivity-positive-correlation.R3.H3
-- Credit: @Magicalliuning, AI-assisted with OpenAI Codex (GPT-6).
-- Parent by @SimonkingCat. Two-port method including LTS #2245902.
-- Finite-link mirror proof and its general statement:
-- https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/2a609f2f865a641ffdd43a3a605f6f63b729c3fc/increments/rc/mirror
/-!
H1 is a finite gluing calculation. J is the mass where inserting ab
newly connects c and d. Put A = JZ, D = A + (1-q)(PS-LZ).
Two copies joined at c and d give A' ≤ (1+t)^2 t^2 A^2 and
D' = (1+t)^2 t^2 D^2. The exterior connection masses are equal.

H2 only asks for an asymptotic upper bound on D relative to A on
graphs built out of copies of one fixed cubic bipartite block.
The cross edges form a matching, respecting vertex labels and
avoiding the exterior probes. For any r > 1 the allowed factor is
r to the number of copies. It suffices to find one positive doubling depth for each block and r.
Cross edges use at most four labels. A proper two-coloring persists.
The activity parameter t is chosen BEFORE the block and all marks.

A violation on one block gives D > r A for some r > 1. Repeated
mirroring then contradicts H2. The proof never divides by J.
-/
namespace OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

def H1 : Prop :=
  ∀ (q t : ℝ), 0 < q → q < 1 → 0 < t →
  let read := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)
  ∀ (V : Type) [fv : Fintype V] (G : SimpleGraph V) (a b c d : V),
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  ∃ W : SimpleGraph (V ⊕ V),
    (∀ u v, W.Adj (.inl u) (.inl v) ↔ G.Adj u v) ∧
    (∀ u v, W.Adj (.inr u) (.inr v) ↔ G.Adj u v) ∧
    (∀ u v, W.Adj (.inl u) (.inr v) ↔ u = v ∧ (u = c ∨ u = d)) ∧
    let x := read V fv G a b c d
    let y := read (V ⊕ V) inferInstance W (.inl a) (.inl b) (.inr a) (.inr b)
    let h := (1+t)^2 * t^2
    y.1 ≤ h*x.1^2 ∧ y.2.1 = h*x.2.1^2 ∧ y.2.2.1 = y.2.2.2

def H2 : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∃ g : ℕ, ∀ N : ℕ, ∃ T : ℕ, N < T ∧
  let t : ℝ := T
  let read := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)
  ∀ (m : ℕ) (B : SimpleGraph (Fin m)),
  (∀ v, Nat.card {u // B.Adj v u} = 3) →
  (∃ b : Fin m → Bool, ∀ u v, B.Adj u v → b u ≠ b v) →
  (∀ v (p : B.Walk v v), p.IsCycle → g ≤ p.length) →
  ∀ r : ℝ, 1 < r → ∃ n : ℕ, 0 < n ∧
  ∀ (I V : Type) [Fintype I] [fv : Fintype V] (G : SimpleGraph V)
    (i : V → I) (v : V → Fin m) (a b c d : V),
  Fintype.card I = 2^n →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  (Function.Bijective (fun x => (i x, v x))) →
  (∀ x y, i x = i y → (G.Adj x y ↔ B.Adj (v x) (v y))) →
  (∀ x y, G.Adj x y → i x ≠ i y → v x = v y) →
  (∀ x y w, G.Adj x y → G.Adj x w → i x ≠ i y → i x ≠ i w → y = w) →
  (∀ x y, x ∈ ({a,b,c,d} : Finset V) → G.Adj x y → i x = i y) →
  (∃ A : Finset (Fin m), A.card ≤ 4 ∧ ∀ x y, G.Adj x y → i x ≠ i y → v x ∈ A) →
  (∃ f : V → Bool, ∀ x y, G.Adj x y → f x ≠ f y) →
  i a = i b → i c = i d → i a ≠ i c → v a = v c → v b = v d →
  let x := read V fv G a b c d
  x.2.2.1 = x.2.2.2 → x.2.1 ≤ r^(Fintype.card I) * x.1

lemma step_scalar {a d a' d' h r : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hr : 0 < r) (hb : r*a < d) (hs : a' ≤ h*a^2) (he : d' = h*d^2) :
    (r*r)*a' < d' := by
  have hp : 0 ≤ r*a := mul_nonneg hr.le ha
  calc
    _ ≤ (r*r)*(h*a^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = h*(r*a)^2 := by ring
    _ < h*d^2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb hp (by decide)) hh
    _ = d' := he.symm

lemma bit_color {V : Type} (G : SimpleGraph V) (W : SimpleGraph (V ⊕ V)) (c d : V)
    (hl : ∀ u v, W.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (hr : ∀ u v, W.Adj (.inr u) (.inr v) ↔ G.Adj u v)
    (hx : ∀ u v, W.Adj (.inl u) (.inr v) ↔ u = v ∧ (u = c ∨ u = d))
    (h : ∃ f : V → Bool, ∀ x y, G.Adj x y → f x ≠ f y) :
    ∃ f : V ⊕ V → Bool, ∀ x y, W.Adj x y → f x ≠ f y := by
  obtain ⟨f,hf⟩ := h
  refine ⟨Sum.elim f (fun x => !(f x)),?_⟩
  rintro (x|x) (y|y) hxy
  · exact hf x y ((hl x y).mp hxy)
  · have he := ((hx x y).mp hxy).1
    subst y; simp
  · have he := ((hx y x).mp hxy.symm).1
    subst y; simp
  · simpa using hf x y ((hr x y).mp hxy)

lemma matching {V I : Type} (G : SimpleGraph V) (W : SimpleGraph (V ⊕ V)) (i : V → I)
    (a b c d : V)
    (hl : ∀ u v, W.Adj (.inl u) (.inl v) ↔ G.Adj u v)
    (hr : ∀ u v, W.Adj (.inr u) (.inr v) ↔ G.Adj u v)
    (hx : ∀ u v, W.Adj (.inl u) (.inr v) ↔ u = v ∧ (u = c ∨ u = d))
    (hm : ∀ x y w, G.Adj x y → G.Adj x w → i x ≠ i y → i x ≠ i w → y = w)
    (hf : ∀ x y, x ∈ ({a,b,c,d} : Finset V) → G.Adj x y → i x = i y) :
    let j := Sum.map i i
    ∀ x y w, W.Adj x y → W.Adj x w → j x ≠ j y → j x ≠ j w → y = w := by
  have out (x y : V) (h : W.Adj (.inr x) (.inl y)) : x = y ∧ (x = c ∨ x = d) := by
    obtain ⟨rfl,ho⟩ := (hx _ _).mp h.symm
    exact ⟨rfl,ho⟩
  have inside (x y : V) (h : x = c ∨ x = d) (hxy : G.Adj x y) : i x = i y :=
    hf _ _ (by simp; tauto) hxy
  intro j
  rintro (x|x) (y|y) (w|w) hy hw hiy hiw <;>
    simp only [j,Sum.map_inl,Sum.map_inr,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  · exact hm _ _ _ ((hl _ _).mp hy) ((hl _ _).mp hw) hiy hiw
  · exact False.elim (hiy (inside _ _ ((hx _ _).mp hw).2 ((hl _ _).mp hy)))
  · exact False.elim (hiw (inside _ _ ((hx _ _).mp hy).2 ((hl _ _).mp hw)))
  · exact ((hx _ _).mp hy).1.symm.trans ((hx _ _).mp hw).1
  · exact (out _ _ hy).1.symm.trans (out _ _ hw).1
  · exact False.elim (hiw (inside _ _ (out _ _ hy).2 ((hr _ _).mp hw)))
  · exact False.elim (hiy (inside _ _ (out _ _ hw).2 ((hr _ _).mp hy)))
  · exact hm _ _ _ ((hr _ _).mp hy) ((hr _ _).mp hw) hiy hiw

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R3.H3 := by
  intro glue bound q hq hq1 ε hε
  obtain ⟨g,hg⟩ := bound q hq hq1
  refine ⟨g,fun N => ?_⟩
  obtain ⟨T,hT,hbound⟩ := hg N
  refine ⟨T,hT,?_⟩
  let t : ℝ := T
  have ht : 0 < t := by unfold t; exact_mod_cast (Nat.zero_le N).trans_lt hT
  let read := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)
  have nn (V : Type) (fv : Fintype V) (G : SimpleGraph V) (a b c d : V) :
      0 ≤ (read V fv G a b c d).1 := by
    have aux (E : Finset (Sym2 V) → Prop) : 0 ≤ partitionSum G q (fun _ => q*t) E :=
      sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hq.le _)
        (prod_nonneg fun _ _ => (mul_pos hq ht).le))
    exact mul_nonneg (aux _) (aux _)
  intro m B reg bip gir u v w z uv uw uz vw vz wz
  let A : Finset (Fin m) := {u,v,w,z}
  have hA : A.card ≤ 4 := by
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))))
  let x₀ := read (Fin m) inferInstance B u v w z
  have hle : x₀.2.1 ≤ x₀.1 := by
    by_contra! hbad
    obtain ⟨r,hr,hbase⟩ : ∃ r : ℝ, 1 < r ∧ r*x₀.1 < x₀.2.1 := by
      by_contra! hn
      have h : Set.Ioi (1 : ℝ) ⊆ {r : ℝ | x₀.2.1 ≤ r*x₀.1} := fun r h => hn r h
      have := closure_minimal h (isClosed_le continuous_const (continuous_id.mul continuous_const))
        (show (1:ℝ) ∈ closure (Set.Ioi (1:ℝ)) by simp)
      exact hbad.not_ge (by simpa using this)
    obtain ⟨n,hn,hs⟩ := hbound m B reg bip gir r hr
    have build (k : ℕ) :
        ∃ (I V : Type) (_ : Fintype I) (fv : Fintype V) (G : SimpleGraph V)
          (i : V → I) (p : V → Fin m) (a b c d : V),
        Fintype.card I = 2^k ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Function.Bijective (fun x => (i x,p x)) ∧
        (∀ x y, i x = i y → (G.Adj x y ↔ B.Adj (p x) (p y))) ∧
        (∀ x y, G.Adj x y → i x ≠ i y → p x = p y) ∧
        (∀ x y z, G.Adj x y → G.Adj x z → i x ≠ i y → i x ≠ i z → y = z) ∧
        (∀ x y, x ∈ ({a,b,c,d} : Finset V) → G.Adj x y → i x = i y) ∧
        (∀ x y, G.Adj x y → i x ≠ i y → p x ∈ A) ∧
        (∀ x ∈ ({a,b,c,d} : Finset V), p x ∈ A) ∧
        (∃ f : V → Bool, ∀ x y, G.Adj x y → f x ≠ f y) ∧
        i a = i b ∧ i c = i d ∧
        (0 < k → i a ≠ i c ∧ p a = p c ∧ p b = p d ∧
          (read V fv G a b c d).2.2.1 = (read V fv G a b c d).2.2.2) ∧
        r^(Fintype.card I) * (read V fv G a b c d).1 < (read V fv G a b c d).2.1 := by
      induction k with
      | zero =>
        refine ⟨Unit,Fin m,inferInstance,inferInstance,B,fun _ => (),id,u,v,w,z,
          by simp,uv,uw,uz,vw,vz,wz,?_,fun _ _ _ => Iff.rfl,?_,?_,fun _ _ _ _ => rfl,
          ?_,?_,bip,rfl,rfl,?_,?_⟩
        · exact ⟨fun _ _ he => congrArg Prod.snd he,fun y => ⟨y.2,by cases y; rfl⟩⟩
        · exact fun _ _ _ h => False.elim (h rfl)
        · exact fun _ _ _ _ _ h => False.elim (h rfl)
        · exact fun _ _ _ h => False.elim (h rfl)
        · intro x h; simpa [A] using h
        · intro h; omega
        · simpa only [Fintype.card_unit, pow_one] using hbase
      | succ k ih =>
        obtain ⟨I,V,fi,fv,G,i,p,a,b,c,d,hk,ab,ac,ad,bc,bd,cd,bij,base,cross,mat,free,
          label,marks,color,ia,_,_,gap⟩ := ih
        obtain ⟨W,hl,hr',hx,hs',hd',he'⟩ := glue q t hq hq1 ht V G a b c d ab ac ad bc bd cd
        let j := Sum.map i i
        let s := Sum.elim p p
        refine ⟨I ⊕ I,V ⊕ V,inferInstance,inferInstance,W,j,s,.inl a,.inl b,.inr a,.inr b,
          ?_,by simp [ab],by simp,by simp,by simp,by simp,by simp [ab],?_,?_,?_,
          matching G W i a b c d hl hr' hx mat free,?_,?_,?_,bit_color G W c d hl hr' hx color,
          congrArg Sum.inl ia,congrArg Sum.inr ia,fun _ => ⟨by simp [j],rfl,rfl,he'⟩,?_⟩
        · rw [Fintype.card_sum,hk,pow_succ]; omega
        · constructor
          · rintro (x|x) (y|y) e <;> simp [j,s] at e ⊢ <;>
              exact bij.1 (Prod.ext e.1 e.2)
          · rintro ⟨u|u,y⟩ <;> obtain ⟨x,hx'⟩ := bij.2 (u,y) <;>
              have h := Prod.mk.inj hx'
            · exact ⟨.inl x,by simp [j,s,h.1,h.2]⟩
            · exact ⟨.inr x,by simp [j,s,h.1,h.2]⟩
        · rintro (x|x) (y|y) h <;> simp [j,s] at h ⊢
          · exact (hl _ _).trans (base x y h)
          · exact (hr' _ _).trans (base x y h)
        · rintro (x|x) (y|y) h hne <;> simp [j,s] at hne ⊢
          · exact cross _ _ ((hl _ _).mp h) hne
          · exact congrArg p ((hx _ _).mp h).1
          · exact congrArg p ((hx _ _).mp h.symm).1.symm
          · exact cross _ _ ((hr' _ _).mp h) hne
        · rintro (x|x) (y|y) h hxy <;> simp [j] at h ⊢
          · exact free x y (by simp; tauto) ((hl _ _).mp hxy)
          · obtain ⟨rfl,h'⟩ := (hx _ _).mp hxy
            exact (show False from by clear * - h h' ac ad bc bd; grind)
          · obtain ⟨rfl,h'⟩ := (hx _ _).mp hxy.symm
            exact (show False from by clear * - h h' ac ad bc bd; grind)
          · exact free x y (by simp; tauto) ((hr' _ _).mp hxy)
        · rintro (x|x) (y|y) h hne <;> simp [j,s] at hne ⊢
          · exact label _ _ ((hl _ _).mp h) hne
          · exact marks x (by have hh := ((hx _ _).mp h).2; simp; tauto)
          · obtain ⟨rfl,hh⟩ := (hx _ _).mp h.symm
            exact marks _ (by simp; tauto)
          · exact label _ _ ((hr' _ _).mp h) hne
        · rintro (x|x) h <;> simp [s] at h ⊢ <;> exact marks x (by simp; tauto)
        · rw [Fintype.card_sum,pow_add]
          exact step_scalar (nn V fv G a b c d) (by positivity : 0 < (1+t)^2*t^2)
            (pow_pos (zero_lt_one.trans hr) _) gap hs' hd'
    obtain ⟨I,V,fi,fv,G,i,p,a,b,c,d,hk,ab,ac,ad,bc,bd,cd,bij,base,cross,mat,free,
      label,_,color,ia,ic,he,gap⟩ := build n
    obtain ⟨hic,hac,hbd,heq⟩ := he hn
    exact gap.not_ge (hs I V G i p a b c d hk ab ac ad bc bd cd bij base cross mat free
      ⟨A,hA,label⟩ color ia ic hic hac hbd heq)
  let M := partitionSum B q (fun _ => q*t)
  let X := connectivityEvent u v
  let Y := connectivityEvent w z
  let Z := M (fun _ => True)
  let P := M X
  let S := M Y
  let L := M (fun e => X e ∧ Y e)
  let A₀ := x₀.1
  change A₀ + (1-q)*(P*S-L*Z) ≤ A₀ at hle
  change P*S ≤ L*Z + ε*Z^2
  have hh : P*S-L*Z ≤ 0 := le_of_mul_le_mul_left
    (show (1-q)*(P*S-L*Z) ≤ (1-q)*0 by rw [mul_zero]; linarith only [hle]) (sub_pos.mpr hq1)
  linarith only [hh,mul_nonneg hε.le (sq_nonneg Z)]

end OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1
