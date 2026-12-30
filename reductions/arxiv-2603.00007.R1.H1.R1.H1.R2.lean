import OMAReductions.R_arxiv_2603_00007_R1_H1_R1
import Mathlib

/-!
# A residue bound with one exceptional factor

The target concerns Conjecture 1 of Wang (arXiv:2603.00007). We use the
standard lattice and number the factors starting at zero. For background
on the three-dimensional case see Malikiosis (arXiv:1001.3729).

Write a and b for the first two factors. If the first minimum is
strictly smaller than the second, residue_bound gives

    b * #(K ∩ ℤ^d) ≤ a * b^d.

In particular this proves the sharp product bound whenever the factors
after the first are equal. No divisibility of a by b is needed.

For a shortest vector w, color (x,t) by x - t w modulo b, where
t ranges over all residues. If a color repeats t, its two lattice
points differ by b times an integer multiple of w, by the second
minimum and primitivity. The segment between them contains a string
of points in all b shifts. Matching any other point to its shift
forces it onto the same line. This bounds the color by a using the
first minimum. A color without a repeated shift has size at most b.

The remaining hypotheses ask for witnesses inside a finite symmetric
set S containing all lattice points in its convex hull. An excess over
a proposed product forces i+1 independent points whose dilations by
half the i-th factor still belong to the hull. The search for these
points only uses S. The converse and equivalence lemmas check that
these witness problems introduce no additional conjectural strength.
-/

namespace OMA.R_arxiv_2603_00007_R1_H1_R1_H1_R2
open OMA.S_arxiv_2603_00007 OMA.R_arxiv_2603_00007_R1 OMA.R_arxiv_2603_00007_R1_H1_R1
open Set
open scoped Classical
variable {d : ℕ} {K : Set (Space d)}

def H1 : Prop :=
  ∀ (S : Set (Space 3)) (m : Fin 3 → ℕ), S.Finite →
    S = convexHull ℝ S ∩ (lattice (LinearEquiv.refl ℝ (Space 3))) →
    (0 : Space 3) ∈ S → (∀ x ∈ S, -x ∈ S) →
    (∃ v : Fin 3 → Space 3, LinearIndependent ℝ v ∧ ∀ j, v j ∈ S) →
    Antitone m → (∀ i, 3 ≤ m i) →
    m ⟨3-1,by omega⟩ < m ⟨1,by omega⟩ →
    (∏ i, m i) < S.ncard →
    ∃ (i : Fin 3) (v : Fin (i.val+1) → Space 3), LinearIndependent ℝ v ∧
      ∀ j, v j ∈ S ∧ ((m i:ℝ)/2) • v j ∈ convexHull ℝ S

def H2 : Prop :=
  ∀ (S : Set (Space 4)) (m : Fin 4 → ℕ), S.Finite →
    S = convexHull ℝ S ∩ (lattice (LinearEquiv.refl ℝ (Space 4))) →
    (0 : Space 4) ∈ S → (∀ x ∈ S, -x ∈ S) →
    (∃ v : Fin 4 → Space 4, LinearIndependent ℝ v ∧ ∀ j, v j ∈ S) →
    Antitone m → (∀ i, 3 ≤ m i) →
    m ⟨4-1,by omega⟩ < m ⟨1,by omega⟩ →
    (∏ i, m i) < S.ncard →
    ∃ (i : Fin 4) (v : Fin (i.val+1) → Space 4), LinearIndependent ℝ v ∧
      ∀ j, v j ∈ S ∧ ((m i:ℝ)/2) • v j ∈ convexHull ℝ S

lemma lat_sub {x y : Space d} (hx : x ∈ (lattice (LinearEquiv.refl ℝ (Space d)))) (hy : y ∈ (lattice (LinearEquiv.refl ℝ (Space d)))) : x-y ∈ (lattice (LinearEquiv.refl ℝ (Space d))) := by
  obtain ⟨u,rfl⟩ := (mem_stdLattice_iff _).mp hx
  obtain ⟨v,rfl⟩ := (mem_stdLattice_iff _).mp hy
  exact (mem_stdLattice_iff _).mpr ⟨u-v,by ext i; simp⟩

lemma lat_zsmul {x : Space d} (hx : x ∈ (lattice (LinearEquiv.refl ℝ (Space d)))) (k : ℤ) : (k : ℝ) • x ∈ (lattice (LinearEquiv.refl ℝ (Space d))) := by
  obtain ⟨u,rfl⟩ := (mem_stdLattice_iff _).mp hx
  exact (mem_stdLattice_iff _).mpr ⟨fun i => k*u i,by ext i; simp⟩

lemma primitive (hd : 0 < d) {w : Space d} (hw : w ≠ 0) (hl : w ∈ (lattice (LinearEquiv.refl ℝ (Space d))))
    {r : ℝ} (hr : 0 < r) (he : successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0,hd⟩ = r)
    (ha : ∃ x ∈ K, w = r • x) {t : ℝ} (ht : t • w ∈ (lattice (LinearEquiv.refl ℝ (Space d)))) :
    ∃ k : ℤ, t = k := by
  refine ⟨⌊t⌋,le_antisymm (le_of_not_gt ?_) (Int.floor_le _)⟩
  intro h
  have hp := sub_pos.mpr h
  have hh := lat_sub ht (lat_zsmul hl ⌊t⌋)
  rw [← sub_smul] at hh
  obtain ⟨x,hx,hwx⟩ := ha
  have hs := mins_zero_le_of_mem_scale hd (mul_pos hp hr) hh
    (smul_ne_zero hp.ne' hw) hx (by rw [hwx,mul_smul])
  rw [he] at hs
  exact hs.not_gt (mul_lt_of_lt_one_left hr (by linarith [Int.lt_floor_add_one t]))

lemma residues (d b : ℕ) :
    ∃ f : Space d → (Fin d → ZMod b),
      (∀ x ∈ (lattice (LinearEquiv.refl ℝ (Space d))), ∀ y ∈ (lattice (LinearEquiv.refl ℝ (Space d))), f x = f y → ∃ z ∈ (lattice (LinearEquiv.refl ℝ (Space d))), x-y = (b:ℝ) • z) ∧
      (∀ x ∈ (lattice (LinearEquiv.refl ℝ (Space d))), ∀ w ∈ (lattice (LinearEquiv.refl ℝ (Space d))), ∀ k : ℤ, f (x + (k:ℝ) • w) = f x + (k:ZMod b) • f w) := by
  let f := fun x : Space d => fun i => (⌊x i⌋ : ZMod b)
  refine ⟨f,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨u,rfl⟩ := (mem_stdLattice_iff _).mp hx
    obtain ⟨v,rfl⟩ := (mem_stdLattice_iff _).mp hy
    have hd (i : Fin d) : (b:ℤ) ∣ u i - v i := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      simpa [f] using congrFun he.symm i
    choose z hz using hd
    refine ⟨fun i => (z i:ℝ),(mem_stdLattice_iff _).mpr ⟨z,rfl⟩,?_⟩
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact_mod_cast hz i
  · intro x hx w hw k
    obtain ⟨u,rfl⟩ := (mem_stdLattice_iff _).mp hx
    obtain ⟨v,rfl⟩ := (mem_stdLattice_iff _).mp hw
    ext i
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.floor_intCast]
    rw [← Int.cast_mul,← Int.cast_add,Int.floor_intCast,Int.cast_add,Int.cast_mul]

lemma scaled_diff (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    {x y z : Space d} (hx : x ∈ K) (hy : y ∈ K)
    {b : ℕ} (hb : 0 < b) (he : x-y = (b:ℝ) • z) :
    ∃ u ∈ K, z = (2/(b:ℝ)) • u := by
  obtain ⟨u,hu,hh⟩ := add_scale_mem hc (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<1 by norm_num)
    (show ∃ t ∈ K, x = (1:ℝ) • t from ⟨x,hx,by simp⟩)
    (show ∃ t ∈ K, -y = (1:ℝ) • t from ⟨-y,hs _ hy,by simp⟩)
  rw [← sub_eq_add_neg,he,one_add_one_eq_two] at hh
  refine ⟨u,hu,?_⟩
  calc z = (b:ℝ)⁻¹ • (b:ℝ) • z := (inv_smul_smul₀ (by positivity : (b:ℝ) ≠ 0) _).symm
       _ = _ := by rw [hh,smul_smul,div_eq_inv_mul]

lemma aligned (hd : 1 < d) (hc : Convex ℝ K) (h0 : (0:Space d) ∈ K)
    {w : Space d} (hw : w ≠ 0) (hl : w ∈ (lattice (LinearEquiv.refl ℝ (Space d))))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : ∃ x ∈ K, w = r • x)
    (hmin : max r s < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨1,hd⟩)
    {z : Space d} (hz : z ∈ (lattice (LinearEquiv.refl ℝ (Space d)))) (hzk : ∃ x ∈ K, z = s • x) :
    ∃ c : ℝ, z = c • w := by
  let v : Fin 1 → Space d := fun _ => w
  by_cases h : z ∈ Submodule.span ℝ (range v)
  · rw [show range v = {w} by simp [v],Submodule.mem_span_singleton] at h
    exact h.imp fun _ he => he.symm
  have hi : LinearIndependent ℝ (Fin.cons z v) :=
    linearIndependent_finCons.mpr ⟨linearIndependent_unique_iff.mpr hw,h⟩
  exfalso
  apply hmin.not_ge
  apply csInf_le ⟨0, fun t ht => ht.1.le⟩
  refine ⟨hr.trans_le (le_max_left _ _),Fin.cons z v,hi,?_⟩
  refine Fin.cases ?_ (fun i => ?_)
  · exact ⟨hz,scale_mono_mem hc h0 hs (le_max_right _ _) hzk⟩
  · exact ⟨hl,scale_mono_mem hc h0 hr (le_max_left _ _) ha⟩

lemma pack {a b : ℕ} [NeZero a] [NeZero b] (hab : b ≤ a)
    (X : Finset (Space d)) (w : Space d) (f : Space d → (Fin d → ZMod b))
    (hper : Function.Injective fun t : ZMod b => t • f w)
    (hcol : ∀ x ∈ X, ∀ y ∈ X, f x = f y →
      ∃ k : ℤ, y-x = ((b:ℝ)*k) • w)
    (hfill : ∀ x ∈ X, ∀ y ∈ X, ∀ k : ℤ, 0 < k → y-x = ((b:ℝ)*k) • w →
      ∀ u : ZMod b, ∃ z ∈ X, f z = f x + u • f w ∧ ∃ j : ℤ, z-x = (j:ℝ) • w)
    (hshort : ∀ x ∈ X, ∀ y ∈ X, ∀ k : ℤ, y-x = ((a:ℝ)*k) • w → y=x) :
    X.card * b ≤ a * b^d := by
  let C := fun p : Space d × ZMod b => f p.1 - p.2 • f w
  let P := X ×ˢ (Finset.univ : Finset (ZMod b))
  have hp : P.card = X.card * b := by simp [P,ZMod.card]
  have hq : (Finset.univ : Finset (Fin d → ZMod b)).card = b^d := by
    simp [ZMod.card]
  rw [← hp,← hq]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=C) (fun _ _ => Finset.mem_univ _) a
  intro c _
  let A := P.filter fun p => C p = c
  have mem (p) (h : p ∈ A) : p.1 ∈ X ∧ f p.1 = c + p.2 • f w := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hm).1,sub_eq_iff_eq_add.mp he⟩
  have inj : InjOn Prod.fst (↑A : Set (Space d × ZMod b)) := by
    intro p hp q hq e
    apply Prod.ext e
    apply hper
    apply add_left_cancel (a:=c)
    rw [← (mem p hp).2,← (mem q hq).2,e]
  by_cases ht : InjOn Prod.snd (↑A : Set (Space d × ZMod b))
  · have hh := Finset.card_le_card_of_injOn (s:=A) (t:=Finset.univ) Prod.snd
      (fun _ _ => Finset.mem_univ _) ht
    simpa [ZMod.card] using hh.trans (by simpa [ZMod.card] using hab : _ ≤ a)
  have long : ∃ x ∈ A, ∃ y ∈ A, ∃ k : ℤ, 0 < k ∧ y.1-x.1 = ((b:ℝ)*k) • w := by
    unfold InjOn at ht
    push Not at ht
    obtain ⟨p,hp,q,hq,he,hn⟩ := ht
    have he' : f p.1 = f q.1 := by rw [(mem p hp).2,(mem q hq).2,he]
    obtain ⟨k,hk⟩ := hcol _ (mem p hp).1 _ (mem q hq).1 he'
    rcases lt_trichotomy 0 k with h|h|h
    · exact ⟨p,hp,q,hq,k,h,hk⟩
    · exact (hn (inj hp hq (sub_eq_zero.mp (by simpa [← h] using hk : q.1-p.1=0)).symm)).elim
    · refine ⟨q,hq,p,hp,-k,by omega,?_⟩
      rw [← neg_sub,hk,Int.cast_neg,mul_neg,neg_smul]
  obtain ⟨x,hx,y,hy,k,hk,e⟩ := long
  have line (p) (h : p ∈ A) : ∃ i : ℤ, p.1 - x.1 = (i:ℝ) • w := by
    obtain ⟨z,hz,he,j,hj⟩ := hfill _ (mem x hx).1 _ (mem y hy).1 k hk e (p.2-x.2)
    have he' : f z = f p.1 := by
      rw [he,(mem x hx).2,(mem p h).2,sub_smul]
      abel
    obtain ⟨r,hr⟩ := hcol _ hz _ (mem p h).1 he'
    refine ⟨b*r+j,?_⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,add_smul,← hr,← hj]
    abel
  choose! g hg using line
  have hi : InjOn (fun p => (g p : ZMod a)) (↑A : Set (Space d × ZMod b)) := by
    intro p hp q hq he
    obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    apply inj hp hq
    symm
    apply hshort _ (mem p hp).1 _ (mem q hq).1 r
    have he' : (g q : ℝ) - g p = (a:ℝ)*r := by exact_mod_cast hr
    rw [← he',sub_smul,← hg q hq,← hg p hp]
    abel
  have hh := Finset.card_le_card_of_injOn (s:=A) (t:=Finset.univ) _
    (fun _ _ => Finset.mem_univ _) hi
  simpa [ZMod.card] using hh

lemma residue_bound (hd : 1 < d)
    (hK : IsCompact K) (hc : Convex ℝ K) (hn : (interior K).Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K)
    {a b : ℕ} (hb : 0 < b) (hab : b ≤ a)
    (ha : 2/(a:ℝ) < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0,by omega⟩)
    (hb' : 2/(b:ℝ) < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨1,hd⟩)
    (hlt : successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0,by omega⟩ < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨1,hd⟩) :
    (K ∩ (lattice (LinearEquiv.refl ℝ (Space d)))).ncard * b ≤ a * b^d := by
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero a := ⟨(hb.trans_le hab).ne'⟩
  let i : Fin d := ⟨0,by omega⟩
  let r := successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i
  have hr : 0 < r := successiveMin_pos hK hc hn hs i
  obtain ⟨v,hv,hva⟩ := successiveMin_attained hK hc hn hs i
  let w := v 0
  have hw : w ≠ 0 := hv.ne_zero 0
  obtain ⟨hl,hwk⟩ := hva 0
  have prim : ∀ t : ℝ, t • w ∈ (lattice (LinearEquiv.refl ℝ (Space d))) → ∃ k : ℤ, t = k :=
    fun _ ht => primitive i.isLt hw hl hr rfl hwk ht
  obtain ⟨f,hf,ht⟩ := residues d b
  let S := K ∩ (lattice (LinearEquiv.refl ℝ (Space d)))
  have hfin : S.Finite := bounded_inter_stdLattice_finite hK.isBounded
  let X := hfin.toFinset
  have mem (x) : x ∈ X ↔ x ∈ K ∧ x ∈ (lattice (LinearEquiv.refl ℝ (Space d))) := hfin.mem_toFinset
  have h0 := zero_mem_of_symm hc hn hs
  have hc0 : (0:Space d) ∈ (lattice (LinearEquiv.refl ℝ (Space d))) := zero_mem_lattice _
  have hper : Function.Injective fun t : ZMod b => t • f w := by
    intro t u e
    have eq : f (((t.val:ℤ):ℝ) • w) = f (((u.val:ℤ):ℝ) • w) := by
      have h := ht 0 hc0 w hl (t.val:ℤ)
      have h' := ht 0 hc0 w hl (u.val:ℤ)
      simp only [zero_add,Int.cast_natCast,ZMod.natCast_zmod_val] at h h'
      simp only [Int.cast_natCast,h,h',e]
    obtain ⟨z,hz,hzz⟩ := hf _ (lat_zsmul hl _) _ (lat_zsmul hl _) eq
    let j : ℤ := t.val - (u.val:ℤ)
    have hj : (j:ℝ) • w = (b:ℝ) • z := by
      unfold j
      rw [Int.cast_sub,sub_smul]
      exact hzz
    have hdiv : ((j:ℝ) / b) • w = z := by
      rw [div_eq_inv_mul,mul_smul,hj,inv_smul_smul₀ (by positivity : (b:ℝ) ≠ 0)]
    obtain ⟨k,hk⟩ := prim _ (hdiv.symm ▸ hz : ((j:ℝ)/b) • w ∈ (lattice (LinearEquiv.refl ℝ (Space d))))
    have hj' : j = (b:ℤ)*k := by
      have H := (div_eq_iff (by positivity : (b:ℝ) ≠ 0)).mp hk
      rw [mul_comm] at H
      exact_mod_cast H
    have hdvd : (b:ℤ) ∣ j := ⟨k,hj'⟩
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub (u.val:ℤ) (t.val:ℤ) b).mpr hdvd
    simpa using hh.symm
  change S.ncard * b ≤ _
  rw [show S.ncard = X.card from ncard_eq_toFinset_card S hfin]
  apply pack hab X w f hper
  · intro x hx y hy eq
    obtain ⟨hxk,hxl⟩ := (mem x).mp hx
    obtain ⟨hyk,hyl⟩ := (mem y).mp hy
    obtain ⟨z,hz,he⟩ := hf y hyl x hxl eq.symm
    have hm : max r (2/(b:ℝ)) < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨1,hd⟩ := max_lt hlt hb'
    obtain ⟨c,hc'⟩ := aligned hd hc h0 hw hl hr (by positivity) hwk hm hz
      (scaled_diff hc hs hyk hxk hb he)
    obtain ⟨k,rfl⟩ := prim c (hc' ▸ hz : c • w ∈ (lattice (LinearEquiv.refl ℝ (Space d))))
    exact ⟨k,by rw [he,hc',mul_smul]⟩
  · intro x hx y hy k hk e u
    obtain ⟨hxk,hxl⟩ := (mem x).mp hx
    have hyk := ((mem y).mp hy).1
    let j : ℤ := u.val
    let t : ℝ := j / ((b:ℝ)*k)
    have hp : (0:ℝ) < (b:ℝ)*k := by positivity
    have hj : 0 ≤ j := Int.natCast_nonneg _
    have hj' : j ≤ (b:ℤ)*k :=
      le_trans (by unfold j; exact_mod_cast (u.val_lt.le) : j ≤ (b:ℤ))
        (le_mul_of_one_le_right (by omega) (by omega))
    have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hj) hp.le
    have ht1 : t ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hj')
    have hz := hc hxk hyk (sub_nonneg.mpr ht1) ht0 (by ring)
    have hze : (1-t) • x + t • y = x + (j:ℝ) • w := by
      calc _ = x + t • (y-x) := by module
           _ = _ := by rw [e,smul_smul,show t*((b:ℝ)*k) = j from div_mul_cancel₀ _ hp.ne']
    rw [hze] at hz
    refine ⟨x+(j:ℝ) • w,(mem _).mpr ⟨hz,?_⟩,?_,j,by abel⟩
    · simpa using lat_sub hxl (lat_zsmul hl (-j))
    · rw [ht _ hxl _ hl j]
      simp [j,w]
  · intro x hx y hy k e
    by_contra h
    rw [mul_smul] at e
    have hne : (k:ℝ) • w ≠ 0 := by
      intro eq
      exact h (sub_eq_zero.mp (by rw [e,eq,smul_zero]))
    obtain ⟨z,hz,hzz⟩ := scaled_diff hc hs ((mem y).mp hy).1 ((mem x).mp hx).1 (hb.trans_le hab) e
    exact ha.not_ge (mins_zero_le_of_mem_scale i.isLt (div_pos (by norm_num) (Nat.cast_pos.mpr (hb.trans_le hab))) (lat_zsmul hl k) hne hz hzz)

lemma tail_product (hd : 1 < d) (m : Fin d → ℕ) (hm : Antitone m)
    (he : m ⟨1,hd⟩ ≤ m ⟨d-1,by omega⟩) :
    (∏ i, m i) * m ⟨1,hd⟩ = m ⟨0,by omega⟩ * m ⟨1,hd⟩ ^ d := by
  cases d with
  | zero => omega
  | succ n =>
    have h (i : Fin n) : m i.succ = m ⟨1,hd⟩ :=
      le_antisymm (hm (show (⟨1,hd⟩ : Fin (n+1)) ≤ i.succ from Nat.succ_le_succ (Nat.zero_le _)))
        (he.trans (hm (by simp [Fin.le_def])))
    rw [Fin.prod_univ_succ,Finset.prod_congr rfl (fun i _ => h i)]
    simp [pow_succ,mul_assoc]

lemma floor_data {r : ℝ} (h : 0 < r) (hh : r ≤ 1) :
    let m := ⌊2/r+1⌋₊
    3 ≤ m ∧ (m:ℤ) = ⌊2/r+1⌋ ∧ 2/(m:ℝ) < r := by
  intro m
  have ht : 2 ≤ 2/r := (le_div_iff₀ h).mpr (by linarith)
  have hl : 3 ≤ m := Nat.le_floor (by push_cast;linarith)
  refine ⟨hl,Int.natCast_floor_eq_floor (by positivity),?_⟩
  have hm : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_lt_iff₀ hm,mul_comm,← div_lt_iff₀ h]
  have hu : 2/r+1 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma reduce_to_hull (hd : 1 < d)
    (hpack : ∀ (S : Set (Space d)) (m : Fin d → ℕ), S.Finite →
    S = convexHull ℝ S ∩ (lattice (LinearEquiv.refl ℝ (Space d))) →
    (0 : Space d) ∈ S → (∀ x ∈ S, -x ∈ S) →
    (∃ v : Fin d → Space d, LinearIndependent ℝ v ∧ ∀ j, v j ∈ S) →
    Antitone m → (∀ i, 3 ≤ m i) →
    m ⟨d-1,by omega⟩ < m ⟨1,by omega⟩ →
    (∏ i, m i) < S.ncard →
    ∃ (i : Fin d) (v : Fin (i.val+1) → Space d), LinearIndependent ℝ v ∧
      ∀ j, v j ∈ S ∧ ((m i:ℝ)/2) • v j ∈ convexHull ℝ S)
    (hK : IsCompact K) (hc : Convex ℝ K) (hn : (interior K).Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K) (hle : ∀ i, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1)
    (hdrop : ⌊2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨d-1,by omega⟩ + 1⌋ <
      ⌊2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0,by omega⟩ + 1⌋) :
    ((K ∩ (lattice (LinearEquiv.refl ℝ (Space d)))).ncard : ℤ) ≤ ∏ i : Fin d, ⌊2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i + 1⌋ := by
  let r := successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
  let m : Fin d → ℕ := fun i => ⌊2/r i+1⌋₊
  let i₀ : Fin d := ⟨0,by omega⟩
  let i₁ : Fin d := ⟨1,hd⟩
  let e : Fin d := ⟨d-1,by omega⟩
  have pos (i) : 0 < r i := successiveMin_pos hK hc hn hs i
  have data (i) : 3 ≤ m i ∧ (m i:ℤ) = ⌊2/r i+1⌋ ∧ 2/(m i:ℝ) < r i :=
    floor_data (pos i) (hle i)
  have hm : Antitone m := by
    intro i j h
    exact Nat.floor_mono (add_le_add_left
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (pos i)
        (successiveMin_mono hK hc hn hs h)) _)
  have hd' : m e < m i₀ := by
    have h : (m e:ℤ) < (m i₀:ℤ) := by rw [(data e).2.1,(data i₀).2.1];exact hdrop
    exact_mod_cast h
  let S := K ∩ (lattice (LinearEquiv.refl ℝ (Space d)))
  suffices S.ncard ≤ ∏ i, m i by
    calc ((K ∩ (lattice (LinearEquiv.refl ℝ (Space d)))).ncard : ℤ) ≤ ((∏ i, m i : ℕ):ℤ) := by exact_mod_cast this
         _ = _ := by push_cast;exact Finset.prod_congr rfl fun i _ => (data i).2.1
  by_cases he : m i₁ ≤ m e
  · have hr : r i₀ < r i₁ := by
      by_contra! h
      have h' : m i₀ ≤ m i₁ := Nat.floor_mono (add_le_add_left
        (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (pos i₁) h) _)
      omega
    have hb : 0 < m i₁ := by have := (data i₁).1;omega
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [tail_product hd m hm he]
    exact residue_bound hd hK hc hn hs hb (hm (show i₀ ≤ i₁ from Nat.zero_le _))
      (data i₀).2.2 (data i₁).2.2 hr
  have h0 := zero_mem_of_symm hc hn hs
  have hull : convexHull ℝ S ⊆ K := convexHull_min inter_subset_left hc
  have heq : S = convexHull ℝ S ∩ (lattice (LinearEquiv.refl ℝ (Space d))) :=
    Subset.antisymm (fun _ h => ⟨subset_convexHull ℝ S h,h.2⟩) (fun _ h => ⟨hull h.1,h.2⟩)
  have sym : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    exact ⟨hs _ hx.1,by simpa using lat_zsmul hx.2 (-1)⟩
  have full : ∃ v : Fin d → Space d, LinearIndependent ℝ v ∧ ∀ j, v j ∈ S := by
    obtain ⟨u,hu,hu'⟩ := successiveMin_attained hK hc hn hs e
    let f := finCongr (show d = e.val+1 by unfold e;simp;omega)
    refine ⟨u ∘ f,hu.comp f f.injective,?_⟩
    intro j
    obtain ⟨hl,hx⟩ := hu' (f j)
    obtain ⟨z,hz,he'⟩ := scale_mono_mem hc h0 (pos e) (hle e) hx
    rw [one_smul] at he'
    exact ⟨by change u (f j) ∈ K; rwa [he'],hl⟩
  by_contra! h
  obtain ⟨i,v,hi,hv⟩ := hpack S m (bounded_inter_stdLattice_finite hK.isBounded)
    heq ⟨h0,zero_mem_lattice _⟩ sym full hm (fun i => (data i).1) (lt_of_not_ge he) h
  apply (data i).2.2.not_ge
  have hp : 0 < m i := lt_of_lt_of_le (by decide) (data i).1
  apply csInf_le ⟨0, fun s hs => hs.1.le⟩
  refine ⟨by positivity,v,hi,?_⟩
  intro j
  refine ⟨(hv j).1.2,_,hull (hv j).2,?_⟩
  rw [smul_smul,div_mul_div_cancel₀ (by positivity : (m i:ℝ) ≠ 0),div_self (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem main : H1 → H2 → OMA.R_arxiv_2603_00007_R1_H1_R1.H1 := by
  intro h3 h4 d hd K
  rcases hd with rfl|rfl
  · exact reduce_to_hull (by decide : 1 < 3) h3
  · exact reduce_to_hull (by decide : 1 < 4) h4

open scoped Pointwise in
lemma hull_interior {S : Set (Space d)} (h0 : 0 ∈ S) {v : Fin d → Space d}
    (hi : LinearIndependent ℝ v) (hv : ∀ j, v j ∈ S) :
    (interior (convexHull ℝ S)).Nonempty := by
  have hh := subset_convexHull ℝ S
  rw [(convex_convexHull ℝ S).interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (Space d) (Space d) ⟨0,hh h0⟩]
  apply top_unique
  rw [← hi.span_eq_top_of_card_eq_finrank' (by simp [Space])]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  simpa using vsub_mem_vectorSpan ℝ (hh (hv i)) (hh h0)

open scoped Pointwise in
lemma converse (hd : 1 < d)
    (h : ∀ K : Set (Space d), IsCompact K → Convex ℝ K →
      (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
      (∀ i, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
      ⌊2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨d-1,by omega⟩ + 1⌋ <
        ⌊2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0,by omega⟩ + 1⌋ →
      ((K ∩ (lattice (LinearEquiv.refl ℝ (Space d)))).ncard : ℤ) ≤ ∏ i : Fin d, ⌊2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i + 1⌋) :
    ∀ (S : Set (Space d)) (m : Fin d → ℕ), S.Finite →
    S = convexHull ℝ S ∩ (lattice (LinearEquiv.refl ℝ (Space d))) →
    (0 : Space d) ∈ S → (∀ x ∈ S, -x ∈ S) →
    (∃ v : Fin d → Space d, LinearIndependent ℝ v ∧ ∀ j, v j ∈ S) →
    Antitone m → (∀ i, 3 ≤ m i) →
    m ⟨d-1,by omega⟩ < m ⟨1,by omega⟩ →
    (∏ i, m i) < S.ncard →
    ∃ (i : Fin d) (v : Fin (i.val+1) → Space d), LinearIndependent ℝ v ∧
      ∀ j, v j ∈ S ∧ ((m i:ℝ)/2) • v j ∈ convexHull ℝ S := by
  intro S m hfin he h0 hs full _ hm _ hbig
  obtain ⟨v,hi,hv⟩ := full
  let P := convexHull ℝ S
  have hp : IsCompact P := hfin.isCompact_convexHull ℝ
  have hc : Convex ℝ P := convex_convexHull ℝ S
  have hn := hull_interior h0 hi hv
  have sym : ∀ x ∈ P, -x ∈ P := by
    intro x hx
    apply Set.mem_neg.mp
    unfold P
    rw [← convexHull_neg]
    exact convexHull_mono (fun y hy => Set.mem_neg.mpr (hs y hy)) hx
  have hh (i) : v i ∈ P ∩ (lattice (LinearEquiv.refl ℝ (Space d))) := he ▸ hv i
  let r := successiveMin P (lattice (LinearEquiv.refl ℝ (Space d)))
  have pos (i) : 0 < r i := successiveMin_pos hp hc hn sym i
  have le (i : Fin d) : r i ≤ 1 := by
    let f : Fin (i.val+1) ↪ Fin d := Fin.castLEEmb i.isLt
    apply csInf_le ⟨0, fun s hs => hs.1.le⟩
    exact ⟨one_pos,v ∘ f,hi.comp f f.injective,
      fun j => ⟨(hh _).2,_,(hh _).1,(one_smul ℝ (v (f j))).symm⟩⟩
  let a : Fin d → ℤ := fun i => ⌊2/r i+1⌋
  let o : Fin d := ⟨0,by omega⟩
  let e : Fin d := ⟨d-1,by omega⟩
  have bound : ((P ∩ (lattice (LinearEquiv.refl ℝ (Space d)))).ncard:ℤ) ≤ ∏ i, a i := by
    by_cases he' : a e < a o
    · exact h P hp hc hn sym le he'
    have hle : a e ≤ a o := Int.floor_mono (add_le_add_left
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (pos o)
        (successiveMin_mono hp hc hn sym (show o ≤ e from Nat.zero_le _))) _)
    exact bhw_general_of_floor_eq o.isLt hp hc hn sym (le_antisymm (not_lt.mp he') hle)
  have hex : ∃ i, (m i:ℤ) < a i := by
    by_contra! hno
    have hp' : ∏ i, a i ≤ ∏ i, (m i:ℤ) :=
      Finset.prod_le_prod (fun i _ => zero_le_one.trans (one_le_floor_two_div_add_one (pos i)))
        (fun i _ => hno i)
    have hh' : (S.ncard:ℤ) ≤ ((∏ i, m i : ℕ):ℤ) := by
      rw [show S.ncard = (P ∩ (lattice (LinearEquiv.refl ℝ (Space d)))).ncard from congrArg Set.ncard he,Nat.cast_prod]
      exact bound.trans hp'
    exact hbig.not_ge (by exact_mod_cast hh')
  obtain ⟨i,hi'⟩ := hex
  have hb : (m i:ℝ) ≤ 2/r i := by
    have hf : ((m i:ℤ):ℝ)+1 ≤ (a i:ℝ) := by exact_mod_cast (show (m i:ℤ)+1 ≤ a i by omega)
    rw [Int.cast_natCast] at hf
    exact le_of_add_le_add_right (hf.trans (Int.floor_le _))
  have hmp : (0:ℝ) < m i := by exact_mod_cast (lt_of_lt_of_le (by decide) (hm i) : 0 < m i)
  have hr : r i ≤ 2 / (m i:ℝ) := by
    rw [le_div_iff₀ hmp,mul_comm]
    exact (le_div_iff₀ (pos i)).mp hb
  obtain ⟨u,hu,hu'⟩ := successiveMin_attained hp hc hn sym i
  refine ⟨i,u,hu,?_⟩
  intro j
  obtain ⟨hl,hz⟩ := hu' j
  have hp0 : (0:Space d) ∈ P := subset_convexHull ℝ S h0
  obtain ⟨z,hz',ez⟩ := scale_mono_mem hc hp0 (pos i) (le i) hz
  obtain ⟨y,hy,ey⟩ := scale_mono_mem hc hp0 (pos i) hr hz
  refine ⟨?_,?_⟩
  · rw [he]
    exact ⟨by rwa [ez,one_smul],hl⟩
  · rw [ey,smul_smul,div_mul_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0),div_self hmp.ne',one_smul]
    exact hy

theorem equivalence :
    OMA.R_arxiv_2603_00007_R1_H1_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨converse (by decide : 1 < 3) (h 3 (.inl rfl)),
      converse (by decide : 1 < 4) (h 4 (.inr rfl))⟩
  · rintro ⟨h₃,h₄⟩
    exact main h₃ h₄

end OMA.R_arxiv_2603_00007_R1_H1_R1_H1_R2
