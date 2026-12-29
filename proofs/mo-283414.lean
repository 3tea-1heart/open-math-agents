import OMAStatements.S_mo_283414
import Mathlib

/-!
An elementary comparison proof of the estimate from Huai-Dong Cao,
https://doi.org/10.1007/BF01389058 . The second derivative test orders
the two complex Hessians at a maximum of a difference. Positivity orders
their logarithmic determinants. A strict time barrier then gives
comparison on compact time slabs. Applying comparison first to
constant-in-space barriers and then to time translates bounds every
forward difference quotient by the supremum of the absolute forcing.
-/

noncomputable section
namespace OMA.S_mo_283414
open Set Filter Matrix
open scoped Topology ComplexOrder MatrixOrder

theorem det_plus_one {n : ℕ} {D : Mat n} (hd : D.PosSemidef) : 1 ≤ (1+D).det := by
  have h := congr_arg (Polynomial.eval (-1)) hd.1.charpoly_eq
  simp only [eval_charpoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,map_neg,map_one,← neg_add',det_neg,Finset.prod_neg,Finset.card_univ] at h
  rw [mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h]
  exact Finset.one_le_prod fun i _ =>
    le_add_of_nonneg_right (Complex.zero_le_real.mpr (hd.eigenvalues_nonneg i))

theorem det_monotone {n : ℕ} {A B : Mat n} (ha : A.PosDef) (hd : (B-A).PosSemidef) :
    A.det.re ≤ B.det.re := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  have h := le_mul_of_one_le_right ha.det_pos.le
    (det_plus_one (ha.posSemidef.inv.mul_mul_conjTranspose_same C))
  rw [det_one_add_mul_comm,mul_comm,← det_mul,add_mul,one_mul,← Matrix.mul_assoc,
    nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    ← star_eq_conjTranspose,← hC,add_sub_cancel] at h
  exact h.1

theorem comparison {M : Type*} [TopologicalSpace M] [CompactSpace M] {b : ℝ} (hb : 0 ≤ b)
    (w rate : ℝ → M → ℝ) (bound : ℝ)
    (hc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc 0 b ×ˢ univ))
    (hi : ∀ x, w 0 x ≤ bound)
    (hd : ∀ s ∈ Ioc 0 b, ∀ x, HasDerivAt (fun r => w r x) (rate s x) s)
    (hm : ∀ s ∈ Ioc 0 b, ∀ x, (∀ y, w s y ≤ w s x) → rate s x ≤ 0) :
    ∀ x, w b x ≤ bound := by
  intro x
  by_contra! h
  obtain ⟨e,he,hend⟩ := exists_pos_mul_lt (sub_pos.mpr h) b
  have hn : (b,x) ∈ Icc 0 b ×ˢ univ := ⟨⟨hb,le_rfl⟩,trivial⟩
  obtain ⟨⟨s,z⟩,⟨hp,-⟩,hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,hn⟩
    (hc.sub (continuous_fst.const_mul e).continuousOn)
  have H (r : ℝ) (hr : r ∈ Icc 0 b) (y : M) : w r y-e*r ≤ w s z-e*s := hmax (a := (r,y)) ⟨hr,trivial⟩
  have hz : bound < w s z-e*s := by linarith [H b ⟨hb,le_rfl⟩ x]
  have hs : 0 < s := hp.1.lt_of_ne (by rintro rfl; simp at hz; exact (hi z).not_gt hz)
  have hs' : s ∈ Ioc 0 b := ⟨hs,hp.2⟩
  have hmax' : IsMaxOn (fun r => w r z-e*r) (Icc 0 s) s := fun r hr => H r ⟨hr.1,hr.2.trans hp.2⟩ z
  have := hmax'.localize.hasFDerivWithinAt_nonpos
    ((hd s hs' z).sub ((hasDerivAt_id s).const_mul e)).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 s).segment_subset (right_mem_Icc.2 hs.le) (left_mem_Icc.2 hs.le)))
  simp at this
  nlinarith [hm s hs' z fun y => by linarith [H s hp y]]

theorem second_le {a b : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (hm : ∀ t, a t-b t ≤ a 0-b 0) : iteratedDeriv 2 a 0 ≤ iteratedDeriv 2 b 0 := by
  have hmax : IsLocalMax (a-b) 0 := Eventually.of_forall hm
  rw [← sub_nonpos,← iteratedDeriv_sub ha hb,iteratedDeriv_succ,iteratedDeriv_one]
  by_contra! h
  have : a-b =ᶠ[𝓝 0] fun _ => (a-b) 0 := by
    filter_upwards [hmax,isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero (ha.sub hb).continuousAt]
      with t h₁ h₂ using le_antisymm h₁ h₂
  simp [this.deriv.deriv_eq] at h

variable {M : Type*} {n : ℕ} {disk : M → Vec n → ℂ → M} {g : M → Mat n} {T : ℝ} {f k : M → ℝ}

theorem levi_comparison (base : ∀ x v, disk x v 0 = x) {u v : M → ℝ} {x : M} {H K G : Mat n}
    (hu : ClassicalLevi disk u x H) (hv : ClassicalLevi disk v x K)
    (pu : (G+H).PosDef) (pv : (G+K).PosDef)
    (hm : ∀ y, u y-v y ≤ u x-v x) : ((G+K)-(G+H)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨pv.isHermitian.sub pu.isHermitian,fun z => ?_⟩
  obtain ⟨a,b,hH⟩ := hu z
  obtain ⟨c,d,hK⟩ := hv z
  have max (w : ℂ) : u (disk x z w)-v (disk x z w) ≤ u (disk x z 0)-v (disk x z 0) := by
    rw [base]; exact hm _
  have cmp : quad H z ≤ quad K z := by
    rw [hH,hK]
    linarith [second_le a c fun t => by simpa using max t,
      second_le b d fun t => by simpa using max (Complex.I*t)]
  rw [sub_mulVec,dotProduct_sub,sub_nonneg]
  exact ⟨by simpa [quad,add_mulVec,dotProduct_add] using cmp,
    (pu.posSemidef.dotProduct_mulVec_nonneg z).2.symm.trans (pv.posSemidef.dotProduct_mulVec_nonneg z).2⟩

variable [TopologicalSpace M]

def linearFlow (disk : M → Vec n → ℂ → M) (g : M → Mat n) (hg : ∀ x, (g x).PosDef) (T k : ℝ) :
    Flow disk g (fun _ => k) T where
  value s _ := k*s
  velocity _ _ := k
  levi _ _ := 0
  continuous := (continuous_fst.const_mul k).continuousOn
  derivative s _ _ := by simpa using ((hasDerivAt_id s).const_mul k).hasDerivWithinAt
  second _ _ _ _ := ⟨contDiffAt_const,contDiffAt_const,by simp [quad,iteratedDeriv_succ]⟩
  positive _ _ x := by simpa using hg x
  equation _ _ x := by simp

variable [CompactSpace M]

theorem flow_comparison (base : ∀ x v, disk x v 0=x) (u : Flow disk g f T) (v : Flow disk g k T)
    (order : ∀ x, f x ≤ k x) {a c b B : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hba : b+a<T) (hbc : b+c<T) (initial : ∀ x, u.value a x-v.value c x ≤ B) :
    ∀ x, u.value (b+a) x-v.value (b+c) x ≤ B := by
  have inside {s e : ℝ} (hs : s∈Icc 0 b) (he : 0≤e) (ht : b+e<T) : s+e∈Ico 0 T :=
    ⟨add_nonneg hs.1 he,by linarith [hs.2]⟩
  apply comparison hb (fun s x => u.value (s+a) x-v.value (s+c) x)
    (fun s x => u.velocity (s+a) x-v.velocity (s+c) x)
  · exact (u.continuous.comp (f := fun p : ℝ × M => (p.1+a,p.2)) (by fun_prop)
      fun p hp => ⟨inside hp.1 ha hba,trivial⟩).sub (v.continuous.comp
      (f := fun p : ℝ × M => (p.1+c,p.2)) (by fun_prop) fun p hp => ⟨inside hp.1 hc hbc,trivial⟩)
  · simpa using initial
  all_goals
    intro s hs x
    have h1 := inside ⟨hs.1.le,hs.2⟩ ha hba
    have h2 := inside ⟨hs.1.le,hs.2⟩ hc hbc
  · exact (((u.derivative _ h1 x).hasDerivAt (Ici_mem_nhds (by linarith [hs.1]))).comp_add_const s a).sub
      (((v.derivative _ h2 x).hasDerivAt (Ici_mem_nhds (by linarith [hs.1]))).comp_add_const s c)
  · intro hmax
    have hpu := u.positive _ h1 x
    rw [u.equation _ h1,v.equation _ h2]
    linarith [order x,Real.log_le_log (Complex.pos_iff.mp hpu.det_pos).1 (det_monotone hpu
      (levi_comparison base (u.second _ h1 x) (v.second _ h2 x) hpu (v.positive _ h2 x) hmax))]

theorem time_estimate (base : ∀ x v, disk x v 0=x)
    (u : Flow disk g f T) (hg : ∀ x, (g x).PosDef) (init : ∀ x, u.value 0 x=0)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) {s : ℝ} (hs : s∈Ico 0 T) (x : M) :
    |u.velocity s x| ≤ C := by
  have zero {h : ℝ} (h0 : 0 ≤ h) (hT : h<T) (y : M) : |u.value h y| ≤ C*h := by
    have hu := flow_comparison base u (linearFlow disk g hg T C) (fun z => (abs_le.mp (hf z)).2)
      (B:=0) le_rfl le_rfl h0 (by simpa) (by simpa) (fun z => by simp [linearFlow,init]) y
    have hl := flow_comparison base (linearFlow disk g hg T (-C)) u (fun z => (abs_le.mp (hf z)).1)
      (B:=0) le_rfl le_rfl h0 (by simpa) (by simpa) (fun z => by simp [linearFlow,init]) y
    simp [linearFlow] at hu hl
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have increments {h : ℝ} (h0 : 0 ≤ h) (hT : s+h<T) : |u.value (s+h) x-u.value s x| ≤ h*C := by
    have z0 (z : M) := abs_le.mp (zero h0 (by linarith [hs.1]) z)
    have upper := flow_comparison base u u (fun _ => le_rfl) (B:=C*h) h0 le_rfl hs.1 hT
      (by simpa using hs.2) (fun z => by simpa [init] using (z0 z).2) x
    have lower := flow_comparison base u u (fun _ => le_rfl) (B:=C*h) le_rfl h0 hs.1
      (by simpa using hs.2) hT (fun z => by rw [init,zero_sub]; linarith [(z0 z).1]) x
    rw [add_zero] at upper lower
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have d := (u.derivative s hs x).mono (Ioi_subset_Ici hs.1)
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 d).abs ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with r hr
  have h0 := sub_pos.mpr hr.1
  rw [slope_def_field,abs_div,abs_of_pos h0,div_le_iff₀' h0]
  simpa using increments h0.le (by simpa using hr.2)

end OMA.S_mo_283414
end

open OMA.S_mo_283414 in
theorem OMA.solution : type_of% @OMA.S_mo_283414.main := by
  intro n M _ _ _ _ _ _ T g f u hg hf init t ht
  exact ciSup_le fun x => time_estimate (fun x v => by simp [complexDisk]) u hg init
    (le_ciSup (isCompact_range hf.abs).bddAbove) ht x
