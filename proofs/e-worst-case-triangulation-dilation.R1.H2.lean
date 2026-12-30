import OMAReductions.R_e_worst_case_triangulation_dilation_R1

-- Step e-worst-case-triangulation-dilation.R1.H2: hypothesis H2 of reduction e-worst-case-triangulation-dilation.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,     ∀ E, IsTriangulation (regularPolygon n) E →     ∀ x ∈ regularPolygon n, ∀ y ∈ regularPolygon n,     ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧       List.IsChain (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) l ∧       ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum ≤ 2 * dist x y ∧       (dist x y < r → ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum ≤         (1 + ε) * dist x y)


namespace RegularMesh
open Filter Topology OMA.S_e_worst_case_triangulation_dilation
open OMA.R_e_worst_case_triangulation_dilation_R1
open Real

noncomputable def ray (x : ℝ) : Pt := !₂[cos x, sin x]
noncomputable def pt (n : ℕ) (k : ℤ) := ray (k * (2 * π / n))

lemma ray_norm (x : ℝ) : ‖ray x‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [ray,Real.norm_eq_abs, sq_abs,cos_sq_add_sin_sq]

lemma dot (x y : ℝ) : inner ℝ (ray x) (ray y) = cos (y - x) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [ray,cos_sub]

lemma chord (x y : ℝ) : dist (ray x) (ray y) = 2 * |sin ((y - x) / 2)| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * |sin ((y - x) / 2)|)).mp
  rw [dist_eq_norm,norm_sub_sq_real,ray_norm,ray_norm,dot,mul_pow,sq_abs,sin_sq_eq_half_sub,
    show 2 * ((y-x)/2) = y-x by ring]
  ring

lemma ray_lip (x y : ℝ) : dist (ray x) (ray y) ≤ |y-x| := by
  rw [chord]
  exact (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)

lemma period {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    pt n (a + n * b) = pt n a := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold pt ray
  push_cast
  rw [show ((a:ℝ) + n * b) * (2 * π / n) = a * (2 * π / n) + b * (2 * π) by
    field_simp,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

lemma pt_mem {n : ℕ} (hn : 0 < n) (k : ℤ) : pt n k ∈ regularPolygon n := by
  have h : (0:ℤ) < n := by exact_mod_cast hn
  let j := k % (n:ℤ)
  have hj : 0 ≤ j := Int.emod_nonneg k h.ne'
  have hj' : j < n := Int.emod_lt_of_pos k h
  have hp : pt n k = pt n j := by
    calc
      _ = pt n (j + (n:ℤ) * (k / n)) := congrArg _ (Int.emod_add_mul_ediv k n).symm
      _ = _ := period hn j _
  refine ⟨j.toNat,by omega,?_⟩
  rw [hp]
  have hjr : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
  unfold pt ray
  rw [hjr,show (j:ℝ) * (2 * π / n) = 2 * π * j / n by ring]

lemma represent {n : ℕ} {x : Pt} (hx : x ∈ regularPolygon n) : ∃ i, x = pt n i := by
  obtain ⟨k,_,rfl⟩ := hx
  refine ⟨k,?_⟩
  unfold pt ray
  push_cast
  rw [show (k:ℝ) * (2 * π / n) = 2 * π * k / n by ring]

lemma exposed {n : ℕ} (hn : 2 ≤ n) (i : ℤ) :
    ∃ (u : Pt) (b : ℝ), inner ℝ u (pt n i) = b ∧ inner ℝ u (pt n (i+1)) = b ∧
      ∀ z ∈ regularPolygon n, z ≠ pt n i → z ≠ pt n (i+1) → inner ℝ u z < b := by
  have hpos : 0 < n := by omega
  let q := 2 * π / n
  have hq : 0 < q := by unfold q; positivity
  have hqn : n * q = 2 * π := by unfold q; field_simp
  refine ⟨ray (((i:ℝ) + 1/2) * q),cos (q/2),?_,?_,?_⟩
  · change inner ℝ _ (ray ((i:ℝ)*q)) = _
    rw [dot,show (i:ℝ)*q - (i+1/2)*q = -(q/2) by ring,cos_neg]
  · change inner ℝ _ (ray (((i+1:ℤ):ℝ)*q)) = _
    rw [dot,show ((i+1:ℤ):ℝ)*q - (i+1/2)*q = q/2 by push_cast;ring]
  intro z hz h₁ h₂
  obtain ⟨j,rfl⟩ := represent hz
  let r := (j-i) % (n:ℤ)
  have hp : pt n j = pt n (i+r) := by
    rw [← period hpos (i+r) ((j-i) / n)]
    congr 1
    unfold r
    rw [add_assoc,Int.emod_add_mul_ediv]
    ring
  rw [hp] at h₁ h₂ ⊢
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < n := Int.emod_lt_of_pos _ (by omega)
  have h2 : 2 ≤ r := by
    by_contra! h
    rcases (show r = 0 ∨ r = 1 by omega) with hh|hh
    · simp [hh] at h₁
    · simp [hh] at h₂
  change inner ℝ _ (ray (((i+r:ℤ):ℝ)*q)) < _
  rw [dot,show ((i+r:ℤ):ℝ)*q - (i+1/2)*q = ((r:ℝ) - 1/2)*q by push_cast;ring]
  have hl : q/2 < ((r:ℝ) - 1/2)*q := by nlinarith [show (2:ℝ) ≤ r by exact_mod_cast h2]
  have hu : ((r:ℝ) - 1/2)*q < 2*π - q/2 := by
    nlinarith [show (r:ℝ) < n by exact_mod_cast hr']
  by_cases h : ((r:ℝ)-1/2)*q ≤ π
  · exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) h hl
  rw [← cos_two_pi_sub]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

lemma supporting {n : ℕ} {x y z w p u : Pt} {b : ℝ}
    (hx : x ∈ regularPolygon n) (hy : y ∈ regularPolygon n)
    (hz : z ∈ regularPolygon n) (hw : w ∈ regularPolygon n)
    (h₁ : inner ℝ u x = b) (h₂ : inner ℝ u y = b)
    (hs : ∀ t ∈ regularPolygon n, t ≠ x → t ≠ y → inner ℝ u t < b)
    (hne : s(x,y) ≠ s(z,w)) (h : p ∈ segment ℝ x y) (g : p ∈ segment ℝ z w) :
    (p = x ∨ p = y) ∧ (p = z ∨ p = w) := by
  apply endpoint_or_disjoint (on_circle hx) (on_circle hy) (on_circle hz) (on_circle hw) hne h g
  by_contra! e
  have h₃ := hs z hz (Ne.symm e.1) (Ne.symm e.2.2.1)
  have h₄ := hs w hw (Ne.symm e.2.1) (Ne.symm e.2.2.2)
  have hp : inner ℝ u p = b := by
    obtain ⟨a,c,_,_,hac,eq⟩ := h
    rw [← eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,h₁,h₂,
      ← add_mul,hac,one_mul]
  obtain ⟨a,c,ha,hc,hac,eq⟩ := g
  rw [← eq,inner_add_right,real_inner_smul_right,real_inner_smul_right] at hp
  rcases ha.eq_or_lt with hzero|hpos
  · have hc' : c = 1 := by linarith
    rw [← hzero,hc',zero_mul,one_mul,zero_add] at hp
    exact h₄.ne hp
  · nlinarith [mul_lt_mul_of_pos_left h₃ hpos,mul_le_mul_of_nonneg_left h₄.le hc,
      congrArg (fun t => t*b) hac]

lemma side {n : ℕ} (hn : 2 ≤ n) {E} (he : IsTriangulation (regularPolygon n) E) (i : ℤ) :
    (pt n i,pt n (i+1)) ∈ E ∨ (pt n (i+1),pt n i) ∈ E := by
  have hpos : 0 < n := by omega
  have hx := pt_mem hpos i
  have hy := pt_mem hpos (i+1)
  obtain ⟨u,b,h₁,h₂,hs⟩ := exposed hn i
  have hne : pt n i ≠ pt n (i+1) := by
    apply dist_pos.mp
    unfold pt
    rw [chord,show ((i+1:ℤ):ℝ) * (2*π/n) - i * (2*π/n) = 2*π/n by push_cast; ring]
    have h : 2 * π / n / 2 < π := by
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hn' : (0:ℝ) < n := by positivity
      have : 2 * π / n ≤ π := (div_le_iff₀ hn').mpr (by nlinarith [pi_pos])
      linarith [pi_pos]
    exact mul_pos two_pos (abs_pos.mpr (sin_pos_of_pos_of_lt_pi (by positivity) h).ne')
  apply he.2 _ hx _ hy hne
  refine ⟨?_,?_,?_⟩
  · rintro e (rfl|h)
    · exact ⟨hx,hy,hne⟩
    · exact he.1.1 e h
  · rintro e (rfl|h)
    · intro w hw a c g
      exact strict_chord (on_circle hx) (on_circle hw) (on_circle hy) g a c
    · exact he.1.2.1 e h
  · rintro e (rfl|h) f (rfl|g) hne' p hp
    · exact (hne' rfl).elim
    · obtain ⟨a,c,_⟩ := he.1.1 f g
      exact supporting hx hy a c h₁ h₂ hs hne' hp.1 hp.2
    · obtain ⟨a,c,_⟩ := he.1.1 e h
      exact (supporting hx hy a c h₁ h₂ hs hne'.symm hp.2 hp.1).symm
    · exact he.1.2.2 e h f g hne' p hp

lemma along {n : ℕ} (hn : 2 ≤ n) {E} (he : IsTriangulation (regularPolygon n) E)
    (i j : ℤ) (k : ℕ) (h : (j-i).natAbs = k) :
    ∃ l : List Pt, l.head? = some (pt n i) ∧ l.getLast? = some (pt n j) ∧
      List.IsChain (fun a b => (a,b) ∈ E ∨ (b,a) ∈ E) l ∧
      ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum ≤ k * (2 * π / n) := by
  induction k generalizing i with
  | zero =>
    have : i = j := by omega
    subst j
    exact ⟨[pt n i],rfl,rfl,by simp,by simp⟩
  | succ k ih =>
    have step : ∃ h : ℤ, (j-h).natAbs = k ∧ |(h:ℝ)-i| = 1 ∧
        ((pt n i,pt n h) ∈ E ∨ (pt n h,pt n i) ∈ E) := by
      by_cases hij : i < j
      · refine ⟨i+1,by omega,?_,side hn he i⟩
        simp
      · refine ⟨i-1,by omega,?_,by simpa using (side hn he (i-1)).symm⟩
        rw [show ((i-1:ℤ):ℝ) - i = -1 by push_cast; ring]
        simp
    obtain ⟨a,ha,habs,hstep⟩ := step
    have hpos : 0 < n := by omega
    have hd : dist (pt n i) (pt n a) ≤ 2 * π / n := by
      apply (ray_lip _ _).trans
      rw [← sub_mul,abs_mul,habs,one_mul,abs_of_pos (by positivity : 0 < 2 * π / n)]
    obtain ⟨l,h₁,h₂,h₃,h₄⟩ := ih a ha
    cases l with
    | nil => simp at h₁
    | cons x s =>
      simp at h₁
      subst x
      refine ⟨pt n i::pt n a::s,rfl,by rwa [List.getLast?_cons_cons],
        List.isChain_cons_cons.mpr ⟨hstep,h₃⟩,?_⟩
      simp only [List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons,Nat.cast_succ] at h₄ ⊢
      linarith

lemma short_pair {n : ℕ} (hn : 2 ≤ n) {x y : Pt}
    (hx : x ∈ regularPolygon n) (hy : y ∈ regularPolygon n) :
    ∃ i j : ℤ, x = pt n i ∧ y = pt n j ∧ 2 * (j-i).natAbs ≤ n := by
  obtain ⟨i,rfl⟩ := represent hx
  obtain ⟨j,rfl⟩ := represent hy
  have hp : 0 < n := by omega
  let r := (j-i) % (n:ℤ)
  have h : pt n j = pt n (i+r) := by
    rw [← period hp (i+r) ((j-i) / n)]
    congr 1
    unfold r
    rw [add_assoc,Int.emod_add_mul_ediv]
    ring
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < n := Int.emod_lt_of_pos _ (by omega)
  by_cases h2 : 2*r ≤ n
  · exact ⟨i,i+r,rfl,h,by omega⟩
  · refine ⟨i,i+r-n,rfl,?_,by omega⟩
    rw [h,← period hp (i+r-n) 1]
    simp

lemma arc_bound {t ε : ℝ} (he : 0 < ε) (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    t ≤ 2 * sin t ∧ (2 * sin t < min 1 (ε/(1+ε)) → t ≤ (1+ε) * sin t) := by
  have hhalf : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  have hb : t ≤ 2 * sin t := by
    linarith [mul_le_sin ht ht',mul_le_mul_of_nonneg_right hhalf ht]
  refine ⟨hb,?_⟩
  intro h
  rcases ht.eq_or_lt with hz|hp
  · simp [← hz]
  have h1 := lt_of_le_of_lt hb (lt_min_iff.mp h).1
  have h2 := (lt_div_iff₀ (by positivity : 0 < 1 + ε)).mp (hb.trans_lt (lt_min_iff.mp h).2)
  have ht3 : t^3/6 ≤ t*t := by nlinarith [mul_le_mul_of_nonneg_left h1.le (sq_nonneg t)]
  have hsin : t - t*t ≤ sin t := by linarith [sin_gt_sub_cube hp]
  linarith [mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 1 + ε),
    mul_le_mul_of_nonneg_left h2.le ht]

theorem boundary : H2 := by
  intro ε he
  refine ⟨min 1 (ε/(1+ε)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn E hE x hx y hy
  obtain ⟨i,j,rfl,rfl,hk⟩ := short_pair hn hx hy
  let k := (j-i).natAbs
  let q := 2 * π / n
  have hn' : 0 < n := by omega
  have hq : 0 < q := by unfold q; positivity
  have hqn : (n:ℝ) * q = 2 * π := by unfold q; field_simp
  let t : ℝ := k * q / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ π/2 := by
    have hk' : 2 * (k:ℝ) ≤ n := by exact_mod_cast hk
    unfold t
    linarith [mul_le_mul_of_nonneg_right hk' hq.le]
  have hdist : dist (pt n i) (pt n j) = 2 * sin t := by
    change dist (ray (i*q)) (ray (j*q)) = _
    rw [chord,← sub_mul]
    have heq : |((j:ℝ) - i) * q / 2| = t := by
      unfold t k
      rw [abs_div,abs_mul,abs_of_pos hq,abs_of_pos (by norm_num : (0:ℝ) < 2),
        Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    have hsin := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
    have hs : ∀ a : ℝ, |a| = t → |sin a| = sin t := by
      intro a ha
      rcases le_total 0 a with h|h
      · rw [abs_of_nonneg h] at ha
        rw [ha,abs_of_nonneg hsin]
      · rw [abs_of_nonpos h] at ha
        have heq' : a = -t := by linarith
        rw [heq',sin_neg,abs_neg,abs_of_nonneg hsin]
    rw [hs _ heq]
  obtain ⟨l,a,b,c,hl⟩ := along hn hE i j k rfl
  have hlen : ((l.zip l.tail).map (fun p => dist p.1 p.2)).sum ≤ 2 * t :=
    hl.trans (by change (k:ℝ) * q ≤ 2 * ((k:ℝ)*q/2); linarith)
  obtain ⟨h₁,h₂⟩ := arc_bound he ht ht'
  refine ⟨l,a,b,c,?_⟩
  rw [hdist]
  exact ⟨by linarith,fun h => by linarith [h₂ h]⟩

end RegularMesh

theorem OMA.solution : OMA.R_e_worst_case_triangulation_dilation_R1.H2 := by
  exact RegularMesh.boundary

