import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1
-- Credit: @William7743

/-!
# Simultaneous return equations near a divisor

Take the middle degree on a smooth even-dimensional variety Y inside
the prescribed elliptic power A. In this file B consists of boundaries,
W of smooth rational Hodge cycles, S of supported homology representatives
and boundaries, and D of rational cocycles represented on smooth cycles
by closed forms of diagonal type.

H1 asks for duality between W and D. H2 concerns the image of ordinary
cycles on a possibly singular proper support. It asks for that image
modulo boundaries to come from smooth sources, with maps preserving the
support and Hodge conditions and pulling D back to D. A possible route
is resolution, strictness for weights, and padding lower dimensions by
projective spaces. This is a separate premise. No Hodge lift of an input
cycle is assumed there.

H3 is the remaining singularity problem. A diagonal covector detected by
a relative cycle should give incompatible simultaneous return equations
on nearby smooth sections. A single common functional on chains in the
reference section would have to compute the covector of every sweep by
the difference of its endpoint values. The equations include all loops
at that reference section. Ruling out a common functional can be stronger
information than testing one arbitrarily chosen return.

The main proof separates a putative missing class. Duality on Y and on
each smooth source forces the separating diagonal covector to vanish on
ordinary cycles in the central support. A signed simplex prism propagates
this vanishing over a neighborhood. Factoring through the singular boundary
there gives the same functional for every loop, contradicting H3. The proof
also transports smooth projectivity under the actual one-fold Segre index.

The motivation is the singularity criterion of Brosnan, Fang, Nie and
Pearlstein, arXiv 0711.0964, Theorem 1.3. Their unrestricted criterion
is equivalent to the Hodge conjecture. The restricted chain equations
here are an open hypothesis. We do not assert the unrestricted criterion
or identify these equations with a theorem on normal functions.

Statement by @Hennyrick, R3 by @zxcipo753, R3.H2.R1 by @Falcury.
The later reductions and this argument are by @William7743.
The barycentric time calculation adapts the prism material in #395834,
including work by @tharunekam on wp-hodge-conjecture.R2.H2,
commit 076d4e34604bfb386f38f62706b7ad88852ce350.
-/

noncomputable section
namespace Route04.Sections
open Set Submodule Module OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

section
lemma factor_through {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (L : A →ₗ[ℚ] B) (q : Dual ℚ A)
    (h : L.ker ≤ q.ker) : ∃ m : Dual ℚ B, ∀ a, m (L a)=q a := by
  obtain ⟨s,e⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨m,t⟩ := (q.comp s).exists_extend
  refine ⟨m,?_⟩
  intro a
  have b : L (s (L.rangeRestrict a)) = L a :=
    congrArg Subtype.val (LinearMap.congr_fun e (L.rangeRestrict a))
  have c : m (L a) = q (s (L.rangeRestrict a)) := LinearMap.congr_fun t (L.rangeRestrict a)
  rw [c]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h (by rw [LinearMap.mem_ker,map_sub,b,sub_self])

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

lemma near_is_zero {j : ℕ} (U : Set E) (q : Dual ℚ (Chain (j+1) E))
    (h : ∀ c, ChainIn U c → IsCycle c → q c=0) :
    ∃ m : Dual ℚ (Chain j E), ∀ c, ChainIn U c → m (boundary j c)=q c := by
  let A := Finsupp.supported ℚ ℚ {s : Simplex (j+1) E | ∀ t, s t∈U}
  have e (x : Chain (j+1) E) : x∈A ↔ ChainIn U x := by
    change (↑x.support ⊆ {s : Simplex (j+1) E | ∀ t, s t∈U}) ↔ _
    exact ⟨fun g _ b => g (Finsupp.mem_support_iff.mpr b),
      fun g _ b => g _ (Finsupp.mem_support_iff.mp b)⟩
  obtain ⟨m,f⟩ := factor_through ((boundary j).comp A.subtype) (q.comp A.subtype)
    (fun x b => h x ((e x).mp x.property) b)
  exact ⟨m,fun x i => f ⟨x,(e x).mpr i⟩⟩

lemma push_inside {j : ℕ} (p : C(E,F)) {U : Set E} {V : Set F}
    (h : MapsTo p U V) {x : Chain j E} (i : ChainIn U x) :
    ChainIn V (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => p.comp s) x) := by
  intro t m
  obtain ⟨s,b,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f:=fun s : Simplex j E => p.comp s) (s:=x)
      (Finsupp.mem_support_iff.mpr m))
  exact fun z => h (i s (Finsupp.mem_support_iff.mp b) z)
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

lemma project_boundary (j : ℕ) (f : C(E,F)) (c : Chain (j+1) E) :
    let p := fun i => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex i E => f.comp s)
    boundary j (p (j+1) c) = p j (boundary j c) := by
  intro p
  let L := (boundary j).comp (p (j+1))
  let M := (p j).comp (boundary j)
  change L c = M c
  have h (s : Simplex (j+1) E) (u : ℚ) :
      L (Finsupp.single s u)=M (Finsupp.single s u) := by
    have a : p (j+1) (Finsupp.single s u) = Finsupp.single (f.comp s) u :=
      Finsupp.mapDomain_single
    simp only [L,M,LinearMap.comp_apply,a,boundary,Finsupp.linearCombination_single,map_smul,map_sum]
    apply congrArg (fun x : Chain j F => u • x)
    apply Finset.sum_congr rfl
    intro i _
    symm
    exact Finsupp.mapDomain_single
  have k : c = ∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  exact (congrArg L k).trans (by
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun s _ => h s (c s))).trans
      ((map_sum M _ _).symm.trans (congrArg M k.symm)))

lemma project_cycle {j : ℕ} (f : C(E,F)) {c : Chain j E} (h : IsCycle c) :
    IsCycle (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s) c) := by
  cases j with
  | zero => exact trivial
  | succ i =>
    change boundary i c=0 at h
    change boundary i _=0
    rw [project_boundary i f c,h,map_zero]
end

section
lemma prism_sum {M : Type} [AddCommGroup M] {n : ℕ}
    (P : Fin (n+2) → Fin (n+3) → M) (Q : Fin (n+2) → Fin (n+1) → M)
    (left : ∀ j : Fin (n+1), ∀ k : Fin (n+2), k.val ≤ j.val → P j.succ k.castSucc = -Q k j)
    (right : ∀ j : Fin (n+1), ∀ k : Fin (n+2), j.val < k.val → P j.castSucc k.succ = -Q k j)
    (middle : ∀ j : Fin (n+1), P j.succ j.succ.castSucc + P j.castSucc j.castSucc.succ=0) :
    (∑ i, ∑ k, P i k) = P 0 0 + P (Fin.last _) (Fin.last _) - ∑ k, ∑ j, Q k j := by
  let a := fun i : Fin (n+2) => ∑ k : Fin (n+3), if k.val < i.val then P i k else 0
  let b := fun i : Fin (n+2) => ∑ k : Fin (n+3), if i.val+1 < k.val then P i k else 0
  have dec (i : Fin (n+2)) :
      ∑ k, P i k = a i + b i + P i i.castSucc + P i i.succ := by
    have e (k : Fin (n+3)) : P i k =
        (if k.val < i.val then P i k else 0) + (if i.val+1 < k.val then P i k else 0) +
        (if k=i.castSucc then P i k else 0) + (if k=i.succ then P i k else 0) := by
      simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> first | omega | simp only [add_zero,zero_add]
    calc
      _ = _ := Finset.sum_congr rfl (fun k _ => e k)
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
                   if_true,a,b]
  have ends : (∑ i, P i i.castSucc) + (∑ i, P i i.succ) =
      P 0 0 + P (Fin.last _) (Fin.last _) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i : Fin (n+2) => P i i.succ)]
    have z := Finset.sum_eq_zero (s:=Finset.univ)
      (f:=fun j : Fin (n+1) => P j.succ j.succ.castSucc + P j.castSucc j.castSucc.succ)
      (fun j _ => middle j)
    rw [Finset.sum_add_distrib] at z
    rw [add_assoc,← add_assoc (∑ j : Fin (n+1), P j.succ j.succ.castSucc),z,zero_add]
    rfl
  have e : (∑ i, a i) + ∑ i, b i = -∑ k, ∑ j, Q k j := by
    rw [Fin.sum_univ_succ a,Fin.sum_univ_castSucc b]
    have a₀ : a 0=0 := by simp [a]
    have b₀ : b (Fin.last _)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply if_neg
      simp only [Fin.val_last]
      omega
    rw [a₀,b₀,zero_add,add_zero,← Finset.sum_add_distrib,Finset.sum_comm (f:=Q),
        ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [a,b]
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ
      (fun k : Fin (n+3) => if j.castSucc.val+1 < k.val then P j.castSucc k else 0)]
    rw [if_neg (by simp only [Fin.val_last,Fin.val_succ]; omega : ¬ (Fin.last (n+2)).val < j.succ.val),
      if_neg (by simp : ¬j.castSucc.val+1 < (0 : Fin (n+3)).val),add_zero,zero_add,
      ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_castSucc,Fin.val_succ]
    by_cases h : k.val ≤ j.val
    · rw [if_pos (by omega),if_neg (by omega),add_zero,left j k h]
    rw [if_neg (by omega),if_pos (by omega),zero_add,right j k (by omega)]
  simp only [dec,Finset.sum_add_distrib]
  rw [e,add_assoc,ends,add_comm,sub_eq_add_neg]
end

section
set_option maxHeartbeats 1200000 in
lemma prism_vertices :
    let τ := fun n (i : Fin (n+1)) (k : Fin (n+2)) => if k.val ≤ i.val then (0 : Fin 2) else 1
    (∀ n, ∀ j : Fin (n+1), ∀ k : Fin (n+2), k.val ≤ j.val →
      j.succ.predAbove ∘ k.castSucc.succAbove = k.succAbove ∘ j.predAbove ∧
      τ (n+1) j.succ ∘ k.castSucc.succAbove = τ n j) ∧
    (∀ n, ∀ j : Fin (n+1), ∀ k : Fin (n+2), j.val < k.val →
      j.castSucc.predAbove ∘ k.succ.succAbove = k.succAbove ∘ j.predAbove ∧
      τ (n+1) j.castSucc ∘ k.succ.succAbove = τ n j) ∧
    (∀ n, ∀ j : Fin (n+1),
      j.succ.predAbove ∘ j.succ.castSucc.succAbove =
        j.castSucc.predAbove ∘ j.castSucc.succ.succAbove ∧
      τ (n+1) j.succ ∘ j.succ.castSucc.succAbove =
        τ (n+1) j.castSucc ∘ j.castSucc.succ.succAbove) ∧
    (∀ n, (0 : Fin (n+1)).predAbove ∘ (0 : Fin (n+2)).succAbove = id ∧
      τ n 0 ∘ (0 : Fin (n+2)).succAbove = fun _ => 1) ∧
    (∀ n, (Fin.last n).predAbove ∘ (Fin.last (n+1)).succAbove = id ∧
      τ n (Fin.last _) ∘ (Fin.last (n+1)).succAbove = fun _ => 0) := by
  intro τ
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n j k h
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ]
      split_ifs <;> first | rfl | omega
  · intro n j k h
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ]
      split_ifs <;> first | rfl | omega
  · intro n j
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ]
      split_ifs <;> first | rfl | omega
  · intro n
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ,Fin.val_zero,id_eq]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ,Fin.val_zero]
      split_ifs <;> first | rfl | omega
  · intro n
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ,Fin.val_last,id_eq]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ,Fin.val_last]
      split_ifs <;> first | rfl | omega
end

section
variable {E : Type} [TopologicalSpace E]

lemma mass_time {n : ℕ} (a : Fin 2) (y : BarySimplex n) :
    (_root_.stdSimplex.map (fun _ : Fin (n+1) => a) y).val 1 = if a=1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (n+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a=1 <;> simp [h,y.property.2]

set_option maxHeartbeats 1100000 in
lemma prism_maps (H : C(E × ℝ,E)) (f g : C(E,E)) (a : ∀ x,H (x,0)=f x)
    (b : ∀ x,H (x,1)=g x) :
    ∃ K : ∀ j, Simplex j E → Fin (j+1) → Simplex (j+1) E,
      (∀ n s i x, ∃ z, ∃ t∈Icc (0:ℝ) 1, K n s i x=H (s z,t)) ∧
      (∀ n s, ∀ j : Fin (n+1), ∀ k : Fin (n+2), k.val ≤ j.val →
        simplexFace (K (n+1) s j.succ) k.castSucc=K n (simplexFace s k) j) ∧
      (∀ n s, ∀ j : Fin (n+1), ∀ k : Fin (n+2), j.val < k.val →
        simplexFace (K (n+1) s j.castSucc) k.succ=K n (simplexFace s k) j) ∧
      (∀ n s, ∀ j : Fin (n+1),
        simplexFace (K (n+1) s j.succ) j.succ.castSucc =
        simplexFace (K (n+1) s j.castSucc) j.castSucc.succ) ∧
      (∀ n s, simplexFace (K n s 0) 0 = g.comp s) ∧
      (∀ n s, simplexFace (K n s (Fin.last _)) (Fin.last _) = f.comp s) := by
  let τ := fun n (i : Fin (n+1)) (k : Fin (n+2)) => if k.val ≤ i.val then (0 : Fin 2) else 1
  let K := fun n (s : Simplex n E) (i : Fin (n+1)) =>
    (⟨fun y => H (s (_root_.stdSimplex.map i.predAbove y), (_root_.stdSimplex.map (τ n i) y).val 1),
      by
        have c : Continuous (fun y : BarySimplex (n+1) => (_root_.stdSimplex.map (τ n i) y).val 1) :=
          (continuous_apply _).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map _))
        exact H.continuous.comp ((s.continuous.comp (_root_.stdSimplex.continuous_map _)).prodMk c)⟩ :
      Simplex (n+1) E)
  have face (n : ℕ) (s : Simplex n E) (i : Fin (n+1)) (k : Fin (n+2)) (y : BarySimplex n) :
      simplexFace (K n s i) k y =
        H (s (_root_.stdSimplex.map (i.predAbove ∘ k.succAbove) y),
          (_root_.stdSimplex.map (τ n i ∘ k.succAbove) y).val 1) := by
    simp only [simplexFace,ContinuousMap.comp_apply,K,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  obtain ⟨l,r,m,u,v⟩ := prism_vertices
  refine ⟨K,?_,?_,?_,?_,?_,?_⟩
  · intro n s i y
    let t := _root_.stdSimplex.map (τ n i) y
    exact ⟨_,t.val 1,⟨t.property.1 1,_root_.stdSimplex.le_one t 1⟩,rfl⟩
  · intro n s j k h
    obtain ⟨p,w⟩ := l n j k h
    apply ContinuousMap.ext
    intro x
    rw [face,p,w]
    simp only [K,τ,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  · intro n s j k h
    obtain ⟨p,w⟩ := r n j k h
    apply ContinuousMap.ext
    intro x
    rw [face,p,w]
    simp only [K,τ,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  · intro n s j
    obtain ⟨p,w⟩ := m n j
    apply ContinuousMap.ext
    intro x
    rw [face,face,p,w]
  · intro n s
    obtain ⟨p,w⟩ := u n
    apply ContinuousMap.ext
    intro x
    rw [face,p,w,_root_.stdSimplex.map_id_apply,mass_time,if_pos rfl,b]
    rfl
  · intro n s
    obtain ⟨p,w⟩ := v n
    apply ContinuousMap.ext
    intro x
    rw [face,p,w,_root_.stdSimplex.map_id_apply,mass_time,if_neg (by decide : (0:Fin 2)≠1),a]
    rfl
end

section
variable {E : Type} [TopologicalSpace E]

set_option maxHeartbeats 1800000 in
lemma prism_identity (H : C(E × ℝ,E)) (f g : C(E,E)) (a : ∀ x,H (x,0)=f x)
    (b : ∀ x,H (x,1)=g x) :
    let p := fun j (u : C(E,E)) =>
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => u.comp s)
    ∃ A : ∀ j, Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ j (U Y : Set E), (∀ x∈U, ∀ t∈Icc (0:ℝ) 1, H (x,t)∈Y) →
        ∀ c, ChainIn U c → ChainIn Y (A j c)) ∧
      ∀ n c, boundary (n+1) (A (n+1) c) = p (n+1) g c - p (n+1) f c - A n (boundary n c) := by
  intro p
  obtain ⟨K,supp,left,right,middle,front,back⟩ := prism_maps H f g a b
  let A := fun j => Finsupp.linearCombination ℚ (fun s : Simplex j E =>
    ∑ i, Finsupp.single (K j s i) ((-1 : ℚ)^i.val))
  refine ⟨A,?_,?_⟩
  · intro j U Y h c hc
    let B := Finsupp.supported ℚ ℚ {s : Simplex (j+1) E | ∀ t, s t∈Y}
    have bc : A j c ∈ B := by
      have u : c=∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
      rw [u,map_sum]
      apply Submodule.sum_mem
      intro s hs
      simp only [A,Finsupp.linearCombination_single]
      apply B.smul_mem
      apply Submodule.sum_mem
      intro i _
      apply Finsupp.single_mem_supported
      intro t
      obtain ⟨z,r,hr,e⟩ := supp j s i t
      rw [e]
      exact h _ (hc s (Finsupp.mem_support_iff.mp hs) z) _ hr
    exact fun s m => bc (Finsupp.mem_support_iff.mpr m)
  intro n c
  have single (s : Simplex (n+1) E) :
      boundary (n+1) (A (n+1) (Finsupp.single s 1)) =
        p (n+1) g (Finsupp.single s 1) - p (n+1) f (Finsupp.single s 1) -
        A n (boundary n (Finsupp.single s 1)) := by
    let P := fun (i : Fin (n+2)) (k : Fin (n+3)) =>
      (-1 : ℚ)^i.val • Finsupp.single (simplexFace (K (n+1) s i) k) ((-1 : ℚ)^k.val)
    let Q := fun (k : Fin (n+2)) (j : Fin (n+1)) =>
      (-1 : ℚ)^k.val • Finsupp.single (K n (simplexFace s k) j) ((-1 : ℚ)^j.val)
    have l (j : Fin (n+1)) (k : Fin (n+2)) (h : k.val≤j.val) :
        P j.succ k.castSucc= -Q k j := by
      simp only [P,Q,left n s j k h,Finsupp.smul_single,smul_eq_mul,
        Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg_one,neg_mul,Finsupp.single_neg]
      rw [mul_comm]
    have r (j : Fin (n+1)) (k : Fin (n+2)) (h : j.val < k.val) :
        P j.castSucc k.succ= -Q k j := by
      simp only [P,Q,right n s j k h,Finsupp.smul_single,smul_eq_mul,
        Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg,mul_one,Finsupp.single_neg]
      rw [mul_comm]
    have m (j : Fin (n+1)) : P j.succ j.succ.castSucc + P j.castSucc j.castSucc.succ=0 := by
      simp only [P,middle n s j,Finsupp.smul_single,smul_eq_mul,
        Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg,mul_one,neg_mul,neg_neg,
        Finsupp.single_neg,add_neg_cancel]
    have first : P 0 0=Finsupp.single (g.comp s) 1 := by
      simp only [P,front,Fin.val_zero,pow_zero,one_smul]
    have last : P (Fin.last _) (Fin.last _) = -Finsupp.single (f.comp s) 1 := by
      simp only [P,back,Finsupp.smul_single,smul_eq_mul,Fin.val_last,← pow_add]
      rw [show n+1+(n+2)=2*(n+1)+1 by omega,pow_succ,pow_mul]
      norm_num
    have t (u : C(E,E)) : p (n+1) u (Finsupp.single s 1)=Finsupp.single (u.comp s) 1 :=
      Finsupp.mapDomain_single
    simp only [t,A,boundary,Finsupp.linearCombination_single,one_smul,map_sum,Finset.smul_sum]
    exact (prism_sum P Q l r m).trans (by rw [first,last,← sub_eq_add_neg])
  let L := (boundary (n+1)).comp (A (n+1))
  let M := p (n+1) g - p (n+1) f - (A n).comp (boundary n)
  change L c=M c
  have u : c=∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [u,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have v : Finsupp.single s (c s) = c s • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [v,map_smul,map_smul]
  exact congrArg (fun x : Chain (n+1) E => c s • x) (single s)
end

section
variable {E : Type} [TopologicalSpace E]

lemma stays_fixed {j : ℕ} {c : Chain j E} (u : Simplex j E → Simplex j E)
    (e : ∀ s, c s≠0 → u s=s) : Finsupp.lmapDomain ℚ ℚ u c=c := by
  have a : c = ∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [a,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact Finsupp.mapDomain_single.trans (by rw [e s (Finsupp.mem_support_iff.mp hs)])

lemma through_projection (j : ℕ) (t : ℝ) (a : Chain j E) :
    let p := (⟨Prod.fst,continuous_fst⟩ : C(E × ℝ,E))
    let i := (⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩ : C(E,E × ℝ))
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j (E × ℝ) => p.comp s)
      (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => i.comp s) a) = a := by
  intro p i
  have v : a = ∑ s∈a.support, Finsupp.single s (a s) := (Finsupp.sum_single a).symm
  rw [v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have r : Finsupp.lmapDomain ℚ ℚ (fun u : Simplex j E => i.comp u) (Finsupp.single s (a s))
      = Finsupp.single (i.comp s) (a s) := Finsupp.mapDomain_single
  rw [r]
  exact Finsupp.mapDomain_single

lemma graph_near {j : ℕ} {U : Set E} {q : Dual ℚ (Chain (j+1) E)}
    (h : ∀ c, ChainIn U c → IsCycle c → q c=0) :
    let attach := fun t : ℝ => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E =>
      (⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩ : C(E,E × ℝ)).comp s)
    let proj := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) (E × ℝ) =>
      (⟨Prod.fst,continuous_fst⟩ : C(E × ℝ,E)).comp s)
    ∃ m : Dual ℚ (Chain j E), ∀ L : ℝ → Set E,
      (∀ t∈Icc (0:ℝ) 1, L t ⊆ U) →
      ∀ a b : Chain j E, ∀ w : Chain (j+1) (E × ℝ),
      ChainIn {y | y.2∈Icc (0:ℝ) 1 ∧ y.1∈L y.2} w →
      boundary j w=attach 1 b-attach 0 a → m b-m a=q (proj w) := by
  intro attach proj
  obtain ⟨m,em⟩ := near_is_zero U q h
  refine ⟨m,?_⟩
  intro L hl a b w iw bw
  let p := (⟨Prod.fst,continuous_fst⟩ : C(E × ℝ,E))
  have ip : ChainIn U (proj w) := push_inside p (fun _ i => hl _ i.1 i.2) iw
  have d : boundary j (proj w)=b-a := by
    have r := project_boundary j p w
    dsimp only at r
    rw [r,bw,map_sub,through_projection j 1 b,through_projection j 0 a]
  rw [← em _ ip,d,map_sub]
end

section
variable {E : Type} [TopologicalSpace E]

lemma move_cycle {j : ℕ} {U Y Z : Set E} (H : C(E × ℝ,E))
    (a : ∀ x∈U, H (x,0)=x ∧ H (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, H (x,t)∈Y)
    {c : Chain (j+1) E} (i : ChainIn U c) (w : IsCycle c) :
    ∃ d, ChainIn Z d ∧ IsCycle d ∧ ∃ b, ChainIn Y b ∧ boundary (j+1) b=d-c := by
  let f := (⟨fun x => H (x,0),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(E,E))
  let g := (⟨fun x => H (x,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(E,E))
  let p := fun u : C(E,E) => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) E => u.comp s)
  have fixed : p f c = c := by
    apply stays_fixed
    intro s m
    exact ContinuousMap.ext (fun x => (a _ (i s m x)).1)
  obtain ⟨A,r,t⟩ := prism_identity H f g (fun _ => rfl) (fun _ => rfl)
  have ig : ChainIn Z (p g c) := push_inside g (fun x u => (a x u).2.1) i
  refine ⟨p g c,ig,project_cycle g w,A (j+1) c,
    r _ U Y (fun x u => (a x u).2.2) _ i,?_⟩
  have step : boundary (j+1) (A (j+1) c) = p g c - p f c - A j (boundary j c) := t j c
  change boundary j c=0 at w
  rw [step,w,map_zero,sub_zero,fixed]

lemma contradiction_near {j : ℕ} {U Y Z : Set E} (H : C(E × ℝ,E))
    (a : ∀ x∈U, H (x,0)=x ∧ H (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, H (x,t)∈Y)
    (q : Dual ℚ (Chain (j+1) E))
    (y : ∀ b, ChainIn Y b → q (boundary (j+1) b)=0)
    (z : ∀ d, ChainIn Z d → IsCycle d → q d=0) :
    ∀ c, ChainIn U c → IsCycle c → q c=0 := by
  intro c i w
  obtain ⟨d,m,g,u,t,e⟩ := move_cycle H a i w
  have r := y u t
  rw [e,map_sub,z d m g,zero_sub,neg_eq_zero] at r
  exact r
end

section
set_option maxHeartbeats 1400000 in
lemma reindex_smooth {n N d : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (e : Fin (N+1) ≃ Fin (n+1)) (s : SmoothProj n d X)
    (m : ∀ y, y∈Y ↔ ∃ x∈X, ∀ i j, y (i,j)=x (e i,e j)) :
    SmoothProj N d Y := by
  let L : HSpace n ≃L[ℝ] HSpace N :=
    { toFun := fun x a => x (e a.1,e a.2)
      invFun := fun y a => y (e.symm a.1,e.symm a.2)
      left_inv := by intro x; funext a; simp
      right_inv := by intro x; funext a; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      continuous_toFun := continuous_pi fun _ => continuous_apply _
      continuous_invFun := continuous_pi fun _ => continuous_apply _ }
  have tr (z : Fin (n+1) → ℂ) : projPt (z ∘ e) = L (projPt z) := by
    funext a
    change z (e a.1) * star (z (e a.2)) / (∑ i, z (e i) * star (z (e i))) =
      z (e a.1) * star (z (e a.2)) / (∑ i, z i * star (z i))
    rw [Equiv.sum_comp e (fun i => z i * star (z i))]
  have nz (z : Fin (n+1) → ℂ) (h : z≠0) : z ∘ e ≠ 0 := by
    intro a
    apply h
    funext i
    simpa using congrFun a (e.symm i)
  have image : Y=L '' X := by
    ext y
    rw [m y]
    constructor
    · rintro ⟨x,h,a⟩
      exact ⟨x,h,funext fun ⟨i,j⟩ => (a i j).symm⟩
    rintro ⟨x,h,rfl⟩
    exact ⟨x,h,fun _ _ => rfl⟩
  rw [image]
  refine ⟨?_,s.2.1.image L L.continuous.continuousOn,?_⟩
  · obtain ⟨A,t,u⟩ := s.1
    refine ⟨MvPolynomial.rename e.symm '' A,?_,?_⟩
    · rintro _ ⟨a,h,rfl⟩
      obtain ⟨k,w⟩ := t a h
      exact ⟨k,w.rename_isHomogeneous⟩
    intro y
    constructor
    · rintro ⟨x,k,rfl⟩
      obtain ⟨z,v,rfl,eqn⟩ := (u x).mp k
      refine ⟨z ∘ e,nz z v,tr z,?_⟩
      rintro _ ⟨b,h,rfl⟩
      rw [MvPolynomial.eval_rename,Function.comp_assoc,e.self_comp_symm,Function.comp_id]
      exact eqn b h
    rintro ⟨z,v,rfl,eqn⟩
    have a : z ∘ e.symm ≠ 0 := by
      intro h
      apply v
      funext i
      simpa using congrFun h (e i)
    refine ⟨projPt (z ∘ e.symm),(u _).mpr ⟨_,a,rfl,?_⟩,?_⟩
    · intro b h
      rw [← MvPolynomial.eval_rename]
      exact eqn _ ⟨b,h,rfl⟩
    rw [← tr,Function.comp_assoc,e.symm_comp_self,Function.comp_id]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,V,g,r,⟨o,dg,maps⟩,v,h,z,c,t,i⟩ := s.2.2 _ hx
  let g' := fun a => g a ∘ e
  have f : (fun a => projPt (g' a))=L ∘ (fun a => projPt (g a)) :=
    funext fun a => tr (g a)
  have iv : L '' X ∩ (L.symm ⁻¹' V) = L '' (X ∩ V) := by
    ext y
    constructor
    · rintro ⟨⟨u,b,rfl⟩,p⟩
      exact ⟨u,⟨b,by simpa using p⟩,rfl⟩
    rintro ⟨u,⟨b,p⟩,rfl⟩
    exact ⟨⟨u,b,rfl⟩,by simpa using p⟩
  refine ⟨U,L.symm ⁻¹' V,g',r ∘ L.symm,⟨o,?_,?_⟩,v.preimage L.symm.continuous,
    by simpa using h,?_,?_,?_,?_⟩
  · exact differentiableOn_pi.mpr fun j =>
      (differentiableOn_pi.mp dg) (e j)
  · intro u h
    exact ⟨nz _ (maps u h).1,_,(maps u h).2,(tr (g u)).symm⟩
  · rw [f,Set.image_comp,z,iv]
  · rw [iv]
    exact c.comp L.symm.continuous.continuousOn (by
      rintro _ ⟨u,b,rfl⟩
      simpa using b)
  · intro u hu
    change r (L.symm (projPt (g u ∘ e)))=u
    rw [tr,L.symm_apply_apply,t _ hu]
  intro u hu
  rw [f,L.comp_fderiv]
  exact L.injective.comp (i _ hu)

lemma smooth_one {n d : ℕ} {Y : Set (HSpace n)} (h : SmoothProj n d Y)
    {N : ℕ} (e : Fin (N+1) ≃ (Fin 1 → Fin (n+1))) :
    SmoothProj N d {y | ∃ x : Fin 1 → HSpace n, (∀ i, x i∈Y) ∧
      ∀ i j, y (i,j)=∏ r, x r (e i r, e j r)} := by
  apply reindex_smooth (e.trans (Equiv.funUnique _ _)) h
  intro y
  constructor
  · rintro ⟨x,m,t⟩
    refine ⟨x 0,m 0,?_⟩
    intro i j
    rw [t,Fin.prod_univ_one]
    rfl
  rintro ⟨x,m,t⟩
  refine ⟨fun _ => x,fun _ => m,?_⟩
  intro i j
  rw [Fin.prod_univ_one]
  exact t i j
end

end Route04.Sections
end

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1
open Set Submodule Module OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

/-- Perfect rational duality in diagonal type. -/
def H1 : Prop :=
  let B := fun n k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
  let W := fun n d k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x=0}
  let D := fun n d k (X : Set (HSpace n)) (f : Dual ℚ (Chain (2*k) (HSpace n))) =>
    B n k X ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
    (∀ f : Dual ℚ (Chain (2*k) (HSpace n)), B n k X ≤ f.ker →
      ∃ q, D n d k X q ∧ ∀ c∈W n d k X, q c=f c) ∧
    (∀ q, D n d k X q → W n d k X ≤ q.ker → ∀ c, ChainIn X c → IsCycle c → q c=0)

/-- Ordinary images of proper supports, from smooth sources.
The maps respect support and Hodge cycles, and pull back diagonal covectors. -/
def H2 : Prop :=
  let B := fun n k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
  let W := fun n d k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x=0}
  let D := fun n d k (X : Set (HSpace n)) (f : Dual ℚ (Chain (2*k) (HSpace n))) =>
    B n k X ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
  let S := fun n k (X : Set (HSpace n)) => B n k X ⊔
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}
  let push := fun j n N (F : C(HSpace n,HSpace N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace n) => F.comp v)
  ∀ p N Y, SmoothProj N (2*(p+1)) Y →
    ∀ Z ⊆ Y, SmallSupport N (2*p+1) Z →
    let k := p+1
    let j := 2*k
    ∀ c : Chain j (HSpace N), ChainIn Z c → IsCycle c →
      c∈B N k Y ⊔ span ℚ {x : Chain j (HSpace N) |
        ∃ (n : ℕ) (T : Set (HSpace n)), SmoothProj n (2*p+1) T ∧
        ∃ F : C(HSpace n,HSpace N), MapsTo F T Z ∧
          (∀ b∈S n k T, push j n N F b∈S N k Y) ∧
          (∀ b∈W n (2*p+1) k T, push j n N F b∈W N (2*k) k Y) ∧
          (∀ q, D N (2*k) k Y q → D n (2*p+1) k T (q.comp (push j n N F))) ∧
          ∃ b, ChainIn T b ∧ IsCycle b ∧ push j n N F b=x}

/-- Simultaneous obstruction on arbitrarily small neighborhoods.
No boundary or support conclusion on the central divisor is assumed. -/
def H3 : Prop :=
 ∀ p : ℕ,
   let k := p+1
   let d := 2*k
   let j := 2*p+1
   let m := 4*k+1
   ∀ N (e : Fin (N+1) ≃ (Fin m → Fin 3)),
   let V := HSpace N
   let A := {y : V | ∃ x : Fin m → HSpace 2,
     (∀ i, ∃ z : Fin 3 → ℂ, z≠0 ∧ projPt z=x i ∧ z 0^3+z 1^3+z 2^3=0) ∧
     ∀ i l, y (i,l)=∏ r, x r (e i r,e l r)}
   let T := Chain d V
   let B := fun X => span ℚ {c : T | ∃ b, ChainIn X b ∧ boundary d b=c}
   ∀ Y ⊆ A, SmoothProj N d Y →
   let W := span ℚ {c : T | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
     ∀ η, OffDiagonalTest Y d k η → period η c=0}
   ∀ q : Dual ℚ T, B Y ≤ q.ker → (∃ c∈W ⊓ B A, q c≠0) →
   ∀ η : AmbientForm V d, (∀ r : ℕ, ContDiff ℝ r η) →
   (∀ (U : Set (HChartSpace d)) g, HolLiftInto Y U g → ∀ x∈U,
     let a := fun u => projPt (g u)
     let D := fderiv ℝ a x
     (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
       η (a x) (fun i => D (z • v i))=z^k*star z^k*η (a x) (D ∘ v)) →
   (∀ c, (ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c) → (q c:ℂ)=period η c) →
   let I := Icc (0:ℝ) 1
   let B' := Chain j V
   let i := fun t : ℝ => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j V =>
     s.prodMk (ContinuousMap.const _ t))
   let P := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) (V × ℝ) =>
     (⟨Prod.fst,continuous_fst⟩ : C(V × ℝ,V)).comp s)
   ∃ Z ⊆ Y, SmallSupport N j Z ∧
   (∃ U, IsOpen U ∧ Z ⊆ U ∧ ∃ R : C(V × ℝ,V), ∀ x∈Y ∩ U,
     R (x,0)=x ∧ R (x,1)∈Z ∧ ∀ t∈I, R (x,t)∈Y) ∧
   ∀ U, IsOpen U → Z ⊆ U →
   ∃ K ⊆ Y ∩ U, SmoothProj N j K ∧ ¬∃ f : Dual ℚ B', ∀ L : ℝ → Set V,
     L 0=K → L 1=K → (∀ t∈I, SmoothProj N j (L t) ∧ L t ⊆ Y ∩ U) →
     let G := {y : V × ℝ | y.2∈I ∧ y.1∈L y.2}
     (∃ b, ∃ h : ℝ → MvPolynomial (Fin (N+1)) ℂ,
       (∀ z, ContinuousOn (fun t => MvPolynomial.eval z (h t)) I) ∧ ∀ t∈I,
       (h t).IsHomogeneous b ∧ L t={x∈Y | ∃ z, z≠0 ∧ projPt z=x ∧ MvPolynomial.eval z (h t)=0}) →
     ∀ a b : B', ChainIn K a → IsCycle a → ChainIn K b → IsCycle b →
     ∀ w, ChainIn G w → boundary j w=i 1 b-i 0 a → f b-f a=q (by exact P w)

open Route04.Sections

set_option maxHeartbeats 5200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1.H1
  intro r sg E push generated
  let B := fun n k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
  let W := fun n d k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x=0}
  let D := fun n d k (X : Set (HSpace n)) (f : Dual ℚ (Chain (2*k) (HSpace n))) =>
    B n k X ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
  let detects := fun (p N : ℕ) (Y A : Set (HSpace N)) =>
    let V := HSpace N
    let k := p+1
    let j := 2*p+1
    let attach := fun t : ℝ => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j V =>
      (⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩ : C(V,V × ℝ)).comp s)
    let proj := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) (V × ℝ) =>
      (⟨Prod.fst,continuous_fst⟩ : C(V × ℝ,V)).comp s)
    ∀ q, D N (2*k) k Y q → (∃ c∈W N (2*k) k Y ⊓ B N k A, q c≠0) →
    ∃ Z ⊆ Y, SmallSupport N j Z ∧
    (∃ U, IsOpen U ∧ Z ⊆ U ∧ ∃ R : C(V × ℝ,V),
      ∀ x∈Y ∩ U, R (x,0)=x ∧ R (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, R (x,t)∈Y) ∧
    ∀ U, IsOpen U → Z ⊆ U → ∃ K ⊆ Y ∩ U, SmoothProj N j K ∧
      ¬∃ m : Dual ℚ (Chain j V), ∀ L : ℝ → Set V, L 0=K → L 1=K →
        (∀ t∈Icc (0:ℝ) 1, SmoothProj N j (L t) ∧ L t ⊆ Y ∩ U) →
        (∃ d, ∃ f : ℝ → MvPolynomial (Fin (N+1)) ℂ,
          (∀ z, ContinuousOn (fun t => MvPolynomial.eval z (f t)) (Icc (0:ℝ) 1)) ∧
          ∀ t∈Icc (0:ℝ) 1, (f t).IsHomogeneous d ∧ L t =
            {x∈Y | ∃ z, z≠0 ∧ projPt z=x ∧ MvPolynomial.eval z (f t)=0}) →
        ∀ a b : Chain j V, ChainIn K a → IsCycle a → ChainIn K b → IsCycle b →
        ∀ w : Chain (j+1) (V × ℝ),
          ChainIn {y | y.2∈Icc (0:ℝ) 1 ∧ y.1∈L y.2} w →
          boundary j w = attach 1 b-attach 0 a → m b-m a=q (by exact proj w)
  have gen (p N : ℕ) (Y A : Set (HSpace N)) (s : SmoothProj N (2*(p+1)) Y)
      (test : detects p N Y A) : generated p N Y A := by
    intro c hc
    by_contra bad
    obtain ⟨f,nz,ann⟩ := Submodule.exists_le_ker_of_notMem bad
    have fb : B N (p+1) Y ≤ f.ker := le_trans le_sup_left ann
    obtain ⟨q,d,agree⟩ := (h1 N _ Y s (p+1) (by omega)).1 f fb
    have dn : q c ≠ 0 := by rw [agree c hc.1]; exact nz
    obtain ⟨Z,sub,sz,⟨U,o,i,R,hr⟩,obst⟩ := test q d ⟨c,hc,dn⟩
    have zero : ∀ w : Chain (2*(p+1)) (HSpace N), ChainIn Z w → IsCycle w → q w=0 := by
      intro w wz cw
      have hw := h2 p N Y s Z sub sz w wz cw
      have applyker {V : Type} [AddCommGroup V] [Module ℚ V] {a : V}
          {B : Submodule ℚ V} {T : Set V} {q : Dual ℚ V}
          (g : a∈B ⊔ span ℚ T) (u : B ≤ q.ker) (v : ∀ x∈T, q x=0) : q a=0 :=
        LinearMap.mem_ker.mp ((sup_le u (Submodule.span_le.mpr
          (fun x j => LinearMap.mem_ker.mpr (v x j)))) g)
      refine applyker hw d.1 ?_
      rintro _ ⟨n,T,t,F,m,fs,fw,fd,b,bt,cb,rfl⟩
      have ker : W n (2*p+1) (p+1) T ≤ (q.comp (push (2*(p+1)) n N F)).ker := by
        intro x hx
        rw [LinearMap.mem_ker,LinearMap.comp_apply,agree _ (fw x hx)]
        apply LinearMap.mem_ker.mp
        apply ann
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨n,T,t,F,Z,sub,sz,m,fs,x,hx,rfl⟩)
      exact (h1 n (2*p+1) T t (p+1) (by omega)).2 _ (fd q d) ker b bt cb
    have y : ∀ b, ChainIn Y b → q (boundary (2*(p+1)) b)=0 :=
      fun b j => LinearMap.mem_ker.mp (d.1 (Submodule.subset_span ⟨b,j,rfl⟩))
    have z := contradiction_near (j:=2*p+1) R hr q y zero
    obtain ⟨m,hm⟩ := graph_near z
    obtain ⟨K,_,_,none⟩ := obst U o i
    apply none
    refine ⟨m,?_⟩
    intro L _ _ hl _ a b _ _ _ _ w iw bw
    exact hm L (fun t u => (hl t u).2) a b w iw bw
  intro p t A N Y i s
  let S := fun M (e : Fin (M+1) ≃ (Fin (4*t+1) → Fin 3)) =>
    {y : HSpace M | ∃ x : Fin (4*t+1) → HSpace 2, (∀ i, x i∈E) ∧
      ∀ i l, y (i,l)=∏ r, x r (e i r,e l r)}
  have test (M : ℕ) (e : Fin (M+1) ≃ (Fin (4*t+1) → Fin 3))
      (X : Set (HSpace M)) (j : X ⊆ S M e) (x : SmoothProj M (2*t) X) :
      detects p M X (S M e) := by
    intro q d ne
    obtain ⟨a,η,b,c,g⟩ := d
    exact h3 p M e X j x q a ne η b c g
  let e : Fin (N+1) ≃ (Fin (4*t+1) → Fin 3) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow (4*t+1) 3 (by omega))])
  refine ⟨gen p N Y A s (test N e Y i s),?_⟩
  let M := (N+1)^1-1
  let u : Fin (M+1) ≃ (Fin 1 → Fin (N+1)) := Fintype.equivOfCardEq
    (by simp [M,Nat.sub_add_cancel (Nat.one_le_pow 1 (N+1) (by omega))])
  let v := (u.trans (Equiv.funUnique _ _)).trans e
  have eq : sg N A 1=S M v := by
    ext y
    constructor
    · rintro ⟨x,h,g⟩
      obtain ⟨z,l,r⟩ := h 0
      refine ⟨z,l,?_⟩
      intro a b
      rw [g,Fin.prod_univ_one]
      exact r _ _
    rintro ⟨z,l,r⟩
    let x : HSpace N := fun a => ∏ j, z j (e a.1 j,e a.2 j)
    refine ⟨fun _ => x,fun _ => ⟨z,l,fun _ _ => rfl⟩,?_⟩
    intro a b
    rw [Fin.prod_univ_one]
    exact r a b
  have h : sg N Y 1 ⊆ sg N A 1 := by
    rintro y ⟨x,j,g⟩
    exact ⟨x,fun a => i (j a),g⟩
  have y : SmoothProj M (2*t) (sg N Y 1) := smooth_one s u
  rw [eq] at h ⊢
  exact gen p M _ _ y (test M v _ h y)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1
