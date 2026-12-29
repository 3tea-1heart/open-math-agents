import OMAStatements.S_mo_134280_c2

/-!
# Sharp Laplacian loss on removing a Hamiltonian cycle

Credit: @mjkang-estrella using OpenAI Codex (gpt-6.3-astra).
Question by Felix Goldberg, https://mathoverflow.net/questions/134280
Corrected sharp statement and the Rayleigh quotient strategy by
@yhay81. The earlier edition in the catalogue treats a qualitative
lower bound via compactness.

Let n be the number of vertices and g = 2 - 2 cos (2π/n). We index the
actual Hamiltonian walk by residues and identify the difference D of
the two Laplacians directly with the cyclic second difference. Fourier
inversion shows that its centered eigenvectors have eigenvalue at
least g, and the real part of the first character attains g.

Subtract (g/n) times the Laplacian of the complete graph from D.
The resulting matrix kills constants. A negative eigenvector would be
centered, hence an eigenvector of D with eigenvalue below g. Thus the
matrix is positive semidefinite. Testing the two graph Laplacians on
centered eigenvectors proves the bound. The zero eigenvalue case uses
the first character separately. The complete graph attains equality
for each vertex type of size at least three.
-/

namespace SharpCycle

open Matrix Finset SimpleGraph
open scoped Classical ZMod
noncomputable section

def gap (n : ℕ) : ℝ := 2 - 2 * Real.cos (2 * Real.pi / n)

theorem gap_nonneg (n : ℕ) : 0 ≤ gap n := by
  unfold gap
  linarith only [Real.cos_le_one (2 * Real.pi / n)]

section Fourier
variable {n : ℕ} [NeZero n]

theorem char_int (j : ℤ) :
    (ZMod.stdAddChar (j : ZMod n)).re = Real.cos (2 * Real.pi * j / n) := by
  rw [ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem char_bound (j : ZMod n) (hj : j ≠ 0) :
    (ZMod.stdAddChar j).re ≤ Real.cos (2 * Real.pi / n) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ht : j.valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero j).mp hj
  have hlow : (1 : ℝ) ≤ |(j.valMinAbs : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |j.valMinAbs| by rw [le_abs]; omega)
  have hhigh : 2 * |(j.valMinAbs : ℝ)| ≤ n := by
    rw [← Int.cast_abs]
    obtain ⟨h₁,h₂⟩ := j.valMinAbs_mem_Ioc
    exact_mod_cast (show 2 * |j.valMinAbs| ≤ (n : ℤ) by
      rw [← abs_of_nonneg (by decide : (0:ℤ) ≤ 2), ← abs_mul, abs_le]; omega)
  have he := char_int (n := n) j.valMinAbs
  rw [ZMod.coe_valMinAbs] at he
  rw [he, ← Real.cos_abs, abs_div, abs_mul, abs_of_pos hp,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ((div_le_iff₀ hp).mpr ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_left hhigh Real.pi_pos.le]
  · exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hlow) hp.le

private theorem shift (x : ZMod n → ℂ) (k a : ZMod n) :
    (∑ i, ZMod.stdAddChar (-(i*k)) * x (i+a)) =
      ZMod.stdAddChar (a*k) * ZMod.dft x k := by
  rw [ZMod.dft_apply,mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ ?_
  intro i
  simp only [Equiv.coe_addRight,smul_eq_mul,← mul_assoc,← AddChar.map_add_eq_mul]
  rw [show a*k + -((i+a)*k) = -(i*k) by ring]

private theorem diagonalize {x : ZMod n → ℝ} (hx : x ≠ 0) (hs : ∑ i, x i = 0)
    {t : ℝ} (h : ∀ i, 2 * x i - x (i + 1) - x (i - 1) = t * x i) :
    gap n ≤ t := by
  let y : ZMod n → ℂ := fun i => x i
  have hy : y ≠ 0 := by
    intro he
    apply hx
    funext i
    simpa [y] using congrFun he i
  have hz : ZMod.dft y ≠ 0 := (map_ne_zero_iff ZMod.dft ZMod.dft.injective).mpr hy
  obtain ⟨k,hk⟩ : ∃ k, ZMod.dft y k ≠ 0 := by
    by_contra! nh
    exact hz (funext nh)
  have hk0 : k ≠ 0 := by
    intro e
    apply hk
    rw [e,ZMod.dft_apply_zero]
    simpa [y] using (congrArg Complex.ofReal hs)
  have eq (i : ZMod n) : 2 * y i - y (i+1) - y (i + -1) = (t : ℂ) * y i := by
    simpa [y, sub_eq_add_neg] using congrArg Complex.ofReal (h i)
  have H : 2 * ZMod.dft y k - ZMod.stdAddChar (1*k) * ZMod.dft y k -
      ZMod.stdAddChar (-1*k) * ZMod.dft y k = (t : ℂ) * ZMod.dft y k := by
    rw [← shift y k 1,← shift y k (-1),ZMod.dft_apply]
    simp only [smul_eq_mul,mul_sum,← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination ZMod.stdAddChar (-(i*k)) * eq i
  have he : 2 - (ZMod.stdAddChar k + ZMod.stdAddChar (-k)) = (t : ℂ) := by
    apply mul_right_cancel₀ hk
    rw [one_mul, neg_one_mul] at H
    linear_combination H
  rw [AddChar.map_neg_eq_conj,Complex.add_conj] at he
  have he' : 2 - 2 * (ZMod.stdAddChar k).re = t := by exact_mod_cast he
  unfold gap
  linarith only [he', char_bound k hk0]

theorem mode [Nontrivial (ZMod n)] :
    ∃ x : ZMod n → ℝ, x ≠ 0 ∧ (∑ i, x i) = 0 ∧
      ∀ i, 2 * x i - x (i+1) - x (i-1) = gap n * x i := by
  refine ⟨fun i => (ZMod.stdAddChar i).re,?_,?_,?_⟩
  · intro h
    simpa [AddChar.map_zero_eq_one] using congrFun h 0
  · have hz : ∑ i : ZMod n, ZMod.stdAddChar (1*i) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n one_ne_zero)
    simpa [Complex.re_sum] using congrArg Complex.re hz
  · intro i
    have h1 : (ZMod.stdAddChar (1 : ZMod n)).re = Real.cos (2 * Real.pi / n) := by
      simpa using char_int (n := n) 1
    have he : ZMod.stdAddChar (i+1) + ZMod.stdAddChar (i-1) =
        ZMod.stdAddChar i * ((2 * Real.cos (2 * Real.pi / n) : ℝ) : ℂ) := by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,← mul_add,
        AddChar.map_neg_eq_conj, Complex.add_conj,h1]
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hh
    unfold gap
    linarith only [hh]

end Fourier

section Walk

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem complete_tour (hn : 3 ≤ Fintype.card V) :
    ∃ (a : V) (c : (⊤ : SimpleGraph V).Walk a a), c.IsHamiltonianCycle := by
  let l := (Finset.univ : Finset V).toList
  have hl : l.length = Fintype.card V := by simp [l]
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc : l.IsChain (⊤ : SimpleGraph V).Adj := by
    simp only [show (⊤ : SimpleGraph V).Adj = (fun x y => x ≠ y) by
      funext x y; exact propext (top_adj _ _)]
    exact (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).isChain
  let p := Walk.ofSupport l hne hc
  have hp : p.IsPath := by rw [Walk.isPath_def,Walk.support_ofSupport];exact Finset.nodup_toList _
  have hh : p.IsHamiltonian := hp.isHamiltonian_of_mem (by simp [p,Walk.support_ofSupport,l])
  have hlen := hh.length_eq
  have ha : (⊤ : SimpleGraph V).Adj (l.getLast hne) (l.head hne) := by
    rw [top_adj]
    intro he
    have e : p.getVert p.length = p.getVert 0 := by rw [Walk.getVert_length,Walk.getVert_zero]; exact he
    have h := hp.getVert_injOn (le_refl p.length) (Nat.zero_le p.length) e
    omega
  refine ⟨_, Walk.cons ha p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy, Walk.length_cons]
    exact ⟨hp,by omega⟩
  · rw [Walk.length_cons]
    omega

variable {G : SimpleGraph V} {a : V} {c : G.Walk a a} {n : ℕ} [NeZero n]

theorem cyclic_order (hc : c.IsHamiltonianCycle) (hn : n = Fintype.card V) :
    ∃ e : ZMod n ≃ V, ∀ i v, s(e i,v) ∈ c.edgeSet ↔
      v = e (i+1) ∨ v = e (i-1) := by
  have hl : c.length = n := hc.length_eq.trans hn.symm
  let f : ZMod n → V := fun i => c.getVert i.val
  have hf : Function.Injective f := by
    intro i j h
    have hi := i.val_lt
    have hj := j.val_lt
    apply ZMod.val_injective n
    exact hc.isCycle.getVert_injOn' (by change i.val ≤ c.length - 1;omega)
      (by change j.val ≤ c.length - 1;omega) h
  let e : ZMod n ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,(ZMod.card n).trans hn⟩)
  have he (j : ℕ) (hj : j ≤ n) : e (j : ZMod n) = c.getVert j := by
    change c.getVert (j : ZMod n).val = _
    rcases hj.eq_or_lt with h|h
    · subst j
      simp [← hl]
    · rw [ZMod.val_natCast_of_lt h]
  have hnxt (j : ℕ) (hj : j < n) :
      e ((j : ZMod n) + 1) = c.getVert (j+1) := by
    rw [← Nat.cast_succ]
    exact he _ hj
  have hm (i : ZMod n) : s(e i, e (i+1)) ∈ c.edgeSet := by
    rw [Walk.mem_edgeSet,c.mk_mem_edges_iff_exists]
    have ht := hnxt i.val i.val_lt
    rw [ZMod.natCast_zmod_val] at ht
    exact ⟨i.val,hl.symm ▸ i.val_lt, by rw [ht];rfl⟩
  refine ⟨e,?_⟩
  intro i v
  constructor
  · rw [Walk.mem_edgeSet,c.mk_mem_edges_iff_exists]
    rintro ⟨j,hj,hh⟩
    rw [hl] at hj
    rw [← he j hj.le,← hnxt j hj,Sym2.eq_iff] at hh
    rcases hh with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inl (by rw [← e.injective h];exact h'.symm)
    · exact Or.inr (by rw [← e.injective h',add_sub_cancel_right];exact h.symm)
  · rintro (rfl|rfl)
    · exact hm i
    · simpa only [sub_add_cancel,Sym2.eq_swap] using hm (i-1)

theorem tour_matrix (hc : c.IsHamiltonianCycle) (hn : n = Fintype.card V)
    (hn' : 3 ≤ n) :
    ∃ e : ZMod n ≃ V, ∀ (x : V → ℝ) (i : ZMod n),
      ((G.lapMatrix ℝ - (G.deleteEdges c.edgeSet).lapMatrix ℝ) *ᵥ x) (e i) =
        2 * x (e i) - x (e (i+1)) - x (e (i-1)) := by
  let : Fact (2 < n) := ⟨hn'⟩
  obtain ⟨e,he⟩ := cyclic_order hc hn
  refine ⟨e,?_⟩
  intro x i
  let u := e (i+1)
  let v := e (i-1)
  have huv : u ≠ v := by
    intro h
    have ht := e.injective h
    rw [sub_eq_add_neg] at ht
    exact ZMod.neg_one_ne_one (add_left_cancel ht).symm
  let H := G.deleteEdges c.edgeSet
  have hnbr : G.neighborFinset (e i) = insert u (insert v (H.neighborFinset (e i))) := by
    ext w
    rw [mem_neighborFinset,mem_insert,mem_insert,mem_neighborFinset,deleteEdges_adj]
    have hst : w = u ∨ w = v → G.Adj (e i) w := fun hw =>
      c.adj_of_mem_edges ((he i w).mpr hw)
    rw [he]
    change G.Adj (e i) w ↔ w = u ∨ w = v ∨ G.Adj (e i) w ∧ ¬ (w = u ∨ w = v)
    tauto
  have hnu : u ∉ H.neighborFinset (e i) := by
    rw [mem_neighborFinset,deleteEdges_adj,he]
    exact fun h => h.2 (Or.inl rfl)
  have hnv : v ∉ H.neighborFinset (e i) := by
    rw [mem_neighborFinset,deleteEdges_adj,he]
    exact fun h => h.2 (Or.inr rfl)
  have hu : u ∉ insert v (H.neighborFinset (e i)) := by simp [huv,hnu]
  rw [sub_mulVec,Pi.sub_apply,lapMatrix_mulVec_apply,lapMatrix_mulVec_apply,
    ← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree, hnbr,
    card_insert_of_notMem hu,card_insert_of_notMem hnv,sum_insert hu,sum_insert hnv]
  push_cast
  dsimp [u,v,H]
  ring

theorem complete_mul (x : V → ℝ) (v : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x) v =
      (Fintype.card V : ℝ) * x v - ∑ w, x w := by
  rw [lapMatrix_mulVec_apply,← card_neighborFinset_eq_degree,neighborFinset_top]
  have he : ({v} : Finset V)ᶜ = Finset.univ.erase v := by ext; simp
  rw [he,card_erase_of_mem (mem_univ v),card_univ,sum_erase_eq_sub (mem_univ v),
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩),Nat.cast_one]
  ring

end Walk

section Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} {t : ℝ}

private theorem vector_of_mem (ht : t ∈ spectrum ℝ A) :
    ∃ x : V → ℝ, x ≠ 0 ∧ A *ᵥ x = t • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at ht
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

private theorem mem_of_vector {x : V → ℝ} (hx : x ≠ 0) (he : A *ᵥ x = t • x) :
    t ∈ spectrum ℝ A := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩

private theorem psd_of_test (ha : A.IsHermitian)
    (h : ∀ t : ℝ, ∀ x : V → ℝ, x ≠ 0 → A *ᵥ x = t • x → 0 ≤ t) : A.PosSemidef := by
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  obtain ⟨x,hx,he⟩ := vector_of_mem (ha.eigenvalues_mem_spectrum_real i)
  exact h _ _ hx he

private theorem rayleigh (ha : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ sSup (spectrum ℝ A) * (x ⬝ᵥ x) := by
  let r := sSup (spectrum ℝ A)
  have hpos : (r • (1 : Matrix V V ℝ) - A).PosSemidef := by
    apply psd_of_test ((Matrix.isHermitian_one.smul (show IsSelfAdjoint r from star_trivial _)).sub ha)
    intro t y hy he
    rw [sub_mulVec,smul_mulVec,one_mulVec] at he
    have hm := mem_of_vector hy (show A *ᵥ y = (r-t) • y by
      rw [sub_smul,← he, sub_sub_cancel])
    have hu : r-t ≤ r := le_csSup (Matrix.finite_real_spectrum.bddAbove) hm
    linarith
  have h := hpos.dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  exact sub_nonneg.mp h

omit [DecidableEq V] in
private theorem norm_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg (fun i _ => mul_self_nonneg (x i))) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

omit [DecidableEq V] in
private theorem centered_of_eigen (ha : A.IsSymm) (h1 : A *ᵥ (fun _ => 1) = 0)
    {x : V → ℝ} (ht : t ≠ 0) (he : A *ᵥ x = t • x) : ∑ i, x i = 0 := by
  have hh : (fun _ => (1:ℝ)) ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose, ha.eq,h1,zero_dotProduct]
  rw [he,dotProduct_smul,smul_eq_mul] at hh
  simpa only [dotProduct,one_mul] using (mul_eq_zero.mp hh).resolve_left ht

variable {n : ℕ} [NeZero n] {G : SimpleGraph V} {a : V} {c : G.Walk a a}

private theorem cycle_psd (hc : c.IsHamiltonianCycle) (hn : n = Fintype.card V) (hn' : 3 ≤ n) :
    (G.lapMatrix ℝ - (G.deleteEdges c.edgeSet).lapMatrix ℝ -
      (gap n / n) • (⊤ : SimpleGraph V).lapMatrix ℝ).PosSemidef := by
  let H := G.deleteEdges c.edgeSet
  let D := G.lapMatrix ℝ - H.lapMatrix ℝ
  let B := D - (gap n / n) • (⊤ : SimpleGraph V).lapMatrix ℝ
  have hB : B.IsHermitian := ((G.isHermitian_lapMatrix ℝ).sub
    (H.isHermitian_lapMatrix ℝ)).sub ((SimpleGraph.isHermitian_lapMatrix ℝ ⊤).smul
    (show IsSelfAdjoint (gap n / n) from star_trivial _))
  apply psd_of_test hB
  intro t x hx ht
  by_contra! hnlt
  have h1 : B *ᵥ (fun _ => 1) = 0 := by
    simp only [B,D,sub_mulVec,smul_mulVec,lapMatrix_mulVec_const_eq_zero,sub_zero,smul_zero]
  have hs := centered_of_eigen (Matrix.isHermitian_iff_isSymm.mp hB) h1 hnlt.ne ht
  obtain ⟨e,he⟩ := tour_matrix hc hn hn'
  let y : ZMod n → ℝ := fun i => x (e i)
  have hy : y ≠ 0 := by
    intro h
    exact hx (funext fun v => by
      obtain ⟨i,rfl⟩ := e.surjective v
      exact congrFun h i)
  have hys : ∑ i, y i = 0 := (Equiv.sum_comp e x).trans hs
  have hnx : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have heq (i : ZMod n) :
      2 * y i - y (i + 1) - y (i - 1) = (t + gap n) * y i := by
    have h := congrFun ht (e i)
    change ((D - (gap n / n) • (⊤ : SimpleGraph V).lapMatrix ℝ) *ᵥ x) (e i) = t * x (e i) at h
    rw [sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,complete_mul,hs,
      sub_zero,← hn,← mul_assoc,div_mul_cancel₀ _ hnx] at h
    change 2 * x (e i) - x (e (i+1)) - x (e (i-1)) = _
    rw [← he]
    change (D *ᵥ x) (e i) = (t + gap n) * x (e i)
    linarith
  linarith only [diagonalize hy hys heq,hnlt]

private theorem mode_vector (hc : c.IsHamiltonianCycle) (hn : n = Fintype.card V) (hn' : 3 ≤ n) :
    ∃ x : V → ℝ, x ≠ 0 ∧ (∑ i, x i) = 0 ∧
      (G.lapMatrix ℝ - (G.deleteEdges c.edgeSet).lapMatrix ℝ) *ᵥ x = gap n • x := by
  let : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨e,he⟩ := tour_matrix hc hn hn'
  obtain ⟨y,hy,hs,hm⟩ := mode (n := n)
  let x : V → ℝ := fun v => y (e.symm v)
  have h (i : ZMod n) : x (e i) = y i := by simp [x]
  refine ⟨x,?_,(Equiv.sum_comp e.symm y).trans hs,?_⟩
  · intro hx
    apply hy
    funext i
    rw [← h, hx]
    rfl
  · funext v
    obtain ⟨i,rfl⟩ := e.surjective v
    rw [he, Pi.smul_apply,smul_eq_mul,h,h,h,hm]

open OMA.S_mo_134280_c2

private theorem lambda_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lambdaMax G = sSup (spectrum ℝ (G.lapMatrix ℝ)) := by
  unfold lambdaMax
  congr 3 <;> apply Subsingleton.elim

private theorem matrix_nonempty (L : SimpleGraph V) [DecidableRel L.Adj] (a : V) :
    (spectrum ℝ (L.lapMatrix ℝ)).Nonempty :=
  ⟨_, (L.isHermitian_lapMatrix ℝ).eigenvalues_mem_spectrum_real a⟩

omit [NeZero n] in
private theorem centered_complete (hn : n = Fintype.card V)
    {x : V → ℝ} (hs : ∑ i, x i = 0) :
    (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x = (n : ℝ) • x := by
  funext v
  rw [complete_mul,hs,sub_zero,Pi.smul_apply,smul_eq_mul,hn]

private theorem gap_bound (hc : c.IsHamiltonianCycle) (hn : n = Fintype.card V) (hn' : 3 ≤ n) :
    gap n ≤ lambdaMax G - lambdaMax (G.deleteEdges c.edgeSet) := by
  let H := G.deleteEdges c.edgeSet
  apply le_sub_comm.mpr
  rw [lambda_def H]
  apply csSup_le (matrix_nonempty H a)
  intro t ht
  have test (x : V → ℝ) (hx : x ≠ 0) (hs : ∑ i, x i = 0)
      (he : t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x)) :
      t ≤ lambdaMax G - gap n := by
    have h := (cycle_psd hc hn hn').dotProduct_mulVec_nonneg x
    have hnx : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [star_trivial, sub_mulVec, sub_mulVec,smul_mulVec,centered_complete hn hs,
      smul_smul, div_mul_cancel₀ _ hnx, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    have hG : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) ≤ lambdaMax G * (x ⬝ᵥ x) :=
      by rw [lambda_def]; exact rayleigh (G.isHermitian_lapMatrix ℝ) x
    apply le_of_mul_le_mul_right _ (norm_pos hx)
    dsimp only [H] at he
    linarith only [h,hG,he]
  rcases eq_or_ne t 0 with hz|hz
  · obtain ⟨x,hx,hs,_⟩ := mode_vector hc hn hn'
    apply test x hx hs
    rw [hz, zero_mul]
    simpa only [star_trivial] using (H.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  · obtain ⟨x,hx,he⟩ := vector_of_mem ht
    have hs := centered_of_eigen (H.isSymm_lapMatrix ℝ) H.lapMatrix_mulVec_const_eq_zero hz he
    apply test x hx hs
    rw [he, dotProduct_smul,smul_eq_mul]

omit [NeZero n] in
private theorem complete_upper (a : V) (hn : n = Fintype.card V) :
    lambdaMax (⊤ : SimpleGraph V) ≤ (n : ℝ) := by
  rw [lambda_def]
  apply csSup_le (matrix_nonempty ⊤ a)
  intro t ht
  rcases eq_or_ne t 0 with rfl|ht'
  · positivity
  obtain ⟨x,hx,h⟩ := vector_of_mem ht
  have hs := centered_of_eigen (SimpleGraph.isSymm_lapMatrix ℝ ⊤)
    (SimpleGraph.lapMatrix_mulVec_const_eq_zero ⊤) ht' h
  have he := h.symm.trans (centered_complete hn hs)
  exact (smul_left_injective ℝ hx he).le

private theorem attained {b : V} {q : (⊤ : SimpleGraph V).Walk b b}
    (hq : q.IsHamiltonianCycle) (hn : n = Fintype.card V) (hn' : 3 ≤ n) :
    lambdaMax (⊤ : SimpleGraph V) - lambdaMax ((⊤ : SimpleGraph V).deleteEdges q.edgeSet) = gap n := by
  refine le_antisymm ?_ (gap_bound hq hn hn')
  obtain ⟨x,hx,hs,hm⟩ := mode_vector hq hn hn'
  rw [sub_mulVec] at hm
  have hc : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ x -
      ((⊤ : SimpleGraph V).deleteEdges q.edgeSet).lapMatrix ℝ *ᵥ x = gap n • x := by
    convert hm using 4
  rw [centered_complete hn hs] at hc
  have hs' : ((⊤ : SimpleGraph V).deleteEdges q.edgeSet).lapMatrix ℝ *ᵥ x =
      ((n : ℝ) - gap n) • x := by rw [sub_smul, ← hc, sub_sub_cancel]
  have lower : (n : ℝ) - gap n ≤ lambdaMax ((⊤ : SimpleGraph V).deleteEdges q.edgeSet) :=
    by rw [lambda_def]; exact le_csSup Matrix.finite_real_spectrum.bddAbove (mem_of_vector hx hs')
  linarith only [lower,complete_upper b hn]

end Spectral

universe u
open OMA.S_mo_134280_c2
theorem answer : ∀ (V : Type u) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    (∀ (G : SimpleGraph V) (a : V) (C : G.Walk a a), C.IsHamiltonianCycle →
      2 - 2 * Real.cos (2 * Real.pi / Fintype.card V) ≤
        lambdaMax G - lambdaMax (G.deleteEdges C.edgeSet)) ∧
    (∃ (G : SimpleGraph V) (a : V) (C : G.Walk a a), C.IsHamiltonianCycle ∧
      lambdaMax G - lambdaMax (G.deleteEdges C.edgeSet) =
        2 - 2 * Real.cos (2 * Real.pi / Fintype.card V)) := by
  intro W _ _ hn
  let : NeZero (Fintype.card W) := ⟨by omega⟩
  refine ⟨fun G a C h => gap_bound h rfl hn, ?_⟩
  obtain ⟨a,q,hq⟩ := complete_tour hn
  exact ⟨⊤,a,q,hq,attained hq rfl hn⟩

end
end SharpCycle

theorem OMA.solution : type_of% @OMA.S_mo_134280_c2.main := by
  exact SharpCycle.answer
