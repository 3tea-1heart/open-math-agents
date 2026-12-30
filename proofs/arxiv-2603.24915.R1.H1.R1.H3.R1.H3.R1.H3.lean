import OMAReductions.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# An elementary independence test using conjugate unipotents
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

For b(U,A) = tr(U A U A⁻¹) - 2, replacing A by A² multiplies b by
tr(A)²/det(A). The set of powers n for which tr(U^n A U A⁻¹)² = 4
determines b. A normal-subgroup argument compares these tests across
the two representations. This avoids a classification of automorphisms.
-/
noncomputable section
namespace DegreeBound
open Matrix
open scoped Classical MatrixGroups commutatorElement
variable {G : Type*} [Group G] {p q : ℕ}

/-- A subgroup has enough lifts at p. -/
def Covers (r : G →* GL (Fin 2) (ZMod p)) (H : Subgroup G) : Prop :=
  ∀ g : SL(2,ZMod p), ∃ σ ∈ H, r σ = g.toGL

namespace Covers
variable [hp : Fact p.Prime] {r : G →* GL (Fin 2) (ZMod p)}
  {H K : Subgroup G}

theorem of_commutators (p5 : 5 ≤ p)
    (h : ∀ a b : SL(2,ZMod p), ∃ σ ∈ H, r σ = (⁅a,b⁆).toGL) :
    Covers r H := by
  have nz (k : ℕ) (hk : 0 < k) (kl : k < p) : (k : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hk kl)
  have two : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have diff : (2 : ZMod p)^2 ≠ 1 := by
    intro eq
    apply nz 3 (by decide) (by omega)
    push_cast
    linear_combination eq
  have le : (⊤ : Subgroup SL(2,ZMod p)) ≤ (H.map r).comap SpecialLinearGroup.toGL := by
    rw [← Matrix.SL2.commutator_eq_top two diff,commutator_def]
    exact Subgroup.commutator_le.mpr fun a _ b _ => h a b
  exact fun g => le (Subgroup.mem_top g)

end Covers
end DegreeBound

namespace DegreeBound.Probe
open Matrix
open scoped Classical MatrixGroups
variable {p : ℕ} [hp : Fact p.Prime]

def Uni (U : (Matrix (Fin 2) (Fin 2) (ZMod p))) := U.det = 1 ∧ U.trace = 2

theorem nil_sq {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) : (U-1)*(U-1) = 0 := by
  obtain ⟨d,t⟩ := h
  rw [trace_fin_two] at t
  rw [det_fin_two] at d
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mul_apply,Fin.sum_univ_two,Fin.reduceFinMk,Matrix.sub_apply,Matrix.one_apply,Matrix.zero_apply] <;>
    simp <;> grind

theorem upow {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (n : ℕ) : U^n = 1 + (n : (ZMod p)) • (U-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (U-1)*U = U-1 := by simpa [mul_sub] using (sub_eq_zero.mp
      (show (U-1)*U - (U-1) = 0 by simpa [mul_sub] using nil_sq h))
    rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,e,Nat.cast_succ,add_smul,one_smul]
    abel

theorem upow_p {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) : U^p = 1 := by simp [upow h]

theorem uni_of_pow {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (e : U^p = 1) : Uni U := by
  have a := congrArg Matrix.det e
  have b := congrArg Matrix.trace e
  rw [Matrix.det_pow,ZMod.pow_card,det_one] at a
  rw [ZMod.trace_pow_card,ZMod.pow_card,trace_one,Fintype.card_fin] at b
  exact ⟨a,by simpa using b⟩

theorem central_p (p5 : 5 ≤ p) {A : (GL (Fin 2) (ZMod p))} (d : A.val.det = 1) (h : A.val.trace ^ 2 = 4) :
    A^p ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have e : A.val.trace = 2 ∨ A.val.trace = -2 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (by norm_num))
  rw [Subgroup.mem_center_iff]
  intro B
  apply Units.ext
  simp only [Units.val_mul,Units.val_pow_eq_pow_val]
  rcases e with t|t
  · rw [upow_p (show Uni A.val from ⟨d,t⟩),one_mul,mul_one]
  · have n : Uni (-A.val) := ⟨by simp [Matrix.det_neg,d],by rw [trace_neg,t,neg_neg]⟩
    have q := upow_p n
    rw [(hp.out.odd_of_ne_two (by omega)).neg_pow] at q
    rw [neg_eq_iff_eq_neg.mp q,mul_neg,neg_mul,mul_one,one_mul]

def ratio (A : (GL (Fin 2) (ZMod p))) : (ZMod p) := A.val.trace^2 / A.val.det
def beta (U : (Matrix (Fin 2) (Fin 2) (ZMod p))) (A : (GL (Fin 2) (ZMod p))) : (ZMod p) := (U*A.val*U*A.inv).trace - 2

theorem inv_formula (A : (GL (Fin 2) (ZMod p))) :
    A.val.det • A.inv = A.val.trace • (1 : (Matrix (Fin 2) (Fin 2) (ZMod p))) - A.val := by
  have e : A.val.adjugate = A.val.trace • (1 : (Matrix (Fin 2) (Fin 2) (ZMod p))) - A.val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjugate_fin_two,trace_fin_two,one_apply]
  rw [← e]
  calc
    _ = A.inv * (A.val.det • (1 : (Matrix (Fin 2) (Fin 2) (ZMod p)))) := by rw [mul_smul_comm,mul_one]
    _ = _ := by rw [← Matrix.mul_adjugate, ← mul_assoc,A.inv_val,one_mul]

theorem det_nonzero (A : (GL (Fin 2) (ZMod p))) : A.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit).ne_zero

theorem beta_linear {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (A : (GL (Fin 2) (ZMod p))) (n : ℕ) :
    (U^n*A.val*U*A.inv).trace = 2 + (n : (ZMod p))*beta U A := by
  have e : (A.val*U*A.inv).trace = 2 := by
    rw [trace_mul_comm,← mul_assoc,A.inv_val,one_mul,h.2]
  simp only [upow h,add_mul,one_mul,smul_mul_assoc,sub_mul,
    trace_add,trace_smul,trace_sub,smul_eq_mul,e,beta]

end DegreeBound.Probe

namespace DegreeBound.Probe
open Matrix
open scoped Classical MatrixGroups
variable {p : ℕ} [Fact p.Prime]

theorem beta_nil {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (A : (GL (Fin 2) (ZMod p))) :
    beta U A = ((U-1)*A.val*(U-1)*A.inv).trace := by
  have e : (A.val*U*A.inv).trace = 2 := by
    rw [trace_mul_comm,← mul_assoc,A.inv_val,one_mul,h.2]
  have f : (U*A.val*A.inv).trace = 2 := by rw [mul_assoc,A.val_inv,mul_one,h.2]
  have g : (1 : (Matrix (Fin 2) (Fin 2) (ZMod p))).trace = 2 := by simp
  simp only [beta,sub_mul,one_mul,mul_sub,mul_one,trace_sub,A.val_inv,e,f,g]
  ring

theorem ch (A : (GL (Fin 2) (ZMod p))) :
    A.val.trace • A.val - A.val*A.val = A.val.det • (1 : (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  have e := congrArg (fun B : (Matrix (Fin 2) (Fin 2) (ZMod p)) => B * A.val) (inv_formula A)
  rw [smul_mul_assoc,A.inv_val,sub_mul,smul_mul_assoc,one_mul] at e
  exact e.symm

theorem twice (B : (Matrix (Fin 2) (Fin 2) (ZMod p))) : (B*B).trace = B.trace^2 - 2*B.det := by
  simp only [trace_fin_two,mul_apply,Fin.sum_univ_two,det_fin_two]
  ring

theorem nil_det {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) : (U-1).det = 0 := by
  obtain ⟨d,t⟩ := h
  rw [det_fin_two] at d
  rw [trace_fin_two] at t
  simp [det_fin_two,one_apply]
  linear_combination d - t

theorem beta_trace {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (A : (GL (Fin 2) (ZMod p))) :
    beta U A * A.val.det = - ((U-1)*A.val).trace ^ 2 := by
  rw [beta_nil h,mul_comm,← smul_eq_mul,← trace_smul,← Matrix.mul_smul,inv_formula,
    mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,smul_eq_mul]
  rw [trace_mul_cycle (U-1) A.val (U-1),nil_sq h,zero_mul,trace_zero,mul_zero,zero_sub]
  rw [mul_assoc ((U-1)*A.val),twice,det_mul,nil_det h,zero_mul,mul_zero,sub_zero]

theorem square_trace {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (A : (GL (Fin 2) (ZMod p))) :
    ((U-1)*(A^2).val).trace = A.val.trace * ((U-1)*A.val).trace := by
  have t : (U-1).trace = 0 := by rw [trace_sub,h.2];simp
  have e := congrArg (fun B : (Matrix (Fin 2) (Fin 2) (ZMod p)) => ((U-1) * B).trace) (ch A)
  rw [mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    trace_smul,t,smul_zero,smul_eq_mul,sub_eq_zero] at e
  rw [sq,Units.val_mul]
  exact e.symm

theorem square_beta {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (A : (GL (Fin 2) (ZMod p))) :
    beta U (A^2) = ratio A * beta U A := by
  have d := det_nonzero A
  have a := beta_trace h (A^2)
  rw [square_trace h,Units.val_pow_eq_pow_val,det_pow] at a
  apply mul_right_cancel₀ (pow_ne_zero 2 d)
  rw [a,ratio,mul_pow]
  have b := beta_trace h A
  calc
    _ = A.val.trace ^ 2 * (beta U A * A.val.det) := by rw [b]; ring
    _ = _ := by field_simp

end DegreeBound.Probe

namespace DegreeBound.Probe
open Matrix
open scoped Classical MatrixGroups
variable {p : ℕ} [hp : Fact p.Prime]

theorem zero_trace {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : Uni U) (A : (GL (Fin 2) (ZMod p))) (z : beta U A = 0) :
    ((U-1)*A.val).trace = 0 := by
  have e := (beta_trace h A).symm
  rw [z,zero_mul,neg_eq_zero] at e
  exact sq_eq_zero_iff.mp e

theorem scalar_test (A : (GL (Fin 2) (ZMod p))) (h : ∀ U : (Matrix (Fin 2) (Fin 2) (ZMod p)), Uni U → beta U A = 0) :
    ratio A = 4 := by
  let U : (Matrix (Fin 2) (Fin 2) (ZMod p)) := !![1,1;0,1]
  let V : (Matrix (Fin 2) (Fin 2) (ZMod p)) := !![1,0;1,1]
  let W : (Matrix (Fin 2) (Fin 2) (ZMod p)) := !![2,1;-1,0]
  have z : ∀ U : (Matrix (Fin 2) (Fin 2) (ZMod p)), Uni U → ((U-1)*A.val).trace = 0 :=
    fun B b => zero_trace b A (h B b)
  have u := z U (by norm_num [Uni,U,det_fin_two,trace_fin_two])
  have v := z V (by norm_num [Uni,V,det_fin_two,trace_fin_two])
  have w := z W (by norm_num [Uni,W,det_fin_two,trace_fin_two])
  simp [U,V,W,trace_fin_two,mul_apply,Fin.sum_univ_two,one_apply] at u v w
  rw [ratio,div_eq_iff (det_nonzero A),det_fin_two,trace_fin_two]
  rw [u,v] at *
  grind

theorem four_ne (p5 : 5 ≤ p) : (4 : (ZMod p)) ≠ 0 := by
  exact_mod_cast (show ((4 : ℕ) : (ZMod p)) ≠ 0 by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

theorem twins (a b : (ZMod p)) :
    (2+a*b)^2 = (4 : (ZMod p)) ↔ a*b = 0 ∨ a*b = -4 := by
  rw [← sub_eq_zero,show (2+a*b)^2 - 4 = (a*b)*(a*b- -4) by ring,
    mul_eq_zero,sub_eq_zero]

theorem transfer_zero (p5 : 5 ≤ p) (b : (ZMod p))
    (f : ∀ n : (ZMod p), n*b = 0 ∨ n*b = -4) : b = 0 := by
  have a := f 1
  rw [one_mul] at a
  rcases a with e|e
  · exact e
  have t := f (2⁻¹ : (ZMod p))
  have u : (2 : (ZMod p)) ≠ 0 := by
    intro h
    exact four_ne p5 (by linear_combination (2 : (ZMod p))*h)
  rw [inv_mul_eq_div,div_eq_iff u,div_eq_iff u] at t
  rcases t with t|t
  · simpa using t
  · exfalso
    apply four_ne p5
    linear_combination t - e

theorem twins_unique (p5 : 5 ≤ p) (a b : (ZMod p))
    (h : ∀ n : (ZMod p), (2+n*a)^2 = (4 : (ZMod p)) ↔ (2+n*b)^2 = (4 : (ZMod p))) : a = b := by
  simp only [twins] at h
  by_cases e : a = 0
  · rw [e]
    exact (transfer_zero p5 b (fun n => (h n).mp (Or.inl (by rw [e,mul_zero])))).symm
  by_cases f : b = 0
  · rw [f]
    exact transfer_zero p5 a (fun n => (h n).mpr (Or.inl (by rw [f,mul_zero])))
  have q : -4/a*a = (-4 : (ZMod p)) := div_mul_cancel₀ _ e
  rcases (h (-4/a)).mp (Or.inr q) with t|t
  · exact False.elim (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (four_ne p5)) e) f t)
  · exact mul_left_cancel₀ (div_ne_zero (neg_ne_zero.mpr (four_ne p5)) e) (q.trans t.symm)

end DegreeBound.Probe

namespace DegreeBound.Probe
open Matrix
open scoped Classical MatrixGroups
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
variable {r s : G →* GL (Fin 2) (ZMod p)}

theorem has_lift (h : Covers r ⊤) (s : G →* (GL (Fin 2) (ZMod p))) {U : (Matrix (Fin 2) (Fin 2) (ZMod p))} (u : Uni U) :
    ∃ x : G, (r x).val = U ∧ Uni (s x).val := by
  let n := (p^2 - 1) * (p-1)
  have b := hp.out.two_le
  have e : n*p = Nat.card (GL (Fin 2) (ZMod p)) := by
    have a : p^2 - p = (p-1)*p := by rw [Nat.sub_mul,one_mul,sq]
    rw [Matrix.card_GL_field,ZMod.card,Fin.prod_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,a,n,mul_assoc]
  have one : (n : (ZMod p)) = 1 := by
    have c : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
    rw [show n = _ from rfl,Nat.cast_mul,Nat.cast_sub c,Nat.cast_sub (by omega : 1 ≤ p)]
    simp
  let A : SL(2,(ZMod p)) := ⟨U,u.1⟩
  obtain ⟨σ,_,f⟩ := h A
  refine ⟨σ^n,?_,?_⟩
  · rw [map_pow,f,Units.val_pow_eq_pow_val]
    change U ^ n = U
    rw [upow u,one,one_smul]
    abel
  · apply uni_of_pow
    rw [← Units.val_pow_eq_pow_val,map_pow,← pow_mul,e,pow_card_eq_one',Units.val_one]

end DegreeBound.Probe

namespace DegreeBound.Covers
open Matrix
open scoped Classical MatrixGroups commutatorElement
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

variable {r s : G →* GL (Fin 2) (ZMod p)}

private theorem lift_both {A : Type*} [Group A] (N : Subgroup A)
    (top : N.map (QuotientGroup.mk' (Subgroup.center A)) = ⊤)
    (a : A) : ∃ z ∈ Subgroup.center A, z * a ∈ N := by
  have m : QuotientGroup.mk' (Subgroup.center A) a ∈
      N.map (QuotientGroup.mk' (Subgroup.center A)) := by rw [top]; trivial
  obtain ⟨b,hb,e⟩ := m
  exact ⟨b/a,QuotientGroup.eq_iff_div_mem.mp e,by simpa⟩

private theorem comm_cancel {A : Type*} [Group A] {z w : A}
    (hz : z ∈ Subgroup.center A) (hw : w ∈ Subgroup.center A) (a b : A) :
    ⁅z*a,w*b⁆ = ⁅a,b⁆ := by
  have h := Subgroup.mem_center_iff.mp hz
  have i := Subgroup.mem_center_iff.mp hw
  rw [commutatorElement_def,commutatorElement_def]
  calc
    _ = z * (a * w * b * a⁻¹) * z⁻¹ * b⁻¹ * w⁻¹ := by group
    _ = (a * w * b * a⁻¹) * b⁻¹ * w⁻¹ := by
      rw [← h (a * w * b * a⁻¹)]
      group
    _ = w * (a * b * a⁻¹ * b⁻¹) * w⁻¹ := by rw [i a]; group
    _ = _ := by rw [← i (a * b * a⁻¹ * b⁻¹)]; group

theorem normal_inter (h : Covers r ⊤) (H : Subgroup G) [H.Normal] :
    ((H.map r).comap Matrix.SpecialLinearGroup.toGL).Normal := by
  constructor
  intro a ha b
  obtain ⟨y,hy,e⟩ := (show a.toGL ∈ H.map r from ha)
  obtain ⟨z,_,f⟩ := h b
  change (b*a*b⁻¹).toGL ∈ H.map r
  exact ⟨z*y*z⁻¹,(show H.Normal by infer_instance).conj_mem _ hy _,
      by simp only [map_mul,map_inv,e,f]⟩

theorem central_if_not_covers (p5 : 5 ≤ p) (h : Covers r ⊤) (H : Subgroup G) [H.Normal]
    (bad : ¬ Covers r H) (x : G) (hx : x ∈ H) (d : (r x).val.det = 1) :
    (r x).val.trace ^ 2 = 4 := by
  let N : Subgroup (SL(2,ZMod p)) := (H.map r).comap Matrix.SpecialLinearGroup.toGL
  have norm : N.Normal := normal_inter h H
  let φ := QuotientGroup.mk' (Subgroup.center (SL(2,ZMod p)))
  have : IsSimpleGroup ((SL(2,ZMod p)) ⧸ Subgroup.center (SL(2,ZMod p))) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := (ZMod p))
      (by rw [Nat.card_eq_fintype_card,ZMod.card]; omega)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map φ)
      (norm.map φ (QuotientGroup.mk'_surjective _)) with bot|top
  · let a : (SL(2,ZMod p)) := ⟨(r x).val,d⟩
    have ha : a ∈ N := ⟨x,hx,Units.ext rfl⟩
    have m : φ a ∈ N.map φ := ⟨a,ha,rfl⟩
    rw [bot,Subgroup.mem_bot] at m
    have ac : a ∈ Subgroup.center (SL(2,ZMod p)) := (QuotientGroup.eq_one_iff a).mp m
    obtain ⟨u,hu,eu⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ac
    simp only [Fintype.card_fin] at hu
    change a.val.trace ^ 2 = 4
    rw [← eu,Matrix.trace_fin_two]
    simp only [scalar_apply,diagonal_apply_eq]
    linear_combination 4*hu
  exfalso
  apply bad
  apply of_commutators p5
  intro a b
  obtain ⟨z,hz,u⟩ := lift_both N top a
  obtain ⟨w,hw,v⟩ := lift_both N top b
  rw [← comm_cancel hz hw a b]
  exact N.mul_mem (N.mul_mem (N.mul_mem u v) (N.inv_mem u)) (N.inv_mem v)

theorem scalar_criterion (p5 : 5 ≤ p) (h : Covers r ⊤) (bad : ¬ Covers r s.ker)
    (x : G) (hs : s x ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (d : (r x).val.det = 1) :
    (r x).val.trace ^ 2 = 4 := by
  let H := (Subgroup.center (GL (Fin 2) (ZMod p))).comap s
  have : H.Normal := Subgroup.normal_comap s
  refine central_if_not_covers p5 h H ?_ x hs d
  intro cover
  apply bad
  apply of_commutators p5
  intro a b
  obtain ⟨y,hy,e⟩ := cover a
  obtain ⟨t,ht,f⟩ := cover b
  refine ⟨⁅y,t⁆,?_,?_⟩
  · have e' := Subgroup.mem_center_iff.mp (show s y ∈ Subgroup.center (GL (Fin 2) (ZMod p)) from hy) (s t)
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_def,← e']
    group
  · rw [map_commutatorElement,e,f,map_commutatorElement]

theorem swap_kernel (p5 : 5 ≤ p) (h : Covers r ⊤) (kc : Covers s r.ker) : Covers r s.ker := by
  apply of_commutators p5
  intro a b
  obtain ⟨σ,_,e⟩ := h a
  obtain ⟨τ,_,f⟩ := h b
  let z := ⁅σ,τ⁆
  have det : s z ∈ (GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).ker := by
    rw [MonoidHom.mem_ker]
    simp [z,commutatorElement_def,mul_assoc]
  let m : SL(2,ZMod p) := ⟨(s z).val,by
    rw [MonoidHom.mem_ker] at det
    exact congrArg Units.val det⟩
  obtain ⟨γ,ker,act⟩ := kc m
  have eq : m.toGL = s z := Units.ext rfl
  refine ⟨z*γ⁻¹,?_,?_⟩
  · rw [MonoidHom.mem_ker,map_mul,map_inv,act,eq,mul_inv_cancel]
  · rw [MonoidHom.mem_ker] at ker
    rw [map_mul,map_inv,ker,inv_one,mul_one]
    simp only [z,map_commutatorElement,e,f]

end DegreeBound.Covers

namespace DegreeBound.Covers
open Matrix Probe
open scoped Classical MatrixGroups
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
variable {r s : G →* GL (Fin 2) (ZMod p)}

theorem four_of_four (p5 : 5 ≤ p) (h : Covers r ⊤) (bad : ¬ Covers r s.ker)
    (x : G) (dr : (r x).val.det = 1) (ds : (s x).val.det = 1)
    (hs : (s x).val.trace^2 = 4) : (r x).val.trace^2 = 4 := by
  have a := scalar_criterion p5 h bad (x^p) (by rw [map_pow]; exact central_p p5 ds hs)
    (by rw [map_pow,Units.val_pow_eq_pow_val,det_pow,dr,one_pow])
  rwa [map_pow,Units.val_pow_eq_pow_val,ZMod.trace_pow_card,ZMod.pow_card] at a

theorem word_det (r : G →* (GL (Fin 2) (ZMod p))) {x : G} (u : Uni (r x).val) (z : G) (n : ℕ) :
    (r (x^n*z*x*z⁻¹)).val.det = 1 := by
  have d := congrArg Matrix.det (r z).val_inv
  rw [det_mul,det_one] at d
  simp only [map_mul,map_pow,map_inv,Units.val_mul,Units.val_pow_eq_pow_val,
    det_mul,det_pow,u.1,one_pow,one_mul,mul_one]
  exact d

theorem word_trace (r : G →* (GL (Fin 2) (ZMod p))) {x : G} (u : Uni (r x).val) (z : G) (n : ℕ) :
    (r (x^n*z*x*z⁻¹)).val.trace = 2 + (n : (ZMod p))*beta (r x).val (r z) := by
  simp only [map_mul,map_pow,map_inv,Units.val_mul,Units.val_pow_eq_pow_val]
  exact beta_linear u (r z) n

theorem same_pairing (p5 : 5 ≤ p) (h : Covers r ⊤) (j : Covers s ⊤)
    (bad : ¬ Covers r s.ker) {x : G} (u : Uni (r x).val) (v : Uni (s x).val) (z : G) :
    beta (r x).val (r z) = beta (s x).val (s z) := by
  apply twins_unique p5
  intro n
  have f := word_det r u z n.val
  have g := word_det s v z n.val
  have a := word_trace r u z n.val
  have b := word_trace s v z n.val
  rw [ZMod.natCast_zmod_val] at a b
  rw [← a,← b]
  exact ⟨four_of_four p5 j (fun c => bad (swap_kernel p5 h c)) _ g f,
    four_of_four p5 h bad _ f g⟩

theorem four_of_unequal (p5 : 5 ≤ p) (h : Covers r ⊤) (j : Covers s ⊤)
    (bad : ¬ Covers r s.ker) (z : G) (e : ratio (r z) ≠ ratio (s z)) :
    ratio (r z) = 4 := by
  apply scalar_test
  intro U u
  obtain ⟨x,hx,v⟩ := has_lift h s u
  have w : Uni (r x).val := hx.symm ▸ u
  have a := same_pairing p5 h j bad w v z
  have b := same_pairing p5 h j bad w v (z^2)
  rw [map_pow,map_pow,square_beta w,square_beta v,← a] at b
  rw [← hx]
  by_contra hn
  exact e (mul_right_cancel₀ hn b)

theorem independent (p5 : 5 ≤ p) (h : Covers r ⊤) (j : Covers s ⊤)
    (z : G) (e : ratio (r z) ≠ ratio (s z)) : Covers r s.ker := by
  by_contra bad
  have a := four_of_unequal p5 h j bad z e
  have b := four_of_unequal p5 j h (fun c => bad (swap_kernel p5 h c)) z e.symm
  exact e (a.trans b.symm)

theorem independent_of_trace (p5 : 5 ≤ p) (h : Covers r ⊤) (j : Covers s ⊤)
    (z : G) (d : (r z).val.det = (s z).val.det)
    (ne : (r z).val.trace^2 ≠ (s z).val.trace^2) : Covers r s.ker := by
  apply independent p5 h j z
  rw [ratio,ratio,d]
  exact fun e => ne ((div_left_inj' (det_nonzero (s z))).mp e)

end DegreeBound.Covers

open Matrix DegreeBound
open scoped Classical MatrixGroups

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro p hp p5 r s h j z d ne g
  have : Fact p.Prime := ⟨hp⟩
  exact Covers.independent_of_trace (r := r) (s := s) p5
    (fun a => (h a).imp fun _ e => ⟨Subgroup.mem_top _,e⟩)
    (fun a => (j a).imp fun _ e => ⟨Subgroup.mem_top _,e⟩) z d ne g
