import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R4
import Mathlib

/-!
将六次多项式的根送到 0 或 1，并保持所有有限临界值也在这两个数中。
若映射次数为 d，则两个纤维除去重数后的总次数至多为 d+1。
除去给定的六个根后只剩 d-5 次。利用平方值和分母分别贡献 3 和 1，
ABC 给出 d 对 d-1 的高度估计，由 Northcott 有限性收尾。
-/


open Polynomial UniqueFactorizationMonoid Height
noncomputable section
namespace SDZ

def fiber (f : ℚ[X]) := f * (f - 1)

def Good (f : ℚ[X]) := f.natDegree ≠ 0 ∧ derivative f ∣ fiber f

lemma fiber_ne {f : ℚ[X]} (h : f.natDegree ≠ 0) : fiber f ≠ 0 :=
  mul_ne_zero (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h))
    (sub_ne_zero.mpr (by intro he; simp [he] at h))

lemma fiber_comp (f g : ℚ[X]) : fiber (f.comp g) = (fiber f).comp g := by
  simp [fiber, mul_comp, sub_comp]

lemma comp_div {p q : ℚ[X]} (h : p ∣ q) (g : ℚ[X]) : p.comp g ∣ q.comp g := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.comp g, mul_comp ..⟩

lemma support_quot {f w : ℚ[X]} (hf : f.natDegree ≠ 0)
    (hw : fiber f = derivative f * w) : radical (fiber f) ∣ w := by
  have hn := fiber_ne hf
  have hnw : w ≠ 0 := by intro hz; rw [hw,hz,mul_zero] at hn; contradiction
  rw [radical_dvd_iff_primeFactors_subset hnw]
  intro p hp
  rw [mem_primeFactors, mem_normalizedFactors_iff' hn] at hp
  rw [mem_primeFactors, mem_normalizedFactors_iff' hnw]
  refine ⟨hp.1, hp.2.1, ?_⟩
  have hd : fiber f ∣ derivative (fiber f) * w := by
    refine ⟨(f - 1) + f, ?_⟩
    conv_rhs => rw [hw]
    simp only [fiber, derivative_mul, map_sub, derivative_one]
    ring
  let : Fact (Irreducible p) := ⟨hp.1⟩
  let ι := algebraMap ℚ (AdjoinRoot p)
  have hroot (q : ℚ[X]) : (q.map ι).IsRoot (AdjoinRoot.root p) ↔ p ∣ q := by
    rw [IsRoot, eval_map]
    change aeval (AdjoinRoot.root p) q = 0 ↔ _
    exact (congrArg (· = (0 : AdjoinRoot p)) (AdjoinRoot.aeval_eq q)).to_iff.trans AdjoinRoot.mk_eq_zero
  apply (hroot w).mp
  apply isRoot_of_isRoot_of_dvd_derivative_mul (map_ne_zero hn) _ ((hroot _).mpr hp.2.2)
  simpa only [Polynomial.map_mul, derivative_map] using Polynomial.map_dvd ι hd

lemma root_quot {f w : ℚ[X]} (hf : f.natDegree ≠ 0)
    (hw : fiber f = derivative f * w) {a : ℚ} (ha : (fiber f).eval a = 0) :
    X - C a ∣ w := by
  exact ((dvd_radical_iff_of_irreducible (irreducible_X_sub_C a) (fiber_ne hf)).mpr
    (dvd_iff_isRoot.mpr ha)).trans (support_quot hf hw)

lemma compose {f g w : ℚ[X]} (hf : f.natDegree ≠ 0)
    (hw : fiber f = derivative f * w) (hg : g.natDegree ≠ 0)
    (h : derivative g ∣ w.comp g) : Good (f.comp g) := by
  refine ⟨by rw [natDegree_comp]; exact mul_ne_zero hf hg, ?_⟩
  rw [derivative_comp, fiber_comp, hw, mul_comp, mul_comm (derivative g)]
  exact mul_dvd_mul_left _ h

lemma compose_two {f g : ℚ[X]} (hf : Good f) (hg : Good g)
    (h0 : (fiber f).eval 0 = 0) (h1 : (fiber f).eval 1 = 0) : Good (f.comp g) := by
  obtain ⟨w, hw⟩ := hf.2
  have hx : X ∣ w := by simpa using root_quot hf.1 hw h0
  have hy : X - 1 ∣ w := by simpa using root_quot hf.1 hw h1
  have hc : IsCoprime (X : ℚ[X]) (X - 1) := ⟨1,-1, by ring⟩
  apply compose hf.1 hw hg.1
  apply hg.2.trans
  simpa [fiber, mul_comp, sub_comp] using comp_div (hc.mul_dvd hx hy) g

lemma merge_three (a b c : ℚ) (hac : a < c) (hcb : c < b) :
    ∃ g : ℚ[X], Good g ∧ g.eval a = 0 ∧ g.eval b = 0 ∧ g.eval c = 1 := by
  let t := (c-a)/(b-c)
  have hp : 0 < t := div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb)
  have hd : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have hn := (div_pos_iff_of_pos_right hd).mp (t.num_div_den.symm ▸ hp : 0 < (t.num:ℚ)/t.den)
  let m := t.num.toNat
  let n := t.den
  have em : (m : ℚ) = t.num := by
    have ht : 0 < t.num := by exact_mod_cast hn
    dsimp [m]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ht.le]
  have hm : m ≠ 0 := by
    have : (0 : ℚ) < m := em.symm ▸ hn
    exact_mod_cast this.ne'
  have hne : n ≠ 0 := t.den_nz
  have rel : (m:ℚ)*(b-c) = (n:ℚ)*(c-a) := by
    have e : (m:ℚ) / n = (c-a)/(b-c) := by rw [em]; exact t.num_div_den
    rw [div_eq_div_iff hd.ne' (sub_ne_zero.mpr hcb.ne')] at e
    exact e.trans (mul_comm ..)
  let A := (X : ℚ[X]) - C a
  let B := (X : ℚ[X]) - C b
  let k := ((c-a)^m*(c-b)^n)⁻¹
  have hk : k ≠ 0 := inv_ne_zero <| mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let g := C k * A^m * B^n
  have ga : g.eval a = 0 := by simp [g,A,hm]
  have gb : g.eval b = 0 := by simp [g,B,hne]
  have gc : g.eval c = 1 := by
    simp only [g, A, B, eval_mul, eval_C, eval_pow, eval_sub, eval_X, mul_assoc]
    exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne)))
  have gd : g.natDegree ≠ 0 := by
    intro hz
    rw [eq_C_of_natDegree_eq_zero hz, eval_C] at ga gc
    exact zero_ne_one (ga.symm.trans gc)
  refine ⟨g, ⟨gd, ?_⟩, ga,gb,gc⟩
  have prod (x : ℚ) (i : ℕ) (hi : i ≠ 0) :
      derivative ((X-C x)^i) * (X-C x) = C (i:ℚ) * (X-C x)^i := by
    cases i with
    | zero => contradiction
    | succ j => rw [derivative_pow_succ,derivative_X_sub_C, mul_one, mul_assoc,
        ← pow_succ, Nat.cast_succ]
  have e : C (m:ℚ)*B + C (n:ℚ)*A = C ((m:ℚ)+n)*(X-C c) := by
    have v : (m:ℚ)*b + n*a = ((m:ℚ)+n)*c := by linarith
    have z := congrArg (C : ℚ →+* ℚ[X]) v
    simp only [map_add,map_mul] at z
    dsimp [A,B]
    rw [map_add]
    linear_combination -z
  have der : derivative g * (A*B) = g * (C ((m:ℚ)+n) * (X-C c)) := by
    rw [← e]
    have pa : derivative (A^m) * A = C (m:ℚ) * A^m := prod a m hm
    have pb : derivative (B^n) * B = C (n:ℚ) * B^n := prod b n hne
    dsimp only [g]
    rw [derivative_mul, derivative_mul, derivative_C]
    linear_combination C k * B^n * B * pa + C k * A^m * A * pb
  have he : X-C c ∣ g - 1 := dvd_iff_isRoot.mpr (by simp [IsRoot,gc])
  obtain ⟨r, hr⟩ := he
  have hmn : (m:ℚ)+n ≠ 0 := by positivity
  refine ⟨A*B * (C ((m:ℚ)+n)⁻¹ * r), ?_⟩
  rw [fiber, hr, ← mul_assoc (derivative g), der]
  have cancel : C ((m:ℚ)+n) * C ((m:ℚ)+n)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hmn, map_one]
  linear_combination -g * (X-C c) * r * cancel

lemma rational_set (s : Finset ℚ) :
    ∃ f : ℚ[X], Good f ∧ ∀ a ∈ s, (fiber f).eval a = 0 := by
  induction s using (measure (fun t : Finset ℚ => t.card)).wf.induction with
  | _ s ih =>
    by_cases hk : 2 < s.card
    · have hs := Finset.card_pos.mp (show 0 < s.card by omega)
      let a := s.min' hs
      let b := s.max' hs
      obtain ⟨c,hc,hc'⟩ : ∃ c ∈ s, c ∉ ({a,b} : Finset ℚ) := by
        by_contra! hn
        exact hk.not_ge ((Finset.card_le_card (show s ⊆ {a,b} from fun i hi => hn i hi)).trans
          Finset.card_le_two)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
      have hac := lt_of_le_of_ne (s.min'_le c hc) (Ne.symm hc'.1)
      have hcb := lt_of_le_of_ne (s.le_max' c hc) hc'.2
      obtain ⟨g,hg,ga,gb,gc⟩ := merge_three a b c hac hcb
      let t := s.image (fun x => g.eval x)
      have ht : t.card < s.card := by
        refine lt_of_le_of_ne Finset.card_image_le ?_
        intro he
        have eq := Finset.injOn_of_card_image_eq (f := fun x => g.eval x) (s := s) he
        exact (hac.trans hcb).ne (eq (s.min'_mem hs) (s.max'_mem hs) (ga.trans gb.symm))
      obtain ⟨f,hf,h⟩ := ih t ht
      have h0 := h 0 (Finset.mem_image.mpr ⟨a,s.min'_mem hs,ga⟩)
      have h1 := h 1 (Finset.mem_image.mpr ⟨c,hc,gc⟩)
      refine ⟨f.comp g, compose_two hf hg h0 h1, ?_⟩
      intro x hx
      rw [fiber_comp, eval_comp]
      exact h _ (Finset.mem_image_of_mem _ hx)
    · by_cases h : s.card = 2
      · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
        let g := C (b-a)⁻¹ * (X-C a)
        have hz := sub_ne_zero.mpr hab.symm
        have ha : g.eval a = 0 := by simp [g]
        have hb : g.eval b = 1 := by simp [g,hz]
        have hd : derivative g = C (b-a)⁻¹ := by simp [g]
        have unit : IsUnit (derivative g) := hd.symm ▸ (isUnit_iff_ne_zero.mpr (inv_ne_zero hz)).map C
        refine ⟨g, ⟨derivative_ne_zero.mp unit.ne_zero, unit.dvd⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> simp [fiber,ha,hb]
      · by_cases h1 : s.card = 1
        · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
          refine ⟨X-C a, ⟨by simp,by simp⟩, ?_⟩
          simp [fiber]
        · have : s = ∅ := Finset.card_eq_zero.mp (by omega)
          exact ⟨X, ⟨by simp, by simp⟩, by simp [this]⟩

def quad (a : ℚ × ℚ) : ℚ[X] := (X - C a.1)^2 + C a.2

def pushQ (t : ℚ) (a : ℚ × ℚ) : ℚ × ℚ := ((a.1-t)^2-a.2, 4*(a.1-t)^2*a.2)

lemma transport (t : ℚ) (a : ℚ × ℚ) :
    quad a ∣ (quad (pushQ t a)).comp ((X-C t)^2) := by
  refine ⟨(X-C t+C (a.1-t))^2 + C a.2, ?_⟩
  simp only [quad,pushQ,add_comp,sub_comp,pow_comp,X_comp,C_comp]
  simp only [map_sub,map_mul,map_pow,map_ofNat]
  ring

lemma cover_set (l : List (ℚ × ℚ)) (s : Finset ℚ) :
    ∃ f : ℚ[X], Good f ∧ (∀ x ∈ s, (fiber f).eval x = 0) ∧
      ∀ a ∈ l, quad a ∣ fiber f := by
  induction l using (measure (fun t : List (ℚ × ℚ) => t.length)).wf.induction generalizing s with
  | _ l ih =>
    cases l with
    | nil =>
      obtain ⟨f,hf,h⟩ := rational_set s
      exact ⟨f,hf,h,by simp⟩
    | cons a l =>
      let g : ℚ[X] := (X - C a.1)^2
      obtain ⟨f,hf,h,hq⟩ := ih (l.map (pushQ a.1)) (by change (l.map (pushQ a.1)).length < (a :: l).length; simp) (insert 0 (insert (-a.2) (s.image (fun x => g.eval x))))
      obtain ⟨w,hw⟩ := hf.2
      have hw0 : X ∣ w := by simpa using root_quot hf.1 hw (h 0 (by simp))
      have dg : derivative g ∣ g := by
        refine ⟨C (1/2 : ℚ) * (X-C a.1), ?_⟩
        have e : C (1/2 : ℚ) * 2 = (1 : ℚ[X]) := by
          rw [← map_ofNat C 2, ← map_mul]; norm_num
        simp only [g,derivative_pow, derivative_X_sub_C, Nat.cast_ofNat, map_ofNat,
          Nat.reduceSub, pow_one, mul_one]
        linear_combination -(X-C a.1)^2 * e
      have dg' : derivative g ∣ w.comp g := dg.trans (by simpa using comp_div hw0 g)
      refine ⟨f.comp g, compose hf.1 hw (by simp [g,natDegree_pow]) dg', ?_, ?_⟩
      · intro x hx
        rw [fiber_comp,eval_comp]
        exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      · intro b hb
        rw [fiber_comp]
        rcases List.mem_cons.mp hb with rfl|hb
        · have he : X-C (-b.2) ∣ fiber f := dvd_iff_isRoot.mpr (h _ (by simp))
          simpa [quad,sub_comp,g] using comp_div he g
        · exact (transport a.1 b).trans (comp_div (hq _ (List.mem_map_of_mem hb)) g)

lemma at_one (p : ℚ[X]) (x : ℚ) :
    (fun i => MvPolynomial.eval ![x,1] (p.toTupleMvPolynomial i)) = ![p.eval x, 1] := by
  ext i
  fin_cases i <;> simp [toTupleMvPolynomial,eval_homogenize]

lemma upper (p : ℚ[X]) :
    ∃ B : ℝ, ∀ x : ℚ, logHeight₁ (p.eval x) ≤ B + p.natDegree * logHeight₁ x := by
  obtain ⟨B,hB⟩ := logHeight_eval_le' p.isHomogeneous_toTupleMvPolynomial
  refine ⟨B,fun x => ?_⟩
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight]
  simpa only [at_one] using hB ![x,1]

lemma lower (p : ℚ[X]) (hp : p.natDegree ≠ 0) :
    ∃ B : ℝ, ∀ x : ℚ, B + p.natDegree * logHeight₁ x ≤ logHeight₁ (p.eval x) := by
  let d := p.natDegree
  let z : ℚ[X] := X^(d+d)
  let u := z/p
  let v := z%p
  have e : p*u+v = z := EuclideanDomain.div_add_mod z p
  have hv : v.natDegree ≤ d := (natDegree_mod_lt z hp).le
  have hu : u.natDegree ≤ d := by
    by_cases hz : u = 0
    · simp [hz]
    have hi : p*u = z-v := eq_sub_of_add_eq e
    have he := natDegree_sub_le z v
    rw [← hi, natDegree_mul (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hp)) hz] at he
    have hd : z.natDegree = d+d := natDegree_X_pow _
    change d + u.natDegree ≤ _ at he
    omega
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ := fun i =>
    (if i.1 = 0 then (if i.2 = 0 then u else v)
     else (if i.2 = 0 then 0 else 1) : ℚ[X]).homogenize d
  have hq : ∀ i, (q i).IsHomogeneous d := fun _ => isHomogeneous_homogenize _
  obtain ⟨B,hB⟩ := logHeight_eval_ge' (N := d) hq
  refine ⟨B,fun x => ?_⟩
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← at_one p x]
  apply hB
  intro i
  have h (r : ℚ[X]) (hr : r.natDegree ≤ d) :
      MvPolynomial.eval ![x,1] (r.homogenize d) = r.eval x := by
    simp [eval_homogenize hr]
  have ee := congrArg (eval x) e
  simp only [eval_add,eval_mul,z,eval_pow,eval_X] at ee
  fin_cases i
  · simp [q, Fin.sum_univ_two, h u hu, h v hv, toTupleMvPolynomial, eval_homogenize]
    simpa only [mul_comm (p.eval x)] using ee
  · simp [q, Fin.sum_univ_two, toTupleMvPolynomial, eval_homogenize]

def ABCBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

def triple (z : ℚ) : ℕ := z.num.natAbs * (z.num - z.den).natAbs * z.den

lemma abc_height (abc : ABCBound) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, ∀ z : ℚ, z * (z-1) ≠ 0 →
      logHeight₁ z ≤ K + (1+ε) * Real.log ((radical (triple z) : ℕ) : ℝ) := by
  obtain ⟨K,hK,h⟩ := abc ε he
  refine ⟨Real.log K,fun z hz => ?_⟩
  have ha : z.num ≠ 0 := Rat.num_ne_zero.mpr (left_ne_zero_of_mul hz)
  have hb : z.num ≠ (z.den:ℤ) := by
    intro hn
    have : z = 1 := by
      rw [← z.num_div_den, hn, Int.cast_natCast, div_self (by exact_mod_cast z.den_nz)]
    simp [this] at hz
  have hc := z.den_pos
  have cop := z.reduced
  have hr : 0 < ((radical (triple z) : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos _
  rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_rpow hr,
    ← Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne']
  apply Real.log_le_log (by positivity)
  rw [Rat.mulHeight₁_eq_max, triple]
  set a := z.num.natAbs
  set b := (z.num - (z.den:ℤ)).natAbs
  set c := z.den
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  rcases lt_or_gt_of_ne ha with hneg|hpos
  · have e : a+c=b := by omega
    rw [mul_right_comm a b c]
    exact (Nat.cast_le.mpr (show max a c ≤ b by omega)).trans (h a c b pa hc pb e cop)
  rcases lt_or_gt_of_ne hb with hlt|hgt
  · have e : a+b=c := by omega
    have hab : Nat.Coprime a b := by
      rw [← e, Nat.coprime_self_add_right] at cop
      exact cop
    rw [max_eq_right (by omega : a ≤ c)]
    exact h a b c pa pb hc e hab
  · have e : b+c=a := by omega
    have hbc : Nat.Coprime b c := by
      rw [← e, Nat.coprime_add_self_left] at cop
      exact cop
    rw [max_eq_left (by omega : c ≤ a),show a*b*c=b*c*a by ring]
    exact h b c a pb hc pa e hbc

lemma denominators (f : ℚ[X]) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (x : ℚ) (p : ℕ), p.Prime → p ∣ (f.eval x).den → p ∣ N*x.den := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨A,ha,hf⟩ := hf
    obtain ⟨B,hb,hg⟩ := hg
    refine ⟨A*B, mul_ne_zero ha hb, ?_⟩
    intro x p hp hd
    rw [eval_add] at hd
    rcases hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd ..)) with h|h
    · rw [mul_right_comm]
      exact dvd_mul_of_dvd_left (hf x p hp h) _
    · rw [mul_assoc]
      exact dvd_mul_of_dvd_right (hg x p hp h) _
  | monomial n a =>
    refine ⟨a.den, a.den_nz, ?_⟩
    intro x p hp hd
    rw [eval_monomial] at hd
    have h := hd.trans (Rat.mul_den_dvd ..)
    rw [Rat.den_pow] at h
    exact hp.dvd_mul.mpr ((hp.dvd_mul.mp h).imp_right hp.dvd_of_dvd_pow)

lemma clear (z y r t : ℚ) (n : ℕ) (e : (y^2*r)^n = z*(z-1)*t) :
    z.num.natAbs * (z.num - z.den).natAbs ∣
      (y.num.natAbs^2*r.num.natAbs)^n * (z.den^2*t.den) := by

  have h : (y.num^2*r.num)^n * ((z.den:ℤ)^2*t.den) =
      z.num * (z.num - (z.den:ℤ)) * (t.num * ((y.den:ℤ)^2*r.den)^n) := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    simp only [← Rat.den_mul_eq_num]
    calc
      _ = ((y.den:ℚ)^2*r.den)^n * (y^2*r)^n * ((z.den:ℚ)^2*t.den) := by
        rw [← mul_pow]; ring
      _ = _ := by rw [e]; ring
  have hh := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hh
  rw [hh]
  exact dvd_mul_right .. 

lemma rad_estimate (f t : ℚ[X]) :
    ∃ K : ℝ, ∀ (x y r : ℚ) (n : ℕ), y ≠ 0 → r ≠ 0 →
      (y^2*r)^n = (fiber f).eval x * t.eval x →
      Real.log ((radical (triple (f.eval x)) : ℕ) : ℝ) ≤
        K + logHeight₁ x + logHeight₁ y + logHeight₁ r := by
  obtain ⟨A,ha,hf⟩ := denominators f
  obtain ⟨B,hb,ht⟩ := denominators t
  refine ⟨Real.log ((A:ℝ)*B), ?_⟩
  intro x y r n hy hr he
  let z := f.eval x
  have h := clear z y r (t.eval x) n (by simpa [fiber,z] using he)
  have hn : A*B*x.den*y.num.natAbs*r.num.natAbs ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) x.den_nz)
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)))
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr))
  have hd : radical (triple z) ∣ A*B*x.den*y.num.natAbs*r.num.natAbs := by
    apply (Nat.radical_dvd_iff hn).mpr
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pp, ?_, hn⟩
    have zd (h : p ∣ z.den) : p ∣ A*B*x.den := by
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left (hf x p pp h) _
    rcases pp.dvd_mul.mp pd with h1|h1
    · rcases pp.dvd_mul.mp (h1.trans h) with h2|h2
      · rcases pp.dvd_mul.mp (pp.dvd_of_dvd_pow h2) with h3|h3
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pp.dvd_of_dvd_pow h3) _) _
        · exact dvd_mul_of_dvd_right h3 _
      · apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_left
        rcases pp.dvd_mul.mp h2 with h3|h3
        · exact zd (pp.dvd_of_dvd_pow h3)
        · rw [mul_assoc]
          exact dvd_mul_of_dvd_right (ht x p pp h3) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (zd h1) _) _
  have hlt : 0 < ((radical (triple z) : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos _
  have hle := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  push_cast at hle
  simp only [logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log hlt
  apply hle.trans
  simp only [Rat.mulHeight₁_eq_max]
  gcongr
  all_goals first | exact le_max_left .. | exact le_max_right ..

lemma qdeg (a : ℚ × ℚ) : (quad a).natDegree = 2 := by
  simp [quad,natDegree_add_C,natDegree_pow]

lemma qm (a : ℚ × ℚ) : (quad a).Monic := by
  apply ((monic_X_sub_C a.1).pow 2).add_of_left
  exact degree_C_le.trans_lt (by rw [degree_pow,degree_X_sub_C]; norm_num)

lemma qi (a : ℚ × ℚ) (ha : 0 < a.2) : Irreducible (quad a) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [qdeg])
  intro x
  simp only [IsRoot,quad,eval_add,eval_pow,eval_sub,eval_C,eval_X]
  positivity

lemma cop (a b : ℚ × ℚ) (ha : 0 < a.2) (hab : a ≠ b) : IsCoprime (quad a) (quad b) := by
  rw [(qi a ha).coprime_iff_not_dvd]
  intro h
  have e := eq_of_monic_of_dvd_of_natDegree_le (qm a) (qm b) h (by simp [qdeg])
  have h0 := congrArg (eval 0) e
  have h1 := congrArg (eval 1) e
  simp only [quad,eval_add,eval_pow,eval_sub,eval_X,eval_C] at h0 h1
  apply hab
  have he : a.1 = b.1 := by linarith
  exact Prod.ext he (by rw [he] at h0; linarith)

lemma build (a b c : ℚ × ℚ) (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ f r t : ℚ[X], ∃ n : ℕ, f.natDegree = r.natDegree + 5 ∧
    (quad a * quad b * quad c * r)^n = fiber f * t ∧ r ≠ 0 := by
  obtain ⟨f,hf,_,h⟩ := cover_set [a,b,c] ∅
  have hn := fiber_ne hf.1
  obtain ⟨w,hw⟩ := hf.2
  have hw' : w ≠ 0 := right_ne_zero_of_mul (hw ▸ hn : derivative f * w ≠ 0)
  have hd (x : ℚ × ℚ) (hx : 0 < x.2) (hx' : x ∈ [a,b,c]) : quad x ∣ w :=
    ((dvd_radical_iff_of_irreducible (qi x hx) hn).mpr (h x hx')).trans (support_quot hf.1 hw)
  have hp := ((cop a c ha hac).mul_left (cop b c hb hbc)).mul_dvd
    ((cop a b ha hab).mul_dvd (hd a ha (by simp)) (hd b hb (by simp))) (hd c hc (by simp))
  obtain ⟨r,hr⟩ := hp
  have hr' : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hw' : quad a * quad b * quad c * r ≠ 0)
  obtain ⟨n,t,ht⟩ := (exists_dvd_pow_iff_radical_dvd hn).mpr (support_quot hf.1 hw)
  refine ⟨f,r,t,n,?_,by rw [← hr]; exact ht,hr'⟩
  have h1 := congrArg natDegree hw
  have h2 := congrArg natDegree hr
  have hne := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hf.1)
  have hsub : f-1 ≠ 0 := right_ne_zero_of_mul hn
  have he : (f-1).natDegree = f.natDegree := by simpa using (natDegree_sub_C (p := f) (a := 1))
  rw [fiber,natDegree_mul hne hsub,he,natDegree_mul (derivative_ne_zero.mpr hf.1) hw',
    natDegree_derivative] at h1
  have nab := mul_ne_zero (qm a).ne_zero (qm b).ne_zero
  rw [natDegree_mul (mul_ne_zero nab (qm c).ne_zero) hr',natDegree_mul nab (qm c).ne_zero,
    natDegree_mul (qm a).ne_zero (qm b).ne_zero, qdeg,qdeg,qdeg] at h2
  omega

lemma sextic (abc : ABCBound) (a b c : ℚ × ℚ) (ha : 0 < a.2) (hb : 0 < b.2)
    (hc : 0 < c.2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {x : ℚ | ∃ y : ℚ, y^2 = ((x-a.1)^2+a.2)*((x-b.1)^2+b.2)*((x-c.1)^2+c.2)}.Finite := by
  obtain ⟨f,r,t,n,deg,rel,hr⟩ := build a b c ha hb hc hab hac hbc
  let p := quad a * quad b * quad c
  have pd : p.natDegree = 6 := by
    have nab := mul_ne_zero (qm a).ne_zero (qm b).ne_zero
    unfold p
    rw [ natDegree_mul nab (qm c).ne_zero,
      natDegree_mul (qm a).ne_zero (qm b).ne_zero,qdeg,qdeg,qdeg]
  have fd : f.natDegree ≠ 0 := by omega
  let d := (r.natDegree : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let ε : ℝ := 1 / (2 * (d+4))
  have he : 0 < ε := by dsimp [ε]; positivity
  have ep : ε * (d+4) = 1/2 := by dsimp [ε]; field_simp
  obtain ⟨A,hA⟩ := lower f fd
  obtain ⟨B,hB⟩ := upper r
  obtain ⟨D,hD⟩ := upper p
  obtain ⟨K,hK⟩ := abc_height abc ε he
  obtain ⟨L,hL⟩ := rad_estimate f t
  have fin := (finite_setOfPred_isRoot (fiber_ne fd)).union (finite_setOfPred_isRoot hr)
  apply (fin.union (Northcott.finite_le (h := logHeight₁ (K := ℚ))
    (2 * (K - A + (1 + ε) * (L + D/2 + B))))).subset
  rintro x ⟨y,hy⟩
  by_cases h0 : (fiber f).eval x = 0
  · exact Or.inl (Or.inl h0)
  by_cases h1 : r.eval x = 0
  · exact Or.inl (Or.inr h1)
  right
  have hy0 : y ≠ 0 := by
    intro h
    have pos : 0 < y^2 := by rw [hy]; positivity
    simp [h] at pos
  have eq : p.eval x = y^2 := by simp [p,quad,hy]
  have e : (y^2 * r.eval x)^n = (fiber f).eval x * t.eval x := by
    rw [← eq, ← eval_mul, ← eval_pow, show (p*r)^n = fiber f*t from rel, eval_mul]
  have hrad := hL x y (r.eval x) n hy0 h1 e
  have habc := hK (f.eval x) (by simpa [fiber] using h0)
  have hlow := hA x
  rw [deg,Nat.cast_add,Nat.cast_ofNat] at hlow
  have hs := hD x
  rw [eq,logHeight₁_pow,pd] at hs
  norm_num at hs
  have hh : A + (d+5)*logHeight₁ x ≤
      K + (1+ε)*(L + D/2 + B + (d+4) * logHeight₁ x) := by
    apply hlow.trans
    apply habc.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hrad.trans
    dsimp [d]
    linarith only [hs,hB x]
  change logHeight₁ x ≤ _
  linarith only [hh, congrArg (fun u : ℝ => u * logHeight₁ x) ep]

end SDZ
end

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R4.H2 := by
  intro h
  refine SDZ.sextic ?_
  intro ε hε
  obtain ⟨K,hK,hh⟩ := h ε hε
  refine ⟨K,hK,?_⟩
  intro a b c ha hb hc hab hp
  rw [Nat.radical_eq_prod_primeFactors]
  exact hh a b c ha hb hc hab hp
