import OMAStatements.S_mo_260723
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

open OMA.S_mo_260723 MvPolynomial
namespace ShiftWork
variable {K : Type} [Field K] [CharZero K]

lemma infK : Infinite K := Infinite.of_injective (fun i : ℕ => (i : K)) Nat.cast_injective
lemma cp {σ τ A : Type} [CommRing A] [Algebra K A] (φ : MvPolynomial τ K →ₐ[K] A)
    (v : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    φ (aeval v p) = aeval (fun i => φ (v i)) p := by rw [← AlgHom.comp_apply, comp_aeval]
lemma eva {σ τ : Type} (x : τ → K) (v : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : eval x (aeval v p) = eval (fun i => eval x (v i)) p := by
  simp only [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
lemma sym {σ : Type} {p : MvPolynomial σ K} : p.IsSymmetric ↔
    ∀ (e : Equiv.Perm σ) (x : σ → K), eval (x ∘ e) p = eval x p := by
  letI := infK (K := K)
  constructor
  · intro h e x
    simpa only [eval_rename] using congrArg (eval x) (h e)
  · intro h e
    apply MvPolynomial.funext
    simpa only [eval_rename] using h e
lemma ti {n : ℕ} {p : MvPolynomial (Fin n) K} : isTranslationInvariant p ↔
    ∀ (x : Fin n → K) (c : K), eval (fun i => x i + c) p = eval x p := by
  letI := infK (K := K)
  constructor
  · intro h x c
    simpa only [eva, map_add, eval_X, eval_C] using congrArg (eval x) (h c)
  · intro h c
    apply MvPolynomial.funext
    intro x
    simpa only [eva, map_add, eval_X, eval_C] using h x c

noncomputable def up (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K := aeval fun i => X i + C (i.val : K)
noncomputable def dn (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K := aeval fun i => X i - C (i.val : K)
@[local simp] lemma up_dn {n : ℕ} (p : MvPolynomial (Fin n) K) : up n (dn n p) = p := by
  simp only [dn, cp, map_sub, up, aeval_X, aeval_C]
  change aeval (fun i : Fin n => X i + C (i.val : K) - C (i.val : K)) p = p
  simp only [add_sub_cancel_right, aeval_X_left_apply]
@[local simp] lemma dn_up {n : ℕ} (p : MvPolynomial (Fin n) K) : dn n (up n p) = p := by
  simp only [up, cp, map_add, dn, aeval_X, aeval_C]
  change aeval (fun i : Fin n => X i - C (i.val : K) + C (i.val : K)) p = p
  simp only [sub_add_cancel, aeval_X_left_apply]
lemma rep {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : p.IsSymmetric) :
    ∃ P : MvPolynomial (Fin n) K, aeval (fun i : Fin n => esymm (Fin n) K (i.val+1)) P = p := by
  obtain ⟨P,hP⟩ := (esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).surjective ⟨p,hp⟩
  exact ⟨P, by simpa only [esymmAlgEquiv_apply, esymmAlgHom_apply] using congrArg Subtype.val hP⟩

abbrev sn {α : Type} {n : ℕ} := @Fin.snoc n (fun _ => α)
lemma snoc_fun {α β : Type} {n : ℕ} (f : α → β) (x : Fin n → α) (a : α) :
    (fun i => f (sn x a i)) = sn (fun i => f (x i)) (f a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [sn]
lemma zeroEsymm (n k : ℕ) :
    aeval (Fin.snoc (X (R := K) : Fin n → _) 0) (esymm (Fin (n+1)) K k) = esymm (Fin n) K k := by
  classical
  unfold esymm
  simp only [map_sum, map_prod, aeval_X]
  rw [← Finset.sum_filter_of_ne (p := fun s : Finset (Fin (n+1)) => Fin.last n ∉ s)]
  · have hf : (Finset.univ.powersetCard k).filter (fun s : Finset (Fin (n+1)) => Fin.last n ∉ s) =
        ((Finset.univ : Finset (Fin n)).powersetCard k).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
      rw [← Finset.powersetCard_map]
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [and_comm, and_congr_left_iff]
      intro hs
      constructor
      · intro h i hi
        refine Fin.lastCases ?_ (fun j => ?_) i hi
        · exact fun hl => (h hl).elim
        · exact fun _ => Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · intro h hn
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (h hn)
        exact Fin.castSucc_ne_last j hj
    rw [hf, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro s hs
    simp [Finset.prod_map, Finset.mapEmbedding_apply]
  · intro s hs h hm
    exact h (Finset.prod_eq_zero hm (Fin.snoc_last ..))
lemma ev_const (n : ℕ) (x : Fin n → K) (a : K) (p : MvPolynomial (Fin (n+1)) K) :
    eval x (constSpec n a p) = eval (sn x a) p := by
  simp only [constSpec, eva, snoc_fun, eval_X, eval_C]
lemma ordinaryLift (n : ℕ) (p : MvPolynomial (Fin n) K) (hp : p.IsSymmetric) :
    ∃ f : MvPolynomial (Fin (n+1)) K, f.IsSymmetric ∧ aeval (Fin.snoc X 0) f = p := by
  obtain ⟨P,hP⟩ := rep p hp
  let F := esymmAlgHom (Fin (n+1)) K n P
  refine ⟨F.val, F.property, ?_⟩
  change aeval (Fin.snoc X 0) ((esymmAlgHom (Fin (n+1)) K n P).val) = p
  rw [esymmAlgHom_apply, cp]
  simpa only [zeroEsymm] using hP
lemma shiftLift (n : ℕ) (a : K) (g : MvPolynomial (Fin n) K) (hg : isShiftedSymmetric g) :
    ∃ f : MvPolynomial (Fin (n+1)) K, isShiftedSymmetric f ∧ constSpec n a f = g := by
  letI := infK (K := K)
  let b : K := a - n
  let G := aeval (fun i : Fin n => X i + C b) (up n g)
  have hG : G.IsSymmetric := by
    rw [sym]
    intro e x
    simp only [G, eva, map_add, eval_X, eval_C, Function.comp_apply]
    exact sym.mp (show (up n g).IsSymmetric from hg) e (fun i => x i + b)
  obtain ⟨F,hF,h0⟩ := ordinaryLift n G hG
  let f := dn (n+1) (aeval (fun i : Fin (n+1) => X i - C b) F)
  refine ⟨f, ?_, ?_⟩
  · change (up (n+1) f).IsSymmetric
    simp only [f, up_dn, sym, eva, map_sub, eval_X, eval_C]
    intro e x
    exact sym.mp hF e (fun i => x i - b)
  · apply MvPolynomial.funext
    intro x
    have h := congrArg (eval (fun i : Fin n => x i - (i.val : K) - b)) h0
    simp only [eva, snoc_fun, eval_X, map_zero, G, up, map_add, eval_C] at h
    rw [ev_const]
    simp only [f, dn, eva, map_sub, eval_X, eval_C]
    have he : (fun i : Fin (n+1) => sn x a i - (i.val : K) - b) =
        sn (fun i : Fin n => x i - (i.val : K) - b) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [sn,b]
    rw [he]
    have hx : (fun i : Fin n => x i - (i.val : K) - b + b + (i.val : K)) = x := by
      funext i
      ring
    simpa only [hx] using h

lemma constantObstruction (n : ℕ) (a : K) (f : MvPolynomial (Fin (n+1)) K)
    (hf : isSlCenter f) (hs : isSlCenter (constSpec n a f)) : ∃ c : K, f = C c := by
  classical
  letI := infK (K := K)
  let F := up (n+1) f
  let b : K := a - n
  have hF : F.IsSymmetric := hf.1
  have hT : isTranslationInvariant F := by
    rw [ti]
    intro x c
    simpa only [F, up, eva, map_add, eval_X, eval_C, add_right_comm] using
      (ti.mp hf.2) (fun i => x i + (i.val : K)) c
  have he (x : Fin n → K) : (fun i : Fin (n+1) => sn x b i + (i.val : K)) =
      sn (fun i : Fin n => x i + (i.val : K)) a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [sn,b]
  have hcap (x : Fin n → K) (c : K) :
      eval (sn (fun i => x i + c) b) F = eval (sn x b) F := by
    have h := ti.mp hs.2 (fun i => x i + (i.val : K)) c
    simp only [F, up, eva, map_add, eval_X, eval_C, he]
    simpa only [ev_const, add_right_comm] using h
  have hlast (x : Fin n → K) (z : K) : eval (sn x z) F = eval (sn x b) F := by
    have h := ti.mp hT (sn x z) (b-z)
    have heq := snoc_fun (fun d : K => d + (b-z)) x z
    rw [heq, show z + (b-z) = b by ring] at h
    exact h.symm.trans (hcap x (b-z))
  have hu (x : Fin (n+1) → K) (j : Fin (n+1)) (c : K) :
      eval (Function.update x j c) F = eval x F := by
    let e := Equiv.swap j (Fin.last n)
    have ej : e (Fin.last n) = j := Equiv.swap_apply_right ..
    have hx : ((Function.update x j c) ∘ e) = sn (fun i => x (e i.castSucc)) c := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [sn,ej]
      · have hne : e k.castSucc ≠ j := by
          rw [← ej]
          exact fun h => Fin.castSucc_ne_last k (e.injective h)
        simp [sn, Function.update_of_ne hne]
    have hy : (x ∘ e) = sn (fun i => x (e i.castSucc)) (x j) := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [sn,ej]
    rw [← sym.mp hF e (Function.update x j c), ← sym.mp hF e x, hx, hy]
    exact (hlast _ _).trans (hlast _ _).symm
  have hZ (x : Fin (n+1) → K) : eval x F = eval (fun _ => 0) F := by
    have hA (s : Finset (Fin (n+1))) : eval (fun i => if i ∈ s then x i else 0) F = eval (fun _ => 0) F := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [show (fun i => if i ∈ insert j s then x i else 0) =
          Function.update (fun i => if i ∈ s then x i else 0) j (x j) by
            funext i
            by_cases h : i = j <;> simp [h, Function.update_of_ne, Finset.mem_insert]]
        exact (hu _ _ _).trans ih
    simpa using hA Finset.univ
  refine ⟨eval (fun _ => 0) F, ?_⟩
  have hFC : F = C (eval (fun _ => 0) F) := MvPolynomial.funext fun x => by simpa only [eval_C] using hZ x
  have he' := congrArg (dn (n+1)) hFC
  simpa only [F, dn_up, show ∀ c : K, dn (n+1) (C c) = C c from fun c => by simp [dn]] using he'

noncomputable def ct (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => X i - C ((n : K)⁻¹) * ∑ j : Fin n, X j
noncomputable def bas (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => esymm (Fin n) K (i.val+1)
noncomputable def drop (n : ℕ) : MvPolynomial (Fin (n+1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.cons 0 X)
lemma ces (n k : ℕ) : centeredShiftedEsymm (K := K) n k = dn n (ct n (esymm (Fin n) K k)) := by
  simp only [centeredShiftedEsymm, ct, cp, dn, map_sub, aeval_X, aeval_C, map_mul, map_sum]
  rfl
lemma ct_one (n : ℕ) (hn : n ≠ 0) : ct n (esymm (Fin n) K 1) = 0 := by
  have h : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [ct, esymm_one, map_sum, aeval_X, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [show (n : MvPolynomial (Fin n) K) = C (n : K) by exact (map_natCast C n).symm,
    ← map_mul, mul_inv_cancel₀ h, map_one, one_mul, sub_self]
lemma div_ct {n : ℕ} (p : MvPolynomial (Fin n) K) :
    ∃ q, ct n p - p = esymm (Fin n) K 1 * q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [ct]⟩
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    refine ⟨q+s, ?_⟩
    rw [map_add]
    linear_combination hq + hs
  | mul_X p i hp =>
    obtain ⟨q,hq⟩ := hp
    let E := esymm (Fin n) K 1
    let c : MvPolynomial (Fin n) K := C ((n : K)⁻¹)
    have hi : ct n (X i) = X i - c * E := by simp [ct, c, E, esymm_one]
    refine ⟨q * (X i - c * E) - p * c, ?_⟩
    rw [map_mul, hi]
    change ct n p - p = E * q at hq
    change ct n p * (X i - c * E) - p * X i = E * _
    linear_combination (X i - c * E) * hq
lemma bas_sym {n : ℕ} (p : MvPolynomial (Fin n) K) : (bas n p).IsSymmetric := by
  have h : ((esymmAlgHom (Fin n) K n p).val).IsSymmetric := (esymmAlgHom (Fin n) K n p).property
  simpa only [esymmAlgHom_apply, bas] using h
lemma bas_inj (n : ℕ) : Function.Injective (bas (K := K) n) := by
  intro p q h
  apply esymmAlgHom_fin_injective K (Nat.le_refl n)
  apply Subtype.ext
  simpa only [esymmAlgHom_apply, bas] using h
lemma ctr_factor {n : ℕ} (P : MvPolynomial (Fin (n+1)) K) :
    dn (n+1) (ct (n+1) (bas (n+1) P)) = slBasisMap (n+1) (drop n P) := by
  change ((dn (n+1)).comp ((ct (n+1)).comp (bas (n+1)))) P = ((slBasisMap (n+1)).comp (drop n)) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [AlgHom.comp_apply, bas, drop, aeval_X, Fin.cons_zero, Fin.val_zero, zero_add, ct_one _ (Nat.succ_ne_zero n), map_zero]
  · simp only [AlgHom.comp_apply, bas, drop, slBasisMap, aeval_X, Fin.cons_succ, ces, Fin.val_succ, Nat.add_assoc]
lemma drop_ren (n : ℕ) (p : MvPolynomial (Fin n) K) : drop n (rename Fin.succ p) = p := by
  have h : (drop (K := K) n).comp (rename Fin.succ) = AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [drop]
  exact DFunLike.congr_fun h p
lemma kill (n : ℕ) (p : MvPolynomial (Fin n) K) (h : slBasisMap (n+1) p = 0) : p = 0 := by
  let T := rename Fin.succ p
  let E := esymm (Fin (n+1)) K 1
  have hzero : ct (n+1) (bas (n+1) T) = 0 := by
    have h' := ctr_factor T
    rw [show drop n T = p from drop_ren n p, h] at h'
    simpa only [up_dn, map_zero] using congrArg (up (n+1)) h'
  obtain ⟨q,hq⟩ := div_ct (bas (n+1) T)
  have heq : bas (n+1) T = E * (-q) := by
    rw [hzero, zero_sub] at hq
    simpa only [neg_mul_eq_mul_neg, neg_neg] using congrArg Neg.neg hq
  have he : E ≠ 0 := by
    have h1 : bas (K := K) (n+1) (X 0) = E := by simp [bas, E]
    rw [← h1, ← map_zero (bas (K := K) (n+1))]
    exact fun h => X_ne_zero _ (bas_inj (n+1) h)
  have hsym : (-q).IsSymmetric := by
    intro e
    have hs := bas_sym T e
    rw [heq, map_mul, (esymm_isSymmetric (Fin (n+1)) K 1) e] at hs
    exact mul_left_cancel₀ he hs
  obtain ⟨Q,hQ⟩ := rep (-q) hsym
  have hh : bas (n+1) Q = -q := hQ
  have hT : T = X 0 * Q := by
    apply bas_inj (n+1)
    rw [heq, map_mul, hh]
    simp [bas, E]
  have hD := congrArg (drop n) hT
  rw [show drop n T = p from drop_ren n p, map_mul, show drop n (X 0) = 0 by simp [drop], zero_mul] at hD
  exact hD

noncomputable def avg {n : ℕ} (x : Fin n → K) : K := (n : K)⁻¹ * ∑ i, x i
noncomputable def normed {n : ℕ} (x : Fin n → K) : Fin n → K := fun i => x i - avg x
lemma an {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
lemma avg_add {n : ℕ} (hn : n ≠ 0) (x : Fin n → K) (c : K) :
    avg (fun i => x i + c) = avg x + c := by
  simp [avg, Finset.sum_add_distrib, mul_add, ← mul_assoc, inv_mul_cancel₀ (an (K := K) hn)]
lemma ct_eval {n : ℕ} (x : Fin n → K) (p : MvPolynomial (Fin n) K) :
    eval x (ct n p) = eval (normed x) p := by
  simp only [ct, eva, map_sub, eval_X, eval_C, map_mul, map_sum]
  rfl
lemma ct_fix {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : isTranslationInvariant p) : ct n p = p := by
  letI := infK (K := K)
  apply MvPolynomial.funext
  intro x
  rw [ct_eval]
  change eval (fun i => x i - avg x) p = _
  simpa only [sub_eq_add_neg] using ti.mp hp x (-(avg x))
lemma centered {n : ℕ} (hn : n ≠ 0) (p : MvPolynomial (Fin n) K) (hp : p.IsSymmetric) :
    isSlCenter (dn n (ct n p)) := by
  constructor
  · change (up n (dn n (ct n p))).IsSymmetric
    rw [up_dn, sym]
    intro e x
    rw [ct_eval, ct_eval]
    have he : normed (x ∘ e) = normed x ∘ e := by
      have ha : avg (x ∘ e) = avg x := by
        simp only [avg, Function.comp_apply, Equiv.sum_comp e x]
      funext i
      change x (e i) - avg (x ∘ e) = x (e i) - avg x
      rw [ha]
    rw [he]
    exact sym.mp hp e (normed x)
  · rw [ti]
    intro x c
    simp only [dn, eva, map_sub, eval_X, eval_C, ct_eval]
    have he : (fun i : Fin n => x i + c - (i.val : K)) = (fun i => (x i - (i.val : K)) + c) := by
      funext i
      ring
    rw [he]
    congr 2
    funext i
    simp only [normed, avg_add hn]
    ring
lemma up_ti {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : isTranslationInvariant p) :
    isTranslationInvariant (up n p) := by
  rw [ti] at hp ⊢
  intro x c
  simpa only [up, eva, map_add, eval_X, eval_C, add_right_comm] using hp (fun i => x i + (i.val : K)) c
lemma rangeBasis {n : ℕ} (f : MvPolynomial (Fin (n+1)) K) :
    isSlCenter f ↔ ∃ P : MvPolynomial (Fin n) K, slBasisMap (n+1) P = f := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := rep (up (n+1) f) h.1
    refine ⟨drop n P, ?_⟩
    rw [← ctr_factor, show bas (n+1) P = up (n+1) f from hP, ct_fix _ (up_ti f h.2), dn_up]
  · rintro ⟨P,rfl⟩
    rw [← drop_ren n P, ← ctr_factor]
    exact centered (Nat.succ_ne_zero n) _ (bas_sym _)
lemma basisInj (n : ℕ) : Function.Injective (slBasisMap (K := K) (n+1)) := by
  intro p q h
  apply sub_eq_zero.mp
  apply kill n
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr h)

lemma avg_snoc {n : ℕ} (hn : n ≠ 0) (x : Fin n → K) : avg (sn x (avg x)) = avg x := by
  rw [avg, Fin.sum_univ_castSucc]
  simp only [sn, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one, avg]
  have h : (n : K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp [an (K := K) hn, h]
lemma avg_idx {n : ℕ} (hn : n ≠ 0) : avg (fun i : Fin n => (i.val : K)) = ((n : K) - 1) / 2 := by
  have ht := congrArg (fun m : ℕ => (m : K)) (Finset.sum_range_id_mul_two n)
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at ht
  rw [avg, Fin.sum_univ_eq_sum_range]
  field_simp [an (K := K) hn]
  linear_combination ht
noncomputable def unidx {n : ℕ} (x : Fin n → K) : Fin n → K := fun i => x i - (i.val : K)
lemma bary_eval (n : ℕ) (x : Fin n → K) (f : MvPolynomial (Fin (n+1)) K) :
    eval x (barySpec n f) = eval (sn x (avg x + ((n : K) + 1)/2)) f := by
  simp only [barySpec, eva, snoc_fun, eval_X, map_add, map_mul, map_sum, eval_C, avg, Nat.cast_add, Nat.cast_one]
lemma cent_eval (n k : ℕ) (x : Fin n → K) :
    eval x (centeredShiftedEsymm n k) = eval (normed (unidx x)) (esymm (Fin n) K k) := by
  simp only [centeredShiftedEsymm, eva, map_sub, eval_X, eval_C, map_mul, map_sum]
  rfl
lemma bary_tuple {n : ℕ} (hn : n ≠ 0) (x : Fin n → K) :
    normed (unidx (sn x (avg x + ((n : K) + 1)/2))) = sn (normed (unidx x)) 0 := by
  have hlast : avg x + ((n : K) + 1) / 2 - (n : K) = avg (unidx x) := by
    have h : avg (unidx x) = avg x - avg (fun i : Fin n => (i.val : K)) := by
      simp only [unidx, avg, Finset.sum_sub_distrib, mul_sub]
    rw [h, avg_idx hn]
    ring
  have hu : unidx (sn x (avg x + ((n : K) + 1)/2)) = sn (unidx x) (avg (unidx x)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [unidx, sn, Fin.snoc_last, Fin.val_last] using hlast
    · simp [unidx, sn]
  rw [hu]
  change (fun i => sn (unidx x) (avg (unidx x)) i - avg (sn (unidx x) (avg (unidx x)))) =
    sn (fun i => unidx x i - avg (unidx x)) 0
  rw [avg_snoc hn]
  simpa only [sub_self] using snoc_fun (fun z : K => z - avg (unidx x)) (unidx x) (avg (unidx x))
lemma bary_es (n k : ℕ) (hn : n ≠ 0) :
    barySpec n (centeredShiftedEsymm (K := K) (n+1) k) = centeredShiftedEsymm n k := by
  letI := infK (K := K)
  apply MvPolynomial.funext
  intro x
  rw [bary_eval, cent_eval, cent_eval, bary_tuple hn]
  have h := congrArg (eval (normed (unidx x))) (zeroEsymm (K := K) n k)
  simpa only [eva, snoc_fun, eval_X, map_zero] using h
lemma bary_top (n : ℕ) (hn : n ≠ 0) :
    barySpec n (centeredShiftedEsymm (K := K) (n+1) (n+1)) = 0 := by
  rw [bary_es n (n+1) hn]
  have h : esymm (Fin n) K (n+1) = 0 := by
    unfold esymm
    rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  simp only [centeredShiftedEsymm, h, map_zero]
noncomputable def truncate (m : ℕ) : MvPolynomial (Fin (m+1)) K →ₐ[K] MvPolynomial (Fin m) K := aeval (sn X 0)
lemma bary_factor {m : ℕ} (P : MvPolynomial (Fin (m+1)) K) :
    barySpec (m+1) (slBasisMap (m+2) P) = slBasisMap (m+1) (truncate m P) := by
  change ((barySpec (m+1)).comp (slBasisMap (m+2))) P = ((slBasisMap (m+1)).comp (truncate m)) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [AlgHom.comp_apply, slBasisMap, truncate, aeval_X, sn, Fin.snoc_last, Fin.val_last, map_zero]
    exact bary_top (m+1) (Nat.succ_ne_zero m)
  · simp only [AlgHom.comp_apply, slBasisMap, truncate, aeval_X, sn, Fin.snoc_castSucc, Fin.val_castSucc]
    exact bary_es (m+1) _ (Nat.succ_ne_zero m)
lemma trunc_ren (m : ℕ) (p : MvPolynomial (Fin m) K) : truncate m (rename Fin.castSucc p) = p := by
  have h : (truncate (K := K) m).comp (rename Fin.castSucc) = AlgHom.id K (MvPolynomial (Fin m) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [truncate,sn]
  exact DFunLike.congr_fun h p
lemma bary_into {m : ℕ} (f : MvPolynomial (Fin (m+2)) K) (hf : isSlCenter f) : isSlCenter (barySpec (m+1) f) := by
  obtain ⟨P,rfl⟩ := (rangeBasis _).mp hf
  exact (rangeBasis _).mpr ⟨truncate m P, (bary_factor P).symm⟩
lemma bary_onto {m : ℕ} (g : MvPolynomial (Fin (m+1)) K) (hg : isSlCenter g) :
    ∃ f : MvPolynomial (Fin (m+2)) K, isSlCenter f ∧ barySpec (m+1) f = g := by
  obtain ⟨P,rfl⟩ := (rangeBasis _).mp hg
  refine ⟨slBasisMap (m+2) (rename Fin.castSucc P), (rangeBasis _).mpr ⟨_,rfl⟩, ?_⟩
  rw [bary_factor, trunc_ren]
end ShiftWork

-- Problem: Shifted Schur functions
theorem OMA.solution : type_of% @OMA.S_mo_260723.main := by
  intro K _ _
  refine ⟨ShiftWork.shiftLift, ShiftWork.constantObstruction, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ m => exact ⟨ShiftWork.basisInj m, ShiftWork.rangeBasis⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ m =>
      exact ⟨ShiftWork.bary_into, ShiftWork.bary_onto,
        fun k _ _ => ShiftWork.bary_es (m+1) k (Nat.succ_ne_zero m),
        ShiftWork.bary_top (m+1) (Nat.succ_ne_zero m)⟩