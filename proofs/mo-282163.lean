import OMAStatements.S_mo_282163
import Mathlib

-- Problem: mo-282163
-- Upstream: https://mathoverflow.net/questions/282163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_282163
open OMA.S_mo_282163

instance grp (A : AbGrp) : AddCommGroup A.Carrier :=
  { A with
    add_zero := fun x => (A.add_comm _ _).trans (A.zero_add x)
    neg_add_cancel := A.neg_add
    nsmul := A.nsmul
    zsmul := A.zsmul
    nsmul_succ := fun _ _ => A.add_comm _ _
    zsmul_succ' := fun _ _ => A.add_comm _ _ }

variable {n : ℕ} (M : CyclicModule n)

def hom {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier := .mk' f.toFun f.map_add

def s : M.ab.Carrier →+ M.ab.Carrier := .mk' M.act M.act_add

lemma it {α : Type} (f : α → α) (k x) : iterFun f k x = f^[k] x := by
  induction k <;> simp [iterFun, Function.iterate_succ_apply', *]

lemma ns (k x) : M.normSum k x = ∑ j ∈ Finset.range k, (s M)^[j] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih, ← it]; exact add_comm _ _

def N : M.ab.Carrier →+ M.ab.Carrier := .mk' M.norm fun x y => by
  simp [CyclicModule.norm, ns, iterate_map_add, Finset.sum_add_distrib]

lemma nat {m} {W : CyclicModule m} (g : M.ab.Carrier →+ W.ab.Carrier)
    (h : Function.Semiconj g (s M) (s W)) (k x) : g (M.normSum k x) = W.normSum k (g x) := by
  simp only [ns, map_sum, (h.iterate_right _).eq]

lemma telesc (x) (k : ℕ) : M.normSum k x - s M (M.normSum k x) = x - (s M)^[k] x := by
  simp only [ns, map_sum, ← Finset.sum_sub_distrib, ← Function.iterate_succ_apply']
  exact Finset.sum_range_sub' (fun j => (s M)^[j] x) k

lemma fixedN (x) : s M (N M x) = N M x :=
  (sub_eq_zero.mp ((telesc M x n).trans (by
    rw [show (s M)^[n] x = x from (it _ _ _).symm.trans (M.act_pow_n x), sub_self]))).symm

lemma fixedSum (x) (h : s M x = x) : M.normSum n x = n • x := by
  simp [ns, Function.iterate_fixed h]

lemma acyclic (hd : M.ab.IsDivisible n) (ht : M.ab.IsTorsionFree n) :
    M.H1Zero ∧ M.H2Zero := by
  have tf : ∀ x : M.ab.Carrier, n • x = 0 → x = 0 := ht
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hd x
    change N M (n • y) = 0 at hx
    rw [map_nsmul] at hx
    refine ⟨-∑ j ∈ Finset.range n, M.normSum j y, ?_⟩
    change s M _ - _ = n • y
    rw [map_neg, neg_sub_neg, map_sum, ← Finset.sum_sub_distrib]
    simp [telesc, Finset.sum_sub_distrib, ← ns, show M.normSum n y = 0 from tf _ hx]
  · obtain ⟨y, rfl⟩ := hd x
    change s M (n • y) = n • y at hx
    rw [map_nsmul] at hx
    exact ⟨y, fixedSum M y (sub_eq_zero.mp (tf _ (by rw [smul_sub, hx, sub_self])))⟩

variable (K : KummerLaurentUnits n)
abbrev iA := hom K.inclA
abbrev iP := hom K.inclP

def coord (m : ℤ) (a : K.AUnits.Carrier) (p : K.P.ab.Carrier) :=
  m • K.u + (iA K a + iP K p)

lemma sa (a) : s K.M (iA K a) = iA K a := K.inclA_act a

lemma su : s K.M K.u = K.u + iA K K.zeta := K.act_u

lemma step (m a p) : s K.M (coord K m a p) =
    coord K m (m • K.zeta + a) (s K.P p) := by
  have hp : s K.M (iP K p) = iP K (s K.P p) := K.inclP_act p
  simp only [coord, map_add, map_zsmul, su, sa, hp, smul_add]
  abel

lemma kummer (hn : 1 ≤ n) : K.M.H1Zero ∧ K.M.H2Zero := by
  have hj (j : ℕ) : (s K.M)^[j] K.u = K.u + j • iA K K.zeta := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, su, sa, succ_nsmul]; abel
  obtain ⟨b, hb⟩ : ∃ b, N K.M K.u = (n : ℤ) • K.u + iA K b := by
    refine ⟨(∑ j ∈ Finset.range n, j) • K.zeta, ?_⟩
    change K.M.normSum n K.u = _
    simp [ns, hj, Finset.sum_add_distrib, ← Finset.sum_smul]
  have formula (m a p) : N K.M (coord K m a p) =
      coord K (m * n) (m • b + n • a) (N K.P p) := by
    have ha : N K.M (iA K a) = n • iA K a := fixedSum K.M _ (sa K a)
    have hp : N K.M (iP K p) = iP K (N K.P p) :=
      (nat K.P (iP K) (fun p => (K.inclP_act p).symm) n p).symm
    simp only [coord, map_add, map_zsmul, hb, ha, hp, map_nsmul, smul_add, mul_smul]
    abel
  have uniq : ∀ m l a c p q, coord K m a p = coord K l c q → _ := K.decomp_unique
  have hp := acyclic K.P K.P_div K.P_tf
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨m, a, p, rfl⟩ := K.decomp x
    change N K.M (coord K m a p) = 0 at hx
    rw [formula] at hx
    obtain ⟨hm, ha, hp'⟩ := uniq _ 0 _ 0 _ 0 (hx.trans (by simp [coord]))
    obtain rfl : m = 0 := (mul_eq_zero.mp hm).resolve_right (by omega)
    rw [zero_smul, zero_add] at ha
    obtain ⟨r, rfl⟩ : ∃ r : ℤ, a = r • K.zeta := K.AUnits_ntors a ha
    obtain ⟨q, rfl⟩ : ∃ q, s K.P q - q = p := hp.1 p hp'
    refine ⟨coord K r 0 q, ?_⟩
    change s K.M _ - _ = coord K 0 _ _
    rw [step]
    simp [coord]
    abel
  · obtain ⟨m, a, p, rfl⟩ := K.decomp x
    change s K.M (coord K m a p) = coord K m a p at hx
    rw [step] at hx
    obtain ⟨-, ha, hp'⟩ := uniq _ _ _ _ _ _ hx
    obtain ⟨l, rfl⟩ := (K.zeta_order m).mp (add_eq_right.mp ha)
    obtain ⟨q, rfl⟩ := hp.2 p hp'
    obtain ⟨c, hc⟩ : ∃ c, n • c = a - l • b := K.AUnits_div (a - l • b)
    refine ⟨coord K l c q, ?_⟩
    change N K.M (coord K l c q) = coord K _ _ _
    rw [formula, hc, mul_comm l, add_sub_cancel]
    rfl

lemma spl (r : ℕ) (h : M.H1Zero ∧ M.H2Zero) :
    (splitTorusModule M r).H1Zero ∧ (splitTorusModule M r).H2Zero := by
  have e (x : Fin r → M.ab.Carrier) (i : Fin r) :
      (splitTorusModule M r).norm x i = M.norm (x i) :=
    nat (splitTorusModule M r) (.mk' (fun y => y i) fun _ _ => rfl) (fun _ => rfl) n x
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · choose y hy using fun i => h.1 (x i) ((e x i).symm.trans (congrFun hx i))
    exact ⟨y, funext hy⟩
  · choose y hy using fun i => h.2 (x i) (congrFun hx i)
    exact ⟨y, funext fun i => (e y i).trans (hy i)⟩

lemma two (V : CyclicModule 2) (x) : V.norm x = s V x + x := congrArg _ (add_zero x)

lemma twist (V : CyclicModule 2) (h : V.H1Zero ∧ V.H2Zero) :
    (signTwistModule V).H1Zero ∧ (signTwistModule V).H2Zero := by
  refine ⟨fun x hx => ?_, fun x (hx : -s V x = x) => ?_⟩
  · obtain ⟨y, hy⟩ := h.2 x (neg_add_eq_zero.mp ((two _ x).symm.trans hx))
    refine ⟨-y, show -s V (-y) + - -y = x from ?_⟩
    rw [map_neg, neg_neg, neg_neg, ← two]; exact hy
  · obtain ⟨y, hy⟩ := h.1 x ((two V x).trans
      (eq_neg_iff_add_eq_zero.mp (neg_eq_iff_eq_neg.mp hx)))
    refine ⟨-y, (two _ _).trans (show -s V (-y) + -y = x from ?_)⟩
    rw [map_neg, neg_neg]; exact hy

lemma hs {A B C D : AbGrp} (S : HSExactSeq A B C D)
    (ha : A.IsTrivial) (hd : D.IsTrivial) :
    S.res.IsIso ∧ (C.IsTrivial → B.IsTrivial) := by
  have inj : Function.Injective (hom S.res) := (injective_iff_map_eq_zero _).mpr fun x e => by
    obtain ⟨a, rfl⟩ := (S.exact_at_H1Et x).mp e
    exact (congrArg (hom S.inf) (ha a)).trans (map_zero _)
  exact ⟨⟨fun _ _ h => inj h, fun y => (S.exact_at_PicInv y).mp (hd _)⟩,
    fun hc x => inj ((hc _).trans (map_zero (hom S.res)).symm)⟩

abbrev pack (G : Type) [i : AddCommGroup G] : AbGrp :=
  { i with Carrier := G, neg_add := neg_add_cancel }

lemma pn {G : Type} [AddCommGroup G] (k : ℕ) (x : G) : (pack G).nsmul k x = k • x := by
  induction k <;> simp [AbGrp.nsmul, succ_nsmul', *] <;> rfl

lemma pz {G : Type} [AddCommGroup G] (k : ℤ) (x : G) : (pack G).zsmul k x = k • x := by
  cases k <;> simp [AbGrp.zsmul, pn, negSucc_zsmul]

abbrev T (n : ℕ) := AddCircle (n : ℚ)
def root (n : ℕ) : T n := ↑(1 : ℚ)

abbrev U (n : ℕ) := ℤ × T n × ℚ

def shift (f : ℚ →+ ℚ) : U n →+ U n :=
  .mk' (fun x => (x.1, x.2.1 + x.1 • root n, f x.2.2)) fun x y => by
    ext <;> simp [add_smul, add_add_add_comm]

lemma dc (m : ℤ) (a : T n) (p : ℚ) :
    ((pack (U n)).zsmul m (1,0,0) : U n) + ((0,a,0) + (0,0,p)) = (m,a,p) := by
  rw [pz]; ext <;> simp

def model (hn : 1 ≤ n) (f : ℚ →+ ℚ) (hf : ∀ x, iterFun f n x = x) :
    KummerLaurentUnits n where
  M :=
    { ab := pack (U n)
      act := shift f
      act_add := map_add (shift f)
      act_pow_n := fun (x : U n) => by
        have e (k) : (shift f)^[k] x = (x.1, x.2.1 + k • x.1 • root n, f^[k] x.2.2) := by
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [shift, Function.iterate_succ_apply', succ_nsmul, add_assoc]
        change iterFun (shift f) n x = x
        rw [it, e, ← it f, hf, smul_comm,
          show n • root n = 0 by simp [root, ← AddCircle.coe_nsmul], smul_zero, add_zero] }
  AUnits := pack (T n)
  P := ⟨pack ℚ, f, map_add f, hf⟩
  inclA := ⟨fun a => (0,a,0), fun _ _ => Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)⟩
  inclP := ⟨fun p => (0,0,p), fun _ _ => Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)⟩
  inclA_act := fun a => show shift f (0,a,0) = (0,a,0) by simp [shift]
  inclP_act := fun p => show shift f (0,0,p) = (0,0,f p) by simp [shift]
  u := (1,0,0)
  zeta := root n
  zeta_order := fun k => by
    simp only [pz, root, ← AddCircle.coe_zsmul]
    refine (AddCircle.coe_eq_zero_iff _).trans (exists_congr fun q => ?_)
    rw [eq_comm]; simp [mul_comm]; norm_cast
  act_u := show shift f (1,0,0) = (1,0,0) + (0,root n,0) by simp [shift]
  AUnits_div := fun x => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((y / n : ℚ) : T n), (pn _ _).trans ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  AUnits_ntors := fun x h => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨r, hr⟩ := (AddCircle.coe_eq_zero_iff _).mp
      (show ((n • y : ℚ) : T n) = 0 from (pn _ _).symm.trans h)
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_comm] at hr
    refine ⟨r, .trans ?_ (pz _ _).symm⟩
    rw [root, ← AddCircle.coe_zsmul, zsmul_one, mul_left_cancel₀ (by positivity : (n : ℚ) ≠ 0) hr]
  P_div := fun (x : ℚ) => ⟨x / (n : ℚ), (pn _ _).trans (by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])⟩
  P_tf := fun (x : ℚ) h => (smul_eq_zero.mp ((pn n x).symm.trans h)).resolve_left (by omega)
  decomp := fun x => ⟨x.1, x.2.1, x.2.2, (dc _ _ _).symm⟩
  decomp_unique := fun m l a b p q h => by
    simpa using (dc m a p).symm.trans (h.trans (dc l b q))

end OMA.Aux_mo_282163

open OMA.Aux_mo_282163 in
theorem OMA.solution : type_of% @OMA.S_mo_282163.main := by
  refine ⟨fun n M => ⟨fun x => ?_, fixedN M, fun _ => acyclic M⟩, fun _ hn K => kummer K hn,
    fun _ r hn K => spl K.M r (kummer K hn),
    fun K => twist K.M (kummer K (by decide)), fun S => hs S, ⟨⟨(1 : ℤ), rfl⟩, nofun⟩, ?_,
    ⟨⟨(1 : ℤ), rfl⟩, nofun⟩, fun n hn => ⟨model hn (.id ℚ) fun x => by simp [it]⟩,
    ⟨model (n := 2) (by decide) (-.id ℚ) neg_neg, (1 : ℚ), by change -(1 : ℚ) ≠ 1; norm_num⟩⟩
  · change N M (s M x - x) = 0
    rw [map_sub, sub_eq_zero]
    exact (nat M (s M) (fun _ => rfl) n x).symm.trans (fixedN M x)
  · exact fun ⟨x, h⟩ => Subtype.ext ((show ∀ z : ℤ, -z = z → z = 0 by omega) x h)
