import OMAStatements.S_mo_412058
import Mathlib

-- Problem: mo-412058
-- Upstream: https://mathoverflow.net/questions/412058
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_412058
open OMA.S_mo_412058

theorem part1 : Part1 := by
  intro R D Θ M G _ _ _ _ _ A MM F F1
  have hc ξ f := eq_add_of_sub_eq' (A.emb_comm_R ξ f)
  refine ⟨fun m f ξ P s => ?_, fun m f ξ P => ⟨by
      simp only [kosDiff1, A.emb_smul, MM.rmul_mul, F.balanced, mul_assoc], ?_⟩,
    fun m ξ P => by simp [kosAug0, MM.rmul_mul],
    fun m ξ P => by simp [kosDiff2, A.bracket_self, F1.zero_ξ], fun m ξ η P => by
      simp only [kosDiff1, ← MM.rmul_mul, ← mul_assoc, eq_add_of_sub_eq' (A.emb_bracket ξ η),
        MM.rmul_add_right, F.add_left, add_mul, F.add_right]
      abel⟩
  all_goals
    simp only [kosDiff1Sign, kosDiff1, A.emb_smul, ← mul_assoc, hc, add_mul, F.add_right,
      ← F.balanced, ← MM.rmul_mul, MM.rmul_add_right, F.add_left]
    module

theorem part2 : Part2 := by
  intro R D Θ M G _ _ _ _ _ A MM F0 F1 actG ha hs h0 h1
  refine ⟨MM.rmul_mul, fun m ξ P Q => ?_, fun m ξ η P Q => ?_⟩ <;>
    simp only [kosDiff1, kosDiff2, ha, hs, h0, h1, mul_assoc]


section
variable {n : Nat} {M : Type} [AddCommGroup M]

theorem sum_eq (f : Fin n → M) : sumFin n f = ∑ k, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_succ, ← ih]; rfl

def actHom (CM : CommDerivMod n M) (k : Fin n) : M →+ M :=
  AddMonoidHom.mk' (CM.act · k) (CM.act_add · · k)

def diffHom (CM : CommDerivMod n M) : KosChain n M →+ KosChain n M :=
  AddMonoidHom.mk' (kosDiffAll CM) fun c e => by
    funext I α
    simp only [kosDiffAll, sum_eq, Pi.add_apply, CM.act_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [add_sub_add_comm]

theorem diff_natural (CM : CommDerivMod n M) (L : M →+ M)
    (h : ∀ x k, L (CM.act x k) = CM.act (L x) k) (c : KosChain n M) :
    kosDiffAll CM (fun I α => L (c I α)) = fun I α => L (kosDiffAll CM c I α) := by
  funext I α
  simp only [kosDiffAll, sum_eq, map_sum, apply_ite L, map_zero, map_zsmul, map_sub, h]

def tailCM (CM : CommDerivMod (n+1) M) : CommDerivMod n M :=
  ⟨(CM.act · ·.succ), (CM.act_add · · ·.succ), (CM.act_zero ·.succ), (CM.act_comm · ·.succ ·.succ)⟩

def slice (c : KosChain (n+1) M) (b : Bool) (a : Nat) : KosChain n M :=
  fun I α => c (Fin.cons b I) (Fin.cons a α)

omit [AddCommGroup M] in
theorem slice_ext {c e : KosChain (n+1) M} (h : ∀ b a, slice c b a = slice e b a) : c = e := by
  funext I α
  rw [← Fin.cons_self_tail I, ← Fin.cons_self_tail α]
  exact congrFun (congrFun (h _ _) _) _

def headAct (CM : CommDerivMod (n+1) M) : KosChain n M →+ KosChain n M :=
  ((actHom CM 0).compLeft _).compLeft _

def coord {X : Type} [AddCommGroup X] (A : X →+ X) (c : Nat → X) (a : Nat) :=
  A (c a) - if a = 0 then 0 else c (a-1)

theorem setBit_eq (I : Fin n → Bool) (k : Fin n) (b : Bool) :
    setBit I k b = Function.update I k b := by
  funext i
  simp [setBit, Function.update_apply]

theorem dec_eq (α : Fin n → Nat) (k : Fin n) : decCoord α k = Function.update α k (α k - 1) := by
  funext i
  simp [decCoord, Function.update_apply]

theorem sign_zero (I : Fin (n+1) → Bool) : kosSign I 0 = 1 := rfl

theorem sign_succ (b : Bool) (I : Fin n → Bool) (k : Fin n) :
    kosSign (Fin.cons b I) k.succ = (if b then -1 else 1) * kosSign I k := by
  have h : countBefore (Fin.cons b I) k.succ = (if b then 1 else 0) + countBefore I k := by
    cases k; rfl
  cases b <;> simp [kosSign, h]
  split_ifs <;> omega

theorem slice_diff_false (CM : CommDerivMod (n+1) M) (c : KosChain (n+1) M) :
    slice (diffHom CM c) false = coord (headAct CM) (slice c true) +
      fun a => diffHom (tailCM CM) (slice c false a) := by
  funext a I α
  simp [diffHom, slice, kosDiffAll, sum_eq, Fin.sum_univ_succ, sign_zero, sign_succ, setBit_eq,
    dec_eq, ← Fin.cons_update, coord]
  split_ifs <;> rfl

theorem slice_diff_true (CM : CommDerivMod (n+1) M) (c : KosChain (n+1) M) :
    slice (diffHom CM c) true = fun a => -diffHom (tailCM CM) (slice c true a) := by
  funext a I α
  simp [diffHom, slice, kosDiffAll, sum_eq, Fin.sum_univ_succ, sign_succ, setBit_eq,
    dec_eq, ← Fin.cons_update, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [tailCM]

theorem head_comm (CM : CommDerivMod (n+1) M) (c : KosChain n M) :
    diffHom (tailCM CM) (headAct CM c) = headAct CM (diffHom (tailCM CM) c) :=
  diff_natural (tailCM CM) (actHom CM 0) (fun x k => CM.act_comm x k.succ 0) c

theorem diff_sq (n : Nat) (CM : CommDerivMod n M) (c : KosChain n M) :
    diffHom CM (diffHom CM c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine slice_ext fun b a => ?_
    cases b
    · simp [slice_diff_false, slice_diff_true, coord, head_comm, ih, apply_ite (diffHom (tailCM CM))]
      split_ifs <;> abel_nf <;> rfl
    · simp [slice_diff_true, ih]
      rfl

theorem pop_eq (I : Fin n → Bool) : popcount I = ∑ i, if I i then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_succ, ← ih]; rfl

theorem diff_degree (CM : CommDerivMod n M) (c : KosChain n M) (p : Nat)
    (h : InDegree c (p+1)) : InDegree (kosDiffAll CM c) p := by
  intro I α hi
  refine (sum_eq _).trans (Finset.sum_eq_zero fun k _ => ite_eq_left_iff.2 fun hk => ?_)
  have hn : popcount (setBit I k true) = popcount I + 1 := by
    have h' i : (if setBit I k true i then 1 else 0) = (if i = k then 1 else 0) + if I i then 1 else 0 := by
      by_cases hi : i = k <;> simp_all [setBit]
    simp [pop_eq, h', Finset.sum_add_distrib, add_comm]
  simp [h (setBit I k true) _ (by omega), CM.act_zero]

theorem diff_shift (CM : CommDerivMod n M) (c : KosChain n M) (r : Fin n) :
    kosDiffAll CM (kosRmulDeriv c r) = kosRmulDeriv (kosDiffAll CM c) r := by
  funext I α
  unfold kosDiffAll kosRmulDeriv
  simp only [sum_eq]
  split_ifs with hr
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = r <;> simp_all [decCoord, Ne.symm, CM.act_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = r
    · simp [hk, hr]
    · have h : decCoord (decCoord α k) r = decCoord (decCoord α r) k := by
        funext i
        grind [decCoord]
      simp [hr, h, show decCoord α k r = α r by simp [decCoord, Ne.symm hk],
        show decCoord α r k = α k by simp [decCoord, hk]]

theorem dual_pop (I : Fin n → Bool) : popcount (deRhamDual I) + popcount I = n := by
  rw [pop_eq, pop_eq, ← Finset.sum_add_distrib,
    Finset.sum_const_nat (m := 1) fun i _ => by cases h : I i <;> simp [deRhamDual, h]]
  simp

theorem part3 : Part3 := by
  intro n M _ CM c
  refine ⟨fun I α => congrFun (congrFun (diff_sq n CM c) I) α, diff_degree CM c,
    fun r I α => by rw [diff_shift],
    fun L ha hc I α => congrFun (congrFun (diff_natural CM (AddMonoidHom.mk' L ha) hc c) I) α,
    fun I => ⟨by funext k; simp [deRhamDual], dual_pop I⟩, fun J α => ?_⟩
  unfold twistedDRDiff kosDiffAll
  congr 1
  funext k
  cases h : J k <;> simp [deRhamDual, h, show deRhamDual (setBit J k false) =
    setBit (deRhamDual J) k true by funext i; by_cases hi : i = k <;> simp [deRhamDual, setBit, hi]]


end

section
variable {X : Type} [AddCommGroup X]

def back (A : X →+ X) : Nat → Nat → (Nat → X) →+ X
  | 0, _ => 0
  | L+1, a => A.comp (back A L (a+1)) - Pi.evalAddMonoidHom _ (a+1)

def evalSeq (A : X →+ X) (L : Nat) : (Nat → X) →+ X :=
  Pi.evalAddMonoidHom _ 0 - A.comp (back A L 0)

def embedSeq (x : X) (a : Nat) : X :=
  if a = 0 then x else 0

theorem back_comm (A d : X →+ X) (h : ∀ x, d (A x) = A (d x))
    (c : Nat → X) (L a : Nat) : back A L a (fun i => d (c i)) = d (back A L a c) := by
  induction L generalizing a with
  | zero => simp [back]
  | succ L ih => simp [back, ih, h]

theorem eval_comm (A d : X →+ X) (h : ∀ x, d (A x) = A (d x))
    (c : Nat → X) (L : Nat) : evalSeq A L (fun i => d (c i)) = d (evalSeq A L c) := by
  simp [evalSeq, back_comm A d h, h]

theorem back_stable (A : X →+ X) (c : Nat → X) (L a : Nat)
    (h : c (a+L+1) = 0) : back A (L+1) a c = back A L a c := by
  induction L generalizing a with
  | zero => simp [back, h]
  | succ L ih => exact congrArg (A · - c (a+1)) (ih _ (by convert h using 2; omega))

theorem coord_back (A : X →+ X) (c : Nat → X) (L : Nat)
    (hc : ∀ a, L ≤ a → c a = 0) (a : Nat) :
    coord A (fun a => back A L a c) a = c a - embedSeq (evalSeq A L c) a := by
  cases a with
  | zero => simp [coord, evalSeq, embedSeq]
  | succ a => simp [coord, embedSeq, ← back_stable A c L a (hc _ (by omega)), back]

theorem back_coord (A : X →+ X) (c : Nat → X) (L a : Nat)
    (h : c (a+L) = 0) : back A L a (coord A c) = c a := by
  induction L generalizing a with
  | zero => exact h.symm
  | succ L ih => simp [back, ih (a+1) (by convert h using 2; omega), coord]

theorem eval_coord (A : X →+ X) (c : Nat → X) (L : Nat)
    (h : c L = 0) : evalSeq A L (coord A c) = 0 := by
  simp [evalSeq, back_coord A c L 0 (by simpa using h), coord]

theorem eval_embed (A : X →+ X) (x : X) (L : Nat) : evalSeq A L (embedSeq x) = x := by
  have h : ∀ a, back A L a (embedSeq x) = 0 := by induction L <;> simp [back, embedSeq, *]
  simp [evalSeq, h, embedSeq]

end

section
variable {n : Nat} {M : Type} [AddCommGroup M]

theorem bound_head {c : KosChain (n+1) M} {B : Nat} (hc : HasBound c B)
    (b : Bool) (a : Nat) (ha : B ≤ a) : slice c b a = 0 :=
  funext₂ fun _ _ => hc _ _ ⟨0, ha⟩

theorem slice_add (c e : KosChain (n+1) M) (b : Bool) (a : Nat) :
    slice (c+e) b a = slice c b a + slice e b a := rfl

abbrev reduceChain (CM : CommDerivMod (n+1) M) (L : Nat) (c : KosChain (n+1) M) :=
  evalSeq (headAct CM) L (slice c false)

theorem eval_zero (CM : CommDerivMod (n+1) M) (c : Nat → KosChain n M) (I α)
    (h : ∀ a, c a I α = 0) (L : Nat) : evalSeq (headAct CM) L c I α = 0 := by
  have hb : ∀ a, back (headAct CM) L a c I α = 0 := by
    induction L with
    | zero => exact fun _ => rfl
    | succ L ih =>
      intro a
      change CM.act (back (headAct CM) L (a+1) c I α) 0 - c (a+1) I α = 0
      rw [ih, h, CM.act_zero, sub_zero]
  change c 0 I α - CM.act (back (headAct CM) L 0 c I α) 0 = 0
  rw [h, hb, CM.act_zero, sub_zero]

theorem reduce_bound (CM : CommDerivMod (n+1) M) {c : KosChain (n+1) M} {B : Nat}
    (hc : HasBound c B) (L : Nat) : HasBound (reduceChain CM L c) B :=
  fun I α ⟨k, hk⟩ => eval_zero CM _ I α (fun _ => hc _ _ ⟨k.succ, hk⟩) L

def cone (f : Nat → KosChain n M) (x : KosChain n M) : KosChain (n+1) M :=
  fun I α => (bif I 0 then f else embedSeq x) (α 0) (Fin.tail I) (Fin.tail α)

theorem reduce_diff (CM : CommDerivMod (n+1) M) (B : Nat) (c : KosChain (n+1) M)
    (hc : HasBound c B) :
    reduceChain CM (B+1) (diffHom CM c) = diffHom (tailCM CM) (reduceChain CM (B+1) c) := by
  rw [reduceChain, slice_diff_false, map_add, eval_coord _ _ _ (bound_head hc true _ (by omega)), zero_add]
  exact eval_comm _ _ (head_comm CM) _ _

def homLift (CM : CommDerivMod (n+1) M) (L : Nat)
    (H : KosChain n M → KosChain n M) (c : KosChain (n+1) M) :=
  cone (fun a => back (headAct CM) L a (slice c false)) (H (reduceChain CM L c))

theorem lift_hom_identity (CM : CommDerivMod (n+1) M) (B : Nat)
    (ε : KosChain n M → M) (s : M → KosChain n M) (H : KosChain n M → KosChain n M)
    (hH : ∀ c, HasBound c B →
      diffHom (tailCM CM) (H c) + H (diffHom (tailCM CM) c) = c - s (ε c))
    (c : KosChain (n+1) M) (hc : HasBound c B) :
    diffHom CM (homLift CM (B+1) H c) + homLift CM (B+1) H (diffHom CM c) +
      cone 0 (s (ε (reduceChain CM (B+1) c))) = c := by
  refine slice_ext fun b a => ?_
  rw [slice_add, slice_add]
  cases b
  · rw [slice_diff_false]
    change coord (headAct CM) (fun a => back (headAct CM) (B+1) a (slice c false)) a +
      diffHom (tailCM CM) (embedSeq (H (reduceChain CM (B+1) c)) a) +
      embedSeq (H (reduceChain CM (B+1) (diffHom CM c))) a +
      embedSeq (s (ε (reduceChain CM (B+1) c))) a = slice c false a
    rw [coord_back _ _ _ (fun a ha => bound_head hc false a (by omega)), reduce_diff CM B c hc]
    cases a <;> simp [embedSeq]
    linear_combination (norm := abel) hH _ (reduce_bound CM hc (B+1))
  · rw [slice_diff_true]
    change -diffHom (tailCM CM) (back (headAct CM) (B+1) a (slice c false)) +
      back (headAct CM) (B+1) a (slice (diffHom CM c) false) + 0 = slice c true a
    rw [slice_diff_false, map_add, back_coord _ _ _ _ (bound_head hc true _ (by omega)),
      back_comm _ _ (head_comm CM)]
    abel

theorem contract (n : Nat) (CM : CommDerivMod n M) (B : Nat) :
    ∃ (ε : KosChain n M → M) (s : M → KosChain n M) (H : KosChain n M → KosChain n M),
      (∀ m, ε (s m) = m) ∧
      (∀ c, HasBound c B → ε (diffHom CM c) = 0) ∧
      (∀ c, HasBound c B → diffHom CM (H c) + H (diffHom CM c) = c - s (ε c)) ∧
      (∀ c p, InDegree c (p+1) → ε c = 0) := by
  induction n with
  | zero =>
    refine ⟨fun c => c Fin.elim0 Fin.elim0, fun m _ _ => m, 0, fun _ => rfl, fun _ _ => rfl,
      fun c _ => ?_, fun c p h => h _ _ (by simp [popcount])⟩
    funext I α
    rw [Subsingleton.elim I Fin.elim0, Subsingleton.elim α Fin.elim0]
    exact (add_zero 0).trans (sub_self _).symm
  | succ n ih =>
    obtain ⟨ε, s, H, hs, he, hh, hp⟩ := ih (tailCM CM)
    refine ⟨fun c => ε (reduceChain CM (B+1) c), fun m => cone 0 (s m), homLift CM (B+1) H,
      fun m => (congrArg ε (eval_embed _ _ _)).trans (hs m), fun c hc => ?_,
      fun c hc => eq_sub_of_add_eq (lift_hom_identity CM B ε s H hh c hc),
      fun c p hc => hp _ p fun I α h =>
        eval_zero CM _ I α (fun _ => hc _ _ (by simpa [popcount] using h)) _⟩
    change ε (reduceChain CM (B+1) (diffHom CM c)) = 0
    rw [reduce_diff CM B c hc]
    exact he _ (reduce_bound CM hc (B+1))

theorem part4 : Part4 := by
  intro n M _ CM B
  obtain ⟨ε,s,H,hs,he,hh,hp⟩ := contract n CM B
  refine ⟨ε,s,H,hs,he, fun c hc I α => congrFun (congrFun (hh c hc) I) α, fun c p hc hd hdc => ?_⟩
  have h1 := hh c hc
  have h2 := hh 0 fun _ _ _ => rfl
  rw [show diffHom CM c = 0 from funext₂ hdc, hp c p hd] at h1
  rw [map_zero, hp 0 p fun _ _ _ => rfl] at h2
  refine ⟨H c - H 0, fun I α => congrFun (congrFun (?_ : diffHom CM (H c - H 0) = c) I) α⟩
  rw [map_sub]
  linear_combination (norm := abel) h1 - h2

end
end OMA.Aux_mo_412058

theorem OMA.solution : type_of% @OMA.S_mo_412058.main := by
  exact ⟨OMA.Aux_mo_412058.part1, OMA.Aux_mo_412058.part2, OMA.Aux_mo_412058.part3,
    OMA.Aux_mo_412058.part4⟩
