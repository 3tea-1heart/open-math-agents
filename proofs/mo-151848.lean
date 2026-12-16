import OMAStatements.S_mo_151848
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_151848
open scoped BigOperators

namespace OMA

abbrev Seed (k : ℕ) := Fin (k+1) → Bool
abbrev Pair (k : ℕ) := Seed k × Seed k
abbrev Nodes (m : ℕ) := 2^m-1
abbrev Aux (k m : ℕ) := Fin (Nodes m) → Pair k
abbrev Inp (k m : ℕ) := Seed k × Aux k m
abbrev Table (m : ℕ) := (Fin m → Bool) → Bool

lemma nodesS (m : ℕ) : Nodes (m+1) = 1 + Nodes m + Nodes m := by
  have hp : 0 < (2:ℕ)^m := by positivity
  simp only [Nodes, pow_succ]
  omega

lemma nodesPow (m : ℕ) : 1 + Nodes m = 2^m := by
  have hp : 0 < (2:ℕ)^m := by positivity
  unfold Nodes
  omega

def auxSplit {k m : ℕ} : Aux k (m+1) ≃ Pair k × (Aux k m × Aux k m) where
  toFun a := (auxRoot a, auxLeft a, auxRight a)
  invFun p j := if h0 : j.val = 0 then p.1 else
    if hl : j.val < 1 + Nodes m then p.2.1 ⟨j.val-1, by omega⟩
    else p.2.2 ⟨j.val-(1 + Nodes m), by
      have hj := j.isLt.trans_eq (nodesS m)
      omega⟩
  left_inv a := by
    funext j
    have hp := nodesPow m
    dsimp [auxRoot, auxLeft, auxRight]
    split
    · apply congrArg a; apply Fin.ext; change 0 = j.val; omega
    split
    · apply congrArg a; apply Fin.ext; simp; omega
    · apply congrArg a; apply Fin.ext
      change j.val - (1+Nodes m) + 2^m = j.val
      omega
  right_inv p := by
    have hp := nodesPow m
    apply Prod.ext
    · simp [auxRoot]
    apply Prod.ext
    · funext j
      simp only [auxLeft]
      rw [dif_neg (by simp), dif_pos (by omega)]
      congr 1
    · funext j
      simp only [auxRight]
      rw [dif_neg (by omega), dif_neg (by omega)]
      apply congrArg p.2.2
      apply Fin.ext
      change j.val + 2^m - (1+Nodes m) = j.val
      omega

def inputSplit {k m : ℕ} : Inp k (m+1) ≃ Seed k × (Inp k m × Inp k m) :=
  ((Equiv.refl _).prodCongr auxSplit).trans
    { toFun := fun p => (p.1, (p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2))
      invFun := fun p => (p.1, (p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def plugSplitL {D : Type} {k m : ℕ} : D × Aux k (m+1) ≃ Seed k × ((D × Aux k m) × Inp k m) :=
  ((Equiv.refl _).prodCongr auxSplit).trans
    { toFun := fun p => (p.2.1.1, (p.1, p.2.2.1), (p.2.1.2, p.2.2.2))
      invFun := fun p => (p.2.1.1, (p.1, p.2.2.1), (p.2.1.2, p.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def plugSplitR {D : Type} {k m : ℕ} : D × Aux k (m+1) ≃ Seed k × (Inp k m × (D × Aux k m)) :=
  ((Equiv.refl _).prodCongr auxSplit).trans
    { toFun := fun p => (p.2.1.2, (p.2.1.1, p.2.2.1), (p.1, p.2.2.2))
      invFun := fun p => (p.2.2.1, (p.2.1.1, p.1), (p.2.1.2, p.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    unifAvg (fun a => f (e a)) = unifAvg f := by
  unfold unifAvg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

lemma avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a,b))) := by
  classical
  unfold unifAvg
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [mul_inv_rev, mul_assoc]

lemma avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    unifAvg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [unifAvg, h]

def law {α X : Type} [Fintype α] (f : α → X) (t : X → ℚ) : ℚ :=
  unifAvg (fun a => t (f a))

def mix {A B X : Type} (L : (A → ℚ) → ℚ) (R : (B → ℚ) → ℚ) (g : A × B → X)
    (t : X → ℚ) : ℚ := L (fun a => R (fun b => t (g (a,b))))

lemma law_equiv {α β X : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → X) :
    law (fun a => f (e a)) = law f := by
  funext t
  exact avg_equiv e (fun b => t (f b))

lemma law_prod {α β A B X : Type} [Fintype α] [Fintype β] (a : α → A) (b : β → B)
    (g : A × B → X) : law (fun p : α × β => g (a p.1,b p.2)) = mix (law a) (law b) g := by
  funext t
  exact avg_prod (fun p : α × β => t (g (a p.1,b p.2)))

lemma law_fst {α β X : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → X) :
    law (fun p : α × β => f p.1) = law f := by
  funext t
  unfold law
  rw [avg_prod]
  simp only [avg_const]

lemma law_snd {α β X : Type} [Fintype α] [Fintype β] [Nonempty α] (f : β → X) :
    law (fun p : α × β => f p.2) = law f :=
  (law_equiv (Equiv.prodComm α β) (fun p : β × α => f p.1)).trans (law_fst f)

lemma law_post {α β A X : Type} [Fintype α] [Fintype β] {a : α → A} {b : β → A}
    (h : law a = law b) (f : A → X) : law (fun p => f (a p)) = law (fun p => f (b p)) := by
  funext t
  exact congrFun h (fun x => t (f x))

lemma law_split {W D α β A B X : Type} [Fintype W] [Fintype D] [Nonempty D]
    [Fintype α] [Fintype β] (e : W ≃ D × (α × β)) (l : α → A) (r : β → B) (j : A × B → X) :
    law (fun p => j (l (e p).2.1, r (e p).2.2)) = mix (law l) (law r) j :=
  (law_equiv e (fun p => j (l p.2.1, r p.2.2))).trans
    ((law_snd (α := D) (fun p : α × β => j (l p.1,r p.2))).trans (law_prod l r j))

def join {m : ℕ} (p : Table m × Table m) : Table (m+1) :=
  fun x => if x 0 = false then p.1 (fun j => x j.succ) else p.2 (fun j => x j.succ)

def tableSplit (m : ℕ) : Table (m+1) ≃ Table m × Table m where
  toFun f := (fun x => f (Fin.cons false x), fun x => f (Fin.cons true x))
  invFun := join
  left_inv f := by
    funext x
    have hx : Fin.cons (x 0) (fun j : Fin m => x j.succ) = x := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    cases h : x 0 <;> simpa [join, h] using congrArg f hx
  right_inv p := by
    apply Prod.ext <;> funext x <;> simp [join]

def table0 : Bool ≃ Table 0 where
  toFun b := fun _ => b
  invFun f := f (fun j => Fin.elim0 j)
  left_inv _ := rfl
  right_inv f := by
    funext x
    apply congrArg f
    funext j
    exact Fin.elim0 j

def seedSplit (k : ℕ) : Seed k ≃ Bool × (Fin k → Bool) where
  toFun s := (s 0, fun j => s j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      simp

variable {k : ℕ} (G : Seed k → Pair k)

lemma tree0 (m : ℕ) (p : Inp k m) : hybridFunc G m 0 p.1 p.2 = ggmFunc G m p.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    have hl := congrFun (ih ((G p.1).1, auxLeft p.2)) (fun j => x j.succ)
    have hr := congrFun (ih ((G p.1).2, auxRight p.2)) (fun j => x j.succ)
    simp only [hybridFunc, ggmFunc] at hl hr ⊢
    by_cases h : x 0 = false <;> simp [ggmTree, ggmEval, h, hl, hr]

def treeLaw (m i : ℕ) := law (fun p : Inp k m => hybridFunc G m i p.1 p.2)
def plugLaw {D : Type} [Fintype D] (m i : ℕ) (Z : D → Pair k) :=
  law (fun p : D × Aux k m => plugFunc G m i (Z p.1) p.2)

lemma treeLaw0 (m : ℕ) : treeLaw G m 0 = law (ggmFunc G m) := by
  unfold treeLaw
  simp_rw [tree0 G m]
  exact law_fst _

lemma treeLawS (m c : ℕ) : treeLaw G (m+1) (c+1) =
    mix (treeLaw G m (min c (Nodes m))) (treeLaw G m (c - Nodes m)) join := by
  let l := fun p : Inp k m => hybridFunc G m (min c (Nodes m)) p.1 p.2
  let r := fun p : Inp k m => hybridFunc G m (c-Nodes m) p.1 p.2
  change _ = mix (law l) (law r) join
  rw [← law_split inputSplit l r join]
  unfold treeLaw
  congr 1
  funext p x
  change hybridFunc G (m+1) (c+1) p.1 p.2 x =
    join (l ((auxRoot p.2).1, auxLeft p.2), r ((auxRoot p.2).2, auxRight p.2)) x
  by_cases h : x 0 = false <;> simp [hybridFunc, ggmTree, join, l, r, h]

lemma fullLaw (m : ℕ) : treeLaw G m (Nodes m) = law (id : Table m → Table m) := by
  induction m with
  | zero =>
    change treeLaw G 0 0 = _
    rw [treeLaw0]
    exact (law_equiv (seedSplit k) (fun p => table0 p.1)).trans
      ((law_fst table0.toFun).trans (law_equiv table0 id))
  | succ m ih =>
    have hN : Nodes (m+1) = (Nodes m + Nodes m)+1 := by rw [nodesS]; omega
    rw [hN, treeLawS, min_eq_right (by omega), Nat.add_sub_cancel, ih]
    exact (law_prod (id : Table m → Table m) (id : Table m → Table m) join).symm.trans
      (law_equiv (tableSplit m).symm id)

lemma plugLaw0 {D : Type} [Fintype D] (m : ℕ) (Z : D → Pair k) :
    plugLaw G (m+1) 0 Z = law (fun p : D => join (ggmFunc G m (Z p).1, ggmFunc G m (Z p).2)) := by
  unfold plugLaw
  rw [← law_fst (β := Aux k (m+1)) (f := fun p : D => join (ggmFunc G m (Z p).1, ggmFunc G m (Z p).2))]
  congr 1
  funext p x
  by_cases h : x 0 = false <;> simp [plugFunc, ggmPlug, join, ggmFunc, h]

lemma plugLawL {D : Type} [Fintype D] (m c : ℕ) (Z : D → Pair k) (hc : c < Nodes m) :
    plugLaw G (m+1) (c+1) Z = mix (plugLaw G m c Z) (treeLaw G m 0) join := by
  let l := fun p : D × Aux k m => plugFunc G m c (Z p.1) p.2
  let r := fun p : Inp k m => hybridFunc G m 0 p.1 p.2
  change _ = mix (law l) (law r) join
  rw [← law_split plugSplitL l r join]
  unfold plugLaw
  congr 1
  funext p x
  change plugFunc G (m+1) (c+1) (Z p.1) p.2 x =
    join (l (p.1, auxLeft p.2), r ((auxRoot p.2).2, auxRight p.2)) x
  by_cases h : x 0 = false <;> simp [tree0, plugFunc, ggmPlug, join, l, r, h, hc, ggmFunc]

lemma plugLawR {D : Type} [Fintype D] (m c : ℕ) (Z : D → Pair k) (hc : Nodes m ≤ c) :
    plugLaw G (m+1) (c+1) Z = mix (treeLaw G m (Nodes m)) (plugLaw G m (c-Nodes m) Z) join := by
  let l := fun p : Inp k m => hybridFunc G m (Nodes m) p.1 p.2
  let r := fun p : D × Aux k m => plugFunc G m (c-Nodes m) (Z p.1) p.2
  change _ = mix (law l) (law r) join
  rw [← law_split plugSplitR l r join]
  unfold plugLaw
  congr 1
  funext p x
  change plugFunc G (m+1) (c+1) (Z p.1) p.2 x =
    join (l ((auxRoot p.2).1, auxLeft p.2), r (p.1, auxRight p.2)) x
  by_cases h : x 0 = false <;> simp [hybridFunc, plugFunc, ggmPlug, join, l, r, h, Nat.not_lt.mpr hc]

lemma hybrid_law {D : Type} [Fintype D] (Z : D → Pair k) (e : ℕ) (he : e ≤ 1)
    (hZ : law Z = if e = 0 then law G else law (id : Pair k → Pair k))
    (m i : ℕ) (hi : i < Nodes m) : plugLaw G m i Z = treeLaw G m (i+e) := by
  induction m generalizing i with
  | zero => simp [Nodes] at hi
  | succ m ih =>
    have hb := hi.trans_eq (nodesS m)
    cases i with
    | zero =>
      rw [plugLaw0, Nat.zero_add]
      let f := fun z : Pair k => join (ggmFunc G m z.1, ggmFunc G m z.2)
      by_cases h : e = 0
      · subst e
        rw [treeLaw0]
        refine (law_post hZ f).trans ?_
        congr 1
        funext s x
        by_cases hx : x 0 = false <;> simp [f, ggmFunc, ggmEval, join, hx]
      · have h1 : e = 1 := by omega
        subst e
        simp at hZ
        rw [treeLawS G m 0]
        simp only [Nat.zero_min, Nat.zero_sub, treeLaw0]
        exact (law_post hZ f).trans (law_prod (ggmFunc G m) (ggmFunc G m) join)
    | succ c =>
      rw [show c+1+e = c+e+1 by omega, treeLawS]
      by_cases hc : c < Nodes m
      · rw [plugLawL G m c Z hc, ih c hc, min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega)]
      · have hh : c-Nodes m < Nodes m := by omega
        rw [plugLawR G m c Z (by omega), ih _ hh, min_eq_right (by omega)]
        rw [show c+e-Nodes m = c-Nodes m+e by omega]

lemma plug_avg {D : Type} [Fintype D] (Z : D → Pair k) (m i : ℕ) (t : Table m → ℚ) :
    plugLaw G m i Z t = unifAvg (fun ω : Aux k m => law (fun z => plugFunc G m i (Z z) ω) t) := by
  unfold plugLaw law
  exact (avg_equiv (Equiv.prodComm (Aux k m) D)
    (fun p => t (plugFunc G m i (Z p.1) p.2))).symm.trans (avg_prod _)

lemma max_sample {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a, _, h⟩ := Finset.exists_max_image (Finset.univ : Finset α) f Finset.univ_nonempty
  exact ⟨a, fun b => h b (Finset.mem_univ b)⟩

lemma telescope_bound (F : ℕ → ℚ) (M : ℚ) (n : ℕ)
    (h : ∀ i < n, |F (i+1) - F i| ≤ M) : |F n - F 0| ≤ (n : ℚ) * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    rw [show F (n+1)-F 0 = (F (n+1)-F n)+(F n-F 0) by ring]
    refine (abs_add_le ..).trans ?_
    push_cast
    linarith

lemma avg_sub {α : Type} [Fintype α] (f g : α → ℚ) :
    unifAvg (fun a => f a - g a) = unifAvg f - unifAvg g := by
  simp only [unifAvg, Finset.sum_sub_distrib, sub_div]

lemma avg_mono {α : Type} [Fintype α] (f g : α → ℚ) (h : ∀ a, f a ≤ g a) : unifAvg f ≤ unifAvg g := by
  unfold unifAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_151848.main := by
  intro k m hm G C
  let t : Table m → ℚ := fun f => if C f = true then 1 else 0
  let H := fun i => treeLaw G m i t
  let A := fun (i : ℕ) (ω : Aux k m) => boolProb (fun s => C (plugFunc G m i (G s) ω))
  let B := fun (i : ℕ) (ω : Aux k m) => boolProb (fun z => C (plugFunc G m i z ω))
  have h0 : H 0 = boolProb (fun s => C (ggmFunc G m s)) := congrFun (treeLaw0 G m) t
  have hN : H (Nodes m) = boolProb C := congrFun (fullLaw G m) t
  have hs : ∀ i < Nodes m, unifAvg (A i) = H i ∧ unifAvg (B i) = H (i+1) := by
    intro i hi
    constructor
    · have h := congrFun (hybrid_law G G 0 (by omega) rfl m i hi) t
      rw [plug_avg] at h
      exact h
    · have h := congrFun (hybrid_law G (id : Pair k → Pair k) 1 (by omega) rfl m i hi) t
      rw [plug_avg] at h
      exact h
  have hp : 0 < Nodes m := by
    cases m with
    | zero => omega
    | succ m => rw [nodesS]; omega
  haveI : Nonempty (Fin (Nodes m)) := ⟨⟨0,hp⟩⟩
  let gap := fun p : Fin (Nodes m) × Aux k m => |B p.1 p.2 - A p.1 p.2|
  obtain ⟨p,hpmax⟩ := max_sample gap
  let M := gap p
  have ht := telescope_bound H M (Nodes m) (by
    intro i hi
    have hd : H (i+1) - H i = unifAvg (fun a => B i a - A i a) := by
      rw [avg_sub, (hs i hi).1, (hs i hi).2]
    rw [hd, abs_le]
    have hspec (a : Aux k m) : -M ≤ B i a - A i a ∧ B i a - A i a ≤ M :=
      abs_le.mp (hpmax (⟨i,hi⟩,a))
    constructor
    · simpa only [avg_const] using avg_mono (fun _ : Aux k m => -M) _ (fun a => (hspec a).1)
    · simpa only [avg_const] using avg_mono _ (fun _ : Aux k m => M) (fun a => (hspec a).2))
  rw [h0,hN] at ht
  have hpos : 0 < (Nodes m : ℚ) := by exact_mod_cast hp
  have hw : |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / (Nodes m : ℚ) ≤ M :=
    (div_le_iff₀ hpos).2 (by simpa only [mul_comm] using ht)
  refine ⟨h0,hN,hs,⟨p.1,p.2,hw⟩,?_⟩
  intro δ hfalse hδ
  have hz : boolProb (fun s => C (ggmFunc G m s)) = 0 := by
    simp [boolProb, hfalse, avg_const]
  refine ⟨p.1,p.2, ?_⟩
  rw [hz, sub_zero] at hw
  exact (div_le_div_of_nonneg_right (hδ.trans (le_abs_self _)) hpos.le).trans hw
