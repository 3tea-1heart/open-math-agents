import OMAStatements.S_mo_321267
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Problem: Open Problems in Random Graphs
-- Upstream: formal-conjectures statements/mo-321267.lean:0 (declaration OMA.S_mo_321267.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/321267 (Henry Zagreb, CC BY-SA)
-- Bukh's problem via J. O'Rourke; complementary colorings as in the
-- product argument in Shinkar, arXiv:1612.04319, Observation 3.2 at p = 1/2.
-- Here the tangent inequality deals with different probabilities. See also
-- Berkowitz et al., arXiv:1811.02018, esp. Section 3 and Conjecture 2.
-- Crux for the second project: each optimal class has a vertex seeing
-- every other class. With no spare edge, these vertices form a clique.
-- With a spare edge, just seeing one edge pays for the entire comparison
-- in an explicit uniform range of the sampling probability.

open Finset OMA.S_mo_321267

namespace OMA.P_mo_321267

open Classical

variable {V : Type} {E S : Finset (Sym2 V)}

lemma sub (h : SimpleEdges E) (i : S ⊆ E) : SimpleEdges S :=
  fun x hx => h x (i hx)

lemma nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (E S : Finset (Sym2 V)) :
    0 ≤ mass E p S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _)

lemma total (E : Finset (Sym2 V)) (p : ℝ) : ∑ S ∈ E.powerset, mass E p S = 1 := by
  simp [mass, sum_pow_mul_eq_add_pow]

lemma upper {A : Type} [Fintype A] {c : V → A} (h : Proper E c) : chi E ≤ Fintype.card A :=
  Nat.sInf_le ⟨Fintype.equivFin A ∘ c, fun x y he eq =>
    h x y he ((Fintype.equivFin A).injective eq)⟩

lemma complement (E : Finset (Sym2 V)) (p : ℝ) :
    mean E (1-p) = ∑ S ∈ E.powerset, mass E p S * (chi (E \ S) : ℝ) := by
  refine sum_nbij' (E \ ·) (E \ ·) (by simp) (by simp) (by simp +contextual)
    (by simp +contextual) fun S hS => ?_
  have t := mem_powerset.mp hS
  simp only [mass, card_sdiff_of_subset t, Finset.sdiff_sdiff_eq_self t,
    Nat.sub_sub_self (card_le_card t), sub_sub_cancel, mul_comm (p ^ _)]

variable [Fintype V]

lemma opt (h : SimpleEdges E) : ∃ c : V → Fin (chi E), Proper E c :=
  Nat.sInf_mem (s := {n | ∃ d : V → Fin n, Proper E d})
    ⟨_, Fintype.equivFin V, fun x _ he eq => h x ((Fintype.equivFin V).injective eq ▸ he)⟩

lemma centers {c : V → Fin (chi E)} (hc : Proper E c) (i : Fin (chi E)) :
    ∃ x, c x = i ∧ ∀ j, i ≠ j → ∃ y, s(x,y) ∈ E ∧ c y = j := by
  by_contra! hn
  choose g hg hg' using hn
  have hp : Proper E fun x => if h : c x = i then (⟨g x h, (hg x h).symm⟩ : {j // j ≠ i})
      else ⟨c x, h⟩ := by
    intro x y he
    have ne := hc x y he
    rw [Ne, Subtype.ext_iff]
    dsimp only
    split_ifs with hx hy hy
    exacts [(ne (hx.trans hy.symm)).elim, (hg' x hx y he).symm, hg' y hy x (Sym2.eq_swap ▸ he), ne]
  simpa using (upper hp).trans_lt (Fintype.card_subtype_lt (x := i) (by simp))

lemma inK {k : ℕ} {x y : Fin k} : s(x,y) ∈ clique k ↔ x ≠ y := by
  simp [clique]

lemma tight (h : SimpleEdges E) (ht : E.card ≤ (clique (chi E)).card)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : mean (clique (chi E)) p ≤ mean E p := by
  obtain ⟨c,hc⟩ := opt h
  choose g cg seen using centers hc
  have gi := Function.LeftInverse.injective cg
  have mi := Sym2.map.injective gi
  have hi : Set.InjOn (Sym2.map c) E := by
    refine card_image_iff.mp (card_image_le.antisymm
      (ht.trans (card_le_card (Sym2.ind fun i j he => ?_))))
    obtain ⟨y, he', hy⟩ := seen i j (inK.mp he)
    exact mem_image.mpr ⟨_, he', by simp [cg,hy]⟩
  have hE : (clique (chi E)).image (Sym2.map g) = E := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (Sym2.ind fun i j he => ?_))
      (by rwa [card_image_of_injective _ mi])
    have ne := inK.mp he
    obtain ⟨y, hy, cy⟩ := seen i j ne
    obtain ⟨z, hz, cz⟩ := seen j i ne.symm
    obtain ⟨h, -⟩ | ⟨-, h⟩ := Sym2.eq_iff.mp (hi hy hz (by simp [cg,cy,cz,Sym2.eq_swap]))
    exacts [(ne (gi h)).elim, show s(g i,g j) ∈ E from h ▸ hy]
  unfold mean
  conv_rhs => rw [← hE, powerset_image, sum_image (image_injective mi).injOn]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨d,hd⟩ := opt (sub h ((image_subset_image (mem_powerset.mp hS)).trans hE.le))
  simp only [mass, card_image_of_injective _ mi]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((upper (c := d ∘ g) fun i j he =>
    hd _ _ (mem_image_of_mem _ he)).trans_eq (Fintype.card_fin _))) (nonneg hp hq _ _)

variable [Nonempty V]

lemma positive (h : SimpleEdges E) : 1 ≤ chi E :=
  let ⟨c,_⟩ := opt h
  (c ‹Nonempty V›.some).pos

lemma sandwich (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    2 - (1-p)^E.card ≤ mean E p ∧ mean E p ≤ 1 + E.card * p := by
  induction E using Finset.induction_on with
  | empty =>
    have he : chi (∅ : Finset (Sym2 V)) = 1 := le_antisymm
      (upper (c := fun _ => ()) (by simp [Proper])) (positive h)
    norm_num [mean,mass,he]
  | @insert e E he ih =>
    obtain ⟨hl,hu⟩ := ih (sub h (subset_insert _ _))
    induction e using Sym2.inductionOn with
    | _ x y =>
      have est : ∀ S ∈ E.powerset, 2 ≤ (chi (insert s(x,y) S) : ℝ) ∧
          (chi (insert s(x,y) S) : ℝ) ≤ chi S + 1 := by
        intro S hS
        have hh := sub h (insert_subset_insert _ (mem_powerset.mp hS))
        obtain ⟨d,hd⟩ := opt hh
        obtain ⟨c,hc⟩ := opt (sub hh (subset_insert _ _))
        have hf : Proper (insert s(x,y) S) fun v => if v = x then none else some (c v) := by
          intro i j he eq
          dsimp only at eq
          split_ifs at eq with a b b
          · exact hh i (by rwa [b.trans a.symm] at he)
          exact hc i j ((mem_insert.mp he).resolve_left (by simp [a,b])) (Option.some.inj eq)
        exact_mod_cast And.intro (Fin.nontrivial_iff_two_le.mp ⟨_,_,hd x y (mem_insert_self _ _)⟩)
          (show chi (insert s(x,y) S) ≤ chi S + 1 by simpa using upper hf)
      let F := ∑ S ∈ E.powerset, mass E p S * (chi (insert s(x,y) S) : ℝ)
      have lo : 2 ≤ F := by
        simpa [← sum_mul,total] using sum_le_sum fun S hS =>
          mul_le_mul_of_nonneg_left (est S hS).1 (nonneg hp hq E S)
      have hi : F ≤ mean E p + 1 := by
        simpa [mul_add,sum_add_distrib,total,mean] using sum_le_sum fun S hS =>
          mul_le_mul_of_nonneg_left (est S hS).2 (nonneg hp hq E S)
      have step : mean (insert s(x,y) E) p = (1-p) * mean E p + p * F := by
        simp only [mean,F,sum_powerset_insert he,mul_sum]
        congr 1 <;> refine sum_congr rfl fun S hS => ?_
        all_goals
          have t := mem_powerset.mp hS
          simp [mass,he,notMem_mono t he,Nat.sub_add_comm (card_le_card t),pow_succ]
          ring
      rw [step,card_insert_of_notMem he,Nat.cast_succ,pow_succ]
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq),
          mul_le_mul_of_nonneg_left lo hp]
      · nlinarith only [hu,mul_le_mul_of_nonneg_left hi hp]

lemma paired (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    (chi E : ℝ) ≤ mean E p * mean E (1-p) := by
  let k := (chi E : ℝ)
  let a := mean E p
  have ha : 0 < a := by
    linarith only [(sandwich h hp hq).1,
      pow_le_one₀ (n := E.card) (sub_nonneg.mpr hq) (sub_le_self 1 hp)]
  have : ∑ S ∈ E.powerset, mass E p S * (2 * a * k) ≤
      ∑ S ∈ E.powerset, (a^2 * (mass E p S * chi (E \ S)) + k * (mass E p S * chi S)) := by
    refine sum_le_sum fun S hS => ?_
    have hs := mem_powerset.mp hS
    obtain ⟨c,hc⟩ := opt (sub h hs)
    obtain ⟨d,hd⟩ := opt (sub h (sdiff_subset (s := E) (t := S)))
    have ht : Proper E fun x => (c x, d x) := fun x y he eq => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj eq
      by_cases hz : s(x,y) ∈ S
      exacts [hc _ _ hz e1, hd _ _ (mem_sdiff.mpr ⟨he,hz⟩) e2]
    have hh : k ≤ (chi S : ℝ) * chi (E \ S) := by
      unfold k
      exact_mod_cast (by simpa using upper ht : chi E ≤ chi S * chi (E \ S))
    have t : 2 * a * k ≤ a^2 * chi (E \ S) + k * chi S := by
      have hk : 0 ≤ k := Nat.cast_nonneg _
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (positive (sub h hs)))
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a),
        mul_nonneg hk (sq_nonneg ((chi S : ℝ) - a))]
    linarith only [mul_le_mul_of_nonneg_left t (nonneg hp hq E S)]
  rw [← sum_mul, total, sum_add_distrib, ← mul_sum, ← mul_sum, ← complement] at this
  change 1 * (2 * a * k) ≤ a^2 * mean E (1-p) + k * a at this
  exact le_of_mul_le_mul_left (show a * k ≤ a * (a * mean E (1-p)) by linarith only [this]) ha

lemma quadratic {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (m : ℕ) :
    (1-p)^(m+1) ≤ 1 - (m+1) * p + m * (m+1) * p^2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have hn : (0 : ℝ) ≤ m * (m+1) * p^3 := by positivity
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq), hn]

lemma sparse (h : SimpleEdges E) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (ht : ((clique (chi E)).card : ℝ) * ((clique (chi E)).card + 1) * p ≤ 2) :
    mean (clique (chi E)) p ≤ mean E p := by
  rcases le_or_gt E.card (clique (chi E)).card with hle|hlt
  · exact tight h hle hp hq
  have : Nonempty (Fin (chi E)) := ⟨⟨0,positive h⟩⟩
  linarith only [(sandwich (E := clique (chi E)) (fun _ h => inK.mp h rfl) hp hq).2,
    (sandwich h hp hq).1, quadratic hp hq (clique (chi E)).card, mul_le_mul_of_nonneg_right ht hp,
    pow_le_pow_of_le_one (sub_nonneg.mpr hq) (sub_le_self 1 hp) (Nat.add_one_le_iff.mpr hlt)]

end OMA.P_mo_321267

open OMA.P_mo_321267

theorem OMA.solution : type_of% @OMA.S_mo_321267.main := by
  intro V inst ne E h p hp hq
  exact ⟨paired h hp hq, sparse h hp hq⟩
