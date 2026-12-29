import OMAReductions.R_matching_pennies_pairwise_shared_dice_R1

/-!
# An antichain formulation of the free-wire step

Credit: @Magicalliuning (Liuning Peng), developed with OpenAI Codex.
This uses the reduction and several of its lemmas by @MonMothma1ABY.
Source: https://github.com/lefttosolve2/open-math-agents/pull/381658

A generator is a minimal binary configuration giving unanimity on Heads,
after fixing deterministic inputs. On each star a local Heads response
extends to global Heads by setting all other inputs to 1. Indeed each
other player then has at most one incident live bit equal to 0, and no
bit is necessary for Heads. Tails has the dual property. Consequently
a single antichain determines both unanimity probabilities exactly.

The two open hypotheses ask for a smaller generating family meeting
one polynomial inequality. The first concerns a degree-three star and the
second concerns networks with minimum degree at least four.
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R1_H3_R1
open OMA.S_matching_pennies_pairwise_shared_dice
open OMA.R_matching_pennies_pairwise_shared_dice_R1
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

lemma extend_row (f : Fin n → (Die n → Fin 2) → ℝ)
    (hl : ∀ i x y, (∀ e : Die n, i ∈ e.val → x e=y e) → f i x=f i y)
    (hm : ∀ i, Monotone (f i))
    (hf : ∀ e : Die n, ∃ z, z e=0 ∧ ∀ i, f i z=1)
    (hu : ∀ i z, f i z=0 ∨ f i z=1)
    (i : Fin n) (x : Die n → Fin 2) (hi : f i x=1) :
    ∃ z, (∀ j, f j z=1) ∧ ∀ e : Die n, i∈e.val → z e=x e := by
  let z : Die n → Fin 2 := fun e => if i∈e.val then x e else 1
  have he (e : Die n) (h : i∈e.val) : z e=x e := if_pos h
  refine ⟨z,?_,he⟩
  intro j
  by_cases hj : i=j
  · subst j;exact (hl i z x he).trans hi
  let d : Die n := ⟨{i,j},by simp [hj]⟩
  obtain ⟨u,hd,h⟩ := hf d
  have hx : f j u=f j (u ⊓ z) := by
    apply hl
    intro e hje
    change u e=u e ⊓ z e
    symm
    apply inf_eq_left.mpr
    by_cases hie : i∈e.val
    · have ed : e=d := Subtype.ext (DicePaths.pair_from_two e.property hj hie hje)
      rw [ed,hd]
      exact Fin.zero_le _
    rw [show z e=1 from if_neg hie]
    omega
  have h1 := hm j (show u ⊓ z ≤ z from inf_le_right)
  rw [←hx,h] at h1
  exact (hu j z).resolve_left fun he => by linarith

lemma antichain (f : Fin n → (Die n → Fin 2) → ℝ)
    (hl : ∀ i x y, (∀ e : Die n, i ∈ e.val → x e=y e) → f i x=f i y)
    (hm : ∀ i, Monotone (f i))
    (hf : ∀ e : Die n, ∃ z, z e=0 ∧ ∀ i, f i z=1)
    (hu : ∀ i z, f i z=0 ∨ f i z=1) :
    ∃ F : Finset (Die n → Fin 2), (∀ x∈F, ∀ y∈F, x≤y → x=y) ∧
      (∀ x∈F, ∀ i, f i x=1) ∧
      (∀ z, (∀ i, f i z=1) → ∃ x∈F, x≤z) ∧
      ∀ i z, f i z=1 ↔ ∃ x∈F, ∀ e : Die n, i∈e.val → x e≤z e := by
  let A (z : Die n → Fin 2) := ∀ i, f i z=1
  let F := univ.filter (fun z => Minimal A z)
  have mm {x} : x∈F ↔ Minimal A x := by simp [F]
  have choose (z) (hz : A z) : ∃ x∈F, x≤z := by
    let S := univ.filter fun u => A u ∧ u≤z
    obtain ⟨x,hx,hmin⟩ := Finset.exists_minimal
      (show S.Nonempty from ⟨z,mem_filter.mpr ⟨mem_univ _,hz,le_rfl⟩⟩)
    obtain ⟨ha,hz'⟩ := (mem_filter.mp hx).2
    exact ⟨x,mm.mpr ⟨ha,fun y hy h => hmin (mem_filter.mpr ⟨mem_univ _,hy,h.trans hz'⟩) h⟩,hz'⟩
  refine ⟨F,fun x hx y hy hxy => le_antisymm hxy ((mm.mp hy).2 (mm.mp hx).1 hxy),
    fun _ hx => (mm.mp hx).1,choose,?_⟩
  intro i z
  constructor
  · intro hi
    obtain ⟨u,ha,he⟩ := extend_row f hl hm hf hu i z hi
    obtain ⟨x,hx,hxz⟩ := choose u ha
    exact ⟨x,hx,fun e h => (hxz e).trans_eq (he e h)⟩
  rintro ⟨x,hx,he⟩
  have hs : f i x=f i (x ⊓ z) := hl _ _ _ fun e hi => (inf_eq_left.mpr (he e hi)).symm
  have h1 := hm i (show x ⊓ z ≤ z from inf_le_right)
  rw [←hs,(mm.mp hx).1 i] at h1
  exact (hu i z).resolve_left fun h => by linarith


lemma discipline (p : Die n → ℝ) (f : Fin n → (Die n → Fin 2) → ℝ)
    (F : Finset (Die n → Fin 2))
    (hstar : ∀ i x y, (∀ e : Die n, p e ∈ Set.Ioo (0:ℝ) 1 → i ∈ e.val → x e=y e) → f i x=f i y)
    (hm : ∀ i, Monotone (f i))
    (hf : ∀ e : Die n, ∃ z, z e=0 ∧ ∀ i, f i z=1)
    (ht : ∀ e : Die n, ∃ z, z e=1 ∧ ∀ i, f i z=0)
    (hu : ∀ i z, f i z=0 ∨ f i z=1)
    (hmin : ∀ x∈F, ∀ y∈F, x≤y → x=y)
    (hw : ∀ x∈F, ∀ i, f i x=1)
    (hc : ∀ z, (∀ i, f i z=1) → ∃ x∈F, x≤z) :
    (∀ x∈F, ∀ e, x e=1 → p e∈Set.Ioo (0:ℝ) 1) ∧
    (∀ x∈F, ∀ (i : Fin n) (d : Die n), ∃ e : Die n, i∈e.val ∧ e≠d ∧ x e=1) ∧
    (∀ z : Die n → Fin 2,
      (∀ i : Fin n, ∃ d : Die n, ∀ e : Die n, i∈e.val → e≠d → z e=1) →
        ∃ a∈F, a≤z) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx e he
    by_contra hn
    let y := Function.update x e 0
    have hy : ∀ i, f i y=1 := by
      intro i
      refine (hstar i y x ?_).trans (hw x hx i)
      intro d hd _
      exact Function.update_of_ne (show d≠e from fun h => hn (h ▸ hd)) _ _
    obtain ⟨a,ha,haz⟩ := hc y hy
    have hyx : y≤x := by
      intro d
      by_cases h : d=e
      · subst d;simp [y,he]
      simp [y,h]
    have heq := hmin a ha x hx (haz.trans hyx)
    have h0 := haz e
    rw [heq,he,show y e=0 from Function.update_self _ _ _] at h0
    exact (by decide : ¬(1:Fin 2)≤0) h0
  · intro x hx i d
    obtain ⟨z,hz,h0⟩ := ht d
    by_contra! hn
    have he : f i x=f i (x ⊓ z) := by
      apply hstar
      intro e _ hi
      symm
      apply inf_eq_left.mpr
      by_cases hd : e=d
      · subst e;rw [hz];omega
      have := hn e hi hd
      omega
    have hh := hm i (show x ⊓ z ≤ z from inf_le_right)
    rw [←he,hw x hx i,h0] at hh
    norm_num at hh
  intro z hz
  apply hc
  intro i
  obtain ⟨d,hd⟩ := hz i
  obtain ⟨x,hx,hx'⟩ := hf d
  have he : f i x=f i (x ⊓ z) := by
    apply hstar
    intro e _ hi
    symm
    apply inf_eq_left.mpr
    by_cases h : e=d
    · subst e;rw [hx];exact Fin.zero_le _
    rw [hd e hi h];omega
  have hh := hm i (show x ⊓ z ≤ z from inf_le_right)
  rw [←he,hx'] at hh
  exact (hu i z).resolve_left fun h => by linarith

lemma canonical (F : Finset (Die n → Fin 2)) :
    let f := fun (i : Fin n) (z : Die n → Fin 2) =>
      if ∃ x∈F, ∀ e : Die n, i∈e.val → x e≤z e then (1:ℝ) else 0
    (∀ i x y, (∀ e : Die n, i∈e.val → x e=y e) → f i x=f i y) ∧
    (∀ i z, f i z=0 ∨ f i z=1) ∧ ∀ i, Monotone (f i) := by
  intro f
  have step (i : Fin n) (x y : Die n → Fin 2)
      (h : ∀ e : Die n, i∈e.val → x e≤y e) : f i x≤f i y := by
    unfold f
    split
    · next hx =>
      obtain ⟨a,ha,he⟩ := hx
      rw [if_pos (show ∃ a∈F, ∀ e : Die n, i∈e.val → a e≤y e from
        ⟨a,ha,fun e hi => (he _ hi).trans (h _ hi)⟩)]
    split <;> norm_num
  exact ⟨fun i x y h => le_antisymm (step i x y fun e hi => (h e hi).le)
    (step i y x fun e hi => (h e hi).ge),fun i z => by unfold f;split <;> simp,
    fun i x y h => step i x y fun e _ => h e⟩

lemma balance_split {P Q U V : ℝ} (hp : 0<P) (hq : 0<Q) (hu : 0<U) (hv : 0<V)
    (he : P*V+Q*U≤U*V) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, P≤U*r ∧ Q≤V*(1-r) := by
  have h1 : P<U := lt_of_mul_lt_mul_right (by linarith only [he,mul_pos hq hu] : P*V<U*V) hv.le
  refine ⟨P/U,⟨(div_pos hp hu).le,(div_le_one hu).mpr h1.le⟩,by rw [mul_div_cancel₀ _ hu.ne'],?_⟩
  apply le_of_mul_le_mul_right _ hu
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hu.ne']
  linarith only [he]

def H1 : Prop :=
  let gate := fun {r : ℕ} (F : Finset (Die r → Fin 2)) (i : Fin r) (z : Die r → Fin 2) =>
    if ∃ x∈F, ∀ e : Die r, i∈e.val → x e≤z e then (1:ℝ) else 0
  let mass := fun {E : Type} [Fintype E] (p : E → ℝ) (u : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ e, if z e=0 then 1-p e else p e) * u z
  let pay := fun {r : ℕ} (p : Die r → ℝ) (F : Finset (Die r → Fin 2)) (b : Bool) =>
    mass p fun z => ∏ i, if b then gate F i z else 1-gate F i z
  ∀ (m : ℕ),
    let r := 2*m+3
    ∀ (p : Die (r+2) → ℝ) (F : Finset (Die (r+2) → Fin 2)),
    let star := fun i : Fin (r+2) => (univ.filter (fun e : Die (r+2) =>
      p e ∈ Set.Ioo (0:ℝ) 1)).filter fun e => i∈e.val
    let P := pay p F true
    let Q := pay p F false
    p ∈ Set.Icc 0 1 → 0<P → 0<Q → 8*(278/1000)^2 ≤ 2^(r+2)*P*Q →
    (∀ i, 3≤(star i).card) → (∃ i, (star i).card=3) →
    (∀ x∈F, ∀ y∈F, x≤y → x=y) →
    (∀ x∈F, ∀ e, x e=1 → p e∈Set.Ioo (0:ℝ) 1) →
    (∀ x∈F, ∀ (i : Fin (r+2)) (d : Die (r+2)), ∃ e : Die (r+2), i∈e.val ∧ e≠d ∧ x e=1) →
    (∀ z : Die (r+2) → Fin 2,
      (∀ i : Fin (r+2), ∃ d : Die (r+2), ∀ e : Die (r+2), i∈e.val → e≠d → z e=1) →
      ∃ a∈F, a≤z) →
    (∀ z, (∀ i, gate F i z=1) → ∃ x∈F, x≤z) →
    (∀ (p' : Die (r+2) → ℝ) (F' : Finset (Die (r+2) → Fin 2)), p'∈Set.Icc 0 1 →
      P≤pay p' F' true → Q≤pay p' F' false → P=pay p' F' true ∧ Q=pay p' F' false) →
    ∃ (q : Die r → ℝ) (G : Finset (Die r → Fin 2)),
      let U := pay q G true
      let V := pay q G false
      q∈Set.Icc 0 1 ∧ 0<U ∧ 0<V ∧ P*V+Q*U≤U*V

def H2 : Prop :=
  let gate := fun {r : ℕ} (F : Finset (Die r → Fin 2)) (i : Fin r) (z : Die r → Fin 2) =>
    if ∃ x∈F, ∀ e : Die r, i∈e.val → x e≤z e then (1:ℝ) else 0
  let mass := fun {E : Type} [Fintype E] (p : E → ℝ) (u : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ e, if z e=0 then 1-p e else p e) * u z
  let pay := fun {r : ℕ} (p : Die r → ℝ) (F : Finset (Die r → Fin 2)) (b : Bool) =>
    mass p fun z => ∏ i, if b then gate F i z else 1-gate F i z
  ∀ (m : ℕ),
    let r := 2*m+3
    ∀ (p : Die (r+2) → ℝ) (F : Finset (Die (r+2) → Fin 2)),
    let star := fun i : Fin (r+2) => (univ.filter (fun e : Die (r+2) =>
      p e ∈ Set.Ioo (0:ℝ) 1)).filter fun e => i∈e.val
    let P := pay p F true
    let Q := pay p F false
    p ∈ Set.Icc 0 1 → 0<P → 0<Q → 8*(278/1000)^2 ≤ 2^(r+2)*P*Q →
    (∀ i, 4≤(star i).card) →
    (∀ x∈F, ∀ y∈F, x≤y → x=y) →
    (∀ x∈F, ∀ e, x e=1 → p e∈Set.Ioo (0:ℝ) 1) →
    (∀ x∈F, ∀ (i : Fin (r+2)) (d : Die (r+2)), ∃ e : Die (r+2), i∈e.val ∧ e≠d ∧ x e=1) →
    (∀ z : Die (r+2) → Fin 2,
      (∀ i : Fin (r+2), ∃ d : Die (r+2), ∀ e : Die (r+2), i∈e.val → e≠d → z e=1) →
      ∃ a∈F, a≤z) →
    (∀ z, (∀ i, gate F i z=1) → ∃ x∈F, x≤z) →
    (∀ (p' : Die (r+2) → ℝ) (F' : Finset (Die (r+2) → Fin 2)), p'∈Set.Icc 0 1 →
      P≤pay p' F' true → Q≤pay p' F' false → P=pay p' F' true ∧ Q=pay p' F' false) →
    ∃ (q : Die r → ℝ) (G : Finset (Die r → Fin 2)),
      let U := pay q G true
      let V := pay q G false
      q∈Set.Icc 0 1 ∧ 0<U ∧ 0<V ∧ P*V+Q*U≤U*V

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_matching_pennies_pairwise_shared_dice_R1.H3 := by
  intro h1 h2 m p g mx _ hP hQ hscore _ hdeg _ _ _ _ _ _ hfree
  let r := 2*m+3
  let E := Die (r+2)
  let I := Fin (r+2)
  let pin := fun (x : E → Fin 2) (e : E) =>
    @ite (Fin 2) (p e∈Set.Ioo (0:ℝ) 1) (Classical.propDecidable _) (x e) (if p e=0 then 0 else 1)
  let f := fun (i : I) (x : E → Fin 2) => g i (pin x)
  let star := fun i : I => (univ.filter (fun e : E => p e ∈ Set.Ioo (0:ℝ) 1)).filter
    (fun e => i∈e.val)
  have hd : ∀ i, 3≤(star i).card := by
    intro i
    have h := hdeg i
    exact h.trans_eq (congrArg Finset.card (by
      apply Finset.ext; intro e
      constructor <;> intro he <;> exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp he).1).2⟩,(mem_filter.mp he).2⟩))
  have hp := mx.2.1.1.1
  have hv := DiceClamp.valid mx.1 p
  have hc : ∀ i : I, ∀ x y : E → Fin 2,
      (∀ e : E, p e∈Set.Ioo (0:ℝ) 1 → i∈e.val → x e=y e) → f i x=f i y := by
    intro i x y h
    exact DiceClamp.on_star (p:=p) mx.1 i x y (fun e he =>
      h e (mem_filter.mp (mem_filter.mp he).1).2 (mem_filter.mp he).2)
  have active (e : E) (he : p e∈Set.Ioo (0:ℝ) 1) :
      (∃ z : E → Fin 2, z e=0 ∧ ∀ i, f i z=1) ∧ (∃ z : E → Fin 2, z e=1 ∧ ∀ i, f i z=0) := by
    obtain ⟨ha,hb⟩ := hfree e he
    rw [←DiceClamp.head_face hp g e he] at ha
    rw [←DiceClamp.tail_face hp g e he] at hb
    obtain ⟨x,hx,_,hx'⟩ := DiceDegree.atom_face p (fun v => ∏ i, f i v) e 0 ha
    obtain ⟨y,hy,_,hy'⟩ := DiceDegree.atom_face p (fun v => ∏ i, (1-f i v)) e 1 hb
    refine ⟨⟨x,hx,fun i => ?_⟩,⟨y,hy,fun i => ?_⟩⟩
    · exact (hv.2.1 i x).resolve_left fun hi => hx' (prod_eq_zero (mem_univ i) hi)
    exact (hv.2.1 i y).resolve_right fun hi =>
      hy' (prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm))
  have signs (e : E) :
      (∃ z : E → Fin 2, z e=0 ∧ ∀ i, f i z=1) ∧ (∃ z : E → Fin 2, z e=1 ∧ ∀ i, f i z=0) := by
    by_cases he : p e∈Set.Ioo (0:ℝ) 1
    · exact active e he
    obtain ⟨d,hd'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) (hd 0))
    obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := active d (mem_filter.mp (mem_filter.mp hd').1).2
    have heq (z : E → Fin 2) (b : Fin 2) (i : I) : f i (Function.update z e b)=f i z :=
      hc i _ _ fun a ha _ => Function.update_of_ne (show a≠e from fun h => he (h ▸ ha)) _ _
    exact ⟨⟨_,Function.update_self e 0 x,fun i => (heq x 0 i).trans (hx i)⟩,
      ⟨_,Function.update_self e 1 y,fun i => (heq y 1 i).trans (hy i)⟩⟩
  obtain ⟨F,hmin,hw,hc',hrow⟩ := antichain f hv.1 hv.2.2 (fun e => (signs e).1) hv.2.1
  obtain ⟨hsub,htwo,hmatching⟩ := discipline p f F hc hv.2.2
    (fun e => (signs e).1) (fun e => (signs e).2) hv.2.1 hmin hw hc'
  let gate := fun {l : ℕ} (A : Finset (Die l → Fin 2)) (i : Fin l) (z : Die l → Fin 2) =>
    if ∃ x∈A, ∀ e : Die l, i∈e.val → x e≤z e then (1:ℝ) else 0
  let mass := fun {E : Type} [Fintype E] (p : E → ℝ) (u : (E → Fin 2) → ℝ) =>
    ∑ z : E → Fin 2, (∏ e, if z e=0 then 1-p e else p e) * u z
  let pay := fun {l : ℕ} (q : Die l → ℝ) (A : Finset (Die l → Fin 2)) (b : Bool) =>
    mass q fun z => ∏ i, if b then gate A i z else 1-gate A i z
  let P := pay p F true
  let Q := pay p F false
  have hgf : gate F=f := by
    funext i x
    unfold gate
    split
    · next h => exact ((hrow i x).mpr h).symm
    next h => exact ((hv.2.1 i x).resolve_right (fun e => h ((hrow i x).mp e))).symm
  have hs : ∀ z, (∀ i, gate F i z=1) → ∃ x∈F, x≤z := by rw [hgf];exact hc'
  have eqP : P = mass p (fun z => ∏ i, g i z) := by
    dsimp only [P,pay]
    rw [hgf]
    exact DiceClamp.heads hp g
  have eqQ : Q = mass p (fun z => ∏ i, (1-g i z)) := by
    dsimp only [Q,pay]
    rw [hgf]
    exact DiceClamp.tails hp g
  have hP' : 0<P := lt_of_lt_of_eq hP eqP.symm
  have hQ' : 0<Q := lt_of_lt_of_eq hQ eqQ.symm
  have threshold : 8*(278/1000)^2 ≤ 2^(r+2)*P*Q := by rw [eqP,eqQ];exact hscore.1
  have hmax (p' : E → ℝ) (F' : Finset (E → Fin 2)) (hp' : p'∈Set.Icc 0 1)
      (ha : P≤pay p' F' true) (hb : Q≤pay p' F' false) : P=pay p' F' true ∧ Q=pay p' F' false := by
    rw [eqP] at ha ⊢
    rw [eqQ] at hb ⊢
    dsimp only [pay] at ha hb ⊢
    exact mx.2.2 (gate F') p' (canonical F') hp' ha hb
  have hh : ∃ (q : Die r → ℝ) (G : Finset (Die r → Fin 2)),
      let U := pay q G true
      let V := pay q G false
      q∈Set.Icc 0 1 ∧ 0<U ∧ 0<V ∧ P*V+Q*U≤U*V := by
    by_cases low : ∃ i, (star i).card=3
    · exact h1 m p F hp hP' hQ' threshold hd low hmin hsub htwo hmatching hs hmax
    have high (i) : 4≤(star i).card := by
      have hn : (star i).card≠3 := fun h => low ⟨i,h⟩
      have := hd i
      omega
    exact h2 m p F hp hP' hQ' threshold high hmin hsub htwo hmatching hs hmax
  obtain ⟨q,G,hq,hu,hv',hh'⟩ := hh
  obtain ⟨a,ha,hb,hc''⟩ := balance_split hP' hQ' hu hv' hh'
  rw [eqP] at hb
  rw [eqQ] at hc''
  have good := canonical G
  refine ⟨pay q G true,pay q G false,a,?_,ha,hb,hc''⟩
  refine ⟨q,gate G,fun e => ⟨hq.1 e,hq.2 e⟩,good.1,good.2.1,good.2.2,?_,?_⟩
  · rfl
  rfl

end
end OMA.R_matching_pennies_pairwise_shared_dice_R1_H3_R1
