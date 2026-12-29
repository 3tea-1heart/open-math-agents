import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H2
-- Credit: @William7743

/-!
# Binary rank profiles and balanced supports on Segre powers

This is a conditional reduction of the two-family insertion problem.
The three hypotheses concern the rational Hodge and support ranks,
Segre powers, and a bound obtained from two distinguished directions.
No insertion maps are assumed.

In the deficient case the rationally supported rank needs at most the
upper half of the binary words in each slot, rounded down after adding
the tie contribution. The tie blocks must agree across all slots.
An orientation argument on a finite multigraph gives discrepancy at most
one at every slot. This selects a single sign function on the words.
It annihilates the cross pairings and preserves the signed intersection
counts. In the full case, multiplication in a rational number field
of the required degree produces injective maps with the prescribed
linear dependence on the parameter.

The comparison with cycles keeps the original period tests, the span
of continuous boundaries, and the original small supports.
The rational Hodge rank splits into the supported rank and the rank of
its image modulo supports and boundaries.

Original statement by @Hennyrick. Earlier reductions by @zxcipo753,
@Falcury and @William7743. The cycle and boundary span lemmas below
come from @William7743's reduction of R3.H2.R1.H3 by R2.
-/

noncomputable section
open Module Function Finset
open scoped BigOperators Classical
namespace Route04.Slots

variable {a b c d r : ℕ}

/-- A simultaneous family of nonsingular rational matrices in every degree
at least two, linear in its parameter. The irreducibility theorem is Selmer's. -/
theorem pencils (hb : 2 ≤ b) :
    ∃ M : (Fin b → ℚ) →ₗ[ℚ] Module.End ℚ (Fin b → ℚ),
      ∀ x, x ≠ 0 → Injective (M x) := by
  let f : Polynomial ℚ := Polynomial.X^b - Polynomial.X - 1
  have h : Irreducible f := Polynomial.X_pow_sub_X_sub_one_irreducible_rat (by omega)
  let : Fact (Irreducible f) := ⟨h⟩
  have e₀ : (Polynomial.X^b - Polynomial.X : Polynomial ℚ).natDegree = b := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
    omega
  have e : f.natDegree = b := by
    unfold f
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,e₀]
    rw [e₀,Polynomial.natDegree_one]
    omega
  let B := AdjoinRoot.powerBasis h.ne_zero
  have v : B.dim = b := e
  let L := (B.basis.reindex (finCongr v)).equivFun
  let F := AdjoinRoot f
  let M : (Fin b → ℚ) →ₗ[ℚ] Module.End ℚ (Fin b → ℚ) :=
    (L.conj.toLinearMap.comp (LinearMap.mul ℚ F)).comp L.symm.toLinearMap
  refine ⟨M,?_⟩
  intro x hx y z hy
  have nz : L.symm x ≠ 0 := fun g => hx (L.symm.injective (g.trans (map_zero L.symm).symm))
  change L (L.symm x * L.symm y) = L (L.symm x * L.symm z) at hy
  exact L.symm.injective (mul_left_cancel₀ nz (L.injective hy))


/-- Embed vectors in any specified support without changing the chosen positions. -/
theorem in_set (S : Finset (Fin d)) (h : a ≤ S.card) :
    ∃ U : (Fin a → ℚ) →ₗ[ℚ] (Fin d → ℚ), Injective U ∧
       ∀ x w, w ∉ S → U x w = 0 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin a) ≤ Fintype.card (↥S) by simpa)
  let f : Fin a → Fin d := fun i => (j i).val
  have e : Injective f := fun _ _ w => j.injective (Subtype.ext w)
  let U := LinearMap.pi
    (fun w => if t : ∃ i, f i = w then
      (LinearMap.proj t.choose : (Fin a → ℚ) →ₗ[ℚ] ℚ) else 0)
  have at_j (x : Fin a → ℚ) (i : Fin a) : U x (f i) = x i := by
    have t : ∃ u, f u = f i := ⟨i,rfl⟩
    simp only [U,LinearMap.pi_apply,dif_pos t,LinearMap.proj_apply,e t.choose_spec]
  refine ⟨U,fun x y h => funext fun i => ?_,?_⟩
  · rw [← at_j x,← at_j y,h]
  intro x w hw
  have t : ¬∃ i, f i = w := by
    rintro ⟨i,rfl⟩
    exact hw (j i).property
  simp [U,t]

theorem on_all (h : a ≤ d) :
    ∃ U : (Fin a → ℚ) →ₗ[ℚ] (Fin d → ℚ), Injective U := by
  obtain ⟨U,f,_⟩ := in_set (univ : Finset (Fin d)) (a:=a) (by simpa)
  exact ⟨U,f⟩

theorem support_split (I J : Fin r → Finset (Fin d)) (S : Finset (Fin d))
    (t : ∀ i, a ≤ (I i ∩ S).card ∧ a ≤ (J i ∩ Sᶜ).card) :
    ∃ U V : Fin r → (Fin a → ℚ) →ₗ[ℚ] (Fin d → ℚ),
      (∀ i, Injective (U i) ∧ Injective (V i) ∧
        ∀ x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0)) ∧
      ∀ i j x y, ∑ w, U i x w * V j y w = 0 := by
  choose U hU zU using fun i => in_set _ (t i).1
  choose V hV zV using fun i => in_set _ (t i).2
  refine ⟨U,V,fun i => ⟨hU i,hV i,fun x w =>
    ⟨fun h => zU i x w (fun a => h (mem_inter.mp a).1),
     fun h => zV i x w (fun a => h (mem_inter.mp a).1)⟩⟩,?_⟩
  intro i j x y
  apply sum_eq_zero
  intro w _
  by_cases hw : w ∈ S
  · rw [zV j y w (fun t => (mem_compl.mp (mem_inter.mp t).2) hw),mul_zero]
  rw [zU i x w (fun t => hw (mem_inter.mp t).2),zero_mul]

theorem moving (hb : 2 ≤ b) (hc : c ≤ b) (ha : a ≤ b)
    (I J : Fin r → Finset (Fin d)) (w : ∀ i, (I i).card = b ∧ (J i).card = b) :
    ∃ L : Fin r → Fin r → (Fin a → ℚ) → (Fin a → ℚ) → ((Fin c → ℚ) →ₗ[ℚ] ℚ),
    ∀ v : Fin c → ℚ, v ≠ 0 →
    ∃ U V : Fin r → (Fin a → ℚ) →ₗ[ℚ] (Fin d → ℚ), ∀ i,
      Injective (U i) ∧ Injective (V i) ∧
      (∀ x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0)) ∧
      ∀ j x y, ∑ w, U i x w * V j y w = L i j x y v := by
  obtain ⟨M,hM⟩ := pencils hb
  obtain ⟨G,hG⟩ := on_all hc
  obtain ⟨B,hB⟩ := on_all ha
  choose C hC zC using fun i => in_set (I i) (w i).1.ge
  choose V hV zV using fun i => in_set (J i) (ha.trans (w i).2.ge)
  let U (v : Fin c → ℚ) (i : Fin r) := (C i).comp ((M (G v)).comp B)
  let L (i j : Fin r) (x y : Fin a → ℚ) : (Fin c → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ k, U v i x k * V j y k
      map_add' := by
        intro v w
        simp [U,LinearMap.add_apply,add_mul,sum_add_distrib]
      map_smul' := by
        intro z v
        simp [U,mul_assoc,mul_sum] }
  refine ⟨L,fun v hv => ⟨U v,V,fun i => ⟨?_,hV i,?_,fun _ _ _ => rfl⟩⟩⟩
  · have h : G v ≠ 0 := fun e => hv (hG (e.trans (map_zero G).symm))
    exact (hC i).comp ((hM _ h).comp hB)
  exact fun x w => ⟨zC i (M (G v) (B x)) w,zV i x w⟩

/-- A finite multigraph, including loops, admits an orientation whose
indegree and outdegree differ by at most one at every vertex. -/
lemma orient {α β : Type} (s : Finset α) (u v : α → β) [DecidableEq β] :
    ∃ f : α → ℤ, (∀ i ∈ s, |f i| = 1) ∧ ∀ x,
      |∑ i ∈ s, f i * ((if u i = x then 1 else 0) - (if v i = x then 1 else 0))| ≤ 1 := by
  classical
  let E (a b x : β) : ℤ := (if a = x then 1 else 0) - (if b = x then 1 else 0)
  have through {a b x : β} (h : E a b x ≠ 0) :
      ∃ y p, |p| = (1:ℤ) ∧ ∀ w, p * E a b w = E y x w := by
    by_cases t : b = x
    · subst b
      exact ⟨a,1,by simp,fun w => one_mul _⟩
    have e : a=x := by by_contra k; simp [E,t,k] at h
    subst a
    exact ⟨b,-1,by simp,fun w => by simp [E]⟩
  change ∃ f : α → ℤ, (∀ i ∈ s, |f i| = 1) ∧ ∀ x, |∑ i ∈ s, f i * E (u i) (v i) x| ≤ 1
  induction s using Finset.strongInductionOn generalizing u v with
  | _ s ih =>
    by_cases H : ∀ w, ∀ i ∈ s, E (u i) (v i) w ≠ 0 →
      ∀ j ∈ s, E (u j) (v j) w ≠ 0 → i = j
    · refine ⟨fun _ => 1,fun _ _ => by simp,?_⟩
      intro x
      by_cases h : ∀ i ∈ s, E (u i) (v i) x = 0
      · rw [sum_eq_zero fun i hi => by rw [h i hi,mul_zero]]
        simp
      push Not at h
      obtain ⟨i,hi,e⟩ := h
      rw [sum_eq_single_of_mem i hi,one_mul]
      · unfold E
        split <;> split <;> decide
      intro j hj n
      rw [show E (u j) (v j) x = 0 by by_contra q; exact n (H x j hj q i hi e),mul_zero]
    push Not at H
    obtain ⟨x,i,hi,ei,j,hj,ej,ne⟩ := H
    obtain ⟨y,p,hp,ep⟩ := through ei
    obtain ⟨z,q,hq,eq⟩ := through ej
    let U := update u i y
    let V := update v i z
    have mi : i ∈ s.erase j := mem_erase.mpr ⟨ne,hi⟩
    obtain ⟨f,hf,g⟩ := ih (s.erase j) (erase_ssubset hj) U V
    let F := update (update f i (p * f i)) j (-(q * f i))
    have Fi : F i = p * f i := by simp [F,ne]
    have Fj : F j = -(q * f i) := by simp [F]
    refine ⟨F,?_,?_⟩
    · intro k hk
      by_cases h : k = i
      · rw [h,Fi,abs_mul,hp,hf i mi,one_mul]
      by_cases t : k = j
      · rw [t,Fj,abs_neg,abs_mul,hq,hf i mi,one_mul]
      rw [show F k = f k by simp [F,h,t]]
      exact hf k (mem_erase.mpr ⟨t,hk⟩)
    intro w
    have ht :
        ∑ k ∈ (s.erase j).erase i, F k * E (u k) (v k) w =
        ∑ k ∈ (s.erase j).erase i, f k * E (U k) (V k) w := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨a,b⟩ := mem_erase.mp hk
      have c := (mem_erase.mp b).1
      simp [F,U,V,a,c]
    have hw : F j * E (u j) (v j) w + F i * E (u i) (v i) w =
        f i * E (U i) (V i) w := by
      rw [Fi,Fj,neg_mul,mul_comm q,mul_assoc,eq w,mul_comm p,mul_assoc,ep w]
      simp only [U,V,update_self,E]
      ring
    have l := g w
    rw [← add_sum_erase _ _ mi] at l
    rw [← add_sum_erase _ _ hj,← add_sum_erase _ _ mi,← add_assoc,hw,ht]
    exact l

lemma signed_half {α β : Type} [Fintype α] [DecidableEq β] (A : α → Finset β)
    (even : ∀ i, (A i).card % 2 = 0) :
    ∃ P : α → Finset β, (∀ i, P i ⊆ A i ∧ 2 * (P i).card = (A i).card) ∧
      ∀ x, |∑ i, (2 * (if x ∈ P i then 1 else 0) -
        (if x ∈ A i then (1:ℤ) else 0))| ≤ 1 := by
  classical
  let n := fun i => (A i).card / 2
  have h (i : α) : n i + n i = (A i).card := by
    have := even i
    unfold n
    omega
  let e (i : α) : Fin (n i) ⊕ Fin (n i) ≃ ↥(A i) :=
    Fintype.equivOfCardEq (by simp [h])
  let u (a : (i : α) × Fin (n i)) := (e a.1 (.inl a.2)).val
  let v (a : (i : α) × Fin (n i)) := (e a.1 (.inr a.2)).val
  obtain ⟨f,g,b⟩ := orient univ u v
  let c (i : α) (k : Fin (n i)) : Fin (n i) ⊕ Fin (n i) :=
    if f ⟨i,k⟩ = 1 then .inl k else .inr k
  let p (i : α) (k : Fin (n i)) := (e i (c i k)).val
  have hi (i : α) : Injective (p i) := by
    intro k l t
    have r := (e i).injective (Subtype.ext t)
    have s := congrArg (Sum.elim id id) r
    simpa [c,apply_ite] using s
  let P (i : α) := univ.image (p i)
  refine ⟨P,fun i => ⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact (e i (c i k)).property
  · rw [show (P i).card = n i by simp [P,card_image_of_injective _ (hi i)]]
    rw [two_mul,h]
  intro x
  have g₁ (i : α) : (if x ∈ P i then (1:ℤ) else 0) =
      ∑ k, if p i k = x then 1 else 0 := by
    have r := sum_ite_eq' (P i) x (fun _ => (1:ℤ))
    rw [show P i = univ.image (p i) from rfl,sum_image (hi i).injOn] at r
    exact r.symm
  have g₂ (i : α) : (if x ∈ A i then (1:ℤ) else 0) =
      (∑ k, if u ⟨i,k⟩ = x then 1 else 0) + ∑ k, if v ⟨i,k⟩ = x then 1 else 0 := by
    have t := (e i).sum_comp (fun z => if z.val = x then (1:ℤ) else 0)
    rw [Fintype.sum_sum_type] at t
    have l := (A i).sum_subtype (p:=fun z => z ∈ A i) (F:=inferInstance) (fun z => Iff.rfl)
      (fun z => if z = x then (1:ℤ) else 0)
    rw [sum_ite_eq'] at l
    exact l.trans t.symm
  have k := b x
  rw [Fintype.sum_sigma] at k
  convert k using 2
  apply sum_congr rfl
  intro i _
  rw [g₁,g₂,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have a := g ⟨i,j⟩ (mem_univ _)
  rcases ((abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp a) with z|z
  · rw [show p i j = u ⟨i,j⟩ by simp [u,p,c,z],z]
    ring
  rw [show p i j = v ⟨i,j⟩ by simp [v,p,c,z],z]
  ring

section
variable {β : Type} [DecidableEq β]


lemma flip_sum (A : Finset β) (f : Finset β → ℤ) :
    (∑ T ∈ A.powerset, f T) = ∑ T ∈ A.powerset, f (A \ T) := by
  have h (T) (t : T ∈ A.powerset) : A \ T ∈ A.powerset := mem_powerset.mpr sdiff_subset
  have r (T) (t : T ∈ A.powerset) := Finset.sdiff_sdiff_eq_self (mem_powerset.mp t)
  exact sum_nbij' (A \ ·) (A \ ·) h h r r (fun T t => by rw [r T t])

lemma pos_count (A : Finset β) (x : β) (hx : x ∈ A) (f : Finset β → ℤ) :
    (∑ T ∈ A.powerset, if x ∈ T then f T else 0) =
    ∑ T ∈ (A.erase x).powerset, f (insert x T) := by
  have q := sum_powerset_insert (notMem_erase x A) (fun T => if x ∈ T then f T else 0)
  rw [insert_erase hx] at q
  rw [q,sum_eq_zero,zero_add]
  · simp
  intro T t
  exact if_neg fun j => notMem_erase x A (mem_powerset.mp t j)

lemma neg_count (A : Finset β) (x : β) (hx : x ∈ A) (f : Finset β → ℤ) :
    (∑ T ∈ A.powerset, if x ∈ T then 0 else f T) =
    ∑ T ∈ (A.erase x).powerset, f T := by
  have q := sum_powerset_insert (notMem_erase x A) (fun T => if x ∈ T then 0 else f T)
  rw [insert_erase hx] at q
  rw [q]
  simp only [mem_insert_self,if_true,sum_const_zero,add_zero]
  exact sum_congr rfl fun T t => if_neg fun j => notMem_erase x A (mem_powerset.mp t j)

lemma mask_sizes (A : Finset β) (x : β) (hx : x ∈ A) :
    (∑ T ∈ A.powerset, if x ∈ T then (1:ℤ) else 0) = 2^(A.card-1) ∧
    (∑ T ∈ A.powerset, if x ∈ T then (0:ℤ) else 1) = 2^(A.card-1) := by
  rw [pos_count A x hx (fun _ => 1),neg_count A x hx (fun _ => 1)]
  simp [card_erase_of_mem hx]

lemma intersect_signed (A : Finset β) (x y : β) (hy : y ∈ A) (ne : x ≠ y) :
    (∑ T ∈ A.powerset, (if x ∈ T then (1:ℤ) else -1) *
      (if y ∈ T then 1 else -1)) = 0 := by
  let f := fun T : Finset β => (if x ∈ T then (1:ℤ) else -1) *
    (if y ∈ T then 1 else -1)
  have g := sum_powerset_insert (notMem_erase y A) f
  rw [insert_erase hy] at g
  rw [g,← sum_add_distrib]
  refine sum_eq_zero fun T t => ?_
  have a : y ∉ T := fun h => notMem_erase y A (mem_powerset.mp t h)
  simp [f,a,ne]

set_option maxHeartbeats 2000000 in
lemma raw_bias (A : Finset β) :
    let f := fun t : ℕ => if 2*t < A.card then (-1:ℤ) else if A.card < 2*t then 1 else 0
    (∑ T ∈ A.powerset, f T.card) = 0 ∧
    ∀ x ∈ A, (∑ T ∈ A.powerset, if x ∈ T then f T.card else 0) =
      ((A.card-1).choose ((A.card-1)/2) : ℤ) := by
  intro f
  constructor
  · have a := flip_sum A (fun T => f T.card)
    have e : (∑ T ∈ A.powerset, f T.card) + ∑ T ∈ A.powerset, f (A \ T).card = 0 := by
      rw [← sum_add_distrib]
      refine sum_eq_zero fun T t => ?_
      have ht := mem_powerset.mp t
      rw [card_sdiff_of_subset ht]
      have := card_le_card ht
      unfold f
      split_ifs <;> omega
    omega
  intro x hx
  let B := A.erase x
  have r : B.card = A.card - 1 := card_erase_of_mem hx
  have k : A.card = B.card + 1 := by have := card_pos.mpr ⟨x,hx⟩; omega
  let z (t : ℕ) : ℤ := if t = B.card/2 then 1 else 0
  let G := fun T : Finset β => f (T.card+1) - z T.card
  have g : (∑ T ∈ B.powerset, G T) + ∑ T ∈ B.powerset, G (B \ T) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun T t => ?_
    have ht := mem_powerset.mp t
    have := card_le_card ht
    dsimp only [G,z,f]
    rw [card_sdiff_of_subset ht]
    split_ifs <;> omega
  have d := flip_sum B G
  rw [← d] at g
  have ge : (∑ T ∈ B.powerset, G T) = 0 := by omega
  rw [show (∑ T ∈ B.powerset, G T) =
      (∑ T ∈ B.powerset, f (T.card+1)) - ∑ T ∈ B.powerset, z T.card from sum_sub_distrib _ _] at ge
  rw [pos_count A x hx (fun T => f T.card),← r]
  have t : (∑ T ∈ B.powerset, z T.card) = (B.card.choose (B.card/2) : ℤ) := by
    unfold z
    rw [sum_boole, ← powersetCard_eq_filter,card_powersetCard]
  rw [← t,← sub_eq_zero.mp ge]
  apply sum_congr rfl
  intro T ht
  rw [card_insert_of_notMem (fun h => notMem_erase x A (mem_powerset.mp ht h))]

lemma cuts_pairs (A : Finset β) (x : β) (hx : x ∈ A) (he : A.card % 2 = 0)
    (f : Finset β → ℤ) :
    let B := powersetCard (A.card/2) A
    (∑ T ∈ B, f T) = ∑ T ∈ B with x ∈ T, (f T + f (A \ T)) := by
  intro B
  rw [sum_add_distrib,← sum_filter_add_sum_filter_not B (fun T => x ∈ T) f]
  congr 1
  have closed {T} (h : T ∈ B) : A \ T ∈ B := by
    obtain ⟨q,g⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset q]; omega⟩
  apply sum_nbij' (A \ ·) (A \ ·)
  · intro T h
    obtain ⟨q,r⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨closed q,mem_sdiff.mpr ⟨hx,r⟩⟩
  · intro T h
    obtain ⟨q,r⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨closed q,fun t => (mem_sdiff.mp t).2 r⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp h).1).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp h).1).1
  intro T h
  rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp h).1).1]

lemma cancel_pairs {γ : Type} [DecidableEq γ] (B : Finset γ) (P : γ)
    (hp : B.card%2 = 1 → P ∈ B) :
    ∃ g : γ → ℤ, (∑ T ∈ B, g T) = 0 ∧
      ∀ T ∈ B, (B.card%2 = 1 ∧ T=P → g T=0) ∧
        (¬(B.card%2 = 1 ∧ T=P) → |g T|=1) := by
  let C := if B.card%2 = 1 then B.erase P else B
  have he : C.card % 2 = 0 := by
    unfold C
    split
    next h => rw [card_erase_of_mem (hp h)]; omega
    next => omega
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq (show C.card/2 ≤ C.card by omega)
  let a : γ → ℤ := fun T => if T ∈ S then 1 else -1
  have z : (∑ T ∈ C, a T) = 0 := by
    rw [← sum_filter_add_sum_filter_not C (fun T => T ∈ S)]
    have q : C.filter (fun T => T ∈ S) = S := by
      ext x
      exact (mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩)
    have l : C.filter (fun T => T ∉ S) = C \ S := by ext; simp
    rw [q,l]
    have k : (∑ T ∈ S, a T) = S.card := by
      rw [sum_congr (s₂:=S) (g:=fun _ => (1:ℤ)) rfl (fun T t => if_pos t)]
      simp
    have d : (∑ T ∈ C \ S, a T) = -((C \ S).card:ℤ) := by
      rw [sum_congr (s₂:=C \ S) (g:=fun _ => (-1:ℤ)) rfl
        (fun T t => if_neg (mem_sdiff.mp t).2)]
      simp
    rw [k,d,card_sdiff_of_subset sub]
    omega
  let g (T : γ) := if B.card%2 = 1 ∧ T=P then 0 else a T
  refine ⟨g,?_,fun T _ => ⟨fun h => if_pos h,fun h => ?_⟩⟩
  · have sub' : C ⊆ B := by unfold C; split; exact erase_subset _ _; exact Subset.rfl
    rw [← z]
    trans ∑ T ∈ C, g T
    · symm
      apply sum_subset sub'
      intro T x y
      by_cases h : B.card%2 = 1
      · have w : T = P := by by_contra u; exact y (by rw [show C=B.erase P from if_pos h];exact mem_erase.mpr ⟨u,x⟩)
        exact if_pos ⟨h,w⟩
      exact (y (by simpa [C,h] using x)).elim
    apply sum_congr rfl
    intro T t
    have k : ¬(B.card%2 = 1 ∧ T=P) := by
      rintro ⟨r,rfl⟩
      simp [C,r] at t
    exact if_neg k
  rw [show g T = a T from if_neg h]
  unfold a
  split <;> simp

set_option maxHeartbeats 2000000 in
lemma tie_signs (A : Finset β) (hA : A.Nonempty) (he : A.card%2=0)
    (P : Finset β) (hp : ((powersetCard (A.card/2) A).card/2)%2 = 1 →
      P ⊆ A ∧ 2 * P.card = A.card) :
    let B := powersetCard (A.card/2) A
    ∃ W : Finset β → ℤ, (∀ T ∈ B, |W T| = 1) ∧ (∑ T ∈ B, W T) = 0 ∧
      ∀ x ∈ A, (∑ T ∈ B, if x ∈ T then W T else 0) =
        if (B.card/2)%2=1 then (if x ∈ P then 1 else -1) else 0 := by
  intro B
  obtain ⟨o,ho,w⟩ : ∃ o ∈ A, (B.card/2)%2=1 → o ∈ P := by
    by_cases h : (B.card/2)%2=1
    · obtain ⟨s,g⟩ := hp h
      have r := card_pos.mpr hA
      obtain ⟨o,l⟩ := card_pos.mp (show 0 < P.card by omega)
      exact ⟨o,s l,fun _ => l⟩
    obtain ⟨o,l⟩ := hA
    exact ⟨o,l,fun a => (h a).elim⟩
  let C := B.filter fun T => o ∈ T
  have pair (f : Finset β → ℤ) :
      (∑ T ∈ B, f T) = ∑ T ∈ C, (f T + f (A \ T)) :=
    cuts_pairs A o ho he f
  have l : (B.card:ℤ) = (C.card:ℤ)*2 := by simpa using pair (fun _ => 1)
  have k : C.card = B.card/2 := by omega
  have p : C.card%2=1 → P ∈ C := by
    rw [k]
    intro h
    obtain ⟨s,t⟩ := hp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s,by omega⟩,w h⟩
  obtain ⟨g,z,r⟩ := cancel_pairs C P p
  let W (T : Finset β) := if o ∈ T then
      if C.card%2 = 1 ∧ T=P then (1:ℤ) else g T
    else if C.card%2 = 1 ∧ A \ T=P then -1 else g (A \ T)
  have w₁ (T) (t : T ∈ C) :
      W T = (if C.card%2 = 1 ∧ T=P then 1 else g T) := if_pos (mem_filter.mp t).2
  have w₂ (T) (t : T ∈ C) :
      W (A \ T) = (if C.card%2 = 1 ∧ T=P then -1 else g T) := by
    obtain ⟨a,b⟩ := mem_filter.mp t
    have n : o ∉ A \ T := fun h => (mem_sdiff.mp h).2 b
    simp only [W,if_neg n,Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp a).1]
  refine ⟨W,?_,?_,?_⟩
  · intro T t
    by_cases j : o ∈ T
    · have c : T ∈ C := mem_filter.mpr ⟨t,j⟩
      rw [w₁ T c]
      split
      · simp
      next h => exact (r T c).2 h
    obtain ⟨a,b⟩ := mem_powersetCard.mp t
    have c : A \ T ∈ C := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset a];omega⟩,mem_sdiff.mpr ⟨ho,j⟩⟩
    have y := w₂ (A \ T) c
    rw [Finset.sdiff_sdiff_eq_self a] at y
    rw [y]
    split
    · simp
    next h => exact (r _ c).2 h
  · rw [pair]
    have j := congrArg (fun t : ℤ => t+t) z
    rw [zero_add] at j
    rw [← j,← sum_add_distrib]
    apply sum_congr rfl
    intro T t
    rw [w₁ T t,w₂ T t]
    split
    next h => simp [(r T t).1 h]
    rfl
  intro x hx
  let a : ℤ := if x ∈ P then 1 else -1
  let f (T : Finset β) : ℤ := if C.card%2=1 ∧ T=P then a else 0
  have y : (∑ T ∈ C, f T) = if (B.card/2)%2=1 then a else 0 := by
    rw [← k]
    by_cases h : C.card%2=1
    · simp [f,h,p h]
    simp [f,h]
  rw [pair,show (if (B.card/2)%2=1 then (if x ∈ P then (1:ℤ) else -1) else 0) =
    ∑ T ∈ C, f T from y.symm]
  calc
    _ = ∑ T ∈ C, (g T + f T) := by
      apply sum_congr rfl
      intro T t
      have e : x ∈ A \ T ↔ x ∉ T := by simp [hx]
      rw [w₁ T t,w₂ T t]
      by_cases h : C.card%2 = 1 ∧ T=P
      · rw [if_pos h,if_pos h,show f T = a from if_pos h,(r T t).1 h,zero_add]
        have l := h.2
        by_cases j : x ∈ T <;> simp [e,j,a,← l]
      by_cases j : x ∈ T <;> simp [e,j,h,f]
    _ = _ := by rw [sum_add_distrib,z,zero_add]

set_option maxHeartbeats 2400000 in
lemma cube_signs (A P : Finset β) :
    let R := A.powerset.filter fun T => 2*T.card = A.card
    let E := if (R.card/2)%2 = 1 then A else ∅
    P ⊆ E → 2*P.card = E.card →
    ∃ w : Finset β → ℤ, (∀ T ∈ A.powerset, |w T|=1) ∧
      (A.Nonempty → (∑ T ∈ A.powerset, w T)=0) ∧
      ∀ x ∈ A, (∑ T ∈ A.powerset, if x ∈ T then w T else 0) =
        ((A.card-1).choose ((A.card-1)/2) : ℤ) +
          (2*(if x ∈ P then 1 else 0) - (if x ∈ E then 1 else 0)) := by
  intro R E hp ep
  by_cases hn : A.Nonempty
  case neg =>
    exact ⟨fun _ => 1,fun _ _ => by simp,fun h => (hn h).elim,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨W,wv,wz,wx⟩ : ∃ W : Finset β → ℤ, (∀ T ∈ R, |W T|=1) ∧
      (∑ T ∈ R, W T) = 0 ∧ ∀ x ∈ A, (∑ T ∈ R, if x ∈ T then W T else 0) =
       2*(if x ∈ P then 1 else 0) - (if x ∈ E then 1 else 0) := by
    by_cases e : A.card%2 = 0
    · have er : R = powersetCard (A.card/2) A := by
        ext T
        simp only [R,mem_filter,mem_powersetCard,mem_powerset]
        exact and_congr Iff.rfl (by omega)
      have he : (R.card/2)%2 = 1 → P ⊆ A ∧ 2*P.card=A.card := by
        intro t
        have h : E = A := if_pos t
        exact ⟨h ▸ hp,ep.trans (congrArg Finset.card h)⟩
      rw [er] at he
      obtain ⟨W,v,z,l⟩ := tie_signs A hn e P he
      rw [← er] at v z l
      refine ⟨W,v,z,fun x hx => ?_⟩
      rw [l x hx]
      by_cases t : (R.card/2)%2=1
      · have j : x ∈ E := by simpa [E,t] using hx
        by_cases r : x ∈ P <;> simp [j,r,t]
      have g : E=∅ := if_neg t
      have j : x ∉ P := fun m => by simpa [g] using hp m
      simp [g,j,t]
    have r : R=∅ := eq_empty_of_forall_notMem fun T h => by
      have a := (mem_filter.mp h).2
      omega
    have u : E=∅ := by simp [E,r]
    have g : P=∅ := by simpa [u] using hp
    exact ⟨fun _ => 0,by simp [r,u,g]⟩
  let f := fun t : ℕ => if 2*t < A.card then (-1:ℤ) else if A.card < 2*t then 1 else 0
  let w (T : Finset β) := f T.card + if 2*T.card=A.card then W T else 0
  obtain ⟨u,y⟩ := raw_bias A
  refine ⟨w,?_,?_,?_⟩
  · intro T t
    by_cases h : 2*T.card=A.card
    · have v := wv T (mem_filter.mpr ⟨t,h⟩)
      simp [w,f,h,v]
    unfold w f
    rw [if_neg h,add_zero]
    split_ifs <;> simp
    omega
  · intro _
    unfold w
    rw [sum_add_distrib,← sum_filter,u,wz,zero_add]
  intro x hx
  have k (T : Finset β) :
      (if x ∈ T then w T else 0) = (if x ∈ T then f T.card else 0) +
      if 2*T.card=A.card then (if x ∈ T then W T else 0) else 0 := by
    by_cases h : x ∈ T <;> simp [h,w]
  simp_rw [k]
  rw [sum_add_distrib,← sum_filter (s:=A.powerset) (fun T => 2*T.card=A.card) (fun T => if x ∈ T then W T else 0),wx x hx]
  exact congrArg (· + _) (y x hx)

lemma sign_family {α : Type} [Fintype α] (A : α → Finset β) (c : ℕ)
    (h : ∀ x, (∑ i, if x ∈ A i then ((A i).card-1).choose (((A i).card-1)/2) else 0) = c) :
    ∃ W : α → Finset β → ℤ, (∀ i, ∀ T ∈ (A i).powerset, |W i T| = 1) ∧
      ∀ x,
          let g := ∑ i, ∑ T ∈ (A i).powerset,
              if x ∈ A i ∧ x ∈ T then W i T else 0
          let l := ∑ i, ∑ T ∈ (A i).powerset,
              if x ∈ A i ∧ x ∉ T then W i T else 0
          (c:ℤ) ≤ g + 1 ∧ l = -g := by
  classical
  let R (i) := (A i).powerset.filter fun T => 2*T.card = (A i).card
  let E (i) := if ((R i).card/2)%2 = 1 then A i else ∅
  have even (i) : (E i).card % 2 = 0 := by
    dsimp only [E]
    split
    next t =>
      have z : (R i).Nonempty := card_pos.mp (by omega)
      obtain ⟨T,b⟩ := z
      have := (mem_filter.mp b).2
      omega
    simp
  obtain ⟨P,u,z⟩ := signed_half E even
  choose W a b l using fun i => cube_signs (A i) (P i) (u i).1 (u i).2
  refine ⟨W,a,?_⟩
  intro x g j
  constructor
  · let F i : ℤ := if x ∈ A i then ((A i).card-1).choose (((A i).card-1)/2) else 0
    have e : (∑ i, F i) = (c:ℤ) := by
      simpa [F] using congrArg (Nat.cast : ℕ → ℤ) (h x)
    have q : g = (∑ i, F i) + ∑ i,
        (2*(if x ∈ P i then 1 else 0) - (if x ∈ E i then (1:ℤ) else 0)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : x ∈ A i
      · simpa [t,F] using l i x t
      have y : x ∉ E i := by unfold E; split <;> simp [t]
      have w : x ∉ P i := fun r => y ((u i).1 r)
      simp [t,F,w,y]
    rw [q,e]
    have r := (abs_le.mp (z x)).1
    omega
  have w : g + j = 0 := by
    unfold g j
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    by_cases y : x ∈ A i
    · rw [← sum_add_distrib]
      exact (sum_congr (g:=W i) rfl (fun T _ => by by_cases k : x ∈ T <;> simp [y,k])).trans
        (b i ⟨x,y⟩)
    simp [y]
  omega

lemma cardinal_int {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℤ) = ∑ x, if p x then 1 else 0 :=
  (sum_boole p univ).symm

lemma inter_card_int {α : Type} [Fintype α] [DecidableEq α] (A B : Finset α) :
    ((A ∩ B).card : ℤ) =
    ∑ x, (if x ∈ A then 1 else 0)*(if x ∈ B then 1 else 0) := by
  classical
  have e : A ∩ B = univ.filter (fun x => x ∈ A ∧ x ∈ B) := by ext; simp
  rw [e,cardinal_int]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ A <;> simp [h]

lemma balance_pair {α : Type} [Fintype α] [DecidableEq α] (A B C D : Finset α)
    (h : (∑ x, ((if x ∈ A then (1:ℤ) else 0) - (if x ∈ B then 1 else 0)) *
      ((if x ∈ C then 1 else 0) - (if x ∈ D then 1 else 0))) = 0) :
    (A ∩ C).card + (B ∩ D).card = (A ∩ D).card + (B ∩ C).card := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,← inter_card_int] at h
  omega

lemma balance_side {α : Type} [Fintype α] [DecidableEq α] (A B : Finset α)
    (w : α → ℤ) (h : ∀ x, w x = if x ∈ B then 1 else -1) :
    (∑ x, if x ∈ A then w x else 0) = 2*((A ∩ B).card : ℤ)-A.card := by
  have k (x) : (if x ∈ A then w x else 0) =
      2*((if x ∈ A then 1 else 0)*(if x ∈ B then 1 else 0)) -
      (if x ∈ A then 1 else 0) := by
    rw [h x]
    split_ifs <;> norm_num
  simp_rw [k]
  rw [sum_sub_distrib,← mul_sum,← inter_card_int,sum_boole]
  simp

omit [DecidableEq β] in
lemma sum_card (A : Finset β) (f : ℕ → ℕ) :
    (∑ T ∈ A.powerset, f T.card) =
      ∑ l ∈ range (A.card+1), A.card.choose l * f l := by
  rw [sum_powerset]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr (s₂:=powersetCard l A) (g:=fun _ => f l) rfl
    (fun T t => congrArg f (mem_powersetCard.mp t).2)]
  simp [card_powersetCard]

lemma blocks (m : ℕ) (u : ℕ → ℕ) :
    let p := fun n => ∑ k ∈ range (n+1), n.choose k * 2^k * u (n-k)
    let c := ∑ k ∈ range (m+1), m.choose k * k.choose (k/2) * u (m-k)
    ∃ (α : Type) (_ : Fintype α) (A : α → Finset (Fin (m+1))),
      (∑ i, 2^(A i).card) = p (m+1) ∧
      ∀ x, (∑ i, if x ∈ A i then 2^((A i).card-1) else 0) = p m ∧
        (∑ i, if x ∈ A i then ((A i).card-1).choose (((A i).card-1)/2) else 0) = c := by
  intro p c
  let B : Finset (Fin (m+1)) := univ
  let α := (S : Finset (Fin (m+1))) × Fin (u (m+1-S.card))
  let A : α → Finset (Fin (m+1)) := Sigma.fst
  have b : B.card=m+1 := by simp [B]
  have agg (f : Finset (Fin (m+1)) → ℕ) :
      (∑ i, f (A i)) = ∑ S ∈ B.powerset, f S * u (m+1-S.card) := by
    have h : B.powerset = univ := by ext; simp [B]
    rw [h]
    unfold α A
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun S _ => by simp [Nat.mul_comm]
  refine ⟨α,inferInstance,A,?_,?_⟩
  · rw [agg (fun S => 2^S.card),sum_card B (fun l => 2^l*u (m+1-l)),b]
    simp only [p,Nat.mul_assoc]
  intro x
  have h : x ∈ B := mem_univ _
  let D := B.erase x
  have d : D.card = m := by unfold D;rw [card_erase_of_mem h,b,Nat.add_sub_cancel]
  have each (f : ℕ → ℕ) :
      (∑ i, if x ∈ A i then f ((A i).card-1) else 0) =
      ∑ k ∈ range (m+1), m.choose k * f k * u (m-k) := by
    rw [agg (fun S => if x ∈ S then f (S.card-1) else 0)]
    have e := sum_powerset_insert (notMem_erase x B)
      (fun S => (if x ∈ S then f (S.card-1) else 0) * u (m+1-S.card))
    rw [insert_erase h] at e
    rw [e,sum_eq_zero,zero_add]
    · calc
        _ = ∑ S ∈ D.powerset, f S.card * u (m-S.card) := by
          refine sum_congr rfl fun S t => ?_
          have l : x ∉ S := fun j => notMem_erase x B (mem_powerset.mp t j)
          simp [card_insert_of_notMem l]
        _ = _ := by
          rw [sum_card D (fun k => f k * u (m-k)),d]
          simp only [Nat.mul_assoc]
    intro S t
    have l : x ∉ S := fun j => notMem_erase x B (mem_powerset.mp t j)
    simp [l]
  exact ⟨each (fun k => 2^k),each (fun k => k.choose (k/2))⟩

omit [DecidableEq β] in
lemma labels {α : Type} [Fintype α] (A : α → Finset β)
    (h : (∑ i, 2^(A i).card) = d) :
    ∃ (j : Fin d → α) (p : Fin d → Finset β),
      (∀ k, p k ∈ (A (j k)).powerset) ∧
      ∀ f : α → Finset β → ℤ,
        (∑ k, f (j k) (p k)) = ∑ i, ∑ T ∈ (A i).powerset, f i T := by
  classical
  let Ω := (i : α) × ↥((A i).powerset)
  have t : Fintype.card Ω = d := by
    unfold Ω
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_coe,card_powerset] using h
  let e := (Fintype.equivFinOfCardEq t).symm
  refine ⟨fun k => (e k).1,fun k => (e k).2.val,fun k => (e k).2.property,?_⟩
  intro f
  rw [e.sum_comp (fun w => f w.1 w.2.val),Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  exact ((A i).powerset.sum_subtype (p:=fun T => T ∈ (A i).powerset)
    (F:=inferInstance) (fun _ => Iff.rfl) (f i)).symm

set_option maxHeartbeats 3000000 in
lemma layout {α : Type} [Fintype α] (A : α → Finset β)
    (size : (∑ i, 2^(A i).card) = d)
    (sumB : ∀ x, (∑ i, if x ∈ A i then 2^((A i).card-1) else 0) = b)
    (mid : ∀ x, (∑ i, if x ∈ A i then ((A i).card-1).choose (((A i).card-1)/2) else 0) = c) :
    ∃ (I J : β → Finset (Fin d)) (S : Finset (Fin d)), ∀ x,
      (I x).card=b ∧ (J x).card=b ∧ Disjoint (I x) (J x) ∧
      (b+c ≤ 2*(I x ∩ S).card+1) ∧ (b+c ≤ 2*(J x ∩ Sᶜ).card+1) ∧
      ∀ y, x ≠ y → (I x ∩ I y).card + (J x ∩ J y).card =
        (I x ∩ J y).card + (J x ∩ I y).card := by
  classical
  obtain ⟨j,p,m,f⟩ := labels A size
  obtain ⟨W,hW,hw⟩ := sign_family A c mid
  let I (x) := univ.filter fun k => x ∈ A (j k) ∧ x ∈ p k
  let J (x) := univ.filter fun k => x ∈ A (j k) ∧ x ∉ p k
  let w k := W (j k) (p k)
  let S := univ.filter fun k => w k=1
  have hw₁ (k) : w k = if k ∈ S then 1 else -1 := by
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp (show |w k| = 1 from hW _ _ (m k)) with e|e
    · simp [S,e]
    simp [S,e]
  have hw₂ (k) : (-w k) = if k ∈ Sᶜ then 1 else -1 := by
    rw [hw₁]
    by_cases h : k ∈ S <;> simp [h]
  refine ⟨I,J,S,?_⟩
  intro x
  have total : (∑ i, if x ∈ A i then (2:ℤ)^((A i).card-1) else 0) = (b:ℤ) := by
    exact_mod_cast sumB x
  have a : (I x).card = b := by
    apply Int.ofNat_inj.mp
    rw [cardinal_int, f (fun i T => if x ∈ A i ∧ x ∈ T then 1 else 0),← total]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ A i
    · simpa [h] using (mask_sizes (A i) x h).1
    simp [h]
  have l : (J x).card = b := by
    apply Int.ofNat_inj.mp
    rw [cardinal_int, f (fun i T => if x ∈ A i ∧ x ∉ T then 1 else 0),← total]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ A i
    · simpa [h,ite_not] using (mask_sizes (A i) x h).2
    simp [h]
  have q := hw x
  rw [← f (fun i T => if x ∈ A i ∧ x ∈ T then W i T else 0),
      ← f (fun i T => if x ∈ A i ∧ x ∉ T then W i T else 0)] at q
  have r := balance_side (I x) S w hw₁
  have u := balance_side (J x) Sᶜ (fun k => -w k) hw₂
  have v : (∑ k, if k ∈ J x then -w k else 0) = -∑ k, if k ∈ J x then w k else 0 := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by split <;> simp
  rw [v] at u
  simp only [I,J,w,mem_filter,mem_univ,true_and] at r u a l
  refine ⟨a,l,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun k i t => (mem_filter.mp t).2.2 (mem_filter.mp i).2.2
  · unfold I
    omega
  · unfold J
    omega
  intro y ne
  apply balance_pair
  let F (x : β) (i : α) (T : Finset β) :=
    if x ∈ A i then (if x ∈ T then (1:ℤ) else -1) else 0
  have e (z : β) (k : Fin d) : ((if k ∈ I z then (1:ℤ) else 0) -
      (if k ∈ J z then 1 else 0)) = F z (j k) (p k) := by
    by_cases t : z ∈ A (j k) <;> by_cases g : z ∈ p k <;> simp [I,J,F,t,g]
  simp_rw [e]
  rw [f (fun i T => F x i T * F y i T)]
  apply sum_eq_zero
  intro i _
  by_cases a : x ∈ A i
  · by_cases k : y ∈ A i
    · simpa only [F,if_pos a,if_pos k] using intersect_signed (A i) x y k ne
    simp [F,k]
  simp [F,a]

end

set_option maxHeartbeats 2400000 in
theorem arrange (p : ℕ → ℕ × ℕ) (le : ∀ m, (p m).2 ≤ (p m).1)
    (test : ((p 1).2 < (p 1).1 ∨ 2 ≤ (p 1).1) →
      ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m,
        (p m).1 = (∑ k ∈ range (m+1), m.choose k*2^k*u (m-k)) ∧
        ((p 1).2 < (p 1).1 →
          2*(p m).2 ≤ (p m).1 + ∑ k ∈ range (m+1),
            m.choose k*k.choose (k/2)*u (m-k))) :
    let A := fun m => Fin (p m).2 → ℚ
    ∃ (D : (Fin (p 1).1 → ℚ) →ₗ[ℚ] A 1) (q : A 1 →ₗ[ℚ] ℚ), ∀ m,
    let r := m+1
    let b := (p m).1
    let d := (p r).1
    let F := A m →ₗ[ℚ] (Fin d → ℚ)
    ∃ L : Fin r → Fin r → A m → A m → (A 1 →ₗ[ℚ] ℚ),
    ∀ v : Fin (p 1).1 → ℚ, v ≠ 0 → q (D v) = 0 →
    ∃ (I J : Fin r → Finset (Fin d)) (U V : Fin r → F), ∀ i,
      (I i).card = b ∧ (J i).card = b ∧ Disjoint (I i) (J i) ∧
      Function.Injective (U i) ∧ Function.Injective (V i) ∧
      (∀ x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0)) ∧
      ∀ j, (∀ x y, ∑ w, U i x w * V j y w = L i j x y (D v)) ∧
        (i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
          (I i ∩ J j).card + (J i ∩ I j).card) := by
  intro A
  by_cases small : (p 1).1 ≤ 1 ∧ (p 1).1 = (p 1).2
  · obtain ⟨D,d⟩ := on_all small.2.le
    obtain ⟨G,g⟩ := on_all (show (p 1).2 ≤ 1 by omega)
    let q := (LinearMap.proj (0:Fin 1)).comp G
    refine ⟨D,q,?_⟩
    intro m r b d' F
    refine ⟨fun _ _ _ _ => 0,?_⟩
    intro v hv t
    exfalso
    apply hv
    apply d
    apply g
    funext i
    rw [map_zero,map_zero,Subsingleton.elim i 0]
    exact t
  obtain ⟨u,u₀,h⟩ := test (by have := le 1; omega)
  let c (m : ℕ) := ∑ k ∈ range (m+1), m.choose k*k.choose (k/2)*u (m-k)
  have frame (m : ℕ) :
      ∃ (I J : Fin (m+1) → Finset (Fin (p (m+1)).1)) (S : Finset (Fin (p (m+1)).1)),
      ∀ i, (I i).card=(p m).1 ∧ (J i).card=(p m).1 ∧ Disjoint (I i) (J i) ∧
      ((p m).1+c m ≤ 2*(I i ∩ S).card+1) ∧ ((p m).1+c m ≤ 2*(J i ∩ Sᶜ).card+1) ∧
      ∀ j, i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
        (I i ∩ J j).card + (J i ∩ I j).card := by
    obtain ⟨α,fi,T,t,z⟩ := blocks m u
    exact layout T (t.trans (h (m+1)).1.symm)
      (fun i => (z i).1.trans (h m).1.symm) (fun i => (z i).2)
  have mono : Monotone (fun m => (p m).1) := by
    apply monotone_nat_of_le_succ
    intro m
    obtain ⟨I,J,S,h⟩ := frame m
    exact (h 0).1.ge.trans (by simpa using card_le_univ (I 0))
  by_cases full : (p 1).1 ≤ (p 1).2
  · obtain ⟨D,hD⟩ := on_all full
    refine ⟨D,0,?_⟩
    intro m r b d F
    obtain ⟨I,J,S,g⟩ := frame m
    by_cases z : m=0
    · have e : c m = (p m).1 := by rw [(h m).1,z];simp [c]
      have cap (i) : (p m).2 ≤ (I i ∩ S).card ∧ (p m).2 ≤ (J i ∩ Sᶜ).card := by
        have f := (g i).2.2.2.1
        have t := (g i).2.2.2.2.1
        have l := le m
        omega
      obtain ⟨U,V,t,w⟩ := support_split I J S cap
      refine ⟨fun _ _ _ _ => 0,fun _ _ _ => ⟨I,J,U,V,fun i => ?_⟩⟩
      exact ⟨(g i).1,(g i).2.1,(g i).2.2.1,(t i).1,(t i).2.1,(t i).2.2,
        fun j => ⟨w i j,(g i).2.2.2.2.2 j⟩⟩
    have k : (p 1).1 ≤ (p m).1 := mono (show 1 ≤ m by omega)
    have s := le 1
    obtain ⟨L,t⟩ := moving (b:=(p m).1) (c:=(p 1).2) (by omega) (s.trans k) (le m)
      I J (fun i => ⟨(g i).1,(g i).2.1⟩)
    refine ⟨L,fun v hv _ => ?_⟩
    obtain ⟨U,V,y⟩ := t (D v) (fun e => hv (hD (e.trans (map_zero D).symm)))
    exact ⟨I,J,U,V,fun i => ⟨(g i).1,(g i).2.1,(g i).2.2.1,(y i).1,(y i).2.1,
      (y i).2.2.1,fun j => ⟨(y i).2.2.2 j,(g i).2.2.2.2.2 j⟩⟩⟩
  refine ⟨0,0,?_⟩
  intro m r b d F
  obtain ⟨I,J,S,g⟩ := frame m
  have cap (i) : (p m).2 ≤ (I i ∩ S).card ∧ (p m).2 ≤ (J i ∩ Sᶜ).card := by
    have f := (g i).2.2.2.1
    have t := (g i).2.2.2.2.1
    have l : 2*(p m).2 ≤ (p m).1 + c m := (h m).2 (lt_of_not_ge full)
    omega
  obtain ⟨U,V,t,w⟩ := support_split I J S cap
  refine ⟨fun _ _ _ _ => 0,fun _ _ _ => ⟨I,J,U,V,fun i => ?_⟩⟩
  exact ⟨(g i).1,(g i).2.1,(g i).2.2.1,(t i).1,(t i).2.1,(t i).2.2,
    fun j => ⟨w i j,(g i).2.2.2.2.2 j⟩⟩

end Route04.Slots
end

noncomputable section
namespace Route04.Slots
open Finset Module
open scoped BigOperators Classical

theorem assemble (p : ℕ → ℕ × ℕ) (H δ : ℕ → ℕ)
    (cmp : ∀ m, (p m).1 = H m ∧ (p m).2 + δ m = H m)
    (zero : H 0 = 1)
    (large : 2 ≤ H 1 → ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m,
      H m = ∑ k ∈ range (m+1), m.choose k*2^k*u (m-k))
    (gap : 0 < δ 1 → ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m > 0,
      H m = (∑ k ∈ range (m+1), m.choose k*2^k*u (m-k)) ∧
      H m ≤ 2*δ m + ∑ k ∈ range (m+1), m.choose k*k.choose (k/2)*u (m-k)) :
    let A := fun m => Fin (p m).2 → ℚ
    ∃ (D : (Fin (p 1).1 → ℚ) →ₗ[ℚ] A 1) (q : A 1 →ₗ[ℚ] ℚ), ∀ m,
    let r := m+1
    let b := (p m).1
    let d := (p r).1
    let F := A m →ₗ[ℚ] (Fin d → ℚ)
    ∃ L : Fin r → Fin r → A m → A m → (A 1 →ₗ[ℚ] ℚ),
    ∀ v : Fin (p 1).1 → ℚ, v ≠ 0 → q (D v) = 0 →
    ∃ (I J : Fin r → Finset (Fin d)) (U V : Fin r → F), ∀ i,
      (I i).card = b ∧ (J i).card = b ∧ Disjoint (I i) (J i) ∧
      Function.Injective (U i) ∧ Function.Injective (V i) ∧
      (∀ x w, (w ∉ I i → U i x w = 0) ∧ (w ∉ J i → V i x w = 0)) ∧
      ∀ j, (∀ x y, ∑ w, U i x w * V j y w = L i j x y (D v)) ∧
        (i ≠ j → (I i ∩ I j).card + (J i ∩ J j).card =
          (I i ∩ J j).card + (J i ∩ I j).card) := by
  have le (m : ℕ) : (p m).2 ≤ (p m).1 := by
    obtain ⟨e,f⟩ := cmp m
    omega
  apply arrange p le
  intro test
  obtain ⟨e,f⟩ := cmp 1
  by_cases less : (p 1).2 < (p 1).1
  · obtain ⟨u,hu,hu'⟩ := gap (by omega)
    refine ⟨u,hu,?_⟩
    intro m
    obtain ⟨r,s⟩ := cmp m
    rcases m.eq_zero_or_pos with h|h
    · subst m
      have hm : (p 0).1 = 1 := r.trans zero
      have ha := le 0
      simp [hm,hu] <;> omega
    obtain ⟨a,b⟩ := hu' m h
    exact ⟨r.trans a, fun _ => by omega⟩
  obtain ⟨u,hu,a⟩ := large (by omega)
  exact ⟨u,hu,fun m => ⟨(cmp m).1.trans (a m),fun x => (less x).elim⟩⟩

end Route04.Slots
end

noncomputable section
namespace Route04.Comparison
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped BigOperators Classical

theorem cycle_span {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2*k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2*k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact h
  | zero =>
      exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _,fun _ ne => (ne rfl).elim,OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
  | add a b _ _ ha hb =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Set.Subset.refl X) (Set.Subset.refl X),?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 hb.2.2 1⟩
      intro t ht
      by_cases he : a t = 0
      · exact hb.2.1 _ (by simpa [he] using ht)
      exact ha.2.1 _ he
  | smul r a _ ha =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r,?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 (OMA.R_wp_hodge_conjecture_R3.zero_cycle _) r⟩
      intro t ht
      exact ha.2.1 _ (fun e => ht (by simp [e]))

theorem boundary_span {n k : ℕ} {X : Set (HSpace n)}
    (B : Submodule ℚ (Chain (2*k) (HSpace n)))
    (gen : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        boundary (2*k) (Finsupp.single s 1) ∈ B)
    (b : Chain (2*k+1) (HSpace n)) (hb : ChainIn X b) :
    boundary (2*k) b ∈ B := by
  have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1:ℚ)) = b := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single b)
  rw [← rep,map_sum]
  refine B.sum_mem (fun s hs => ?_)
  rw [map_smul]
  exact B.smul_mem _ (gen s (hb s (Finsupp.mem_support_iff.mp hs)))


lemma ranks_exact {V : Type} [AddCommGroup V] [Module ℚ V] (H B S : Submodule ℚ V)
    (fin : Module.Finite ℚ (H.map B.mkQ)) :
    finrank ℚ ↥(H.map B.mkQ ⊓ S.map B.mkQ) + finrank ℚ (H.map (B ⊔ S).mkQ) =
      finrank ℚ (H.map B.mkQ) := by
  let M := H.map B.mkQ
  let Q := B.liftQ (B ⊔ S).mkQ (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show x ∈ B ⊔ S from (show B ≤ B ⊔ S from le_sup_left) hx))
  have eq (x : V) : Q (B.mkQ x) = (B ⊔ S).mkQ x := rfl
  let L := Q.comp M.subtype
  have ran : L.range = H.map (B ⊔ S).mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨t,x,h,rfl⟩,rfl⟩
      exact ⟨x,h,eq x |>.symm⟩
    rintro _ ⟨x,h,rfl⟩
    exact ⟨⟨B.mkQ x,x,h,rfl⟩,eq x⟩
  have core : L.ker.map M.subtype = M ⊓ S.map B.mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨t,x,h,rfl⟩,k,rfl⟩
      refine ⟨⟨x,h,rfl⟩,?_⟩
      have v : (B ⊔ S).mkQ x = 0 := LinearMap.mem_ker.mp k
      obtain ⟨y,hy,z,hz,w⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp v)
      refine ⟨z,hz,?_⟩
      change B.mkQ z = B.mkQ x
      rw [← w,map_add,show B.mkQ y=0 from (Submodule.Quotient.mk_eq_zero B).mpr hy,zero_add]
    rintro _ ⟨h,x,hx,rfl⟩
    refine ⟨⟨_,h⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show x ∈ B ⊔ S from (show S ≤ B ⊔ S from le_sup_right) hx)
  have h := L.finrank_range_add_finrank_ker
  rw [ran,(Submodule.equivMapOfInjective M.subtype M.subtype_injective L.ker).finrank_eq,
    core,add_comm] at h
  exact h

lemma identify (N D k : ℕ) (Y : Set (HSpace N)) :
  let S := HSpace N
  let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
    c = boundary (2*k) (Finsupp.single s 1)}
  let Z := Submodule.span ℚ {c : Chain (2*k) S |
    ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
  let H := span ℚ {x : Chain (2*k) S | ChainIn Y x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ η, OffDiagonalTest Y D k η → period η x=0}
  let A := span ℚ {x : Chain (2*k) S | ∃ b, ChainIn Y b ∧ boundary (2*k) b=x}
  (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
    LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))) = H ∧ C = A := by
  intro S C Z H A
  constructor
  · apply le_antisymm
    · intro x hx
      obtain ⟨i,j,l⟩ := cycle_span hx.1
      refine Submodule.subset_span ⟨i,j,l,?_⟩
      intro η h
      have z := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx.2 ⟨η,h⟩)
      change Finsupp.linearCombination ℚ (simplexPeriod η) x = 0 at z
      simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using z
    apply Submodule.span_le.mpr
    rintro x ⟨i,j,l,h⟩
    refine ⟨Submodule.subset_span ⟨i,j,l⟩,(Submodule.mem_iInf _).mpr ?_⟩
    intro ω
    apply LinearMap.mem_ker.mpr
    simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using h ω.val ω.property
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    refine Submodule.subset_span ⟨Finsupp.single s 1,?_,rfl⟩
    intro t ht
    by_cases e : s = t
    · subst t
      exact hs
    exact (ht (by simp [e])).elim
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact boundary_span C (fun s hs => Submodule.subset_span ⟨s,hs,rfl⟩) b hb

theorem compare_size (N D : ℕ) (Y : Set (HSpace N)) :
  let size := fun (N D : ℕ) (Y : Set (HSpace N)) =>
    let f := fun k : ℕ =>
      let S := HSpace N
      let C := Submodule.span ℚ {c : Chain (2*k) S | ∃ s, (∀ t, s t ∈ Y) ∧
        c = boundary (2*k) (Finsupp.single s 1)}
      let B := Submodule.span ℚ {c : Chain (2*k) S | ∃ Z ⊆ Y,
        SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
      let Z := Submodule.span ℚ {c : Chain (2*k) S |
        ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
      let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
        LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
      (finrank ℚ W, finrank ℚ ↥(W ⊓ B.map C.mkQ))
    ∑ k ∈ Finset.range (D+1), f k
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    (Module.Finite ℚ (W.map B.mkQ),finrank ℚ (W.map B.mkQ),
      finrank ℚ (W.map (B ⊔ span ℚ {x : C | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z x ∧ IsCycle x}).mkQ))
  (∀ k ≤ D, (p N D k Y).1) →
    (size N D Y).1 = (∑ j ∈ Finset.range (D+1), (p N D j Y).2.1) ∧
    (size N D Y).2 + (∑ j ∈ Finset.range (D+1), (p N D j Y).2.2) =
      ∑ j ∈ Finset.range (D+1), (p N D j Y).2.1 := by
  intro size p fin
  simp only [size,Prod.fst_sum,Prod.snd_sum]
  constructor
  · refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨h,a⟩ := identify N D j Y
    rw [h,a]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨h,a⟩ := identify N D j Y
  rw [h,a]
  exact ranks_exact _ _ _ (fin j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

end Route04.Comparison
end

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped BigOperators Classical

/-- Finite Hodge ranks, a calibrated pair if the support quotient is nonzero,
and a full test on all cycles using at most its dimension in coordinates. -/
def H1 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (Module.Finite ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
    let z := p n d k X
    z.1 ∧ (0 < z.2.1 → z.2.2.1) ∧ z.2.2.2 z.2.1

/-- Smooth Segre powers and the binary expansion of total rational Hodge rank. -/
def H2 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    finrank ℚ (W.map B.mkQ)
  let h := fun n d X => ∑ k ∈ Finset.range (d+1), p n d k X
  ∀ n d X, SmoothProj n d X →
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
      (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ r, x r (e i r,e j r)}
  let h' := fun m => if m=1 then h n d X else h _ (m*d) (Y m)
  (∀ m, SmoothProj ((n+1)^m-1) (m*d) (Y m)) ∧ h' 0 = 1 ∧
    (2 ≤ h n d X → ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m,
      h' m = ∑ i ∈ Finset.range (m+1), m.choose i*2^i*u (m-i))

/-- For a calibrated pair, the same expansion may be chosen so that the central
weight count controls the sum of the support deficits, given the tests. -/
def H3 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, (p n d k X).2.2.1 →
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
      (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ r, x r (e i r,e j r)}
  ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m > 0,
    let g := fun N D Z =>
      let h := ∑ j ∈ Finset.range (D+1), (p N D j Z).1
      let b := ∑ j ∈ Finset.range (D+1), (p N D j Z).2.1
      h = (∑ i ∈ Finset.range (m+1), m.choose i*2^i*u (m-i)) ∧
      ((∀ j ≤ D, (p N D j Z).2.2.2 (p N D j Z).2.1) →
        h ≤ 2*b + ∑ i ∈ Finset.range (m+1), m.choose i*i.choose (i/2)*u (m-i))
    if m=1 then g n d X else g _ (m*d) (Y m)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1.H2 := by
  intro test profile lower n d X s size p
  let z := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  let H := fun N D Y => ∑ j ∈ Finset.range (D+1), (z N D j Y).1
  let δ := fun N D Y => ∑ j ∈ Finset.range (D+1), (z N D j Y).2.1
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
      (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ r, x r (e i r,e j r)}
  let h := fun m => if m=1 then H n d X else H _ (m*d) (Y m)
  let b := fun m => if m=1 then δ n d X else δ _ (m*d) (Y m)
  have base (N D : ℕ) (Z : Set (HSpace N)) (t : SmoothProj N D Z) :
      (size N D Z).1 = H N D Z ∧ (size N D Z).2 + δ N D Z = H N D Z :=
    Route04.Comparison.compare_size N D Z (fun j hj => (test N D Z t j hj).1)
  have window (N D : ℕ) (Z : Set (HSpace N)) (t : SmoothProj N D Z) :
      ∀ j ≤ D, (z N D j Z).2.2.2 (z N D j Z).2.1 :=
    fun j hj => (test N D Z t j hj).2.2
  obtain ⟨sm,one,prof⟩ := profile n d X s
  have cmp (m : ℕ) : (p m).1 = h m ∧ (p m).2 + b m = h m := by
    by_cases e : m = 1
    · simp only [p,h,b,if_pos e]
      exact base n d X s
    simp only [p,h,b,if_neg e]
    exact base _ _ (Y m) (sm m)
  refine Route04.Slots.assemble p h b cmp one ?_ ?_
  · intro ge
    rw [show h 1 = H n d X from if_pos rfl] at ge
    exact prof ge
  intro gap
  rw [show b 1 = δ n d X from if_pos rfl] at gap
  obtain ⟨k,hk,pos⟩ : ∃ k ≤ d, 0 < (z n d k X).2.1 := by
    by_contra! a
    have w : δ n d X = 0 := Finset.sum_eq_zero fun i hi =>
      Nat.eq_zero_of_le_zero (a i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    exact (Nat.ne_of_gt gap) w
  obtain ⟨u,hu,g⟩ := lower n d X s k hk ((test n d X s k hk).2.1 pos)
  refine ⟨u,hu,?_⟩
  intro m hm
  have v := g m hm
  by_cases e : m = 1
  · simp only [h,b,if_pos e] at v ⊢
    exact ⟨v.1,v.2 (window n d X s)⟩
  simp only [h,b,if_neg e] at v ⊢
  exact ⟨v.1,v.2 (window _ _ (Y m) (sm m))⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H2_R1
