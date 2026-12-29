import OMAReductions.R_oeis_a261177_R1_H1_R1

/-!
Delacorte upper bounds, sides 9 through 13. Credit @Magicalliuning, AI-assisted.
The score and attaining boards are from the contest and the existing A261177
reductions. Earlier coprime / Hungarian searches include Ho2ru (root note
1614543) and Loungeless. The square symmetry criterion is from our
simultaneous-symmetry work. Only its easy transport direction is needed.
Here the universal upper bound is reduced in both directions to integral
assignment covers on canonical injections of the composite labels.

The duality lemma is the classical Hall proof with signed integer prices.
See also LinialBerge.integralAssignmentDuality in the OMA library. We prove
the rectangular-index version below without assuming bounded entries.
-/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2
open Finset
open scoped Classical

theorem prices {P R : Type} [Fintype P] [Fintype R] (e : P ≃ R) (w : P → R → ℤ) :
    ∃ (u : P → ℤ) (v : R → ℤ) (f : P ≃ R),
      (∀ i j, w i j ≤ u i + v j) ∧
      (∑ i, u i) + (∑ j, v j) = ∑ i, w i (f i) := by
  let covers (a : ℤ) := ∃ (u : P → ℤ) (v : R → ℤ),
    (∀ i j, w i j ≤ u i + v j) ∧ (∑ i, u i) + (∑ j, v j) = a
  have low : ∃ b, ∀ a, covers a → b ≤ a := by
    refine ⟨∑ i, w i (e i), ?_⟩
    rintro _ ⟨u,v,h,rfl⟩
    rw [← Equiv.sum_comp e v, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => h i _)
  have init : ∃ a, covers a := by
    let u := fun i => ∑ j, |w i j|
    refine ⟨_,u,fun _ => 0,?_,rfl⟩
    intro i j
    rw [add_zero]
    exact (le_abs_self _).trans (single_le_sum (f:=fun j => |w i j|)
      (fun j _ => abs_nonneg _) (mem_univ j))
  obtain ⟨a,⟨u,v,h,eq⟩,best⟩ := Int.exists_least_of_bdd low init
  let t (i : P) := univ.filter (fun j => w i j = u i + v j)
  have hall (s : Finset P) : s.card ≤ (s.biUnion t).card := by
    let b := s.biUnion t
    let u' := fun i => u i - (if i ∈ s then (1:ℤ) else 0)
    let v' := fun j => v j + (if j ∈ b then (1:ℤ) else 0)
    have ok (i j) : w i j ≤ u' i + v' j := by
      have p := h i j
      have q : i ∈ s → j ∉ b → w i j ≠ u i + v j :=
        fun hi hj hit => hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)
      unfold u' v'
      by_cases hi : i ∈ s
      · by_cases hj : j ∈ b
        · rw [if_pos hi,if_pos hj]; linarith
        · have strict := lt_of_le_of_ne p (q hi hj)
          rw [if_pos hi,if_neg hj]; omega
      · rw [if_neg hi]; split <;> linarith
    have bnd := best _ ⟨u',v',ok,rfl⟩
    have ind {X : Type} [Fintype X] (f : Finset X) :
        (∑ i : X, if i ∈ f then (1:ℤ) else 0) = f.card := by
      rw [← sum_filter]; simp
    unfold u' v' at bnd
    rw [sum_sub_distrib,sum_add_distrib,ind,ind] at bnd
    change s.card ≤ b.card
    omega
  obtain ⟨f,hf,tight⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,Fintype.card_congr e⟩)
  refine ⟨u,v,g,h,?_⟩
  rw [← Equiv.sum_comp g v, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (mem_filter.mp (tight i)).2.symm)

theorem pay {P R : Type} [Fintype P] [Fintype R] {w : P → R → ℤ}
    {u : P → ℤ} {v : R → ℤ} (f : P ≃ R) (p : ∀ i j, w i j ≤ u i + v j) :
    (∑ i, w i (f i)) ≤ (∑ i, u i) + (∑ j, v j) := by
  rw [← Equiv.sum_comp f v, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => p i _)

section Core
variable {I S : Type} [Fintype I] [Fintype S]
  (C : I → Prop) [DecidablePred C] (W : I → I → ℤ) (D : S → S → ℤ)

theorem expandPairs (q : I ≃ S) (sym : ∀ i j, W i j = W j i)
    (ds : ∀ i j, D i j = D j i) (dz : ∀ i, D i i = 0)
    (ind : ∀ i j, ¬C i → ¬C j → i ≠ j → W i j = 1) :
    (∑ i, ∑ j, W i j * D (q i) (q j)) =
      (∑ s, ∑ t, D s t) +
      (∑ i : {i // C i}, ∑ j : {i // C i}, (W i j - 1) * D (q i) (q j)) +
      2 * (∑ i : {i // ¬ C i}, ∑ j : {i // C i}, (W i j - 1) * D (q i) (q j)) := by
  let B (i j : I) := (W i j - 1) * D (q i) (q j)
  have sp (u : I → ℤ) : (∑ i, u i) =
      (∑ i : {i // C i}, u i) + ∑ i : {i // ¬ C i}, u i := by
    rw [← Equiv.sum_comp (Equiv.sumCompl C) u,Fintype.sum_sum_type]
    rfl
  have zero (i j : {i // ¬ C i}) : B i j = 0 := by
    by_cases e : i.val = j.val
    · simp [B,e,dz]
    simp [B,ind _ _ i.property j.property e]
  have flip : (∑ i : {i // C i}, ∑ j : {i // ¬ C i}, B i j) =
      ∑ j : {i // ¬ C i}, ∑ i : {i // C i}, B j i := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
    unfold B
    rw [sym i j,ds (q i) (q j)]
  have total : (∑ i, ∑ j, D (q i) (q j)) = ∑ s, ∑ t, D s t := by
    rw [← Equiv.sum_comp q (fun s => ∑ t, D s t)]
    exact sum_congr rfl (fun i _ => Equiv.sum_comp q (D (q i)))
  have part (i j : I) : W i j * D (q i) (q j) = D (q i) (q j) + B i j := by
    unfold B; ring
  simp only [part,sum_add_distrib,total]
  have inner (i : I) := sp (B i)
  rw [sp (fun i => ∑ j, B i j)]
  simp only [inner,sum_add_distrib,zero,sum_const_zero,flip]
  unfold B; ring

omit [Fintype S] in
theorem transport (q : I ≃ S) (g : Equiv.Perm I) (h : Equiv.Perm S)
    (a : ∀ i j, i ≠ j → W (g i) (g j) = W i j) (b : ∀ s t, D (h s) (h t) = D s t)
    (z : ∀ s, D s s = 0) :
    (∑ i, ∑ j, W i j * D (h (q (g i))) (h (q (g j)))) = ∑ i, ∑ j, W i j * D (q i) (q j) := by
  rw [← Equiv.sum_comp g (fun i => ∑ j, W i j * D (q i) (q j))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp g (fun j => W (g i) j * D (q (g i)) (q j))]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases e : i = j
  · subst j; simp [z]
  rw [a _ _ e,b]
end Core
section Reduction
variable {I S Z : Type} [Fintype I] [Fintype S] [DecidableEq S] [LinearOrder Z]

theorem decompose (e : I ≃ S) (C : I → Prop) [DecidablePred C] (W : I → I → ℤ) (D : S → S → ℤ)
    (key : ({i // C i} → S) → Z) (L : ℤ)
    (sym : ∀ i j, W i j = W j i)
    (ds : ∀ i j, D i j = D j i) (dz : ∀ i, D i i = 0)
    (ind : ∀ i j, ¬C i → ¬C j → i ≠ j → W i j = 1) :
    (∀ q : I ≃ S, (∑ i, ∑ j, W i j * D (q i) (q j)) < L) ↔
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      ∃ (u : {i // ¬C i} → ℤ) (v : R → ℤ),
        (∀ i s, (∑ j : {j // C j}, (W i.val j.val - 1) * D s.val (x j)) ≤ u i + v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, u i) + ∑ s, v s) < L := by
  constructor
  · intro all x inj _
    let R := {s // s ∉ Set.range x}
    let P := {i // ¬ C i}
    let a := Equiv.ofInjective x inj
    have sizes : Fintype.card P = Fintype.card R := by
      have h := Fintype.card_congr a
      have h' := Fintype.card_congr e
      unfold P R
      rw [Fintype.card_subtype_compl C, Fintype.card_subtype_compl (fun s => s ∈ Set.range x)]
      exact congrArg₂ Nat.sub h' h
    let w (i : P) (s : R) := ∑ j : {j // C j}, (W i.val j.val - 1) * D s.val (x j)
    obtain ⟨u,v,f,feas,eq⟩ := prices (Fintype.equivOfCardEq sizes) w
    let q := (Equiv.sumCompl C).symm.trans
      ((Equiv.sumCongr a f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
    have qc (i : {i // C i}) : q i.val = x i := by
      rw [show i.val = Equiv.sumCompl C (.inl i) from rfl]
      unfold q
      rw [Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    have qp (i : P) : q i.val = (f i).val := by
      rw [show i.val = Equiv.sumCompl C (.inr i) from rfl]
      unfold q
      rw [Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    have cap := all q
    rw [expandPairs C W D q sym ds dz ind] at cap
    refine ⟨u,v,feas,?_⟩
    rw [eq]
    simp only [qc,qp] at cap
    exact cap
  · intro covers p
    let score := fun q : I ≃ S => ∑ i, ∑ j, W i j * D (q i) (q j)
    let core := fun (q : I ≃ S) (i : {i // C i}) => q i.val
    let same := univ.filter (fun q : I ≃ S => score q = score p)
    have mem (q) : q ∈ same ↔ score q = score p := by simp [same]
    obtain ⟨q,hq,least⟩ := exists_min_image same (fun q => key (core q)) ⟨p,(mem p).mpr rfl⟩
    have eq := (mem q).mp hq
    have norm (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S)
        (a : ∀ i j, i ≠ j → W (g i) (g j) = W i j)
        (b : ∀ i j, D (h i) (h j) = D i j)
        (r : ∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (core q j)) :
        key (core q) ≤ key y := by
      let q' := (g.trans q).trans h
      have sameScore : score q' = score p := (transport W D q g h a b dz).trans eq
      have agree : core q' = y := by
        funext i
        obtain ⟨j,t,hj⟩ := r i
        change h (q (g i.val)) = _
        rw [t,hj]
      rw [← agree]
      exact least q' ((mem q').mpr sameScore)
    have inj : Function.Injective (core q) := fun _ _ t => Subtype.ext (q.injective t)
    obtain ⟨u,v,feas,bound⟩ := covers (core q) inj norm
    have h (i : I) : ¬ C i ↔ q i ∉ Set.range (core q) := by
      constructor
      · rintro hi ⟨j,hj⟩
        exact hi ((q.injective hj : j.val = i) ▸ j.property)
      · intro hi hci
        exact hi ⟨⟨i,hci⟩,rfl⟩
    let f := Equiv.subtypeEquiv (p:=fun i => ¬ C i) (q:=fun s => s ∉ Set.range (core q)) q h
    have sc := pay f feas
    change score p < _
    rw [← eq]
    unfold score
    rw [expandPairs C W D q sym ds dz ind]
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left sc (by norm_num : (0:ℤ) ≤ 2)) _) bound
end Reduction

open OMA.S_oeis_a261177

theorem undo (n T : ℕ) (σ : Equiv.Perm (Fin n × Fin n)) :
    let q : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
    let W (i j : Fin (n*n)) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : Fin n × Fin n) : ℤ :=
      ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    val n (fun s => (finProdFinEquiv (σ s)).val+1) ≤ T ↔
      (∑ i, ∑ j, W i j * D (q i) (q j)) < 2*((T:ℤ)+1) := by
  intro q W D
  let b := fun s => (finProdFinEquiv (σ s)).val+1
  let total : ℕ := ∑ s, ∑ t, Nat.gcd (b s) (b t) * (D s t).toNat
  have same : (total : ℤ) = ∑ i, ∑ j, W i j * D (q i) (q j) := by
    have inv (i) : b (q i) = i.val + 1 := by simp only [b,q,Equiv.trans_apply,Equiv.apply_symm_apply]
    have pos (s t) : 0 ≤ D s t := add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold total
    simp only [Nat.cast_sum,Nat.cast_mul,Int.toNat_of_nonneg (pos _ _)]
    rw [← Equiv.sum_comp q (fun s => ∑ t, (Nat.gcd (b s) (b t) : ℤ) * D s t)]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← Equiv.sum_comp q (fun t => (Nat.gcd (b (q i)) (b t) : ℤ) * D (q i) t)]
    simp only [inv,W]
  rw [← same]
  change total / 2 ≤ T ↔ _
  omega

set_option maxHeartbeats 300000 in
theorem records (n T : ℕ) :
    (∀ σ : Equiv.Perm (Fin n × Fin n),
      val n (fun p => (finProdFinEquiv (σ p)).val + 1) ≤ T) ↔
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      ∃ (u : {i // ¬C i} → ℤ) (v : R → ℤ),
        (∀ i s, (∑ j : {j // C j}, (W i.val j.val - 1) * D s.val (x j)) ≤ u i + v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1) := by
  let C (i : Fin (n*n)) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let W (i j : Fin (n*n)) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : Fin n × Fin n) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let key := fun x : {i // C i} → Fin n × Fin n => toLex (fun i => finProdFinEquiv (x i))
  have independent (i j) (a : ¬ C i) (b : ¬ C j) (ij : i ≠ j) : W i j = 1 := by
    rcases not_not.mp a with a|a
    · simp [W,a]
    rcases not_not.mp b with b|b
    · simp [W,b]
    have ne : i.val+1 ≠ j.val+1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w : Nat.gcd (i.val+1) (j.val+1) = 1 := (Nat.coprime_primes a b).mpr ne
    simp [W,w]
  have criterion := decompose finProdFinEquiv.symm C W D key (2*((T:ℤ)+1))
    (fun i j => by unfold W; rw [Nat.gcd_comm])
    (fun s t => by unfold D; ring) (fun s => by simp [D]) independent
  suffices u : (∀ σ : Equiv.Perm (Fin n × Fin n),
      val n (fun p => (finProdFinEquiv (σ p)).val + 1) ≤ T) ↔
        ∀ q : Fin (n*n) ≃ Fin n × Fin n, (∑ i, ∑ j, W i j * D (q i) (q j)) < 2*((T:ℤ)+1) by
    exact u.trans criterion
  constructor
  · intro p q
    let σ := q.symm.trans finProdFinEquiv.symm
    have qeq : finProdFinEquiv.symm.trans σ.symm = q := by
      apply Equiv.ext; intro i
      change q (finProdFinEquiv (finProdFinEquiv.symm i)) = q i
      rw [Equiv.apply_symm_apply]
    have u := (undo n T σ).mp (p σ)
    change (∑ i, ∑ j, W i j * D ((finProdFinEquiv.symm.trans σ.symm) i)
      ((finProdFinEquiv.symm.trans σ.symm) j)) < _ at u
    rwa [qeq] at u
  · exact fun p σ => (undo n T σ).mpr (p _)

def H1 : Prop := ∀ n : ℕ, (n = 9) →
    let T := ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      ∃ (u : {i // ¬C i} → ℤ) (v : R → ℤ),
        (∀ i s, (∑ j : {j // C j}, (W i.val j.val - 1) * D s.val (x j)) ≤ u i + v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1)

def H2 : Prop := ∀ n : ℕ, (n = 10 ∨ n = 11) →
    let T := ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      ∃ (u : {i // ¬C i} → ℤ) (v : R → ℤ),
        (∀ i s, (∑ j : {j // C j}, (W i.val j.val - 1) * D s.val (x j)) ≤ u i + v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1)

def H3 : Prop := ∀ n : ℕ, (n = 12 ∨ n = 13) →
    let T := ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      ∃ (u : {i // ¬C i} → ℤ) (v : R → ℤ),
        (∀ i s, (∑ j : {j // C j}, (W i.val j.val - 1) * D s.val (x j)) ≤ u i + v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1.H4 := by
  intro a b c n lo hi
  apply (records n _).mpr
  rcases (show n = 9 ∨ (n = 10 ∨ n = 11) ∨ (n = 12 ∨ n = 13) by omega) with u|u|u
  · exact a n u
  · exact b n u
  · exact c n u
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2
