import OMAReductions.R_mo_149560_R1

-- Reduction mo-149560.R1.H1.R1 of step mo-149560.R1.H1
-- Credit: @para1lel

/-!
For a nonzero z the normalized value W(j,z) is the prefix polynomial at z
divided by the power of z about to be appended. A trial b has root z precisely
when W(j,z) = -b. A finite set of witnesses bounds the alphabet automatically.
Irreducibility ensures that eventually the accepted candidate avoids every
witness, since it has higher degree than any fixed earlier trial.

Near a future rejection the recursion W(j,z)=z W(j+1,z)-a(j) leaves only
finitely many possibilities. Sample at rejections of one exceptional root to
allow it arbitrarily large gaps. Pigeonholing all coordinates then gives an
exact repetition, and greedy minimality propagates it forever.
The two arithmetic hypotheses are open. No root of unity assumption is made.
-/
namespace OMA.R_mo_149560_R1_H1_R1
open Polynomial Set Filter OMA.S_mo_149560

/-- All sufficiently late rejected candidates are covered by a finite family of
nonzero roots, each of which occurs in rejections arbitrarily late. -/
def H1 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → P.Monic → Irreducible (P.map (Int.castRingHom ℚ)) →
    ∀ a : ℕ → ℕ,
      (∀ j, 0 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) →
      (∀ N, ∃ j ≥ N, a j = 1) → (∀ N, ∃ j ≥ N, 1 < a j) →
      let W := fun (j : ℕ) (z : ℂ) => aeval z (partialPolynomial P a j) / z^(P.natDegree+j+1)
      ∃ (S : Finset ℂ) (N : ℕ),
        (∀ z ∈ S, z ≠ 0 ∧ ∀ L, ∃ j ≥ L, ∃ b : ℕ, 0 < b ∧ b < a j ∧ W j z = -(b:ℂ)) ∧
        ∀ j ≥ N, ∀ b : ℕ, 0 < b → b < a j → ∃ z ∈ S, W j z = -(b:ℂ)

/-- At most one recurrent nonzero root of rejected trials may have arbitrarily
large gaps. The gap bound for other roots can depend on the root. -/
def H2 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → P.Monic → Irreducible (P.map (Int.castRingHom ℚ)) →
    ∀ a : ℕ → ℕ,
      (∀ j, 0 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) →
      (∀ N, ∃ j ≥ N, a j = 1) → (∀ N, ∃ j ≥ N, 1 < a j) →
      let hit := fun (j : ℕ) (z : ℂ) => ∃ b : ℕ, 0 < b ∧ b < a j ∧
        aeval z (partialPolynomial P a j) / z^(P.natDegree+j+1) = -(b:ℂ)
      ∃ z₀ : ℂ, ∀ z : ℂ, z ≠ 0 → z ≠ z₀ → (∀ L, ∃ j ≥ L, hit j z) →
        ∃ B : ℕ, ∀ j : ℕ, ∃ k ≤ B, hit (j+k) z

/-- Each root can exclude only one candidate at a given time. -/
theorem alphabet {S : Finset ℂ} {w : ℂ → ℂ} {a : ℕ}
    (h : ∀ b : ℕ, 0 < b → b < a → ∃ z ∈ S, w z = -(b:ℂ)) : a ≤ S.card + 1 := by
  classical
  have hh (b : ℕ) (hb : b ∈ Finset.Ico 1 a) : ∃ z ∈ S, w z = -(b:ℂ) :=
    h b (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2
  choose! f hf he using hh
  have le : (Finset.Ico 1 a).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f (fun b hb => hf b hb)
    intro b hb c hc eq
    have e := he b hb
    rw [eq,he c hc,neg_inj] at e
    exact_mod_cast e.symm
  rw [Nat.card_Ico] at le
  omega

/-- If a root will block a trial within B steps, its present normalized
value lies in a finite set. Work backwards from that future trial. -/
theorem futureValues {w : ℕ → ℂ} {z : ℂ} {a : ℕ → ℕ} {N M : ℕ}
    (step : ∀ j, w j = z*w (j+1) - (a j:ℂ)) (bound : ∀ j ≥ N, a j ≤ M)
    (B : ℕ) :
    ∃ V : Set ℂ, V.Finite ∧ ∀ j ≥ N,
      (∃ k ≤ B, ∃ b : ℕ, 0 < b ∧ b < a (j+k) ∧ w (j+k) = -(b:ℂ)) → w j ∈ V := by
  let U := (fun b : ℕ => -(b:ℂ)) '' Iic M
  have fu : U.Finite := (finite_Iic M).image _
  have now (j : ℕ) (hj : j ≥ N)
      (h : ∃ b : ℕ, 0 < b ∧ b < a j ∧ w j = -(b:ℂ)) : w j ∈ U := by
    obtain ⟨b,_,lt,eq⟩ := h
    exact ⟨b,lt.le.trans (bound j hj),eq.symm⟩
  induction B with
  | zero =>
    refine ⟨U,fu,fun j hj h => now j hj ?_⟩
    simpa using h
  | succ B ih =>
    obtain ⟨V,fv,mem⟩ := ih
    refine ⟨U ∪ image2 (fun v d => z*v+d) V U,fu.union (fv.image2 _ fu),?_⟩
    rintro j hj ⟨k,hk,h⟩
    cases k with
    | zero => exact Or.inl (now j hj h)
    | succ k =>
      apply Or.inr
      refine ⟨w (j+1),mem _ (by omega) ⟨k,by omega,?_⟩,-(a j:ℂ),⟨a j,bound j hj,rfl⟩,?_⟩
      · rwa [show j+1+k = j+k.succ by omega]
      · simpa [sub_eq_add_neg] using (step j).symm

/-- Pigeonhole the vector only at hits of the exceptional root, or at all
late indices if it is absent. No bounded gap assumption is used for it. -/
theorem repeatState {S : Finset ℂ} {W : ℕ → ℂ → ℂ} {a : ℕ → ℕ} {N : ℕ}
    (step : ∀ z ∈ S, ∀ j, W j z = z*W (j+1) z - (a j:ℂ))
    (cover : ∀ j ≥ N, ∀ b : ℕ, 0 < b → b < a j → ∃ z ∈ S, W j z = -(b:ℂ))
    (z₀ : ℂ)
    (recurs : z₀ ∈ S → ∀ L, ∃ j ≥ L, ∃ b : ℕ, 0 < b ∧ b < a j ∧ W j z₀ = -(b:ℂ))
    (returns : ∀ z ∈ S, z ≠ z₀ → ∃ B : ℕ, ∀ j : ℕ,
      ∃ k ≤ B, ∃ b : ℕ, 0 < b ∧ b < a (j+k) ∧ W (j+k) z = -(b:ℂ)) :
    ∃ i ≥ N, ∃ j > i, ∀ z ∈ S, W i z = W j z := by
  classical
  have bound (j) (hj : j ≥ N) : a j ≤ S.card+1 := alphabet (cover j hj)
  let I := {j : ℕ | j ≥ N ∧ (z₀ ∈ S → ∃ b : ℕ, 0 < b ∧ b < a j ∧ W j z₀ = -(b:ℂ))}
  have inf : I.Infinite := by
    apply infinite_of_not_bddAbove
    rintro ⟨m,hm⟩
    by_cases h : z₀ ∈ S
    · obtain ⟨j,hj,hb⟩ := recurs h (N+m+1)
      have hl : j ≤ m := hm (show j ∈ I from ⟨by omega,fun _ => hb⟩)
      omega
    · have hl : N+m+1 ≤ m := hm (show N+m+1 ∈ I from ⟨by omega,fun x => (h x).elim⟩)
      omega
  have coord (z : S) : ∃ V : Set ℂ, V.Finite ∧ ∀ j ∈ I, W j z ∈ V := by
    obtain ⟨B,hB⟩ : ∃ B : ℕ, ∀ j ∈ I,
        ∃ k ≤ B, ∃ b : ℕ, 0 < b ∧ b < a (j+k) ∧ W (j+k) z = -(b:ℂ) := by
      by_cases hz : (z:ℂ) = z₀
      · refine ⟨0,fun j hj => ⟨0,le_rfl,?_⟩⟩
        rw [hz]
        exact hj.2 (hz ▸ z.property)
      · obtain ⟨B,hB⟩ := returns _ z.property hz
        exact ⟨B,fun j _ => hB j⟩
    obtain ⟨V,hv,mem⟩ := futureValues (w:=fun j => W j z) (step _ z.property) bound B
    exact ⟨V,hv,fun j hj => mem j hj.1 (hB j hj)⟩
  choose V vf vm using coord
  have maps : MapsTo (fun j (z : S) => W j z) I {f | ∀ z, f z ∈ V z} :=
    fun j hj z => vm z j hj
  obtain ⟨i,hi,j,hj,ne,eq⟩ := inf.exists_ne_map_eq_of_mapsTo maps (Finite.pi' vf)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,hi.1,j,lt,fun z hz => congrFun eq ⟨z,hz⟩⟩
  · exact ⟨j,hj.1,i,gt,fun z hz => congrFun eq.symm ⟨z,hz⟩⟩

theorem sameTail {S : Finset ℂ} {W : ℕ → ℂ → ℂ} {a : ℕ → ℕ} {N : ℕ}
    (pos : ∀ j, 0 < a j) (nz : ∀ z ∈ S, z ≠ 0)
    (step : ∀ z ∈ S, ∀ j, W j z = z*W (j+1) z - (a j:ℂ))
    (cover : ∀ j ≥ N, ∀ b : ℕ, 0 < b → b < a j → ∃ z ∈ S, W j z = -(b:ℂ))
    (avoid : ∀ j ≥ N, ∀ z ∈ S, W j z ≠ -(a j:ℂ))
    {i j : ℕ} (hi : N ≤ i) (lt : i < j) (eq : ∀ z ∈ S, W i z = W j z) :
    ∃ N k : ℕ, 0 < k ∧ ∀ t ≥ N, a (t+k) = a t := by
  have cmp (x y : ℕ) (hx : N ≤ x) (hy : N ≤ y) (e : ∀ z ∈ S, W x z = W y z) :
      a x ≤ a y := by
    by_contra! h
    obtain ⟨z,hz,he⟩ := cover x hx (a y) (pos _) h
    exact avoid y hy z hz ((e z hz).symm.trans he)
  let k := j-i
  refine ⟨i,k,by unfold k; omega,?_⟩
  have rep (t : ℕ) (ht : i ≤ t) : ∀ z ∈ S, W t z = W (t+k) z := by
    induction t,ht using Nat.le_induction with
    | base => rwa [show i+k=j by unfold k; omega]
    | succ t ht ih =>
      have e := le_antisymm (cmp t (t+k) (by omega) (by omega) ih)
        (cmp (t+k) t (by omega) (by omega) (fun z hz => (ih z hz).symm))
      intro z hz
      have w := ih z hz
      rw [step z hz t,step z hz (t+k),e,sub_left_inj] at w
      rw [show t.succ+k=t+k+1 by omega]
      exact mul_left_cancel₀ (nz z hz) w
  intro t ht
  exact le_antisymm (cmp _ _ (by omega) (by omega) (fun z hz => (rep t ht z hz).symm))
    (cmp _ _ (by omega) (by omega) (rep t ht))

theorem extend (P : ℤ[X]) (a : ℕ → ℕ) (j : ℕ) :
    partialPolynomial P a (j+1) = partialPolynomial P a j +
      C (a j:ℚ)*X^(P.natDegree+j+1) := by
  rw [partialPolynomial,Finset.sum_range_succ,partialPolynomial]
  exact (add_assoc _ _ _).symm

theorem trialDegree {P : ℤ[X]} {a : ℕ → ℕ} (pos : ∀ j, 0 < a j)
    (j b : ℕ) (hb : 0 < b) :
    (partialPolynomial P a j + C (b:ℚ)*X^(P.natDegree+j+1)).natDegree =
      P.natDegree+j+1 := by
  have deg (k : ℕ) : (partialPolynomial P a k).natDegree ≤ P.natDegree+k := by
    induction k with
    | zero => simpa [partialPolynomial] using (natDegree_map_le
        (f:=Int.castRingHom ℚ) (p:=P))
    | succ k ih =>
      rw [extend,OMA.R_mo_149560_R1.append_degree _ (by omega)
        (by exact_mod_cast (pos k).ne' : (a k:ℚ) ≠ 0)]
      omega
  exact OMA.R_mo_149560_R1.append_degree _ (Nat.lt_succ_of_le (deg j)) (by exact_mod_cast hb.ne')

/-- An irreducible polynomial cannot share a root with a nonzero polynomial
of lower degree, even if that root belongs to a field extension. -/
theorem exclude {U V : ℚ[X]} (ir : Irreducible U) (nv : V ≠ 0)
    (lt : V.natDegree < U.natDegree) {z : ℂ} (hv : aeval z V = 0) : aeval z U ≠ 0 := by
  have cop := ir.coprime_iff_not_dvd.mpr (fun h => lt.not_ge (natDegree_le_of_dvd h nv))
  obtain ⟨r,s,h⟩ := cop
  intro he
  have hh := congrArg (aeval z) h
  simp [he,hv] at hh

theorem hitIff (P : ℤ[X]) (a : ℕ → ℕ) (j b : ℕ) (z : ℂ) (nz : z ≠ 0) :
    aeval z (partialPolynomial P a j)/z^(P.natDegree+j+1) = -(b:ℂ) ↔
      aeval z (partialPolynomial P a j + C (b:ℚ)*X^(P.natDegree+j+1)) = 0 := by
  rw [div_eq_iff (pow_ne_zero _ nz)]
  simp [eq_neg_iff_add_eq_zero]

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_mo_149560_R1.H1 := by
  intro finiteCover gaps P h0 mon ip a greedy ones others
  obtain ⟨S,N,hS,cover⟩ := finiteCover P h0 mon ip a greedy ones others
  obtain ⟨z₀,ret⟩ := gaps P h0 mon ip a greedy ones others
  let W := fun (j : ℕ) (z : ℂ) => aeval z (partialPolynomial P a j) / z^(P.natDegree+j+1)
  have pos (j : ℕ) := (greedy j).1
  have step (z : ℂ) (hz : z ∈ S) (j : ℕ) : W j z = z*W (j+1) z - (a j:ℂ) := by
    have nz := (hS z hz).1
    unfold W
    rw [extend,map_add,map_mul,aeval_C,map_pow,aeval_X,
      show P.natDegree+(j+1)+1 = P.natDegree+j+1+1 by omega,
      pow_succ z (P.natDegree+j+1),map_natCast]
    field_simp
    ring
  have good : ∀ᶠ j in atTop, ∀ z ∈ S, W j z ≠ -(a j:ℂ) := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro z hz
    obtain ⟨nz,occ⟩ := hS z hz
    obtain ⟨i,_,b,hb,_,hit⟩ := occ 0
    have hv := (hitIff P a i b z nz).mp hit
    have deg := trialDegree (P:=P) pos i b hb
    have nonzero : partialPolynomial P a i + C (b:ℚ)*X^(P.natDegree+i+1) ≠ 0 := by
      intro eq
      rw [eq,natDegree_zero] at deg
      omega
    filter_upwards [eventually_ge_atTop (i+1)] with j hj
    intro he
    apply exclude (greedy j).2.1 nonzero _ hv
    · rw [extend]
      exact (hitIff P a j (a j) z nz).mp he
    · rw [extend,trialDegree pos j (a j) (pos j),deg]
      omega
  obtain ⟨M,hM⟩ := eventually_atTop.1 good
  have cov (j : ℕ) (hj : j ≥ max N M) : ∀ b : ℕ, 0 < b → b < a j →
      ∃ z ∈ S, W j z = -(b:ℂ) := cover j (by omega)
  obtain ⟨i,hi,j,lt,eq⟩ := repeatState step cov z₀ (fun h => (hS z₀ h).2)
    (fun z hz ne => ret z (hS z hz).1 ne (hS z hz).2)
  exact sameTail pos (fun z hz => (hS z hz).1) step cov (fun j h => hM j (by omega)) hi lt eq
end OMA.R_mo_149560_R1_H1_R1
