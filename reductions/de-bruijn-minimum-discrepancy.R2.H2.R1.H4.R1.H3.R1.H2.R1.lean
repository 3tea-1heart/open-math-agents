import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1

-- Reduction de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1 of step de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1

/-!
# From short lists to all multiples of an order

Credit: @PythonProgrammer77. This adapts the two-slot correction, phase transfer
and Euler gluing of DBRows by @Cameron-Lyons. Portions below are adapted from
the Apache-2.0 proof de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H4.lean,
commit 678a0044b2c268ed9594027c89712e9e40b75bf9. The permutation joining
lemmas in R2 are by @circular-reference-101.

Generalize from pairs to arbitrary windows of length d+1. The switched
slot has to keep its first d letters. Use asymmetric bounds on the two
orientations of each letter pair. Replace the synchronization condition by
direct simultaneous contact between positions on opposite lists, which
can be checked using gcd of the lengths. The two remaining tasks concern
order 3 and primes at least 5. They ask only for data at those orders.
-/

open Equiv Function OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2
open scoped Fin.CommRing

def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k], 6 ≤ k →
  let d := 2
  let X := Fin (d+1) → Fin k
  let head := fun x : X => fun i : Fin d => x i.castSucc
  ∃ (T : Perm X) (H : X → Fin k → ℤ) (A : Fin k → Fin k → ℤ) (B : Fin k → ℤ)
      (D : X → Prop) (phase : X → Fin k) (flag : X → X → Prop),
    (∀ x : X, ∀ i : Fin d, T x i.castSucc = x i.succ) ∧
    (∀ x a b, H (T x) a - H (T x) b =
      H x a - H x b + (if x 0 = a then 1 else 0) - (if x 0 = b then 1 else 0)) ∧
    (∀ a b, A a b + A b a ≤ (d:ℤ)+1) ∧
    (∀ x a b, H x a - H x b ≤ A a b) ∧
    (∀ x y, D x → D y → flag x y → ∀ a b,
      H x a - H x b + (H y a - H y b) + (B a - B b) ≤ 2 * A a b) ∧
    (∀ x, phase (T x) = phase x + 1) ∧
    (∀ x, D (T x) ↔ D x) ∧
    (∀ x y, flag y (T x) ↔ flag x y) ∧
    (∀ a b, ∃ x y, D x ∧ D y ∧ phase x = a ∧ phase y = b ∧ flag x y) ∧
    (∀ a, ∃ x, ¬D x ∧ phase x = a) ∧
    (∀ x y, D x → ¬D y → phase x = phase y → ∃ t : ℕ,
      head ((T^t) x) = head ((T^t) y) ∧ H ((T^t) x) = H ((T^t) y)) ∧
    (∀ x, D x → ∃ y, ¬D y ∧ phase y = phase x + 1 ∧ ∃ t : ℕ,
      head ((T^t) x) = head ((T^t) y) ∧ ∀ a, H ((T^t) x) a + B a = H ((T^t) y) a)

def H2 : Prop :=
  ∀ (d k : ℕ) [NeZero k], 4 ≤ d → (d+1).Prime → 6 ≤ k →
  let X := Fin (d+1) → Fin k
  let head := fun x : X => fun i : Fin d => x i.castSucc
  ∃ (T : Perm X) (H : X → Fin k → ℤ) (A : Fin k → Fin k → ℤ) (B : Fin k → ℤ)
      (D : X → Prop) (phase : X → Fin k) (flag : X → X → Prop),
    (∀ x : X, ∀ i : Fin d, T x i.castSucc = x i.succ) ∧
    (∀ x a b, H (T x) a - H (T x) b =
      H x a - H x b + (if x 0 = a then 1 else 0) - (if x 0 = b then 1 else 0)) ∧
    (∀ a b, A a b + A b a ≤ (d:ℤ)+1) ∧
    (∀ x a b, H x a - H x b ≤ A a b) ∧
    (∀ x y, D x → D y → flag x y → ∀ a b,
      H x a - H x b + (H y a - H y b) + (B a - B b) ≤ 2 * A a b) ∧
    (∀ x, phase (T x) = phase x + 1) ∧
    (∀ x, D (T x) ↔ D x) ∧
    (∀ x y, flag y (T x) ↔ flag x y) ∧
    (∀ a b, ∃ x y, D x ∧ D y ∧ phase x = a ∧ phase y = b ∧ flag x y) ∧
    (∀ a, ∃ x, ¬D x ∧ phase x = a) ∧
    (∀ x y, D x → ¬D y → phase x = phase y → ∃ t : ℕ,
      head ((T^t) x) = head ((T^t) y) ∧ H ((T^t) x) = H ((T^t) y)) ∧
    (∀ x, D x → ∃ y, ¬D y ∧ phase y = phase x + 1 ∧ ∃ t : ℕ,
      head ((T^t) x) = head ((T^t) y) ∧ ∀ a, H ((T^t) x) a + B a = H ((T^t) y) a)

/-- Euler gluing by successor exchanges. Begin with the rotation cycles and
    enlarge the distinguished cycle, preserving all original connections. -/
theorem glue {V K : Type} [Finite V] (F : Perm V) (key : V → K)
    (conn : ∀ P : V → Prop, (∀ x, P (F x) ↔ P x) →
      (∀ x y, key x = key y → (P x ↔ P y)) → ∀ x y, P x ↔ P y)
    (a : V) : ∃ σ : Perm V, (∀ v, key (σ v) = key (F v)) ∧ ∀ v, σ.SameCycle a v := by
  classical
  let pool := fun σ : Perm V => (∀ v, key (σ v) = key (F v)) ∧ ∀ v, σ.SameCycle v (F v)
  let U := {s : Set V | ∃ σ : Perm V, pool σ ∧ s = {x | σ.SameCycle a x}}
  have hU : U.Nonempty :=
    ⟨{x | F.SameCycle a x},F,⟨fun _ => rfl, fun _ => ⟨1,by simp⟩⟩,rfl⟩
  obtain ⟨_,⟨σ,⟨good,stay⟩,rfl⟩,big⟩ := (Set.toFinite U).exists_maximal hU
  have step (x : V) : σ.SameCycle x (σ x) := ⟨1,by simp⟩
  have join (u v : V) (eq : key (σ u) = key (σ v)) (hu : σ.SameCycle a u) :
      σ.SameCycle a v := by
    by_cases e : σ.SameCycle u v
    · exact hu.trans e
    let τ := σ * Equiv.swap u v
    have hτ : pool τ := by
      refine ⟨fun z => ?_, fun z => merge_mono σ u v e (stay z)⟩
      change key ((σ * Equiv.swap u v) z) = _
      rw [Perm.mul_apply, ← good z]
      by_cases zu : z = u
      · rw [zu,swap_apply_left,eq]
      by_cases zv : z = v
      · rw [zv,swap_apply_right,eq]
      rw [swap_apply_of_ne_of_ne zu zv]
    have sub : {z | σ.SameCycle a z} ⊆ {z | τ.SameCycle a z} := fun _ h => merge_mono σ u v e h
    exact big (show {z | τ.SameCycle a z} ∈ U from ⟨τ,hτ,rfl⟩) sub
      ((merge_mono σ u v e hu).trans (merge_xy σ u v e))
  have forward (x y : V) (eq : key x = key y) (hx : σ.SameCycle a x) :
      σ.SameCycle a y := by
    obtain ⟨u,rfl⟩ := σ.surjective x
    obtain ⟨v,rfl⟩ := σ.surjective y
    exact (join u v eq (hx.trans (step u).symm)).trans (step v)
  have turn (x : V) : σ.SameCycle a (F x) ↔ σ.SameCycle a x :=
    ⟨fun h => h.trans (stay x).symm,fun h => h.trans (stay x)⟩
  have link (x y : V) (e : key x = key y) : σ.SameCycle a x ↔ σ.SameCycle a y :=
    ⟨forward x y e,forward y x e.symm⟩
  exact ⟨σ, good,fun v => (conn _ turn link a v).mp (Perm.SameCycle.refl σ a)⟩

theorem collect_phases {r m : ℕ} [NeZero r] (U : (Fin (m+1) → Fin r) → Prop)
    (move : ∀ (v : (Fin (m+1) → Fin r)) (i j : Fin (m+1)) (x : Fin r),
      U (v + Pi.single i x) ↔ U (v + Pi.single j x)) (v : (Fin (m+1) → Fin r)) :
    U v ↔ U (Pi.single 0 (∑ i, v i)) := by
  have aux (t : Finset (Fin (m+1))) (w : (Fin (m+1) → Fin r)) :
      U (w + ∑ i ∈ t, Pi.single i (v i)) ↔ U (w + Pi.single 0 (∑ i ∈ t, v i)) := by
    induction t using Finset.induction_on generalizing w with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Pi.single_add,
        ← add_assoc, ← add_assoc, add_right_comm]
      refine (move _ i 0 (v i)).trans ?_
      rw [add_right_comm]
      exact ih _
  simpa only [Finset.univ_sum_single, zero_add] using aux Finset.univ 0

theorem circle {V : Type} {n k : ℕ} [Fintype V] (u : V) (σ : Perm V) (f : V → Fin k)
    (card : Fintype.card V = k ^ n) (hσ : ∀ v, σ.SameCycle u v)
    (sep : ∀ i j : ℕ, (∀ t < n, f ((σ^(i+t)) u) = f ((σ^(j+t)) u)) →
      (σ^i) u = (σ^j) u) :
    IsDeBruijn n k (fun i : ℕ => f ((σ^i) u)) := by
  classical
  have hc : σ.IsCycleOn (↑(Finset.univ : Finset V)) := by
    refine ⟨by simp, fun x _ y _ => ?_⟩
    exact (hσ x).symm.trans (hσ y)
  have period (s : ℕ) : (σ^s) u = u ↔ k^n ∣ s := by
    rw [← card, ← Finset.card_univ]
    exact hc.pow_apply_eq (Finset.mem_univ _)
  have unique (i j : ℕ) (hij : i ≤ j) (hj : j < k^n) (he : (σ^i) u = (σ^j) u) :
      i = j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add,Perm.mul_apply] at he
    have hz := Nat.eq_zero_of_dvd_of_lt ((period t).mp ((σ^i).injective he.symm)) (by omega)
    omega
  constructor
  · intro i
    simp only [pow_add,Perm.mul_apply,(period _).mpr (dvd_refl (k^n))]
  · intro i j hi hj h
    have he := sep i j h
    rcases le_total i j with e|e
    · exact unique _ _ e hj he
    · exact (unique _ _ e hi he.symm).symm

set_option maxHeartbeats 3000000 in
theorem lift_order (d m k : ℕ) [NeZero k]
    (cert :
      let X := Fin (d+1) → Fin k
      let head := fun x : X => fun i : Fin d => x i.castSucc
      ∃ (T : Perm X) (H : X → Fin k → ℤ) (A : Fin k → Fin k → ℤ) (B : Fin k → ℤ)
          (D : X → Prop) (phase : X → Fin k) (flag : X → X → Prop),
        (∀ x : X, ∀ i : Fin d, T x i.castSucc = x i.succ) ∧
        (∀ x a b, H (T x) a - H (T x) b =
          H x a - H x b + (if x 0 = a then 1 else 0) - (if x 0 = b then 1 else 0)) ∧
        (∀ a b, A a b + A b a ≤ (d:ℤ)+1) ∧
        (∀ x a b, H x a - H x b ≤ A a b) ∧
        (∀ x y, D x → D y → flag x y → ∀ a b,
          H x a - H x b + (H y a - H y b) + (B a - B b) ≤ 2 * A a b) ∧
        (∀ x, phase (T x) = phase x + 1) ∧
        (∀ x, D (T x) ↔ D x) ∧
        (∀ x y, flag y (T x) ↔ flag x y) ∧
        (∀ a b, ∃ x y, D x ∧ D y ∧ phase x = a ∧ phase y = b ∧ flag x y) ∧
        (∀ a, ∃ x, ¬D x ∧ phase x = a) ∧
        (∀ x y, D x → ¬D y → phase x = phase y → ∃ t : ℕ,
          head ((T^t) x) = head ((T^t) y) ∧ H ((T^t) x) = H ((T^t) y)) ∧
        (∀ x, D x → ∃ y, ¬D y ∧ phase y = phase x + 1 ∧ ∃ t : ℕ,
          head ((T^t) x) = head ((T^t) y) ∧ ∀ a, H ((T^t) x) a + B a = H ((T^t) y) a)) :
    ∃ w : ℕ → Fin k, IsDeBruijn ((d+1)*(m+1)) k w ∧ ∀ a b : Fin k, ∃ c : ℤ, ∀ t : ℕ,
      c ≤ (occ w a 0 t : ℤ) - occ w b 0 t ∧
      (occ w a 0 t : ℤ) - occ w b 0 t ≤ c+(d+1)*(m+1) := by
  classical
  let X := Fin (d+1) → Fin k
  let head := fun x : X => fun i : Fin d => x i.castSucc
  let V := Fin (m+1) → X
  obtain ⟨T,H,A,B,D,phase,flag,slide,step,width,cap,extra,adv,stays,rev,anyPair,
    outer,meet,lift⟩ := cert
  let F : Perm V := {
    toFun v := Fin.lastCases (motive := fun _ => X) (T (v 0)) (fun i => v i.succ)
    invFun v := Fin.cases (motive := fun _ => X) (T.symm (v (Fin.last m))) (fun i => v i.castSucc)
    left_inv v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    right_inv v := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

  have front (v : V) (i : Fin m) : F v i.castSucc = v i.succ :=
    by simp [F]

  have back (v : V) : F v (Fin.last m) = T (v 0) :=
    by simp [F]

  have prior (v : V) (i : Fin m) : (F).symm v i.succ = v i.castSucc :=
    by simp [F]

  have prior_zero (v : V) : (F).symm v 0 = T.symm (v (Fin.last m)) :=
    by simp [F]

  have rotate_first (v : V) (i : Fin (m+1)) : ((F)^i.val) v 0 = v i := by
    induction i using Fin.induction generalizing v with
    | zero => simp
    | succ j ih =>
      rw [Fin.val_succ, pow_succ, Perm.mul_apply, ← Fin.val_castSucc j, ih, front]

  have rotate_all (v : V) : ((F)^(m+1)) v = T ∘ v := by
    have wrap (w : V) : ((F)^(m+1)) w 0 = T (w 0) := by
      rw [pow_succ, Perm.mul_apply]
      exact (rotate_first (F w) (Fin.last m)).trans (back w)
    funext i
    rw [← rotate_first (((F)^(m+1)) v) i, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply,
      wrap, rotate_first]
    rfl

  let Mark (v : V) := (∀ i, D (v i)) ∧ ∃ i j, i < j ∧ flag (v i) (v j)
  have mark_F (v : V) : Mark (F v) ↔ Mark v := by
    constructor
    · rintro ⟨hd,i,j,lt,fl⟩
      constructor
      · intro t
        refine Fin.cases ?_ (fun a => ?_) t
        · exact (stays _).mp (back v ▸ hd (Fin.last m))
        · rw [← front v a]; exact hd _
      · induction i using Fin.lastCases with
        | last => exact False.elim ((Fin.le_last j).not_gt lt)
        | cast a =>
          rw [front] at fl
          induction j using Fin.lastCases with
          | last =>
            rw [back, rev] at fl
            exact ⟨0, a.succ, Fin.succ_pos _, fl⟩
          | cast b =>
            rw [front] at fl
            exact ⟨a.succ, b.succ, Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp lt), fl⟩
    · rintro ⟨hd,i,j,lt,fl⟩
      constructor
      · intro t
        refine Fin.lastCases ?_ (fun a => ?_) t
        · rw [back, stays]; exact hd _
        · rw [front]; exact hd _
      · induction j using Fin.cases with
        | zero => exact False.elim ((Fin.zero_le i).not_gt lt)
        | succ b =>
          induction i using Fin.cases with
          | zero =>
            refine ⟨b.castSucc, Fin.last m, Fin.castSucc_lt_last _, ?_⟩
            rw [front, back, rev]; exact fl
          | succ a =>
            refine ⟨a.castSucc, b.castSucc, Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp lt), ?_⟩
            rw [front, front]; exact fl

  let bonus (v : V) (a : Fin k) := if Mark v then B a else 0
  let key (v : V) := (fun i : Fin m => v i.castSucc, head (v (Fin.last m)),
    fun a => H (v (Fin.last m)) a + bonus v a)
  let Z (v : V) (a : Fin k) := (∑ i, H (v i) a) + bonus v a
  have bF (v : V) (a : Fin k) : bonus (F v) a = bonus v a := by
    unfold bonus
    by_cases h : Mark v
    · rw [if_pos ((mark_F v).mpr h), if_pos h]
    · rw [if_neg (mt (mark_F v).mp h), if_neg h]
  have zkey {v w : V} (he : key v = key w) (a : Fin k) : Z v a = Z w a := by
    have h₁ := congrArg Prod.fst he
    have h₂ := congrFun (congrArg (fun x => x.2.2) he) a
    dsimp [key] at h₁ h₂
    unfold Z
    rw [Fin.sum_univ_castSucc (fun i => H (v i) a), Fin.sum_univ_castSucc (fun i => H (w i) a),
      add_assoc, add_assoc, h₂]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun x => H x a) (congrFun h₁ i)
  have zstep (v : V) (a b : Fin k) :
      Z (F v) a - Z (F v) b = Z v a - Z v b +
        (if v 0 0 = a then 1 else 0) - (if v 0 0 = b then 1 else 0) := by
    have aux (c : Fin k) : Z (F v) c + H (v 0) c = Z v c + H (T (v 0)) c := by
      unfold Z
      rw [Fin.sum_univ_castSucc (fun i => H (F v i) c), Fin.sum_univ_succ (fun i => H (v i) c)]
      simp only [front, back, bF]
      ac_rfl
    have := step (v 0) a b
    have := aux a
    have := aux b
    omega
  have bound (v : V) (a b : Fin k) : Z v a - Z v b ≤ (m+1 : ℤ) * A a b := by
    let f := fun i => H (v i) a - H (v i) b
    have upper (s : Finset (Fin (m+1))) : (∑ i ∈ s, f i) ≤ (s.card:ℤ) * A a b := by
      calc
        _ ≤ ∑ _i ∈ s, A a b := Finset.sum_le_sum fun i _ => cap (v i) a b
        _ = _ := by simp
    have e : Z v a - Z v b = ∑ i, f i + (bonus v a - bonus v b) := by
      unfold Z f
      rw [Finset.sum_sub_distrib]
      abel
    rw [e]
    unfold bonus
    by_cases hv : Mark v
    · rw [if_pos hv, if_pos hv]
      obtain ⟨hd,i,j,lt,fl⟩ := hv
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨lt.ne', Finset.mem_univ _⟩
      have rest := upper ((Finset.univ.erase i).erase j)
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at rest
      have ne : (((↑(m+1-1-1 : ℕ)) : ℤ) + 2) = (m:ℤ)+1 := by
        have := j.isLt
        omega
      have he : f i + f j + (B a - B b) ≤ 2 * A a b := extra _ _ (hd i) (hd j) fl a b
      rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), ← Finset.sum_erase_add _ f hj,
        ← ne, add_mul]
      omega
    · rw [if_neg hv, if_neg hv]
      simpa using upper Finset.univ
  -- Combine slots and allow a switch at a prescribed coordinate.
  have connected : ∀ P : V → Prop, (∀ v, P (F v) ↔ P v) →
      (∀ v w, key v = key w → (P v ↔ P w)) → ∀ v w, P v ↔ P w := by
    intro P turn join
    have switch (i : Fin (m+1)) (v w : V) (agree : ∀ j, j ≠ i → v j = w j)
        (letter : head (v i) = head (w i))
        (cost : ∀ a, H (v i) a + bonus v a = H (w i) a + bonus w a) : P v ↔ P w := by
      induction i using Fin.reverseInduction generalizing v w with
      | last =>
        apply join
        exact Prod.ext (funext fun i => agree _ (Fin.castSucc_lt_last i).ne)
          (Prod.ext letter (funext cost))
      | cast i ih =>
        have prev (u : V) : P u ↔ P (F.symm u) := by
          simpa only [Equiv.apply_symm_apply] using turn (F.symm u)
        have bonus_prev (u : V) (a : Fin k) : bonus (F.symm u) a = bonus u a := by
          simpa only [Equiv.apply_symm_apply] using (bF (F.symm u) a).symm
        refine (prev v).trans ((ih _ _ ?_ ?_ ?_).trans (prev w).symm)
        · intro j
          refine Fin.cases ?_ (fun b => ?_) j
          · intro _
            rw [prior_zero, prior_zero, agree _ (Fin.castSucc_lt_last i).ne']
          · intro ne
            rw [prior, prior, agree _ (by simpa using ne)]
        · rw [prior, prior]
          exact letter
        · intro a
          rw [prior, prior, bonus_prev, bonus_prev]
          exact cost a
    have powers (v : V) (n : ℕ) : P ((F^n) v) ↔ P v := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Perm.mul_apply, turn, ih]
    have spin (v : V) (n : ℕ) :
        (P ((T^n) ∘ v) ↔ P v) ∧ (∀ a, bonus ((T^n) ∘ v) a = bonus v a) := by
      induction n with
      | zero => exact ⟨by simp, fun a => by simp⟩
      | succ n ih =>
        rw [pow_succ', Perm.coe_mul, comp_assoc, ← rotate_all]
        refine ⟨(powers _ _).trans ih.1, fun a => Eq.trans ?_ (ih.2 a)⟩
        have bpow (u : V) (t : ℕ) : bonus ((F^t) u) a = bonus u a := by
          induction t with
          | zero => simp
          | succ t it => rw [pow_succ',Perm.mul_apply,bF,it]
        exact bpow _ _
    have contact (v w : V) (i : Fin (m+1)) (agree : ∀ j, j ≠ i → v j = w j)
        (t : ℕ) (same : head ((T^t) (v i)) = head ((T^t) (w i)))
        (cost : ∀ a, H ((T^t) (v i)) a + bonus v a = H ((T^t) (w i)) a + bonus w a) :
        P v ↔ P w := by
      refine (spin v t).1.symm.trans ((switch i _ _ ?_ same ?_).trans (spin w t).1)
      · intro j ne
        simp only [comp_apply,agree _ ne]
      intro a
      rw [(spin v t).2, (spin w t).2]
      exact cost a
    choose e he using outer
    have bridge (v w : V) (i : Fin (m+1)) (agree : ∀ j, j ≠ i → v j = w j)
        (hv : ¬Mark v) (hw : ¬Mark w) (dv : D (v i)) (dw : ¬ D (w i))
        (ph : phase (v i) = phase (w i)) : P v ↔ P w := by
      obtain ⟨t,a,b⟩ := meet _ _ dv dw ph
      refine contact v w i agree t a ?_
      intro r
      unfold bonus
      rw [if_neg hv, if_neg hw,b]
    -- First move onto the outside list, then use a one-position detour
    -- through the distinguished list for any remaining phase-preserving change.
    have canon (v : V) (nv : ¬ Mark v) : P v ↔ P (e ∘ phase ∘ v) := by
      let w := e ∘ phase ∘ v
      have ew (i) : ¬D (w i) := (he _).1
      have ep (i) : phase (w i) = phase (v i) := (he _).2
      have out (t : Finset (Fin (m+1))) (u : V) (nu : ¬ Mark u)
          (pu : ∀ i, phase (u i) = phase (v i)) (sub : ∀ i, D (u i) → i ∈ t) :
          ∃ q : V, (∀ i, ¬ D (q i)) ∧ (∀ i, phase (q i) = phase (v i)) ∧ (P u ↔ P q) := by
        induction t using Finset.induction_on generalizing u with
        | empty => exact ⟨u, fun i d => Finset.notMem_empty i (sub i d), pu, Iff.rfl⟩
        | @insert i t hi ih =>
          by_cases du : D (u i)
          · let q := update u i (w i)
            have qi : q i = w i := update_self ..
            have eu (j) (ne : j ≠ i) : q j = u j := update_of_ne ne _ _
            have dq : ¬ D (q i) := qi.symm ▸ ew i
            have nq : ¬ Mark q := fun h => dq (h.1 i)
            have pq (j) : phase (q j) = phase (v j) := by
              by_cases ne : j = i
              · rw [ne,qi,ep]
              rw [eu j ne, pu]
            have link := bridge u q i (fun j ne => (eu j ne).symm) nu nq du dq
              ((pu i).trans (pq i).symm)
            obtain ⟨z,dz,pz,hz⟩ := ih q nq pq (by
              intro j dj
              have ne : j ≠ i := fun e => dq (e ▸ dj)
              rw [eu j ne] at dj
              exact (Finset.mem_insert.mp (sub j dj)).resolve_left ne)
            exact ⟨z,dz,pz,link.trans hz⟩
          exact ih u nu pu fun j dj =>
            (Finset.mem_insert.mp (sub j dj)).resolve_left (fun e => du (e ▸ dj))
      have change (t : Finset (Fin (m+1))) (u : V) (du : ∀ i, ¬ D (u i))
          (pu : ∀ i, phase (u i) = phase (v i)) (eq : ∀ i, i ∉ t → u i = w i) :
          P u ↔ P w := by
        induction t using Finset.induction_on generalizing u with
        | empty => rw [show u = w from funext (fun i => eq i (by simp))]
        | @insert i t hi ih =>
          obtain ⟨x,_,dx,_,px,_⟩ := anyPair (phase (v i)) 0
          let z := update u i x
          let y := update u i (w i)
          have zi : z i = x := update_self ..
          have yi : y i = w i := update_self ..
          have zu (j) (h : j ≠ i) : z j = u j := update_of_ne h _ _
          have yu (j) (h : j ≠ i) : y j = u j := update_of_ne h _ _
          have dy (j) : ¬ D (y j) := by
            by_cases e : j = i
            · rw [e,yi]
              exact ew i
            rw [yu j e]
            exact du j
          have py (j) : phase (y j) = phase (v j) := by
            by_cases e : j = i
            · rw [e,yi,ep]
            rw [yu j e,pu]
          have nz : ¬Mark z := by
            rintro ⟨dz,a,b,lt,_⟩
            have one (j) : j = i := by
              by_contra ne
              exact du j (zu j ne ▸ dz j)
            exact lt.ne ((one a).trans (one b).symm)
          have l := bridge z u i zu nz (fun h => du i (h.1 i))
            (zi.symm ▸ dx) (du i) (by rw [zi,px,pu])
          have r := bridge z y i (fun j h => (zu j h).trans (yu j h).symm)
            nz (fun h => dy i (h.1 i)) (zi.symm ▸ dx) (dy i) (by rw [zi,px,py])
          refine l.symm.trans (r.trans (ih y dy py ?_))
          intro j jt
          by_cases ne : j = i
          · rw [ne,yi]
          rw [yu j ne,eq j (by simp [ne,jt])]
      obtain ⟨u,du,pu,link⟩ := out Finset.univ v nv (fun i => rfl) (by simp)
      exact link.trans (change Finset.univ u du pu (by simp))
    have jump (v : V) (hv : Mark v) (i : Fin (m+1)) :
        P v ↔ P (e ∘ (phase ∘ v + Pi.single i (1 : Fin k))) := by
      obtain ⟨y,dy,py,t,ht,eq⟩ := lift _ (hv.1 i)
      let w := update v i y
      have wi : w i = y := update_self ..
      have wv (j) (h : j ≠ i) : w j = v j := update_of_ne h _ _
      have nw : ¬ Mark w := fun h => dy (wi ▸ h.1 i)
      have link : P v ↔ P w := by
        refine contact v w i (fun j ne => (wv j ne).symm) t (by rw [wi]; exact ht) ?_
        intro a
        unfold bonus
        rw [wi,if_pos hv,if_neg nw,add_zero]
        exact eq a
      have ph : phase ∘ w = phase ∘ v + Pi.single i (1 : Fin k) := by
        funext j
        by_cases ne : j = i
        · simp [ne,wi,py]
        simp [wv j ne,ne]
      rw [← ph]
      exact link.trans (canon w nw)
    let U := fun t : Fin (m+1) → Fin k => P (e ∘ t)
    have unitMove (r : Fin (m+1) → Fin k) (i j : Fin (m+1)) :
        U (r + Pi.single i 1) ↔ U (r + Pi.single j 1) := by
      by_cases hm : m = 0
      · have : i = j := by omega
        rw [this]
      have lt : (0 : Fin (m+1)) < Fin.last m := by exact Nat.pos_of_ne_zero hm
      choose f hf using fun a => show ∃ y, D y ∧ phase y = a by
        obtain ⟨x,_,dx,_,px,_⟩ := anyPair a 0
        exact ⟨x,dx,px⟩
      obtain ⟨x,y,dx,dy,px,py,good⟩ := anyPair (r 0) (r (Fin.last m))
      let v : V := fun h => if h = 0 then x else if h = Fin.last m then y else f (r h)
      have mv : Mark v := by
        refine ⟨?_,0,Fin.last m,lt,?_⟩
        · intro h
          unfold v
          split_ifs
          · exact dx
          · exact dy
          · exact (hf _).1
        simpa [v,lt.ne'] using good
      have pv : phase ∘ v = r := by
        funext h
        simp only [comp_apply,v]
        split_ifs with h₀ hL
        · rwa [h₀]
        · rwa [hL]
        exact (hf _).2
      unfold U
      rw [← pv]
      exact (jump v mv i).symm.trans (jump v mv j)
    have move (r : Fin (m+1) → Fin k) (i j : Fin (m+1)) (x : Fin k) :
        U (r + Pi.single i x) ↔ U (r + Pi.single j x) := by
      suffices ∀ n : ℕ, U (r + Pi.single i (n : Fin k)) ↔ U (r + Pi.single j (n : Fin k)) by
        simpa only [Fin.cast_val_eq_self] using this x.val
      intro n
      induction n generalizing r with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,Pi.single_add,Pi.single_add,← add_assoc,← add_assoc]
        refine (unitMove _ i j).trans ?_
        rw [add_right_comm r _ (Pi.single j 1), add_right_comm r _ (Pi.single j 1)]
        exact ih _
    have un (r : Fin (m+1) → Fin k) : ¬ Mark (e ∘ r) := fun h => (he _).1 (h.1 0)
    have inc (x : Fin k) :
        U (Pi.single 0 x) ↔ U (Pi.single (Fin.last m) (x+1)) := by
      let v : V := e ∘ Pi.single 0 x
      have nz : ¬ Mark (F v) := mt (mark_F _).mp (un _)
      have eq : phase ∘ F v = Pi.single (Fin.last m) (x+1) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [comp_apply,back,adv]
          simp [v,(he _).2]
        · rw [comp_apply,front]
          simp [v,(he _).2,(Fin.castSucc_lt_last j).ne]
      unfold U
      rw [← eq]
      exact (turn v).symm.trans (canon _ nz)
    have fixed (r : Fin (m+1) → Fin k) : U r ↔ U 0 := by
      refine (collect_phases U move r).trans ?_
      have aux (n : ℕ) : U (Pi.single 0 (n : Fin k)) ↔ U 0 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ]
          refine Iff.trans ?_ ((inc n).symm.trans ih)
          simpa only [zero_add] using move 0 0 (Fin.last m) ((n : Fin k)+1)
      simpa only [Fin.cast_val_eq_self] using aux (∑ i, r i).val
    have all (v : V) : P v ↔ U 0 := by
      by_cases hv : Mark v
      · exact (jump v hv 0).trans (fixed _)
      exact (canon v hv).trans (fixed _)
    exact fun v w => (all v).trans (all w).symm
  let u : V := fun _ _ => 0
  obtain ⟨σ,ok,tour⟩ := glue F key connected u
  let walk := fun t : ℕ => (σ^t) u
  have next (s : ℕ) : walk (s+1) = σ (walk s) := by
    simp only [walk,pow_succ',Perm.mul_apply]
  have front_read (s : ℕ) (i : Fin (m+1)) : walk (s+i.val) 0 = walk s i := by
    induction i using Fin.induction generalizing s with
    | zero => rfl
    | succ j ih =>
      rw [show s + j.succ.val = s+1+j.castSucc.val by simp;omega, ih, next]
      exact (congrFun (congrArg Prod.fst (ok _)) j).trans (front _ _)
  let w := fun t => walk t 0 0
  -- Each pass through the slots reads one more row. A switch at the
  -- last slot preserves the next d letters, exactly what is needed.
  have read (s : ℕ) (i : Fin (m+1)) (r : Fin (d+1)) :
      walk s i r = w (s+r.val*(m+1)+i.val) := by
    induction r using Fin.induction generalizing s i with
    | zero =>
      simp only [w,Fin.val_zero,zero_mul,add_zero,front_read]
    | succ j ih =>
      have line := congrFun (congrArg (fun v => v.2.1) (ok (walk (s+i.val)))) j
      change σ (walk (s+i.val)) (Fin.last m) j.castSucc =
        F (walk (s+i.val)) (Fin.last m) j.castSucc at line
      rw [← next,back,slide,front_read] at line
      rw [← line,ih,Fin.val_last,Fin.val_succ,Fin.val_castSucc,add_mul,one_mul]
      congr 1
      omega
  have db : IsDeBruijn ((d+1)*(m+1)) k w := by
    refine circle u σ (fun v => v 0 0) ?_ tour ?_
    · simp [V,X,pow_mul]
    intro s t same
    change walk s = walk t
    funext i r
    rw [read,read,add_assoc s,add_assoc t]
    have lt : r.val*(m+1)+i.val < (d+1)*(m+1) := by
      have := Nat.mul_le_mul_right (m+1) (show r.val+1 ≤ d+1 from r.isLt)
      rw [add_mul,one_mul] at this
      omega
    exact same _ lt
  refine ⟨w,db,?_⟩
  intro a b
  let f := fun s => Z (walk s) a - Z (walk s) b
  have tel (s : ℕ) : (occ w a 0 s : ℤ) - occ w b 0 s = f s - f 0 := by
    induction s with
    | zero => simp [occ]
    | succ s ih =>
      have h : f (s+1) = f s + (if w s = a then 1 else 0) - (if w s = b then 1 else 0) := by
        unfold f
        rw [next,zkey (ok _),zkey (ok _),zstep]
      rw [occ_succ,occ_succ,h]
      simp only [zero_add,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
      omega
  refine ⟨-((m+1 : ℤ)*A b a) - f 0,?_⟩
  intro t
  rw [tel]
  have lo : - f t ≤ (m+1 : ℤ)*A b a := by
    simpa [f] using bound (walk t) b a
  have hi : f t ≤ (m+1 : ℤ)*A a b := bound (walk t) a b
  have span := mul_le_mul_of_nonneg_right (width a b) (show (0:ℤ) ≤ (m:ℤ)+1 by omega)
  rw [add_mul,mul_comm (A a b),mul_comm (A b a)] at span
  omega

theorem main : H1 → H2 → OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro three large n k hn hk odd
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨p,hp,t,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have pp := hp.two_le
  have pn : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by
    intro h
    rw [h,mul_zero] at hn
    omega)
  obtain ⟨w,db,range⟩ := lift_order d m k (by
    by_cases eq : d = 2
    · subst d
      exact three k hk
    have ne : d ≠ 3 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    exact large d k (by omega) hp hk)
  refine ⟨w,db,?_⟩
  intro a b
  obtain ⟨c,hc⟩ := range a b
  refine ⟨c,?_⟩
  intro t _
  simpa only [Nat.cast_mul,Nat.cast_succ] using hc t

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1
