import OMAStatements.S_oeis_a319476

-- Credit: @ARAand
-- A319476. Separate the 64-rook computation and reduce other boards to
-- rigid paths in two directions or a distance set with redundant coverage.
-- The upper construction is the rotated grid from the OEIS problem.
-- See also reductions/oeis-a319476.R2.lean and the 49-rook gap approach
-- in ajghergich/math-is-hard, results/49-rooks/SEARCH.md.

namespace OMA.R_oeis_a319476_R3
open OMA.S_oeis_a319476

-- The finite target. The accompanying computer search is external to Lean.
def H1 : Prop := a 64 = 33

-- A common step in both coordinate directions, with no other partner
-- of k even as an unused representation of a squared distance.
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 8 → ∀ p : Equiv.Perm (Fin (n*n)),
    ∀ k e : ℕ, 0 < k → k+3 ≤ n*n → 0 < e → e ≤ k →
    (∀ i j : Fin (n*n),
      (Int.natAbs ((i.val : ℤ) - j.val) = k →
        Int.natAbs (((p i).val : ℤ) - (p j).val) = e) ∧
      (Int.natAbs (((p i).val : ℤ) - (p j).val) = k →
        Int.natAbs ((i.val : ℤ) - j.val) = e)) →
    (∀ z : ℕ, 0 < z → z < n*n →
      (k : ℤ)^2 + (z : ℤ)^2 ∈ dists (n*n) p → z = e) →
    b (n-1) - 1 ≤ (dists (n*n) p).card

-- Two distinct allowed partners for every gap except the last two.
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 8 → ∀ p : Equiv.Perm (Fin (n*n)),
    (∀ k : ℕ, 0 < k → k+3 ≤ n*n →
      ∃ e f : ℕ, 0 < e ∧ e < n*n ∧ 0 < f ∧ f < n*n ∧ e ≠ f ∧
        (k : ℤ)^2 + (e : ℤ)^2 ∈ dists (n*n) p ∧
        (k : ℤ)^2 + (f : ℤ)^2 ∈ dists (n*n) p) →
    b (n-1) - 1 ≤ (dists (n*n) p).card

theorem norm_abs (z : ℤ) : ((z.natAbs : ℤ)^2) = z^2 := by
  rw [Int.natCast_natAbs, sq_abs]

theorem actual {m : ℕ} (p : Equiv.Perm (Fin m)) (i j : Fin m) (h : i ≠ j) :
    ((Int.natAbs ((i.val : ℤ) - j.val) : ℤ)^2 +
     (Int.natAbs (((p i).val : ℤ) - (p j).val) : ℤ)^2) ∈ dists m p := by
  rw [norm_abs, norm_abs]
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨by simp,h⟩, rfl⟩

-- Injection of lower endpoints gives m-k ≤ m-e, including k > m/2.
theorem step_le {m k e : ℕ} (p : Equiv.Perm (Fin m)) (hk : k < m)
    (rigid : ∀ i j : Fin m, Int.natAbs ((i.val : ℤ) - j.val) = k →
      Int.natAbs (((p i).val : ℤ) - (p j).val) = e) : e ≤ k := by
  let x : Fin (m-k) → Fin m := fun t => ⟨t.val, by omega⟩
  let y : Fin (m-k) → Fin m := fun t => ⟨t.val+k, by omega⟩
  have ht (t : Fin (m-k)) := rigid (x t) (y t) (by simp only [x,y]; omega)
  let r : Fin (m-k) → Fin (m-e) := fun t =>
    ⟨min (p (x t)).val (p (y t)).val, by have := ht t; omega⟩
  have hinj : Function.Injective r := by
    intro u v huv
    have eq := congrArg Fin.val huv
    change min (p (x u)).val (p (y u)).val = min (p (x v)).val (p (y v)).val at eq
    have hu := ht u
    have hv := ht v
    have key : (p (x u) = p (x v) ∧ p (y u) = p (y v)) ∨
        (p (x u) = p (y v) ∧ p (y u) = p (x v)) := by
      simp only [Fin.ext_iff]
      omega
    simp only [EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, x, y] at key
    exact Fin.ext (by omega)
  have hh := Fintype.card_le_of_injective r hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  omega

-- If two partners cannot be found, one actual pair supplies the only one.
theorem cover {m : ℕ} (p : Equiv.Perm (Fin m)) (goal : Prop)
    (paths : ∀ k e : ℕ, 0 < k → k+3 ≤ m → 0 < e → e ≤ k →
      (∀ i j : Fin m,
        (Int.natAbs ((i.val : ℤ) - j.val) = k →
          Int.natAbs (((p i).val : ℤ) - (p j).val) = e) ∧
        (Int.natAbs (((p i).val : ℤ) - (p j).val) = k →
          Int.natAbs ((i.val : ℤ) - j.val) = e)) →
      (∀ z : ℕ, 0 < z → z < m →
        (k : ℤ)^2 + (z : ℤ)^2 ∈ dists m p → z = e) → goal)
    (dense : (∀ k : ℕ, 0 < k → k+3 ≤ m →
      ∃ e f : ℕ, 0 < e ∧ e < m ∧ 0 < f ∧ f < m ∧ e ≠ f ∧
        (k : ℤ)^2 + (e : ℤ)^2 ∈ dists m p ∧
        (k : ℤ)^2 + (f : ℤ)^2 ∈ dists m p) → goal) : goal := by
  by_contra fail
  apply fail
  apply dense
  intro k hk hkm
  let a₀ : Fin m := ⟨0,by omega⟩
  let a₁ : Fin m := ⟨k,by omega⟩
  have hn : a₀ ≠ a₁ := by
    intro eq
    have bad : 0 = k := congrArg Fin.val eq
    omega
  have hp := p.injective.ne hn
  let e := Int.natAbs (((p a₀).val : ℤ) - (p a₁).val)
  have he : 0 < e := by unfold e; simp only [Ne,Fin.ext_iff] at hp; omega
  have hem : e < m := by unfold e; omega
  have ha : (k : ℤ)^2 + (e : ℤ)^2 ∈ dists m p := by
    have h := actual p a₀ a₁ hn
    rw [show Int.natAbs ((a₀.val : ℤ) - a₁.val) = k by simp [a₀,a₁]] at h
    exact h
  by_cases sole : ∀ z : ℕ, 0 < z → z < m → (k : ℤ)^2 + (z : ℤ)^2 ∈ dists m p → z = e
  · have rigid (i j : Fin m) (h : Int.natAbs ((i.val : ℤ) - j.val) = k) :
        Int.natAbs (((p i).val : ℤ) - (p j).val) = e := by
      have ne : i ≠ j := by intro hi; subst j; simp at h; omega
      have pi := p.injective.ne ne
      have d := actual p i j ne
      rw [h] at d
      exact sole _ (by simp only [Ne,Fin.ext_iff] at pi; omega) (by omega) d
    exfalso
    apply fail
    refine paths k e hk hkm he (step_le p (by omega) rigid) ?_ sole
    intro i j
    refine ⟨rigid i j, ?_⟩
    intro h
    have ne : i ≠ j := by intro hi; subst j; simp at h; omega
    have d := actual p i j ne
    rw [h, add_comm] at d
    exact sole _ (by simp only [Ne,Fin.ext_iff] at ne; omega) (by omega) d
  · push Not at sole
    obtain ⟨z,hz,hm,hd,hne⟩ := sole
    exact ⟨e,z,he,hem,hz,hm,Ne.symm hne,ha,hd⟩

-- A direct upper bound, using the digit rotation (i,j) maps to (j,n-1-i).
theorem upper (n : ℕ) (hn : 1 ≤ n) : a (n*n) ≤ b (n-1)-1 := by
  let f : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let r : Equiv.Perm (Fin n × Fin n) :=
    (Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr Fin.revPerm)
  let p := f.symm.trans (r.trans f)
  have codes (v : Fin n × Fin n) : ((f v).val : ℤ) = v.2.val + (n : ℤ)*v.1.val := by
    change ((v.2.val+n*v.1.val : ℕ) : ℤ) = _
    push_cast
    rfl
  have rows (v : Fin n × Fin n) :
      ((p (f v)).val : ℤ) = (n : ℤ) - 1 - v.1.val + (n : ℤ)*v.2.val := by
    change ((f (r (f.symm (f v)))).val : ℤ) = _
    rw [f.symm_apply_apply, codes]
    change ((v.1.rev.val : ℤ) + (n : ℤ)*v.2.val) = _
    rw [Fin.val_rev]
    omega
  let B := ((Finset.range n ×ˢ Finset.range n).image
    fun t : ℕ × ℕ => t.1^2 + t.2^2)
  have bcard : b (n-1) = B.card := by
    unfold b
    rw [Nat.sub_add_cancel hn]
  have hz : 0 ∈ B := Finset.mem_image.mpr ⟨(0,0),by simp only [Finset.mem_product, Finset.mem_range]; exact ⟨hn,hn⟩,by decide⟩
  let scale := fun z : ℕ => ((n : ℤ)^2+1) * (z : ℤ)
  have sub : dists (n*n) p ⊆ (B.erase 0).image scale := by
    intro d h
    obtain ⟨⟨a₀,a₁⟩,hm,rfl⟩ := Finset.mem_image.mp h
    have hne : a₀ ≠ a₁ := (Finset.mem_filter.mp hm).2
    obtain ⟨u,rfl⟩ := f.surjective a₀
    obtain ⟨v,rfl⟩ := f.surjective a₁
    let x := (u.1.val : ℤ)-v.1.val
    let y := (u.2.val : ℤ)-v.2.val
    have hxy : x.natAbs^2+y.natAbs^2 ≠ 0 := by
      intro eq
      have hx : x.natAbs^2 = 0 := by omega
      have hy : y.natAbs^2 = 0 := by omega
      have h₁ : x = 0 := by simpa using hx
      have h₂ : y = 0 := by simpa using hy
      apply hne
      apply congrArg f
      unfold x at h₁
      unfold y at h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    refine Finset.mem_image.mpr ⟨_,Finset.mem_erase.mpr ⟨hxy,?_⟩,?_⟩
    · refine Finset.mem_image.mpr ⟨(x.natAbs,y.natAbs),?_,rfl⟩
      simp only [Finset.mem_product,Finset.mem_range]
      unfold x y
      constructor <;> omega
    · change scale _ = (((f u).val : ℤ) - (f v).val)^2 +
                         (((p (f u)).val : ℤ) - (p (f v)).val)^2
      unfold scale
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Int.natAbs_sq,Int.natAbs_sq,
          codes,codes,rows,rows]
      unfold x y
      ring
  have le : a (n*n) ≤ (dists (n*n) p).card :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  rw [bcard, ← Finset.card_erase_of_mem hz]
  exact le.trans ((Finset.card_le_card sub).trans Finset.card_image_le)

set_option maxHeartbeats 600000 in
theorem grid8 : b 7 - 1 = 33 := by decide +kernel

theorem upper64 : a 64 ≤ 33 := by
  exact (upper 8 (by decide)).trans grid8.le

-- The two remaining finite obligations for the external 64-rook verifier.
-- The theorem below does not invoke that verifier.
theorem close64
    (paths : ∀ p : Equiv.Perm (Fin 64), ∀ k e : ℕ,
      0 < k → k+3 ≤ 64 → 0 < e → e ≤ k →
      (∀ i j : Fin 64,
        (Int.natAbs ((i.val : ℤ) - j.val) = k →
          Int.natAbs (((p i).val : ℤ) - (p j).val) = e) ∧
        (Int.natAbs (((p i).val : ℤ) - (p j).val) = k →
          Int.natAbs ((i.val : ℤ) - j.val) = e)) →
      (∀ z : ℕ, 0 < z → z < 64 →
        (k : ℤ)^2 + (z : ℤ)^2 ∈ dists 64 p → z = e) → 33 ≤ (dists 64 p).card)
    (dense : ∀ p : Equiv.Perm (Fin 64), (∀ k : ℕ, 0 < k → k+3 ≤ 64 →
      ∃ e f : ℕ, 0 < e ∧ e < 64 ∧ 0 < f ∧ f < 64 ∧ e ≠ f ∧
        (k : ℤ)^2 + (e : ℤ)^2 ∈ dists 64 p ∧
        (k : ℤ)^2 + (f : ℤ)^2 ∈ dists 64 p) → 33 ≤ (dists 64 p).card) : H1 := by
  apply le_antisymm upper64
  unfold a
  apply Finset.le_min'
  intro z hz
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
  exact cover p _ (paths p) (dense p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a319476.main := by
  intro h64 paths dense n hn
  rw [pow_two]
  by_cases hn8 : n = 8
  · subst n
    exact Eq.trans (show a 64 = 33 from h64) grid8.symm
  apply le_antisymm (upper n hn)
  by_cases hn1 : n = 1
  · subst n
    exact le_of_eq_of_le (show b (1-1)-1 = 0 by decide +kernel) (Nat.zero_le _)
  unfold a
  apply Finset.le_min'
  intro z hz
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
  exact cover p _ (paths n (by omega) hn8 p) (dense n (by omega) hn8 p)

end OMA.R_oeis_a319476_R3
