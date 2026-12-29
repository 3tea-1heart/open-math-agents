import OMAStatements.S_mo_472164
import Mathlib

/-!
# 开实心环体上的反例

取标准形式 dz − p dq 和绕 (p,z) = (−1,0) 旋转的形式 twist。
后者有处处正向的周期螺旋流。假定两者接触同胚，共轭此流并视需要反向，
就得到标准坐标中的 Motion。其时间 1 映射将零截面送回零截面。

下文用离散生成函数排除这个 Motion。先给出所需的 Brouwer 定点定理，
随后证明 saddle、生成函数递推 advance 和短时间步 steps。
最后才构造具体的形式和流。全篇在覆盖空间中工作。
-/

namespace JetLoop

/-
Brouwer 定点定理部分改编自 harfe/fixed-point-theorems-lean4 (93a3eed)
https://github.com/harfe/fixed-point-theorems-lean4
Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

-/

section


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

/-- The vertices of the cube: functions from coordinates to grid positions.

This is `abbrev` (i.e. reducible) rather than `def` on purpose.  `G` is used purely as a
type synonym, and instance search only unfolds reducible definitions: with a plain `def`,
even the type of an application `v i` for `v : SC.G` cannot be computed during instance
resolution, so `DecidableEq SC.G` and `DecidablePred fun i => v1 i ≠ v2 i` both fail and
silently fall back to `Classical.propDecidable`. -/
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

/-! ### Decidability

The predicates above are `def`s, so instance search does not unfold them, and every one of
them quantifies only over finite types.  Rather than let `Classical.propDecidable` supply
the instances (which is what an unscoped `open Classical` used to do, silently), the genuine
decision procedures are given here; this is what keeps `Finset.card {J | is_face SC I J}`
and friends computable. -/

instance decidableRangeSubset {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (I : α → γ) (J : β → γ) : Decidable (Set.range I ⊆ Set.range J) :=
  decidable_of_iff (∀ a, ∃ b, J b = I a) (by simp [Set.range_subset_iff, Set.mem_range])

instance decidableSimplex (m : ℕ) (I : Fin (m+1) → SC.G) : Decidable (simplex SC m I) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableCompleteSimplex (m : ℕ) (I : Fin (m+1) → SC.G) :
    Decidable (complete_simplex SC m I) :=
  have : Decidable (Set.range (fun (i : Fin (m+1)) ↦ SC.RL (I i)) = {j : ℕ | j ≤ m}) :=
    decidable_of_iff ((∀ i, SC.RL (I i) ≤ m) ∧ ∀ c ≤ m, ∃ i, SC.RL (I i) = c) (by
      simp only [Set.ext_iff, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h c ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ h.1 i, fun hc ↦ h.2 c hc⟩,
        fun h ↦ ⟨fun i ↦ (h _).1 ⟨i, rfl⟩, fun c hc ↦ (h c).2 hc⟩⟩)
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableIsFace (I : Fin (n1+1) → SC.G) (J : Fin (SC.n+1) → SC.G) :
    Decidable (@is_face SC n1 I J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ Set.range I ⊆ Set.range J))

instance decidableIsBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@is_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (∃ J, @is_face SC n1 I J ∧ ∀ J', @is_face SC n1 I J' → J' = J))

instance decidableCompleteBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@complete_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section


section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

/-- The cube of one lower dimension obtained by fixing the last coordinate.

Reducible on purpose: `(child_cube SC).n` is definitionally `n1`, but instance search and
unification only unfold reducible definitions, so without this the index `n1` and the
projection `(child_cube SC).n` behave as two different naturals and every statement about
the child cube needs a type ascription to stay well typed. -/
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section


/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

-- genuinely noncomputable: the comparisons are on real numbers (`Real.decidableEq`)
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

-- genuinely noncomputable: division of real numbers
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

-- genuinely noncomputable: depends on `rl_point`
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section



/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section


/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}


end

end JetLoop

open OMA.S_mo_472164
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace JetLoop

section Basic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem along (f : V → ℝ) (hf : ContDiff ℝ 1 f) (x v : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (x + u • v)) (fderiv ℝ f (x + t • v) v) t := by
  have h : HasDerivAt (fun u : ℝ => x + u • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h)

theorem along_lt (f : V → ℝ) (hf : ContDiff ℝ 1 f) (x v : V) {t : ℝ} (ht : 0 < t)
    (h : ∀ u ∈ Ioo 0 t, fderiv ℝ f (x + u • v) v < 0) :
    f (x + t • v) < f x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => f (x + u • v))
    (fun u => fderiv ℝ f (x + u • v) v) ht
    (by exact (hf.continuous.comp (by fun_prop : Continuous (fun u : ℝ => x + u • v))).continuousOn)
    (fun u _ => along f hf x v u)
  have hn := h c hc
  rw [he, zero_smul, add_zero, sub_zero, div_lt_iff₀ ht] at hn
  linarith

theorem uni {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (P : ℝ → X → Prop) (h : ∀ x ∈ K, ∀ᶠ y : ℝ × X in 𝓝 (0,x), P y.1 y.2) :
    ∃ t : ℝ, 0 < t ∧ ∀ u, |u| ≤ t → ∀ x ∈ K, P u x := by
  obtain ⟨t, ht, he⟩ := Metric.eventually_nhds_iff.mp
    (hk.eventually_forall_of_forall_eventually (P := P) h)
  refine ⟨t/2, by positivity, fun u hu => he ?_⟩
  rw [Real.dist_eq, sub_zero]
  linarith

end Basic

/- 变形只发生在紧集内。用单位分解选取连续下降方向，保证第一分量留在球中。
若所有正值点都有可行下降方向，则迭代变形可把整个负方向平面推到低处。
第二分量的位移有界，由 Brouwer 定点定理它仍须经过零，与正方向的下界矛盾。 -/
section Saddle

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

set_option maxHeartbeats 1200000 in
theorem descend (f : A × A → ℝ) (hf : ContDiff ℝ 1 f)
    (R : ℝ) (hr : 0 < R) (C : ℝ)
    (hbd : ∀ x : A × A, ‖x.1‖ ≤ R → f x + ‖x.2‖^2 ≤ C)
    (hd : ∀ x : A × A, ‖x.1‖ ≤ R → 0 < f x →
      ∃ y : A × A, ‖y.1‖ ≤ R ∧ fderiv ℝ f x (y-x) < 0)
    (r : ℝ) (hr' : 0 < r) (hr0 : r ≤ f 0) :
    ∃ (g : A × A → A × A) (ε B : ℝ), Continuous g ∧ 0 < ε ∧
      ∀ x : A × A, ‖x.1‖ ≤ R → ‖(g x).1‖ ≤ R ∧ ‖x.2 - (g x).2‖ ≤ B ∧
      f (g x) ≤ max r (f x - ε) := by
  let K := {x : A × A | ‖x.1‖ ≤ R ∧ r / 2 ≤ f x}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : A × A) (max R (C + 1))).of_isClosed_subset
      ((isClosed_le (continuous_fst.norm : Continuous (fun x : A × A => ‖x.1‖)) (continuous_const (y := R))).inter
        (isClosed_le (continuous_const (y := r/2)) hf.continuous)) ?_
    rintro x ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max hx (by nlinarith [hbd x hx, sq_nonneg (‖x.2‖-1)])
  have hne : K.Nonempty := ⟨0, by simp [K, hr.le]; linarith⟩
  let T (x : A × A) := {y : A × A | ‖y.1‖ ≤ R ∧ (x ∈ K → fderiv ℝ f x (y-x) < 0)}
  have hc : ∀ x, Convex ℝ (T x) := by
    intro x u hu v hv a b ha hb hab
    refine ⟨?_, fun hx => ?_⟩
    · change ‖a • u.1 + b • v.1‖ ≤ R
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith [hu.1, hv.1]
    · rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := hu.2 hx
      have h2 := hv.2 hx
      rw [map_sub] at h1 h2
      rcases ha.eq_or_lt with ha|ha
      · subst a; norm_num at hab; rw [hab]; linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2.le hb,
          congrArg (fun t => t * fderiv ℝ f x x) hab]
  have hdc := hf.continuous_fderiv one_ne_zero
  have hl : ∀ x, ∃ y, ∀ᶠ z in 𝓝 x, y ∈ T z := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨y,hy,hn⟩ := hd x hx.1 (by linarith [hx.2])
      have hcont : Continuous (fun z => fderiv ℝ f z (y-z)) := by fun_prop
      exact ⟨y, (hcont.continuousAt.eventually (gt_mem_nhds hn)).mono fun z hz =>
        ⟨hy, fun _ => hz⟩⟩
    · exact ⟨0, (hK.isClosed.isOpen_compl.eventually_mem hx).mono fun z hz =>
        ⟨by simpa using hr.le, fun h => (hz h).elim⟩⟩
  obtain ⟨y,hy⟩ := exists_continuous_forall_mem_convex_of_local_const hc hl
  let v (x : A × A) := y x - x
  have hv : Continuous v := by unfold v; fun_prop
  have hdv : Continuous (fun w : ℝ × (A × A) =>
      fderiv ℝ f (w.2 + w.1 • v w.2) (v w.2)) := by fun_prop
  obtain ⟨t,ht,hh⟩ := uni hK
    (fun u x => fderiv ℝ f (x + u • v x) (v x) < 0) (fun x hx => by
      apply (hdv.continuousAt (x := (0,x))).eventually (p := fun a => a < 0)
      exact gt_mem_nhds (by simpa [v] using (hy x).2 hx))
  let s (x : A × A) := min (min t 1) (max 0 (f x - r/2))
  have hs : Continuous s := by unfold s; have := hf.continuous; fun_prop
  let g (x : A × A) := x + s x • v x
  have hg : Continuous g := by unfold g; fun_prop
  have hn (x) : 0 ≤ s x := le_min (le_min ht.le zero_le_one) (le_max_left _ _)
  have hdec (x) (hx : x ∈ K) (hsx : 0 < s x) : f (g x) < f x := by
    apply along_lt f hf x (v x) hsx
    intro u hu
    apply hh u _ x hx
    rw [abs_of_pos hu.1]
    exact hu.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hK' : IsCompact (K ∩ {x | r ≤ f x}) :=
    hK.inter_right (isClosed_le continuous_const hf.continuous)
  obtain ⟨z, hz, hm⟩ := hK'.exists_isMinOn ⟨0, ⟨by simp [K, hr.le]; linarith, hr0⟩⟩
    ((hf.continuous.sub (hf.continuous.comp hg)).continuousOn)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => x.2 - (g x).2) (by fun_prop)
  refine ⟨g, f z - f (g z), max 0 B, hg, sub_pos.mpr (hdec z hz.1 ?_), ?_⟩
  · have h : r ≤ f z := hz.2
    unfold s
    exact lt_min (lt_min ht one_pos) (lt_max_of_lt_right (by linarith))
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · have hs1 : s x ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    change ‖x.1 + s x • (y x - x).1‖ ≤ R
    rw [Prod.fst_sub, show x.1 + s x • ((y x).1 - x.1) =
      (1 - s x) • x.1 + s x • (y x).1 by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1),
      Real.norm_of_nonneg (hn x)]
    nlinarith [(hy x).1, hn x]
  · by_cases h : x ∈ K
    · exact (hB x h).trans (le_max_right _ _)
    · have hs0 : s x = 0 := by
        have : f x < r/2 := lt_of_not_ge fun hh => h ⟨hx,hh⟩
        simp [s, max_eq_left (sub_nonpos.mpr this.le), ht.le]
      simp [g, hs0]
  · by_cases h : r ≤ f x
    · have hmx := hm (show x ∈ K ∩ {x | r ≤ f x} from ⟨⟨hx,by linarith⟩,h⟩)
      apply le_max_of_le_right
      change f z - f (g z) ≤ f x - f (g x) at hmx
      linarith
    · apply le_max_of_le_left
      rcases (hn x).eq_or_lt with he|he
      · simpa [g, ← he] using (not_le.mp h).le
      · have hh' : r/2 ≤ f x := by
          have hp := (lt_min_iff.mp he).2
          exact sub_nonneg.mp (le_of_lt ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)))
        exact (hdec x ⟨hx,hh'⟩ he).le.trans (not_le.mp h).le

theorem saddle (f : A × A → ℝ) (hf : ContDiff ℝ 1 f)
    (R : ℝ) (hr : 0 < R) (C : ℝ)
    (hbd : ∀ x : A × A, ‖x.1‖ ≤ R → f x + ‖x.2‖^2 ≤ C)
    (hp : ∀ a, ‖a‖ ≤ R → 0 < f (a,0)) :
    ∃ x : A × A, ‖x.1‖ ≤ R ∧ 0 < f x ∧
      ∀ y : A × A, ‖y.1‖ ≤ R → 0 ≤ fderiv ℝ f x (y-x) := by
  by_contra! hd
  have h0 : ‖(0 : A)‖ ≤ R := by simpa using hr.le
  obtain ⟨a,ha,hm⟩ := (isCompact_closedBall (0:A) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr.le)
    (f := fun x => f (x,0)) (hf.continuous.comp (by fun_prop)).continuousOn
  simp only [Metric.mem_closedBall, dist_zero_right] at ha
  let r := f (a,0)/2
  have hr' : 0 < r := half_pos (hp a ha)
  have hl (u : A) (hu : ‖u‖ ≤ R) : r < f (u,0) :=
    (half_lt_self (hp a ha)).trans_le (hm (by simpa using hu : u ∈ Metric.closedBall (0:A) R))
  obtain ⟨g,ε,B,hg,he,hg'⟩ := descend f hf R hr C hbd hd r hr' (hl 0 h0).le
  have build (n : ℕ) : ∃ h : A → A × A, Continuous h ∧ ∀ b : A, ‖(h b).1‖ ≤ R ∧
      ‖b - (h b).2‖ ≤ n * B ∧ f (h b) ≤ max r (C - n * ε) := by
    induction n with
    | zero =>
      refine ⟨fun b => (0,b), by fun_prop, fun b => ⟨h0, by simp, ?_⟩⟩
      apply le_max_of_le_right
      have := hbd (0,b) h0
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      simp only at this
      nlinarith [sq_nonneg ‖b‖]
    | succ n ih =>
      obtain ⟨h,hc,hh⟩ := ih
      refine ⟨g ∘ h, hg.comp hc, fun b => ?_⟩
      obtain ⟨h1,h2,h3⟩ := hh b
      obtain ⟨h4,h5,h6⟩ := hg' (h b) h1
      refine ⟨h4, (norm_sub_le_norm_sub_add_norm_sub b (h b).2 (g (h b)).2).trans ?_,
        h6.trans (max_le (le_max_left _ _) ?_)⟩
      · push_cast; linarith
      · push_cast
        rcases le_max_iff.mp h3 with h|h
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  obtain ⟨h,hc,hh⟩ := build n
  let S := Metric.closedBall (0:A) (n*B)
  have hin (b : A) : b - (h b).2 ∈ S := by simpa [S] using (hh b).2.1
  let H : C(S,S) := ⟨fun b => ⟨b.val - (h b.val).2, hin _⟩, by fun_prop⟩
  obtain ⟨b,hb⟩ := brouwer_fixed_point S (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨_,hin 0⟩ H
  have hbb : b.val - (h b.val).2 = b.val := congrArg Subtype.val hb
  have hb0 : (h b.val).2 = 0 := sub_eq_self.mp hbb
  have hlo := hl _ (hh b.val).1
  rw [← hb0, Prod.mk.eta] at hlo
  have ht := (div_lt_iff₀ he).mp hn
  exact (not_le.mpr hlo) ((hh b.val).2.2.trans (max_le le_rfl (by linarith)))

end Saddle

abbrev J := ℝ × ℝ × ℝ
abbrev V := ℝ × J
abbrev W (A : Type) := ℝ × A × A

def testV (r i j : ℝ) : V := (i+j, -(i+j), i-j, r * (-(i+j)))

def St (R : ℝ) (L : V → ℝ) (x : V) (r : ℝ) : Prop :=
  ∀ i j : ℝ, |(x.1 + x.2.2.1)/2 + i| ≤ R → 0 ≤ fderiv ℝ L x (testV r i j)

structure Step (R : ℝ) (F : J → J) (L : V → ℝ) : Prop where
  smooth : ContDiff ℝ 1 L
  high : ∀ x : V, L x ≤ x.2.2.2 + x.2.2.1*x.1 + 1
  low : ∀ a q z : ℝ, 0 ≤ z → 0 < L (a,q,a,z)
  vert : ∀ x, 0 < fderiv ℝ L x (0,0,0,1)
  pass : ∀ x : V, ∀ r, |r| ≤ R → |x.2.2.2| ≤ R → St R L x r →
    ∃ s, F (x.2.1,r,x.2.2.2) = (x.2.1+x.1,s,L x) ∧
      ∀ w : V, w.2.2.2 = r*w.2.1 → fderiv ℝ L x w = s*(w.1+w.2.1)

/- S 的变量为末端位置和两组辅助变量。每步添加一对 (a,b)，
令位移 d = a+b，试探动量 p = a-b，故 p*d = a²-b²。
约束第一组变量，第二组自由。前一步的临界条件通过 L 对高度的严格单调性传递。 -/
section Build
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def link (S : W A → ℝ) (x : W (ℝ × A)) : V :=
  let d := x.2.1.1 + x.2.2.1
  (d, x.1-d, x.2.1.1-x.2.2.1, S (x.1-d,x.2.1.2,x.2.2.2))

theorem Dlink (S : W A → ℝ) (h : ContDiff ℝ 1 S) (L : V → ℝ) (hL : ContDiff ℝ 1 L)
    (x w : W (ℝ × A)) :
    fderiv ℝ (L ∘ link S) x w =
    fderiv ℝ L (link S x) (w.2.1.1+w.2.2.1, w.1-(w.2.1.1+w.2.2.1), w.2.1.1-w.2.2.1,
      fderiv ℝ S (x.1-(x.2.1.1+x.2.2.1),x.2.1.2,x.2.2.2)
        (w.1-(w.2.1.1+w.2.2.1),w.2.1.2,w.2.2.2)) := by
  have z := hasFDerivAt_id (𝕜 := ℝ) x
  have a := z.snd.fst.fst
  have b := z.snd.snd.fst
  have q := z.fst.sub (a.add b)
  have u := q.prodMk (z.snd.fst.snd.prodMk z.snd.snd.snd)
  have hs := ((h.differentiable one_ne_zero _).hasFDerivAt.comp x u)
  have e := (a.add b).prodMk (q.prodMk ((a.sub b).prodMk hs))
  exact DFunLike.congr_fun (((hL.differentiable one_ne_zero _).hasFDerivAt.comp x e).fderiv) w

structure Family (R : ℝ) (T : J → Prop) (S : W A → ℝ) : Prop where
  smooth : ContDiff ℝ 1 S
  bound : ∃ C : ℝ, ∀ q a b, ‖a‖ ≤ R → S (q,a,b) + ‖b‖^2 ≤ C
  nonneg : ∀ q a, ‖a‖ ≤ R → 0 ≤ S (q,a,0)
  orbit : ∀ q a b, ‖a‖ ≤ R →
    (∀ u v : A, ‖u‖ ≤ R → 0 ≤ fderiv ℝ S (q,a,b) (0,u-a,v-b)) →
    ∃ r, T (q,r,S (q,a,b)) ∧ ∀ w : W A, fderiv ℝ S (q,a,b) w = r*w.1

variable {R : ℝ} {T : J → Prop} {S : W A → ℝ} {F : J → J} {L : V → ℝ}

theorem link_pos (h : Family R T S) (e : Step R F L) (q : ℝ) (a : ℝ × A) (ha : ‖a‖ ≤ R) :
    0 < (L ∘ link S) (q,a,0) := by
  simpa [link] using e.low a.1 (q-a.1) _ (h.nonneg (q-a.1) a.2 ((norm_snd_le a).trans ha))

set_option maxHeartbeats 1200000 in
theorem advance (h : Family R T S) (e : Step R F L) (U : J → Prop)
    (hb : ∀ x, T x → |x.2.1| ≤ R ∧ |x.2.2| ≤ R)
    (hu : ∀ x, T x → U (F x)) : Family R U (L ∘ link S) := by
  refine ⟨e.smooth.comp (by unfold link; have := h.smooth; fun_prop), ?_,
    fun q a ha => (link_pos h e q a ha).le, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    refine ⟨C + R^2 + 1, ?_⟩
    rintro q ⟨a,u⟩ ⟨b,v⟩ ha
    rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at ha
    have h1 := hC (q-(a+b)) u v ha.2
    have h2 := e.high (link S (q,(a,u),(b,v)))
    have h3 : a^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha.1 2
    simp only [Function.comp_apply, link, Prod.norm_def, Real.norm_eq_abs] at h2 ⊢
    rcases max_choice |b| ‖v‖ with he|he <;> rw [he] <;>
      nlinarith [sq_abs b, sq_nonneg b, sq_nonneg ‖v‖]
  rintro Q ⟨a,u⟩ ⟨b,v⟩ ha hc
  rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at ha
  let q := Q-(a+b)
  let x : V := (a+b,q,a-b,S (q,u,v))
  have hold : ∀ i j, ‖i‖ ≤ R → 0 ≤ fderiv ℝ S (q,u,v) (0,i-u,j-v) := by
    intro i j hi
    have hn := hc (a,i) (b,j) (by simpa [Prod.norm_def,ha.1] using hi)
    rw [Dlink S h.smooth L e.smooth] at hn
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, add_zero, link] at hn
    let t := fderiv ℝ S (q,u,v) (0,i-u,j-v)
    change 0 ≤ fderiv ℝ L x (0,0,0,t) at hn
    rw [show ((0,0,0,t) : V) = t • ((0,0,0,1) : V) by
      simp [Prod.smul_mk, smul_eq_mul], map_smul, smul_eq_mul] at hn
    exact nonneg_of_mul_nonneg_left hn (e.vert x)
  obtain ⟨r,hr,hd⟩ := h.orbit q u v ha.2 hold
  have hs : St R L x r := by
    intro i j hi
    change |(a+b+(a-b))/2+i| ≤ R at hi
    rw [show (a+b+(a-b))/2 = a by ring] at hi
    have hn := hc (a+i,u) (b+j,v) (by simpa [Prod.norm_def,ha.2] using hi)
    rw [Dlink S h.smooth L e.smooth] at hn
    simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, sub_self, zero_sub] at hn
    change 0 ≤ fderiv ℝ L x (i+j,-(i+j),i-j,fderiv ℝ S (q,u,v) (-(i+j),0,0)) at hn
    rw [hd] at hn
    exact hn
  obtain ⟨s,he,hw⟩ := e.pass x r (hb _ hr).1 (hb _ hr).2 hs
  refine ⟨s, ?_, ?_⟩
  · have ht := hu _ hr
    change F (q,r,S (q,u,v)) = (Q-(a+b)+(a+b),s,L x) at he
    rw [sub_add_cancel] at he
    rw [he] at ht
    exact ht
  · intro w
    rw [Dlink S h.smooth L e.smooth]
    have he' := hw (w.2.1.1+w.2.2.1,w.1-(w.2.1.1+w.2.2.1),w.2.1.1-w.2.2.1,
      fderiv ℝ S (q,u,v) (w.1-(w.2.1.1+w.2.2.1),w.2.1.2,w.2.2.2)) (hd _)
    simp only [add_sub_cancel] at he'
    exact he'

end Build

/-- 标准接触形式下的一参数群，只需在时间零验证正向性。 -/
structure Motion (H : ℝ × J → J) : Prop where
  smooth : ContDiff ℝ 1 H
  start : ∀ x, H (0,x) = x
  plus : ∀ s t x, H (s+t,x) = H (s,H (t,x))
  deck : ∀ t x (n : ℤ), H (t,x + ((n:ℝ),0,0)) = H (t,x) + ((n:ℝ),0,0)
  finish : ∀ q, (H (1,q,0,0)).2.2 = 0
  contact : ∀ t x, ∃ c : ℝ, c ≠ 0 ∧ ∀ v : J,
    (fderiv ℝ H (t,x) (0,v)).2.2 - (H (t,x)).2.1 * (fderiv ℝ H (t,x) (0,v)).1 =
      c*(v.2.2 - x.2.1*v.1)
  pos : ∀ x, 0 < (fderiv ℝ H (0,x) (1,0)).2.2 - x.2.1 * (fderiv ℝ H (0,x) (1,0)).1

variable {H : ℝ × J → J}

theorem orbit_bound (m : Motion H) : ∃ R : ℝ, 1 < R ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ q : ℝ,
    |(H (t,q,0,0)).2.1| ≤ R ∧ |(H (t,q,0,0)).2.2| ≤ R := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun x : ℝ × ℝ => (H (x.1,x.2,0,0)).2)
    (by have := m.smooth.continuous; fun_prop)
    (s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  refine ⟨max B 2, by exact lt_max_of_lt_right (by norm_num), fun t ht q => ?_⟩
  have h := hB (t, q-⌊q⌋) ⟨ht, sub_nonneg.mpr (Int.floor_le q),
    by linarith [Int.lt_floor_add_one q]⟩
  have e := m.deck t (q-⌊q⌋,0,0) ⌊q⌋
  simp only [Prod.mk_add_mk, sub_add_cancel, add_zero] at e
  rw [e]
  simpa only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Prod.snd_add, Prod.fst_add, add_zero] using (h.trans (le_max_left B 2))

def Orbit (H : ℝ × J → J) (t : ℝ) (x : J) : Prop := ∃ q, H (t,q,0,0) = x

def Generated (R : ℝ) (T : J → Prop) : Prop :=
  ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (S : W A → ℝ), Family R T S

theorem generate (m : Motion H) {R t : ℝ} {L : V → ℝ}
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ∀ q : ℝ,
      |(H (u,q,0,0)).2.1| ≤ R ∧ |(H (u,q,0,0)).2.2| ≤ R)
    (ht : 0 < t) (e : Step R (fun x => H (t,x)) L)
    (n : ℕ) (hn : n*t ≤ 1) : Generated R (Orbit H (n*t)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    refine ⟨Fin 0 → ℝ, inferInstance, inferInstance, inferInstance,
      fun _ => 0, contDiff_const, ⟨0, ?_⟩, fun _ _ _ => le_rfl, ?_⟩
    · intro q a b _
      rw [Subsingleton.elim b 0]
      simp
    · intro q a b _ _
      exact ⟨0, ⟨q, m.start _⟩, by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm] at hn ⊢
    obtain ⟨A,i,j,k,S,h⟩ := ih (by linarith)
    refine ⟨ℝ × A, inferInstance, inferInstance, inferInstance, L ∘ link S,
      advance h e _ ?_ ?_⟩
    · rintro _ ⟨q,rfl⟩
      exact hb _ ⟨by positivity, by linarith⟩ q
    · rintro _ ⟨q,rfl⟩
      exact ⟨q,m.plus _ _ _⟩

theorem obstruct (m : Motion H) {R : ℝ} (hR : 1 < R)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ∀ q : ℝ,
      |(H (u,q,0,0)).2.1| ≤ R ∧ |(H (u,q,0,0)).2.2| ≤ R)
    (hs : ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → ∃ L, Step R (fun x => H (t,x)) L) :
    False := by
  obtain ⟨δ,hδ,hs⟩ := hs
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let t := 1/((n:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t + n*t = 1 := by unfold t; field_simp; ring
  obtain ⟨L,e⟩ := hs t ht hn.le
  obtain ⟨A,i,j,k,S,h⟩ := generate m hb ht e n (by linarith)
  have h' : Family R (Orbit H 1) (L ∘ link S) := by
    apply advance h e
    · rintro _ ⟨q,rfl⟩
      exact hb _ ⟨by positivity, by linarith⟩ q
    · rintro _ ⟨q,rfl⟩
      exact ⟨q, by rw [← m.plus, ht1]⟩
  obtain ⟨C,hC⟩ := h'.bound
  let f (x : (ℝ × A) × (ℝ × A)) := (L ∘ link S) (0,x)
  obtain ⟨⟨a,b⟩,ha,hp,hc⟩ := saddle f (h'.smooth.comp (contDiff_const.prodMk contDiff_id))
    R (by linarith) C (fun x => hC 0 x.1 x.2) (link_pos h e 0)
  have hst : ∀ u v : ℝ × A, ‖u‖ ≤ R →
      0 ≤ fderiv ℝ (L ∘ link S) (0,a,b) (0,u-a,v-b) := by
    intro u v hu
    have he := ((h'.smooth.differentiable one_ne_zero _).hasFDerivAt.comp (a,b)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) 0 (a,b))).fderiv
    have hm := hc (u,v) hu
    unfold f at hm
    change 0 ≤ fderiv ℝ ((L ∘ link S) ∘ (fun z => ((0:ℝ),z))) (a,b) ((u,v)-(a,b)) at hm
    rw [he] at hm
    exact hm
  obtain ⟨r,⟨q,hq⟩,_⟩ := h'.orbit 0 a b ha hst
  have hz : f (a,b) = 0 := by
    have h0 := m.finish q
    rw [hq] at h0
    exact h0
  exact (ne_of_gt hp) hz

/- 对于单步映射 (q,p,z) ↦ (Q,P,Z)，使用 Z + P*(q+d-Q)。
在有界轨道附近保留该表达式，远处接到 z+p*d。时间零时两者完全相同。 -/
def base (x : V) := x.2.2.2 + x.2.2.1*x.1
def raw (H : ℝ × J → J) (y : ℝ × V) :=
  (H (y.1,y.2.2)).2.2 + (H (y.1,y.2.2)).2.1 * (y.2.2.1 + y.2.1 - (H (y.1,y.2.2)).1)
def weight (R : ℝ) (x : V) :=
  2*R^2 + 3 - (x.1^2 + x.2.2.1^2 + x.2.2.2^2)
def act (H : ℝ × J → J) (R : ℝ) (y : ℝ × V) :=
  base y.2 + Real.smoothTransition (weight R y.2) * (raw H y - base y.2)
def trial (x : V) (r : ℝ) : V :=
  (r-x.2.2.1, x.2.2.1-r, -x.1, r*(x.2.2.1-r))

variable {R : ℝ}

theorem Db (x w : V) :
    fderiv ℝ base x w = w.2.2.2 + w.2.2.1*x.1 + x.2.2.1*w.1 := by
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  have e := h.snd.snd.snd.add (h.snd.snd.fst.mul h.fst)
  rw [show fderiv ℝ base x = _ from e.fderiv]
  simp [smul_eq_mul]
  ring

theorem Dr (m : Motion H) (t : ℝ) (x : V) (u : ℝ) (w : V) :
    fderiv ℝ (raw H) (t,x) (u,w) =
    (fderiv ℝ H (t,x.2) (u,w.2)).2.2 +
    (fderiv ℝ H (t,x.2) (u,w.2)).2.1 * (x.2.1 + x.1 - (H (t,x.2)).1) +
    (H (t,x.2)).2.1 * (w.2.1+w.1-(fderiv ℝ H (t,x.2) (u,w.2)).1) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) (t,x)
  have g := (m.smooth.differentiable one_ne_zero _).hasFDerivAt.comp _ (h.fst.prodMk h.snd.snd)
  have e := g.snd.snd.add (g.snd.fst.mul ((h.snd.snd.fst.add h.snd.fst).sub g.fst))
  rw [show fderiv ℝ (raw H) (t,x) = _ from e.fderiv]
  simp [smul_eq_mul]
  ring

theorem actC (m : Motion H) (R : ℝ) : ContDiff ℝ 1 (act H R) := by
  have := m.smooth
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  unfold act base weight raw
  fun_prop

theorem act0 (m : Motion H) (R : ℝ) (x : V) : act H R (0,x) = base x := by
  simp [act, raw, base, m.start]

theorem sliceD {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × X → Y} (hf : ContDiff ℝ 1 f)
    (t : ℝ) (x w : X) :
    fderiv ℝ (fun z => f (t,z)) x w = fderiv ℝ f (t,x) (0,w) :=
  DFunLike.congr_fun (((hf.differentiable one_ne_zero _).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv) w

theorem startD (m : Motion H) (x w : J) : fderiv ℝ H (0,x) (0,w) = w := by
  rw [← sliceD m.smooth, show (fun z => H (0,z)) = id from funext m.start]
  simp

theorem actD0 (m : Motion H) (R : ℝ) (x w : V) :
    fderiv ℝ (act H R) (0,x) (0,w) = w.2.2.2 + w.2.2.1*x.1 + x.2.2.1*w.1 := by
  rw [← sliceD (actC m R), show (fun z => act H R (0,z)) = base from funext (act0 m R), Db]

theorem nearRaw (H : ℝ × J → J) (t : ℝ) (x : V) (hx : 1 < weight R x) :
    act H R =ᶠ[𝓝 (t,x)] raw H := by
  have hc : Continuous (fun y : ℝ × V => weight R y.2) := by unfold weight; fun_prop
  filter_upwards [hc.continuousAt (x := (t,x)) |>.eventually (lt_mem_nhds hx)] with y hy
  unfold act
  rw [Real.smoothTransition.one_of_one_le (le_of_lt hy), one_mul, add_sub_cancel]

theorem offAct (H : ℝ × J → J) (t : ℝ) (x : V) (hx : weight R x < 0) :
    (fun z => act H R (t,z)) =ᶠ[𝓝 x] base := by
  have hc : Continuous (weight R) := by unfold weight; fun_prop
  filter_upwards [hc.continuousAt (x := x) |>.eventually (gt_mem_nhds hx)] with y hy
  simp [act, Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]

/- 这些开条件可用紧致性统一到一个时间区间。最后一项保证可行临界点
落在无需截断的区域内。时间零的试探方向给出 −(p−r)²−d²。 -/
def Good (H : ℝ × J → J) (R t u : ℝ) (x : V) (r : ℝ) : Prop :=
  act H R (t,x) < base x + 1 ∧
  0 < fderiv ℝ (act H R) (t,x) (0,0,0,0,1) ∧
  (x.1 ≠ x.2.2.1 ∨ x.2.2.2 < 0 ∨ 0 < act H R (t,x) ∨
    0 < fderiv ℝ (act H R) (u,x) (1,0)) ∧
  (R < |x.2.2.2| ∨ fderiv ℝ (act H R) (t,x) (0,trial x r) < 0 ∨
    1 < weight R x ∧ |(x.1+x.2.2.1)/2| < R ∧
      (fderiv ℝ H (t,x.2) (0,0,1,0)).2.1 ≠ 0)

theorem good0 (m : Motion H) (hr : 1 < R) (x : V) (r : ℝ) (hb : |r| ≤ R) :
    Good H R 0 0 x r := by
  have hd := actD0 m R x (0,0,0,1)
  simp at hd
  refine ⟨by rw [act0 m]; linarith, by rw [hd]; norm_num, ?_, ?_⟩
  · by_cases he : x.1 = x.2.2.1
    · right
      by_cases hz : x.2.2.2 < 0
      · exact .inl hz
      right
      rw [act0 m]
      by_cases h : 0 < base x
      · exact .inl h
      right
      unfold base at h
      rw [he] at h
      have hp : x.2.2.1 = 0 := by nlinarith
      have hz0 : x.2.2.2 = 0 := by nlinarith
      have hw : 1 < weight R x := by unfold weight; rw [he,hp,hz0]; nlinarith
      rw [(nearRaw H 0 x hw).fderiv_eq, Dr m, m.start, he, hp]
      have := m.pos x.2
      rw [hp] at this
      simpa using this
    · exact .inl he
  · by_cases hz : R < |x.2.2.2|
    · exact .inl hz
    right
    by_cases he : x.1 = 0 ∧ x.2.2.1 = r
    · right
      have h1 := abs_le.mp hb
      have h2 := abs_le.mp (le_of_not_gt hz)
      refine ⟨?_, ?_, ?_⟩
      · unfold weight
        rw [he.1,he.2]
        nlinarith
      · rw [he.1,he.2,abs_lt]; constructor <;> linarith
      · simpa using (show (fderiv ℝ H (0,x.2) (0,((0,1,0) : J))).2.1 ≠ 0 by
          rw [startD m]; norm_num)
    · left
      rw [actD0 m]
      simp only [trial]
      by_cases hd' : x.1 = 0
      · have hn : x.2.2.1 - r ≠ 0 := sub_ne_zero.mpr (fun h => he ⟨hd',h⟩)
        nlinarith [sq_pos_of_ne_zero hn]
      · nlinarith [sq_pos_of_ne_zero hd', sq_nonneg (x.2.2.1-r)]

theorem away (m : Motion H) (hr : 1 < R) (t u : ℝ) (x : V) (r : ℝ) (hb : |r| ≤ R)
    (hw : weight R x < 0) : Good H R t u x r := by
  have h := good0 m hr x r hb
  have hd (w : V) : fderiv ℝ (act H R) (t,x) (0,w) =
      fderiv ℝ (act H R) (0,x) (0,w) := by
    rw [← sliceD (actC m R), (offAct H t x hw).fderiv_eq, actD0 m, Db]
  have he := (offAct H t x hw).eq_of_nhds
  change act H R (t,x) = base x at he
  refine ⟨by rw [he]; linarith, ?_, ?_, ?_⟩
  · rw [hd]; exact h.2.1
  · rw [he]
    by_cases h1 : x.1 = x.2.2.1
    · right
      by_cases h2 : x.2.2.2 < 0
      · exact .inl h2
      right; left
      unfold base
      unfold weight at hw
      rw [h1] at hw ⊢
      by_contra! hh
      have hz : x.2.2.2 = 0 := by nlinarith
      rw [hz] at hw
      nlinarith
    · exact .inl h1
  · rw [hd]
    rcases h.2.2.2 with hh|hh|hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · linarith [hh.1]

theorem good_deck (m : Motion H) (t u : ℝ) (x : V) (r : ℝ) (n : ℤ)
    (h : Good H R t u x r) : Good H R t u (x+(0,(n:ℝ),0,0)) r := by
  let a : V := (0,(n:ℝ),0,0)
  have he (y : ℝ × V) : act H R (y + (0,a)) = act H R y := by
    unfold act raw base weight
    simp only [a, Prod.fst_add, Prod.snd_add, add_zero]
    rw [m.deck]
    simp [show y.2.2.1 + (n:ℝ) + y.2.1 - ((H (y.1,y.2.2)).1 + (n:ℝ)) =
      y.2.2.1+y.2.1-(H (y.1,y.2.2)).1 by ring]
  have hd (s : ℝ) : fderiv ℝ (act H R) (s,x+a) = fderiv ℝ (act H R) (s,x) := by
    have e := fderiv_comp_add_right (𝕜 := ℝ) (f := act H R) (x := (s,x)) (0,a)
    rw [funext he] at e
    simpa using e.symm
  have hm : fderiv ℝ H (t,x.2+a.2) = fderiv ℝ H (t,x.2) := by
    have e := fderiv_comp_add_right (𝕜 := ℝ) (f := H) (x := (t,x.2)) (0,a.2)
    have ee : (fun y => H (y + (0,a.2))) = (fun y => H y + a.2) := by
      funext y
      rcases y with ⟨s,z⟩
      simpa [a] using m.deck s z n
    rw [ee,fderiv_add_const] at e
    simpa using e.symm
  have hact : act H R (t,x+a) = act H R (t,x) := by simpa using he (t,x)
  change Good H R t u (x+a) r
  unfold Good
  rw [hact,hd,hd, show (x+a).2 = x.2+a.2 from rfl,hm]
  simpa [a,base,trial,weight,Good] using h

set_option maxHeartbeats 1000000 in
theorem uniformGood (m : Motion H) (hr : 1 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t u : ℝ, |t| ≤ δ → |u| ≤ δ →
      ∀ (x : V) (r : ℝ), |r| ≤ R → Good H R t u x r := by
  let M := 2*R^2 + 4
  let K := Metric.closedBall (0:V) M ×ˢ Icc (-R) R
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  let P (s : ℝ × ℝ) (y : V × ℝ) := Good H R s.1 s.2 y.1 y.2
  have ho : IsOpen {z : (ℝ × ℝ) × V × ℝ | P z.1 z.2} := by
    have hc := (actC m R).continuous
    have hd := (actC m R).continuous_fderiv one_ne_zero
    have hh := m.smooth.continuous_fderiv one_ne_zero
    unfold P Good base weight trial
    simp only [ofPred_and, ofPred_or]
    repeat' first | apply IsOpen.inter | apply IsOpen.union | apply isOpen_lt | apply isOpen_ne_fun
    all_goals fun_prop
  have he : ∀ᶠ s in 𝓝 ((0,0) : ℝ × ℝ), ∀ y ∈ K, P s y :=
    hk.eventually_forall_of_forall_eventually (P := P) fun y hy =>
      ho.eventually_mem (good0 m hr y.1 y.2 (abs_le.mpr hy.2))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨d/2, by positivity, fun t u ht hu x r hb => ?_⟩
  by_cases hw : weight R x < 0
  · exact away m hr t u x r hb hw
  let n := ⌊x.2.1⌋
  let y : V := (x.1,x.2.1-n,x.2.2)
  have hy : y ∈ Metric.closedBall (0:V) M := by
    simp only [Metric.mem_closedBall, dist_zero_right, y, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, abs_le]
    have h1 : (n:ℝ) ≤ x.2.1 := Int.floor_le _
    have h2 : x.2.1 < n+1 := Int.lt_floor_add_one _
    unfold weight at hw
    unfold M
    have big (a : ℝ) : a ≤ a^2 + 1 ∧ -(a^2+1) ≤ a := by
      constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1)]
    have := big x.1
    have := big x.2.2.1
    have := big x.2.2.2
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
  have h0 : dist (t,u) ((0,0) : ℝ × ℝ) < d := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
    constructor <;> linarith
  have hp := good_deck m t u y r n (h h0 (y,r) ⟨hy,abs_le.mp hb⟩)
  rw [show y + (0,(n:ℝ),0,0) = x by ext <;> simp [y]] at hp
  exact hp

theorem interior_st {L : V → ℝ} {x : V} {r : ℝ}
    (hs : St R L x r) (hi : |(x.1+x.2.2.1)/2| < R) (i j : ℝ) :
    fderiv ℝ L x (testV r i j) = 0 := by
  have h : Continuous (fun u : ℝ => |(x.1+x.2.2.1)/2+u*i|) := by fun_prop
  have h0 : |(x.1+x.2.2.1)/2+0*i| < R := by simpa
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    ((h.continuousAt (x := 0)).eventually (gt_mem_nhds h0))
  have ht (u : ℝ) (hu : |u| < d) : 0 ≤ u * fderiv ℝ L x (testV r i j) := by
    have he := hs (u*i) (u*j) (le_of_lt (hd' (by simpa [Real.dist_eq] using hu : dist u 0 < d)))
    rw [show testV r (u*i) (u*j) = u • testV r i j by
      ext <;> simp [testV] <;> ring, map_smul, smul_eq_mul] at he
    exact he
  have h1 := ht (d/2) (by rw [abs_of_pos (by positivity)]; linarith)
  have h2 := ht (-(d/2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  apply le_antisymm
  · exact nonpos_of_mul_nonneg_right h2 (by linarith)
  · exact nonneg_of_mul_nonneg_right h1 (by linarith)

/- 先沿动量方向变分，得到 q+d=Q。再沿位移方向变分，
由接触条件和非零比例因子得到 p=r。 -/
theorem pass_step (m : Motion H) (t : ℝ) (x : V) (r : ℝ)
    (hb : |r| ≤ R) (h : Good H R t t x r) (hz : |x.2.2.2| ≤ R)
    (hs : St R (fun y => act H R (t,y)) x r) :
    ∃ s, H (t,x.2.1,r,x.2.2.2) = (x.2.1+x.1,s,act H R (t,x)) ∧
      ∀ w : V, w.2.2.2 = r*w.2.1 →
        fderiv ℝ (fun y => act H R (t,y)) x w = s*(w.1+w.2.1) := by
  have hn : 0 ≤ fderiv ℝ (act H R) (t,x) (0,trial x r) := by
    let i := (r-x.2.2.1-x.1)/2
    let j := (r-x.2.2.1+x.1)/2
    rw [← sliceD (actC m R), show trial x r = testV r i j by
      ext <;> simp only [testV,trial,i,j] <;> ring]
    apply hs
    rw [show (x.1+x.2.2.1)/2+i = r/2 by unfold i; ring]
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  obtain ⟨hw,hi,hp⟩ := (h.2.2.2.resolve_left (not_lt.mpr hz)).resolve_left (not_lt.mpr hn)
  have hr := nearRaw H t x hw
  have h1 := interior_st hs hi (1/2) (-1/2)
  have h2 := interior_st hs hi (-1/2) (-1/2)
  rw [show testV r (1/2) (-1/2) = (0,0,1,0) by ext <;> simp only [testV] <;> ring,
      sliceD (actC m R), hr.fderiv_eq, Dr m] at h1
  rw [show testV r (-1/2) (-1/2) = (-1,1,0,r) by ext <;> simp only [testV] <;> ring,
      sliceD (actC m R), hr.fderiv_eq, Dr m] at h2
  obtain ⟨c,hc,hcon⟩ := m.contact t x.2
  have hc1 := hcon (0,1,0)
  have hc2 := hcon (1,0,r)
  simp only [add_zero, mul_zero, zero_sub, sub_zero, mul_one, add_neg_cancel,
    mul_neg] at h1 h2 hc1 hc2
  have he : x.2.1+x.1 - (H (t,x.2)).1 = 0 := by
    apply (mul_eq_zero.mp (show (fderiv ℝ H (t,x.2) (0,0,1,0)).2.1 *
      (x.2.1+x.1 - (H (t,x.2)).1) = 0 by linarith only [h1,hc1])).resolve_left hp
  rw [he,mul_zero] at h2
  have er : r = x.2.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show c*(r-x.2.2.1) = 0 by linarith only [h2,hc2])).resolve_left hc)
  refine ⟨(H (t,x.2)).2.1, ?_, ?_⟩
  · rw [er, hr.eq_of_nhds, raw, he, mul_zero,add_zero,sub_eq_zero.mp he]
  · intro w hw'
    rw [sliceD (actC m R), hr.fderiv_eq, Dr m, he,mul_zero]
    have hc3 := hcon w.2
    rw [hw',er,sub_self,mul_zero] at hc3
    linarith only [hc3]

theorem steps (m : Motion H) (hr : 1 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → ∃ L, Step R (fun x => H (t,x)) L := by
  obtain ⟨δ,hδ,h⟩ := uniformGood m hr
  refine ⟨δ,hδ,fun t ht htd => ?_⟩
  have htd' : |t| ≤ δ := by rwa [abs_of_pos ht]
  have hz : |(0:ℝ)| ≤ R := by rw [abs_zero]; linarith
  have hc := actC m R
  refine ⟨(fun x => act H R (t,x)), hc.comp (contDiff_const.prodMk contDiff_id),
    fun x => (h t t htd' htd' x 0 hz).1.le, ?_, ?_, ?_⟩
  · intro a q z hz'
    let x : V := (a,q,a,z)
    have dh (u : ℝ) : HasDerivAt (fun s => act H R (s,x))
        (fderiv ℝ (act H R) (u,x) (1,0)) u := by
      have hu : HasDerivAt (fun s : ℝ => (s,x)) ((1,0) : ℝ × V) u :=
        (hasDerivAt_id' u).prodMk (hasDerivAt_const _ _)
      exact (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u hu
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun s => act H R (s,x))
      (fun s => fderiv ℝ (act H R) (s,x) (1,0)) ht (by exact (hc.continuous.comp
        (by fun_prop : Continuous (fun s : ℝ => (s,x)))).continuousOn) (fun s _ => dh s)
    have hg := h t u htd' (by rw [abs_of_pos hu.1]; exact hu.2.le.trans htd) x 0 hz
    rcases hg.2.2.1 with h1|h2|h3|h4
    · exact (h1 rfl).elim
    · exact (not_lt.mpr hz' h2).elim
    · exact h3
    · rw [he, act0 m, sub_zero, lt_div_iff₀ ht] at h4
      change 0 < act H R (t,x)
      change 0 * t < act H R (t,x) - (z + a*a) at h4
      nlinarith [sq_nonneg a]
  · intro x
    rw [sliceD hc]
    exact (h t t htd' htd' x 0 hz).2.1
  · intro x r hb
    exact pass_step m t x r hb (h t t htd' htd' x r hb)

def tau : ℝ := 2 * Real.pi
theorem tau_pos : 0 < tau := by unfold tau; positivity

def twistEval (x v : J) : ℝ :=
  tau*(1-(x.2.1+1)^2-x.2.2^2)*v.1 - x.2.2*v.2.1 + (x.2.1+1)*v.2.2

def jetEval (x v : J) : ℝ := v.2.2 - x.2.1*v.1

/-- q 平移 t，横截面绕 (−1,0) 同时旋转 t 圈。 -/
def turn (y : ℝ × J) : J :=
  (y.2.1+y.1,
   Real.cos (y.1*tau)*(y.2.2.1+1)-Real.sin (y.1*tau)*y.2.2.2-1,
   Real.sin (y.1*tau)*(y.2.2.1+1)+Real.cos (y.1*tau)*y.2.2.2)

theorem turnC : ContDiff ℝ 1 turn := by unfold turn; fun_prop

theorem turn0 (x : J) : turn (0,x) = x := by simp [turn]

theorem turn1 (x : J) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    turn (s,x) = x + (s,0,0) := by
  rcases x with ⟨q,p,z⟩
  rcases hs with rfl|rfl <;> simp [turn,tau]

theorem turnAdd (s t : ℝ) (x : J) : turn (s+t,x) = turn (s,turn (t,x)) := by
  ext <;> simp only [turn,add_mul,Real.sin_add,Real.cos_add] <;> ring

theorem turnShift (s t : ℝ) (x : J) : turn (s,x+(t,0,0)) = turn (s,x)+(t,0,0) := by
  ext <;> simp [turn]
  ring

theorem Dturn (t : ℝ) (x : J) (s : ℝ) (v : J) : fderiv ℝ turn (t,x) (s,v) =
    (v.1+s,
     -Real.sin (t*tau)*(s*tau)*(x.2.1+1)+Real.cos (t*tau)*v.2.1-
       (Real.cos (t*tau)*(s*tau)*x.2.2+Real.sin (t*tau)*v.2.2),
     Real.cos (t*tau)*(s*tau)*(x.2.1+1)+Real.sin (t*tau)*v.2.1+
       (-Real.sin (t*tau)*(s*tau)*x.2.2+Real.cos (t*tau)*v.2.2)) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) (t,x)
  have ht := h.fst.mul (hasFDerivAt_const (𝕜 := ℝ) tau (t,x))
  have hy := h.snd.snd.fst.add (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) (t,x))
  have hz := h.snd.snd.snd
  have e := (h.snd.fst.add h.fst).prodMk
    ((((ht.cos.mul hy).sub (ht.sin.mul hz)).sub
      (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) (t,x))).prodMk
      ((ht.sin.mul hy).add (ht.cos.mul hz)))
  rw [show fderiv ℝ turn (t,x) = _ from e.fderiv]
  ext <;> simp [smul_eq_mul] <;> ring

set_option maxHeartbeats 800000 in
theorem turn_preserve (t : ℝ) (x v : J) :
    twistEval (turn (t,x)) (fderiv ℝ turn (t,x) (0,v)) = twistEval x v := by
  rw [Dturn]
  simp only [turn,twistEval,mul_zero,zero_mul,add_zero,zero_add,sub_add_cancel]
  linear_combination
    (-(tau*((x.2.1+1)^2+x.2.2^2)*v.1) - x.2.2*v.2.1 + (x.2.1+1)*v.2.2) *
      Real.sin_sq_add_cos_sq (t*tau)

theorem turn_pos (x : J) (s : ℝ) :
    twistEval x (fderiv ℝ turn (0,x) (s,0)) = s*tau := by
  rw [Dturn]
  simp [twistEval]
  ring

theorem chooseSign {F : J → J} (hf : ContDiff ℝ 1 F)
    (c : J → ℝ) (hn : ∀ x, c x ≠ 0)
    (hp : ∀ x v, jetEval (F x) (fderiv ℝ F x v) = c x * twistEval x v) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, 0 < c x * (s*tau) := by
  let f (x : J) := jetEval (F x) (fderiv ℝ F x (fderiv ℝ turn (0,x) (1,0)))
  have hc : Continuous f := by
    have := hf.continuous
    have := hf.continuous_fderiv one_ne_zero
    have := turnC.continuous_fderiv one_ne_zero
    unfold f jetEval
    fun_prop
  have he (x) : f x = c x * (1*tau) := by unfold f; rw [hp,turn_pos]
  have hz (x) : f x ≠ 0 := by rw [he]; exact mul_ne_zero (hn x) (by simpa using tau_pos.ne')
  rcases lt_or_gt_of_ne (hz 0) with h|h
  · refine ⟨-1, .inr rfl, fun x => ?_⟩
    have ht : f x < 0 := by
      by_contra! hh
      obtain ⟨y,hy⟩ := intermediate_value_univ 0 x hc (show (0:ℝ) ∈ Icc (f 0) (f x) from ⟨h.le,hh⟩)
      exact hz y hy
    rw [he] at ht
    linarith
  · refine ⟨1, .inl rfl, fun x => ?_⟩
    rw [← he]
    by_contra! hh
    obtain ⟨y,hy⟩ := intermediate_value_univ x 0 hc (show (0:ℝ) ∈ Icc (f x) (f 0) from ⟨hh,h.le⟩)
    exact hz y hy

def conjug (s : ℝ) (F G : J → J) (w : ℝ × J) := F (turn (s*w.1, G w.2))

theorem Dconjug {F G : J → J} (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G)
    (s t : ℝ) (x : J) (u : ℝ) (v : J) :
    fderiv ℝ (conjug s F G) (t,x) (u,v) =
    fderiv ℝ F (turn (s*t,G x)) (fderiv ℝ turn (s*t,G x) (s*u,fderiv ℝ G x v)) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) (t,x)
  have a := ((hasFDerivAt_const (𝕜 := ℝ) s (t,x)).mul h.fst).prodMk
    ((hg.differentiable one_ne_zero _).hasFDerivAt.comp _ h.snd)
  have b := (turnC.differentiable one_ne_zero _).hasFDerivAt.comp _ a
  have e := (hf.differentiable one_ne_zero _).hasFDerivAt.comp _ b
  rw [show fderiv ℝ (conjug s F G) (t,x) = _ from e.fderiv]
  simp [smul_eq_mul]

theorem all_shifts (F : J → J) (k : ℤ)
    (h : ∀ x : J, F (x+(1,0,0)) = F x + ((k:ℝ),0,0)) (x : J) (n : ℤ) :
    F (x+((n:ℝ),0,0)) = F x + (((n*k:ℤ):ℝ),0,0) := by
  have hp : Function.Periodic (fun x => F x - (x.1*(k:ℝ),0,0)) ((1,0,0) : J) := by
    intro y
    dsimp only
    rw [h]
    ext <;> simp
    ring
  have he := hp.zsmul n x
  rw [show n • ((1,0,0) : J) = ((n:ℝ),0,0) by ext <;> simp [zsmul_eq_mul]] at he
  rw [sub_eq_iff_eq_add.mp he]
  ext <;> simp
  ring

theorem motion {F G : J → J} {k l : ℤ} (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G)
    (hgf : ∀ x, G (F x) = x) (hfg : ∀ x, F (G x) = x)
    (hf1 : ∀ x : J, F (x+(1,0,0)) = F x + ((k:ℝ),0,0))
    (hg1 : ∀ x : J, G (x+(1,0,0)) = G x + ((l:ℝ),0,0))
    (c : J → ℝ) (hn : ∀ x, c x ≠ 0)
    (hp : ∀ x v, jetEval (F x) (fderiv ℝ F x v) = c x * twistEval x v) :
    ∃ H, Motion H := by
  obtain ⟨s,hs,hpos⟩ := chooseSign hf c hn hp
  refine ⟨conjug s F G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold conjug
    have := turnC
    fun_prop
  · intro x
    simp only [conjug,mul_zero,turn0,hfg]
  · intro u t x
    simp only [conjug, hgf, mul_add, turnAdd]
  · intro t x n
    have he := hfg (x + ((n:ℝ),0,0))
    rw [all_shifts G l hg1, all_shifts F k hf1, hfg] at he
    have ha := add_left_cancel he
    unfold conjug
    rw [all_shifts G l hg1, turnShift, all_shifts F k hf1, ha]
  · intro q
    unfold conjug
    rw [mul_one,turn1 _ _ hs]
    rcases hs with h|h
    · rw [h,hf1,hfg]; simp
    · rw [h]
      have e := all_shifts F k hf1 (G (q,0,0)) (-1)
      rw [hfg] at e
      norm_num at e
      rw [e]
  · intro t x
    refine ⟨c (turn (s*t,G x)) / c (G x), div_ne_zero (hn _) (hn _), fun v => ?_⟩
    change jetEval (conjug s F G (t,x)) (fderiv ℝ (conjug s F G) (t,x) (0,v)) =
      _ * jetEval x v
    rw [Dconjug hf hg, mul_zero, conjug, hp, turn_preserve]
    have he : fderiv ℝ F (G x) (fderiv ℝ G x v) = v := by
      have e := fderiv_comp x (hf.differentiable one_ne_zero (G x)) (hg.differentiable one_ne_zero x)
      rw [show F ∘ G = id from funext hfg] at e
      simpa using (DFunLike.congr_fun e v).symm
    have h0 := hp (G x) (fderiv ℝ G x v)
    rw [hfg,he] at h0
    rw [h0,← mul_assoc,div_mul_cancel₀ _ (hn _)]
  · intro x
    change 0 < jetEval x (fderiv ℝ (conjug s F G) (0,x) (1,0))
    rw [Dconjug hf hg, mul_zero, mul_one, map_zero, turn0]
    have he := hp (G x) (fderiv ℝ turn (0,G x) (s,0))
    rw [hfg,turn_pos] at he
    rw [he]
    exact hpos _

def std : Form1 := fun p => ![-p 1,0,1]
def twist : Form1 := fun p => ![tau*(1-(p 1+1)^2-p 2^2),-p 2,p 1+1]

theorem coordD (i : Fin 3) (p : E3) :
    HasFDerivAt (fun q : E3 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem coordSmooth (i : Fin 3) : ContDiff ℝ ∞ (fun q : E3 => q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem std_contact : IsContactForm std := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (coordSmooth 1).neg
    · exact contDiff_const
    · exact contDiff_const
  · intro p i
    simp [std,e0]
  · intro p
    have h : fderiv ℝ (fun q : E3 => -q 1) p = -EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :=
      (coordD 1 p).neg.fderiv
    simp [contactVolume, pderiv, std, h]

theorem twist_volume (p : E3) : contactVolume twist p = 2*tau := by
  have hc (a : ℝ) := hasFDerivAt_const (𝕜 := ℝ) a p
  have hy := (coordD 1 p).add (hc 1)
  have hz := coordD 2 p
  have h0 := ((hc tau).mul (((hc 1).sub (hy.pow 2)).sub (hz.pow 2))).fderiv
  have h1 := hz.neg.fderiv
  have h2 := hy.fderiv
  simp only [Pi.sub_def, Pi.add_def, Pi.mul_def, Pi.neg_def] at h0 h1 h2
  simp [contactVolume, pderiv, twist, h0, h1, h2, -mul_neg, smul_eq_mul]
  ring

theorem twist_contact : IsContactForm twist := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact contDiff_const.mul ((contDiff_const.sub (((coordSmooth 1).add contDiff_const).pow 2)).sub
        ((coordSmooth 2).pow 2))
    · exact (coordSmooth 2).neg
    · exact (coordSmooth 1).add contDiff_const
  · intro p i
    simp [twist,e0]
  · intro p
    rw [twist_volume]
    exact (mul_pos (by norm_num) tau_pos).ne'

theorem agree : AgreeOnCore twist std := by
  constructor
  · intro x i
    fin_cases i <;> norm_num [std,twist,corePt,show (2:Fin 3) ≠ 0 by decide]
  · intro x
    norm_num [twist,corePt,show (2:Fin 3) ≠ 0 by decide]

def rd : E3 →L[ℝ] J :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))

def wr : J →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight e0 +
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
    (EuclideanSpace.single 1 1) +
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
    (EuclideanSpace.single 2 1)

theorem rd_app (x : E3) : rd x = (x 0,x 1,x 2) := rfl

theorem rd_wr (x : J) : rd (wr x) = x := by
  ext <;> simp [rd_app, wr, e0]

theorem wr_rd (x : E3) : wr (rd x) = x := by
  ext i
  have h := rd_wr (rd x)
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun z : J => z.2.1) h
  · exact congrArg (fun z : J => z.2.2) h

def inJ (F : E3 → E3) (x : J) := rd (F (wr x))

theorem inJ_smooth {F : E3 → E3} (hf : ContDiff ℝ ∞ F) : ContDiff ℝ 1 (inJ F) :=
  rd.contDiff.comp ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp wr.contDiff)

theorem inJ_D {F : E3 → E3} (hf : ContDiff ℝ ∞ F) (x v : J) :
    fderiv ℝ (inJ F) x v = rd (fderiv ℝ F (wr x) (wr v)) :=
  DFunLike.congr_fun (rd.hasFDerivAt.comp x
    (((hf.differentiable (by simp)) (wr x)).hasFDerivAt.comp x wr.hasFDerivAt)).fderiv v

theorem inJ_deck {F : E3 → E3} {k : ℤ}
    (h : ∀ x, F (x+e0) = F x + (k:ℝ) • e0) (x : J) :
    inJ F (x+(1,0,0)) = inJ F x + ((k:ℝ),0,0) := by
  have he : wr (1,0,0) = e0 := by simp [wr]
  unfold inJ
  rw [map_add, he, h, map_add, map_smul]
  congr 1
  ext <;> simp [rd_app,e0]

theorem eval_twist (x v : E3) : evalForm twist x v = twistEval (rd x) (rd v) := by
  simp [evalForm,twist,twistEval,rd_app,Fin.sum_univ_succ]
  ring

theorem eval_std (x v : E3) : evalForm std x v = jetEval (rd x) (rd v) := by
  simp [evalForm,std,jetEval,rd_app,Fin.sum_univ_succ]
  ring

theorem toMotion (h : AreContactomorphic twist std) : ∃ H, Motion H := by
  obtain ⟨F,G,k,l,c,hF,hG,hgf,hfg,hk,hl,hn,hp⟩ := h
  refine motion (inJ_smooth hF) (inJ_smooth hG) ?_ ?_ (inJ_deck hk) (inJ_deck hl)
    (fun x => c (wr x)) (fun x => hn _) ?_
  · intro x; simp only [inJ,wr_rd,hgf,rd_wr]
  · intro x; simp only [inJ,wr_rd,hfg,rd_wr]
  · intro x v
    have he := hp (wr x) (wr v)
    rw [eval_std,eval_twist,rd_wr,rd_wr] at he
    rw [inJ_D hF]
    exact he

end JetLoop

open JetLoop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472164.main) := by
  intro h
  obtain ⟨H,m⟩ := toMotion (h twist std twist_contact std_contact agree)
  obtain ⟨R,hR,hb⟩ := orbit_bound m
  exact obstruct m hR hb (steps m hR)

end
