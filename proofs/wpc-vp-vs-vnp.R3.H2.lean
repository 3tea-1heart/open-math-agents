import OMAReductions.R_wpc_vp_vs_vnp_R3

/- 按顺序模拟各门。每个操作数至多补一个输入门，减法再用常数 -1、
乘法和加法三个门。最后的输出至多需要一个输入门。 -/
namespace CircuitTable
open MvPolynomial

variable {F σ : Type} [Field F]
abbrev Poly (σ F : Type) [Field F] := MvPolynomial σ F

def Mem (l : ℕ → Poly σ F) (n : ℕ) (x : Poly σ F) := ∃ j < n, l j = x

def Step (l : ℕ → Poly σ F) (k : ℕ) (x : Poly σ F) : Prop :=
  (∃ i, x = X i) ∨ (∃ a, x = C a) ∨
  (∃ i < k, ∃ j < k, x = l i + l j) ∨ (∃ i < k, ∃ j < k, x = l i * l j)

def Valid (l : ℕ → Poly σ F) (n : ℕ) := ∀ k < n, Step l k (l k)

def Ext (l : ℕ → Poly σ F) (n : ℕ) (r : ℕ → Poly σ F) (m : ℕ) :=
  ∀ ⦃x⦄, Mem l n x → Mem r m x

variable {l : ℕ → Poly σ F} {n : ℕ} {x : Poly σ F}

lemma append (h : Valid l n) (hx : Step l n x) :
    ∃ r, Valid r (n + 1) ∧ Ext l n r (n + 1) ∧ Mem r (n + 1) x := by
  let r : ℕ → Poly σ F := fun k => if k < n then l k else x
  have here : r n = x := if_neg (lt_irrefl _)
  have prev : ∀ j < n, r j = l j := fun j hj => if_pos hj
  refine ⟨r, ?_, ?_, n, Nat.lt_succ_self _, here⟩
  · intro k hk
    have hk' : Step l k (r k) := by
      rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with rfl | hkn
      · rwa [here]
      · rw [prev k hkn]; exact h k hkn
    rcases hk' with h | h | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [prev i (by omega), prev j (by omega), e]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [prev i (by omega), prev j (by omega), e]⟩))
  · rintro _ ⟨j, hj, he⟩
    exact ⟨j, by omega, (prev j hj).trans he⟩

lemma load (h : Valid l n)
    (hx : (∃ i, X i = x) ∨ (∃ a, C a = x) ∨ Mem l n x) :
    ∃ m ≤ n + 1, ∃ r, Valid r m ∧ Ext l n r m ∧ Mem r m x := by
  rcases hx with ⟨i, rfl⟩ | ⟨a, rfl⟩ | hx
  · exact ⟨_, le_rfl, append h (Or.inl ⟨i, rfl⟩)⟩
  · exact ⟨_, le_rfl, append h (Or.inr (Or.inl ⟨a, rfl⟩))⟩
  · exact ⟨_, Nat.le_succ _, l, h, fun _ hx => hx, hx⟩

lemma op {a b : Poly σ F} (h : Valid l n) (ha : Mem l n a) (hb : Mem l n b)
    (hx : x = a + b ∨ x = a - b ∨ x = a * b) :
    ∃ m ≤ n + 3, ∃ r, Valid r m ∧ Ext l n r m ∧ Mem r m x := by
  obtain ⟨i, hi, ei⟩ := ha
  obtain ⟨j, hj, ej⟩ := hb
  rcases hx with rfl | rfl | rfl
  · exact ⟨n+1, by omega, append h (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [ei, ej]⟩)))⟩
  · obtain ⟨r, hr, er, ⟨k, hk, ek⟩⟩ := append (x := C (-1)) h (Or.inr (Or.inl ⟨-1, rfl⟩))
    obtain ⟨j', hj', ej'⟩ := er ⟨j, hj, ej⟩
    obtain ⟨q, hq, eq, ⟨u, hu, eu⟩⟩ := append (x := -b) hr
      (Or.inr (Or.inr (Or.inr ⟨k, hk, j', hj', by simp [ek, ej']⟩)))
    obtain ⟨i', hi', ei'⟩ := eq (er ⟨i, hi, ei⟩)
    obtain ⟨p, hp, ep, out⟩ := append (x := a - b) hq
      (Or.inr (Or.inr (Or.inl ⟨i', hi', u, hu, by rw [ei', eu, sub_eq_add_neg]⟩)))
    exact ⟨_, le_rfl, p, hp, fun _ h => ep (eq (er h)), out⟩
  · exact ⟨n+1, by omega, append h (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [ei, ej]⟩)))⟩

theorem simulate : OMA.R_wpc_vp_vs_vnp_R3.H2 := by
  intro F σ _ s p hc
  obtain ⟨v, out, gates⟩ := hc
  let avail (k : ℕ) (x : Poly σ F) :=
    (∃ i, X i = x) ∨ (∃ a, C a = x) ∨ ∃ j : Fin s, j.val < k ∧ v j = x
  have convertInput {k t : ℕ} {l : ℕ → Poly σ F} (hl : Valid l t)
      (e : ∀ j : Fin s, j.val < k → Mem l t (v j)) {x : Poly σ F} (hx : avail k x) :
      ∃ m ≤ t + 1, ∃ r, Valid r m ∧ Ext l t r m ∧ Mem r m x := by
    apply load hl
    rcases hx with hi | ha | ⟨j, hj, rfl⟩
    · exact Or.inl hi
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (e j hj))
  have build : ∀ k ≤ s, ∃ t ≤ 5 * k, ∃ l : ℕ → Poly σ F,
      Valid l t ∧ ∀ j : Fin s, j.val < k → Mem l t (v j) := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨0, by omega, fun _ => 0, fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨t, ht, l, hl, e⟩ := ih (by omega)
      let i : Fin s := ⟨k, hk⟩
      obtain ⟨a, b, ha, hb, h⟩ := gates i
      obtain ⟨t₁, ht₁, l₁, hl₁, e₁, ma⟩ := convertInput hl e ha
      obtain ⟨t₂, ht₂, l₂, hl₂, e₂, mb⟩ := convertInput hl₁ (k := k) (fun j h => e₁ (e j h)) hb
      obtain ⟨t₃, ht₃, l₃, hl₃, e₃, m⟩ := op hl₂ (e₂ ma) mb h
      refine ⟨t₃, by omega, l₃, hl₃, fun j hj => ?_⟩
      by_cases hj' : j.val < k
      · exact e₃ (e₂ (e₁ (e j hj')))
      · have he : j = i := Fin.ext (show j.val = k by omega)
        exact he.symm ▸ m
  obtain ⟨t, ht, l, hl, e⟩ := build s le_rfl
  obtain ⟨m, hm, r, hr, _, hp⟩ := convertInput hl e out
  exact ⟨m, by omega, r, hr, hp⟩

end CircuitTable

theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R3.H2 := CircuitTable.simulate
