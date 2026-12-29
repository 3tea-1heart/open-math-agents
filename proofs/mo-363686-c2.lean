import OMAStatements.S_mo_363686_c2

namespace OMA.P_mo_363686_c2

open Finset OMA.S_mo_363686_c2

lemma avg (G : ℕ → ℕ) (hG : Antitone G) (n m : ℕ) (h : n ≤ m) :
    n * ∑ u ∈ range m, G u ≤ m * ∑ u ∈ range n, G u := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h1 : n * G m ≤ ∑ u ∈ range n, G u := by
      have := Finset.card_nsmul_le_sum (range n) G (G m)
        (fun u hu => hG (by have := mem_range.1 hu; omega))
      simpa using this
    rw [sum_range_succ]
    nlinarith

lemma tail (φ : ℕ → ℕ) (hφ : Antitone φ) (a e : ℕ) :
    (a + e) * ∑ v ∈ range a, φ (a + e + v) + a * (∑ w ∈ range e, φ (a + w) - e * φ (a + e))
      ≤ a * ∑ v ∈ range (a + e), φ (a + v) := by
  have h1 : ∑ v ∈ range (a + e), φ (a + v)
      = ∑ w ∈ range e, φ (a + w) + ∑ v ∈ range a, φ (a + e + v) := by
    rw [add_comm a e, sum_range_add]
    congr 1
    exact sum_congr rfl fun v _ => by congr 1; ring
  have h2 : ∑ v ∈ range a, φ (a + e + v) ≤ a * φ (a + e) := by
    have := Finset.sum_le_card_nsmul (range a) (fun v => φ (a + e + v)) (φ (a + e))
      (fun u _ => hφ (by omega))
    simpa using this
  have h3 : e * φ (a + e) ≤ ∑ w ∈ range e, φ (a + w) := by
    have := Finset.card_nsmul_le_sum (range e) (fun w => φ (a + w)) (φ (a + e))
      (fun u hu => hφ (by have := mem_range.1 hu; omega))
    simpa using this
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h3
  rw [h1, hx, Nat.add_sub_cancel_left]
  nlinarith [Nat.mul_le_mul_left e h2]

lemma tail_le (φ : ℕ → ℕ) (hφ : Antitone φ) (a b : ℕ) (h : a ≤ b) :
    b * ∑ v ∈ range a, φ (b + v) ≤ a * ∑ v ∈ range b, φ (a + v) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_trans (Nat.le_add_right _ _) (tail φ hφ a e)

lemma tail_lt (φ : ℕ → ℕ) (hφ : Antitone φ) (a b : ℕ) (ha : 0 < a) (h : a < b)
    (hs : φ b < φ a) :
    b * ∑ v ∈ range a, φ (b + v) < a * ∑ v ∈ range b, φ (a + v) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h3 : (e + 1) * φ (a + (e + 1)) < ∑ w ∈ range (e + 1), φ (a + w) := by
    have := Finset.sum_lt_sum (s := range (e + 1)) (f := fun _ => φ (a + (e + 1)))
      (g := fun w => φ (a + w)) (fun u hu => hφ (by have := mem_range.1 hu; omega))
      ⟨0, by simp, by simpa [add_assoc] using hs⟩
    simpa using this
  have h4 := tail φ hφ a (e + 1)
  have h5 := Nat.mul_pos ha (Nat.sub_pos_of_lt h3)
  rw [← add_assoc] at h4 h5
  omega

/-- Comparison of the sums over two rectangles of the same area. -/
lemma rect (φ : ℕ → ℕ) (hφ : Antitone φ) (a b p q : ℕ) (ha : 0 < a) (hab : a < b)
    (hp : 0 < p) (hpq : p ≤ q) (h : p * b = a * q) (hs : φ b < φ a) :
    ∑ i ∈ range a, ∑ j ∈ range (b + q), φ (i + j)
      < ∑ i ∈ range (a + p), ∑ j ∈ range b, φ (i + j) := by
  have e1 : ∑ i ∈ range a, ∑ j ∈ range (b + q), φ (i + j)
      = ∑ i ∈ range a, ∑ j ∈ range b, φ (i + j)
        + ∑ u ∈ range q, ∑ v ∈ range a, φ (b + (u + v)) := by
    rw [sum_comm (s := range q), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_add]
    congr 1
    exact sum_congr rfl fun u _ => by congr 1; ring
  have e2 : ∑ i ∈ range (a + p), ∑ j ∈ range b, φ (i + j)
      = ∑ i ∈ range a, ∑ j ∈ range b, φ (i + j)
        + ∑ u ∈ range p, ∑ v ∈ range b, φ (a + (u + v)) := by
    rw [sum_range_add]
    congr 1
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by congr 1; ring
  rw [e1, e2]
  apply Nat.add_lt_add_left
  have hA : b * ∑ u ∈ range p, ∑ v ∈ range a, φ (b + (u + v))
      < a * ∑ u ∈ range p, ∑ v ∈ range b, φ (a + (u + v)) := by
    rw [mul_sum, mul_sum]
    apply sum_lt_sum
    · intro u _
      have := tail_le (fun x => φ (u + x)) (fun x y hxy => hφ (by omega)) a b hab.le
      simpa [add_left_comm] using this
    · refine ⟨0, by simpa using hp, ?_⟩
      simpa using tail_lt φ hφ a b ha hab hs
  have hB := avg (fun u => ∑ v ∈ range a, φ (b + (u + v)))
    (fun x y hxy => sum_le_sum fun v _ => hφ (by omega)) p q hpq
  set X := ∑ u ∈ range p, ∑ v ∈ range a, φ (b + (u + v))
  set Y := ∑ u ∈ range q, ∑ v ∈ range a, φ (b + (u + v))
  set Z := ∑ u ∈ range p, ∑ v ∈ range b, φ (a + (u + v))
  have hq : 0 < q := by omega
  have h1 : q * (b * X) < q * (a * Z) := Nat.mul_lt_mul_of_pos_left hA hq
  have h2 : b * (p * Y) ≤ b * (q * X) := Nat.mul_le_mul_left b hB
  have h3 : (a * q) * Y < (a * q) * Z := by
    calc (a * q) * Y = b * (p * Y) := by rw [← h]; ring
      _ ≤ b * (q * X) := h2
      _ = q * (b * X) := by ring
      _ < q * (a * Z) := h1
      _ = (a * q) * Z := by ring
  exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)

lemma hockey (c k s : ℕ) :
    ((c + s).choose (k + 1) : ℤ) - (c.choose (k + 1) : ℤ)
      = ∑ j ∈ range s, ((c + j).choose k : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ← ih, ← add_assoc, Nat.choose_succ_succ]
    push_cast; ring

lemma incl (c k s r : ℕ) :
    ((r + s + c).choose (k + 2) : ℤ) - ((s + c).choose (k + 2) : ℤ)
      - ((r + c).choose (k + 2) : ℤ) + (c.choose (k + 2) : ℤ)
      = ∑ i ∈ range r, ∑ j ∈ range s, ((c + i + j).choose k : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ← ih, ← hockey]
    have e1 : r + 1 + s + c = (r + s + c) + 1 := by ring
    have e2 : r + 1 + c = (r + c) + 1 := by ring
    have e3 : c + r + s = r + s + c := by ring
    rw [e1, e2, e3, add_comm c r, Nat.choose_succ_succ (r + s + c), Nat.choose_succ_succ (r + c)]
    push_cast; ring

lemma faces_eq (d r s t k : ℕ) (h : d = r + s + t) :
    faces r s t k = ((d + 1).choose (k + 1) : ℤ)
      + ((∑ i ∈ range r, ∑ j ∈ range s, (d - 1 - (i + j)).choose k : ℕ) : ℤ) := by
  have h1 := incl (t + 1) k s r
  have h2 : ∑ i ∈ range r, ∑ j ∈ range s, ((t + 1 + i + j).choose k : ℤ)
      = ((∑ i ∈ range r, ∑ j ∈ range s, (d - 1 - (i + j)).choose k : ℕ) : ℤ) := by
    push_cast
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hi
    have := mem_range.1 hj
    congr 2
    omega
  rw [← h2, ← h1]
  unfold faces
  have e : r + s + t + 2 = (d + 1) + 1 := by omega
  have e' : r + s + (t + 1) = d + 1 := by omega
  rw [e, e', Nat.choose_succ_succ (d + 1)]
  push_cast
  simp only [add_assoc]
  ring

end OMA.P_mo_363686_c2

open OMA.P_mo_363686_c2 OMA.S_mo_363686_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_363686_c2.main := by
  intro d r₁ s₁ t₁ r₂ s₂ t₂ hd hr₁ hr hs₂ hs h₁ h₂ e₁ e₂ m₁ m₂ k hk hkd
  constructor
  · intro hlt
    rw [faces_eq d r₁ s₁ t₁ k e₁, faces_eq d r₂ s₂ t₂ k e₂]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hr
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hs
    have harea : (p + 1) * s₂ = r₁ * (q + 1) := by nlinarith
    have hpq : p + 1 ≤ q + 1 := by
      by_contra hcon
      have : (q + 1) * r₁ < (p + 1) * s₂ :=
        Nat.mul_lt_mul'' (by omega) (by omega)
      nlinarith
    have key := rect (fun x => (d - 1 - x).choose k)
      (fun x y hxy => Nat.choose_le_choose k (by omega)) r₁ s₂ (p + 1) (q + 1)
      hr₁ (by omega) (by omega) hpq harea (by
        obtain ⟨n, hn⟩ : ∃ n, d - 1 - r₁ = n + 1 := ⟨d - 1 - r₁ - 1, by omega⟩
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        have a1 : (d - 1 - s₂).choose (l + 1) ≤ n.choose (l + 1) :=
          Nat.choose_le_choose _ (by omega)
        have a2 : 0 < n.choose l := Nat.choose_pos (by omega)
        show (d - 1 - s₂).choose (l + 1) < (d - 1 - r₁).choose (l + 1)
        rw [hn, Nat.choose_succ_succ']
        omega)
    have key' : ((∑ i ∈ Finset.range r₁, ∑ j ∈ Finset.range (s₂ + (q + 1)),
        (d - 1 - (i + j)).choose k : ℕ) : ℤ)
        < ((∑ i ∈ Finset.range (r₁ + (p + 1)), ∑ j ∈ Finset.range s₂,
        (d - 1 - (i + j)).choose k : ℕ) : ℤ) := by exact_mod_cast key
    simp only [← add_assoc] at key' ⊢
    linarith
  · intro hge
    unfold faces
    have z : ∀ n, n < k + 2 → ((n.choose (k + 2) : ℕ) : ℤ) = 0 := fun n hn => by
      rw [Nat.choose_eq_zero_of_lt hn]; rfl
    rw [z (s₁ + t₁ + 1) (by omega), z (r₁ + t₁ + 1) (by omega), z (t₁ + 1) (by omega),
      z (s₂ + t₂ + 1) (by omega), z (r₂ + t₂ + 1) (by omega), z (t₂ + 1) (by omega),
      ← e₁, ← e₂]
