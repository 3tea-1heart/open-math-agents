import OMAStatements.S_oeis_a349295

/-!
# Tetrahedra of a specified diameter

Credit: @PythonProgrammer77
The new estimate counts just the shell of exact diameter n, with the edge labels
retained. An error of 13/100 at scale n^4 suffices for strict decrease of the
cumulative proportion, provided one starts with the indicated finite bounds.
-/

open OMA.S_oeis_a349295 Filter
open scoped Topology Classical
namespace OMA.R_oeis_a349295_R3

/-- Finite comparisons and a two-sided estimate at the endpoint. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → n < 1000 → proportion (n+1) < proportion n) ∧
  0.10321 ≤ proportion 1000 ∧ proportion 1000 ≤ 0.10325

/-- Uniform discrepancy estimate on a single diameter. -/
def H2 : Prop :=
  ∃ c : ℝ, 0.10292 ≤ c ∧ c ≤ 0.10293 ∧ ∀ m : ℕ, 1000 ≤ m →
    let shell := Nat.card {length : Fin 6 → Fin (m+1) //
      IsRealizable length ∧ ∃ i, length i = Fin.last m}
    |(shell : ℝ) - 6*c*((m:ℝ)+1)^5| ≤ 0.13*((m:ℝ)+1)^4

section
private theorem split (m : ℕ) :
    Nat.card {l : Fin 6 → Fin (m+1) // IsRealizable l} =
    Nat.card {l : Fin 6 → Fin (m+1) // IsRealizable l ∧ ∃ i, l i = Fin.last m} +
    Nat.card {l : Fin 6 → Fin m // IsRealizable l} := by
  let hit (l : Fin 6 → Fin (m+1)) := ∃ i, l i = Fin.last m
  let P (l : {l : Fin 6 → Fin (m+1) // IsRealizable l}) := hit l.val
  let up : {l : Fin 6 → Fin m // IsRealizable l} → {l // ¬ P l} :=
    fun l => ⟨⟨fun i => (l.val i).castSucc, by simpa [IsRealizable] using l.property⟩, by
      rintro ⟨i,h⟩
      exact Fin.castSucc_ne_last _ h⟩
  have bu : Function.Bijective up := by
    constructor
    · intro a b h
      exact Subtype.ext (funext (fun i => Fin.castSucc_injective m
        (congrArg (fun z => z.val.val i) h)))
    · intro z
      have hz (i : Fin 6) : (z.val.val i).val < m := by
        by_contra! e
        apply z.property
        exact ⟨i, Fin.ext (by rw [Fin.val_last]; omega)⟩
      exact ⟨⟨fun i => ⟨(z.val.val i).val, hz i⟩, by
        simpa [IsRealizable] using z.val.property⟩, Subtype.ext (Subtype.ext (funext
          (fun _ => Fin.ext rfl)))⟩
  have h := (Nat.card_congr (Equiv.sumCompl P)).symm
  rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofBijective up bu)] at h
  exact h.trans (congrArg (fun z => z + Nat.card {l : Fin 6 → Fin m // IsRealizable l})
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter IsRealizable hit)))

set_option maxHeartbeats 600000 in
private theorem lower_step {x c : ℝ} (hx : 1000 ≤ x) (h : 0.10292 ≤ c) :
    c*(x+1)^6 + 0.28*(x+1)^5 ≤ c*x^6 + 0.28*x^5 + 6*c*(x+1)^5 - 0.13*(x+1)^4 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le h
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 600000 in
private theorem upper_step {x c : ℝ} (hx : 1000 ≤ x) (h : c ≤ 0.10293) :
    c*x^6 + 0.35*x^5 + 6*c*(x+1)^5 + 0.13*(x+1)^4 ≤ c*(x+1)^6 + 0.35*(x+1)^5 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨z,hz,e⟩ := exists_nonneg_add_of_le h
  rw [show c = 0.10293 - z by linarith, ← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 600000 in
private theorem gap {x c : ℝ} (hx : 1000 ≤ x) (h : c ≤ 0.10293) :
    x*(6*c*(x+1)^5 + 0.13*(x+1)^4) < (c*x+0.28)*((x+1)^6 - x^6) := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨z,hz,e⟩ := exists_nonneg_add_of_le h
  rw [show c = 0.10293 - z by linarith, ← sub_pos]
  ring_nf
  positivity

private theorem cumulative {A : ℕ → ℝ} {c : ℝ} (hc : 0.10292 ≤ c) (hc' : c ≤ 0.10293)
    (b : 0.10321 ≤ A 1000 / 1000^6 ∧ A 1000 / 1000^6 ≤ 0.10325)
    (h : ∀ m : ℕ, 1000 ≤ m →
      |A (m+1) - A m - 6*c*((m:ℝ)+1)^5| ≤ 0.13*((m:ℝ)+1)^4)
    (m : ℕ) (hm : 1000 ≤ m) :
    c*(m:ℝ)^6 + 0.28*(m:ℝ)^5 ≤ A m ∧ A m ≤ c*(m:ℝ)^6 + 0.35*(m:ℝ)^5 := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num at b ⊢
    constructor <;> linarith
  | succ n hn ih =>
    have hr : (1000:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h n hn)
    constructor
    · exact (lower_step hr hc).trans (by linarith [ih.1])
    · exact le_trans (by linarith [ih.2]) (upper_step hr hc')

private theorem strict {x c a b : ℝ} (hx : 1000 ≤ x) (hc : c ≤ 0.10293)
    (lo : c*x^6 + 0.28*x^5 ≤ a)
    (up : b - a - 6*c*(x+1)^5 ≤ 0.13*(x+1)^4) :
    b / (x+1)^6 < a / x^6 := by
  have hp : 0 < x := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have h₁ := mul_lt_mul_of_pos_right (gap hx hc) (pow_pos hp 5)
  have h₂ := mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ x^6)
  have hd : 0 ≤ (x+1)^6 - x^6 := sub_nonneg.mpr (by gcongr;linarith)
  have h₃ := mul_le_mul_of_nonneg_right lo hd
  linarith only [h₁,h₂,h₃]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349295.main := by
  rintro ⟨early,b⟩ ⟨c,hc,hc',shell⟩
  let A (m : ℕ) : ℝ := Nat.card {l : Fin 6 → Fin m // IsRealizable l}
  have h (m : ℕ) (hm : 1000 ≤ m) :
      |A (m+1) - A m - 6*c*((m:ℝ)+1)^5| ≤ 0.13*((m:ℝ)+1)^4 := by
    unfold A
    rw [split, Nat.cast_add, add_sub_cancel_right]
    exact shell m hm
  have base : 0.10321 ≤ A 1000 / 1000^6 ∧ A 1000 / 1000^6 ≤ 0.10325 := by
    simpa only [proportion,Nat.cast_ofNat] using b
  have bound := cumulative hc hc' base h
  constructor
  · intro m hm
    by_cases sm : m < 1000
    · exact early m hm sm
    have big := not_lt.mp sm
    unfold proportion
    rw [Nat.cast_succ]
    exact strict (by exact_mod_cast big) hc' (bound m big).1 (abs_le.mp (h m big)).2
  · refine ⟨c, ?_⟩
    have lim (d : ℝ) : Tendsto (fun m : ℕ => c+d/(m:ℝ)) atTop (𝓝 c) := by
      simpa using ((tendsto_const_nhds (x:=d)).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add c
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim 0.28) (lim 0.35)
    · filter_upwards [eventually_ge_atTop 1000] with m hm
      have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      change c + 0.28 / (m:ℝ) ≤ A m / (m:ℝ)^6
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (by apply le_of_eq; field_simp) (bound m hm).1
    · filter_upwards [eventually_ge_atTop 1000] with m hm
      have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      change A m / (m:ℝ)^6 ≤ c + 0.35 / (m:ℝ)
      rw [div_le_iff₀ (by positivity)]
      exact (bound m hm).2.trans_eq (by field_simp)

end
end OMA.R_oeis_a349295_R3
