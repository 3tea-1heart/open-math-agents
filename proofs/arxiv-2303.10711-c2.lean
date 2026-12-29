import OMAStatements.S_arxiv_2303_10711_c2

namespace OMA.P_arxiv_2303_10711_c2

open FirstOrder Filter Topology OMA.S_arxiv_2303_10711_c2

def compl {L : FirstOrder.Language.{0, 0}} {n : ℕ} (M : L.Structure (Fin n)) : L.Structure (Fin n) where
  funMap := fun f xs => M.funMap f xs
  RelMap := fun s xs => ¬ M.RelMap s xs

lemma compl_compl {L : FirstOrder.Language.{0, 0}} {n : ℕ} (M : L.Structure (Fin n)) : compl (compl M) = M := by
  apply FirstOrder.Language.Structure.ext
  · rfl
  · funext m s xs
    exact propext not_not

lemma finite_structure {L : FirstOrder.Language.{0, 0}} (hL : L.IsRelational) (hf : Finite (Σ r, L.Relations r))
    (n : ℕ) : Finite (L.Structure (Fin n)) := by
  let F : L.Structure (Fin n) → ((p : Σ r, L.Relations r) → (Fin p.1 → Fin n) → Prop) :=
    fun M p xs => M.RelMap p.2 xs
  refine Finite.of_injective F ?_
  intro M N h
  apply FirstOrder.Language.Structure.ext
  · funext m f
    exact (hL m).elim f
  · funext m s xs
    exact congrFun (congrFun h ⟨m, s⟩) xs

def diag {L : FirstOrder.Language.{0, 0}} {r : ℕ} (R : L.Relations r) : L.Formula Unit :=
  R.formula (fun _ => FirstOrder.Language.Term.var ())

lemma typ_iff {L : FirstOrder.Language.{0, 0}} {r : ℕ} (R : L.Relations r) {n : ℕ} (M : L.Structure (Fin n)) :
    IsTypical (diag R) M ↔ Nat.card {x : Fin n // ¬ M.RelMap R (fun _ => x)} <
      Nat.card {x : Fin n // M.RelMap R (fun _ => x)} := by
  letI := M
  have h : ∀ x : Fin n, (diag R).Realize (fun _ => x) ↔ M.RelMap R (fun _ => x) := by
    intro x
    simp [diag, FirstOrder.Language.Formula.realize_rel]
  unfold IsTypical
  simp only [h]

lemma typ_compl {L : FirstOrder.Language.{0, 0}} {r : ℕ} (R : L.Relations r) {n : ℕ} (hn : Odd n)
    (M : L.Structure (Fin n)) : IsTypical (diag R) (compl M) ↔ ¬ IsTypical (diag R) M := by
  classical
  rw [typ_iff, typ_iff]
  have h : Nat.card {x : Fin n // M.RelMap R (fun _ => x)} +
      Nat.card {x : Fin n // ¬ M.RelMap R (fun _ => x)} = n := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_fin]
  have h2 : ∀ x : Fin n, (compl M).RelMap R (fun _ => x) ↔ ¬ M.RelMap R (fun _ => x) := fun _ => Iff.rfl
  simp only [h2, not_not]
  obtain ⟨k, hk⟩ := hn
  omega

lemma degree_odd {L : FirstOrder.Language.{0, 0}} (hL : L.IsRelational) (hf : Finite (Σ r, L.Relations r))
    {r : ℕ} (R : L.Relations r) {n : ℕ} (hn : Odd n) : typicalityDegree (diag R) n = 1 / 2 := by
  classical
  haveI := finite_structure hL hf n
  haveI : Nonempty (L.Structure (Fin n)) := ⟨⟨fun {m} f => ((hL m).elim f), fun _ _ => True⟩⟩
  have e : {M : L.Structure (Fin n) // IsTypical (diag R) M} ≃
      {M : L.Structure (Fin n) // ¬ IsTypical (diag R) M} :=
    Equiv.subtypeEquiv ⟨compl, compl, compl_compl, compl_compl⟩
      (fun M => by simp [typ_compl R hn M])
  have h : Nat.card {M : L.Structure (Fin n) // IsTypical (diag R) M} +
      Nat.card {M : L.Structure (Fin n) // ¬ IsTypical (diag R) M} = Nat.card (L.Structure (Fin n)) := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]
  rw [← Nat.card_congr e] at h
  have hpos : 0 < Nat.card (L.Structure (Fin n)) := Nat.card_pos
  unfold typicalityDegree
  rw [← h] at hpos ⊢
  have : (0 : ℝ) < Nat.card {M : L.Structure (Fin n) // IsTypical (diag R) M} := by
    exact_mod_cast (by omega : 0 < Nat.card {M : L.Structure (Fin n) // IsTypical (diag R) M})
  push_cast
  field_simp
  norm_num

end OMA.P_arxiv_2303_10711_c2

open FirstOrder Filter Topology OMA.S_arxiv_2303_10711_c2 OMA.P_arxiv_2303_10711_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_10711_c2.main := by
  rintro L hL hf - ⟨r, -, ⟨R⟩⟩ hlaw
  have hodd : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * k + 1)) tendsto_id
  have key : ∀ c : ℝ, Tendsto (typicalityDegree (diag R)) atTop (𝓝 c) → c = 1 / 2 := by
    intro c hc
    have h1 := hc.comp hodd
    have h2 : (typicalityDegree (diag R) ∘ fun k : ℕ => 2 * k + 1) = fun _ => (1 / 2 : ℝ) := by
      funext k
      exact degree_odd hL hf R ⟨k, rfl⟩
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  rcases hlaw (diag R) with h | h
  · have := key _ h
    norm_num at this
  · have := key _ h
    norm_num at this
