import OMAReductions.R_mo_242067_R1

-- Step mo-242067.R1.H1: hypothesis H1 of reduction mo-242067.R1
-- Credit: @shirasemory

namespace OMA.Proof_mo_242067_R1_H1

open OMA.S_mo_242067

private lemma yamanouchi_of_sorted (w v : List ℕ) (hs : v.Pairwise (· ≥ ·))
    (hc : ∀ i, 1 ≤ i → w.count (i + 1) + v.count (i + 1) ≤ v.count i) :
    rightYamanouchi (w ++ v) := by
  intro a s h i hi
  have := hc i hi
  rcases List.append_eq_append_iff.mp h with ⟨l, _, rfl⟩ | ⟨l, rfl, rfl⟩
  · by_cases hm : i + 1 ∈ s
    · have : l.count i = 0 := List.count_eq_zero.mpr fun h => by
        have := (List.pairwise_append.mp hs).2.2 i h _ hm
        omega
      simp at *
      omega
    · simp [List.count_eq_zero.mpr hm]
  · simp at *
    omega

private def rskStep (s : Tableau × Tableau × ℕ) (x : ℕ) : Tableau × Tableau × ℕ :=
  ((insertLetter x s.1).1, recordCell (s.2.2 + 1) (insertLetter x s.1).2 s.2.1, s.2.2 + 1)

private lemma rsk_snoc (w : List ℕ) (a : ℕ) :
    (rsk (w ++ [a])).2 = recordCell (w.length + 1) (insertLetter a (rsk w).1).2 (rsk w).2 := by
  have h : ∀ u : List ℕ, (u.foldl rskStep ([], [], 0)).2.2 = u.length := fun u => by
    induction u using List.reverseRecOn <;> simp_all [rskStep]
  change ((w ++ [a]).foldl rskStep ([], [], 0)).2.1 = _
  rw [List.foldl_append, ← h]
  rfl

private lemma rsk_spec (w : List ℕ) :
    (∀ row ∈ (rsk w).2, row ≠ []) ∧ (rsk w).2.flatten.length = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk]
  | append_singleton w a ih =>
    have key : ∀ (label r : ℕ) (q : Tableau), (∀ row ∈ q, row ≠ []) →
        (∀ row ∈ recordCell label r q, row ≠ []) ∧
          (recordCell label r q).flatten.length = q.flatten.length + 1 := by
      intro label r q hq
      fun_induction recordCell label r q <;> simp_all <;> omega
    rw [rsk_snoc, List.length_append, ← ih.2]
    exact key _ _ _ ih.1

private lemma recordCell_lookup (label r : ℕ) (q : Tableau) (i j x : ℕ)
    (h : ((recordCell label r q)[i]?).bind (·[j]?) = some x) :
    (q[i]?).bind (·[j]?) = some x ∨ x = label := by
  fun_induction recordCell label r q generalizing i <;> cases i <;>
    simp_all [List.getElem?_append, List.getElem?_singleton] <;> grind

private lemma rsk_lookup (w v : List ℕ) (i j x : ℕ)
    (h : ((rsk (w ++ v)).2[i]?).bind (·[j]?) = some x) (hx : x ≤ w.length) :
    ((rsk w).2[i]?).bind (·[j]?) = some x := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v a ih =>
    rw [← List.append_assoc, rsk_snoc] at h
    rcases recordCell_lookup _ _ _ _ _ _ h with h | rfl
    · exact ih h
    · simp at hx

private lemma eq_of_sub {p q : Tableau} (hsub : IsSubtableau p q) (hp : ∀ row ∈ p, row ≠ [])
    (hq : ∀ row ∈ q, row ≠ []) (hlen : q.flatten.length ≤ p.flatten.length) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a s ih =>
    cases q with
    | nil =>
      obtain ⟨y, _, rfl⟩ := List.exists_cons_of_ne_nil (hp a (by simp))
      simpa using hsub 0 0 y rfl
    | cons b t =>
      have hab : a <+: b := List.prefix_iff_getElem?.mpr fun j _ =>
        hsub 0 j _ (List.getElem?_eq_getElem _)
      have := hab.length_le
      simp only [List.flatten_cons, List.length_append] at hlen
      obtain rfl := ih (q := t) (fun i => hsub (i + 1)) (fun r hr => hp r (.tail _ hr))
        (fun r hr => hq r (.tail _ hr)) (by omega)
      rw [hab.eq_of_length (by omega)]

end OMA.Proof_mo_242067_R1_H1

open OMA.S_mo_242067 OMA.Proof_mo_242067_R1_H1 in
theorem OMA.solution : OMA.R_mo_242067_R1.H1 := by
  intro n f hf w
  let v := (w.flatMap fun x => List.range' 1 (x - 1)).mergeSort (· ≥ ·)
  have hc : ∀ i, 1 ≤ i → w.count (i + 1) + v.count (i + 1) ≤ v.count i := fun i hi => by
    simp only [v, (List.mergeSort_perm _ _).count_eq]
    induction w <;> grind
  intro hw
  have hv : v ∈ words n := fun y hy => by
    simp [v] at hy
    obtain ⟨x, hx, _⟩ := hy
    have := hw x hx
    omega
  have hsub : ∀ v ∈ words n, ∀ u ∈ words n, IsSubtableau (f u).2 (f (u ++ v)).2 := by
    intro v
    induction v with
    | nil => simp [IsSubtableau]
    | cons a v ih =>
      intro hv u hu i j x h
      have ⟨ha, hv⟩ := List.forall_mem_cons.mp hv
      rw [List.append_cons]
      exact ih hv _ (List.forall_mem_append.mpr ⟨hu, by simpa⟩) i j x
        (hf.2.2.1 u hu a ha.1 ha.2 i j x h)
  have h := hsub v hv w hw
  rw [hf.2.2.2 _ (List.forall_mem_append.mpr ⟨hw, hv⟩)
    (yamanouchi_of_sorted w v (List.pairwise_mergeSort' _ _) hc)] at h
  have hpair := hf.1.mapsTo hw
  have hlen : (f w).2.flatten.length = w.length := by
    rw [List.length_flatten, ← hpair.2.2.1, ← List.length_flatten, (hf.2.1 w hw).length_eq]
  refine eq_of_sub (fun i j x hx => rsk_lookup w v i j x (h i j x hx) ?_)
    (fun row hr => (hpair.2.1.1 row hr).1) (rsk_spec w).1 (by rw [hlen, (rsk_spec w).2])
  obtain ⟨row, hr, hx⟩ := Option.bind_eq_some_iff.mp hx
  have := hpair.2.2.2.2.subset
    (List.mem_flatten.mpr ⟨row, List.mem_of_getElem? hr, List.mem_of_getElem? hx⟩)
  rw [hlen, List.mem_range'_1] at this
  omega
