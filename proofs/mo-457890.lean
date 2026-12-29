import OMAStatements.S_mo_457890
/- References:
Sam King, A variation of necklace splitting, 2023. https://mathoverflow.net/questions/457890
-/

namespace Necklace457890

/- Six pairs of necklaces of length sixteen suffice. For a fixed
   permutation it is enough to compare the counts of the first two
   colors for each possible cut. -/

/- A cut is determined by the first three piece lengths. The fourth
piece is the remaining suffix. -/

def pieces (top : List (Fin 3)) (a b c : ℕ) : Fin 4 → List (Fin 3) :=
  ![top.take a, (top.drop a).take b, ((top.drop a).drop b).take c,
    (((top.drop a).drop b).drop c)]

def balanced (top : List (Fin 3)) (bottom : List Bool) : Prop :=
  ∀ c : Fin 3, (top.zip bottom).count (c, true) = (top.zip bottom).count (c, false)

theorem pieces_eq {top : List (Fin 3)} (p : Fin 4 → List (Fin 3))
    (h : (List.ofFn p).flatten = top) :
    p = pieces top (p 0).length (p 1).length (p 2).length := by
  have ht : p 0 ++ (p 1 ++ (p 2 ++ p 3)) = top := by
    rw [← h]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rfl
  funext i
  fin_cases i <;> rw [← ht] <;> simp [pieces]

def balancedBool (top : List (Fin 3)) (bottom : List Bool) : Bool :=
  let pairs := top.zip bottom
  (pairs.count (0, true) == pairs.count (0, false)) &&
  (pairs.count (1, true) == pairs.count (1, false))

theorem balanced_bool {top : List (Fin 3)} {bottom : List Bool}
    (h : balanced top bottom) : balancedBool top bottom = true := by
  simp [balancedBool, h 0, h 1]

def checked (top : List (Fin 3)) (bottom : List Bool) (order : List (Fin 4))
    (a : ℕ) : Bool :=
  (List.range (top.length + 1 - a)).all fun b =>
    (List.range (top.length + 1 - a - b)).all fun c =>
      !balancedBool ((order.map (pieces top a b c)).flatten) bottom

theorem checked_sound (top : List (Fin 3)) (bottom : List Bool)
    (order : List (Fin 4)) (perm : Equiv.Perm (Fin 4))
    (horder : List.ofFn perm = order)
    (cert : ∀ a : Fin (top.length + 1), checked top bottom order a = true)
    (p : Fin 4 → List (Fin 3)) (h : (List.ofFn p).flatten = top) :
    ¬ balanced (List.ofFn (p ∘ perm)).flatten bottom := by
  let a := (p 0).length
  let b := (p 1).length
  let c := (p 2).length
  have hlen : a + b + c ≤ top.length := by
    rw [← h]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append]
    change a + b + c ≤ a + (b + (c + (p 3).length))
    omega
  have ha : a < top.length + 1 := by omega
  have hb : b ∈ List.range (top.length + 1 - a) := List.mem_range.mpr (by omega)
  have hc : c ∈ List.range (top.length + 1 - a - b) := List.mem_range.mpr (by omega)
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp (cert ⟨a, ha⟩) b hb) c hc
  have realOrder : order.map (pieces top a b c) = List.ofFn (p ∘ perm) := by
    rw [← horder, List.map_ofFn]
    rw [← pieces_eq p h]
  intro hbal
  rw [realOrder, balanced_bool hbal] at hcert
  exact Bool.false_ne_true hcert


structure NecklacePair where
  top : List (Fin 3)
  bottom : List Bool

def Valid (test : NecklacePair) : Prop :=
  test.top.length = 16 ∧ test.bottom.length = 16 ∧
    (∀ c : Fin 3, 0 < test.top.count c ∧ Even (test.top.count c)) ∧
    test.bottom.count true = test.bottom.count false


def test (p : List (Fin 4)) : NecklacePair :=
  if p = [3,0,2,1] then
    ⟨[0,0,0,0,0,0,1,0,1,1,1,2,2,2,0,2], ([0,0,1,0,0,0,0,0,1,1,1,1,1,0,1,1] : List ℕ).map (· == 1)⟩ else
  if p = [2,1,3,0] then
    ⟨[0,1,0,0,0,2,2,2,1,2,1,1,1,1,1,1], ([0,0,1,0,0,0,0,0,1,1,1,1,1,0,1,1] : List ℕ).map (· == 1)⟩ else
  if p ∈ [[1,0,3,2],[2,0,3,1]] then
    ⟨[0,0,0,0,0,1,1,1,2,1,2,2,0,2,2,2], ([0,0,1,0,0,0,0,0,1,0,1,1,1,1,1,1] : List ℕ).map (· == 1)⟩ else
  if p ∈ [[0,2,1,3],[1,3,0,2]] then
    ⟨[0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2], ([0,0,0,1,1,1,1,1,0,0,0,0,0,1,1,1] : List ℕ).map (· == 1)⟩ else
  if p ∈ [[1,0,2,3],[1,2,0,3],[2,0,1,3],[2,1,0,3],[3,1,0,2]] then
    ⟨[0,0,0,0,0,0,0,0,0,1,1,1,0,1,2,2], ([0,0,0,0,0,1,1,0,1,1,1,1,1,1,0,0] : List ℕ).map (· == 1)⟩ else
  ⟨[0,0,1,2,1,1,1,2,2,2,2,2,2,2,2,2], ([0,0,1,1,1,1,1,1,0,1,1,0,0,0,0,0] : List ℕ).map (· == 1)⟩

def rulesOut (p : List (Fin 4)) : Prop :=
  Valid (test p) ∧ ∀ a : Fin 17, checked (test p).top (test p).bottom p a = true

set_option synthInstance.maxSize 512 in
instance (p : List (Fin 4)) : Decidable (rulesOut p) := by
  unfold rulesOut Valid
  infer_instance

-- Check each order separately to keep the kernel's working set small.
def orders := ([0,1,2,3] : List (Fin 4)).permutations'

abbrev verdict (i : Fin 24) := rulesOut (orders.get i)

lemma v0 : verdict 0 := by decide +kernel
lemma v1 : verdict 1 := by decide +kernel
lemma v2 : verdict 2 := by decide +kernel
lemma v3 : verdict 3 := by decide +kernel
lemma v4 : verdict 4 := by decide +kernel
lemma v5 : verdict 5 := by decide +kernel
lemma v6 : verdict 6 := by decide +kernel
lemma v7 : verdict 7 := by decide +kernel
lemma v8 : verdict 8 := by decide +kernel
lemma v9 : verdict 9 := by decide +kernel
lemma v10 : verdict 10 := by decide +kernel
lemma v11 : verdict 11 := by decide +kernel
lemma v12 : verdict 12 := by decide +kernel
lemma v13 : verdict 13 := by decide +kernel
lemma v14 : verdict 14 := by decide +kernel
lemma v15 : verdict 15 := by decide +kernel
lemma v16 : verdict 16 := by decide +kernel
lemma v17 : verdict 17 := by decide +kernel
lemma v18 : verdict 18 := by decide +kernel
lemma v19 : verdict 19 := by decide +kernel
lemma v20 : verdict 20 := by decide +kernel
lemma v21 : verdict 21 := by decide +kernel
lemma v22 : verdict 22 := by decide +kernel
lemma v23 : verdict 23 := by decide +kernel

lemma coverage (p) (hp : p ∈ orders) : rulesOut p := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  change Fin 24 at i
  change verdict i
  fin_cases i
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8
  · exact v9
  · exact v10
  · exact v11
  · exact v12
  · exact v13
  · exact v14
  · exact v15
  · exact v16
  · exact v17
  · exact v18
  · exact v19
  · exact v20
  · exact v21
  · exact v22
  · exact v23

end Necklace457890

open Necklace457890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457890.main) := by
  intro h
  obtain ⟨perm,works⟩ := h 16 3 (by decide) (by decide)
  have ho : List.ofFn perm ∈ ([0,1,2,3] : List (Fin 4)).permutations' := by
    apply List.mem_permutations'.mpr
    change (List.ofFn (id ∘ perm)).Perm (List.ofFn (id : Fin 4 → Fin 4))
    exact perm.ofFn_comp_perm id
  obtain ⟨⟨ht,hb,hc,he⟩,cert⟩ := coverage _ ho
  obtain ⟨p,hp,ok⟩ := works _ _ ht hb hc he
  exact checked_sound _ _ _ perm rfl (by rwa [ht]) p hp ok
