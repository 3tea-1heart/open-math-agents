import OMAReductions.R_mo_498919_R1_H1_R1

-- Reduction mo-498919.R1.H1.R1.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_498919_R1_H1_R1_H2_R1

section
variable {G : Type} [Group G]

private def Two (x : G) : Prop := ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ a*b = x

private lemma shortOne (x : G) (hx : x*x = 1) :
    ∃ l : List G, l.length ≤ 1 ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = x := by
  by_cases e : x = 1
  · exact ⟨[],by simp,by simp,by simp [e]⟩
  have o : orderOf x = 2 := orderOf_eq_prime (by rw [pow_two,hx]) e
  exact ⟨[x],by simp,by simp [o],by simp⟩

private lemma shortTwo {x : G} (h : Two x) :
    ∃ l : List G, l.length ≤ 2 ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨p,hp,op,ep⟩ := shortOne a ha
  obtain ⟨q,hq,oq,eq⟩ := shortOne b hb
  refine ⟨p ++ q,by rw [List.length_append]; omega,?_,by rw [List.prod_append,ep,eq]⟩
  exact fun z hz => (List.mem_append.mp hz).elim (op z) (oq z)

private lemma product {a b : G} (ha : Two a) (hb : Two b) :
    ∃ l : List G, l.length ≤ 4 ∧ (∀ x ∈ l, orderOf x = 2) ∧ l.prod = a*b := by
  obtain ⟨p,hp,op,ep⟩ := shortTwo ha
  obtain ⟨q,hq,oq,eq⟩ := shortTwo hb
  refine ⟨p ++ q,by rw [List.length_append]; omega,?_,by rw [List.prod_append,ep,eq]⟩
  exact fun z hz => (List.mem_append.mp hz).elim (op z) (oq z)

private lemma stable (f : G ≃* G) {x : G} (hx : Two x) : Two (f x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨f a,f b,by rw [← map_mul,ha,map_one],by rw [← map_mul,hb,map_one],
    (map_mul f a b).symm⟩

private lemma reversed {x : G} (hx : Two x) : Two x⁻¹ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨b⁻¹,a⁻¹,by rw [← mul_inv_rev,hb,inv_one],by rw [← mul_inv_rev,ha,inv_one],
    (mul_inv_rev a b).symm⟩

private lemma invertiblePair {x : G} (h : ∃ t : G, t*t = 1 ∧ t*x*t = x⁻¹) : Two x := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t,t*x,ht,by rw [← mul_assoc,e,inv_mul_cancel],by rw [← mul_assoc,ht,one_mul]⟩

-- If g separates S from its translate, equality at density 1/2
-- would put the nontrivial square g² into the normal left stabilizer.
private lemma sparse [Finite G] [IsSimpleGroup G] (g : G)
    (miss : ∀ y, Two y → ¬ Two (g*y)) :
    2 * Nat.card {x : G // Two x} < Nat.card G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have unit : Two (1 : G) := ⟨1,1,one_mul _,one_mul _,one_mul _⟩
  have bad : ¬ Two g := by simpa using miss 1 unit
  have nontriv : g*g ≠ 1 := fun h => bad ⟨g,1,h,one_mul _,mul_one _⟩
  let S := Finset.univ.filter (fun x : G => Two x)
  let T := Finset.univ.filter (fun x : G => ¬ Two x)
  have hs (x : G) : x ∈ S ↔ Two x := by simp [S]
  have ht (x : G) : x ∈ T ↔ ¬ Two x := by simp [T]
  have split : S.card + T.card = Fintype.card G := by
    simpa only [Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) Two)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  change 2 * S.card < Fintype.card G
  by_contra! dense
  have full : S.image (g * ·) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact (ht _).mpr (miss y ((hs y).mp hy))
    · rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
      omega
  have swap (y : G) : Two y ↔ ¬ Two (g*y) := by
    refine ⟨miss y,fun h => ?_⟩
    have mem := (ht (g*y)).mpr h
    rw [← full] at mem
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp mem
    exact (mul_left_cancel eq : z = y) ▸ (hs z).mp hz
  let H : Subgroup G := {
    carrier := {a | ∀ y, Two (a*y) ↔ Two y}
    one_mem' := by intro y; rw [one_mul]
    mul_mem' := by
      intro a b ha hb y
      rw [mul_assoc]
      exact (ha (b*y)).trans (hb y)
    inv_mem' := by
      intro a ha y
      have h := ha (a⁻¹*y)
      rw [mul_inv_cancel_left] at h
      exact h.symm }
  have norm : H.Normal := by
    constructor
    intro a ha t y
    let f := MulAut.conj t
    have iffmap (z : G) : Two (f z) ↔ Two z :=
      ⟨fun h => by simpa using stable f.symm h,stable f⟩
    obtain ⟨z,rfl⟩ := f.surjective y
    change Two (f a * f z) ↔ Two (f z)
    rw [← map_mul,iffmap,iffmap]
    change ∀ z, Two (a*z) ↔ Two z at ha
    exact ha z
  have sq : g*g ∈ H := by
    intro y
    rw [mul_assoc]
    have h := swap y
    rw [swap (g*y),not_not] at h
    exact h.symm
  rcases norm.eq_bot_or_eq_top with h | h
  · rw [h,Subgroup.mem_bot] at sq
    exact nontriv sq
  · have all : g ∈ H := by rw [h]; exact Subgroup.mem_top _
    change ∀ z, Two (g*z) ↔ Two z at all
    exact miss 1 unit ((all 1).mpr unit)
end

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    let S := fun x : G => ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ a*b = x
    2 * Nat.card {x : G // S x} < Nat.card G →
    (∀ x : G, IsConj x x⁻¹ → S x) →
    ∀ l : List G, l.length = 5 → (∀ a ∈ l, orderOf a = 2) →
      l.Pairwise (fun x y => x*y ≠ y*x) → ¬ S (l.take 3).prod → ¬ S l.prod →
      ∃ a b : G, IsConj a a⁻¹ ∧ IsConj b b⁻¹ ∧
        IsConj (a*b) l.prod

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    let S := fun x : G => ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ a*b = x
    2 * Nat.card {x : G // S x} < Nat.card G →
    (∃ x : G, IsConj x x⁻¹ ∧ ¬ S x) →
    ∀ l : List G, l.length = 5 → (∀ a ∈ l, orderOf a = 2) →
      l.Pairwise (fun x y => x*y ≠ y*x) → ¬ S (l.take 3).prod → ¬ S l.prod →
      ∃ a b : G, (∃ t : G, t*t = 1 ∧ t*a*t = a⁻¹) ∧
        (∃ t : G, t*t = 1 ∧ t*b*t = b⁻¹) ∧
        IsConj (a*b) l.prod

theorem main : H1 → H2 → OMA.R_mo_498919_R1_H1_R1.H2 := by
  classical
  intro good weak G _ _ _ nc l len letters pairs
  by_contra no
  have miss (y : G) (hy : Two y) : ¬ Two (l.prod*y) := by
    intro h
    apply no
    simpa only [mul_inv_cancel_right] using product h (reversed hy)
  have size := sparse l.prod miss
  have bad : ¬ Two l.prod := by
    simpa using miss 1 ⟨1,1,one_mul _,one_mul _,one_mul _⟩
  have prefixBad : ¬ Two (l.take 3).prod := by
    intro h
    obtain ⟨m,hm,om,em⟩ := shortTwo h
    refine no ⟨m ++ l.drop 3,?_,?_,?_⟩
    · rw [List.length_append,List.length_drop,len]
      omega
    · intro z hz
      exact (List.mem_append.mp hz).elim (om z) (fun ht => letters z (List.mem_of_mem_drop ht))
    · rw [List.prod_append,em,← List.prod_append,List.take_append_drop]
  have cover : ∃ a b : G, Two a ∧ Two b ∧ IsConj (a*b) l.prod := by
    by_cases all : ∀ x : G, IsConj x x⁻¹ → Two x
    · obtain ⟨a,b,ha,hb,c⟩ := good G nc size all l len letters pairs prefixBad bad
      exact ⟨a,b,all _ ha,all _ hb,c⟩
    · push Not at all
      obtain ⟨a,b,ha,hb,c⟩ := weak G nc size all l len letters pairs prefixBad bad
      exact ⟨a,b,invertiblePair ha,invertiblePair hb,c⟩
  obtain ⟨a,b,ha,hb,c⟩ := cover
  obtain ⟨u,hu⟩ := isConj_iff.mp c
  have eq : MulAut.conj u a * MulAut.conj u b = l.prod := by rw [← map_mul]; exact hu
  apply no
  rw [← eq]
  exact product (stable _ ha) (stable _ hb)

end OMA.R_mo_498919_R1_H1_R1_H2_R1
