import OMAReductions.R_mo_498919_R1

namespace OMA.R_mo_498919_R1_H1_R1

/-- The even-order input is independent of the word problem. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) → 2 ∣ Nat.card G

/-- Only the noncommuting five-letter configuration remains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    ∀ l : List G, l.length = 5 → (∀ a ∈ l, orderOf a = 2) →
      l.Pairwise (fun x y => x * y ≠ y * x) →
      ∃ m : List G, m.length ≤ 4 ∧ (∀ a ∈ m, orderOf a = 2) ∧ m.prod = l.prod

section
variable {G : Type} [Group G]

-- Move the later commuting letter left across the whole intervening word.
private lemma merge (x y : G) (p q : List G) (hx : orderOf x = 2)
    (hy : orderOf y = 2) (comm : Commute x y)
    (hp : ∀ a ∈ p, orderOf a = 2) (hq : ∀ a ∈ q, orderOf a = 2) :
    ∃ m : List G, m.length < (x :: (p ++ y :: q)).length ∧
      (∀ a ∈ m, orderOf a = 2) ∧ m.prod = (x :: (p ++ y :: q)).prod := by
  let e := MulAut.conj y⁻¹
  let r := p.map e ++ q
  have len : r.length = p.length + q.length := by simp [r]
  have letters : ∀ a ∈ r, orderOf a = 2 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact (e.orderOf_eq b).trans (hp b hb)
    · exact hq _ h
  have prod : (x :: (p ++ y :: q)).prod = (x*y) * r.prod := by
    simp only [r,List.prod_cons,List.prod_append,← map_list_prod,e,MulAut.conj_apply]
    group
  by_cases unit : x*y = 1
  · refine ⟨r,?_,letters,?_⟩
    · simp only [List.length_cons,List.length_append,len]
      omega
    · rw [prod,unit,one_mul]
  have ord : orderOf (x*y) = 2 := by
    apply orderOf_eq_prime _ unit
    rw [comm.mul_pow, (orderOf_eq_prime_iff.mp hx).1, (orderOf_eq_prime_iff.mp hy).1, one_mul]
  refine ⟨x*y :: r,?_,?_,?_⟩
  · simp only [List.length_cons,List.length_append,len]
    omega
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ord
    · exact letters a h
  · rw [List.prod_cons,prod]

private lemma shorten (l : List G) (hl : ∀ a ∈ l, orderOf a = 2)
    (bad : ¬ l.Pairwise (fun x y => x*y ≠ y*x)) :
    ∃ m : List G, m.length < l.length ∧ (∀ a ∈ m, orderOf a = 2) ∧ m.prod = l.prod := by
  induction l with
  | nil => exact (bad .nil).elim
  | cons x t ih =>
    have hx := hl x (by simp)
    have ht : ∀ a ∈ t, orderOf a = 2 := fun a h => hl a (List.mem_cons_of_mem _ h)
    by_cases pair : ∀ y ∈ t, x*y ≠ y*x
    · obtain ⟨m,lt,hm,eq⟩ := ih ht (fun h => bad (List.pairwise_cons.mpr ⟨pair,h⟩))
      refine ⟨x :: m, Nat.succ_lt_succ lt,?_,by rw [List.prod_cons,List.prod_cons,eq]⟩
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact hm _ h
    push Not at pair
    obtain ⟨y,hy,c⟩ := pair
    have oy := ht y hy
    obtain ⟨p,q,eq⟩ := List.append_of_mem hy
    subst t
    exact merge x y p q hx oy c
      (fun a h => ht a (List.mem_append.mpr (.inl h)))
      (fun a h => ht a (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))))

private lemma generate [IsSimpleGroup G] (t : G) (ht : orderOf t = 2) :
    Subgroup.closure {x : G | orderOf x = 2} = ⊤ := by
  have normal : Subgroup.normalClosure ({t} : Set G) = ⊤ := by
    rcases (Subgroup.normalClosure_normal (s := ({t} : Set G))).eq_bot_or_eq_top with h | h
    · have mem : t ∈ Subgroup.normalClosure ({t} : Set G) :=
        Subgroup.subset_normalClosure (Set.mem_singleton t)
      rw [h,Subgroup.mem_bot] at mem
      exact ((orderOf_eq_prime_iff.mp ht).2 mem).elim
    · exact h
  apply top_unique
  rw [← normal]
  apply Subgroup.closure_mono
  intro x hx
  obtain ⟨a,ha,conj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨u,hu⟩ := isConj_iff.mp conj
  have at' : a = t := ha
  change orderOf x = 2
  rw [← hu,at',← MulAut.conj_apply]
  exact ((MulAut.conj u).orderOf_eq t).trans ht
end

theorem main : H1 → H2 → OMA.R_mo_498919_R1.H1 := by
  intro even five G _ _ _ noncomm g
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2 (even G noncomm)
  let P := fun z : G => ∃ l : List G, l.length ≤ 4 ∧ (∀ a ∈ l, orderOf a = 2) ∧ l.prod = z
  have step : ∀ x : G, orderOf x = 2 → ∀ y, P y → P (x*y) := by
    rintro x hx y ⟨l,len,letters,rfl⟩
    have valid : ∀ a ∈ x :: l, orderOf a = 2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hx
      · exact letters _ h
    change P (x :: l).prod
    by_cases short : (x :: l).length ≤ 4
    · exact ⟨_,short,valid,rfl⟩
    have eq : (x :: l).length = 5 := by rw [List.length_cons] at short ⊢; omega
    by_cases pair : (x :: l).Pairwise (fun a b => a*b ≠ b*a)
    · exact five G noncomm _ eq valid pair
    obtain ⟨m,lt,hm,prod⟩ := shorten _ valid pair
    exact ⟨m,by omega,hm,prod⟩
  have mem : g ∈ Subgroup.closure {x : G | orderOf x = 2} := by
    rw [generate t ht]
    exact Subgroup.mem_top _
  refine Subgroup.closure_induction_left (p := fun z _ => P z) ?_ ?_ ?_ mem
  · exact ⟨[],by simp,by simp,rfl⟩
  · exact fun x hx y _ hy => step x hx y hy
  · exact fun x hx y _ hy => step x⁻¹ ((orderOf_inv x).trans hx) y hy

end OMA.R_mo_498919_R1_H1_R1

