import OMAReductions.R_beltway_ring_distances_polynomial_time_R1

-- Reduction beltway-ring-distances-polynomial-time.R1.H1.R1 of step beltway-ring-distances-polynomial-time.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_beltway_ring_distances_polynomial_time_R1_H1_R1

/-!
## A restricted family for the hardness direction

Take n positions 0,...,n−1 and color each with one of two colors, with
the initial color fixed. For each i < j put one entry in a histogram W.
The entry is j−i for equal colors and n−(j−i) for different colors.

On the circle of circumference 2n lift each position i to i or i+n
according to its color. The ordered arc lengths are exactly W together
with the reflected entries 2n−d. The proof partitions the ordered pairs
by orientation, so it also counts repeated lengths correctly.

Conversely these reflected inputs omit n. Hence no realization contains
an antipodal pair. The length of the list forces the number of points
to be n, so the residues modulo n occur exactly once. Relabeling by this
bijection recovers a coloring, with zero in the prescribed color. The
doubled-bit code admits unique parsing even on an arbitrary suffix,
which rules out alternate parameters for the same input string.

The geometric equivalence is unconditional. H1 asks for reductions to
the two-color histogram problem on well-formed outputs. H2 asks for the
machine-level polynomial bound for adjoining the reflected entries,
sorting and updating the header after an arbitrary polynomial-time map.
Both steps are open. We use only the hardness branch of the dichotomy.

The canonical language and encoding follow the parent reduction by
@derek1403 and the original statement module.
-/

open OMA.S_beltway_ring_distances_polynomial_time Finset
/-- Reassemble a natural number from its binary digits. -/
lemma undo (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn,List.foldr_cons,ih]

/-- A doubled-bit block and its terminator determine both the data and the remaining suffix. -/
lemma frame (a b s t : List Bool)
    (h : (a.flatMap fun i => [i,i]) ++ [true,false] ++ s =
         (b.flatMap fun i => [i,i]) ++ [true,false] ++ t) : a=b ∧ s=t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons j b => cases j <;> simp at h
  | cons i a ih =>
    cases b with
    | nil => cases i <;> simp at h
    | cons j b =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨rfl,_,q⟩ := h
      obtain ⟨rfl,rfl⟩ := ih b q
      exact ⟨rfl,rfl⟩

/-- The natural number at the start of an encoded string is unambiguous. -/
lemma enc_head {a b : ℕ} {s t : List Bool} (h : encNat a ++ s = encNat b ++ t) :
    a=b ∧ s=t := by
  obtain ⟨e,rfl⟩ := frame a.bits b.bits s t h
  exact ⟨by rw [←undo a,←undo b,e],rfl⟩

/-- The instance encoding is injective in both fields. -/
lemma unique_code {a b : ℕ} {s t : List ℕ} (h : encInstance a s = encInstance b t) :
    a=b ∧ s=t := by
  obtain ⟨l,e⟩ := enc_head h
  refine ⟨l,?_⟩
  clear h l
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons j t => simp [encNat] at e
  | cons i s ih =>
    cases t with
    | nil => simp [encNat] at e
    | cons j t =>
      rw [List.flatMap_cons,List.flatMap_cons] at e
      obtain ⟨rfl,u⟩ := enc_head e
      exact congrArg (List.cons i) (ih u)

/-- Compute the positive-direction residue in the two possible orders. -/
lemma arc_formula {x y L : ℕ} (hx : x < L) (hy : y < L) :
    (x+L-y)%L = if y ≤ x then x-y else x+L-y := by
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

/-- Each selected orientation gives the short length and its reversal gives the reflection. -/
lemma color_pair {n : ℕ} {i j : Fin n} {a b : Bool}
    (q : (j < i ∧ a=b) ∨ (i < j ∧ a≠b)) :
    let x := i.val + if a then n else 0
    let y := j.val + if b then n else 0
    let d := (i.val+n-j.val)%n
    (x+2*n-y)%(2*n) = d ∧ (y+2*n-x)%(2*n)=2*n-d := by
  intro x y d
  have l : x < 2*n := by unfold x; split <;> omega
  have u : y < 2*n := by unfold y; split <;> omega
  unfold d
  rw [arc_formula l u,arc_formula u l,arc_formula i.isLt j.isLt]
  unfold x y
  cases a <;> cases b <;> simp at q ⊢ <;> split_ifs <;> omega

/-- Partition the ordered pairs by the orientation with length below the midpoint. -/
lemma histogram {n : ℕ} (c : Fin n → Bool) (b : Fin n → ℕ)
    (hb : ∀ i, b i = i.val + if c i then n else 0) :
    let S := (univ.filter fun p : Fin n × Fin n =>
      (p.2 < p.1 ∧ c p.1 = c p.2) ∨ (p.1 < p.2 ∧ c p.1 ≠ c p.2)).val.map
      (fun p => (p.1.val+n-p.2.val)%n)
    (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
      (fun p => (b p.1 + 2*n - b p.2) % (2*n)) = S + S.map (fun d => 2*n-d) := by
  let P (p : Fin n × Fin n) := (p.2 < p.1 ∧ c p.1 = c p.2) ∨ (p.1 < p.2 ∧ c p.1 ≠ c p.2)
  let Q := univ.filter P
  let A := univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  let e := Equiv.prodComm (Fin n) (Fin n)
  let F (p : Fin n × Fin n) := (b p.1 + 2*n - b p.2) % (2*n)
  let d (p : Fin n × Fin n) := (p.1.val+n-p.2.val)%n
  have h1 : A.filter P = Q := by
    ext ⟨i,j⟩
    simp [A,Q,P]
    omega
  have h2 : A.filter (fun p => ¬P p) = Q.map e.toEmbedding := by
    ext ⟨i,j⟩
    simp [A,Q,P,e]
    by_cases h : c i = c j
    · simp [h];omega
    · simp [h,Ne.symm h];omega
  have split : A.val = Q.val + Q.val.map e.toEmbedding := by
    have h := Multiset.filter_add_not P A.val
    rw [←Finset.filter_val,←Finset.filter_val,h1,h2,Finset.map_val] at h
    exact h.symm
  change A.val.map F = Q.val.map d + (Q.val.map d).map (fun a => 2*n-a)
  rw [split,Multiset.map_add,Multiset.map_map,Multiset.map_map]
  have eq (p : Fin n × Fin n) (hp : p ∈ Q.val) :
      F p = d p ∧ F (e p) = 2*n-d p := by
    obtain ⟨i,j⟩ := p
    have h := (mem_filter.mp (show (i,j) ∈ Q from hp)).2
    change (b i+2*n-b j)%(2*n)=_ ∧ (b j+2*n-b i)%(2*n)=_
    rw [hb i,hb j]
    exact color_pair (i:=i) (j:=j) (a:=c i) (b:=c j) h
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl (fun p hp => (eq p hp).1))
    (Multiset.map_congr rfl (fun p hp => (eq p hp).2))

/-- Filtering at the midpoint recovers the original multiset with multiplicities. -/
lemma take_short (n : ℕ) (D : Multiset ℕ) (h : ∀ d ∈ D, d < n) :
    (D + D.map (fun d => 2*n-d)).filter (· < n) = D := by
  rw [Multiset.filter_add,Multiset.filter_eq_self.mpr h, Multiset.filter_eq_nil.mpr,add_zero]
  intro d hd
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hd
  have := h a ha
  omega

/-- Sum the two entries contributed by each length. -/
lemma reflect_sum (n : ℕ) (W : List ℕ) (hw : ∀ d ∈ W, d < n) :
    W.sum + (W.map (fun d => 2*n-d)).sum = W.length*(2*n) := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have h := ih (fun d hd => hw d (by simp [hd]))
    have k := hw a (by simp)
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul W.length (2*n)]
    omega

/-- Check the canonical length, range, complement and sum identities for the reflected list. -/
lemma reflect_props {n : ℕ} {W D : List ℕ} (l : 2*W.length=n*(n-1))
    (h : ∀ d ∈ W, 0 < d ∧ d < n)
    (e : (D : Multiset ℕ) = (W : Multiset ℕ)+(W : Multiset ℕ).map (fun d => 2*n-d)) :
    D.length=n*(n-1) ∧ (∀ d ∈ D, 0 < d ∧ d < 2*n ∧ d ≠ n) ∧
      (D : Multiset ℕ).map (fun d => 2*n-d) = (D : Multiset ℕ) ∧
      2*D.sum=n*(n-1)*(2*n) := by
  have pe : D.Perm (W++W.map (fun d => 2*n-d)) := Multiset.coe_eq_coe.mp e
  refine ⟨by rw [pe.length_eq,List.length_append,List.length_map];omega,?_,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp (pe.mem_iff.mp hd) with a|a
    · have := h d a;omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp a
      have := h y hy;omega
  · rw [e,Multiset.map_add,Multiset.map_map,add_comm]
    congr 1
    calc
      _ = (W : Multiset ℕ).map id := by
        apply Multiset.map_congr rfl
        intro d hd
        have := h d hd
        dsimp
        omega
      _ = _ := by simp
  · rw [pe.sum_eq,List.sum_append,reflect_sum n W (fun d hd => (h d hd).2),←mul_assoc,l]

/-- Permuting the point indices preserves the multiset of ordered arcs. -/
lemma reindex {n : ℕ} (b : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
      (fun p => (b (e p.1) + 2*n - b (e p.2)) % (2*n)) =
    (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
      (fun p => (b p.1 + 2*n - b p.2) % (2*n)) := by
  let F (p : Fin n × Fin n) := (b p.1+2*n-b p.2)%(2*n)
  let P := univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  let E := (Equiv.prodCongr e e).toEmbedding
  have eq : P.map E = P := by
    ext ⟨i,j⟩
    simp [P,E]
  change P.val.map (F ∘ E) = P.val.map F
  rw [←Multiset.map_map,←Finset.map_val,eq]

/-- Absence of antipodes forces the projections to cover every residue exactly once. -/
lemma transversal {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℕ)
    (z : b ⟨0,by omega⟩ = 0) (l : ∀ i, b i < 2*n) (inj : Function.Injective b)
    (hole : n ∉ (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
      (fun p => (b p.1 + 2*n - b p.2) % (2*n))) :
    ∃ (e : Fin n ≃ Fin n) (c : Fin n → Bool), c ⟨0,by omega⟩ = false ∧
      ∀ i, b (e i) = i.val + if c i then n else 0 := by
  let f : Fin n → Fin n := fun i => ⟨if b i < n then b i else b i-n,by
    have := l i; split <;> omega⟩
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ne
    have v := congrArg Fin.val eq
    have u := l i
    have w := l j
    have r : b i ≠ b j := fun h => ne (inj h)
    apply hole
    refine Multiset.mem_map.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩,?_⟩
    dsimp only [f] at v
    change (b i+2*n-b j)%(2*n) = n
    rw [arc_formula u w]
    split_ifs at * <;> omega
  let g := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  let e := g.symm
  have lift (i : Fin n) : f (e i) = i := g.apply_symm_apply i
  let c := fun i => decide (n ≤ b (e i))
  refine ⟨e,c,?_,?_⟩
  · let i : Fin n := ⟨0,by omega⟩
    have fe : f i = i := by
      apply Fin.ext
      change (if b i < n then b i else b i - n) = 0
      change b i = 0 at z
      simp [z]
    have ei : e i = i := fi ((lift i).trans fe.symm)
    change decide (n ≤ b (e i)) = false
    rw [ei,z]
    simp;omega
  · intro i
    have v := congrArg Fin.val (lift i)
    have w := l (e i)
    dsimp only [f] at v
    simp only [c,decide_eq_true_eq]
    split_ifs at * <;> omega

/-- The number of ordered pairs determines the number of points for sizes at least two. -/
lemma size_unique {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (e : n*(n-1)=k*(k-1)) : n=k := by
  have n1 : n*(n-1)+n = n*n := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have k1 : k*(k-1)+k = k*k := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have r : n*n+k=k*k+n := by omega
  rcases lt_trichotomy n k with a|a|a
  · nlinarith [Nat.mul_le_mul_left (n+1) a,Nat.mul_le_mul_right k a]
  · exact a
  · nlinarith [Nat.mul_le_mul_left (k+1) a,Nat.mul_le_mul_right n a]

/-- The reflected input is realizable exactly when the two-color histogram is realizable. -/
lemma colors_iff {n : ℕ} (hn : 2 ≤ n) {W D : List ℕ}
    (l : 2*W.length=n*(n-1)) (h : ∀ d ∈ W, 0 < d ∧ d < n)
    (sorted : D.Pairwise (· ≤ ·))
    (e : (D : Multiset ℕ) = (W : Multiset ℕ)+(W : Multiset ℕ).map (fun d => 2*n-d)) :
    let CoreBeltway : List Bool → Prop := fun s =>
    ∃ (L : ℕ) (D : List ℕ) (n : ℕ) (hn : 2 ≤ n), s = encInstance L D ∧ 0 < L ∧
      D.length = n * (n - 1) ∧ D.Pairwise (· ≤ ·) ∧
      (∀ d ∈ D, 0 < d ∧ d < L) ∧
      ((D : Multiset ℕ).map fun d => L - d) = (D : Multiset ℕ) ∧
      2 * D.sum = n * (n - 1) * L ∧
      ∃ b : Fin n → ℕ, b ⟨0, by omega⟩ = 0 ∧ (∀ i, b i < L) ∧ Function.Injective b ∧
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L) = (D : Multiset ℕ)
    (∃ c : Fin n → Bool, c ⟨0,by omega⟩ = false ∧
    (univ.filter fun p : Fin n × Fin n =>
      (p.2 < p.1 ∧ c p.1 = c p.2) ∨ (p.1 < p.2 ∧ c p.1 ≠ c p.2)).val.map
      (fun p => (p.1.val+n-p.2.val)%n) = (W : Multiset ℕ)) ↔ CoreBeltway (encInstance (2*n) D) := by
  intro CoreBeltway
  obtain ⟨len,rangeD,revD,sumD⟩ := reflect_props l h e
  constructor
  · rintro ⟨c,z,r⟩
    let b (i : Fin n) := i.val + if c i then n else 0
    refine ⟨2*n,D,n,hn,rfl,by omega,len,sorted,fun d hd =>
      ⟨(rangeD d hd).1,(rangeD d hd).2.1⟩,revD,sumD,b,?_,?_,?_,?_⟩
    · simp [b,z]
    · intro i;unfold b;split <;> omega
    · intro i j hb
      unfold b at hb
      apply Fin.ext
      split_ifs at hb <;> omega
    · have u := histogram c b (fun _ => rfl)
      dsimp only at u
      rw [r,←e] at u
      exact u
  · rintro ⟨L,T,k,hk,eq,_,lenT,_,_,_,_,b,z,u,inj,arcs⟩
    obtain ⟨rfl,rfl⟩ := unique_code eq
    have nk : n=k := size_unique hn hk (len.symm.trans lenT)
    subst k
    have hole : n ∉ (D : Multiset ℕ) := fun v => (rangeD n v).2.2 rfl
    obtain ⟨σ,c,zero,lift⟩ := transversal hn b z u inj (arcs.symm ▸ hole)
    let S := (univ.filter fun p : Fin n × Fin n =>
      (p.2 < p.1 ∧ c p.1 = c p.2) ∨ (p.1 < p.2 ∧ c p.1 ≠ c p.2)).val.map
      (fun p => (p.1.val+n-p.2.val)%n)
    have same : S + S.map (fun d => 2*n-d) =
        (W : Multiset ℕ)+(W : Multiset ℕ).map (fun d => 2*n-d) := by
      exact (histogram c (fun i => b (σ i)) lift).symm.trans
        ((reindex b σ).trans (arcs.trans e))
    have below : ∀ d ∈ S, d < n := by
      intro d hd
      obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hd
      exact Nat.mod_lt _ (by omega)
    refine ⟨c,zero,?_⟩
    change S = (W : Multiset ℕ)
    exact (take_short n S below).symm.trans
      ((congrArg (Multiset.filter (· < n)) same).trans
        (take_short n W (fun d hd => (h d hd).2)))

/-- Hardness of producing a prescribed multiset of separations by a binary coloring. -/
def H1 : Prop :=
  ∀ A, InNP A → ∃ g : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g) ∧
    ∀ s, ∃ (n : ℕ) (_hn : 2 ≤ n) (W : List ℕ),
      g s = encInstance n W ∧ 2*W.length = n*(n-1) ∧
      (∀ d ∈ W, 0 < d ∧ d < n) ∧
      (A s ↔ ∃ c : Fin n → Bool, c ⟨0,by omega⟩ = false ∧
        (univ.filter fun p : Fin n × Fin n =>
          (p.2 < p.1 ∧ c p.1 = c p.2) ∨ (p.1 < p.2 ∧ c p.1 ≠ c p.2)).val.map
          (fun p => (p.1.val+n-p.2.val)%n) = (W : Multiset ℕ))

/-- Closure of polynomial-time string maps under the indicated reflection and sorting step. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g) →
    ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ (s : List Bool) (n : ℕ) (W : List ℕ), 2 ≤ n → 2*W.length=n*(n-1) →
      (∀ d ∈ W, 0 < d ∧ d < n) → g s = encInstance n W →
      f s = encInstance (2*n)
        (((W : Multiset ℕ)+(W : Multiset ℕ).map (fun d => 2*n-d)).sort (· ≤ ·))

theorem main : H1 → H2 → OMA.R_beltway_ring_distances_polynomial_time_R1.H1 := by
  intro hardness reflect
  apply Or.inr
  intro A ha
  obtain ⟨g,pg,encode⟩ := hardness A ha
  obtain ⟨f,pf,compile⟩ := reflect g pg
  refine ⟨f,pf,?_⟩
  intro s
  obtain ⟨n,hn,W,hg,len,bounds,iffc⟩ := encode s
  let R := (W : Multiset ℕ)+(W : Multiset ℕ).map (fun d => 2*n-d)
  rw [compile s n W hn len bounds hg]
  exact iffc.trans (colors_iff hn len bounds (R.pairwise_sort (· ≤ ·)) (R.sort_eq (· ≤ ·)))
end OMA.R_beltway_ring_distances_polynomial_time_R1_H1_R1
