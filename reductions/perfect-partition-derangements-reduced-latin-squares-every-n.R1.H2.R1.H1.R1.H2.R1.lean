import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1
-- Credit: @qtyan0721. AI-assisted (OpenAI Codex).
-- The conjecture and the parent reductions are not assumed.
-- Three stages: mark edges, fill integral factors, exchange two rows.
-- Adapted from our local two-cover note. H1 and H2 are the remaining inputs.
namespace OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1
open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

/-- Partially mark a single regular graph. L is forced red, U is allowed
red. Only the cut inequalities and two local list sizes are required. -/
def H1 : Prop :=
  ∀ n : ℕ, 2^64 ≤ n → ∀ d : ℕ, 2 ≤ d → ∀ M : Fin n → Fin n → ℕ,
    (∀ i j, M i j ≤ 1) → (∀ i, ∑ j, M i j = d) → (∀ j, ∑ i, M i j = d) →
    ∀ F : Finset (Equiv.Perm (Fin n)), F.card * n^(n/3) < (d*d)^(n/3) →
    ∃ (L U : Fin n → Fin n → ℕ) (A B : Finset (Equiv.Perm (Fin n))),
      (∀ i j, L i j ≤ U i j) ∧ (∀ i j, U i j ≤ M i j) ∧
      (∀ S T : Finset (Fin n),
        (d/2)*S.card + (∑ i ∈ Sᶜ, ∑ j ∈ T, L i j) ≤
        (d/2)*T.card + (∑ i ∈ S, ∑ j ∈ Tᶜ, U i j)) ∧
      A.card * n^(n/3) < (d/2 * (d/2))^(n/3) ∧
      B.card * n^(n/3) < ((d-d/2) * (d-d/2))^(n/3) ∧
      (∀ f ∈ F, (∀ i, U i (f i) ≠ 0) → f ∈ A) ∧
      (∀ f ∈ F, (∀ i, L i (f i) < M i (f i)) → f ∈ B)

/-- Integral bipartite factor with prescribed lower and upper bounds. -/
def H2 : Prop :=
  ∀ n r : ℕ, ∀ L U : Fin n → Fin n → ℕ,
    (∀ i j, L i j ≤ U i j) → (∀ i j, U i j ≤ 1) →
    (∀ S T : Finset (Fin n),
      r*S.card + (∑ i ∈ Sᶜ, ∑ j ∈ T, L i j) ≤
      r*T.card + (∑ i ∈ S, ∑ j ∈ Tᶜ, U i j)) →
    ∃ X : Fin n → Fin n → ℕ, (∀ i j, L i j ≤ X i j) ∧ (∀ i j, X i j ≤ U i j) ∧
      (∀ i, ∑ j, X i j = r) ∧ (∀ j, ∑ i, X i j = r)

variable {n : ℕ}

/-- A size estimate for starting the recursion, with floor divisions. -/
theorem initial (hn : 2^64 ≤ n) {d m : ℕ} (hd : n ≤ 8*d)
    (hm : m ≤ n^12 * n^(n/4) + 14*n) : m * n^(n/3) < (d*d)^(n/3) := by
  have np : 1 < n := by omega
  have A : 14*n ≤ n^12*n^(n/4) := by
    rw [← Nat.pow_add]
    calc
      _ ≤ n*n := Nat.mul_le_mul_right n (by omega)
      _ = n^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have B : m ≤ n^(n/4+13) := by
    have h : m ≤ 2 * (n^12*n^(n/4)) := by omega
    refine h.trans ((Nat.mul_le_mul_right _ np).trans ?_)
    rw [← Nat.pow_add,← Nat.pow_succ',show (12+n/4).succ = n/4+13 by omega]
  have C : 64^(n/3) ≤ n^(n/16) := by
    calc
      _ ≤ 64^(8*(n/16)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (64^8)^(n/16) := Nat.pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have D : n*n ≤ 64*(d*d) := by
    have h := Nat.mul_le_mul hd hd
    rw [show 8*d*(8*d) = 64*(d*d) by ring] at h
    exact h
  apply Nat.lt_of_mul_lt_mul_right (a := 64^(n/3))
  calc
    _ = m * 64^(n/3) * n^(n/3) := by ac_rfl
    _ ≤ n^(n/4+13) * n^(n/16) * n^(n/3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul B C)
    _ < n^(n/3) * n^(n/3) := by
      rw [← Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right np (by omega)) (Nat.pow_pos (by omega))
    _ = (n*n)^(n/3) := (Nat.mul_pow _ _ _).symm
    _ ≤ (64*(d*d))^(n/3) := Nat.pow_le_pow_left D _
    _ = _ := by rw [Nat.mul_pow,Nat.mul_comm]

/- Split until the two lists disappear. The same global forbidden
set need not be passed to the smaller degree problems. -/
set_option maxHeartbeats 1200000 in
theorem factor (mark : H1) (complete : H2) (hn : 2^64 ≤ n)
    (d : ℕ) (pos : 0 < d) (M : Fin n → Fin n → ℕ)
    (diag : ∀ i, M i i = 0) (simple : ∀ i j, M i j ≤ 1)
    (left : ∀ i, ∑ j, M i j = d) (right : ∀ j, ∑ i, M i j = d)
    (F : Finset (Equiv.Perm (Fin n))) (bound : F.card*n^(n/3) < (d*d)^(n/3)) :
    ∃ X : Finset (Equiv.Perm (Fin n)), X ⊆ D n ∧ Disjoint X F ∧ X.card = d ∧
      ∀ i j, (X.filter fun f => f i = j).card = M i j := by
  induction d using Nat.strong_induction_on generalizing M F with
  | h d ih =>
    by_cases base : d = 1
    · subst d
      have nil : F = ∅ := by
        simp only [one_mul,one_pow] at bound
        have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
        exact Finset.card_eq_zero.mp ((Nat.mul_eq_zero.mp z).resolve_right
          (Nat.pow_pos (show 0 < n by omega)).ne')
      have cnt (i : Fin n) : (univ.filter fun j => M i j = 1).card = 1 := by
        rw [Finset.card_filter]
        apply Eq.trans _ (left i)
        exact sum_congr rfl fun j _ => by have := simple i j; split <;> omega
      choose f hf using fun i => card_eq_one.mp (cnt i)
      have eq (i j : Fin n) : M i j = 1 ↔ f i = j := by
        simpa [eq_comm (a:=j)] using
          (show j ∈ univ.filter (fun z => M i z = 1) ↔ j ∈ ({f i} : Finset _) by rw [hf])
      have hit (i j : Fin n) : (if f i = j then 1 else 0) = M i j := by
        have := simple i j
        have := eq i j
        split <;> omega
      have onto : Function.Surjective f := by
        intro j
        by_contra! h
        have e := right j
        simp_rw [← hit] at e
        simp [h] at e
      let p := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
      refine ⟨{p},singleton_subset_iff.mpr ?_,by simp [nil],card_singleton _,?_⟩
      · rw [D,Set.mem_toFinset]
        intro i h
        have := (eq i i).mpr h
        rw [diag] at this
        contradiction
      · intro i j
        rw [Finset.card_filter,sum_singleton]
        exact hit i j
    have big : 2 ≤ d := by omega
    obtain ⟨L,U,A,B,lu,um,cut,sa,sb,ha,hb⟩ := mark n hn d big M simple left right F bound
    obtain ⟨X,lx,xu,rx,cx⟩ := complete n (d/2) L U lu (fun i j => (um i j).trans (simple i j)) cut
    let Y := fun i j => M i j - X i j
    have splitM (i j : Fin n) : Y i j + X i j = M i j :=
      Nat.sub_add_cancel ((xu i j).trans (um i j))
    have ry (i : Fin n) : ∑ j, Y i j = d-d/2 := by
      have e := sum_congr (s₁ := univ) rfl (fun j _ => splitM i j)
      rw [sum_add_distrib,left,rx] at e
      omega
    have cy (j : Fin n) : ∑ i, Y i j = d-d/2 := by
      have e := sum_congr (s₁ := univ) rfl (fun i _ => splitM i j)
      rw [sum_add_distrib,right,cx] at e
      omega
    obtain ⟨P,pd,pa,pc,pm⟩ := ih (d/2) (by omega) (by omega) X
      (fun i => by have := splitM i i; rw [diag] at this; omega)
      (fun i j => (xu i j).trans ((um i j).trans (simple i j))) rx cx A sa
    obtain ⟨Q,qd,qb,qc,qm⟩ := ih (d-d/2) (by omega) (by omega) Y
      (fun i => by simp [Y,diag]) (fun i j => (Nat.sub_le _ _).trans (simple i j)) ry cy B sb
    have posP {f} (pf : f ∈ P) (i : Fin n) : 0 < X i (f i) := by
      rw [← pm]
      exact card_pos.mpr ⟨f,mem_filter.mpr ⟨pf,rfl⟩⟩
    have posQ {f} (qf : f ∈ Q) (i : Fin n) : 0 < Y i (f i) := by
      rw [← qm]
      exact card_pos.mpr ⟨f,mem_filter.mpr ⟨qf,rfl⟩⟩
    have pq : Disjoint Q P := by
      refine disjoint_left.mpr ?_
      intro f qf pf
      let i : Fin n := ⟨0,by omega⟩
      have := posP pf i
      have := posQ qf i
      have := splitM i (f i)
      have := simple i (f i)
      omega
    refine ⟨Q ∪ P,union_subset qd pd,?_,by rw [card_union_of_disjoint pq,qc,pc]; omega,?_⟩
    · refine disjoint_left.mpr ?_
      intro f hf ff
      rcases mem_union.mp hf with h|h
      · apply disjoint_left.mp qb h
        apply hb f ff
        intro i
        have := lx i (f i)
        have := posQ h i
        have := splitM i (f i)
        omega
      · exact disjoint_left.mp pa h (ha f ff fun i => ((posP h i).trans_le (xu _ _)).ne')
    · intro i j
      rw [filter_union,card_union_of_disjoint (pq.mono (filter_subset _ _) (filter_subset _ _)),
          qm,pm,splitM]

/- A sparse mask admits a disjoint regular subgraph of the desired
size. No codegree or expansion hypothesis is used. -/
theorem avoidMask (T : Fin n → Fin n → ℕ) (k : ℕ) (s : 2*k < n)
    (l : ∀ i, ∑ j, T i j = k) (r : ∀ j, ∑ i, T i j = k) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, T i (p i) = 0 := by
  let V (i : Fin n) := univ.filter fun j => T i j = 0
  have bound (f : Fin n → ℕ) (h : ∑ x, f x = k) :
      (univ.filter fun x => ¬ f x = 0).card ≤ k := by
    rw [Finset.card_filter, ← h]
    exact sum_le_sum fun i _ => by split <;> omega
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion V).card := by
    by_cases small : S.card ≤ k
    · rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
      · simp [h]
      have e := card_filter_add_card_filter_not (s := univ) (fun y => T x y = 0)
      rw [card_univ,Fintype.card_fin] at e
      have b := bound (T x) (l x)
      have sub : V x ⊆ S.biUnion V := fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
      apply le_trans _ (card_le_card sub)
      unfold V
      omega
    · have all : S.biUnion V = univ := by
        refine eq_univ_of_forall ?_
        intro j
        by_contra w
        have bad : S ⊆ univ.filter fun i => ¬ T i j = 0 := by
          intro i hi
          exact mem_filter.mpr ⟨mem_univ _,fun a => w
            (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,a⟩⟩)⟩
        exact small ((card_le_card bad).trans (bound (fun i => T i j) (r j)))
      rw [all]
      exact card_le_univ _
  obtain ⟨p,inj,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' V).mp hall
  exact ⟨Equiv.ofBijective p ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
    fun i => (mem_filter.mp (h i)).2⟩

theorem maskFactor (hn : 1000 ≤ n) (T : Fin n → Fin n → ℕ) (k : ℕ)
    (l : ∀ i, ∑ j, T i j = k) (r : ∀ j, ∑ i, T i j = k) (hk : 100*k ≤ 33*n)
    (d : ℕ) (hd : 100*d ≤ 16*n) :
    ∃ B : Fin n → Fin n → ℕ, (∀ i, B i i = 0) ∧ (∀ i j, B i j ≤ 1) ∧
      (∀ i, ∑ j, B i j = d) ∧ (∀ j, ∑ i, B i j = d) ∧
      ∀ i j, T i j ≠ 0 → B i j = 0 := by
  induction d with
  | zero => exact ⟨fun _ _ => 0,by simp,by simp,by simp,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨B,z,b,u,v,w⟩ := ih (by omega)
    let A := fun i j => T i j + B i j + if i = j then 1 else 0
    obtain ⟨p,h⟩ := avoidMask A (k+d+1) (by omega)
      (by intro i; simp [A,sum_add_distrib,l,u])
      (by intro j; simp [A,sum_add_distrib,r,v])
    let C := fun i j => B i j + if p i = j then 1 else 0
    have e (i : Fin n) : T i (p i) = 0 ∧ B i (p i) = 0 ∧ i ≠ p i := by
      have q := h i
      simp only [A] at q
      split at q <;> omega
    refine ⟨C,?_,?_,?_,?_,?_⟩
    · intro i; simp [C,z,(e i).2.2.symm]
    · intro i j
      by_cases x : p i = j
      · subst j; simp [C,(e i).2.1]
      · simpa [C,x] using b i j
    · intro i; simp [C,sum_add_distrib,u]
    · intro j
      simp only [C,← p.eq_symm_apply,sum_add_distrib,v]
      simp
    · intro i j a
      have ne : p i ≠ j := by rintro rfl; exact a (e i).1
      simp [C,ne,w i j a]
theorem thin (hn : 1000 ≤ n) (U : Finset (Equiv.Perm (Fin n))) (p : Equiv.Perm (Fin n))
    (ud : U ⊆ D n) (h : ∀ i j, i ≠ j →
      (U.filter fun f => f i = j).card + (if p i = j then 1 else 0) = 1) :
    ∃ L R : Multiset (Equiv.Perm (Fin n)), U.val = L+R ∧
     (let M := fun i j => (L.filter fun f => f i = j).card
      (∀ i, M i i = 0) ∧ (∀ i j, M i j ≤ 1) ∧
      ∃ d, ((∀ i, ∑ j, M i j = d) ∧ (∀ j, ∑ i, M i j = d)) ∧ 14*n ≤ 100*d ∧ 100*d ≤ 16*n) := by
  let i : Fin n := ⟨0,by omega⟩
  let V := (univ.erase i).erase (p i)
  have hV : n-2 ≤ V.card := by
    have e := pred_card_le_card_erase (s := univ.erase i) (a := p i)
    simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at e
    unfold V
    omega
  have big : 15*n/100 ≤ U.card := by
    have a : ∑ j ∈ V, (U.filter (fun f => f i = j)).card = V.card := by
      calc
        _ = ∑ _j ∈ V, 1 := by
          refine sum_congr rfl ?_
          intro j hj
          have t := h i j (mem_erase.mp (mem_erase.mp hj).2).1.symm
          simpa [(mem_erase.mp hj).1.symm] using t
        _ = _ := by simp
    rw [sum_card_fiberwise_eq_card_filter U V (fun f => f i)] at a
    exact le_trans (by omega : 15*n/100 ≤ V.card) (a.ge.trans (card_filter_le _ _))
  obtain ⟨X,x,xc⟩ := exists_subset_card_eq big
  have parts := disjUnion_val X (U \ X)
    (show Disjoint X (U \ X) from disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  rw [disjUnion_eq_union,union_sdiff_of_subset x] at parts
  refine ⟨X.val,(U \ X).val,parts,?_⟩
  dsimp only
  have e (a b : Fin n) :
      (X.val.filter fun f => f a = b).card = (X.filter fun f => f a = b).card := rfl
  simp_rw [e]
  have no (a : Fin n) : (X.filter (fun f => f a = a)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro f m
    have y := ud (x (mem_filter.mp m).1)
    rw [D,Set.mem_toFinset] at y
    exact y a (mem_filter.mp m).2
  refine ⟨no,?_,X.card,⟨?_,?_⟩,by omega,by omega⟩
  · intro a b
    by_cases eq : a = b
    · subst b; rw [no]; decide
    apply (card_le_card (filter_subset_filter (fun f => f a = b) x)).trans
    have := h a b eq
    omega
  · intro a
    rw [sum_card_fiberwise_eq_card_filter X univ (fun f => f a)]
    simp
  · intro b
    have ef (f : Equiv.Perm (Fin n)) (a : Fin n) : f a = b ↔ f.symm b = a := f.eq_symm_apply.symm.trans eq_comm
    simp_rw [ef]
    rw [sum_card_fiberwise_eq_card_filter X univ (fun f => f.symm b)]
    simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1.H2 := by
  intro mark complete n large
  let hit (f : (Equiv.Perm (Fin n))) (i j : Fin n) : ℕ := if f i = j then 1 else 0
  let ct (S : (Finset (Equiv.Perm (Fin n)))) (i j : Fin n) := (S.filter fun f => f i = j).card
  let Missing (S : (Finset (Equiv.Perm (Fin n)))) (p : (Equiv.Perm (Fin n))) : Prop :=
    p ∈ D n ∧ ∀ i j, i ≠ j → ct S i j + hit p i j = 1
  let Trade (p q a b : (Equiv.Perm (Fin n))) : Prop :=
    ∀ i j, hit p i j + hit q i j = hit a i j + hit b i j
  let Apart (f g : (Equiv.Perm (Fin n))) := ∀ i, f i ≠ g i

  have nofix {f : (Equiv.Perm (Fin n))} (h : f ∈ D n) (i : Fin n) : f i ≠ i := by
    rw [D, Set.mem_toFinset] at h
    exact h i

  have hole (two : 2 ≤ n) {S : (Finset (Equiv.Perm (Fin n)))} (sd : S ⊆ D n) (sc : S.card = n-2)
      (le : ∀ i j, i ≠ j → ct S i j ≤ 1) :
      ∃! p, Missing S p := by
    have uniq (i : Fin n) : ∃! j, j ≠ i ∧ ct S i j = 0 := by
      let V := (univ : Finset (Fin n)).erase i
      have all : S.filter (fun f => f i ∈ V) = S :=
        filter_true_of_mem fun f hf => mem_erase.mpr ⟨nofix (sd hf) i,mem_univ _⟩
      have c : ∑ j ∈ V, ct S i j = n-2 := by
        dsimp only [ct]
        rw [sum_card_fiberwise_eq_card_filter S V (fun f => f i), all,sc]
      have cv : V.card = n-1 := by simp [V]
      have d : (V.filter fun j => ct S i j = 0).card = 1 := by
        have e : (V.filter fun j => ct S i j = 0).card + (n-2) = n-1 := by
          rw [← c, ← cv, Finset.card_filter, ← sum_add_distrib]
          exact (sum_congr (g := fun _ => 1) rfl fun j hj => by
            have := le i j (mem_erase.mp hj).1.symm
            split <;> omega).trans (by simp)
        omega
      obtain ⟨j,hj⟩ := card_eq_one.mp d
      have eq (y : Fin n) : y ≠ i ∧ ct S i y = 0 ↔ y = j := by
        simpa [V] using (show y ∈ V.filter (fun z => ct S i z = 0) ↔ y ∈ ({j} : Finset _) by rw [hj])
      exact ⟨j,(eq j).mpr rfl,fun y hy => (eq y).mp hy⟩
    choose f hf using fun i => (uniq i).exists
    have full (i j : Fin n) (ne : i ≠ j) :
        ct S i j + (if f i = j then 1 else 0) = 1 := by
      split
      · rename_i e
        rw [← e,(hf i).2]
      · rename_i e
        have nz : ct S i j ≠ 0 := fun h => e ((uniq i).unique (hf i) ⟨ne.symm,h⟩)
        have := le i j ne
        omega
    have surj : Function.Surjective f := by
      intro j
      by_contra! h
      let V := (univ : Finset (Fin n)).erase j
      have all : S.filter (fun g => g.symm j ∈ V) = S := by
        apply filter_true_of_mem
        intro g hg
        exact mem_erase.mpr ⟨fun e => nofix (sd hg) j (g.symm_apply_eq.mp e).symm,mem_univ _⟩
      have e : n-2 = n-1 := calc
        _ = ∑ i ∈ V, (S.filter (fun g => g.symm j = i)).card := by
          rw [sum_card_fiberwise_eq_card_filter S V (fun g => g.symm j), all,sc]
        _ = ∑ _i ∈ V, 1 := by
          apply sum_congr rfl
          intro i hi
          have v := full i j (mem_erase.mp hi).1
          rw [if_neg (h i),Nat.add_zero] at v
          simpa only [Equiv.symm_apply_eq, eq_comm (a := j),ct] using v
        _ = _ := by simp [V]
      omega
    let p := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
    have pd : p ∈ D n := by
      rw [D, Set.mem_toFinset]
      exact fun i => (hf i).1
    refine ⟨p,⟨pd,full⟩,?_⟩
    intro q hq
    apply Equiv.ext
    intro i
    have c := hq.2 i (q i) (nofix hq.1 i).symm
    simp [hit] at c
    exact (uniq i).unique ⟨nofix hq.1 i,c⟩ (hf i)

  have ct_union {S T : (Finset (Equiv.Perm (Fin n)))} (h : Disjoint S T) (i j : Fin n) :
      ct (S ∪ T) i j = ct S i j + ct T i j := by
    dsimp only [ct]
    rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

  have ct_erase {S : (Finset (Equiv.Perm (Fin n)))} {a : (Equiv.Perm (Fin n))} (ha : a ∈ S) (i j : Fin n) :
      ct S i j = ct (S.erase a) i j + hit a i j := by
    have h : Disjoint (S.erase a) {a} := by simp
    have e : S.erase a ∪ {a} = S := by simp [ha]
    simpa only [e,show ct {a} i j = hit a i j by dsimp only [ct,hit]; rw [Finset.filter_singleton]; split <;> simp]
      using ct_union h i j

  have extract (two : 2 ≤ n) {Z U : (Finset (Equiv.Perm (Fin n)))} {a b : (Equiv.Perm (Fin n))}
      (zd : Z ⊆ D n) (zc : Z.card = (n-1)*2)
      (twice : ∀ i j, i ≠ j → ct Z i j = 2)
      (us : U ⊆ Z) (uc : U.card = n-1) (ha : a ∈ U) (hb : b ∈ Z \ U)
      (thin : ∀ i j, i ≠ j → ct (U.erase a) i j ≤ 1 ∧ ct ((Z \ U).erase b) i j ≤ 1) :
      ∃ p q, Missing (U.erase a) p ∧ Missing ((Z \ U).erase b) q ∧ Trade p q a b := by
    obtain ⟨p,hp,_⟩ := hole two ((erase_subset _ _).trans (us.trans zd))
      (by rw [card_erase_of_mem ha,uc]; omega) (fun i j h => (thin i j h).1)
    obtain ⟨q,hq,_⟩ := hole two ((erase_subset _ _).trans (sdiff_subset.trans zd))
      (by rw [card_erase_of_mem hb,card_sdiff_of_subset us,zc,uc]; omega)
      (fun i j h => (thin i j h).2)
    refine ⟨p,q,hp,hq,?_⟩
    intro i j
    by_cases ne : i = j
    · subst j
      simp [hit,nofix hp.1 i,nofix hq.1 i,nofix (zd (us ha)) i,nofix (zd (mem_sdiff.mp hb).1) i]
    have e := ct_union (show Disjoint U (Z \ U) by exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) i j
    rw [union_sdiff_of_subset us,twice i j ne,ct_erase ha,ct_erase hb] at e
    have := hp.2 i j ne
    have := hq.2 i j ne
    omega

  have point {p q a b : (Equiv.Perm (Fin n))} (t : Trade p q a b) (i : Fin n) :
      (p i = a i ∧ q i = b i) ∨ (p i = b i ∧ q i = a i) := by
    have h := t i (p i)
    have l := t i (a i)
    have r := t i (b i)
    simp only [hit, if_true] at *
    by_cases x : p i = a i
    · left
      refine ⟨x,?_⟩
      rw [x] at r
      split at r <;> split at r <;> first | assumption | omega
    · right
      have y : p i = b i := by
        by_contra w
        rw [if_neg (Ne.symm x),if_neg (Ne.symm w)] at h
        omega
      refine ⟨y,?_⟩
      rw [if_neg x] at l
      split at l <;> split at l <;> first | assumption | omega

  /- Reroute a permutation on a large set of positions. Each position and
  each value has at most three prohibitions. -/
  have reroute (a b : (Equiv.Perm (Fin n))) (W : Finset (Fin n)) (hw : 7 ≤ W.card) :
      ∃ t : (Equiv.Perm (Fin n)), (∀ i, i ∉ W → t i = a i) ∧
         ∀ i ∈ W, t i ≠ i ∧ t i ≠ a i ∧ t i ≠ b i := by
    classical
    let bad (f : (Equiv.Perm (Fin n))) (i : Fin n) := f i = i ∨ f i = a i ∨ f i = b i
    let B (f : (Equiv.Perm (Fin n))) := W.filter (bad f)
    let C := (univ : (Finset (Equiv.Perm (Fin n)))).filter fun f => ∀ i, i ∉ W → f i = a i
    obtain ⟨f,hf,minimal⟩ := exists_min_image C (fun f => (B f).card)
      ⟨a,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
    refine ⟨f,(mem_filter.mp hf).2,?_⟩
    intro i hi
    by_contra! h
    have hiB : i ∈ B f := mem_filter.mpr ⟨hi,by
      unfold bad
      by_cases e : f i = i
      · exact Or.inl e
      by_cases d : f i = a i
      · exact Or.inr (Or.inl d)
      exact Or.inr (Or.inr (h e d))⟩
    let T : Finset (Fin n) := {f.symm i, f.symm (a i), f.symm (b i), f i, a.symm (f i), b.symm (f i)}
    have small : T.card ≤ 6 := card_le_six
    obtain ⟨j,hj,hjt⟩ := not_subset.mp (show ¬ W ⊆ T from fun sub =>
      (show T.card < W.card by omega).not_ge (card_le_card sub))
    simp only [T,mem_insert,mem_singleton,not_or] at hjt
    have x : ¬ (f j = i ∨ f j = a i ∨ f j = b i) := by
      simp only [not_or]
      exact ⟨fun e => hjt.1 (f.eq_symm_apply.mpr e),
        fun e => hjt.2.1 (f.eq_symm_apply.mpr e),fun e => hjt.2.2.1 (f.eq_symm_apply.mpr e)⟩
    have y : ¬ (f i = j ∨ f i = a j ∨ f i = b j) := by
      simp only [not_or]
      exact ⟨Ne.symm hjt.2.2.2.1,fun e => hjt.2.2.2.2.1 (a.eq_symm_apply.mpr e.symm),
        fun e => hjt.2.2.2.2.2 (b.eq_symm_apply.mpr e.symm)⟩
    let g := (Equiv.swap i j).trans f
    have gc : g ∈ C := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro k hk
      have ki : k ≠ i := by rintro rfl; contradiction
      have kj : k ≠ j := by rintro rfl; contradiction
      simpa only [g,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ki kj] using (mem_filter.mp hf).2 k hk
    have sub : B g ⊆ (B f).erase i := by
      intro k hk
      obtain ⟨kw,bg⟩ := mem_filter.mp hk
      have ki : k ≠ i := by
        rintro rfl
        exact x (by simpa only [bad,g,Equiv.trans_apply,Equiv.swap_apply_left] using bg)
      have kj : k ≠ j := by
        rintro rfl
        exact y (by simpa only [bad,g,Equiv.trans_apply,Equiv.swap_apply_right] using bg)
      exact mem_erase.mpr ⟨ki,mem_filter.mpr ⟨kw,by
        simpa only [bad,g,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ki kj] using bg⟩⟩
    exact (card_erase_lt_of_mem hiB).not_ge ((minimal g gc).trans (card_le_card sub))

  let Relay (p q a b u v : (Equiv.Perm (Fin n))) : Prop :=
    u ∈ D n ∧ v ∈ D n ∧ Apart p u ∧ Apart a v ∧ Apart q v ∧ Apart b u ∧
      Trade p u a v ∧ Trade q v b u

  have bridge {p q a b : (Equiv.Perm (Fin n))} (t : Trade p q a b) (pd : p ∈ D n) (ad : a ∈ D n)
      (hw : 7 ≤ (univ.filter fun i => p i = a i).card) : ∃ u v, Relay p q a b u v := by
    classical
    let W := univ.filter fun i => p i = a i
    obtain ⟨u,uo,us⟩ := reroute a b W hw
    have same (i : Fin n) (h : i ∈ W) : p i = a i ∧ q i = b i := by
      have e := (mem_filter.mp h).2
      rcases point t i with x|x
      · exact x
      · exact ⟨e,x.2.trans (e.symm.trans x.1)⟩
    have diff (i : Fin n) (h : i ∉ W) : p i ≠ a i ∧ p i = b i ∧ q i = a i := by
      have e : p i ≠ a i := fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact ⟨e,(point t i).resolve_left (fun he => e he.1)⟩
    let g (i : Fin n) := if i ∈ W then u i else p i
    have cross (i j : Fin n) (hi : i ∈ W) (hj : j ∉ W) : u i ≠ p j := by
      intro eq
      let k := a.symm (u i)
      have hk : k ∈ W := by
        by_contra h
        have e : k = i := u.injective ((uo k h).trans (a.apply_symm_apply _))
        exact h (e.symm ▸ hi)
      have e : k = j := p.injective ((same k hk).1.trans ((a.apply_symm_apply _).trans eq))
      exact hj (e ▸ hk)
    have inj : Function.Injective g := by
      intro i j
      by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp only [g,hi,hj,ite_true,ite_false]
      · exact fun e => u.injective e
      · exact fun e => (cross i j hi hj e).elim
      · exact fun e => (cross j i hj hi e.symm).elim
      · exact fun e => p.injective e
    let v := Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩
    have vi (i : Fin n) (h : i ∈ W) : v i = u i := if_pos h
    have vo (i : Fin n) (h : i ∉ W) : v i = p i := if_neg h
    refine ⟨u,v,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [D,Set.mem_toFinset]
      intro i
      by_cases h : i ∈ W
      · exact (us i h).1
      · rw [uo i h]; exact nofix ad i
    · rw [D,Set.mem_toFinset]
      intro i
      by_cases h : i ∈ W
      · rw [vi i h]; exact (us i h).1
      · rw [vo i h]; exact nofix pd i
    · intro i
      by_cases h : i ∈ W
      · rw [(same i h).1]; exact Ne.symm (us i h).2.1
      · rw [uo i h]; exact (diff i h).1
    · intro i
      by_cases h : i ∈ W
      · rw [vi i h]; exact Ne.symm (us i h).2.1
      · rw [vo i h]; exact Ne.symm (diff i h).1
    · intro i
      by_cases h : i ∈ W
      · rw [(same i h).2,vi i h]; exact Ne.symm (us i h).2.2
      · rw [(diff i h).2.2,vo i h]; exact Ne.symm (diff i h).1
    · intro i
      by_cases h : i ∈ W
      · exact Ne.symm (us i h).2.2
      · rw [← (diff i h).2.1,uo i h]; exact (diff i h).1
    · intro i j
      dsimp only [hit]
      by_cases h : i ∈ W
      · rw [(same i h).1,vi i h]
      · rw [uo i h,vo i h,Nat.add_comm]
    · intro i j
      dsimp only [hit]
      by_cases h : i ∈ W
      · rw [(same i h).2,vi i h]
      · rw [uo i h,vo i h,(diff i h).2.1,(diff i h).2.2,Nat.add_comm]

  have either_bridge (hn : 13 ≤ n) {p q a b : (Equiv.Perm (Fin n))} (t : Trade p q a b)
      (pd : p ∈ D n) (ad : a ∈ D n) (bd : b ∈ D n) :
      (∃ u v, Relay p q a b u v) ∨ (∃ u v, Relay p q b a u v) := by
    by_cases h : 7 ≤ (univ.filter fun i => p i = a i).card
    · exact Or.inl (bridge t pd ad h)
    right
    apply bridge (fun i j => (t i j).trans (Nat.add_comm _ _)) pd bd
    have e := card_filter_add_card_filter_not (s := univ) (fun i => p i = a i)
    have sub : (univ.filter fun i => ¬ p i = a i) ⊆ (univ.filter fun i => p i = b i) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,((point t i).resolve_left
        (fun he => (mem_filter.mp hi).2 he.1)).1⟩
    have := card_le_card sub
    rw [card_univ,Fintype.card_fin] at e
    omega

  let mass (S : (Multiset (Equiv.Perm (Fin n)))) (i j : Fin n) := (S.filter fun f => f i = j).card
  let block (S : (Multiset (Equiv.Perm (Fin n)))) := ∀ i j, i ≠ j → mass S i j = 1
  let Tiles (S : (Multiset (Equiv.Perm (Fin n)))) (k : ℕ) := S.Nodup → S.toFinset ⊆ D n →
    S.toFinset.card = k * (n-1) ∧ ∃ q : Finpartition S.toFinset, ∀ t ∈ q.parts, IsPerfectSet n t

  have mAdd (S T : (Multiset (Equiv.Perm (Fin n)))) (i j : Fin n) :
      mass (S+T) i j = mass S i j + mass T i j := by
    simp only [mass, Multiset.filter_add, Multiset.card_add]

  have mOne (a : (Equiv.Perm (Fin n))) (i j : Fin n) : mass {a} i j = hit a i j := by
    dsimp only [mass,hit]
    rw [Multiset.filter_singleton]
    split <;> simp

  have mVal (S : (Finset (Equiv.Perm (Fin n)))) (i j : Fin n) : mass S.val i j = ct S i j := by
    dsimp only [mass,ct]
    rw [← Multiset.toFinset_card_of_nodup (S.nodup.filter _),Multiset.toFinset_filter,val_toFinset]

  have partition_union {X Y : (Finset (Equiv.Perm (Fin n)))} (d : Disjoint X Y)
      (tx : ∃ q : Finpartition X, ∀ t ∈ q.parts, IsPerfectSet n t)
      (ty : ∃ q : Finpartition Y, ∀ t ∈ q.parts, IsPerfectSet n t) :
      ∃ q : Finpartition (X ∪ Y), ∀ t ∈ q.parts, IsPerfectSet n t := by
    obtain ⟨p,hp⟩ := tx
    obtain ⟨q,hq⟩ := ty
    have sub : ∀ t ∈ p.parts ∪ q.parts, t ⊆ X ∪ Y := by
      intro t ht
      exact (mem_union.mp ht).elim (fun h => (p.le h).trans subset_union_left)
        (fun h => (q.le h).trans subset_union_right)
    have un : ∀ x ∈ X ∪ Y, ∃! t, t ∈ p.parts ∪ q.parts ∧ x ∈ t := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨t,⟨m,v⟩,w⟩ := p.existsUnique_mem h
        refine ⟨t,⟨mem_union_left _ m,v⟩,?_⟩
        rintro r ⟨u,e⟩
        exact (mem_union.mp u).elim (fun z => w r ⟨z,e⟩)
          (fun z => (disjoint_left.mp d h (q.le z e)).elim)
      · obtain ⟨t,⟨m,v⟩,w⟩ := q.existsUnique_mem h
        refine ⟨t,⟨mem_union_right _ m,v⟩,?_⟩
        rintro r ⟨u,e⟩
        exact (mem_union.mp u).elim (fun z => (disjoint_left.mp d (p.le z e) h).elim)
          (fun z => w r ⟨z,e⟩)
    have ne : ∅ ∉ p.parts ∪ q.parts := fun h =>
      (mem_union.mp h).elim p.bot_notMem q.bot_notMem
    refine ⟨Finpartition.ofExistsUnique _ sub un ne,?_⟩
    intro t ht
    exact (mem_union.mp ht).elim (hp t) (hq t)

  have joinTiles {S T : (Multiset (Equiv.Perm (Fin n)))} {k l : ℕ} (s : Tiles S k) (t : Tiles T l) :
      Tiles (S+T) (k+l) := by
    intro nd d
    obtain ⟨sn,tn,z⟩ := Multiset.nodup_add.mp nd
    rw [Multiset.toFinset_add] at d ⊢
    have dis : Disjoint S.toFinset T.toFinset := disjoint_left.mpr fun _ x y =>
      Multiset.disjoint_left.mp z (Multiset.mem_toFinset.mp x) (Multiset.mem_toFinset.mp y)
    obtain ⟨sc,st⟩ := s sn (subset_union_left.trans d)
    obtain ⟨tc,tt⟩ := t tn (subset_union_right.trans d)
    exact ⟨by rw [card_union_of_disjoint dis,sc,tc,Nat.add_mul],partition_union dis st tt⟩

  have single (hn : 2 ≤ n) {S : (Multiset (Equiv.Perm (Fin n)))} (b : block S) : Tiles S 1 := by
    intro nd d
    have c (i j : Fin n) (h : i ≠ j) : ct S.toFinset i j = 1 := by
      dsimp only [ct]
      rw [← Multiset.toFinset_filter,Multiset.toFinset_card_of_nodup (nd.filter _)]
      exact b i j h
    let i : Fin n := ⟨0,by omega⟩
    let V := (univ : Finset (Fin n)).erase i
    have fil : S.toFinset.filter (fun f => f i ∈ V) = S.toFinset :=
      filter_true_of_mem fun f hf => mem_erase.mpr ⟨nofix (d hf) i,mem_univ _⟩
    have size : S.toFinset.card = n-1 := calc
      _ = ∑ j ∈ V, ct S.toFinset i j := by
        dsimp only [ct]
        rw [sum_card_fiberwise_eq_card_filter S.toFinset V (fun f => f i),fil]
      _ = ∑ _j ∈ V, 1 := sum_congr rfl fun j hj => c i j (mem_erase.mp hj).1.symm
      _ = n-1 := by simp [V]
    have pos : S.toFinset ≠ ⊥ := by
      intro e
      rw [e] at size
      change 0 = n-1 at size
      omega
    refine ⟨by rw [size,one_mul],Finpartition.indiscrete pos,?_⟩
    intro P hp
    rw [Finpartition.indiscrete_parts,mem_singleton] at hp
    subst P
    refine ⟨d,size,?_⟩
    intro u v ne
    obtain ⟨f,hf⟩ := card_eq_one.mp (c u v ne)
    have e (g : (Equiv.Perm (Fin n))) : g ∈ S.toFinset ∧ g u = v ↔ g = f := by
      simpa only [mem_filter,mem_singleton] using (show g ∈ S.toFinset.filter (fun r => r u = v) ↔ g ∈ ({f} : (Finset (Equiv.Perm (Fin n)))) by rw [hf])
    exact ⟨f,(e f).mpr rfl,fun g h => (e g).mp h⟩

  let cap := n^12 * n^(n/4)

  /- Only a one-graph avoidance problem. No simultaneous choices. -/
  let Fresh (M : (Fin n → Fin n → ℕ)) : Prop :=
    ∀ B : (Finset (Equiv.Perm (Fin n))), B.card ≤ cap + 14*n →
      ∃ X : (Finset (Equiv.Perm (Fin n))), X ⊆ D n ∧ Disjoint X B ∧ X.card ≤ n ∧
        ∀ i j, i ≠ j → mass X.val i j = M i j


  let Pack (F : (Finset (Equiv.Perm (Fin n)))) (k : ℕ) (S : (Multiset (Equiv.Perm (Fin n)))) : Prop :=
    S.Nodup ∧ S.toFinset ⊆ D n ∧ Disjoint S.toFinset F ∧ S.toFinset.card ≤ k*n
  have start (F : (Finset (Equiv.Perm (Fin n)))) : Pack F 0 0 := by
    simp [Pack]

  have takeCell {F : (Finset (Equiv.Perm (Fin n)))} {k : ℕ} {S : (Multiset (Equiv.Perm (Fin n)))} {M : (Fin n → Fin n → ℕ)}
      (fc : F.card ≤ cap + 2*n) (pk : Pack F k S) (step : k ≤ 12) (h : Fresh M) :
      ∃ X : (Multiset (Equiv.Perm (Fin n))), (∀ i j, i ≠ j → mass X i j = M i j) ∧ Pack F (k+1) (S+X) := by
    have c := card_union_le F S.toFinset
    have s := pk.2.2.2
    have e := Nat.mul_le_mul_right n step
    obtain ⟨X,xd,xa,xc,xm⟩ := h (F ∪ S.toFinset) (by omega)
    refine ⟨X.val,xm,?_⟩
    refine ⟨?_,?_,?_,?_⟩
    · exact Multiset.nodup_add.mpr ⟨pk.1,X.nodup,Multiset.disjoint_left.mpr fun a b =>
        disjoint_left.mp xa b (mem_union_right _ (Multiset.mem_toFinset.mpr a))⟩
    · rw [Multiset.toFinset_add,val_toFinset]; exact union_subset pk.2.1 xd
    · rw [Multiset.toFinset_add,val_toFinset]
      exact disjoint_union_left.mpr ⟨pk.2.2.1,xa.mono_right subset_union_left⟩
    · rw [Multiset.toFinset_add,val_toFinset,Nat.add_mul,one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add s xc)


  let Reg (M : (Fin n → Fin n → ℕ)) (d : ℕ) :=
    (∀ i, ∑ j, M i j = d) ∧ (∀ j, ∑ i, M i j = d)
  let Eligible (M : (Fin n → Fin n → ℕ)) : Prop :=
    (∀ i, M i i = 0) ∧ (∀ i j, M i j ≤ 1) ∧
    ∃ d : ℕ, (∀ i, ∑ j, M i j = d) ∧ (∀ j, ∑ i, M i j = d) ∧ n ≤ 8*d
  have av (M : (Fin n → Fin n → ℕ)) (e : Eligible M) : Fresh M := by
    obtain ⟨diag,sim,d,l,r,big⟩ := e
    intro B bc
    obtain ⟨X,xd,xa,xc,xm⟩ := factor mark complete large d (by omega) M diag sim l r B
      (initial large big bc)
    let i : Fin n := ⟨0,by omega⟩
    have c : d ≤ n := calc
      _ = ∑ j, M i j := (l i).symm
      _ ≤ ∑ _j : Fin n, 1 := sum_le_sum fun j _ => sim _ _
      _ = n := by simp
    exact ⟨X,xd,xa,xc.le.trans c,fun i j _ => (mVal X i j).trans (xm i j)⟩
  let Plus (M : (Fin n → Fin n → ℕ)) (p : (Equiv.Perm (Fin n))) : (Fin n → Fin n → ℕ) := fun i j => M i j + hit p i j
  let Repair (Z G : (Finset (Equiv.Perm (Fin n)))) (k : ℕ) : Prop :=
    ∃ A : (Finset (Equiv.Perm (Fin n))), A ⊆ D n ∧ Disjoint A (G ∪ Z) ∧ A.card = k * (n-1) ∧
      (∃ q : Finpartition A, ∀ t ∈ q.parts, IsPerfectSet n t) ∧
      ∃ q : Finpartition (A ∪ Z), ∀ t ∈ q.parts, IsPerfectSet n t

  have finish {Z G : (Finset (Equiv.Perm (Fin n)))} {S : (Multiset (Equiv.Perm (Fin n)))} {m k : ℕ} (zd : Z ⊆ D n)
      (pk : Pack (G ∪ Z) m S) (a : Tiles S k) (b : Tiles (S+Z.val) (k+2)) :
      Repair Z G k := by
    obtain ⟨sc,st⟩ := a pk.1 pk.2.1
    refine ⟨S.toFinset,pk.2.1,pk.2.2.1,sc,st,?_⟩
    have d : Disjoint S Z.val := Multiset.disjoint_left.mpr fun x y =>
      disjoint_left.mp pk.2.2.1 (Multiset.mem_toFinset.mpr x) (mem_union_right _ y)
    have e := b (Multiset.nodup_add.mpr ⟨pk.1,Z.nodup,d⟩)
    rw [Multiset.toFinset_add,val_toFinset] at e
    exact (e (union_subset pk.2.1 zd)).2

  have val_erase {U : (Finset (Equiv.Perm (Fin n)))} {a : (Equiv.Perm (Fin n))} (ha : a ∈ U) :
      U.val = (U.erase a).val + {a} := by
    have h : Disjoint (U.erase a) {a} := by simp
    have e : U.erase a ∪ {a} = U := by simp [ha]
    simpa only [disjUnion_eq_union,e,singleton_val] using disjUnion_val _ _ h

  have val_split {Z U : (Finset (Equiv.Perm (Fin n)))} {a b : (Equiv.Perm (Fin n))}
      (us : U ⊆ Z) (ha : a ∈ U) (hb : b ∈ Z \ U) :
      Z.val = (U.erase a).val + ((Z \ U).erase b).val + {a} + {b} := by
    have d : Disjoint U (Z \ U) := disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x
    have e := disjUnion_val _ _ d
    rw [disjUnion_eq_union,union_sdiff_of_subset us,val_erase ha,val_erase hb] at e
    rw [e]; ac_rfl

  have bound (hn : 2 ≤ n) : 4 * (n-1) ≤ 220 * n^4 := by
    have h : n ≤ n^4 := by
      simpa using Nat.pow_le_pow_right (show n > 0 by omega) (show 1 ≤ 4 by decide)
    omega

  let Small (M : (Fin n → Fin n → ℕ)) :=
    (∀ i, M i i = 0) ∧ (∀ i j, M i j ≤ 1) ∧
      ∃ d, Reg M d ∧ 14*n ≤ 100*d ∧ 100*d ≤ 16*n
  let Mask (M : (Fin n → Fin n → ℕ)) (k : ℕ) := ∃ d, Reg M d ∧ 100*d ≤ k*n

  let Away (B T : (Fin n → Fin n → ℕ)) := ∀ i j, T i j ≠ 0 → B i j = 0


  have fill (T : (Fin n → Fin n → ℕ)) (m : Mask T 33) : ∃ B, Small B ∧ Away B T := by
    obtain ⟨k,c,h⟩ := m
    obtain ⟨B,z,b,l,r,w⟩ := maskFactor (by omega) T k c.1 c.2 h (15*n/100) (by omega)
    exact ⟨B,⟨z,b,15*n/100,⟨l,r⟩,by omega,by omega⟩,w⟩
  let rest (M : (Fin n → Fin n → ℕ)) : (Fin n → Fin n → ℕ) := fun i j => if i = j then 0 else 1 - M i j

  have addReg {A B : (Fin n → Fin n → ℕ)} {d e : ℕ} (a : Reg A d) (b : Reg B e) :
      Reg (A+B) (d+e) := by
    constructor
    · intro i; simp only [Pi.add_apply,sum_add_distrib,a.1,b.1]
    · intro j; simp only [Pi.add_apply,sum_add_distrib,a.2,b.2]

  have regHit (a : (Equiv.Perm (Fin n))) : Reg (hit a) 1 := by
    constructor
    · intro i; simp [hit]
    · intro j
      simp only [hit,← a.eq_symm_apply]
      simp

  have maskSmall {B : (Fin n → Fin n → ℕ)} (s : Small B) : Mask B 16 := by
    obtain ⟨d,r,_,l⟩ := s.2.2
    exact ⟨d,r,l⟩

  have addMask {A B : (Fin n → Fin n → ℕ)} {k l : ℕ} (a : Mask A k) (b : Mask B l) :
      Mask (A+B) (k+l) := by
    obtain ⟨d,r,h⟩ := a
    obtain ⟨e,t,u⟩ := b
    exact ⟨d+e,addReg r t,by rw [Nat.add_mul]; omega⟩

  have maskRow {A : (Fin n → Fin n → ℕ)} {k : ℕ} (a : Mask A k) (p : (Equiv.Perm (Fin n))) (hn : 100 ≤ n) :
      Mask (A+hit p) (k+1) := addMask a ⟨1,regHit p,by omega⟩


  have smallQual {B : (Fin n → Fin n → ℕ)} (s : Small B) : Eligible B := by
    obtain ⟨d,r,l,h⟩ := s.2.2
    exact ⟨s.1,s.2.1,d,r.1,r.2,by omega⟩

  have plusQual (hn : 100 ≤ n) {B : (Fin n → Fin n → ℕ)} {p : (Equiv.Perm (Fin n))}
      (s : Small B) (pd : p ∈ D n) (dis : Away B (hit p)) : Eligible (Plus B p) := by
    obtain ⟨d,r,l,h⟩ := s.2.2
    have rr : Reg (Plus B p) (d+1) := addReg r (regHit p)
    refine ⟨?_,?_,d+1,rr.1,rr.2,by omega⟩
    · intro i
      simp [Plus,s.1,hit,nofix pd i]
    · intro i j
      by_cases e : hit p i j = 0
      · simpa [Plus,e] using s.2.1 i j
      · dsimp only [Plus]; rw [dis i j e,zero_add]
        dsimp only [hit]; split <;> decide
  have restQual (hn : 1000 ≤ n) {M : (Fin n → Fin n → ℕ)} (mask : Mask M 33)
      (diag : ∀ i, M i i = 0) (simpM : ∀ i j, M i j ≤ 1) : Eligible (rest M) := by
    obtain ⟨d,r,l⟩ := mask
    have comp (i j : Fin n) : rest M i j + M i j = if i = j then 0 else 1 := by
      dsimp only [rest]
      split
      · rename_i e; subst j; simp [diag]
      · exact Nat.sub_add_cancel (simpM i j)
    have sumK (i : Fin n) : (∑ j, if i = j then (0 : ℕ) else 1) = n-1 := by
      have e : (∑ j, if i = j then (0 : ℕ) else 1) + (∑ j, if i = j then (1 : ℕ) else 0) =
          ∑ _j : Fin n, (1 : ℕ) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by split <;> rfl
      simp at e
      omega
    refine ⟨by simp [rest],?_,n-1-d,?_,?_,by omega⟩
    · intro i j; dsimp only [rest]; split <;> omega
    · intro i
      have e := sum_congr (s₁ := univ) rfl (fun j _ => comp i j)
      rw [sum_add_distrib,r.1,sumK] at e
      omega
    · intro j
      have e := sum_congr (s₁ := univ) rfl (fun i _ => comp i j)
      rw [sum_add_distrib,r.2] at e
      simp_rw [eq_comm (b := j)] at e
      rw [sumK] at e
      omega


  have pairMask (hn : 1000 ≤ n) {B E : (Fin n → Fin n → ℕ)} (b : Small B) (e : Small E)
      (p u : (Equiv.Perm (Fin n))) : Mask (Plus B p + Plus E u) 33 := by
    obtain ⟨d,r,l⟩ := maskSmall b
    obtain ⟨c,s,k⟩ := maskSmall e
    exact ⟨d+1+(c+1),addReg (addReg r (regHit p)) (addReg s (regHit u)),by omega⟩

  have fourMask (hn : 1000 ≤ n) {B D₁ : (Fin n → Fin n → ℕ)} (b : Small B) (d : Small D₁)
      (p q u v : (Equiv.Perm (Fin n))) : Mask (B+D₁+hit p+hit q+hit u+hit v) 33 := by
    obtain ⟨i,r,l⟩ := maskSmall b
    obtain ⟨j,s,k⟩ := maskSmall d
    exact ⟨i+j+1+1+1+1,addReg (addReg (addReg (addReg (addReg r s) (regHit p)) (regHit q)) (regHit u))
      (regHit v),by omega⟩


  have makeSplit (hn : 1000 ≤ n) {U : (Finset (Equiv.Perm (Fin n)))} {p : (Equiv.Perm (Fin n))} (ud : U ⊆ D n) (hp : Missing U p)
      (T : (Fin n → Fin n → ℕ)) (mt : ∃ d, Reg T d ∧ 100*d ≤ 16*n+100) :
      ∃ (L R : (Multiset (Equiv.Perm (Fin n)))) (B Y : (Fin n → Fin n → ℕ)),
        U.val = L + R ∧ (∀ i j, i ≠ j → Y i j + B i j = mass R i j) ∧
        Eligible (Plus (mass L) p) ∧ Eligible Y ∧ Eligible B ∧ Eligible (Plus B p) ∧
        Small B ∧ Away B T ∧ Away B (hit p) := by
    obtain ⟨L,R,parts,l⟩ := thin hn U p ud hp.2
    change Small (mass L) at l
    obtain ⟨d₁,r₁,h₁⟩ := maskSmall l
    obtain ⟨d₂,r₂,h₂⟩ := mt
    obtain ⟨B,b,w⟩ := fill (mass L + T + hit p)
      ⟨d₁+d₂+1,addReg (addReg r₁ r₂) (regHit p),by omega⟩
    have h (i j : Fin n) (ne : i ≠ j) : mass L i j + mass R i j + hit p i j = 1 := by
      rw [← mAdd,← parts,mVal]
      exact hp.2 i j ne
    have d : Away B (hit p) := by
      intro i j x
      apply w i j
      simp only [Pi.add_apply]
      omega
    have dt : Away B T := by
      intro i j x
      apply w i j
      simp only [Pi.add_apply]
      omega
    have dl : Away (mass L) (hit p) := by
      intro i j ne
      by_cases e : i = j
      · subst j; exact l.1 i
      · have := h i j e; omega
    let M := mass L + B + hit p
    have diag (i : Fin n) : M i i = 0 := by
      simp [M,l.1,b.1,hit,nofix hp.1 i]
    have capM (i j : Fin n) : M i j ≤ 1 := by
      by_cases e : i = j
      · subst j; rw [diag]; decide
      have a := h i j e
      have y := b.2.1 i j
      have z := w i j
      simp only [M,Pi.add_apply] at z ⊢
      by_cases u : mass L i j + T i j + hit p i j = 0
      · omega
      · rw [z u]; omega
    have my := restQual hn (maskRow (addMask (maskSmall l) (maskSmall b)) p (by omega)) diag capM
    have sub (i j : Fin n) (ne : i ≠ j) : rest M i j + B i j = mass R i j := by
      have y := h i j ne
      have c := capM i j
      dsimp only [rest]; rw [if_neg ne]
      simp only [M,Pi.add_apply] at c ⊢
      omega
    exact ⟨L,R,B,rest M,parts,sub,plusQual (by omega) l hp.1 dl,my,smallQual b,
      plusQual (by omega) b hp.1 d,b,dt,d⟩

  have completePair (hn : 1000 ≤ n) {B E : (Fin n → Fin n → ℕ)} {p u : (Equiv.Perm (Fin n))}
      (b : Small B) (e : Small E) (pd : p ∈ D n) (ud : u ∈ D n)
      (bp : Away B (hit p)) (bu : Away B (hit u))
      (eb : Away E B) (ep : Away E (hit p)) (eu : Away E (hit u)) (pu : Apart p u) :
      ∃ C : (Fin n → Fin n → ℕ), Eligible C ∧ ∀ i j, i ≠ j →
        C i j + Plus B p i j + Plus E u i j = 1 := by
    let M := Plus B p + Plus E u
    have diag (i : Fin n) : M i i = 0 := by
      simp [M,Plus,b.1,e.1,hit,nofix pd i,nofix ud i]
    have simple (i j : Fin n) : M i j ≤ 1 := by
      have a := b.2.1 i j
      have c := e.2.1 i j
      have t := eb i j
      simp only [M,Plus,Pi.add_apply]
      by_cases x : p i = j
      · have y : u i ≠ j := fun h => pu i (x.trans h.symm)
        have z : hit p i j ≠ 0 := by simp [hit,x]
        simp [bp i j z,ep i j z,hit,x,y]
      · by_cases y : u i = j
        · have z : hit u i j ≠ 0 := by simp [hit,y]
          simp [bu i j z,eu i j z,hit,x,y]
        · simp only [hit,if_neg x,if_neg y]; by_cases w : B i j = 0
          · omega
          · rw [t w]; omega
    refine ⟨rest M,restQual hn (pairMask hn b e p u) diag simple,?_⟩
    intro i j ne
    rw [Nat.add_assoc]; dsimp only [rest]; rw [if_neg ne]
    exact Nat.sub_add_cancel (simple i j)


  have side {p : (Equiv.Perm (Fin n))} {U : (Finset (Equiv.Perm (Fin n)))} (hp : Missing U p) {L R : (Multiset (Equiv.Perm (Fin n)))} {A J : (Fin n → Fin n → ℕ)}
      (parts : U.val = L + R) (sub : ∀ i j, i ≠ j → J i j + A i j = mass R i j)
      {X Y B P : (Multiset (Equiv.Perm (Fin n)))}
      (hx : ∀ i j, i ≠ j → mass X i j = Plus (mass L) p i j)
      (hy : ∀ i j, i ≠ j → mass Y i j = J i j)
      (hb : ∀ i j, i ≠ j → mass B i j = A i j)
      (hP : ∀ i j, i ≠ j → mass P i j = Plus A p i j) :
      block (X+Y+B) ∧ block (R+X) ∧ block (L+Y+P) := by
    refine ⟨?_,?_,?_⟩ <;> intro i j ne <;>
      have h := hp.2 i j ne <;>
      rw [← mVal,parts,mAdd] at h <;>
      have e := sub i j ne <;>
      simp only [mAdd,hx i j ne,hy i j ne,hb i j ne,hP i j ne,Plus] <;> omega


  have repair (hn : 1000 ≤ n) {Z G U V : (Finset (Equiv.Perm (Fin n)))} {p q a b u v : (Equiv.Perm (Fin n))}
      (zd : Z ⊆ D n) (fc : (G ∪ Z).card ≤ cap + 2*n)
      (sz : Z.val = U.val + V.val + {a} + {b}) (ud : U ⊆ D n) (vd : V ⊆ D n)
      (hp : Missing U p) (hq : Missing V q) (r : Relay p q a b u v) : Repair Z G 4 := by
    have du := r.1
    have dv := r.2.1
    have pu := r.2.2.1
    have qv := r.2.2.2.2.1
    obtain ⟨L₁,R₁,B₁,Y₁,s1p,s1u,sx,sy,sb,sp,smallB,bu,bp⟩ :=
      makeSplit hn ud hp (hit u) ⟨1,regHit u,by omega⟩
    obtain ⟨L₂,R₂,B₂,Y₂,s2p,s2u,tx,ty,tb,tp,d,dv₁,dq⟩ :=
      makeSplit hn vd hq (hit v) ⟨1,regHit v,by omega⟩
    obtain ⟨E,e,avoid⟩ := fill _ (fourMask hn smallB d p q u v)
    have eb : Away E B₁ := by
      intro i j ne; apply avoid i j; simp only [Pi.add_apply]; omega
    have ed : Away E B₂ := by
      intro i j ne; apply avoid i j; simp only [Pi.add_apply]; omega
    have ep : Away E (hit p) := by
      intro i j ne; apply avoid i j; simp only [Pi.add_apply]; omega
    have eq : Away E (hit q) := by
      intro i j ne; apply avoid i j; simp only [Pi.add_apply]; omega
    have eu : Away E (hit u) := by
      intro i j ne; apply avoid i j; simp only [Pi.add_apply]; omega
    have ev : Away E (hit v) := by
      intro i j ne; apply avoid i j; simp only [Pi.add_apply]; omega
    obtain ⟨C,c,w⟩ := completePair hn smallB e hp.1 du bp bu eb ep eu pu
    obtain ⟨H,z,y⟩ := completePair hn d e hq.1 dv dq dv₁ ed eq ev qv

    have fC := c
    have fH := z
    have fu := plusQual (by omega) e du eu
    have fv := plusQual (by omega) e dv ev
    have e (i j : Fin n) (ne : i ≠ j) := And.intro (w i j ne) (y i j ne)
    obtain ⟨X,hX,pk1⟩ := takeCell fc (start _) (by decide) (av _ sx)
    obtain ⟨Y,hY,pk2⟩ := takeCell fc pk1 (by decide) (av _ sy)
    obtain ⟨B,hB,pk3⟩ := takeCell fc pk2 (by decide) (av _ sb)
    obtain ⟨P,hP,pk4⟩ := takeCell fc pk3 (by decide) (av _ sp)
    obtain ⟨W,hW,pk5⟩ := takeCell fc pk4 (by decide) (av _ tx)
    obtain ⟨J,hJ,pk6⟩ := takeCell fc pk5 (by decide) (av _ ty)
    obtain ⟨D₁,hD₁,pk7⟩ := takeCell fc pk6 (by decide) (av _ tb)
    obtain ⟨Q,hQ,pk8⟩ := takeCell fc pk7 (by decide) (av _ tp)
    obtain ⟨I,hI,pk9⟩ := takeCell fc pk8 (by decide) (av _ fC)
    obtain ⟨K₁,hK₁,pk10⟩ := takeCell fc pk9 (by decide) (av _ fH)
    obtain ⟨M,hM,pk11⟩ := takeCell fc pk10 (by decide) (av _ fu)
    obtain ⟨N,hN,pk12⟩ := takeCell fc pk11 (by decide) (av _ fv)
    obtain ⟨s0,s1,s2⟩ := side hp s1p s1u hX hY hB hP
    obtain ⟨t0,t1,t2⟩ := side hq s2p s2u hW hJ hD₁ hQ
    have pre1 : block (I+P+M) := by
      intro i j ne
      rw [mAdd,mAdd,hI i j ne,hP i j ne,hM i j ne]
      exact (e i j ne).1
    have pre2 : block (K₁+Q+N) := by
      intro i j ne
      rw [mAdd,mAdd,hK₁ i j ne,hQ i j ne,hN i j ne]
      exact (e i j ne).2
    have post1 : block (I+B+{a}+N) := by
      intro i j ne
      simp only [mAdd,mOne,hI i j ne,hB i j ne,hN i j ne,Plus]
      have h := (e i j ne).1
      have d := r.2.2.2.2.2.2.1 i j
      dsimp only [Plus] at h
      omega
    have post2 : block (K₁+D₁+{b}+M) := by
      intro i j ne
      simp only [mAdd,mOne,hK₁ i j ne,hD₁ i j ne,hM i j ne,Plus]
      have h := (e i j ne).2
      have d := r.2.2.2.2.2.2.2 i j
      dsimp only [Plus] at h
      omega

    refine finish zd pk12 ?_ ?_
    · have h := joinTiles (joinTiles (single (by omega) s0) (single (by omega) t0))
        (joinTiles (single (by omega) pre1) (single (by omega) pre2))
      convert h using 1
      ac_rfl
    · have h := joinTiles (joinTiles (joinTiles (single (by omega) s1) (single (by omega) s2))
        (joinTiles (single (by omega) t1) (single (by omega) t2)))
        (joinTiles (single (by omega) post1) (single (by omega) post2))
      rw [sz,s1p,s2p]
      convert h using 1
      ac_rfl
  intro Z zd zc twice _ near G _ gc
  obtain ⟨U,us,uc,a,ha,b,hb,thinZ⟩ := near
  obtain ⟨p,q,hp,hq,tr⟩ := extract (by omega) zd zc twice us uc ha hb thinZ
  have fc : (G ∪ Z).card ≤ cap + 2*n := by
    have := card_union_le G Z
    dsimp only [cap]
    omega

  have sud := (erase_subset a U).trans (us.trans zd)
  have svd := (erase_subset b (Z \ U)).trans (sdiff_subset.trans zd)
  have sz := val_split us ha hb
  have ok : Repair Z G 4 := by
    rcases either_bridge (by omega) tr hp.1 (zd (us ha)) (zd (mem_sdiff.mp hb).1)
      with ⟨u,v,r⟩|⟨u,v,r⟩
    · exact repair (by omega) zd fc sz sud svd hp hq r
    · have rev : Z.val = (U.erase a).val + ((Z \ U).erase b).val + {b} + {a} := by
        rw [sz]; ac_rfl
      exact repair (by omega) zd fc rev sud svd hp hq r
  obtain ⟨A,d,e,s,t,u⟩ := ok
  exact ⟨A,d,e,s.le.trans (bound (by omega)),t,u⟩

end OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1
