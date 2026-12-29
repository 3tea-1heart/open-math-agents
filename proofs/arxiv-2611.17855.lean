import OMAStatements.S_arxiv_2611_17855
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_arxiv_2611_17855
namespace ArrayProof

open Finset
variable {n : ℕ}

def matchesAt : ℕ → List ℕ → List ℕ → ℕ
  | k+1, a::u, b::v => (a == b).toNat + matchesAt k u v
  | _,_,_ => 0

def agree (n : ℕ) (u v : List ℕ) : Bool := matchesAt n u v == 1

def code (p : Equiv.Perm (Fin n)) := List.ofFn (fun i => (p i).val)

theorem matchesOfFn (a b : Fin n → ℕ) :
    matchesAt n (List.ofFn a) (List.ofFn b) = ∑ i, if a i = b i then 1 else 0 := by
  induction n with
  | zero => simp [matchesAt]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,matchesAt,ih,Fin.sum_univ_succ]
    by_cases h : a 0 = b 0 <;> simp [h]

def goodWord (n : ℕ) (p : List ℕ) : Bool :=
  p.length == n && (p.all fun i => decide (i < n)) && decide p.Nodup

def goodRows (n : ℕ) : List (List ℕ) → Bool
  | [] => true
  | p::ps => goodWord n p && (ps.all fun q => p != q && agree n p q) && goodRows n ps

theorem perm_of_good {p : List ℕ} (hp : goodWord n p = true) :
    ∃ σ : Equiv.Perm (Fin n), code σ = p := by
  simp only [goodWord,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨rfl,bd⟩,nd⟩ := hp
  let f (i : Fin p.length) : Fin p.length := ⟨p.get i,bd _ (List.get_mem _ _)⟩
  have inj : Function.Injective f := by
    intro i j e
    exact nd.get_inj_iff.mp (congrArg Fin.val e)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  change List.ofFn (fun i : Fin p.length => p.get i) = p
  exact List.ofFn_get p

theorem agree_iff (p q : Equiv.Perm (Fin n)) :
    agree n (code p) (code q) = true ↔
      (univ.filter fun i => p i = q i).card = 1 := by
  rw [agree,code,code,matchesOfFn,beq_iff_eq,card_filter]
  simp only [Fin.val_inj]

theorem realize (ps : List (List ℕ)) (h : goodRows n ps = true) :
    ∃ A : Finset (Equiv.Perm (Fin n)), IsIndexOneArray A ∧ A.card = ps.length ∧
      ∀ σ ∈ A, code σ ∈ ps := by
  classical
  induction ps with
  | nil => exact ⟨∅,by simp [IsIndexOneArray]⟩
  | cons p ps ih =>
    simp only [goodRows,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at h
    obtain ⟨⟨hp,adj⟩,rest⟩ := h
    obtain ⟨σ,rfl⟩ := perm_of_good hp
    obtain ⟨A,hA,sz,mem⟩ := ih rest
    have outside : σ ∉ A := fun hσ => (adj _ (mem _ hσ)).1 rfl
    refine ⟨insert σ A,?_,by rw [card_insert_of_notMem outside,sz,List.length_cons],?_⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hxA <;> rcases mem_insert.mp hy with rfl|hyA
      · exact (ne rfl).elim
      · exact (agree_iff _ _).mp (adj _ (mem _ hyA)).2
      · have sym : (fun i => x i = y i) = (fun i => y i = x i) := by funext i; exact propext eq_comm
        simp only [sym]
        exact (agree_iff _ _).mp (adj _ (mem _ hxA)).2
      · exact hA _ hxA _ hyA ne
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem _ hx)

/-- Forty-five permutations of thirteen letters. Every two of them agree in exactly one position.
They form an array invariant under the Heisenberg group of order 27, acting on positions and
symbols with orbits of sizes 1, 3 and 9. -/
def fortyFive : List (List ℕ) :=
  [[1,7,10,4,3,9,6,12,2,0,11,5,8],
   [1,8,11,5,0,10,7,4,3,2,9,12,6],
   [1,9,12,6,2,5,11,8,0,3,4,7,10],
   [2,7,11,6,4,3,0,1,8,12,5,10,9],
   [2,8,12,4,10,1,3,0,5,9,7,6,11],
   [2,9,10,5,7,0,1,3,11,6,12,8,4],
   [3,7,12,5,11,8,10,6,9,4,0,2,1],
   [3,8,10,6,5,4,9,11,12,7,1,0,2],
   [3,9,11,4,8,12,5,7,6,10,2,1,0],
   [4,0,6,5,10,12,8,1,7,3,11,9,2],
   [4,1,10,8,0,3,11,9,6,5,7,2,12],
   [4,2,12,9,8,0,6,5,3,11,1,10,7],
   [4,3,11,7,2,9,1,10,12,8,0,6,5],
   [5,0,4,6,3,1,10,9,11,8,2,12,7],
   [5,1,11,9,6,7,3,12,0,4,10,8,2],
   [5,2,10,7,12,6,0,4,9,3,8,1,11],
   [5,3,12,8,9,11,7,1,2,10,6,0,4],
   [6,0,5,4,9,7,1,11,3,12,8,2,10],
   [6,1,12,7,5,10,8,3,4,0,2,11,9],
   [6,2,11,8,3,5,4,0,10,7,12,9,1],
   [6,3,10,9,11,1,12,8,7,2,5,4,0],
   [7,8,0,9,4,11,1,6,10,3,2,5,12],
   [7,10,3,5,2,1,4,12,6,11,8,0,9],
   [7,11,1,4,0,5,12,3,9,8,6,10,2],
   [7,12,2,6,11,9,8,0,3,5,10,1,4],
   [8,9,0,7,3,4,12,1,5,11,10,2,6],
   [8,10,2,4,6,0,7,9,12,3,5,11,1],
   [8,11,3,6,12,10,1,5,2,4,7,9,0],
   [8,12,1,5,9,3,6,10,0,7,2,4,11],
   [9,7,0,8,12,1,5,10,3,6,4,11,2],
   [9,10,1,6,8,11,3,4,7,0,12,2,5],
   [9,11,2,5,3,7,0,8,4,10,1,6,12],
   [9,12,3,4,5,6,11,1,10,2,0,8,7],
   [10,7,5,1,0,6,3,8,12,11,2,9,4],
   [10,8,4,3,2,7,6,1,9,5,12,11,0],
   [10,9,6,2,5,11,0,12,3,8,7,4,1],
   [10,12,11,0,7,1,9,5,4,3,6,2,8],
   [11,7,4,2,9,10,12,0,6,3,1,8,5],
   [11,8,6,1,12,9,4,3,0,10,5,2,7],
   [11,9,5,3,6,1,8,4,2,7,0,10,12],
   [11,10,12,0,3,6,1,7,8,5,9,4,2],
   [12,7,6,3,8,5,1,9,4,2,10,0,11],
   [12,8,5,2,3,0,11,10,7,4,6,1,9],
   [12,9,4,1,11,3,7,5,10,0,8,6,2],
   [12,11,10,0,6,8,4,1,3,9,2,7,5]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem lower_thirteen : ∃ A : Finset (Equiv.Perm (Fin 13)), IsIndexOneArray A ∧ A.card = 45 := by
  have h : goodRows 13 fortyFive = true := by decide +kernel
  obtain ⟨A,hA,sz,_⟩ := realize _ h
  exact ⟨A,hA,sz⟩

end ArrayProof

/-- The array bound fails at n = 13, since 4 * 45 = 180 exceeds 13 ^ 2 + 8 = 177. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_17855.main) := by
  intro h
  obtain ⟨A,hA,sz⟩ := ArrayProof.lower_thirteen
  have bound := h.2 13 (by norm_num) A hA
  rw [sz] at bound
  norm_num at bound
