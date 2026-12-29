import OMAStatements.S_oeis_a301977

namespace OMA.OeisA301977

open OMA.S_oeis_a301977 Finset

/-! Right-hand side: parity of Stirling numbers of the second kind. -/

/-- Parity of `S(m, 2j+1)`. -/
def f (m j : Nat) : Nat := Nat.stirlingSecond m (2*j+1) % 2

lemma st_even (m j : ℕ) :
    Nat.stirlingSecond (m+1) (2*j+1+1) % 2 = f m j := by
  rw [Nat.stirlingSecond_succ_succ,Nat.add_mod,Nat.mul_mod,
    show (2*j+1+1)%2=0 by omega]
  simp [f]

lemma vanish {m j : ℕ} (h : m < 2*j+1) : f m j = 0 := by
  simp [f,Nat.stirlingSecond_eq_zero_of_lt h]

lemma first (n : ℕ) : f (n+1) 0 = 1 := by
  simp [f,Nat.stirlingSecond_one_right]

lemma step (n j : ℕ) : f (n+2) (j+1) = (f (n+1) (j+1) + f n j) % 2 := by
  unfold f
  rw [Nat.stirlingSecond_succ_succ,Nat.add_mod,Nat.mul_mod,show (2*(j+1)+1)%2=1 by omega,
    Nat.one_mul,show 2*(j+1)=2*j+1+1 by omega,st_even,Nat.mod_mod]
  rfl

lemma twice (k : ℕ) : 2*(k+1) = 2*k+1+1 := by omega

theorem dbl (m : Nat) :
    (∀ j, f (2*m) (2*j) = f m j) ∧ (∀ j, f (2*m) (2*j+1) = 0) ∧
    (∀ j, f (2*m+1) (2*j) = f (m+1) j) ∧ (∀ j, f (2*m+1) (2*j+1) = f m j) := by
  induction m with
  | zero =>
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · rw [vanish (by omega),vanish (by omega)]
    · exact vanish (by omega)
    · cases j
      · rfl
      · rw [vanish (by omega),vanish (by omega)]
    · rw [vanish (by omega),vanish (by omega)]
  | succ m ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [twice m]
    have e : ∀ j, f (2*m+1+1) (2*j) = f (m+1) j := by
      rintro (_|j)
      · simp only [Nat.mul_zero,first]
      rw [twice j,step,b,← twice j,c,Nat.add_zero]
      exact Nat.mod_mod _ _
    have z (j) : f (2*m+1+1) (2*j+1) = 0 := by
      rw [step,d,a]; omega
    refine ⟨e,z,?_,fun j => ?_⟩
    · rintro (_|j)
      · simp only [Nat.mul_zero,first]
      rw [twice j,step,d,← twice j,e,step m]
    · rw [step,z,c,Nat.zero_add]
      exact Nat.mod_mod _ _

/-- Stern's diatomic sequence, as the number of odd `S(m, 2j+1)`. -/
def s (m : Nat) : Nat := ∑ j ∈ Finset.range m, f m j

theorem sum_range_double (g : Nat → Nat) (t : Nat) :
    ∑ j ∈ Finset.range (2*t), g j = ∑ i ∈ Finset.range t, (g (2*i) + g (2*i+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    omega

lemma stern (t : ℕ) : s (2*t) = s t ∧ s (2*t+1) = s t + s (t+1) := by
  obtain ⟨a,b,c,d⟩ := dbl t
  unfold s
  constructor
  · rw [sum_range_double]
    simp only [a,b,Nat.add_zero]
  rw [sum_range_succ,sum_range_double,sum_range_succ (f (t+1))]
  simp only [c,d,sum_add_distrib]
  omega

theorem rhs (n : ℕ) :
    (∑ k ∈ range n, Nat.stirlingSecond (n+1) (k+1) % 2) + 1 = s n + s (n+1) := by
  have h : (∑ k ∈ range (n+1), Nat.stirlingSecond (n+1) (k+1) % 2) =
      ∑ k ∈ range (2*(n+1)), Nat.stirlingSecond (n+1) (k+1) % 2 := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    simp [Nat.stirlingSecond_eq_zero_of_lt (show n+1<i+1 by omega)]
  rw [sum_range_succ,Nat.stirlingSecond_self,sum_range_double] at h
  simp only [st_even,sum_add_distrib] at h
  change _ + 1 = s (n+1) + ∑ j ∈ range (n+1), f n j at h
  rw [sum_range_succ (f n),vanish (by omega),Nat.add_zero,Nat.add_comm (s (n+1))] at h
  exact h

/-! Left-hand side: counting even and odd elements of `subseqs n`. -/

def N (b : ℕ) (T : Finset ℕ) := (T.filter (fun x => x%2=b)).card

lemma card_split (T : Finset ℕ) : T.card = N 0 T + N 1 T := by
  have h := card_filter_add_card_filter_not (s:=T) (fun x => x%2=0)
  rw [filter_congr (show ∀ x ∈ T, (¬ x%2=0) ↔ x%2=1 from fun _ _ => by omega)] at h
  exact h.symm

def Closed (T : Finset ℕ) := ∀ x ∈ T, x/2 ∈ T

lemma lastBit {T : Finset ℕ} (closed : Closed T) (b : ℕ) (hb : b < 2) :
    Closed (appendDigit T b) ∧ N b (appendDigit T b) = T.card ∧
    N (1-b) (appendDigit T b) = N (1-b) T := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    rw [appendDigit,mem_union,mem_image] at h
    apply mem_union.mpr
    left
    rcases h with h | ⟨y,hy,h⟩
    · exact closed x h
    rwa [show x/2=y by omega]
  · have h : (appendDigit T b).filter (fun x => x%2=b) = T.image (fun x => 2*x+b) := by
      ext x
      simp only [mem_filter,appendDigit,mem_union,mem_image]
      constructor
      · rintro ⟨hx|hy,hp⟩
        · exact ⟨x/2,closed x hx,by omega⟩
        exact hy
      rintro ⟨y,hy,e⟩
      exact ⟨Or.inr ⟨y,hy,e⟩,by omega⟩
    rw [N,h,card_image_of_injective _ (by intro x y h; dsimp at h; omega)]
  · unfold N
    congr 1
    ext x
    simp only [mem_filter,appendDigit,mem_union,mem_image]
    constructor
    · rintro ⟨hx|⟨y,_,e⟩,hp⟩
      · exact ⟨hx,hp⟩
      omega
    exact fun h => ⟨Or.inl h.1,h.2⟩

lemma counts (n : ℕ) :
    Closed (subseqs n) ∧ N 1 (subseqs n) = s n ∧ N 0 (subseqs n) = s (n+1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [subseqs]
    split
    · subst n
      simp [Closed,N,s,first,filter_singleton]
    next hn =>
      generalize e : n/2 = m
      obtain ⟨h,u,v⟩ := ih m (by omega)
      have hc := card_split (subseqs m)
      obtain ⟨p,q⟩ := stern m
      rcases Nat.mod_two_eq_zero_or_one n with r|r
      · rw [r,show n=2*m by omega]
        obtain ⟨l,x,y⟩ := lastBit h 0 (by omega)
        exact ⟨l,y.trans (u.trans p.symm),by omega⟩
      · rw [r,show n=2*m+1 by omega,← twice m]
        obtain ⟨l,x,y⟩ := lastBit h 1 (by omega)
        exact ⟨l,by omega,y.trans (v.trans (stern (m+1)).1.symm)⟩

end OMA.OeisA301977
open OMA.OeisA301977

theorem OMA.solution : type_of% @OMA.S_oeis_a301977.main := by
  intro n _
  have h := card_split (OMA.S_oeis_a301977.subseqs n)
  have p := (counts n).2
  have q := rhs n
  omega
