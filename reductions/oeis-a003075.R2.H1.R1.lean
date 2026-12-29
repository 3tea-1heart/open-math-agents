import OMAReductions.R_oeis_a003075_R2

-- Reduction oeis-a003075.R2.H1.R1 of step oeis-a003075.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a003075_R2_H1_R1

open OMA.S_oeis_a003075

def H1 : Prop :=
  let F := fun m : ℕ => if m = 9 then 21 else if m = 10 then 25 else
    if m = 11 then 35 else if m = 12 then 39 else if m = 13 then 45 else 51
  ∀ T : List (Fin 11 × Fin 11), T.length = 33 → (∀ c ∈ T, c.1 < c.2) →
    (∀ P Q R : List (Fin 11 × Fin 11), T = P ++ Q → R.length = P.length →
      (∀ c ∈ R, c.1 < c.2) →
      R.map (fun c : Fin 11 × Fin 11 => c.1.val * 11 + c.2.val) <
        P.map (fun c : Fin 11 × Fin 11 => c.1.val * 11 + c.2.val) →
      ∀ e : Equiv.Perm (Fin 11), ∃ x : Fin 11 → ℕ, (∀ i, x i ≤ 1) ∧
        ∀ f : Equiv.Perm (Fin 11), run ((0,1)::R) x ≠ run ((0,1)::P) (x ∘ f) ∘ e) →
    let L := (0,1)::T
    (∀ b : ℕ, b ≤ 1 → ∀ m : ℕ, 9 ≤ m → m < 11 →
      ∀ P Q : List (Fin 11 × Fin 11), L = P ++ Q →
      ∀ A : Finset (Fin 11 → ℕ), (∀ x ∈ A, ∀ i, x i ≤ 1) →
      (∀ x ∈ A, (Finset.univ.filter fun i => x i ≠ b).card = m) →
      (∀ x ∈ A, ∀ y ∈ A, ∃ e : Equiv.Perm (Fin 11), y = x ∘ e) →
      Set.InjOn (run P) ↑A →
      let cost := fun x : Fin 11 → ℕ => (P.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m
      (∀ x ∈ A, cost x ≤ L.length) ∧
      ∑ x ∈ A, (1/2:ℚ)^(L.length - cost x) ≤ 1) →
    ∃ (z : Fin 11 → Fin 2) (i j : Fin 11),
      run L (fun k => (z k).val) ≠ run L ((fun k => (z k).val) ∘ Equiv.swap i j)

def H2 : Prop :=
  let F := fun m : ℕ => if m = 9 then 21 else if m = 10 then 25 else
    if m = 11 then 35 else if m = 12 then 39 else if m = 13 then 45 else 51
  ∀ T : List (Fin 13 × Fin 13), T.length = 43 → (∀ c ∈ T, c.1 < c.2) →
    (∀ P Q R : List (Fin 13 × Fin 13), T = P ++ Q → R.length = P.length →
      (∀ c ∈ R, c.1 < c.2) →
      R.map (fun c : Fin 13 × Fin 13 => c.1.val * 13 + c.2.val) <
        P.map (fun c : Fin 13 × Fin 13 => c.1.val * 13 + c.2.val) →
      ∀ e : Equiv.Perm (Fin 13), ∃ x : Fin 13 → ℕ, (∀ i, x i ≤ 1) ∧
        ∀ f : Equiv.Perm (Fin 13), run ((0,1)::R) x ≠ run ((0,1)::P) (x ∘ f) ∘ e) →
    let L := (0,1)::T
    (∀ b : ℕ, b ≤ 1 → ∀ m : ℕ, 9 ≤ m → m < 13 →
      ∀ P Q : List (Fin 13 × Fin 13), L = P ++ Q →
      ∀ A : Finset (Fin 13 → ℕ), (∀ x ∈ A, ∀ i, x i ≤ 1) →
      (∀ x ∈ A, (Finset.univ.filter fun i => x i ≠ b).card = m) →
      (∀ x ∈ A, ∀ y ∈ A, ∃ e : Equiv.Perm (Fin 13), y = x ∘ e) →
      Set.InjOn (run P) ↑A →
      let cost := fun x : Fin 13 → ℕ => (P.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m
      (∀ x ∈ A, cost x ≤ L.length) ∧
      ∑ x ∈ A, (1/2:ℚ)^(L.length - cost x) ≤ 1) →
    ∃ (z : Fin 13 → Fin 2) (i j : Fin 13),
      run L (fun k => (z k).val) ≠ run L ((fun k => (z k).val) ∘ Equiv.swap i j)

def H3 : Prop :=
  let F := fun m : ℕ => if m = 9 then 21 else if m = 10 then 25 else
    if m = 11 then 35 else if m = 12 then 39 else if m = 13 then 45 else 51
  ∀ T : List (Fin 14 × Fin 14), T.length = 49 → (∀ c ∈ T, c.1 < c.2) →
    (∀ P Q R : List (Fin 14 × Fin 14), T = P ++ Q → R.length = P.length →
      (∀ c ∈ R, c.1 < c.2) →
      R.map (fun c : Fin 14 × Fin 14 => c.1.val * 14 + c.2.val) <
        P.map (fun c : Fin 14 × Fin 14 => c.1.val * 14 + c.2.val) →
      ∀ e : Equiv.Perm (Fin 14), ∃ x : Fin 14 → ℕ, (∀ i, x i ≤ 1) ∧
        ∀ f : Equiv.Perm (Fin 14), run ((0,1)::R) x ≠ run ((0,1)::P) (x ∘ f) ∘ e) →
    let L := (0,1)::T
    (∀ b : ℕ, b ≤ 1 → ∀ m : ℕ, 9 ≤ m → m < 14 →
      ∀ P Q : List (Fin 14 × Fin 14), L = P ++ Q →
      ∀ A : Finset (Fin 14 → ℕ), (∀ x ∈ A, ∀ i, x i ≤ 1) →
      (∀ x ∈ A, (Finset.univ.filter fun i => x i ≠ b).card = m) →
      (∀ x ∈ A, ∀ y ∈ A, ∃ e : Equiv.Perm (Fin 14), y = x ∘ e) →
      Set.InjOn (run P) ↑A →
      let cost := fun x : Fin 14 → ℕ => (P.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m
      (∀ x ∈ A, cost x ≤ L.length) ∧
      ∑ x ∈ A, (1/2:ℚ)^(L.length - cost x) ≤ 1) →
    ∃ (z : Fin 14 → Fin 2) (i j : Fin 14),
      run L (fun k => (z k).val) ≠ run L ((fun k => (z k).val) ∘ Equiv.swap i j)

def H4 : Prop :=
  let F := fun m : ℕ => if m = 9 then 21 else if m = 10 then 25 else
    if m = 11 then 35 else if m = 12 then 39 else if m = 13 then 45 else 51
  ∀ T : List (Fin 15 × Fin 15), T.length = 54 → (∀ c ∈ T, c.1 < c.2) →
    (∀ P Q R : List (Fin 15 × Fin 15), T = P ++ Q → R.length = P.length →
      (∀ c ∈ R, c.1 < c.2) →
      R.map (fun c : Fin 15 × Fin 15 => c.1.val * 15 + c.2.val) <
        P.map (fun c : Fin 15 × Fin 15 => c.1.val * 15 + c.2.val) →
      ∀ e : Equiv.Perm (Fin 15), ∃ x : Fin 15 → ℕ, (∀ i, x i ≤ 1) ∧
        ∀ f : Equiv.Perm (Fin 15), run ((0,1)::R) x ≠ run ((0,1)::P) (x ∘ f) ∘ e) →
    let L := (0,1)::T
    (∀ b : ℕ, b ≤ 1 → ∀ m : ℕ, 9 ≤ m → m < 15 →
      ∀ P Q : List (Fin 15 × Fin 15), L = P ++ Q →
      ∀ A : Finset (Fin 15 → ℕ), (∀ x ∈ A, ∀ i, x i ≤ 1) →
      (∀ x ∈ A, (Finset.univ.filter fun i => x i ≠ b).card = m) →
      (∀ x ∈ A, ∀ y ∈ A, ∃ e : Equiv.Perm (Fin 15), y = x ∘ e) →
      Set.InjOn (run P) ↑A →
      let cost := fun x : Fin 15 → ℕ => (P.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m
      (∀ x ∈ A, cost x ≤ L.length) ∧
      ∑ x ∈ A, (1/2:ℚ)^(L.length - cost x) ≤ 1) →
    ∃ (z : Fin 15 → Fin 2) (i j : Fin 15),
      run L (fun k => (z k).val) ≠ run L ((fun k => (z k).val) ∘ Equiv.swap i j)

-- A sorting network has a common output on binary words of the same weight.

lemma gatePerm {n : ℕ} (c : Fin n × Fin n) (v : Fin n → ℕ) :
    comparator c v = if v c.1 ≤ v c.2 then v else v ∘ Equiv.swap c.1 c.2 := by
  split
  next h =>
    funext i
    simp only [comparator,min_eq_left h,max_eq_right h]
    split_ifs <;> subst_vars <;> rfl
  next h =>
    funext i
    simp only [comparator, Function.comp_apply, Equiv.swap_apply_def,
      min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    split_ifs <;> rfl

lemma runBits {n : ℕ} (L : List (Fin n × Fin n)) {v : Fin n → ℕ}
    (hv : ∀ i, v i ≤ 1) : ∀ i, run L v i ≤ 1 := by
  induction L generalizing v with
  | nil => exact hv
  | cons c L ih =>
    apply ih (v := comparator c v)
    rw [gatePerm]
    split <;> intro i <;> apply hv

lemma runSum {n : ℕ} (L : List (Fin n × Fin n)) (v : Fin n → ℕ) :
    ∑ i, run L v i = ∑ i, v i := by
  induction L generalizing v with
  | nil => rfl
  | cons c L ih =>
    change ∑ i, run L (comparator c v) i = _
    rw [ih, gatePerm]
    split
    · rfl
    · exact Equiv.sum_comp _ v

lemma uniform {n : ℕ} (L : List (Fin n × Fin n)) (hL : IsSortingNetwork L)
    (v w : Fin n → ℕ) (hv : ∀ i, v i ≤ 1) (hw : ∀ i, w i ≤ 1)
    (h : ∑ i, v i = ∑ i, w i) : run L v = run L w := by
  have ht : ∑ i, run L v i = ∑ i, run L w i := by rw [runSum, runSum, h]
  have aux (a b : Fin n → ℕ) (ha : Monotone a) (hb : Monotone b)
      (ha' : ∀ i, a i ≤ 1) (hb' : ∀ i, b i ≤ 1)
      (he : ∑ i, a i = ∑ i, b i) (j : Fin n) : a j ≤ b j := by
    by_contra! hlt
    have ge (i : Fin n) (_ : i ∈ Finset.univ) : b i ≤ a i := by
      rcases le_total i j with hij|hji
      · have := hb hij
        specialize ha' j
        omega
      · have := ha hji
        specialize hb' i
        omega
    exact (ne_of_lt (Finset.sum_lt_sum ge ⟨j, Finset.mem_univ _, hlt⟩)) he.symm
  funext i
  exact le_antisymm (aux _ _ (hL.2 v) (hL.2 w) (runBits L hv) (runBits L hw) ht i)
    (aux _ _ (hL.2 w) (hL.2 v) (runBits L hw) (runBits L hv) ht.symm i)

-- Existence for the infimum. Append an inverted comparison to decrease
-- the sum of the energies of the outputs over all binary inputs. Thresholds
-- transport the resulting sorter to arbitrary natural inputs.

lemma improve {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1)
    {i j : Fin n} (hij : i < j) :
    let E := fun v : Fin n → ℕ => ∑ r, (n-r.val) * v r
    E (comparator (i,j) x) ≤ E x ∧ (x j < x i → E (comparator (i,j) x) < E x) := by
  intro E
  by_cases h : x i ≤ x j
  · rw [gatePerm, if_pos h]
    exact ⟨le_rfl, fun ht => absurd ht (not_lt.mpr h)⟩
  have hi : x i = 1 := by have := hx i; omega
  have hj : x j = 0 := by have := hx i; omega
  have aux : E (comparator (i,j) x) + (n-i.val) = E x + (n-j.val) := by
    have ht (a : Fin n) : (n-a.val) = ∑ t : Fin n, if t = a then n-t.val else 0 := by simp
    unfold E
    rw [ht i, ht j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases ri : r = i
    · subst r
      simp [comparator,hij.ne,hi,hj]
    by_cases rj : r = j
    · subst r
      simp [comparator,hij.ne',hi,hj]
    simp [comparator,ri,rj]
  have : E (comparator (i,j) x) < E x := by omega
  exact ⟨this.le, fun _ => this⟩

lemma cut_run {n : ℕ} (L : List (Fin n × Fin n)) (f : ℕ → ℕ) (hf : Monotone f)
    (v : Fin n → ℕ) : f ∘ run L v = run L (f ∘ v) := by
  induction L generalizing v with
  | nil => rfl
  | cons c L ih =>
    change f ∘ run L (comparator c v) = run L (comparator c (f ∘ v))
    rw [ih]
    congr 1
    funext k
    simp only [Function.comp_apply,comparator]
    split_ifs <;> simp [hf.map_min,hf.map_max]

lemma attain (n : ℕ) : ∃ L : List (Fin n × Fin n), IsSortingNetwork L := by
  let A := Fin n → Fin 2
  let u := fun (v : A) (i : Fin n) => (v i).val
  let E := fun x : Fin n → ℕ => ∑ r, (n-r.val) * x r
  let cost := fun L : List (Fin n × Fin n) => ∑ v : A, E (run L (u v))
  let s := {z : ℕ | ∃ L : List (Fin n × Fin n), (∀ c ∈ L, c.1 < c.2) ∧ cost L = z}
  have hne : s.Nonempty := ⟨cost [], [], by simp, rfl⟩
  obtain ⟨L,hL,hc⟩ := Nat.sInf_mem hne
  have hsort (v : A) : Monotone (run L (u v)) := by
    intro i j hij
    by_contra! hji
    have hlt : i < j := lt_of_le_of_ne hij (by rintro rfl; exact (lt_irrefl _ hji))
    have hl : cost (L ++ [(i,j)]) ∈ s := by
      refine ⟨_, ?_, rfl⟩
      intro c hc'
      rcases List.mem_append.mp hc' with h|h
      · exact hL c h
      · have := List.mem_singleton.mp h
        subst c
        exact hlt
    have aux (w : A) :
        E (run (L ++ [(i,j)]) (u w)) ≤ E (run L (u w)) ∧
        (run L (u w) j < run L (u w) i →
          E (run (L ++ [(i,j)]) (u w)) < E (run L (u w))) := by
      have hb (a) : u w a ≤ 1 := Nat.le_of_lt_succ (w a).isLt
      simpa only [E, run, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        improve _ (runBits L hb) hlt
    have ht : cost (L ++ [(i,j)]) < cost L :=
      Finset.sum_lt_sum (fun w _ => (aux w).1) ⟨v,Finset.mem_univ _,(aux v).2 hji⟩
    exact (not_lt_of_ge (Nat.sInf_le hl)) (hc ▸ ht)
  refine ⟨L,hL,?_⟩
  intro v i j hij
  by_contra! h
  let f := fun a : ℕ => if run L v j < a then (1:ℕ) else 0
  have hm : Monotone f := by intro a b hab; unfold f; split_ifs <;> omega
  let x : A := fun k => ⟨f (v k),by unfold f; split <;> decide⟩
  have hs : run L (u x) i ≤ run L (u x) j := hsort x hij
  change run L (f ∘ v) i ≤ run L (f ∘ v) j at hs
  rw [← cut_run L f hm] at hs
  simp [f,h] at hs

-- Delete any set of extreme bits. A charged gate only changes which
-- wires carry the constants. Remaining gates act on the free inputs.
-- This extends the single-wire argument of Van Voorhis. See also
-- oeis-a003075.R1.H2.R1.H4.R1.H1 for a fixed-width single deletion.

lemma bit_gate {n : ℕ} (c : Fin n × Fin n) {x : Fin n → ℕ}
    (hx : ∀ i, x i ≤ 1) : ∀ i, comparator c x i ≤ 1 := by
  rw [gatePerm]
  split <;> intro i <;> apply hx

lemma forced_perm {n : ℕ} (c : Fin n × Fin n) (b : ℕ) (x : Fin n → ℕ)
    (hx : ∀ i, x i ≤ 1) (ht : x c.1 = b ∨ x c.2 = b) :
    ∃ σ : Equiv.Perm (Fin n), comparator c x = x ∘ σ ∧
      ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → (∀ i, x i = b → z i = b) →
        comparator c z = z ∘ σ := by
  have h := hx c.1
  have k := hx c.2
  by_cases he : x c.1 ≤ x c.2
  · refine ⟨Equiv.refl _, ?_, ?_⟩
    · rw [gatePerm, if_pos he]; rfl
    intro z hz hf
    have h₁ := hz c.1
    have h₂ := hz c.2
    have h₃ := hf c.1
    have h₄ := hf c.2
    rw [gatePerm, if_pos (by omega : z c.1 ≤ z c.2)]
    rfl
  · refine ⟨Equiv.swap c.1 c.2, ?_, ?_⟩
    · rw [gatePerm, if_neg he]
    intro z hz hf
    have h₁ := hz c.1
    have h₂ := hz c.2
    have h₃ := hf c.1
    have h₄ := hf c.2
    have hz' : z c.2 ≤ z c.1 := by omega
    funext i
    simp only [comparator, Function.comp_apply, Equiv.swap_apply_def,
      min_eq_right hz', max_eq_left hz']
    split_ifs <;> rfl

lemma free_gate {m n : ℕ} (b : ℕ) (hb : b ≤ 1)
    (e : Fin m → Fin n) (he : Function.Injective e)
    (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1)
    (hr : ∀ i, x i ≠ b ↔ ∃ r, e r = i)
    (c : Fin n × Fin n) (ht : ¬(x c.1 = b ∨ x c.2 = b)) :
    ∃ d : Fin m × Fin m, comparator c x = x ∧
      ∀ z : Fin n → ℕ, (∀ i, x i = b → z i = b) →
        (∀ i, x i = b → comparator c z i = b) ∧
        comparator c z ∘ e = comparator d (z ∘ e) := by
  obtain ⟨a,ha⟩ := (hr c.1).mp (by tauto)
  obtain ⟨f,hf⟩ := (hr c.2).mp (by tauto)
  refine ⟨(a,f), ?_, ?_⟩
  · have := hx c.1
    have := hx c.2
    rw [gatePerm, if_pos (by omega : x c.1 ≤ x c.2)]
  · intro z hz
    constructor
    · intro i hi
      have h₁ : i ≠ c.1 := fun heq => ht (.inl (heq ▸ hi))
      have h₂ : i ≠ c.2 := fun heq => ht (.inr (heq ▸ hi))
      simp [comparator,h₁,h₂,hz i hi]
    · funext i
      simp only [Function.comp_apply,comparator,← ha,← hf,he.eq_iff]

lemma project_trace {m n : ℕ} (b : ℕ) (hb : b ≤ 1)
    (L : List (Fin n × Fin n)) (e : Fin m → Fin n) (he : Function.Injective e)
    (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1)
    (hr : ∀ i, x i ≠ b ↔ ∃ r, e r = i) (q : ℕ) :
    ∃ (S : List (Fin m × Fin m)) (f : Fin m → Fin n),
      S.length + (L.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,q)).2 = L.length + q ∧
      ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → (∀ i, x i = b → z i = b) →
        run L z ∘ f = run S (z ∘ e) := by
  induction L generalizing e x q with
  | nil => exact ⟨[],e,rfl,fun _ _ _ => rfl⟩
  | cons c L ih =>
    rw [List.foldl_cons, List.length_cons]
    by_cases ht : x c.1 = b ∨ x c.2 = b
    · obtain ⟨σ,hs,hz⟩ := forced_perm c b x hx ht
      have hr' (i : Fin n) : (x ∘ σ) i ≠ b ↔ ∃ r, (σ.symm ∘ e) r = i := by
        simp only [Function.comp_apply, Equiv.symm_apply_eq, hr]
      obtain ⟨S,f,len,run'⟩ := ih (σ.symm ∘ e) (σ.symm.injective.comp he) (x ∘ σ)
        (fun i => hx _) hr' (q+1)
      refine ⟨S,f,?_,?_⟩
      · simp only [hs,if_pos ht]
        rw [len]
        omega
      · intro z hv ha
        have h := run' (z ∘ σ) (fun i => hv _) (fun i h => ha (σ i) h)
        have hz' : (z ∘ σ) ∘ (σ.symm ∘ e) = z ∘ e := by ext; simp
        rw [hz'] at h
        change run L (comparator c z) ∘ f = _
        rw [hz z hv ha]
        exact h
    · obtain ⟨d,hs,hz⟩ := free_gate b hb e he x hx hr c ht
      obtain ⟨S,f,len,run'⟩ := ih e he x hx hr q
      refine ⟨d::S,f,?_,?_⟩
      · simp only [hs,if_neg ht,List.length_cons]
        omega
      · intro z hv ha
        obtain ⟨hv',hp⟩ := hz z ha
        change run L (comparator c z) ∘ f = run S (comparator d (z ∘ e))
        rw [run' _ (bit_gate c hv) hv',hp]

lemma restrict_test {n m : ℕ} (L : List (Fin n × Fin n))
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j))
    (b : ℕ) (hb : b ≤ 1) (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1)
    (hm : (Finset.univ.filter fun i => x i ≠ b).card = m) :
    ∃ S : List (Fin m × Fin m),
      S.length + (L.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 = L.length ∧
      (∀ z : Fin m → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin m,
      run S z = run S (z ∘ Equiv.swap i j)) := by
  subst m
  let T := Finset.univ.filter fun i => x i ≠ b
  let e := fun i : Fin T.card => (T.equivFin.symm i).val
  have he : Function.Injective e := by
    intro i j hij
    exact T.equivFin.symm.injective (Subtype.ext hij)
  have hr (i) : x i ≠ b ↔ ∃ r, e r = i := by
    constructor
    · intro hi
      let y : T := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      exact ⟨T.equivFin y, by simp [e,y]⟩
    · rintro ⟨r,rfl⟩
      exact (Finset.mem_filter.mp (T.equivFin.symm r).property).2
  obtain ⟨S,f,hl,hh⟩ := project_trace b hb L e he x hx hr 0
  refine ⟨S,hl,?_⟩
  intro z hz i j
  let w := Function.extend e z (fun _ => b)
  have hw (k) : w (e k) = z k := he.extend_apply z _ k
  have hb' (k) (hk : x k = b) : w k = b :=
    Function.extend_apply' z (fun _ => b) k (fun hf => (hr k).mpr hf hk)
  have hw' (k) : w k ≤ 1 := by
    by_cases ht : x k = b
    · rw [hb' _ ht]; exact hb
    obtain ⟨r,rfl⟩ := (hr _).mp ht
    rw [hw]; exact hz _
  let τ := Equiv.swap (e i) (e j)
  have hdead (k) (hk : x k = b) : (w ∘ τ) k = b := by
    have hn (r) : k ≠ e r := fun hh => (hr k).mpr ⟨r,hh.symm⟩ hk
    simp only [Function.comp_apply,τ,Equiv.swap_apply_of_ne_of_ne (hn i) (hn j),hb' k hk]
  have hsw : (w ∘ τ) ∘ e = z ∘ Equiv.swap i j := by
    funext r
    simp only [Function.comp_apply,τ, Equiv.swap_apply_def,he.eq_iff]
    split_ifs <;> apply hw
  have hp := hh w hw' hb'
  rw [show w ∘ e = z from funext hw, h w hw' (e i) (e j)] at hp
  have hp' := hh (w ∘ τ) (fun k => hw' _) hdead
  rw [hsw] at hp'
  exact hp.symm.trans hp'

lemma perm_constant {n : ℕ} (L : List (Fin n × Fin n))
    (hu : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j))
    (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1) (e : Equiv.Perm (Fin n)) :
    run L x = run L (x ∘ e) := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap f i j _ ih =>
    exact ih.trans (hu (x ∘ f) (fun k => hx (f k)) i j)

lemma trace_pair {n : ℕ} (b : ℕ) (L : List (Fin n × Fin n)) (x : Fin n → ℕ) (q : ℕ) :
    let step := fun (t : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) =>
      (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2)
    L.foldl step (x,q) = (run L x, (L.foldl step (x,0)).2 + q) := by
  intro step
  induction L generalizing x q with
  | nil => simp [run]
  | cons c L ih =>
    rw [List.foldl_cons, List.foldl_cons]
    change _ = (run L (comparator c x), _)
    unfold step at *
    dsimp only
    split
    · rw [ih _ (q+1), ih _ (0+1)]
      simp [Nat.add_assoc, Nat.add_comm]
    · exact ih _ q

lemma fiber_pair {n : ℕ} (c : Fin n × Fin n) (x y : Fin n → ℕ)
    (h : comparator c x = y) : x = y ∨ x = y ∘ Equiv.swap c.1 c.2 := by
  rw [gatePerm] at h
  split at h
  · exact Or.inl h
  · right
    subst y
    funext i
    simp

-- A binary comparator has at most two inputs above a given output.
-- If two are possible, both pay one unit, halving each contribution.

lemma fiber_weight {n : ℕ} (c : Fin n × Fin n) (b : ℕ) (hb : b ≤ 1)
    (A : Finset (Fin n → ℕ)) (ha : ∀ x ∈ A, ∀ i, x i ≤ 1)
    (y : Fin n → ℕ) (L : List (Fin n × Fin n)) :
    let step := fun (t : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) =>
      (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2)
    ∑ x ∈ A with comparator c x = y, (1/2:ℚ)^(((c::L).foldl step (x,0)).2) ≤
      (1/2:ℚ)^((L.foldl step (y,0)).2) := by
  intro step
  let B := A.filter fun x => comparator c x = y
  let u := (1/2:ℚ)^((L.foldl step (y,0)).2)
  have hu : 0 ≤ u := by unfold u; positivity
  have val : ∀ x ∈ B, (1/2:ℚ)^(((c::L).foldl step (x,0)).2) =
      if x c.1 = b ∨ x c.2 = b then u * (1/2) else u := by
    intro x hx
    have hxy := (Finset.mem_filter.mp hx).2
    rw [List.foldl_cons]
    change (1/2:ℚ)^((L.foldl step (comparator c x,
      if x c.1 = b ∨ x c.2 = b then 0+1 else 0)).2) = _
    rw [hxy]
    split
    · have ht := trace_pair b L y (0+1)
      change L.foldl step (y,0+1) = _ at ht
      rw [ht]
      exact pow_succ _ _
    · rfl
  by_cases hy : y c.1 = y c.2
  · have he : y ∘ Equiv.swap c.1 c.2 = y := by
      funext i
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all only
    have sub : B ⊆ {y} := by
      intro x hx
      rcases fiber_pair c x y (Finset.mem_filter.mp hx).2 with h | h
      · exact Finset.mem_singleton.mpr h
      · exact Finset.mem_singleton.mpr (h.trans he)
    have hc : B.card ≤ 1 := (Finset.card_le_card sub).trans (by simp)
    have hc' : (B.card:ℚ) ≤ 1 := by exact_mod_cast hc
    refine (Finset.sum_le_card_nsmul B _ u ?_).trans ?_
    · intro x hx
      rw [val x hx]
      split <;> linarith
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left hu hc'
  · have sub : B ⊆ {y, y ∘ Equiv.swap c.1 c.2} := by
      intro x hx
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        fiber_pair c x y (Finset.mem_filter.mp hx).2
    have hc : B.card ≤ 2 := (Finset.card_le_card sub).trans Finset.card_le_two
    have hc' : (B.card:ℚ) ≤ 2 := by exact_mod_cast hc
    refine (Finset.sum_le_card_nsmul B _ (u * (1/2)) ?_).trans ?_
    · intro x hx
      have hx' := ha x (Finset.mem_filter.mp hx).1
      have hne : x c.1 ≠ x c.2 := by
        intro h
        apply hy
        rw [← (Finset.mem_filter.mp hx).2,gatePerm,if_pos h.le]
        exact h
      have hhit : x c.1 = b ∨ x c.2 = b := by
        have := hx' c.1
        have := hx' c.2
        omega
      rw [val x hx, if_pos hhit]
    · rw [nsmul_eq_mul]
      change _ ≤ u
      nlinarith

-- A Kraft inequality for any collection of binary inputs that coalesce.

lemma rank_tree {n : ℕ} (b : ℕ) (hb : b ≤ 1)
    (L : List (Fin n × Fin n)) (A : Finset (Fin n → ℕ))
    (ha : ∀ x ∈ A, ∀ i, x i ≤ 1)
    (he : ∀ x ∈ A, ∀ y ∈ A, run L x = run L y) :
    let step := fun (t : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) =>
      (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2)
    ∑ x ∈ A, (1/2:ℚ)^((L.foldl step (x,0)).2) ≤ 1 := by
  intro step
  induction L generalizing A with
  | nil =>
    have hc : A.card ≤ 1 := Finset.card_le_one.mpr he
    simpa using (show (A.card:ℚ) ≤ 1 by exact_mod_cast hc)
  | cons c L ih =>
    let B := A.image (comparator c)
    have ha' : ∀ y ∈ B, ∀ i, y i ≤ 1 := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact bit_gate c (ha x hx)
    have he' : ∀ x ∈ B, ∀ y ∈ B, run L x = run L y := by
      intro x hx y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact he z hz v hv
    have hm : ∀ x ∈ A, comparator c x ∈ B := fun _ hx => Finset.mem_image_of_mem _ hx
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    exact (Finset.sum_le_sum fun y _ => fiber_weight c b hb A ha y L).trans (ih B ha' he')

-- The words with one high bit give the logarithmic width increment.

lemma long_path {n r : ℕ} (hn : 2^r < n) (L : List (Fin n × Fin n))
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) :
    let hot := fun i j : Fin n => if j = i then (1:ℕ) else 0
    let step := fun (t : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) =>
      (comparator c t.1, if t.1 c.1 = 1 ∨ t.1 c.2 = 1 then t.2+1 else t.2)
    ∃ i : Fin n, r+1 ≤ (L.foldl step (hot i,0)).2 := by
  intro hot step
  have hb (i j) : hot i j ≤ 1 := by unfold hot; split <;> decide
  have inj : Function.Injective hot := by
    intro i j hij
    have ht : hot j i = 1 := by rw [← hij]; simp [hot]
    simpa [hot] using ht
  let A := Finset.univ.image hot
  have ha : ∀ x ∈ A, ∀ i, x i ≤ 1 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hb i
  have he : ∀ x ∈ A, ∀ y ∈ A, run L x = run L y := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have hswap : hot i ∘ Equiv.swap i j = hot j := by
      funext k
      simp only [Function.comp_apply,hot,Equiv.swap_apply_def]
      split_ifs <;> grind
    exact (h _ (hb i) i j).trans (congrArg (run L) hswap)
  by_contra! hh
  have hu := rank_tree 1 le_rfl L A ha he
  change (∑ x ∈ Finset.univ.image hot, (1/2:ℚ)^(L.foldl step (x,0)).2) ≤ 1 at hu
  rw [Finset.sum_image inj.injOn] at hu
  have low : (∑ _i : Fin n, (1/2:ℚ)^r) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum ?_) hu
    intro i _
    exact pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2)
      (by norm_num : (1/2:ℚ) ≤ 1) (Nat.le_of_lt_succ (hh i))
  have hc : (2:ℚ)^r < n := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at low
  have ht := (div_le_iff₀ (by positivity : (0:ℚ) < 2^r)).mp low
  linarith

lemma add_cost {n d r : ℕ} (hn : 2^r < n+1)
    (low : ∀ S : List (Fin n × Fin n), (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run S z = run S (z ∘ Equiv.swap i j)) → d ≤ S.length)
    (L : List (Fin (n+1) × Fin (n+1))) (h : ∀ z : Fin (n+1) → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin (n+1),
      run L z = run L (z ∘ Equiv.swap i j)) :
    d+(r+1) ≤ L.length := by
  let hot := fun i j : Fin (n+1) => if j = i then (1:ℕ) else 0
  obtain ⟨i,hi⟩ := long_path hn L h
  have hb (j) : hot i j ≤ 1 := by unfold hot; split <;> decide
  have hc : (Finset.univ.filter fun j => hot i j ≠ 1).card = n := by
    have hset : (Finset.univ.filter fun j => hot i j ≠ 1) = ({i} : Finset (Fin (n+1)))ᶜ := by
      ext j
      by_cases hj : j = i <;> simp [hot,hj]
    rw [hset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  obtain ⟨S,hs,hS⟩ := restrict_test L h 1 le_rfl _ hb hc
  rw [← hs]
  exact Nat.add_le_add (low S hS) hi

-- Normalize directions and the first gate by tracking wire permutations.

lemma pull_gate {n : ℕ} (c : Fin n × Fin n) (e : Equiv.Perm (Fin n))
    (v : Fin n → ℕ) :
    comparator (e.symm c.1,e.symm c.2) (v ∘ e) = comparator c v ∘ e := by
  funext k
  simp only [comparator,Function.comp_apply,Equiv.apply_symm_apply,
    ← Equiv.eq_symm_apply]

lemma flip_gate {n : ℕ} (a b : Fin n) (v : Fin n → ℕ) :
    comparator (b,a) v = comparator (a,b) v ∘ Equiv.swap a b := by
  funext k
  by_cases ha : k = a
  · subst k
    by_cases he : a = b
    · subst a; simp [comparator]
    · simp [comparator,he,Ne.symm he,max_comm]
  by_cases hb : k = b
  · subst k
    simp [comparator,min_comm]
  simp [comparator,ha,hb,Equiv.swap_apply_of_ne_of_ne]

lemma relabel_tail {n : ℕ} (L : List (Fin n × Fin n)) (e : Equiv.Perm (Fin n)) :
    ∃ (S : List (Fin n × Fin n)) (f : Equiv.Perm (Fin n)), S.length ≤ L.length ∧
      (∀ c ∈ S, c.1 < c.2) ∧ ∀ v, run S (v ∘ e) = run L v ∘ f := by
  induction L generalizing e with
  | nil => exact ⟨[],e,le_rfl,by simp,fun _ => rfl⟩
  | cons c L ih =>
    let a := e.symm c.1
    let b := e.symm c.2
    have he (v : Fin n → ℕ) : comparator (a,b) (v ∘ e) = comparator c v ∘ e :=
      pull_gate c e v
    rcases lt_trichotomy a b with h|h|h
    · obtain ⟨S,f,hl,ho,hr⟩ := ih e
      refine ⟨(a,b)::S,f,by simpa using hl,?_,?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|h'
        · exact h
        · exact ho _ h'
      · intro v
        change run S (comparator (a,b) (v ∘ e)) = run L (comparator c v) ∘ f
        rw [he,hr]
    · obtain ⟨S,f,hl,ho,hr⟩ := ih e
      refine ⟨S,f,by simp; omega,ho,?_⟩
      intro v
      change run S (v ∘ e) = run L (comparator c v) ∘ f
      rw [← hr, ← he,h,gatePerm,if_pos le_rfl]
    · let g := (Equiv.swap a b).trans e
      obtain ⟨S,f,hl,ho,hr⟩ := ih g
      refine ⟨(b,a)::S,f,by simpa using hl,?_,?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|h'
        · exact h
        · exact ho _ h'
      · intro v
        change run S (comparator (b,a) (v ∘ e)) = run L (comparator c v) ∘ f
        rw [← hr,flip_gate,he]
        rfl

lemma change_test {n : ℕ} (L S : List (Fin n × Fin n))
    (e f : Equiv.Perm (Fin n)) (hr : ∀ v, run S (v ∘ e) = run L v ∘ f)
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) :
    ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run S z = run S (z ∘ Equiv.swap i j) := by
  intro z hz i j
  let x := z ∘ e.symm
  have he : x ∘ e = z := by ext; simp [x]
  have hs : (x ∘ Equiv.swap (e i) (e j)) ∘ e = z ∘ Equiv.swap i j := by
    funext k
    simp only [Function.comp_apply,Equiv.swap_apply_def,e.injective.eq_iff]
    split_ifs <;> simp [x]
  calc
    run S z = run L x ∘ f := by rw [← hr, he]
    _ = run L (x ∘ Equiv.swap (e i) (e j)) ∘ f := by rw [h x (fun _ => hz _) (e i) (e j)]
    _ = _ := by rw [← hr, hs]

lemma move_first {n : ℕ} (a b i j : Fin n) (hab : a < b) (hij : i < j) :
    ∃ e : Equiv.Perm (Fin n), e a = i ∧ e b = j := by
  let σ := Equiv.swap a i
  have ha : σ a = i := Equiv.swap_apply_left ..
  have hne : i ≠ σ b := fun h => hab.ne (σ.injective (ha.trans h))
  refine ⟨σ.trans (Equiv.swap (σ b) j),?_,?_⟩
  · rw [Equiv.trans_apply, ha, Equiv.swap_apply_of_ne_of_ne hne hij.ne]
  · exact Equiv.swap_apply_left ..

lemma pad {n : ℕ} (L : List (Fin n × Fin n)) (k : ℕ) (a b : Fin n)
    (hab : a < b) (hk : L.length ≤ k) (ho : ∀ c ∈ L, c.1 < c.2)
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) :
    ∃ R : List (Fin n × Fin n), (L++R).length = k ∧
      (∀ c ∈ L++R, c.1 < c.2) ∧
      (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run (L++R) z = run (L++R) (z ∘ Equiv.swap i j)) := by
  refine ⟨List.replicate (k-L.length) (a,b),?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with h'|h'
    · exact ho _ h'
    · have he := (List.mem_replicate.mp h').2
      subst c
      exact hab
  · intro z hz i j
    have he := h z hz i j
    unfold run at *
    rw [List.foldl_append, List.foldl_append, he]

lemma canonical {n : ℕ} (a b : Fin n) (hab : a < b) (k : ℕ)
    (L : List (Fin n × Fin n)) (hl : L.length ≤ k+1)
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) :
    ∃ T : List (Fin n × Fin n), T.length = k ∧ (∀ c ∈ T, c.1 < c.2) ∧
      (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run ((a,b)::T) z = run ((a,b)::T) (z ∘ Equiv.swap i j)) := by
  obtain ⟨S,f,hs,ho,he⟩ := relabel_tail L (Equiv.refl _)
  have hS := change_test L S _ f he h
  obtain ⟨R,hr,hr',ht⟩ := pad S (k+1) a b hab (hs.trans hl) ho hS
  generalize hsr : S++R = U at hr hr' ht
  cases U with
  | nil => simp at hr
  | cons c V =>
    have hv : V.length = k := by simpa using hr
    obtain ⟨e,h₁,h₂⟩ := move_first a b c.1 c.2 hab (hr' c (by simp))
    obtain ⟨W,g,hw,hW,hh⟩ := relabel_tail V e
    have hh' (v : Fin n → ℕ) :
        run ((a,b)::W) (v ∘ e) = run (c::V) v ∘ g := by
      have hx := pull_gate c e v
      rw [show e.symm c.1 = a by rw [← h₁, e.symm_apply_apply],
        show e.symm c.2 = b by rw [← h₂, e.symm_apply_apply]] at hx
      change run W (comparator (a,b) (v ∘ e)) = run V (comparator c v) ∘ g
      rw [hx,hh]
    have hinit := change_test _ _ _ _ hh' ht
    have hk : ((a,b)::W).length ≤ k+1 := by simp; omega
    have hstd : ∀ d ∈ ((a,b)::W), d.1 < d.2 := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact hab
      · exact hW _ hd
    obtain ⟨Q,hq,hq',hQ⟩ := pad ((a,b)::W) (k+1) a b hab hk hstd hinit
    refine ⟨W++Q,?_,?_,hQ⟩
    · simpa using hq
    · exact fun d hd => hq' d (List.mem_cons_of_mem _ hd)

-- Count a distinct prefix output once, with any chosen representative.
-- Its suffix charge is bounded by the total budget minus the charge already
-- paid and the size of the network left after deleting the extreme bits.

lemma prefix_bound {n : ℕ} (F : ℕ → ℕ) (L : List (Fin n × Fin n))
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j))
    (cuts : ∀ b : ℕ, b ≤ 1 → ∀ x : Fin n → ℕ, (∀ i, x i ≤ 1) →
      ∀ m : ℕ, 9 ≤ m → m < n → (Finset.univ.filter fun i => x i ≠ b).card = m →
      (L.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m ≤ L.length) :
    ∀ b : ℕ, b ≤ 1 → ∀ m : ℕ, 9 ≤ m → m < n →
      ∀ P Q : List (Fin n × Fin n), L = P ++ Q →
      ∀ A : Finset (Fin n → ℕ), (∀ x ∈ A, ∀ i, x i ≤ 1) →
      (∀ x ∈ A, (Finset.univ.filter fun i => x i ≠ b).card = m) →
      (∀ x ∈ A, ∀ y ∈ A, ∃ e : Equiv.Perm (Fin n), y = x ∘ e) →
      Set.InjOn (run P) ↑A →
      let cost := fun x : Fin n → ℕ => (P.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m
      (∀ x ∈ A, cost x ≤ L.length) ∧
      ∑ x ∈ A, (1/2:ℚ)^(L.length - cost x) ≤ 1 := by
  intro b hb m hl hu P Q hL A ha hm hp hi cost
  let step := fun (t : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) =>
      (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2)
  let D := fun x : Fin n → ℕ => (Q.foldl step (run P x,0)).2
  have allcost : ∀ x ∈ A, D x + cost x ≤ L.length := by
    intro x hx
    have ht := cuts b hb x (ha x hx) m hl hu (hm x hx)
    change (L.foldl step (x,0)).2 + F m ≤ L.length at ht
    have p := trace_pair b P x 0
    have q := trace_pair b Q (run P x) ((P.foldl step (x,0)).2 + 0)
    change P.foldl step (x,0) = (run P x, (P.foldl step (x,0)).2 + 0) at p
    change Q.foldl step (run P x, (P.foldl step (x,0)).2 + 0) =
      (run Q (run P x), D x + ((P.foldl step (x,0)).2 + 0)) at q
    rw [hL, List.foldl_append, p, q, hL.symm] at ht
    change D x + ((P.foldl step (x,0)).2 + F m) ≤ L.length
    simpa only [Nat.add_zero, Nat.add_assoc] using ht
  refine ⟨fun x hx => (Nat.le_add_left _ _).trans (allcost x hx), ?_⟩
  have hbits : ∀ y ∈ A.image (run P), ∀ i, y i ≤ 1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact runBits P (ha x hx)
  have he : ∀ u ∈ A.image (run P), ∀ v ∈ A.image (run P), run Q u = run Q v := by
    intro u hu' v hv'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv'
    obtain ⟨e,rfl⟩ := hp x hx y hy
    have e' := perm_constant L h x (ha x hx) e
    rw [hL] at e'
    simpa only [run, List.foldl_append] using e'
  have hr := rank_tree b hb Q (A.image (run P)) hbits he
  change ∑ y ∈ A.image (run P), (1/2:ℚ)^((Q.foldl step (y,0)).2) ≤ 1 at hr
  rw [Finset.sum_image hi] at hr
  apply le_trans _ hr
  apply Finset.sum_le_sum
  intro x hx
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show D x ≤ L.length - cost x from Nat.le_sub_of_add_le (allcost x hx))

-- Prefix subsumption, as in generate-and-prune searches for sorting
-- networks. Use the least list of gate codes, so an earlier covering
-- prefix suffices to prune a candidate without a search of its suffix.

lemma lex_extend (A B C D : List ℕ) (hl : A.length = B.length) (h : A < B) :
    A ++ C < B ++ D := by
  induction A generalizing B with
  | nil =>
    have : B = [] := List.length_eq_zero_iff.mp hl.symm
    subst B
    exact False.elim (lt_irrefl _ h)
  | cons a A ih =>
    cases B with
    | nil => simp at hl
    | cons b B =>
      rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with hab | ⟨e,h'⟩
      · exact Or.inl hab
      · exact Or.inr ⟨e, ih B (by simpa using hl) h'⟩

lemma replace_prefix {n : ℕ} (a b₀ : Fin n) (hab : a < b₀)
    (P Q R : List (Fin n × Fin n)) (hr : ∀ c ∈ R, c.1 < c.2)
    (e : Equiv.Perm (Fin n))
    (he : ∀ x : Fin n → ℕ, (∀ i, x i ≤ 1) →
      ∃ f : Equiv.Perm (Fin n), run ((a,b₀)::R) x = run ((a,b₀)::P) (x ∘ f) ∘ e)
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run ((a,b₀)::(P++Q)) z = run ((a,b₀)::(P++Q)) (z ∘ Equiv.swap i j)) :
    ∃ V : List (Fin n × Fin n), V.length = Q.length ∧ (∀ c ∈ V, c.1 < c.2) ∧
      (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run ((a,b₀)::(R++V)) z = run ((a,b₀)::(R++V)) (z ∘ Equiv.swap i j)) := by
  obtain ⟨S,g,hs,ho,hg⟩ := relabel_tail Q e
  have fixed (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1) :
      run ((a,b₀)::(R++S)) x = run ((a,b₀)::(P++Q)) x ∘ g := by
    obtain ⟨f,hf⟩ := he x hx
    rw [perm_constant _ h x hx f]
    change run (((a,b₀)::R)++S) x = run (((a,b₀)::P)++Q) (x ∘ f) ∘ g
    simp only [run, List.foldl_append]
    change run S (run ((a,b₀)::R) x) = run Q (run ((a,b₀)::P) (x ∘ f)) ∘ g
    rw [hf,hg]
  have hS : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run ((a,b₀)::(R++S)) z = run ((a,b₀)::(R++S)) (z ∘ Equiv.swap i j) := by
    intro z hz i j
    rw [fixed z hz, fixed (z ∘ Equiv.swap i j) (fun k => hz (Equiv.swap i j k)), h z hz i j]
  have ord : ∀ c ∈ ((a,b₀)::(R++S)), c.1 < c.2 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    rcases List.mem_append.mp hc with h₁|h₂
    · exact hr _ h₁
    · exact ho _ h₂
  obtain ⟨V,hv,hv',hv''⟩ := pad _ (R.length+Q.length+1) a b₀ hab (by simp; omega) ord hS
  refine ⟨S++V,?_,?_,?_⟩
  · simp only [List.length_append, List.length_cons] at hv ⊢
    omega
  · intro c hc
    apply hv'
    rw [List.cons_append, List.append_assoc]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  · rw [List.cons_append, List.append_assoc] at hv''
    exact hv''

lemma least_prefixes {n : ℕ} (a b₀ : Fin n) (hab : a < b₀) (k : ℕ)
    (L : List (Fin n × Fin n)) (hl : L.length ≤ k+1)
    (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) :
    ∃ T : List (Fin n × Fin n), T.length = k ∧ (∀ c ∈ T, c.1 < c.2) ∧
      (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run ((a,b₀)::T) z = run ((a,b₀)::T) (z ∘ Equiv.swap i j)) ∧
      (∀ P Q R : List (Fin n × Fin n), T = P ++ Q → R.length = P.length →
      (∀ c ∈ R, c.1 < c.2) →
      R.map (fun c : Fin n × Fin n => c.1.val * n + c.2.val) <
        P.map (fun c : Fin n × Fin n => c.1.val * n + c.2.val) →
      ∀ e : Equiv.Perm (Fin n), ∃ x : Fin n → ℕ, (∀ i, x i ≤ 1) ∧
        ∀ f : Equiv.Perm (Fin n), run ((a,b₀)::R) x ≠ run ((a,b₀)::P) (x ∘ f) ∘ e) := by
  classical
  let E := {T : List (Fin n × Fin n) | T.length = k ∧ (∀ c ∈ T, c.1 < c.2) ∧
      (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run ((a,b₀)::T) z = run ((a,b₀)::T) (z ∘ Equiv.swap i j))}
  have he : E.Finite := (List.finite_length_eq _ k).subset fun _ ht => ht.1
  have hn : he.toFinset.Nonempty := by
    obtain ⟨T,hT⟩ := canonical a b₀ hab k L hl h
    exact ⟨T,he.mem_toFinset.mpr hT⟩
  let code := fun c : Fin n × Fin n => c.1.val * n + c.2.val
  obtain ⟨T,ht,hmin⟩ := Finset.exists_min_image _ (fun (S : List (Fin n × Fin n)) => S.map code) hn
  obtain ⟨ht₁,ht₂,hT⟩ := he.mem_toFinset.mp ht
  refine ⟨T,ht₁,ht₂,hT,?_⟩
  intro P Q R hPQ hlen hR hlt e
  subst T
  by_contra! hdom
  obtain ⟨V,hv,hv',hv''⟩ := replace_prefix a b₀ hab P Q R hR e hdom hT
  have hmem : R++V ∈ E := by
    refine ⟨?_,?_,hv''⟩
    · simpa only [List.length_append,hlen,hv] using
        (show P.length+Q.length=k by simpa using ht₁)
    · intro c hc
      rcases List.mem_append.mp hc with hr|hs
      · exact hR _ hr
      · exact hv' _ hs
  have hm := hmin _ (he.mem_toFinset.mpr hmem)
  simp only [List.map_append] at hm
  exact (not_lt_of_ge hm) (lex_extend _ _ _ _ (by simpa using hlen) hlt)

-- The finite tests now give lower bounds even for networks with arbitrary
-- gate directions and no prescribed order of the output wires.

lemma reduce_width (n d : ℕ) (F : ℕ → ℕ)
    (a b₀ : Fin n) (hab : a < b₀) (hd : 2 ≤ d)
    (prev : ∀ m : ℕ, 9 ≤ m → m < n → ∀ L : List (Fin m × Fin m),
      (∀ z : Fin m → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin m,
      run L z = run L (z ∘ Equiv.swap i j)) → F m ≤ L.length)
    (test : ∀ T : List (Fin n × Fin n), T.length = d-2 → (∀ c ∈ T, c.1 < c.2) →
    (∀ P Q R : List (Fin n × Fin n), T = P ++ Q → R.length = P.length →
      (∀ c ∈ R, c.1 < c.2) →
      R.map (fun c : Fin n × Fin n => c.1.val * n + c.2.val) <
        P.map (fun c : Fin n × Fin n => c.1.val * n + c.2.val) →
      ∀ e : Equiv.Perm (Fin n), ∃ x : Fin n → ℕ, (∀ i, x i ≤ 1) ∧
        ∀ f : Equiv.Perm (Fin n), run ((a,b₀)::R) x ≠ run ((a,b₀)::P) (x ∘ f) ∘ e) →
    let L := (a,b₀)::T
    (∀ b : ℕ, b ≤ 1 → ∀ m : ℕ, 9 ≤ m → m < n →
      ∀ P Q : List (Fin n × Fin n), L = P ++ Q →
      ∀ A : Finset (Fin n → ℕ), (∀ x ∈ A, ∀ i, x i ≤ 1) →
      (∀ x ∈ A, (Finset.univ.filter fun i => x i ≠ b).card = m) →
      (∀ x ∈ A, ∀ y ∈ A, ∃ e : Equiv.Perm (Fin n), y = x ∘ e) →
      Set.InjOn (run P) ↑A →
      let cost := fun x : Fin n → ℕ => (P.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m
      (∀ x ∈ A, cost x ≤ L.length) ∧
      ∑ x ∈ A, (1/2:ℚ)^(L.length - cost x) ≤ 1) →
    ∃ (z : Fin n → Fin 2) (i j : Fin n),
      run L (fun k => (z k).val) ≠ run L ((fun k => (z k).val) ∘ Equiv.swap i j))
    (L : List (Fin n × Fin n)) (h : ∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) :
    d ≤ L.length := by
  by_contra! hs
  obtain ⟨T,ht,ho,hU,hdom⟩ := least_prefixes a b₀ hab (d-2) L (by omega) h
  let U := (a,b₀)::T
  have cuts : ∀ b : ℕ, b ≤ 1 → ∀ x : Fin n → ℕ, (∀ i, x i ≤ 1) →
      ∀ m : ℕ, 9 ≤ m → m < n → (Finset.univ.filter fun i => x i ≠ b).card = m →
      (U.foldl (fun t c =>
        (comparator c t.1, if t.1 c.1 = b ∨ t.1 c.2 = b then t.2+1 else t.2))
        (x,0)).2 + F m ≤ U.length := by
    intro b hb x hx m hl hu hm
    obtain ⟨S,hS,hc⟩ := restrict_test U hU b hb x hx hm
    rw [← hS, add_comm]
    exact Nat.add_le_add_right (prev m hl hu S hc) _
  obtain ⟨z,i,j,hz⟩ := test T ht ho hdom (prefix_bound F U hU cuts)
  exact hz (hU _ (fun k => Nat.le_of_lt_succ (z k).isLt) i j)

lemma size_lb (n d : ℕ)
    (low : ∀ L : List (Fin n × Fin n), (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) → d ≤ L.length) :
    d ≤ minSize n := by
  obtain ⟨S,hS⟩ := attain n
  have hne : {s | ∃ L : List (Fin n × Fin n), IsSortingNetwork L ∧ L.length = s}.Nonempty :=
    ⟨_,S,hS,rfl⟩
  obtain ⟨L,hL,hl⟩ := Nat.sInf_mem hne
  unfold minSize
  rw [← hl]
  apply low L
  intro z hz i j
  exact uniform L hL _ _ hz (fun a => hz _) ((Equiv.sum_comp (Equiv.swap i j) z).symm)

-- Only widths 11, 13, 14 and 15 need search certificates. Increments
-- give widths 12 and 16, as well as weaker base bounds up to width 10.
set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003075_R2.H1 := by
  intro h₁ h₂ h₃ h₄
  let F := fun m : ℕ => if m = 9 then 21 else if m = 10 then 25 else
    if m = 11 then 35 else if m = 12 then 39 else if m = 13 then 45 else 51
  let Good := fun n d : ℕ => ∀ L : List (Fin n × Fin n),
    (∀ z : Fin n → ℕ, (∀ i, z i ≤ 1) → ∀ i j : Fin n,
      run L z = run L (z ∘ Equiv.swap i j)) → d ≤ L.length
  have g1 : Good 1 0 := fun L _ => Nat.zero_le L.length
  have g2 : Good 2 1 := add_cost (n := 1) (r := 0) (d := 0) (by decide) g1
  have g3 : Good 3 3 := add_cost (n := 2) (r := 1) (d := 1) (by decide) g2
  have g4 : Good 4 5 := add_cost (n := 3) (r := 1) (d := 3) (by decide) g3
  have g5 : Good 5 8 := add_cost (n := 4) (r := 2) (d := 5) (by decide) g4
  have g6 : Good 6 11 := add_cost (n := 5) (r := 2) (d := 8) (by decide) g5
  have g7 : Good 7 14 := add_cost (n := 6) (r := 2) (d := 11) (by decide) g6
  have g8 : Good 8 17 := add_cost (n := 7) (r := 2) (d := 14) (by decide) g7
  have g9 : Good 9 21 := add_cost (n := 8) (r := 3) (d := 17) (by decide) g8
  have g10 : Good 10 25 := add_cost (n := 9) (r := 3) (d := 21) (by decide) g9
  have g11 : Good 11 35 := by
    refine reduce_width 11 35 F 0 1 (by decide) (by decide) ?_ h₁
    intro m hl hu
    interval_cases m
    · exact g9
    · exact g10
  have g12 : Good 12 39 := add_cost (n := 11) (r := 3) (d := 35) (by decide) g11
  have g13 : Good 13 45 := by
    refine reduce_width 13 45 F 0 1 (by decide) (by decide) ?_ h₂
    intro m hl hu
    interval_cases m
    · exact g9
    · exact g10
    · exact g11
    · exact g12
  have g14 : Good 14 51 := by
    refine reduce_width 14 51 F 0 1 (by decide) (by decide) ?_ h₃
    intro m hl hu
    interval_cases m
    · exact g9
    · exact g10
    · exact g11
    · exact g12
    · exact g13
  have g15 : Good 15 56 := by
    refine reduce_width 15 56 F 0 1 (by decide) (by decide) ?_ h₄
    intro m hl hu
    interval_cases m
    · exact g9
    · exact g10
    · exact g11
    · exact g12
    · exact g13
    · exact g14
  have g16 : Good 16 60 := add_cost (n := 15) (r := 3) (d := 56) (by decide) g15
  exact ⟨size_lb 13 45 g13, size_lb 14 51 g14, size_lb 15 56 g15, size_lb 16 60 g16⟩

end OMA.R_oeis_a003075_R2_H1_R1
