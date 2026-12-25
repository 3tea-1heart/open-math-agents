import FormalConjectures.OEIS.«229232»

-- Reduction OeisA229232.conjecture_3.R2 of Undirected circular permutations with adjacent products minus one all prime — conjecture 3
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Join `a` and `b` when `2ab + 1` is prime. H1 connects every `u > 1` to a smaller vertex, so the
graph on `1, …, n` is connected. H2 gives a longest path whose ends are joined. In a connected graph
such a path meets every vertex, since otherwise it could be cut open and lengthened, so it is the
required circular arrangement. Conversely the conjecture implies H2, and H1 for `u ≠ 4`
(for `u = 4` take `v = 2`).
-/

namespace OMA.R_OeisA229232_conjecture_3_R2

/-- Every `u > 1` has a smaller partner: some prime `≡ 1 (mod 2u)` lies below `2u²`. -/
def H1 : Prop :=
  ∀ u : ℕ, 1 < u → ∃ v : ℕ, 0 < v ∧ v < u ∧ (2 * u * v + 1).Prime

/-- For each `n > 0` other than `4`, among the lists of distinct elements of `{1, …, n}` whose neighbours `a, b`
have `2ab + 1` prime, some list of maximal length also has `2ab + 1` prime for its last and first
elements. The list is not required to contain all of `1, …, n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 4 → ∃ l : List ℕ,
    (l.Nodup ∧ (∀ x ∈ l, 0 < x ∧ x ≤ n) ∧ l.IsChain (fun a b => (2 * a * b + 1).Prime)) ∧
    (∀ a ∈ l.getLast?, ∀ b ∈ l.head?, (2 * a * b + 1).Prime) ∧
    ∀ m : List ℕ,
      (m.Nodup ∧ (∀ x ∈ m, 0 < x ∧ x ≤ n) ∧ m.IsChain (fun a b => (2 * a * b + 1).Prime)) →
      m.length ≤ l.length

/-- A closed list that misses a vertex adjacent to one of its members can be lengthened. -/
lemma extend {R : ℕ → ℕ → Prop} {l : List ℕ} (hn : l.Nodup) (hc : l.IsChain R)
    (hcl : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, R a b) {a b : ℕ} (ha : a ∈ l) (hb : b ∉ l)
    (hab : R b a) :
    ∃ m : List ℕ, m.Nodup ∧ (∀ x ∈ m, x = b ∨ x ∈ l) ∧ m.IsChain R ∧ m.length = l.length + 1 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have hp : (a :: t ++ s).Perm (s ++ a :: t) := List.perm_append_comm
  obtain ⟨hs, ht, _⟩ := List.isChain_append.mp hc
  refine ⟨b :: (a :: t ++ s), ?_, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun h => hb (hp.mem_iff.mp h), hp.nodup_iff.mpr hn⟩
  · intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (hp.mem_iff.mp h)
  · have hj : (a :: t ++ s).IsChain R := by
      refine List.isChain_append.mpr ⟨ht, hs, ?_⟩
      intro x hx y hy
      apply hcl x ?_ y ?_
      · rw [List.getLast?_append]
        simp only [Option.mem_def] at hx ⊢
        rw [hx]; rfl
      · rw [List.head?_append]
        simp only [Option.mem_def] at hy ⊢
        rw [hy]; rfl
    exact List.isChain_cons_cons.mpr ⟨hab, hj⟩
  · simp only [List.length_cons, List.length_append]; omega

theorem main : H1 → H2 → type_of% @OeisA229232.conjecture_3 := by
  intro h1 h2 n hn hne
  obtain ⟨l, ⟨hnd, hr, hc⟩, hcl, hmax⟩ := h2 n hn hne
  -- no edge leaves `l`
  have closed : ∀ a b : ℕ, a ∈ l → 0 < b → b ≤ n → (2 * b * a + 1).Prime → b ∈ l := by
    intro a b ha h0 hbn hp
    by_contra hb
    obtain ⟨m, m1, m2, m3, m4⟩ := extend hnd hc hcl ha hb hp
    have := hmax m ⟨m1, fun x hx => (m2 x hx).elim (fun h => h ▸ ⟨h0, hbn⟩) (hr x), m3⟩
    omega
  have sym : ∀ a b : ℕ, (2 * a * b + 1).Prime → (2 * b * a + 1).Prime := by
    intro a b h
    rwa [show 2 * b * a = 2 * a * b by ring]
  have conn : ∀ u : ℕ, 0 < u → u ≤ n → (u ∈ l ↔ 1 ∈ l) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro h0 hu
      by_cases hu1 : u = 1
      · rw [hu1]
      · obtain ⟨v, v0, vu, hp⟩ := h1 u (by omega)
        rw [← ih v vu v0 (by omega)]
        exact ⟨fun h => closed u v h v0 (by omega) (sym u v hp), fun h => closed v u h h0 hu hp⟩
  have hpos : 1 ≤ l.length := by
    have := hmax [1] ⟨by simp, by simp; omega, by simp⟩
    simpa using this
  have one : 1 ∈ l := by
    have hm := List.getElem_mem (l := l) (n := 0) (by omega)
    exact (conn _ (hr _ hm).1 (hr _ hm).2).mp hm
  have hset : l.toFinset = Finset.Icc 1 n := by
    ext x
    rw [List.mem_toFinset, Finset.mem_Icc]
    exact ⟨fun h => hr x h, fun h => (conn x h.1 h.2).mpr one⟩
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hnd, hset, Nat.card_Icc]; omega
  have hb : ∀ i : Fin n, 0 < l[i.val]'(by omega) ∧ l[i.val]'(by omega) ≤ n :=
    fun i => hr _ (List.getElem_mem _)
  let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by omega) - 1, by have := hb i; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Fin.val hij
    have hi := hb i
    have hj := hb j
    simp only [f] at h
    exact Fin.ext ((hnd.getElem_inj_iff).mp (show l[i.val]'(by omega) = l[j.val]'(by omega) by omega))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => ?_⟩
  have hval : ∀ j : Fin n, (f j).val + 1 = l[j.val]'(by omega) := by
    intro j; have := hb j; simp only [f]; omega
  simp only [Equiv.ofBijective_apply]
  rw [hval, hval]
  by_cases hi : i.val + 1 < n
  · have := List.isChain_iff_getElem.mp hc i.val (by omega)
    simpa only [Nat.mod_eq_of_lt hi] using this
  · have hi' : i.val = l.length - 1 := by omega
    have h0 : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
    simp only [h0]
    apply hcl
    · simp only [Option.mem_def, List.getLast?_eq_getElem?, hi']
      exact List.getElem?_eq_getElem (by omega)
    · simp only [Option.mem_def, List.head?_eq_getElem?]
      exact List.getElem?_eq_getElem (by omega)

end OMA.R_OeisA229232_conjecture_3_R2
