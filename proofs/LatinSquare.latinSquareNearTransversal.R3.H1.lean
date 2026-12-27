import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R3

-- Credit: @czm111111
-- Source: D. E. Woolbright, An n × n Latin square has a transversal with
-- at least n − √n distinct elements, J. Combin. Theory A 24 (1978), 235–237.

/-! The complements form a uniform family whose links inherit the extension
bound. Double counting incidences gives the central binomial coefficient. -/

open Finset
namespace LatinBound
variable {α : Type*} [Fintype α] [DecidableEq α]

def extensions (G : Finset (Finset α)) (B : Finset α) :=
  univ.filter fun x => x ∉ B ∧ insert x B ∈ G

def rich (G : Finset (Finset α)) (r s : ℕ) : Prop :=
  (∀ A ∈ G, A.card = r) ∧
  ∀ A ∈ G, ∀ y ∈ A, s ≤ (extensions G (A.erase y)).card

def link (G : Finset (Finset α)) (x : α) :=
  (G.filter (x ∈ ·)).image (fun A => A.erase x)

lemma mem_link {G : Finset (Finset α)} {x : α} {B : Finset α} :
    B ∈ link G x ↔ x ∉ B ∧ insert x B ∈ G := by
  constructor
  · intro h
    obtain ⟨A, hA, rfl⟩ := mem_image.mp h
    obtain ⟨hA, hx⟩ := mem_filter.mp hA
    exact ⟨notMem_erase _ _, by simpa [insert_erase hx] using hA⟩
  · rintro ⟨hx, hB⟩
    exact mem_image.mpr ⟨insert x B, mem_filter.mpr ⟨hB, mem_insert_self ..⟩,
      erase_insert hx⟩

lemma card_link (G : Finset (Finset α)) (x : α) :
    (link G x).card = (G.filter (x ∈ ·)).card := by
  apply card_image_of_injOn
  intro A hA B hB eq
  have ha := (mem_filter.mp hA).2
  have hb := (mem_filter.mp hB).2
  simpa [insert_erase ha, insert_erase hb] using congrArg (insert x) eq

lemma rich_link {G : Finset (Finset α)} {r s : ℕ} (h : rich G (r+1) s) (x : α) :
    rich (link G x) r s := by
  constructor
  · intro B hB
    obtain ⟨hx, hB⟩ := mem_link.mp hB
    have := h.1 _ hB
    rw [card_insert_of_notMem hx] at this
    omega
  · intro B hB y hy
    obtain ⟨hx, hB⟩ := mem_link.mp hB
    have hy' : y ∈ insert x B := mem_insert_of_mem hy
    have bound := h.2 _ hB y hy'
    apply bound.trans
    apply card_le_card
    intro z hz
    obtain ⟨_, hz, hzG⟩ := mem_filter.mp hz
    have hzx : z ≠ x := by
      intro e
      subst z
      exact hz (mem_erase.mpr ⟨by intro e; subst y; exact hx hy, mem_insert_self ..⟩)
    have hzB : z ∉ B.erase y := fun h => hz (mem_erase.mpr
      ⟨(mem_erase.mp h).1, mem_insert_of_mem (mem_erase.mp h).2⟩)
    apply mem_filter.mpr
    refine ⟨mem_univ _, hzB, mem_link.mpr ⟨?_, ?_⟩⟩
    · simp only [mem_insert, mem_erase, not_or, not_and]
      exact ⟨Ne.symm hzx, fun _ h => hx h⟩
    · have hxy : x ≠ y := fun e => hx (e ▸ hy)
      simpa [erase_insert_of_ne hxy, insert_comm] using hzG

lemma card_incidence (G : Finset (Finset α)) (r : ℕ)
    (h : ∀ A ∈ G, A.card = r) :
    ∑ x ∈ G.biUnion id, (link G x).card = G.card * r := by
  classical
  simp_rw [card_link]
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (x : α) (A : Finset α) => x ∈ A) (s := G.biUnion id) (t := G)
  change (∑ x ∈ G.biUnion id, (G.bipartiteAbove (fun x A => x ∈ A) x).card) = _
  rw [eq]
  have aux (A : Finset α) (hA : A ∈ G) :
      ((G.biUnion id).bipartiteBelow (fun x A => x ∈ A) A).card = r := by
    have : (G.biUnion id).bipartiteBelow (fun x A => x ∈ A) A = A := by
      ext x
      simp only [mem_bipartiteBelow]
      exact ⟨And.right, fun hx => ⟨mem_biUnion.mpr ⟨A, hA, hx⟩, hx⟩⟩
    rw [this, h A hA]
  calc
    _ = ∑ _A ∈ G, r := sum_congr rfl (fun A hA => aux A hA)
    _ = _ := by simp

lemma bound (r : ℕ) : ∀ (G : Finset (Finset α)) (s : ℕ),
    G.Nonempty → rich G r s → (s+r-1).choose r ≤ G.card := by
  induction r with
  | zero =>
    intro G s hn h
    simpa using hn.card_pos
  | succ r ih =>
    intro G s hn h
    classical
    let V := G.biUnion id
    have vcard : s+r ≤ V.card := by
      obtain ⟨A,hA⟩ := hn
      have ac := h.1 A hA
      have : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨y,hy⟩ := this
      have he := h.2 A hA y hy
      have sub₁ : A.erase y ⊆ V := fun z hz =>
        mem_biUnion.mpr ⟨A,hA,mem_of_mem_erase hz⟩
      have sub₂ : extensions G (A.erase y) ⊆ V := by
        intro z hz
        obtain ⟨_, _, hz⟩ := mem_filter.mp hz
        exact mem_biUnion.mpr ⟨_,hz,mem_insert_self ..⟩
      have dis : Disjoint (A.erase y) (extensions G (A.erase y)) := by
        apply disjoint_left.mpr
        intro z hz he
        exact (mem_filter.mp he).2.1 hz
      have hc := card_le_card (union_subset sub₁ sub₂)
      rw [card_union_of_disjoint dis, card_erase_of_mem hy] at hc
      omega
    have each (x : α) (hx : x ∈ V) : (s+r-1).choose r ≤ (link G x).card := by
      apply ih _ s
      · obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
        change x ∈ A at hxA
        exact ⟨A.erase x, mem_link.mpr ⟨by simp, by rw [insert_erase hxA]; exact hA⟩⟩
      · exact rich_link h x
    have sumle : V.card * ((s+r-1).choose r) ≤ G.card * (r+1) := by
      calc
        _ = ∑ _x ∈ V, (s+r-1).choose r := by simp
        _ ≤ ∑ x ∈ V, (link G x).card := sum_le_sum each
        _ = _ := card_incidence G _ h.1
    -- s=0 is exceptional for subtraction
    by_cases hs : s = 0
    · subst s
      simp
    have e : s+r-1+1 = s+r := by omega
    have e' : s+(r+1)-1 = s+r := by omega
    rw [e']
    have ident := Nat.add_one_mul_choose_eq (s+r-1) r
    rw [e] at ident
    have mulbd := (Nat.mul_le_mul_right ((s+r-1).choose r) vcard).trans sumle
    rw [ident] at mulbd
    exact Nat.le_of_mul_le_mul_right mulbd (by omega)
end LatinBound

open Finset LatinBound

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R3.H1 := by
  classical
  intro n k d hkd hd F hn hsize hswap
  let G := F.image (fun C : Finset (Fin n) => Cᶜ)
  have memG (A : Finset (Fin n)) : A ∈ G ↔ Aᶜ ∈ F := by
    constructor
    · intro ha
      obtain ⟨C,hC,rfl⟩ := mem_image.mp ha
      simpa using hC
    · intro ha
      exact mem_image.mpr ⟨Aᶜ,ha,by simp⟩
  have hg : G.Nonempty := hn.image _
  have hr : rich G d (d+1) := by
    constructor
    · intro A hA
      have hc := hsize _ ((memG A).mp hA)
      rw [card_compl, Fintype.card_fin] at hc
      have := card_le_univ A
      simp only [Fintype.card_fin] at this
      omega
    · intro A hA y hy
      let C := Aᶜ
      have hC : C ∈ F := (memG A).mp hA
      have hyC : y ∉ C := by simpa [C] using hy
      let S := C.filter (fun i => insert y (C.erase i) ∈ F)
      have hs : d ≤ S.card := hswap C hC y hyC
      have hyS : y ∉ S := fun h => hyC (mem_filter.mp h).1
      have hyE : y ∈ extensions G (A.erase y) := by
        apply mem_filter.mpr
        refine ⟨mem_univ _, by simp, ?_⟩
        rw [insert_erase hy]
        exact hA
      have sub : insert y S ⊆ extensions G (A.erase y) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hyE
        obtain ⟨hzC,hzF⟩ := mem_filter.mp hz
        have hzA : z ∉ A := by simpa [C] using hzC
        have hzy : z ≠ y := fun e => hyC (e ▸ hzC)
        apply mem_filter.mpr
        refine ⟨mem_univ _, fun h => hzA (mem_of_mem_erase h), ?_⟩
        apply (memG _).mpr
        have eq : (insert z (A.erase y))ᶜ = insert y (C.erase z) := by
          ext w
          simp only [mem_compl, mem_insert, mem_erase, C]
          by_cases wy : w = y <;> by_cases wz : w = z <;> simp_all
        rw [eq]
        exact hzF
      have hle := card_le_card sub
      rw [card_insert_of_notMem hyS] at hle
      omega
  have result := LatinBound.bound d G (d+1) hg hr
  have cg : G.card = F.card := card_image_of_injective _ (by
    intro a b eq
    simpa using congrArg (fun X : Finset (Fin n) => Xᶜ) eq)
  rw [cg] at result
  have : d + 1 + d - 1 = 2*d := by omega
  rwa [this] at result


