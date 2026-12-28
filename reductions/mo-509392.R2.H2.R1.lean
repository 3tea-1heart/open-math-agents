import OMAReductions.R_mo_509392_R2

-- Reduction mo-509392.R2.H2.R1 of step mo-509392.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_509392_R2_H2_R1

open OMA.S_mo_509392 Finset
open scoped Classical

/- An entry p means visiting p and then m p, with just one visit if
they coincide. The next entry may be any neighbor of m p. We first
work with all entries, where a walk can visit both ends of a domino.
A balanced cut with few outgoing sources would force an occupied
patch at scale n, incompatible with the given scale condition.

For a choice retaining connectivity, two periodic cuts give an area bound.
Trimming gives quantitative connectivity, which supplies the links
between the directed cycles. We prove the joining argument here
without assuming that the links have already been chosen. For
alternating crossings we instead use a scalar potential.
The cycle strategy is motivated by the full-tiling answer to
MathOverflow 509392, https://mathoverflow.net/a/516798. -/

private theorem pair_line (n : ℕ) :
    ∃ f : ℕ → ℕ → ℕ, ∀ s i : ℕ, i < n →
      f s i < n ∧ f s (f s i) = i ∧
      (f s i = i ∨ i+1 = f s i ∨ f s i+1 = i) ∧
      (f s i = i → i+1 = n ∨ i = 0 ∧ s%2 = 1) ∧
      ((i+s)%2 = 0 → i+1 < n → f s i = i+1) := by
  let f := fun s i : ℕ => if (i+s)%2 = 0 then
    (if i+1 < n then i+1 else i) else i-1
  refine ⟨f, ?_⟩
  intro s i hi
  unfold f
  split_ifs <;> omega

/-- Cover the edges parallel to the first coordinate by two involutions.
Pair up any leftover end column along the other coordinate. -/
private theorem pair_rows (n : ℕ) :
    ∃ F : Bool → Cell → Cell,
      (∀ b p, onBoard n p → onBoard n (F b p) ∧ F b (F b p) = p ∧
        (adjacent p (F b p) ∨ (p.1 = 0 ∨ p.1+1 = n) ∧ p.2+1 = n)) ∧
      ∀ x y, x+1 < n → y < n → ∃ b, F b (x,y) = (x+1,y) := by
  obtain ⟨f,hf⟩ := pair_line n
  let F := fun b : Bool => fun p : Cell =>
    let x := f b.toNat p.1
    if x = p.1 then (p.1,f 0 p.2) else (x,p.2)
  refine ⟨F, ?_, ?_⟩
  · rintro b ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨hx',ix,ax,ex,_⟩ := hf b.toNat x hx
    obtain ⟨hy',iy,ay,ey,_⟩ := hf 0 y hy
    by_cases he : f b.toNat x = x
    · simp only [F, he, if_true, iy]
      refine ⟨⟨hx,hy'⟩, trivial, ?_⟩
      rcases ay with he'|ha
      · have h₁ := ex he
        have h₂ := ey he'
        exact Or.inr ⟨by omega,by omega⟩
      · exact Or.inl (Or.inl ⟨rfl,ha⟩)
    · simp only [F, he, if_false, ix, Ne.symm he]
      exact ⟨⟨hx',hy⟩, trivial, Or.inl (Or.inr ⟨rfl, ax.resolve_left he⟩)⟩
  · intro x y hx _
    let b : Bool := decide (x%2 = 1)
    have he : (x+b.toNat)%2 = 0 := by
      unfold b
      by_cases h : x%2 = 1 <;> simp [h] <;> omega
    have h := (hf b.toNat x (by omega)).2.2.2.2 he hx
    exact ⟨b,by simp [F,h]⟩

private theorem covering_involutions (n : ℕ) :
    ∃ (F : Bool × Bool → Cell → Cell) (Z : Finset Cell), Z.card ≤ 3 ∧
      (∀ i p, onBoard n p → onBoard n (F i p) ∧ F i (F i p) = p ∧
        (adjacent p (F i p) ∨ p ∈ Z)) ∧
      ∀ p q, onBoard n p → onBoard n q → adjacent p q → ∃ i, F i p = q := by
  obtain ⟨f,hf,hcov⟩ := pair_rows n
  let Z : Finset Cell := {(0,n-1), (n-1,n-1), (n-1,0)}
  let F := fun i : Bool × Bool => fun p : Cell =>
    if i.1 then (f i.2 p.swap).swap else f i.2 p
  have hfs (i : Bool × Bool) (p : Cell) (hp : onBoard n p) :
      onBoard n (F i p) ∧ F i (F i p) = p ∧ (adjacent p (F i p) ∨ p ∈ Z) := by
    rcases i with ⟨_|_,b⟩
    · obtain ⟨hb,hi,ha⟩ := hf b p hp
      refine ⟨hb,hi,ha.imp_right ?_⟩
      rintro ⟨h,h'⟩
      simp only [Z, mem_insert, mem_singleton, Prod.ext_iff]
      omega
    · obtain ⟨hb,hi,ha⟩ := hf b p.swap ⟨hp.2,hp.1⟩
      refine ⟨⟨hb.2,hb.1⟩, ?_, ?_⟩
      · simp [F,hi]
      · rcases ha with h|⟨h,h'⟩
        · exact Or.inl (Or.symm h)
        · right
          simp only [Z, mem_insert, mem_singleton, Prod.ext_iff]
          simp only [Prod.fst_swap,Prod.snd_swap] at h h'
          omega
  refine ⟨F,Z,?_,hfs,?_⟩
  · unfold Z
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (Nat.add_le_add_right (card_singleton _).le _)) _)
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ ⟨hc,hd⟩ h
    change (a = c ∧ (b+1 = d ∨ d+1 = b)) ∨ (b = d ∧ (a+1 = c ∨ c+1 = a)) at h
    rcases h with ⟨rfl,rfl|h⟩|⟨rfl,rfl|h⟩
    · obtain ⟨i,hi⟩ := hcov b a hd ha
      exact ⟨(true,i),congrArg Prod.swap hi⟩
    · subst b
      obtain ⟨i,hi⟩ := hcov d a hb ha
      have e := (hf i (d,a) ⟨hd,ha⟩).2.1
      rw [hi] at e
      exact ⟨(true,i),congrArg Prod.swap e⟩
    · obtain ⟨i,hi⟩ := hcov a b hc hb
      exact ⟨(false,i),hi⟩
    · subst a
      obtain ⟨i,hi⟩ := hcov c b ha hb
      have e := (hf i (c,b) ⟨hc,hb⟩).2.1
      rw [hi] at e
      exact ⟨(false,i),e⟩

private theorem image_of_flip {n : ℕ} {A : Finset Cell} {f : Cell → Cell}
    (ha : ∀ p ∈ A, onBoard n p) (hf : ∀ p, onBoard n p → f (f p) = p) :
    (A.image f).card = A.card ∧
    ∀ p, onBoard n p → (p ∈ A.image f ↔ f p ∈ A) := by
  constructor
  · apply card_image_of_injOn
    intro p hp q hq h
    have he := congrArg f h
    rwa [hf p (ha p hp), hf q (ha q hq)] at he
  · intro p hp
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      rwa [hf q (ha q hq)]
    · exact fun h => mem_image.mpr ⟨f p,h,hf p hp⟩

private theorem exceptions_one {n : ℕ} {A E Z : Finset Cell} {m f : Cell → Cell}
    (hm : packing n m) (ha : ∀ p ∈ A, onBoard n p)
    (he : ∀ p ∈ A, p ∉ E → ∀ q, onBoard n q → adjacent (m p) q → q ∈ A)
    (hz : Z.card ≤ 3)
    (hf : ∀ p, onBoard n p → onBoard n (f p) ∧ f (f p) = p ∧
      (adjacent p (f p) ∨ p ∈ Z)) :
    ∃ U : Finset Cell, U.card ≤ 2*(E.card+3) ∧
      ∀ p, onBoard n p → p ∉ U → (m p ∈ A ↔ f p ∈ A) := by
  obtain ⟨c₁,h₁⟩ := image_of_flip (f := m) ha (fun p hp => (hm p hp).2.1)
  obtain ⟨c₂,h₂⟩ := image_of_flip (f := f) ha (fun p hp => (hf p hp).2.1)
  let B := A.image m
  let C := A.image f
  have hsub : B \ C ⊆ E.image m ∪ Z := by
    intro x hx
    obtain ⟨hb,hc⟩ := mem_sdiff.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have hmp := (hm p (ha p hp)).1
    obtain ⟨hfb,_,hfa⟩ := hf _ hmp
    rw [mem_union]
    by_cases h : p ∈ E
    · exact Or.inl (mem_image_of_mem _ h)
    · refine Or.inr (hfa.resolve_left (fun hadj => hc ?_))
      exact (h₂ _ hmp).mpr (he p hp h _ hfb hadj)
  have hcard : (B \ C).card ≤ E.card + 3 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le hz))
  have hc' : (C \ B).card = (B \ C).card := card_sdiff_comm (c₂.trans c₁.symm)
  refine ⟨(B \ C) ∪ (C \ B), (card_union_le _ _).trans (by omega), ?_⟩
  intro p hp h
  rw [← h₁ p hp, ← h₂ p hp]
  change p ∈ B ↔ p ∈ C
  simp only [mem_union,mem_sdiff] at h
  tauto

/-- Outside at most 8(|E|+3) cells, every neighbor agrees with the
mate on membership in A. Only the outgoing condition on A is needed. -/
theorem cut_exceptions {n : ℕ} {A E : Finset Cell} {m : Cell → Cell}
    (hm : packing n m) (ha : ∀ p ∈ A, onBoard n p)
    (he : ∀ p ∈ A, p ∉ E → ∀ q, onBoard n q → adjacent (m p) q → q ∈ A) :
    ∃ U : Finset Cell, U.card ≤ 8*(E.card+3) ∧
      ∀ p, onBoard n p → p ∉ U → ∀ q, onBoard n q → adjacent p q →
        (m p ∈ A ↔ q ∈ A) := by
  obtain ⟨F,Z,hz,hf,cover⟩ := covering_involutions n
  choose U hU hg using fun i => exceptions_one hm ha he hz (hf i)
  refine ⟨univ.biUnion U, ?_, ?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (2*(E.card+3)) (fun i _ => hU i)).trans
    rw [smul_eq_mul, show (univ : Finset (Bool × Bool)).card = 4 by decide]
    omega
  · intro p hp hn q hq had
    obtain ⟨i,rfl⟩ := cover p q hp hq had
    exact hg i p hp (fun hi => hn (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩))

private theorem constant_line {n : ℕ} (P : ℕ → Prop)
    (step : ∀ i, i+1 < n → (P i ↔ P (i+1))) (j : ℕ) (hj : j < n) :
    P 0 ↔ P j := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => exact (ih (by omega)).trans (step j hj)

private theorem clean_rows {n : ℕ} {U : Finset Cell}
    (hn : 0 < n) (hu : 8*U.card ≤ n) :
    ∃ (C : Finset Cell) (z : Cell), 7*n^2 ≤ 8*C.card ∧
      (∀ p ∈ C, onBoard n p) ∧
      ∀ P : Cell → Prop,
        (∀ p q, onBoard n p → p ∉ U → onBoard n q → q ∉ U →
          adjacent p q → (P p ↔ P q)) → ∀ p ∈ C, P z ↔ P p := by
  let R := range n \ U.image Prod.fst
  have h₁ : (U.image Prod.fst).card ≤ U.card := card_image_le
  have h₂ : (U.image Prod.snd).card ≤ U.card := card_image_le
  have hh := le_card_sdiff (U.image Prod.snd) (range n)
  rw [card_range] at hh
  obtain ⟨j,hjj⟩ := card_pos.mp (show 0 < (range n \ U.image Prod.snd).card by omega)
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hjj
  have hjn := mem_range.mp hj
  refine ⟨R ×ˢ range n, (0,j), ?_, ?_, ?_⟩
  · have hR : n - (U.image Prod.fst).card ≤ R.card := by
      simpa only [card_range] using le_card_sdiff (U.image Prod.fst) (range n)
    rw [card_product, card_range]
    have hl : 7*n ≤ 8*R.card := by omega
    nlinarith only [Nat.mul_le_mul_right n hl]
  · rintro ⟨x,y⟩ hp
    obtain ⟨hxi,hyi⟩ := mem_product.mp hp
    exact ⟨mem_range.mp (mem_sdiff.mp hxi).1, mem_range.mp hyi⟩
  · rintro P hag ⟨x,y⟩ hp
    obtain ⟨hxi,hyi⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hxi
    have hxn := mem_range.mp hx
    have hyn := mem_range.mp hyi
    have liftX (i : ℕ) : (i,j) ∉ U := fun h => hj' (mem_image_of_mem _ h)
    have liftY (i : ℕ) : (x,i) ∉ U := fun h => hx' (mem_image.mpr ⟨(x,i),h,rfl⟩)
    have hcol := constant_line (n := n) (fun i => P (i,j))
      (fun i hi => hag (i,j) (i+1,j) ⟨by omega,hjn⟩ (liftX _)
        ⟨hi,hjn⟩ (liftX _) (Or.inr ⟨rfl,Or.inl rfl⟩)) x hxn
    have hrow := constant_line (n := n) (fun i => P (x,i))
      (fun i hi => hag (x,i) (x,i+1) ⟨hxn,by omega⟩ (liftY _)
        ⟨hxn,hi⟩ (liftY _) (Or.inl ⟨rfl,Or.inl rfl⟩))
    exact hcol.trans ((hrow j hjn).symm.trans (hrow y hyn))

private theorem adjacent_reverse {p q : Cell} (h : adjacent p q) : adjacent q p := by
  unfold adjacent at *
  omega

private theorem split_pattern {n : ℕ} {A U : Finset Cell} {m : Cell → Cell}
    (hn : 0 < n) (hu : 8*U.card ≤ n)
    (ha : n^2 ≤ 4*A.card) (ha' : 4*A.card ≤ 3*n^2)
    (haB : ∀ p ∈ A, onBoard n p)
    (hr : ∀ p, onBoard n p → p ∉ U → ∀ q, onBoard n q → adjacent p q →
      (m p ∈ A ↔ q ∈ A)) :
    ∃ C : Finset Cell, 7*n^2 ≤ 8*C.card ∧
      ∀ p ∈ C, onBoard n p ∧ ¬(p ∈ A ↔ m p ∈ A) := by
  obtain ⟨C,z,hc,hb,hg⟩ := clean_rows hn hu
  have hn' : 0 < n^2 := by positivity
  have hswap : ∀ p q, onBoard n p → p ∉ U → onBoard n q → q ∉ U →
      adjacent p q → (m p ∈ A ↔ q ∈ A) ∧ (m q ∈ A ↔ p ∈ A) :=
    fun p q hp hpu hq hqu h => ⟨hr p hp hpu q hq h,hr q hq hqu p hp (adjacent_reverse h)⟩
  have hz : ¬(z ∈ A ↔ m z ∈ A) := by
    intro h
    by_cases hx : z ∈ A
    · have hg' := hg (fun p => p ∈ A ∧ m p ∈ A) (by
        intro p q hp hpu hq hqu he
        obtain ⟨f,g⟩ := hswap p q hp hpu hq hqu he
        exact ⟨fun a => ⟨f.mp a.2,g.mpr a.1⟩,fun a => ⟨g.mp a.2,f.mpr a.1⟩⟩)
      have hsub : C ⊆ A := fun p hp => ((hg' p hp).mp ⟨hx,h.mp hx⟩).1
      have hle := card_le_card hsub
      omega
    · have hg' := hg (fun p => p ∉ A ∧ m p ∉ A) (by
        intro p q hp hpu hq hqu he
        obtain ⟨f,g⟩ := hswap p q hp hpu hq hqu he
        tauto)
      let V := range n ×ˢ range n
      have hV : A ⊆ V := fun p hp =>
        mem_product.mpr ⟨mem_range.mpr (haB p hp).1,mem_range.mpr (haB p hp).2⟩
      have hsub : C ⊆ V \ A := by
        intro p hp
        exact mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hb p hp).1,
          mem_range.mpr (hb p hp).2⟩, ((hg' p hp).mp ⟨hx,mt h.mpr hx⟩).1⟩
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset hV, show V.card = n^2 by
        unfold V; rw [card_product,card_range,sq]] at hle
      omega
  refine ⟨C,hc,fun p hp => ⟨hb p hp,?_⟩⟩
  refine (hg (fun x => ¬(x ∈ A ↔ m x ∈ A)) ?_ p hp).mp hz
  intro x y h₁ h₂ h₃ h₄ he
  obtain ⟨f,g⟩ := hswap x y h₁ h₂ h₃ h₄ he
  tauto

private theorem occupied_set {n : ℕ} {A U : Finset Cell} {m : Cell → Cell}
    (hm : packing n m) (hn : 0 < n) (hu : 8*U.card ≤ n)
    (ha : n^2 ≤ 4*A.card) (ha' : 4*A.card ≤ 3*n^2)
    (haB : ∀ p ∈ A, onBoard n p)
    (hr : ∀ p, onBoard n p → p ∉ U → ∀ q, onBoard n q → adjacent p q →
      (m p ∈ A ↔ q ∈ A)) :
    ∃ S : Finset Cell, 7*n^2 ≤ 8*S.card ∧
      (∀ p ∈ S, onBoard n p ∧ m p ≠ p ∧ m p ∈ S) ∧
      ∀ p ∈ S, p ∉ U → ∀ q, onBoard n q → q ∉ U → adjacent p q → q ∈ S := by
  obtain ⟨C,hc,hC⟩ := split_pattern hn hu ha ha' haB hr
  let S := (range n ×ˢ range n).filter fun p => ¬(p ∈ A ↔ m p ∈ A)
  have hs (p) : p ∈ S ↔ onBoard n p ∧ ¬(p ∈ A ↔ m p ∈ A) := by
    simp only [S, mem_filter, mem_product, mem_range, onBoard]
  have hsub : C ⊆ S := fun p hp => (hs p).mpr (hC p hp)
  refine ⟨S,hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub)),?_,?_⟩
  · intro p h
    obtain ⟨hp,hne⟩ := (hs p).mp h
    obtain ⟨hb,hi,_⟩ := hm p hp
    refine ⟨hp,fun h => hne (by rw [h]),(hs _).mpr ⟨hb,?_⟩⟩
    rw [hi]
    exact fun e => hne e.symm
  · intro p h hpu q hq hqu hxy
    obtain ⟨hp,hne⟩ := (hs p).mp h
    refine (hs q).mpr ⟨hq,?_⟩
    rw [← hr p hp hpu q hq hxy, hr q hq hqu p hp (adjacent_reverse hxy)]
    exact fun e => hne e.symm

private theorem side_bound {n : ℕ} {S U : Finset Cell}
    (hs : ∀ p ∈ S, onBoard n p)
    (hc : ∀ p ∈ S, p ∉ U → ∀ q, onBoard n q → q ∉ U → adjacent p q → q ∈ S)
    (f g : ℤ × ℤ → ℤ × ℤ) (hinv : Function.LeftInverse g f)
    (B : Finset Cell) (hb : B.card ≤ n)
    (hstep : ∀ p, onBoard n p → p ∈ B ∨ ∃ q : Cell,
      onBoard n q ∧ adjacent p q ∧ f ((p.1:ℤ),(p.2:ℤ)) = ((q.1:ℤ),(q.2:ℤ))) :
    let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
    (X.filter fun p => f p ∉ X).card ≤ n + 2*U.card := by
  intro X
  let ι := fun p : Cell => ((p.1:ℤ),(p.2:ℤ))
  have hsub : (X.filter fun p => f p ∉ X) ⊆
      B.image ι ∪ (U.image ι ∪ U.image (g ∘ ι)) := by
    intro w hw
    obtain ⟨hw,hout⟩ := mem_filter.mp hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    rw [mem_union,mem_union]
    rcases hstep p (hs p hp) with h|⟨q,hq,had,hf⟩
    · exact Or.inl (mem_image.mpr ⟨p,h,rfl⟩)
    by_cases hpu : p ∈ U
    · exact Or.inr (Or.inl (mem_image.mpr ⟨p,hpu,rfl⟩))
    have hqu : q ∈ U := by
      by_contra h
      exact hout (mem_image.mpr ⟨q,hc p hp hpu q hq h had,hf.symm⟩)
    refine Or.inr (Or.inr (mem_image.mpr ⟨q,hqu,?_⟩))
    change g ((q.1:ℤ),(q.2:ℤ)) = _
    rw [← hf]
    exact hinv _
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans hb)
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

private theorem perimeter_bound {n : ℕ} {S U : Finset Cell}
    (hs : ∀ p ∈ S, onBoard n p)
    (hc : ∀ p ∈ S, p ∉ U → ∀ q, onBoard n q → q ∉ U → adjacent p q → q ∈ S) :
    let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
    (X.filter fun p => (p.1-1,p.2) ∉ X).card + (X.filter fun p => (p.1+1,p.2) ∉ X).card +
      ((X.filter fun p => (p.1,p.2-1) ∉ X).card + (X.filter fun p => (p.1,p.2+1) ∉ X).card) ≤ 4*n+8*U.card := by
  intro X
  have h0 : (X.filter fun p => (p.1-1,p.2) ∉ X).card ≤ n+2*U.card := by
    apply side_bound hs hc (fun p => (p.1-1,p.2)) (fun p => (p.1+1,p.2))
      (by intro p; simp) ((range n).image (fun j => (0,j))) (card_image_le.trans (card_range n).le)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : x = 0
    · exact Or.inl (mem_image.mpr ⟨_,mem_range.mpr hy,by simp; omega⟩)
    · right
      refine ⟨(x-1,y),?_,?_,?_⟩ <;> simp [onBoard,adjacent] <;> omega
  have h1 : (X.filter fun p => (p.1+1,p.2) ∉ X).card ≤ n+2*U.card := by
    apply side_bound hs hc (fun p => (p.1+1,p.2)) (fun p => (p.1-1,p.2))
      (by intro p; simp) ((range n).image (fun j => (n-1,j))) (card_image_le.trans (card_range n).le)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : x+1 = n
    · exact Or.inl (mem_image.mpr ⟨_,mem_range.mpr hy,by simp; omega⟩)
    · right
      refine ⟨(x+1,y),?_,?_,?_⟩ <;> simp [onBoard,adjacent]
      omega
  have h2 : (X.filter fun p => (p.1,p.2-1) ∉ X).card ≤ n+2*U.card := by
    apply side_bound hs hc (fun p => (p.1,p.2-1)) (fun p => (p.1,p.2+1))
      (by intro p; simp) ((range n).image (fun j => (j,0))) (card_image_le.trans (card_range n).le)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : y = 0
    · exact Or.inl (mem_image.mpr ⟨_,mem_range.mpr hx,by simp; omega⟩)
    · right
      refine ⟨(x,y-1),?_,?_,?_⟩ <;> simp [onBoard,adjacent] <;> omega
  have h3 : (X.filter fun p => (p.1,p.2+1) ∉ X).card ≤ n+2*U.card := by
    apply side_bound hs hc (fun p => (p.1,p.2+1)) (fun p => (p.1,p.2-1))
      (by intro p; simp) ((range n).image (fun j => (j,n-1))) (card_image_le.trans (card_range n).le)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : y+1 = n
    · exact Or.inl (mem_image.mpr ⟨_,mem_range.mpr hx,by simp; omega⟩)
    · right
      refine ⟨(x,y+1),?_,?_,?_⟩ <;> simp [onBoard,adjacent]
      omega
  omega

/-- A balanced cut for the entry transitions that can be blocked at
at most n/100 sources forces a witness at scale n and center (0,0). -/
theorem patch_of_cut {n : ℕ} {m : Cell → Cell} {A E : Finset Cell}
    (hn : 1000 ≤ n) (hm : packing n m) (haB : ∀ p ∈ A, onBoard n p)
    (ha : n^2 ≤ 4*A.card) (ha' : 4*A.card ≤ 3*n^2)
    (hE : 100*E.card ≤ n)
    (he : ∀ p ∈ A, p ∉ E → ∀ q, onBoard n q → adjacent (m p) q → q ∈ A) :
    ∃ S : Finset Cell,
      let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
      (∀ p ∈ X, max |p.1-0| |p.2-0| ≤ ((16*n+1:ℕ):ℤ)) ∧
      (∀ p ∈ S, onBoard n p ∧ m p ≠ p ∧ m p ∈ S) ∧
      n^2 ≤ 32768*S.card ∧
      (X.filter fun p => (p.1-1,p.2) ∉ X).card + (X.filter fun p => (p.1+1,p.2) ∉ X).card +
      ((X.filter fun p => (p.1,p.2-1) ∉ X).card + (X.filter fun p => (p.1,p.2+1) ∉ X).card)
        ≤ 50000000*n := by
  obtain ⟨U,hu,hg⟩ := cut_exceptions hm haB he
  have hu' : 8*U.card ≤ n := by omega
  obtain ⟨S,hsize,hS,hc⟩ := occupied_set hm (by omega) hu' ha ha' haB hg
  refine ⟨S,?_,hS,by omega,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hx₁,hx₂⟩ := (hS x hx).1
    simp only [sub_zero,Int.abs_natCast]
    omega
  · exact (perimeter_bound (fun p hp => (hS p hp).1) hc).trans (by omega)

private theorem many_forward {V : Finset Cell} {R : Cell → Cell → Prop}
    (hv : 0 < V.card) (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (hc : ∀ W ⊆ V, (∀ x ∈ W, ∀ y ∈ V, R x y → y ∈ W) →
      4*W.card < V.card ∨ 3*V.card < 4*W.card) :
    ∃ S ⊆ V, 3*V.card < 4*S.card ∧
      ∀ x ∈ S, 3*V.card < 4*(V.filter (R x)).card := by
  let closed := fun W : Finset Cell => ∀ x ∈ W, ∀ y ∈ V, R x y → y ∈ W
  let F := V.powerset.filter (fun W => closed W ∧ 4*W.card < V.card)
  have hf : (∅ : Finset Cell) ∈ F := by simp [F,closed,hv]
  obtain ⟨W,hw,hmax⟩ := exists_max_image F Finset.card ⟨_,hf⟩
  obtain ⟨hw,hcl,hsmall⟩ := mem_filter.mp hw
  have hWV := mem_powerset.mp hw
  refine ⟨V \ W,sdiff_subset,by rw [card_sdiff_of_subset hWV]; omega,?_⟩
  intro x hx
  obtain ⟨hxV,hxW⟩ := mem_sdiff.mp hx
  let A := V.filter (R x)
  have hA : A ⊆ V := filter_subset _ _
  have ha : closed A := by
    intro y hy z hz e
    exact mem_filter.mpr ⟨hz,ht _ _ _ (mem_filter.mp hy).2 e⟩
  rcases hc A hA ha with hs|hl
  · have hU : W ∪ A ⊆ V := union_subset hWV hA
    have hu : closed (W ∪ A) := by
      intro y hy z hz h
      exact mem_union.mpr ((mem_union.mp hy).imp
        (fun h' => hcl y h' z hz h) (fun h' => ha y h' z hz h))
    have hu' : 4*(W ∪ A).card < V.card := by
      have hle := card_union_le W A
      rcases hc _ hU hu with h|h <;> omega
    have he := eq_of_subset_of_card_le (subset_union_left (s₁ := W) (s₂ := A))
      (hmax (W ∪ A) (mem_filter.mpr ⟨mem_powerset.mpr hU, hu, hu'⟩))
    apply (hxW _).elim
    rw [he]
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxV,hr x⟩))
  · exact hl

private theorem mutual_giant {V : Finset Cell} {R : Cell → Cell → Prop}
    (hv : 0 < V.card) (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (hc : ∀ W ⊆ V, (∀ x ∈ W, ∀ y ∈ V, R x y → y ∈ W) →
      4*W.card < V.card ∨ 3*V.card < 4*W.card) :
    ∃ C ⊆ V, V.card < 2*C.card ∧ ∀ x ∈ C, ∀ y ∈ C, R x y := by
  obtain ⟨A,ha,ha',haR⟩ := many_forward hv hr ht hc
  have hd : ∀ W ⊆ V, (∀ x ∈ W, ∀ y ∈ V, R y x → y ∈ W) →
      4*W.card < V.card ∨ 3*V.card < 4*W.card := by
    intro W hw h
    have h' : ∀ x ∈ V \ W, ∀ y ∈ V, R x y → y ∈ V \ W := by
      intro x hx y hy r
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hy, fun hh => hx' (h y hh x hx r)⟩
    have he := card_sdiff_of_subset hw
    rcases hc _ sdiff_subset h' with h|h <;> omega
  obtain ⟨B,hb,hb',hbR⟩ := many_forward (R := fun x y => R y x)
    hv hr (fun _ _ _ r s => ht _ _ _ s r) hd
  refine ⟨A ∩ B, inter_subset_left.trans ha, ?_, ?_⟩
  · have := card_le_card (union_subset ha hb)
    have := card_union_add_card_inter A B
    omega
  intro x hx y hy
  have hx' := haR x (mem_inter.mp hx).1
  have hy' := hbR y (mem_inter.mp hy).2
  let L := V.filter (R x)
  let U := V.filter (fun z => R z y)
  have hz : 0 < (L ∩ U).card := by
    change 3*V.card < 4*L.card at hx'
    change 3*V.card < 4*U.card at hy'
    have hle : (L ∪ U).card ≤ V.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have := card_union_add_card_inter L U
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hz
  obtain ⟨hl,hu⟩ := mem_inter.mp hz
  exact ht _ _ _ (mem_filter.mp hl).2 (mem_filter.mp hu).2

private theorem remove_sinks {C E : Finset Cell} {r : Cell → Cell → Prop}
    (hC : 1 < C.card)
    (h : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (fun p q => p ∉ E ∧ r p q) x y) :
    (∀ x ∈ C, x ∉ E) ∧
    ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (fun p q => p ∉ E ∧ q ∉ E ∧ r p q) x y := by
  have he : ∀ x ∈ C, x ∉ E := by
    intro x hx hex
    have sub : C ⊆ {x} := by
      intro y hy
      rcases (h x hx y hy).cases_head with eq|⟨z,hz,_⟩
      · exact mem_singleton.mpr eq.symm
      · exact (hz.1 hex).elim
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  refine ⟨he,?_⟩
  intro x hx y hy
  have H := h x hx y hy
  have hye := he y hy
  clear hy
  induction H with
  | refl => exact .refl
  | tail _ e ih => exact .tail (ih e.1) ⟨e.1,hye,e.2⟩

/-- A lower bound on the numbers of sources leaving balanced sets
gives a mutually reachable majority even after vertex deletions. -/
theorem robust_of_cut {n : ℕ} {m : Cell → Cell}
    (hn : 1000 ≤ n)
    (hc : ∀ A E : Finset Cell, (∀ p ∈ A, onBoard n p) →
      n^2 ≤ 4*A.card → 4*A.card ≤ 3*n^2 → 100*E.card ≤ n →
      (∀ p ∈ A, p ∉ E → ∀ q, onBoard n q → adjacent (m p) q → q ∈ A) → False) :
    ∀ E : Finset Cell, 100*E.card ≤ n →
      ∃ C : Finset Cell, n^2 < 2*C.card ∧ (∀ p ∈ C, onBoard n p ∧ p ∉ E) ∧
        ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen
          (fun p q => p ∉ E ∧ q ∉ E ∧ onBoard n p ∧ onBoard n q ∧ adjacent (m p) q) x y := by
  intro E he
  let V := range n ×ˢ range n
  have hv : V.card = n^2 := by simp [V, sq]
  have hmem : ∀ x, x ∈ V ↔ onBoard n x := by simp [V,onBoard]
  have hv' : 2 < V.card := by rw [hv]; nlinarith
  let r := fun p q => onBoard n p ∧ onBoard n q ∧ adjacent (m p) q
  let R := Relation.ReflTransGen (fun p q => p ∉ E ∧ r p q)
  have hclosed : ∀ A ⊆ V, (∀ x ∈ A, ∀ y ∈ V, R x y → y ∈ A) →
      4*A.card < V.card ∨ 3*V.card < 4*A.card := by
    intro A ha h
    rw [hv]
    by_contra! h'
    have hb : ∀ p ∈ A, onBoard n p := fun p hp => (hmem _).mp (ha hp)
    apply hc A E hb h'.1 h'.2 he
    intro p hp hpe q hq adj
    exact h p hp q ((hmem _).mpr hq) (.single ⟨hpe,hb p hp,hq,adj⟩)
  obtain ⟨C,hC,hsize,hR⟩ := mutual_giant (R := R) (by omega : 0 < V.card)
    (fun _ => .refl) (fun _ _ _ a b => a.trans b) hclosed
  obtain ⟨hne,hh⟩ := remove_sinks (r := r) (E := E) (C := C) (by omega) hR
  exact ⟨C,by omega, fun p hp => ⟨(hmem _).mp (hC hp),hne p hp⟩,hh⟩

private theorem periodic_cut (V : Finset Cell) (f : Cell → ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ (E : Finset Cell) (B : ℕ → ℕ) (J : ℕ → Finset ℕ),
      d*E.card ≤ V.card ∧ (∀ k, (J k).card ≤ 2*d) ∧ (∀ u, u ∈ J (B u)) ∧
      ∀ x ∈ V, x ∉ E → ∀ y ∈ V, y ∉ E →
        f x ≤ f y + 2 → f y ≤ f x + 2 → B (f x) = B (f y) := by
  let g := fun x => f x / 2 % d
  have hex : ∃ a ∈ range d, d*(V.filter (fun x => g x = a)).card ≤ V.card := by
    by_contra! h
    have hsum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') h
    have he : V.card = ∑ i ∈ range d, (V.filter (fun x => g x = i)).card :=
      card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt _ hd))
    rw [← Finset.mul_sum,← he,sum_const_nat (m := V.card) (fun _ _ => rfl),card_range] at hsum
    exact (lt_irrefl _ hsum)
  obtain ⟨a,ha,he⟩ := hex
  have ha' := mem_range.mp ha
  let E := V.filter (fun x => g x = a)
  let s := d-a
  let B := fun u : ℕ => (u/2+s)/d
  let J := fun k : ℕ => Ico (2*(d*k)-2*s) (2*(d*k+d)-2*s)
  refine ⟨E,B,J,he,?_,?_,?_⟩
  · intro k
    dsimp [J]
    rw [Nat.card_Ico]
    omega
  · intro u
    have h := Nat.div_add_mod (u/2+s) d
    have h' := Nat.mod_lt (u/2+s) hd
    apply mem_Ico.mpr
    dsimp [B]
    omega
  have hn : ∀ x ∈ V, x ∉ E → ¬ d ∣ (f x / 2 + s) := by
    intro x hx hne h
    have h0 := Nat.dvd_iff_mod_eq_zero.mp h
    have hs : s ≤ d := Nat.sub_le _ _
    have hm := Nat.mod_lt (f x/2) hd
    have ha0 : f x/2%d = a := by
      rw [← Nat.mod_add_mod] at h0
      by_cases hl : f x/2%d+s < d
      · rw [Nat.mod_eq_of_lt hl] at h0
        dsimp [s] at h0
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h0
        dsimp [s] at h0
        omega
    exact hne (mem_filter.mpr ⟨hx, ha0⟩)
  intro x hx he₁ y hy he₂ h₁ h₂
  have step : ∀ u v : ℕ, u ≤ v + 2 → ¬ d ∣ (u/2+s) → B u ≤ B v := by
    intro u v h hn
    dsimp [B]
    rcases le_or_gt (u/2) (v/2) with hle|hlt
    · exact Nat.div_le_div_right (by omega)
    have heq : u/2+s = v/2+s+1 := by omega
    rw [heq] at hn ⊢
    exact (Nat.succ_div_of_not_dvd hn).le
  exact le_antisymm (step _ _ h₁ (hn _ hx he₁)) (step _ _ h₂ (hn _ hy he₂))

private theorem isolate_rectangles {n d : ℕ} {m : Cell → Cell} {V : Finset Cell}
    (hm : packing n m) (hv : ∀ p ∈ V, onBoard n p) (hd : 0 < d) :
    ∃ E : Finset Cell, d*E.card ≤ 2*V.card ∧
    ∀ C : Finset Cell, (∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen
      (fun p q => p ∈ V ∧ p ∉ E ∧ q ∈ V ∧ q ∉ E ∧ adjacent (m p) q) x y) →
      C.card ≤ (2*d)*(2*d) := by
  obtain ⟨U,B,J,hu,hj,hb,hB⟩ := periodic_cut V Prod.fst hd
  obtain ⟨W,F,I,hw,hi,hf,hF⟩ := periodic_cut V Prod.snd hd
  refine ⟨U ∪ W,?_,?_⟩
  · have h := Nat.mul_le_mul_left d (card_union_le U W)
    rw [Nat.mul_add] at h
    omega
  intro C hC
  rcases C.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  let band := fun p : Cell => (B p.1, F p.2)
  have stay : ∀ y ∈ C, band x = band y := by
    intro y hy
    have h := hC _ hx _ hy
    clear hy
    induction h with
    | refl => rfl
    | @tail z y _ e ih =>
      obtain ⟨hz,hz',hy,hy',a⟩ := e
      have hz₁ := (hm _ (hv _ hz)).2.2
      have bound : z.1 ≤ y.1+2 ∧ y.1 ≤ z.1+2 ∧ z.2 ≤ y.2+2 ∧ y.2 ≤ z.2+2 := by
        unfold adjacent at a hz₁
        rcases hz₁ with h|h
        · rw [h] at a
          omega
        · omega
      obtain ⟨l,r,s,t⟩ := bound
      apply ih.trans
      exact Prod.ext
        (hB z hz (fun h => hz' (mem_union_left _ h)) y hy (fun h => hy' (mem_union_left _ h)) l r)
        (hF z hz (fun h => hz' (mem_union_right _ h)) y hy (fun h => hy' (mem_union_right _ h)) s t)
  have sub : C ⊆ J (band x).1 ×ˢ I (band x).2 := by
    intro y hy
    rw [stay y hy]
    exact mem_product.mpr ⟨hb _,hf _⟩
  apply (card_le_card sub).trans
  rw [card_product]
  exact Nat.mul_le_mul (hj _) (hi _)

/-- A directed majority tolerant of n/K deletions already occupies a
quadratic number of cells. The two periodic cuts cost at most 2|V|/d. -/
theorem area_of_width {n K : ℕ} {m : Cell → Cell} {V : Finset Cell}
    (hn : 0 < n) (hm : packing n m) (hv : ∀ p ∈ V, onBoard n p)
    (hh : ∀ E : Finset Cell, K*E.card ≤ n → ∃ C ⊆ V,
      V.card < 2*C.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
        Relation.ReflTransGen (fun p q => p ∈ V ∧ p ∉ E ∧ q ∈ V ∧ q ∉ E ∧ adjacent (m p) q) x y) :
    n^2 ≤ 72*K^2*V.card := by
  have h₀ : n < K*V.card := by
    by_contra! h
    obtain ⟨C,hc,hs,he,_⟩ := hh V h
    have hc' : C = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => he p hp (hc hp))
    rw [hc',card_empty] at hs
    omega
  have hp : 0 < V.card := (Nat.pos_of_mul_pos_left (hn.trans h₀))
  let d := (2*K*V.card)/n+1
  have hd : 0 < d := Nat.succ_pos _
  have hl : 2*K*V.card < n*d := Nat.lt_mul_div_succ _ hn
  have hu : n*d ≤ 3*K*V.card := by
    dsimp [d]
    rw [Nat.mul_add,mul_one]
    have h := Nat.mul_div_le (2*K*V.card) n
    rw [mul_assoc 3 K V.card]
    rw [mul_assoc 2 K V.card] at h ⊢
    omega
  obtain ⟨E,he,hbox⟩ := isolate_rectangles hm hv hd
  have he' : K*E.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      K*E.card*d = K*(d*E.card) := by ring
      _ ≤ K*(2*V.card) := Nat.mul_le_mul_left _ he
      _ = 2*K*V.card := by ring
      _ ≤ n*d := hl.le
  obtain ⟨C,_,hs,_,hr⟩ := hh E he'
  have ha : V.card ≤ 8*d^2 := by
    have h := hbox C hr
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    n^2*V.card ≤ n^2*(8*d^2) := Nat.mul_le_mul_left _ ha
    _ = 8*(n*d)^2 := by ring
    _ ≤ 8*(3*K*V.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = 72*K^2*V.card*V.card := by ring

private theorem choose_component (V : Finset Cell) (g : Cell → Cell → Prop) (E : Finset Cell) :
    let R := Relation.ReflTransGen (fun p q => p ∈ V ∧ p ∉ E ∧ q ∈ V ∧ q ∉ E ∧ g p q)
    ∃ C ⊆ V, (∀ x ∈ C, x ∉ E) ∧ (∀ x ∈ C, ∀ y ∈ C, R x y) ∧
      (∀ D ⊆ V, (∀ x ∈ D, x ∉ E) → (∀ x ∈ D, ∀ y ∈ D, R x y) → D.card ≤ C.card) ∧
      ∀ x ∈ C, ∀ y, y ∈ V → y ∉ E → R x y → R y x → y ∈ C := by
  intro R
  let good : Finset Cell → Prop := fun A => (∀ x ∈ A, x ∉ E) ∧ ∀ x ∈ A, ∀ y ∈ A, R x y
  let F := V.powerset.filter good
  have h : (∅ : Finset Cell) ∈ F := by simp [F,good]
  obtain ⟨C,hc,hmax⟩ := exists_max_image F Finset.card ⟨_,h⟩
  have hp : C ∈ V.powerset ∧ good C := mem_filter.mp hc
  obtain ⟨hc,he,hR⟩ := hp
  have hs := mem_powerset.mp hc
  refine ⟨C,hs,he,hR, fun D hd hn hr =>
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hd,hn,hr⟩),?_⟩
  intro x hx y hy hne r s
  have h₁ : ∀ z ∈ insert y C, R x z ∧ R z x := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h'
    · exact ⟨r,s⟩
    · exact ⟨hR x hx z h', hR z h' x hx⟩
  have h₂ : insert y C ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hy hs), ?_,?_⟩
    · simpa only [forall_mem_insert] using And.intro hne he
    · intro a ha b hb
      exact (h₁ _ ha).2.trans (h₁ _ hb).1
  by_contra h'
  have := hmax _ h₂
  rw [card_insert_of_notMem h'] at this
  omega

private theorem stay_in_component {V T F E : Finset Cell} {g : Cell → Cell → Prop}
    (hclosed : let R := Relation.ReflTransGen (fun p q =>
        p ∈ V ∧ p ∉ F ∧ q ∈ V ∧ q ∉ F ∧ g p q)
      ∀ x ∈ T, ∀ y, y ∈ V → y ∉ F → R x y → R y x → y ∈ T)
    {x y : Cell} (hx : x ∈ T)
    (h : Relation.ReflTransGen (fun p q =>
      p ∈ V ∧ p ∉ F ∪ E ∧ q ∈ V ∧ q ∉ F ∪ E ∧ g p q) x y)
    (h' : Relation.ReflTransGen (fun p q =>
      p ∈ V ∧ p ∉ F ∪ E ∧ q ∈ V ∧ q ∉ F ∪ E ∧ g p q) y x) :
    y ∈ T ∧ Relation.ReflTransGen (fun p q =>
      p ∈ T ∧ p ∉ E ∧ q ∈ T ∧ q ∉ E ∧ g p q) x y := by
  let R := Relation.ReflTransGen (fun p q =>
      p ∈ V ∧ p ∉ F ∧ q ∈ V ∧ q ∉ F ∧ g p q)
  have mono : Relation.ReflTransGen (fun p q =>
      p ∈ V ∧ p ∉ F ∪ E ∧ q ∈ V ∧ q ∉ F ∪ E ∧ g p q) ≤ R := by
    apply Relation.ReflTransGen.mono
    rintro p q ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨h₁,fun h => h₂ (mem_union_left _ h),h₃,fun h => h₄ (mem_union_left _ h),h₅⟩
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | @tail z y h e ih =>
    have hy := hclosed x hx y e.2.2.1 (fun h => e.2.2.2.1 (mem_union_left _ h))
      (mono _ _ (h.tail e)) (mono _ _ h')
    obtain ⟨hz,hz'⟩ := ih (h'.head e)
    exact ⟨hy,hz'.tail ⟨hz,fun h => e.2.1 (mem_union_right _ h),
      hy,fun h => e.2.2.2.1 (mem_union_right _ h),e.2.2.2.2⟩⟩

/-- Minimize the sum of the size of a largest strongly connected component
and a penalty per deletion. Inside the minimizing component, each
additional deletion can disconnect at most a linear number of vertices. -/
theorem trim_component {V : Finset Cell} {n K : ℕ} {g : Cell → Cell → Prop}
    (hn : 0 < n) (hv : V.card ≤ n^2)
    (hh : ∀ E : Finset Cell, K*E.card ≤ n → ∃ C ⊆ V,
      V.card < 2*C.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
        Relation.ReflTransGen (fun p q => p ∈ V ∧ p ∉ E ∧ q ∈ V ∧ q ∉ E ∧ g p q) x y) :
    ∃ T ⊆ V, V.card < 2*T.card ∧ ∀ E : Finset Cell, ∃ C ⊆ T,
      T.card ≤ C.card + (2*K)*n*E.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
        Relation.ReflTransGen (fun p q => p ∈ T ∧ p ∉ E ∧ q ∈ T ∧ q ∉ E ∧ g p q) x y := by
  obtain ⟨C,hC⟩ := Classical.axiomOfChoice (choose_component V g)
  have large : ∀ F : Finset Cell, K*F.card ≤ n → V.card < 2*(C F).card := by
    intro F hf
    obtain ⟨D,hd,hs,he,hr⟩ := hh F hf
    have := (hC F).2.2.2.1 _ hd he hr
    omega
  let B := 2*K*n
  let cost := fun F : Finset Cell => (C F).card + B*F.card
  have hw : ∃ c, ∃ F, cost F = c := ⟨_,∅,rfl⟩
  obtain ⟨F,hF⟩ := Nat.find_spec hw
  have hmin : ∀ G, cost F ≤ cost G := by
    intro G
    exact hF.le.trans (Nat.find_min' hw ⟨G,rfl⟩)
  have hf : 2*K*F.card ≤ n := by
    have h := hmin ∅
    simp only [cost,card_empty,mul_zero,add_zero] at h
    have h₁ := card_le_card (hC ∅).1
    apply le_of_mul_le_mul_left _ hn
    calc
      n*(2*K*F.card) = B*F.card := by dsimp [B]; ring
      _ ≤ n*n := by rw [← sq]; omega
  have hl := large F (by rw [mul_assoc] at hf; omega)
  refine ⟨C F,(hC F).1,hl,?_⟩
  intro E
  change ∃ D ⊆ C F, (C F).card ≤ D.card + B*E.card ∧ _
  by_cases he : 2*K*E.card ≤ n
  · have hg : K*(F ∪ E).card ≤ n := by
      have h := Nat.mul_le_mul_left K (card_union_le F E)
      rw [Nat.mul_add] at h
      rw [mul_assoc] at hf he
      omega
    have hlg := large _ hg
    have hc := card_le_card (union_subset (hC F).1 (hC (F ∪ E)).1)
    have hci := card_union_add_card_inter (C F) (C (F ∪ E))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C F ∩ C (F ∪ E)).card by omega)
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    have hr := (hC (F ∪ E)).2.2.1
    have sub : C (F ∪ E) ⊆ C F := by
      intro y hy
      exact (stay_in_component (hC F).2.2.2.2 hx (hr x hx' y hy) (hr y hy x hx')).1
    refine ⟨C (F ∪ E),sub,?_,?_,?_⟩
    · have h := hmin (F ∪ E)
      dsimp only [cost] at h
      have h' := Nat.mul_le_mul_left B (card_union_le F E)
      rw [Nat.mul_add] at h'
      omega
    · exact fun p hp h => (hC (F ∪ E)).2.1 p hp (mem_union_right _ h)
    · intro p hp q hq
      exact (stay_in_component (hC F).2.2.2.2 (sub hp) (hr p hp q hq) (hr q hq p hp)).2
  · have hle : (C F).card ≤ B*E.card := by
      calc
        _ ≤ V.card := card_le_card (hC F).1
        _ ≤ n^2 := hv
        _ = n*n := sq n
        _ ≤ n*(2*K*E.card) := Nat.mul_le_mul_left _ (by omega)
        _ = B*E.card := by dsimp [B]; ring
    exact ⟨∅, by simp [hle]⟩

private theorem prepend_tile {n : ℕ} {m : Cell → Cell} {v : Cell} {P : List Cell}
    (hm : packing n m) (hv : onBoard n v) (hp : respectingPath n m P)
    (h₁ : v ∉ P) (h₂ : m v ∉ P)
    (hstep : ∀ w ∈ P.head?, adjacent (m v) w) :
    ∃ Q : List Cell, respectingPath n m Q ∧ P.length+1 ≤ Q.length ∧
      Q.head? = some v ∧ ∀ w ∈ Q, w = v ∨ w = m v ∨ w ∈ P := by
  obtain ⟨hboard,hnd,hchain,huse⟩ := hp
  obtain ⟨hmb,hinv,hor⟩ := hm v hv
  have hjoin := List.isChain_cons.mpr ⟨hstep,hchain⟩
  by_cases hfix : m v = v
  · rw [hfix] at hjoin
    refine ⟨v::P, ⟨?_, List.nodup_cons.mpr ⟨h₁,hnd⟩, hjoin, ?_⟩, le_rfl, rfl, ?_⟩
    · simpa [hv] using hboard
    · intro w hw hn
      rcases List.mem_cons.mp hw with rfl|hw
      · exact (hn hfix).elim
      · exact (huse _ hw hn).imp List.infix_cons List.infix_cons
    · intro w hw
      exact (List.mem_cons.mp hw).imp_right Or.inr
  · have hdom : adjacent v (m v) := hor.resolve_left hfix
    have hnd' : (v::m v::P).Nodup := by simp [Ne.symm hfix,h₁,h₂,hnd]
    have hpair : [v,m v] <:+: v::m v::P := ⟨[],P,rfl⟩
    refine ⟨v::m v::P, ⟨?_, hnd', List.isChain_cons_cons.mpr ⟨hdom,hjoin⟩, ?_⟩, ?_, rfl, ?_⟩
    · simpa [hv,hmb] using hboard
    · intro w hw hn
      simp only [List.mem_cons] at hw
      rcases hw with rfl|rfl|hw
      · exact Or.inl hpair
      · rw [hinv]; exact Or.inr hpair
      · exact (huse _ hw hn).imp (fun h => List.infix_cons (List.infix_cons h))
          (fun h => List.infix_cons (List.infix_cons h))
    · simp
    · simp

/-- Expand a chain of entries. A singleton contributes one cell and a
matched entry contributes both cells, with its forced edge traversed. -/
theorem expand_entries {n : ℕ} {m : Cell → Cell} (hm : packing n m) (L : List Cell)
    (hb : ∀ v ∈ L, onBoard n v)
    (hd : L.Pairwise (fun x y => x ≠ y ∧ m x ≠ y))
    (hc : L.IsChain (fun x y => adjacent (m x) y)) :
    ∃ P : List Cell, respectingPath n m P ∧ L.length ≤ P.length ∧
      P.head? = L.head? ∧ ∀ v ∈ P, v ∈ L ∨ m v ∈ L := by
  induction L with
  | nil => exact ⟨[], by simp [respectingPath]⟩
  | cons v L ih =>
    obtain ⟨hdv,hdl⟩ := List.pairwise_cons.mp hd
    obtain ⟨hcv,hcl⟩ := List.isChain_cons.mp hc
    obtain ⟨P,hp,hsize,hhead,hall⟩ :=
      ih (fun w hw => hb w (List.mem_cons_of_mem _ hw)) hdl hcl
    have hv := hb v (List.mem_cons_self ..)
    have f : v ∉ L := fun h => (hdv v h).1 rfl
    have g : m v ∉ L := fun h => (hdv _ h).2 rfl
    have f' : v ∉ P := fun h => (hall v h).elim f g
    have g' : m v ∉ P := by
      intro h
      have h' := (hall _ h).resolve_left g
      rw [(hm v hv).2.1] at h'
      exact f h'
    obtain ⟨Q,hq,hsize',hh,hall'⟩ :=
      prepend_tile hm hv hp f' g' (by rwa [hhead])
    refine ⟨Q,hq, (Nat.succ_le_succ hsize).trans hsize', hh, ?_⟩
    intro w hw
    rcases hall' w hw with rfl|rfl|hw'
    · exact Or.inl (List.mem_cons_self ..)
    · exact Or.inr (by rw [(hm v hv).2.1]; exact List.mem_cons_self ..)
    · exact (hall w hw').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- Extract the segment between the last entrance to level i+1 and
the first entrance to level i+2. Only the sources of the segment are
required to be at level i+1. -/
private theorem between_levels {T E : Finset Cell} {g : Cell → Cell → Prop}
    {C : ℕ → Finset Cell} {b : Cell → ℕ} {i : ℕ} {u v : Cell}
    (rise : ∀ x ∈ T, ∀ y ∈ T, g x y → b x < b y →
      b y = b x + 1 ∧ y ∈ C (b x))
    (hu : b u = 0) (hv : i+1 < b v)
    (h : Relation.ReflTransGen (fun p q => p ∈ T ∧ p ∉ E ∧ q ∈ T ∧ q ∉ E ∧ g p q) u v) :
    ∃ x ∈ C i, x ∉ E ∧ ∃ y ∈ C (i+1), Relation.ReflTransGen
      (fun p q => (p ∈ T ∧ p ∉ E ∧ b p = i+1) ∧ g p q) x y := by
  let R := Relation.ReflTransGen (fun p q => (p ∈ T ∧ p ∉ E ∧ b p = i+1) ∧ g p q)
  by_contra no
  suffices b v ≤ i ∨ (b v = i+1 ∧ ∃ x ∈ C i, x ∉ E ∧ R x v) by
    rcases this with h|⟨h,_⟩ <;> omega
  clear hv
  induction h with
  | refl => exact Or.inl (by omega)
  | @tail z v _ hz ih =>
    obtain ⟨hz,he,hv,hve,e⟩ := hz
    by_cases hl : b v ≤ i
    · exact Or.inl hl
    right
    rcases ih with h|⟨hb,x,hx,hne,hr⟩
    · obtain ⟨h₁,h₂⟩ := rise z hz v hv e (by omega)
      have heq : b z = i := by omega
      rw [heq] at h₂
      exact ⟨by omega,v,h₂,hve,.refl⟩
    · have hr' : R x v := hr.tail ⟨⟨hz,he,hb⟩,e⟩
      by_cases h : b z < b v
      · have hh := (rise z hz v hv e h).2
        rw [hb] at hh
        exact (no ⟨x,hx,hne,v,hh,hr'⟩).elim
      exact ⟨by omega,x,hx,hne,hr'⟩

private theorem link_levels {T : Finset Cell} {g : Cell → Cell → Prop}
    {C : ℕ → Finset Cell} {b : Cell → ℕ} {h K n : ℕ}
    (hh : ∀ E : Finset Cell, ∃ C ⊆ T,
      T.card ≤ C.card + K*n*E.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
        Relation.ReflTransGen (fun p q => p ∈ T ∧ p ∉ E ∧ q ∈ T ∧ q ∉ E ∧ g p q) x y)
    (rise : ∀ x ∈ T, ∀ y ∈ T, g x y → b x < b y →
      b y = b x + 1 ∧ y ∈ C (b x))
    (lo : K*n*h < (T.filter (fun p => b p = 0)).card)
    (hi : K*n*h < (T.filter (fun p => b p = h+1)).card) :
    ∀ i < h, ∀ E : Finset Cell, E.card ≤ h →
      ∃ x ∈ C i, x ∉ E ∧ ∃ y ∈ C (i+1), Relation.ReflTransGen
        (fun p q => (p ∈ T ∧ p ∉ E ∧ b p = i+1) ∧ g p q) x y := by
  intro i ih E he
  obtain ⟨D,hd,hs,_,hr⟩ := hh E
  have meet : ∀ j, K*n*h < (T.filter (fun p => b p = j)).card →
      ∃ z ∈ D, b z = j := by
    intro j hj
    let W := T.filter (fun p => b p = j)
    have hw : W ⊆ T := filter_subset _ _
    change K*n*h < W.card at hj
    have h₁ := card_le_card (union_subset hd hw)
    have h₂ := card_union_add_card_inter D W
    have h₃ := Nat.mul_le_mul_left (K*n) he
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D ∩ W).card by omega)
    exact ⟨z,(mem_inter.mp hz).1,(mem_filter.mp (mem_inter.mp hz).2).2⟩
  obtain ⟨x,hx,hx'⟩ := meet 0 lo
  obtain ⟨y,hy,hy'⟩ := meet (h+1) hi
  exact between_levels rise hx' (by rw [hy'];omega) (hr x hx y hy)

private theorem erase_loops {g : Cell → Cell → Prop} {P : Cell → Prop}
    {x y : Cell} (h : Relation.ReflTransGen (fun x y => P x ∧ g x y) x y) :
    ∃ L : List Cell, (L ++ [y]).head? = some x ∧ L.Nodup ∧
      (∀ z ∈ L, P z) ∧ (L ++ [y]).IsChain g := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp⟩
  | @head x z hx _ ih =>
    obtain ⟨L,hl,hd,hp,hg⟩ := ih
    by_cases h : x ∈ L
    · obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp h
      rw [List.append_assoc] at hg
      refine ⟨x::B,rfl,(List.nodup_append.mp hd).2.1,?_,(List.isChain_append.mp hg).2.1⟩
      exact fun a ha => hp a (List.mem_append.mpr (Or.inr ha))
    · refine ⟨x::L,rfl,List.nodup_cons.mpr ⟨h,hd⟩,?_,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro hx.1 hp
      · apply hg.cons
        rw [hl]
        simpa using hx.2

private theorem follow_chain {g : Cell → Cell → Prop} {P : Cell → Prop}
    {x y : Cell} {L : List Cell} (h : (x::L).IsChain g)
    (hp : ∀ z ∈ x::L, P z) (hy : y ∈ x::L) :
    Relation.ReflTransGen (fun x y => P x ∧ g x y) x y := by
  induction L generalizing x with
  | nil =>
    have : y = x := by simpa using hy
    subst y
    exact .refl
  | cons z L ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact .refl
    · obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
      obtain ⟨c,d⟩ := List.forall_mem_cons.mp hp
      exact (ih b d hy).head ⟨c,a⟩

/-- Reserve h entries at the start of the cyclic order. A crossing still
exists avoiding them. Reach its source along the unused suffix, erase
loops in that continuation and restore the reserved prefix. -/
private theorem one_level {T : Finset Cell} {g : Cell → Cell → Prop}
    {C : ℕ → Finset Cell} {b : Cell → ℕ} {h : ℕ}
    (hh : 0 < h) (rims : ∀ i ≤ h, (∀ p ∈ C i, p ∈ T ∧ b p = i+1) ∧
      ∀ x ∈ C i, ∃ L : List Cell, L.head? = some x ∧ L.Nodup ∧
        L.toFinset = C i ∧ L.IsChain g)
    (link : ∀ i < h, ∀ E : Finset Cell, E.card ≤ h →
      ∃ x ∈ C i, x ∉ E ∧ ∃ y ∈ C (i+1), Relation.ReflTransGen
        (fun p q => (p ∈ T ∧ p ∉ E ∧ b p = i+1) ∧ g p q) x y)
    {i : ℕ} (hi : i < h) {x : Cell} (hx : x ∈ C i) :
    ∃ y ∈ C (i+1), ∃ A : List Cell,
      A.head? = some x ∧ A.Nodup ∧ h ≤ A.length ∧
      (∀ p ∈ A, p ∈ T ∧ b p = i+1) ∧ (A ++ [y]).IsChain g := by
  obtain ⟨hc,hl⟩ := rims i hi.le
  obtain ⟨L,hxL,hd,hL,hg⟩ := hl _ hx
  let S := L.take h
  let E := S.toFinset
  have hs : S.length = min h L.length := List.length_take
  obtain ⟨v,hv,hve,y,hy,vr⟩ := link i hi E (S.toFinset_card_le.trans (by omega))
  have hvL : v ∈ L := List.mem_toFinset.mp (hL.symm ▸ hv)
  have hvs : v ∉ S := fun hv' => hve (List.mem_toFinset.mpr hv')
  have eq : S ++ L.drop h = L := List.take_append_drop h L
  have hvd : v ∈ L.drop h := by
    rw [← eq] at hvL
    exact (List.mem_append.mp hvL).resolve_left hvs
  obtain ⟨z,R,hr⟩ := List.exists_cons_of_ne_nil
    (show L.drop h ≠ [] from fun h => by rw [h] at hvd; simp at hvd)
  have hlen : S.length = h := by
    have hl' := congrArg List.length hr
    rw [List.length_drop,List.length_cons] at hl'
    omega
  rw [hr] at eq hvd
  rw [← eq] at hd hg hL
  obtain ⟨hd₁,hd₂,hdis⟩ := List.nodup_append.mp hd
  obtain ⟨hg₁,hg₂,hstep⟩ := List.isChain_append.mp hg
  have hall : ∀ p ∈ S ++ z :: R, p ∈ T ∧ b p = i+1 := by
    intro p hp
    exact hc _ (hL ▸ List.mem_toFinset.mpr hp)
  let P := fun p => p ∈ T ∧ p ∉ E ∧ b p = i+1
  have hp : ∀ p ∈ z::R, P p := by
    intro p hp
    obtain ⟨ht,hb⟩ := hall _ (List.mem_append.mpr (Or.inr hp))
    exact ⟨ht,fun e => hdis _ (List.mem_toFinset.mp e) _ hp rfl,hb⟩
  obtain ⟨Q,hq,dq,pq,gq⟩ := erase_loops (P := P) ((follow_chain hg₂ hp hvd).trans vr)
  refine ⟨y,hy,S ++ Q,?_,?_,by simp [hlen],?_,?_⟩
  · have hs' : S.head? = some x := by simp [S,List.head?_take,hh.ne',hxL]
    simp [List.head?_append,hs']
  · refine List.nodup_append.mpr ⟨hd₁,dq,?_⟩
    rintro p h q h' rfl
    exact (pq p h').2.1 (List.mem_toFinset.mpr h)
  · intro p h
    rcases List.mem_append.mp h with h|h
    · exact hall _ (List.mem_append.mpr (Or.inl h))
    · exact ⟨(pq p h).1,(pq p h).2.2⟩
  · rw [List.append_assoc]
    apply hg₁.append gq
    rw [hq]
    exact hstep

private theorem join_levels {T : Finset Cell} {g : Cell → Cell → Prop}
    {C : ℕ → Finset Cell} {b : Cell → ℕ} {h : ℕ}
    (hh : 0 < h) (rims : ∀ i ≤ h, (∀ p ∈ C i, p ∈ T ∧ b p = i+1) ∧
      ∀ x ∈ C i, ∃ L : List Cell, L.head? = some x ∧ L.Nodup ∧
        L.toFinset = C i ∧ L.IsChain g)
    (link : ∀ i < h, ∀ E : Finset Cell, E.card ≤ h →
      ∃ x ∈ C i, x ∉ E ∧ ∃ y ∈ C (i+1), Relation.ReflTransGen
        (fun p q => (p ∈ T ∧ p ∉ E ∧ b p = i+1) ∧ g p q) x y)
    (d i : ℕ) (he : i+d = h) {x : Cell} (hx : x ∈ C i) :
    ∃ A : List Cell, A.head? = some x ∧ A.Nodup ∧ d*h ≤ A.length ∧
      (∀ p ∈ A, p ∈ T ∧ i+1 ≤ b p) ∧ A.IsChain g := by
  induction d generalizing i x with
  | zero =>
    obtain ⟨ht,hb⟩ := (rims i (by omega)).1 x hx
    exact ⟨[x],by simp [ht,hb]⟩
  | succ d ih =>
    obtain ⟨y,hy,A,ha,da,sa,pa,ga⟩ := one_level hh rims link (by omega : i < h) hx
    obtain ⟨B,hb,db,sb,pb,gb⟩ := ih (i+1) (by omega) hy
    refine ⟨A ++ B, by simp [List.head?_append,ha], ?_, ?_, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨da,db,?_⟩
      rintro p hp q hq rfl
      have := (pa p hp).2
      have := (pb p hq).2
      omega
    · rw [List.length_append,Nat.succ_mul]
      omega
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact ⟨(pa p h).1,(pa p h).2.ge⟩
      · exact ⟨(pb p h).1,(Nat.le_succ _).trans (pb p h).2⟩
    · obtain ⟨a,_,c⟩ := List.isChain_append.mp ga
      apply a.append gb
      rw [hb]
      exact c

private theorem start_cycle_at {W : Finset Cell} {g : Cell → Cell → Prop}
    (hw : ∃ L : List Cell, L.Nodup ∧ L.toFinset = W ∧ (L ++ L).IsChain g) :
    ∀ x ∈ W, ∃ L : List Cell, L.head? = some x ∧ L.Nodup ∧
      L.toFinset = W ∧ L.IsChain g := by
  obtain ⟨L,hd,rfl,hg⟩ := hw
  intro x hx
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hx)
  refine ⟨(x::B) ++ A,rfl,List.nodup_append_comm.mp hd,?_,?_⟩
  · rw [List.toFinset_append,List.toFinset_append,union_comm]
  · have h : (A ++ (((x::B) ++ A) ++ (x::B))).IsChain g := by
      simpa only [List.append_assoc] using hg
    exact (List.isChain_append.mp (List.isChain_append.mp h).2.1).1

/-- The connectivity bound supplies all connectors between the nested
orders. A choice of at most one end per matched pair permits expansion. -/
theorem traverse {T : Finset Cell} {n K h : ℕ} {m : Cell → Cell}
    (hm : packing n m) (hs : ∀ p ∈ T, onBoard n p ∧ (m p ∈ T → m p = p))
    (hh : 0 < h)
    (hc : ∀ E : Finset Cell, ∃ C ⊆ T,
      T.card ≤ C.card + K*n*E.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
        Relation.ReflTransGen (fun p q => p ∈ T ∧ p ∉ E ∧ q ∈ T ∧ q ∉ E ∧ adjacent (m p) q) x y)
    (hy : ∃ (b : Cell → ℕ) (C : ℕ → Finset Cell),
      K*n*h < (T.filter (fun p => b p = 0)).card ∧
      K*n*h < (T.filter (fun p => b p = h+1)).card ∧
      (∀ i ≤ h, (∀ p ∈ C i, p ∈ T ∧ b p = i+1) ∧
        ∃ L : List Cell, L.Nodup ∧ L.toFinset = C i ∧ (L ++ L).IsChain (fun p q => adjacent (m p) q)) ∧
      (∀ x ∈ T, ∀ y ∈ T, adjacent (m x) y → b x < b y →
        b y = b x + 1 ∧ y ∈ C (b x))) :
    ∃ P : List Cell, respectingPath n m P ∧ h^2 ≤ P.length := by
  obtain ⟨b,C,lo,hi,rims,rise⟩ := hy
  have link := link_levels (g := fun p q => adjacent (m p) q) hc rise lo hi
  obtain ⟨x,hx,_⟩ := link 0 hh ∅ (by simp)
  obtain ⟨A,_,hd,hsize,ht,hg⟩ :=
    join_levels (g := fun p q => adjacent (m p) q) hh
      (fun i hi => ⟨(rims i hi).1,start_cycle_at (rims i hi).2⟩) link h 0 (by omega) hx
  have ha : ∀ p ∈ A, p ∈ T := fun p hp => (ht p hp).1
  have hpair : A.Pairwise (fun x y => x ≠ y ∧ m x ≠ y) := by
    apply (List.nodup_iff_pairwise_ne.mp hd).imp_of_mem
    intro p q hp hq h
    refine ⟨h,?_⟩
    intro eq
    have he := (hs p (ha p hp)).2 (eq.symm ▸ ha q hq)
    exact h (he.symm.trans eq)
  obtain ⟨P,hp,hp',_⟩ := expand_entries hm A (fun p h => (hs p (ha p h)).1) hpair hg
  exact ⟨P,hp,by rw [sq]; exact hsize.trans hp'⟩

/-- A level can be gained only by arriving at the prescribed shore.
The potential counts completed crossings, then progress on the next. -/
private theorem crossing_cost {n t : ℕ} {m : Cell → Cell} {V : Finset Cell}
    {s b : Cell → ℕ} (hm : packing n m) (hb : ∀ p ∈ V, onBoard n p)
    (hs : ∀ p q, adjacent p q → s p ≤ s q + 1 ∧ s q ≤ s p + 1)
    (ht : ∀ p ∈ V, s p ≤ t)
    (he : ∀ p ∈ V, ∀ q ∈ V, adjacent (m p) q → b p < b q →
      b q = b p + 1 ∧ s q = if b p % 2 = 0 then t else 0) :
    let f := fun p : Cell => b p * t + (if b p % 2 = 0 then s p else t - s p)
    ∀ p ∈ V, ∀ q ∈ V, adjacent (m p) q → f q ≤ f p + 2 := by
  intro f p hp q hq a
  have h₁ := ht p hp
  have h₂ := ht q hq
  have hd : s p ≤ s q + 2 ∧ s q ≤ s p + 2 := by
    obtain ⟨u,v⟩ := hs _ _ a
    rcases (hm p (hb p hp)).2.2 with h|h
    · rw [h] at u v
      omega
    · obtain ⟨u',v'⟩ := hs _ _ h
      omega
  dsimp only [f]
  rcases lt_trichotomy (b p) (b q) with h|h|h
  · obtain ⟨h₃,h₄⟩ := he p hp q hq a h
    rw [h₃,Nat.succ_mul]
    split_ifs at * <;> omega
  · rw [h]
    split <;> omega
  · have h₃ := Nat.mul_le_mul_right t (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h₃
    split_ifs <;> omega

private theorem bound_potential {V : Finset Cell} {g : Cell → Cell → Prop}
    {x y : Cell} {f : Cell → ℕ}
    (hf : ∀ p ∈ V, ∀ q ∈ V, g p q → f q ≤ f p + 2)
    {L : List Cell} (hh : (L ++ [y]).head? = some x)
    (hp : ∀ p ∈ L, p ∈ V)
    (hg : (L ++ [y]).IsChain (fun p q => q ∈ V ∧ g p q)) :
    f y ≤ f x + 2*L.length := by
  induction L generalizing x with
  | nil =>
    have : y = x := by simpa using hh
    simp [this]
  | cons z L ih =>
    have : z = x := by simpa using hh
    subst z
    obtain ⟨hx,hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨ha,hg⟩ := List.isChain_cons.mp hg
    have hn : (L ++ [y]).head? ≠ none := by simp
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨hv₁,hv₂⟩ := ha v hv
    have st := hf _ hx _ hv₁ hv₂
    have ht := ih hv hp hg
    rw [List.length_cons]
    omega

theorem alternate_crossings {n K : ℕ} {m : Cell → Cell} {V : Finset Cell}
    (hm : packing n m) (hs : ∀ p ∈ V, onBoard n p ∧ (m p ∈ V → m p = p))
    (cross : ∃ (h t : ℕ) (s b : Cell → ℕ), n ≤ K*h ∧ n ≤ K*t ∧
    (∀ p q, adjacent p q → s p ≤ s q + 1 ∧ s q ≤ s p + 1) ∧
    (∀ p ∈ V, s p ≤ t) ∧
    (∀ p ∈ V, ∀ q ∈ V, adjacent (m p) q → b p < b q →
      b q = b p + 1 ∧ s q = if b p % 2 = 0 then t else 0) ∧
    ∃ x ∈ V, ∃ y ∈ V, b x = 0 ∧ s x = 0 ∧ h ≤ b y ∧
      Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ adjacent (m p) q) x y) :
    ∃ P : List Cell, respectingPath n m P ∧ n^2 ≤ (2*K^2)*P.length := by
  obtain ⟨h,t,s,b,nh,nt,hd,hs',he,x,_,y,_,hx,hx',hy,r⟩ := cross
  let f := fun p : Cell => b p * t + (if b p % 2 = 0 then s p else t - s p)
  have cost : ∀ p ∈ V, ∀ q ∈ V, adjacent (m p) q → f q ≤ f p + 2 :=
    crossing_cost hm (fun p hp => (hs p hp).1) hd hs' he
  obtain ⟨L,hl,dl,pl,gl⟩ := erase_loops (P := fun p => p ∈ V)
    (g := fun p q => q ∈ V ∧ adjacent (m p) q) r
  have hval := bound_potential (g := fun p q => adjacent (m p) q) cost hl pl gl
  have h₁ : f x = 0 := by simp [f,hx,hx']
  have h₂ : h*t ≤ f y := (Nat.mul_le_mul_right t hy).trans (Nat.le_add_right _ _)
  have hpair : L.Pairwise (fun p q => p ≠ q ∧ m p ≠ q) := by
    apply (List.nodup_iff_pairwise_ne.mp dl).imp_of_mem
    intro p q hp hq h
    refine ⟨h,?_⟩
    intro eq
    exact h (((hs p (pl p hp)).2 (eq.symm ▸ pl q hq)).symm.trans eq)
  obtain ⟨P,hp,ls,_⟩ := expand_entries hm L (fun p h => (hs p (pl p h)).1)
    hpair ((List.isChain_append.mp gl).1.imp (fun _ _ h => h.2))
  refine ⟨P,hp,?_⟩
  calc
    n^2 = n*n := sq n
    _ ≤ K*h*(K*t) := Nat.mul_le_mul nh nt
    _ = K^2*(h*t) := by ring
    _ ≤ K^2*(2*P.length) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*K^2*P.length := by ring

/-- Selection question for the entry graph. Retain at most one end of
each domino and seek either resilience to deletions or a sequence of
cuts whose forward crossings alternate between distant shores.
In the second alternative s is a unit Lipschitz coordinate and b
labels the cuts. Only reachability between two levels is asked for. -/
def H1 : Prop :=
  ∃ K N : ℕ, 0 < K ∧ ∀ (n : ℕ) (m : Cell → Cell), N ≤ n → packing n m →
    (∀ E : Finset Cell, 100*E.card ≤ n →
      ∃ C : Finset Cell, n^2 < 2*C.card ∧ (∀ p ∈ C, onBoard n p ∧ p ∉ E) ∧
        ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen
          (fun p q => p ∉ E ∧ q ∉ E ∧ onBoard n p ∧ onBoard n q ∧ adjacent (m p) q) x y) →
    ∃ V : Finset Cell, (∀ p ∈ V, onBoard n p ∧ (m p ∈ V → m p = p)) ∧
      ((∀ E : Finset Cell, K*E.card ≤ n → ∃ C ⊆ V,
        V.card < 2*C.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
          Relation.ReflTransGen (fun p q => p ∈ V ∧ p ∉ E ∧ q ∈ V ∧ q ∉ E ∧ adjacent (m p) q) x y) ∨
       (∃ (h t : ℕ) (s b : Cell → ℕ), n ≤ K*h ∧ n ≤ K*t ∧
         (∀ p q, adjacent p q → s p ≤ s q + 1 ∧ s q ≤ s p + 1) ∧
         (∀ p ∈ V, s p ≤ t) ∧
         (∀ p ∈ V, ∀ q ∈ V, adjacent (m p) q → b p < b q →
           b q = b p + 1 ∧ s q = if b p % 2 = 0 then t else 0) ∧
         ∃ x ∈ V, ∃ y ∈ V, b x = 0 ∧ s x = 0 ∧ h ≤ b y ∧
           Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ adjacent (m p) q) x y))

/-- Nested directed cycles in the graph of a fixed choice of entries.
We require many entries in the exterior at level zero
and in the innermost region at level h+1. Every upward move enters a
cycle at the next level. The doubled list includes the closing edge. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ D N : ℕ, ∀ (n : ℕ) (m : Cell → Cell) (T : Finset Cell),
    N ≤ n → packing n m → (∀ p ∈ T, onBoard n p ∧ (m p ∈ T → m p = p)) →
    n^2 ≤ 36*K^2*T.card →
    (∀ E : Finset Cell, ∃ C ⊆ T,
      T.card ≤ C.card + K*n*E.card ∧ (∀ x ∈ C, x ∉ E) ∧ ∀ x ∈ C, ∀ y ∈ C,
        Relation.ReflTransGen (fun p q => p ∈ T ∧ p ∉ E ∧ q ∈ T ∧ q ∉ E ∧ adjacent (m p) q) x y) →
    ∃ h : ℕ, 0 < h ∧ n ≤ D*h ∧ ∃ (b : Cell → ℕ) (C : ℕ → Finset Cell),
      K*n*h < (T.filter (fun p => b p = 0)).card ∧
      K*n*h < (T.filter (fun p => b p = h+1)).card ∧
      (∀ i ≤ h, (∀ p ∈ C i, p ∈ T ∧ b p = i+1) ∧
        ∃ L : List Cell, L.Nodup ∧ L.toFinset = C i ∧ (L ++ L).IsChain (fun p q => adjacent (m p) q)) ∧
      (∀ x ∈ T, ∀ y ∈ T, adjacent (m x) y → b x < b y →
        b y = b x + 1 ∧ y ∈ C (b x))

theorem main : H1 → H2 → OMA.R_mo_509392_R2.H2 := by
  intro select cycles
  unfold H1 at select
  unfold H2 at cycles
  obtain ⟨K,N,hK,sel⟩ := select
  obtain ⟨D,J,cyc⟩ := cycles (2*K) (by omega)
  unfold OMA.R_mo_509392_R2.H2
  refine ⟨10^15, le_rfl, D^2 + 2*K^2, max 1000 (max N J), ?_⟩
  intro n m hn hm small
  have hn' : 1000 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  have robust : ∀ E : Finset Cell, 100*E.card ≤ n →
      ∃ C : Finset Cell, n^2 < 2*C.card ∧ (∀ p ∈ C, onBoard n p ∧ p ∉ E) ∧
        ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen
          (fun p q => p ∉ E ∧ q ∉ E ∧ onBoard n p ∧ onBoard n q ∧ adjacent (m p) q) x y := by
    apply robust_of_cut hn'
    intro A E ha h₁ h₂ he hc
    have h := small (0,0) n hn₀ (patch_of_cut hn' hm ha h₁ h₂ he hc)
    norm_num at h
    omega
  obtain ⟨V,hV,hw⟩ := sel n m (by omega) hm robust
  have hv : ∀ p ∈ V, onBoard n p := fun p hp => (hV p hp).1
  rcases hw with hw|hw
  case inr =>
    obtain ⟨P,hp,hl⟩ := alternate_crossings hm hV hw
    exact ⟨P,hp,hl.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩
  have area := area_of_width hn₀ hm hv hw
  have size : V.card ≤ n^2 := by
    have sub : V ⊆ range n ×ˢ range n := by
      intro p hp
      exact mem_product.mpr ⟨mem_range.mpr (hv p hp).1,mem_range.mpr (hv p hp).2⟩
    simpa only [card_product,card_range,sq] using card_le_card sub
  obtain ⟨T,sub,ht,loss⟩ := trim_component (g := fun p q => adjacent (m p) q) hn₀ size hw
  have orient : ∀ p ∈ T, onBoard n p ∧ (m p ∈ T → m p = p) := by
    intro p hp
    exact ⟨hv _ (sub hp),fun h => (hV _ (sub hp)).2 (sub h)⟩
  have ht' : n^2 ≤ 36*(2*K)^2*T.card := by
    calc
      _ ≤ 72*K^2*V.card := area
      _ ≤ 72*K^2*(2*T.card) := Nat.mul_le_mul_left _ ht.le
      _ = 36*(2*K)^2*T.card := by ring
  obtain ⟨h,hh,hd,hy⟩ := cyc n m T (by omega) hm orient ht' loss
  obtain ⟨P,hp,hl⟩ := traverse hm orient hh loss hy
  refine ⟨P,hp,?_⟩
  calc
    n^2 ≤ (D*h)^2 := Nat.pow_le_pow_left hd _
    _ = D^2*h^2 := mul_pow _ _ _
    _ ≤ D^2*P.length := Nat.mul_le_mul_left _ hl
    _ ≤ (D^2+2*K^2)*P.length := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end OMA.R_mo_509392_R2_H2_R1
