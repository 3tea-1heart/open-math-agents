import OMAReductions.R_arxiv_2204_04299_R2_H1_R1_H2_R1

-- Credit: @amp2600
-- Ordered regular graphs in @bigdegenenergy's reduction of arXiv:2204.04299.
namespace OrderedRegular

open Finset
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def OrderRule (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v x y, u < v → x < y → u ≠ y → v ≠ x →
    G.Adj u x → G.Adj v y → G.Adj u y ∨ G.Adj v x

noncomputable def N (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (G.neighborSet x).toFinite.toFinset

@[simp] lemma memN {x y : Fin n} : y ∈ N G x ↔ G.Adj x y := by
  simp [N]

def Reg (G : SimpleGraph (Fin n)) (k : ℕ) := ∀ x, (N G x).card = k

lemma reg (h : ∀ v, (G.neighborSet v).ncard = k) : Reg G k := by
  intro x
  exact (Set.ncard_eq_toFinset_card (G.neighborSet x)).symm.trans (h x)

noncomputable def arcs (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  S.biUnion fun x => (N G x).image fun y => (x,y)

@[simp] lemma mem_arcs {S : Finset (Fin n)} {x y : Fin n} :
    (x,y) ∈ arcs G S ↔ x ∈ S ∧ G.Adj x y := by
  simp [arcs]

lemma arcs_card (r : Reg G k) (S : Finset (Fin n)) :
    (arcs G S).card = S.card * k := by
  unfold arcs
  rw [card_biUnion]
  · have hi (x : Fin n) : Function.Injective (fun y : Fin n => (x,y)) := fun a b h => congrArg Prod.snd h
    simp [card_image_of_injective _ (hi _), r _]
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, h⟩ := mem_image.mp hq
    exact hab (congrArg Prod.fst h.symm)

/-- Count oriented edges, keeping the equality case for a saturated cut. -/
lemma cut (hk : 0 < k) (r : Reg G k) (S T : Finset (Fin n))
    (fwd : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ T) :
    S.card ≤ T.card ∧ (S.card = T.card → ∀ y ∈ T, ∀ x, G.Adj y x → x ∈ S) := by
  let R := (arcs G S).image Prod.swap
  have size : R.card = S.card * k := by
    unfold R; rw [card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.swap h), arcs_card r]
  have incl : R ⊆ arcs G T := by
    intro p hp
    obtain ⟨⟨x,y⟩, hm, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, h⟩ := mem_arcs.mp hm
    exact mem_arcs.mpr ⟨fwd x hx y h, h.symm⟩
  constructor
  · have h := card_le_card incl
    rw [size, arcs_card r] at h
    exact Nat.le_of_mul_le_mul_right h hk
  intro eq y hy x h
  have he : R = arcs G T := eq_of_subset_of_card_le incl (by rw [size, arcs_card r, eq])
  have hm : (y,x) ∈ R := he.symm ▸ mem_arcs.mpr ⟨hy, h⟩
  obtain ⟨⟨a,b⟩, ha, hab⟩ := mem_image.mp hm
  have : a = x := congrArg Prod.snd hab
  exact this ▸ (mem_arcs.mp ha).1


lemma band_lt (hk : 0 < k) (r : Reg G k) (ord : OrderRule G) (x y : Fin n)
    (xy : x < y) (e : G.Adj x y) :
    x.val + y.val + 1 ≤ n + 2 * k ∧ n ≤ x.val + y.val + 1 + 2 * k := by
  have xy' := Fin.lt_def.mp xy
  constructor
  · have count := (cut hk r (Iic x \ N G y) (Ioi y ∪ insert x (N G x)) (by
      intro u hu v h
      obtain ⟨up, un⟩ := mem_sdiff.mp hu
      have ux : u < x := lt_of_le_of_ne (mem_Iic.mp up) (by
        intro he; subst u; exact un (memN.mpr e.symm))
      by_cases hv : y < v
      · exact mem_union_left _ (mem_Ioi.mpr hv)
      apply mem_union_right
      by_cases vx : v = x
      · exact mem_insert.mpr (.inl vx)
      have vy : v < y := lt_of_le_of_ne (le_of_not_gt hv) (by
        intro he; subst v; exact un (memN.mpr h.symm))
      rcases ord u x v y ux vy (ux.trans xy).ne (Ne.symm vx) h e with hu' | hv'
      · exact (un (memN.mpr hu'.symm)).elim
      exact mem_insert.mpr (.inr (memN.mpr hv')))).1
    have a := le_card_sdiff (N G y) (Iic x)
    have b := card_union_le (Ioi y) (insert x (N G x))
    have c := card_insert_le x (N G x)
    rw [Fin.card_Iic, r y] at a
    rw [Fin.card_Ioi] at b
    rw [r x] at c
    omega
  have count := (cut hk r (Ici x \ insert y (N G y)) (Iio y ∪ N G x) (by
    intro u hu v h
    obtain ⟨up, un⟩ := mem_sdiff.mp hu
    simp only [mem_insert, memN, not_or] at un
    have xu : x < u := lt_of_le_of_ne (mem_Ici.mp up) (by
      intro he; subst u; exact un.2 e.symm)
    by_cases hv : v < y
    · exact mem_union_left _ (mem_Iio.mpr hv)
    have yv : y < v := lt_of_le_of_ne (le_of_not_gt hv) (by
      intro he; subst v; exact un.2 h.symm)
    rcases ord x u y v xu yv (xy.trans yv).ne un.1 e h with hv' | hu'
    · exact mem_union_right _ (memN.mpr hv')
    exact (un.2 hu'.symm).elim)).1
  have a := le_card_sdiff (insert y (N G y)) (Ici x)
  have b := card_union_le (Iio y) (N G x)
  have c := card_insert_le y (N G y)
  rw [Fin.card_Ici] at a
  rw [Fin.card_Iio, r x] at b
  rw [r y] at c
  omega

lemma prefixBound (r : Reg G k) (ord : OrderRule G) (u v : Fin n) (uv : u < v) (t : Fin n) :
    {x | G.Adj u x ∧ x ≠ v ∧ x ≤ t}.ncard ≤ {x | G.Adj v x ∧ x ≠ u ∧ x ≤ t}.ncard := by
  let A := (N G u).erase v
  let B := (N G v).erase u
  have eq : A.card = B.card := by
    unfold A B
    by_cases h : G.Adj u v
    · rw [card_erase_of_mem (memN.mpr h), card_erase_of_mem (memN.mpr h.symm), r u, r v]
    · have hn : ¬ G.Adj v u := fun a => h a.symm
      simp [erase_eq_of_notMem (mt memN.mp h), erase_eq_of_notMem (mt memN.mp hn), r _]
  have cut_eq (a b : Fin n) :
      {x | G.Adj a x ∧ x ≠ b ∧ x ≤ t}.ncard = ((N G a).erase b ∩ Iic t).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_assoc, and_comm]
  rw [cut_eq, cut_eq]
  change (A ∩ Iic t).card ≤ (B ∩ Iic t).card
  by_cases h : A ∩ Iic t ⊆ B ∩ Iic t
  · exact card_le_card h
  obtain ⟨x, hx, nx⟩ := not_subset.mp h
  simp only [A, B, mem_inter, mem_erase, memN, mem_Iic] at hx nx
  have inc : B \ Iic t ⊆ A \ Iic t := by
    intro y hy
    simp only [B, mem_sdiff, mem_erase, memN, mem_Iic] at hy
    have xy := hx.2.trans_lt (lt_of_not_ge hy.2)
    rcases ord u v x y uv xy hy.1.1.symm hx.1.1.symm hx.1.2 hy.1.2 with uy | vx
    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy.1.2.ne.symm, memN.mpr uy⟩, mt mem_Iic.mp hy.2⟩
    exact (nx ⟨⟨hx.1.2.ne.symm, vx⟩, hx.2⟩).elim
  have := card_le_card inc
  have := card_sdiff_add_card_inter A (Iic t)
  have := card_sdiff_add_card_inter B (Iic t)
  omega


lemma triangle (r : Reg G k) (ord : OrderRule G) (ev : Even n) (nc : ¬ G.Colorable 2) :
    ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x := by
  classical
  by_contra nt
  have apart {a b c} (ab : G.Adj a b) (ac : G.Adj a c) : ¬ G.Adj b c :=
    fun bc => nt ⟨a,b,c,ab,bc,ac.symm⟩
  have mixed : ∃ v a b : Fin n, a < v ∧ v < b ∧ G.Adj v a ∧ G.Adj v b := by
    by_contra no
    apply nc
    let up (v : Fin n) := ∃ b, v < b ∧ G.Adj v b
    have diff (x y : Fin n) (e : G.Adj x y) (lt : x < y) : up x ∧ ¬up y := by
      refine ⟨⟨y,lt,e⟩, ?_⟩
      rintro ⟨z,yz,h⟩
      exact no ⟨y,x,z,lt,yz,e.symm,h⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => if up x then (0 : Fin 2) else 1) ?_⟩
    intro x y e
    rcases lt_or_gt_of_ne e.ne with xy | yx
    · obtain ⟨a,b⟩ := diff x y e xy
      simp [a,b]
    obtain ⟨a,b⟩ := diff y x e.symm yx
    simp [a,b]
  obtain ⟨v,a,b,av,vb,va,ve⟩ := mixed
  have hk : 0 < k := by rw [← r v]; exact card_pos.mpr ⟨a,memN.mpr va⟩
  have left (x y : Fin n) (xv : x < v) (yv : y < v) (e : G.Adj x y) :
      G.Adj x b ∨ G.Adj v y :=
    ord x v y b xv (yv.trans vb) (xv.trans vb).ne yv.ne.symm e ve
  have right (x y : Fin n) (vx : v < x) (vy : v < y) (e : G.Adj x y) :
      G.Adj x a ∨ G.Adj v y := by
    rcases ord a y v x (av.trans vy) vx (av.trans vx).ne vy.ne.symm va.symm e.symm with h | h
    · exact .inl h.symm
    exact .inr h.symm
  have noL (x y : Fin n) (xv : x < v) (yv : y < v) (e : G.Adj x y) : False := by
    rcases left x y xv yv e with xb | vy <;> rcases left y x yv xv e.symm with yb | vx
    · exact apart xb.symm yb.symm e
    · exact apart vx ve xb
    · exact apart vy ve yb
    exact apart vx vy e
  have noR (x y : Fin n) (vx : v < x) (vy : v < y) (e : G.Adj x y) : False := by
    rcases right x y vx vy e with xa | uy <;> rcases right y x vy vx e.symm with ya | ux
    · exact apart xa.symm ya.symm e
    · exact apart ux va xa
    · exact apart uy va ya
    exact apart ux uy e
  have l := cut hk r (Iio v) (Ici v) (by
    intro x hx y e
    exact mem_Ici.mpr (le_of_not_gt fun yv => noL x y (mem_Iio.mp hx) yv e))
  have u := cut hk r (Ioi v) (Iic v) (by
    intro x hx y e
    exact mem_Iic.mpr (le_of_not_gt fun vy => noR x y (mem_Ioi.mp hx) vy e))
  have L := lt_of_le_of_ne l.1 (fun eq =>
    vb.not_gt (mem_Iio.mp (l.2 eq v (mem_Ici.mpr le_rfl) b ve)))
  have U := lt_of_le_of_ne u.1 (fun eq =>
    av.not_gt (mem_Ioi.mp (u.2 eq v (mem_Iic.mpr le_rfl) a va)))
  rw [Fin.card_Iio, Fin.card_Ici] at L
  rw [Fin.card_Ioi, Fin.card_Iic] at U
  obtain ⟨m, hm⟩ := ev
  omega

end OrderedRegular

open OrderedRegular

theorem OMA.solution : OMA.R_arxiv_2204_04299_R2_H1_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k hk W r o x y e
    change x.val + y.val + 1 ≤ n + 2 * k ∧ n ≤ x.val + y.val + 1 + 2 * k
    rcases lt_or_gt_of_ne e.ne with h | h
    · exact band_lt hk (reg r) o x y h e
    rw [Nat.add_comm x.val y.val]
    exact band_lt hk (reg r) o y x h e.symm
  · intro n k W r o u v uv t
    exact prefixBound (reg r) o u v uv t
  intro n k ev W r o nc
  exact triangle (reg r) o ev nc
