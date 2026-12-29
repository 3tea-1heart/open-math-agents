import OMAStatements.S_oeis_a227036

/-!
The alternating diagonal subdivision gives the two child edges of every
parent edge. The even endpoint and its incidence ray recover the parent.
Missing ports around a parent square lift dual paths to the new grid.
The same local subdivision gives a finite recurrence for enclosed squares.
-/

namespace OMA.S_oeis_a227036

open OMA.S_oeis_a227036 renaming dragonEdges → DE, dragonTurns → DT, stepEdge → SE, traceEdges → TE, GridEdge → GE, IsExterior → EX, DualAdj → DA, dragonPerimeter → DP, side1 → s₁, side2 → s₂
open Relation renaming ReflTransGen → RT
open Prod renaming ext → pairEq
open Bool renaming eq_false_of_not_eq_true → eqF
open Function renaming Injective → Inj
open List renaming length_cons → lenCons, length_reverse → lenRev, length_append → lenApp
open Nat renaming strong_induction_on → strong

alias subNeg := sub_eq_add_neg

abbrev Dir := Fin 4
abbrev WordB := List Bool
abbrev Pt := ℤ × ℤ
abbrev Dart := Pt × Pt

def ccw (d : Pt) : Pt := (-d.2, d.1)
def turn (b : Bool) (d : Pt) : Pt := if b then ccw d else (d.2, -d.1)
def diagonal (p : Pt) : Pt := (p.1 - p.2, p.1 + p.2)
def black (p : Pt) : Bool := decide ((p.1 + p.2) % 2 = 0)
def cardDir (d : Pt) : Prop :=
  d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

def near (b : Bool) (d : Pt) : Pt := if b then d else ccw d
def far (b : Bool) (d : Pt) : Pt := if b then ccw d else d

def walk (p d : Pt) : WordB → List Dart
  | [] => [(p, d)]
  | t :: ts => (p, d) :: walk (p + d) (turn t d) ts

def parents (l : List Dart) : List GE := l.map λ x ↦ SE x.1 x.2

lemma walk_edges (p d : Pt) (ts : WordB) :
    parents (walk p d ts) = TE p d ts := by
  induction ts generalizing p d with
  | nil => rfl
  | cons t ts ih =>
    change SE p d :: parents (walk (p + d) (turn t d) ts) =
      SE p d :: TE (p + d) (turn t d) ts
    rw [ih]

lemma turn_unit {d : Pt} (h : cardDir d) (t : Bool) : cardDir (turn t d) := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;> unfold cardDir <;> decide

lemma far_unit {d : Pt} (h : cardDir d) (t : Bool) : cardDir (far t d) := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;> unfold cardDir <;> decide

lemma near_unit {d : Pt} (h : cardDir d) (t : Bool) : cardDir (near t d) := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;> unfold cardDir <;> decide

lemma neg_unit {d : Pt} (h : cardDir d) : cardDir (-d) := by
  rcases h with rfl | rfl | rfl | rfl <;> unfold cardDir <;> decide

lemma walk_unit {p d : Pt} (h : cardDir d) (ts : WordB) :
    ∀ x ∈ walk p d ts, cardDir x.2 := by
  induction ts generalizing p d with
  | nil => simpa [walk] using h
  | cons t ts ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact ih (turn_unit h t) x hx

lemma diagonal_black (p : Pt) : black (diagonal p) = true := by
  unfold black
  apply decide_eq_true
  show ((p.1 - p.2) + (p.1 + p.2)) % 2 = 0
  omega

lemma diagonal_inj : Inj diagonal := by
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  change (x-y,x+y) = (z-w,z+w) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact pairEq (by omega) (by omega)

lemma diagonal_step (p d : Pt) (b : Bool) :
    diagonal p + near b d + far b d = diagonal (p + d) := by
  cases b <;> apply pairEq <;> simp [near, far, diagonal, ccw] <;> ring

lemma black_step (p : Pt) {d : Pt} (h : cardDir d) :
    black (p + d) = !black p := by
  by_cases h₀ : (p.1 + p.2) % 2 = 0
  all_goals
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [black, h₀] <;> omega

lemma near_inj (b : Bool) : Inj (near b) := by
  cases b
  · rintro ⟨x,y⟩ ⟨z,w⟩ h
    change (-y,x) = (-w,z) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact pairEq h₂ (by omega)
  · exact λ _ _ h ↦ h

lemma reverse_near (b : Bool) (d : Pt) : near (!b) (-d) = -far b d := by
  cases b <;> apply pairEq <;> simp [near, far, ccw]

lemma middle_dir (b : Bool) (d : Pt) : turn b (near b d) = far b d := by
  cases b <;> apply pairEq <;> simp [turn, near, far, ccw]

lemma connecting_dir (b t : Bool) (d : Pt) :
    turn t (far b d) = near (!b) (turn t d) := by
  cases b <;> cases t <;> apply pairEq <;> simp [turn, near, far, ccw]

def refineEdge (x : Dart) : List GE :=
  [SE (diagonal x.1) (near (black x.1) x.2),
   SE (diagonal x.1 + near (black x.1) x.2) (far (black x.1) x.2)]

def expand (b : Bool) : WordB → WordB
  | [] => [b]
  | t :: ts => b :: t :: expand (!b) ts

lemma trace_expand (p d : Pt) (ts : WordB) (h : cardDir d) :
    (walk p d ts).flatMap refineEdge =
      TE (diagonal p) (near (black p) d) (expand (black p) ts) := by
  induction ts generalizing p d with
  | nil =>
    change [SE (diagonal p) (near (black p) d),
      SE (diagonal p + near (black p) d) (far (black p) d)] =
      SE (diagonal p) (near (black p) d) ::
        TE (diagonal p + near (black p) d) (turn (black p) (near (black p) d)) []
    rw [middle_dir]
    rfl
  | cons t ts ih =>
    change refineEdge (p,d) ++ (walk (p + d) (turn t d) ts).flatMap refineEdge =
      SE (diagonal p) (near (black p) d) ::
        TE (diagonal p + near (black p) d) (turn (black p) (near (black p) d))
          (t :: expand (!black p) ts)
    rw [middle_dir, ih (p + d) (turn t d) (turn_unit h t)]
    change refineEdge (p,d) ++ _ = SE (diagonal p) (near (black p) d) ::
      SE (diagonal p + near (black p) d) (far (black p) d) ::
      TE (diagonal p + near (black p) d + far (black p) d)
        (turn t (far (black p) d)) (expand (!black p) ts)
    rw [diagonal_step, connecting_dir, black_step p h]
    rfl

def endFlag (b : Bool) (l : WordB) : Bool :=
  if l.length % 2 = 0 then b else !b

lemma endFlag_cons (b u : Bool) (l : WordB) :
    endFlag b (u :: l) = endFlag (!b) l := by
  unfold endFlag
  simp only [lenCons]
  by_cases h : l.length % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    simp

lemma expand_append_single (b t : Bool) (l : WordB) :
    expand b (l ++ [t]) = expand b l ++ [t, !endFlag b l] := by
  induction l generalizing b with
  | nil => simp [expand, endFlag]
  | cons u l ih =>
    simp only [List.cons_append, expand, endFlag_cons, ih]

def mirror (l : WordB) : WordB := l.reverse.map (! ·)

lemma expand_mirror (b t : Bool) (l : WordB) :
    expand b (l ++ t :: mirror l) = expand b l ++ t :: mirror (expand b l) := by
  induction l generalizing b with
  | nil => simp [expand, mirror]
  | cons u l ih =>
    have hm : mirror (u :: l) = mirror l ++ [!u] := by simp [mirror]
    have hm' : mirror (expand b (u :: l)) = mirror (expand (!b) l) ++ [!u, !b] := by
      simp [mirror, expand]
    have hef : endFlag (!b) (l ++ t :: mirror l) = b := by
      have hh : (l ++ t :: mirror l).length % 2 ≠ 0 := by
        simp only [lenApp, lenCons, mirror, List.length_map, lenRev]
        omega
      rw [endFlag, if_neg hh]
      simp
    have hsplit : l ++ t :: (mirror l ++ [!u]) = (l ++ t :: mirror l) ++ [!u] := by
      simp
    rw [hm, hm']
    simp only [List.cons_append, expand]
    rw [hsplit, expand_append_single, ih, hef]
    simp

lemma dragon_unfold (n : ℕ) : DT (n + 1) =
    DT n ++ true :: mirror (DT n) := by
  simp [DT, mirror]

lemma dragon_expand (n : ℕ) : expand true (DT n) = DT (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      expand true (DT (n + 1)) = expand true (DT n ++ true :: mirror (DT n)) := by
        rw [dragon_unfold n]
      _ = expand true (DT n) ++ true :: mirror (expand true (DT n)) := expand_mirror _ _ _
      _ = DT (n + 1 + 1) := by rw [ih, dragon_unfold (n+1)]

def ends : GE → Pt × Pt
  | .horiz x y => ((x, y), (x+1, y))
  | .vert x y => ((x, y), (x, y+1))

def rootRay (e : GE) : Pt × Pt :=
  if black (ends e).1 then ((ends e).1, (ends e).2 - (ends e).1)
  else ((ends e).2, (ends e).1 - (ends e).2)

lemma reverse_edge (p : Pt) {d : Pt} (h : cardDir d) :
    SE p d = SE (p+d) (-d) := by
  rcases p with ⟨x, y⟩
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [SE, subNeg]

lemma ray_of_step {p d : Pt} (hp : black p = true) (hd : cardDir d) :
    rootRay (SE p d) = (p,d) := by
  have hp0 : black (p+d) = false := by rw [black_step p hd, hp]; rfl
  rcases p with ⟨x,y⟩
  rcases hd with rfl | rfl | rfl | rfl
  · simp [rootRay, SE, ends, hp]
  · have hb : black (x-1,y) = false := by simpa [subNeg] using hp0
    simp [rootRay, SE, ends, hb]
  · simp [rootRay, SE, ends, hp]
  · have hb : black (x,y-1) = false := by simpa [subNeg] using hp0
    simp [rootRay, SE, ends, hb]

lemma second_child (p : Pt) {d : Pt} (h : cardDir d) :
    SE (diagonal p + near (black p) d) (far (black p) d) =
      SE (diagonal (p+d)) (near (black (p+d)) (-d)) := by
  rw [reverse_edge (diagonal p + near (black p) d) (far_unit h _), diagonal_step,
    black_step p h, reverse_near]

lemma parent_of_child {p d : Pt} {e : GE} (hd : cardDir d)
    (he : e ∈ refineEdge (p,d)) :
    ∃ q r : Pt, SE p d = SE q r ∧ rootRay e = (diagonal q, near (black q) r) := by
  simp only [refineEdge, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨p, d, rfl, ray_of_step (diagonal_black p) (near_unit hd _)⟩
  · refine ⟨p+d, -d, reverse_edge p hd, ?_⟩
    rw [second_child p hd]
    exact ray_of_step (diagonal_black _) (near_unit (neg_unit hd) _)

lemma refineEdge_nodup (p : Pt) {d : Pt} (hd : cardDir d) :
    (refineEdge (p,d)).Nodup := by
  rw [refineEdge]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false,
    List.nodup_nil, and_true]
  intro he
  have hr := congrArg rootRay he
  rw [ray_of_step (diagonal_black p) (near_unit hd _), second_child p hd,
    ray_of_step (diagonal_black _) (near_unit (neg_unit hd) _)] at hr
  have hp := diagonal_inj (congrArg Prod.fst hr)
  rcases p with ⟨x,y⟩
  rcases hd with rfl | rfl | rfl | rfl
  all_goals simp at hp

lemma refine_nodup {l : List Dart} (hu : ∀ x ∈ l, cardDir x.2)
    (hn : (parents l).Nodup) : (l.flatMap refineEdge).Nodup := by
  refine List.nodup_flatMap.mpr ⟨λ x hx ↦ refineEdge_nodup x.1 (hu x hx), ?_⟩
  change List.Pairwise (· ≠ ·) (l.map (λ x ↦ SE x.1 x.2)) at hn
  rw [List.pairwise_map] at hn
  apply hn.imp_of_mem
  rintro ⟨p,d⟩ ⟨q,r⟩ hp hq hn e he he'
  obtain ⟨v, a, ha, hva⟩ := parent_of_child (hu _ hp) he
  obtain ⟨w, b, hb, hwb⟩ := parent_of_child (hu _ hq) he'
  have hr := hva.symm.trans hwb
  have h := diagonal_inj (congrArg Prod.fst hr)
  subst w
  have hab := near_inj (black v) (congrArg Prod.snd hr)
  subst b
  exact hn (ha.trans hb.symm)

theorem edge_nodup (n : ℕ) : (TE (0, 0) (1, 0) (DT n)).Nodup := by
  induction n with
  | zero => simp [DT, TE]
  | succ n ih =>
    have h : cardDir (1,0) := Or.inl rfl
    have hu := walk_unit (p := (0,0)) h (DT n)
    have hp : (parents (walk (0,0) (1,0) (DT n))).Nodup := by rwa [walk_edges]
    have hr := refine_nodup hu hp
    rw [trace_expand _ _ _ h] at hr
    change (TE (0,0) (1,0) (expand true (DT n))).Nodup at hr
    rwa [dragon_expand] at hr

lemma step_eq_cases {p q d r : Pt} (hd : cardDir d) (hr : cardDir r)
    (he : SE p d = SE q r) :
    (q = p ∧ r = d) ∨ (q = p+d ∧ r = -d) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
    simp [SE, subNeg] at he ⊢ <;> omega

lemma children_of_dragon (n : ℕ) (e : GE) :
    e ∈ DE (n+1) ↔
      ∃ x ∈ walk (0,0) (1,0) (DT n), e ∈ refineEdge x := by
  rw [← List.mem_flatMap]
  have h := trace_expand (0,0) (1,0) (DT n) (Or.inl rfl)
  change (walk (0,0) (1,0) (DT n)).flatMap refineEdge =
    TE (0,0) (1,0) (expand true (DT n)) at h
  rw [h, dragon_expand]
  exact List.mem_toFinset

/-- The ray leaving the image of an old vertex is present exactly when its old edge is present. -/
lemma refine_mem (n : ℕ) (p : Pt) {d : Pt} (hd : cardDir d) :
    SE (diagonal p) (near (black p) d) ∈ DE (n+1) ↔
      SE p d ∈ DE n := by
  have htrace : ∀ e : GE, e ∈ DE n ↔
      ∃ x ∈ walk (0,0) (1,0) (DT n), SE x.1 x.2 = e := by
    intro e
    simp only [DE, List.mem_toFinset, ← walk_edges, parents, List.mem_map]
  rw [children_of_dragon, htrace]
  constructor
  · rintro ⟨⟨q,r⟩, hq, he⟩
    have hr : cardDir r := walk_unit (Or.inl rfl) (DT n) (q,r) hq
    obtain ⟨v,u,hvu,hRay⟩ := parent_of_child hr he
    rw [ray_of_step (diagonal_black p) (near_unit hd _)] at hRay
    obtain ⟨hv, hu⟩ := Prod.mk.inj hRay
    have hpv := diagonal_inj hv
    subst v
    have hdu := near_inj (black p) hu
    subst u
    exact ⟨(q,r), hq, hvu⟩
  · rintro ⟨⟨q,r⟩, hq, he⟩
    have hr : cardDir r := walk_unit (Or.inl rfl) (DT n) (q,r) hq
    rcases step_eq_cases hr hd he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(p,d), hq, by simp [refineEdge]⟩
    · refine ⟨(q,r), hq, ?_⟩
      rw [← second_child q hr]
      simp [refineEdge]

def sqEdge (p : Pt) (i : Dir) : GE :=
  ![.horiz p.1 p.2, .horiz p.1 (p.2+1), .vert p.1 p.2, .vert (p.1+1) p.2] i

def around (p : Pt) (i : Dir) : Pt :=
  let z := diagonal p
  ![z, (z.1-1,z.2+1), (z.1-1,z.2), (z.1,z.2+1)] i

def tileIndex (b t : Bool) : Dir :=
  if b then (if t then 1 else 0) else (if t then 3 else 2)

def tile (p : Pt) (t : Bool) : Pt := around p (tileIndex (black p) t)

lemma black_around (p : Pt) (i : Dir) :
    black (around p i) = decide (i = 0 ∨ i = 1) := by
  fin_cases i <;> unfold around black <;> simp [diagonal] <;> omega

def untile (q : Pt) : Pt × Bool :=
  if black q then
    let p := ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
    if black p then (p, false) else (p - (0,1), true)
  else
    let p := ((q.1 + 1 + q.2) / 2, (q.2 - q.1 - 1) / 2)
    if black p then (p - (1,0), true) else (p, false)

lemma tile_right (q : Pt) : tile (untile q).1 (untile q).2 = q := by
  rcases q with ⟨x,y⟩
  have phase (p : Pt) : (black p = true ↔ (p.1 + p.2) % 2 = 0) := by simp [black]
  have flipX (p : Pt) : black (p-(1,0)) = !black p := by
    simpa [subNeg] using (black_step p (show cardDir (-1,0) from Or.inr (Or.inl rfl)))
  have flipY (p : Pt) : black (p-(0,1)) = !black p := by
    simpa [subNeg] using (black_step p (show cardDir (0,-1) from Or.inr (Or.inr (Or.inr rfl))))
  unfold untile
  split
  · rename_i hq
    have hq' := (phase (x,y)).mp hq
    dsimp only
    split
    · rename_i hp
      apply pairEq <;> simp [tile, hp, tileIndex, around, diagonal] <;> omega
    · rename_i hp
      have hf : black (((x + y) / 2, (y - x) / 2) - (0,1)) = true := by
        rw [flipY, eqF hp]; rfl
      rw [tile, hf]
      apply pairEq <;> simp [tileIndex, around, diagonal] <;> omega
  · rename_i hq
    have hq' : (x+y)%2 ≠ 0 := λ h ↦ hq ((phase _).mpr h)
    dsimp only
    split
    · rename_i hp
      have hf : black (((x + 1 + y) / 2, (y - x - 1) / 2) - (1,0)) = false := by
        rw [flipX, hp]; rfl
      rw [tile, hf]
      apply pairEq <;> simp [tileIndex, around, diagonal] <;> omega
    · rename_i hp
      have hf : black ((x + 1 + y) / 2, (y - x - 1) / 2) = false := eqF hp
      rw [tile, hf]
      apply pairEq <;> simp [tileIndex, around, diagonal] <;> omega
lemma black_shift (p q : Pt) : black (p+q) = (black p == black q) := by
  cases hp : black p <;> cases hq : black q <;>
    simp [black, Prod.fst_add, Prod.snd_add] at hp hq ⊢ <;> omega

def sourceSide (b t : Bool) : Dir → Dir :=
  if b then (if t then ![2,1,1,3] else ![0,3,2,0])
  else (if t then ![0,3,1,3] else ![2,1,2,0])

lemma tile_edges (n : ℕ) (p : Pt) (t : Bool) (i : Dir) :
    sqEdge (tile p t) i ∈ DE (n+1) ↔ sqEdge p (sourceSide (black p) t i) ∈ DE n := by
  have go {P : Prop}
      (h : P := by
        have hr := refine_mem n (p + q) (d := d) (by dsimp [d]; unfold cardDir; decide)
        have hc : black (p + q) = color := by dsimp [q, color]; rw [black_shift, hb]; rfl
        simpa [q, d, color, sourceSide, sqEdge, tile, tileIndex, around, hb, diagonal, near, ccw, hc,
          SE, subNeg, add_assoc, add_comm, add_left_comm] using hr) : P := h
  cases hb : black p <;> cases t <;> fin_cases i
  · let q : Pt := (0, 0); let d : Pt := (0, 1); let color : Bool := false; exact go
  · let q : Pt := (0, 1); let d : Pt := (1, 0); let color : Bool := true; exact go
  · let q : Pt := (0, 1); let d : Pt := (0, -1); let color : Bool := true; exact go
  · let q : Pt := (0, 0); let d : Pt := (1, 0); let color : Bool := false; exact go
  · let q : Pt := (1, 0); let d : Pt := (-1, 0); let color : Bool := true; exact go
  · let q : Pt := (1, 1); let d : Pt := (0, -1); let color : Bool := false; exact go
  · let q : Pt := (1, 1); let d : Pt := (-1, 0); let color : Bool := false; exact go
  · let q : Pt := (1, 0); let d : Pt := (0, 1); let color : Bool := true; exact go
  · let q : Pt := (0, 0); let d : Pt := (1, 0); let color : Bool := true; exact go
  · let q : Pt := (1, 0); let d : Pt := (0, 1); let color : Bool := false; exact go
  · let q : Pt := (0, 0); let d : Pt := (0, 1); let color : Bool := true; exact go
  · let q : Pt := (1, 0); let d : Pt := (-1, 0); let color : Bool := false; exact go
  · let q : Pt := (0, 1); let d : Pt := (0, -1); let color : Bool := false; exact go
  · let q : Pt := (1, 1); let d : Pt := (-1, 0); let color : Bool := true; exact go
  · let q : Pt := (0, 1); let d : Pt := (1, 0); let color : Bool := false; exact go
  · let q : Pt := (1, 1); let d : Pt := (0, -1); let color : Bool := true; exact go

def port (p : Pt) (i : Dir) : GE :=
  let z := diagonal p
  ![.vert z.1 z.2, .horiz z.1 (z.2+1), .horiz (z.1-1) (z.2+1), .vert z.1 (z.2+1)] i

def portSide (b : Bool) : Dir → Dir := if b then ![2,3,2,3] else ![0,0,1,1]

lemma port_edges (n : ℕ) (p : Pt) (i : Dir) :
    port p i ∈ DE (n+1) ↔ sqEdge p (portSide (black p) i) ∈ DE n := by
  have lift (u d : Pt) (h : cardDir d := by unfold cardDir; decide) :=
    refine_mem n (p+u) h
  cases hb : black p <;> fin_cases i
  have hr := lift (0, 0) (1, 0)
  have hq : black (p + (0, 0)) = false := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (1, 0) (-1, 0)
  have hq : black (p + (1, 0)) = true := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (0, 1) (1, 0)
  have hq : black (p + (0, 1)) = true := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (1, 1) (-1, 0)
  have hq : black (p + (1, 1)) = false := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (0, 0) (0, 1)
  have hq : black (p + (0, 0)) = true := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (1, 0) (0, 1)
  have hq : black (p + (1, 0)) = false := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (0, 1) (0, -1)
  have hq : black (p + (0, 1)) = false := by rw [black_shift,hb]; rfl
  rotate_left
  have hr := lift (1, 1) (0, -1)
  have hq : black (p + (1, 1)) = true := by rw [black_shift,hb]; rfl
  all_goals
    simpa [port, portSide, sqEdge, hb, diagonal, near, ccw, hq,
      SE, subNeg, add_assoc, add_comm, add_left_comm] using hr

def flags (n : ℕ) (p : Pt) (i : Dir) : Bool := decide (sqEdge p i ∈ DE n)

lemma flag_absent (n : ℕ) (p : Pt) (i : Dir) :
    flags n p i = false ↔ sqEdge p i ∉ DE n := by simp [flags]

lemma tile_flags (n : ℕ) (p : Pt) (t : Bool) (i : Dir) :
    flags (n+1) (tile p t) i = flags n p (sourceSide (black p) t i) := by
  simp [flags, tile_edges]

abbrev noOppositeOnly (f : Dir → Bool) : Prop :=
  ¬ (f 0 = true ∧ f 1 = true ∧ f 2 = false ∧ f 3 = false) ∧
  ¬ (f 0 = false ∧ f 1 = false ∧ f 2 = true ∧ f 3 = true)

lemma noOpposite_table :
    ∀ (b t : Bool) (f : Dir → Bool), noOppositeOnly (f ∘ sourceSide b t) := by
  decide +kernel

lemma noOpposite (n : ℕ) (p : Pt) : noOppositeOnly (flags n p) := by
  cases n with
  | zero =>
    rcases p with ⟨x,y⟩
    simp [noOppositeOnly, flags, sqEdge, DE, DT, TE, SE]
    omega
  | succ n =>
    rcases hqt : untile p with ⟨q,t⟩
    have h : tile q t = p := by simpa [hqt] using tile_right p
    rw [← h]
    have hf : flags (n+1) (tile q t) = flags n q ∘ sourceSide (black q) t := by
      funext i; exact tile_flags n q t i
    rw [hf]
    exact noOpposite_table _ _ _

def linkA : Dir → Dir := ![0,0,1,1]
def linkB : Dir → Dir := ![2,3,2,3]

abbrev portMove (b : Bool) (f : Dir → Bool) (i j : Dir) : Prop :=
  ∃ k : Dir, f (portSide b k) = false ∧
    ((i = linkA k ∧ j = linkB k) ∨ (i = linkB k ∧ j = linkA k))

abbrev shortPath (b : Bool) (f : Dir → Bool) (i j : Dir) : Prop :=
  i = j ∨ portMove b f i j ∨
    (∃ k : Dir, portMove b f i k ∧ portMove b f k j) ∨
    (∃ k l : Dir, portMove b f i k ∧ portMove b f k l ∧ portMove b f l j)

private instance portMoveDec (b : Bool) (f : Dir → Bool) (i j : Dir) :
    Decidable (portMove b f i j) := inferInstance

private instance shortPathDec (b : Bool) (f : Dir → Bool) (i j : Dir) :
    Decidable (shortPath b f i j) := inferInstance

lemma join_table : ∀ (b : Bool) (f : Dir → Bool) (i j : Dir),
    noOppositeOnly f → f i = false → f j = false → shortPath b f i j := by
  decide +kernel

lemma start_table : ∀ (b t : Bool) (f : Dir → Bool) (i : Dir),
    f (sourceSide b t i) = false →
    ∃ j : Dir, f j = false ∧ shortPath b f (tileIndex b t) j := by
  decide +kernel

lemma port_adj (n : ℕ) (p : Pt) (k : Dir) (h : port p k ∉ DE (n+1)) :
    DA (n+1) (around p (linkA k)) (around p (linkB k)) := by
  refine ⟨port p k, h, ?_⟩
  fin_cases k <;> simp [linkA,linkB,port,around,s₁,s₂,Prod.ext_iff]

lemma dual_symm {n : ℕ} {p q : Pt} : DA n p q → DA n q p := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e,he,Or.inr h⟩
  · exact ⟨e,he,Or.inl h⟩

lemma port_move_dual {n : ℕ} {p : Pt} {i j : Dir}
    (h : portMove (black p) (flags n p) i j) : DA (n+1) (around p i) (around p j) := by
  obtain ⟨k, hk, hir | hir⟩ := h
  all_goals
    have hh : port p k ∉ DE (n+1) := λ he ↦
      (flag_absent n p _).mp hk ((port_edges n p k).mp he)
    rcases hir with ⟨rfl,rfl⟩
  · exact port_adj n p k hh
  · exact dual_symm (port_adj n p k hh)

lemma short_dual {n : ℕ} {p : Pt} {i j : Dir}
    (h : shortPath (black p) (flags n p) i j) :
    RT (DA (n+1)) (around p i) (around p j) := by
  rcases h with rfl | h | ⟨k,h₁,h₂⟩ | ⟨k,l,h₁,h₂,h₃⟩
  · exact .refl
  · exact .single (port_move_dual h)
  · exact (Relation.ReflTransGen.single (port_move_dual h₁)).tail (port_move_dual h₂)
  · exact ((Relation.ReflTransGen.single (port_move_dual h₁)).tail (port_move_dual h₂)).tail (port_move_dual h₃)

lemma around_shared (e : GE) : ∃ i j : Dir,
    sqEdge (s₁ e) i = e ∧ sqEdge (s₂ e) j = e ∧
    around (s₁ e) i = around (s₂ e) j := by
  cases e with
  | horiz x y =>
    refine ⟨0,1,?_,?_,?_⟩ <;> first | rfl | (simp [sqEdge, s₁, s₂, around, diagonal]; try (ring_nf <;> simp))
  | vert x y =>
    refine ⟨2,3,?_,?_,?_⟩ <;> first | rfl | (simp [sqEdge, s₁, s₂, around, diagonal]; try (ring_nf <;> simp))

lemma dual_across {n : ℕ} {p q : Pt} (h : DA n p q) : ∃ i j : Dir,
    sqEdge p i ∉ DE n ∧ sqEdge q j ∉ DE n ∧ around p i = around q j := by
  obtain ⟨e,he,hs | hs⟩ := h
  · obtain ⟨i,j,hi,hj,hh⟩ := around_shared e
    rcases hs with ⟨rfl,rfl⟩
    exact ⟨i,j,by simpa only [hi] using he,by simpa only [hj] using he,hh⟩
  · obtain ⟨i,j,hi,hj,hh⟩ := around_shared e
    rcases hs with ⟨rfl,rfl⟩
    exact ⟨j,i,by simpa only [hj] using he,by simpa only [hi] using he,hh.symm⟩

lemma lift_path {n : ℕ} {p q : Pt} {i : Dir}
    (hi : sqEdge p i ∉ DE n) (h : RT (DA n) p q) :
    ∃ j : Dir, sqEdge q j ∉ DE n ∧
      RT (DA (n+1)) (around p i) (around q j) := by
  induction h with
  | refl => exact ⟨i,hi,.refl⟩
  | @tail q r _ hlast ih =>
    obtain ⟨j,hj,h⟩ := ih
    obtain ⟨s,t,hs,ht,he⟩ := dual_across hlast
    have hop := short_dual (join_table (black q) (flags n q) j s (noOpposite n q)
      ((flag_absent n q j).mpr hj) ((flag_absent n q s).mpr hs))
    exact ⟨t,ht,he ▸ h.trans hop⟩

lemma radius_around (p : Pt) (i : Dir) :
    p.1.natAbs + p.2.natAbs ≤ (around p i).1.natAbs + (around p i).2.natAbs + 2 := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> simp [around, diagonal] <;> omega

lemma move_right_zero (p : Pt) (k : ℕ) :
    RT (DA 0) p (p + ((k : ℤ),0)) := by
  induction k with
  | zero =>
    have hz : p + ((0 : ℤ), 0) = p := pairEq (by simp) (by simp)
    rw [Nat.cast_zero, hz]
  | succ k ih =>
    refine ih.tail ⟨.vert (p.1+(k+1)) p.2, ?_, Or.inr ⟨?_,?_⟩⟩
    · simp [DE, DT, TE, SE]
    · apply pairEq <;> simp [s₁, Nat.cast_succ]
    · apply pairEq <;> simp [s₂] <;> omega

lemma exterior_zero (p : Pt) : EX 0 p := by
  intro R
  let k := R+p.1.natAbs
  refine ⟨p + ((k : ℤ),0), ?_, move_right_zero p k⟩
  have hx : -p.1 ≤ (p.1.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using (neg_le_abs p.1)
  have hR : (R : ℤ) ≤ p.1 + (k : ℤ) := by
    change (R : ℤ) ≤ p.1 + ((R+p.1.natAbs : ℕ) : ℤ)
    rw [Nat.cast_add]
    omega
  have hpos : 0 ≤ p.1 + (k : ℤ) := le_trans (by positivity) hR
  have hR' : R ≤ (p.1 + (k : ℤ)).natAbs := by
    exact_mod_cast (show (R : ℤ) ≤ ((p.1 + (k : ℤ)).natAbs : ℤ) from by
      simpa only [Int.natCast_natAbs, abs_of_nonneg hpos] using hR)
  change R ≤ (p.1 + (k : ℤ)).natAbs + (p.2 + 0).natAbs
  omega

/-- Every nonclosed square reaches arbitrarily far through missing sides. -/
lemma edge_exterior (n : ℕ) (p : Pt) (i : Dir)
    (hi : sqEdge p i ∉ DE n) : EX n p := by
  induction n generalizing p i with
  | zero => exact exterior_zero p
  | succ n ih =>
    rcases hqt : untile p with ⟨q,t⟩
    have hp : tile q t = p := by simpa [hqt] using tile_right p
    rw [← hp] at hi
    have hf := (flag_absent (n+1) (tile q t) i).mpr hi
    rw [tile_flags] at hf
    obtain ⟨j,hj,hstart⟩ := start_table (black q) t (flags n q) i hf
    have hmiss := (flag_absent n q j).mp hj
    have hex := ih q j hmiss
    intro R
    obtain ⟨r,hr,hpath⟩ := hex (R+2)
    obtain ⟨s,_,hend⟩ := lift_path hmiss hpath
    have hb := radius_around r s
    have hfirst := short_dual hstart
    change RT (DA (n+1)) (tile q t) (around q j) at hfirst
    exact ⟨around r s, by omega, hp ▸ hfirst.trans hend⟩

lemma bounded_complete (n : ℕ) (p : Pt) (hp : ¬ EX n p) :
    ∀ i : Dir, sqEdge p i ∈ DE n := by
  intro i
  by_contra h
  exact hp (edge_exterior n p i h)
lemma tile_black (p : Pt) (t : Bool) : black (tile p t) = black p := by
  cases hp : black p <;> cases t <;> simp [tile, tileIndex, hp, black_around]

lemma tile_inj : Inj (λ q : Pt × Bool => tile q.1 q.2) := by
  rintro ⟨⟨x,y⟩,s⟩ ⟨⟨u,v⟩,t⟩ he
  change tile (x,y) s = tile (u,v) t at he
  have hb := congrArg black he
  rw [tile_black,tile_black] at hb
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  cases hp : black (x,y) <;> cases s <;> cases t <;>
    have hq := hb.symm.trans hp
  all_goals
    simp [tile, tileIndex, around, diagonal, hp, hq] at hx hy
    simp [black] at hp hq
    simp <;> omega

def squareSupport (n : ℕ) : Finset Pt :=
  (DE n).image s₁ ∪ (DE n).image s₂

lemma squareSupport_iff (n : ℕ) (p : Pt) :
    p ∈ squareSupport n ↔ ∃ i : Dir, sqEdge p i ∈ DE n := by
  constructor
  · intro hp
    unfold squareSupport at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      cases e with
      | horiz x y => exact ⟨0, he⟩
      | vert x y => exact ⟨2, he⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      cases e with
      | horiz x y => exact ⟨1, by simpa [sqEdge,s₂] using he⟩
      | vert x y => exact ⟨3, by simpa [sqEdge,s₂] using he⟩
  · rintro ⟨i, hi⟩
    unfold squareSupport
    rw [Finset.mem_union]
    fin_cases i
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hi, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, hi, by simp [sqEdge,s₂]⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hi, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, hi, by simp [sqEdge,s₂]⟩)

abbrev Weight := Bool → (Dir → Bool) → ℤ

def completeWeight : Weight := λ _ f ↦ if ∀ i, f i = true then 1 else 0

def shiftWeight (w : Weight) : Weight := λ b f ↦
  w b (f ∘ sourceSide b false) + w b (f ∘ sourceSide b true)

def moment (n : ℕ) (w : Weight) : ℤ :=
  ∑ p ∈ squareSupport n, w (black p) (flags n p)

lemma moment_shift (n : ℕ) (w : Weight) (hzero : ∀ b, w b (λ _ ↦ false) = 0) :
    moment (n+1) w = moment n (shiftWeight w) := by
  let source := squareSupport n ×ˢ (Finset.univ : Finset Bool)
  let target := source.image (λ q : Pt × Bool => tile q.1 q.2)
  have hsub : squareSupport (n+1) ⊆ target := by
    intro p hp
    rcases ht : untile p with ⟨q,t⟩
    have he : tile q t = p := by simpa [ht] using tile_right p
    obtain ⟨i,hi⟩ := (squareSupport_iff _ _).mp hp
    rw [← he, tile_edges] at hi
    have hq : q ∈ squareSupport n := (squareSupport_iff n q).mpr ⟨_,hi⟩
    exact Finset.mem_image.mpr ⟨(q,t), Finset.mem_product.mpr ⟨hq,Finset.mem_univ _⟩, he⟩
  have hzero' (p : Pt) (hp : p ∉ squareSupport (n+1)) : w (black p) (flags (n+1) p) = 0 := by
    have hf : flags (n+1) p = λ _ ↦ false := by
      funext i
      exact (flag_absent _ _ _).mpr λ hi ↦ hp ((squareSupport_iff _ _).mpr ⟨i,hi⟩)
    rw [hf, hzero]
  unfold moment
  rw [Finset.sum_subset hsub (λ p _ hp ↦ hzero' p hp)]
  unfold target source
  rw [Finset.sum_image (λ _ _ _ _ h ↦ tile_inj h), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_bool]
  have hf (t : Bool) : flags (n+1) (tile p t) = flags n p ∘ sourceSide (black p) t := by
    funext i; exact tile_flags _ _ _ _
  rw [tile_black, tile_black, hf, hf]
  exact add_comm _ _

def iterWeight : ℕ → Weight
  | 0 => completeWeight
  | k + 1 => shiftWeight (iterWeight k)

lemma weight_zero (k : ℕ) (b : Bool) : iterWeight k b (λ _ ↦ false) = 0 := by
  induction k with
  | zero => simp [iterWeight, completeWeight]
  | succ k ih => simp [iterWeight, shiftWeight, Function.comp_def, ih]

lemma moment_iter (n k : ℕ) : moment (n+k) completeWeight = moment n (iterWeight k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n+(k+1) = (n+1)+k by omega, ih, moment_shift _ _ (weight_zero k)]
    rfl

def completeSquares (n : ℕ) : Finset Pt :=
  ((DE n).image s₁).filter λ s ↦ ∀ i : Dir, sqEdge s i ∈ DE n

def squareCount (n : ℕ) : ℤ := (completeSquares n).card

lemma square_moment (n : ℕ) : squareCount n = moment n completeWeight := by
  have hSquares : completeSquares n =
      (squareSupport n).filter (λ s ↦ ∀ i : Dir, sqEdge s i ∈ DE n) := by
    ext p
    simp only [completeSquares, Finset.mem_filter]
    constructor
    · rintro ⟨_, hp⟩
      exact ⟨(squareSupport_iff n p).mpr ⟨0,hp 0⟩, hp⟩
    · rintro ⟨_, hp⟩
      exact ⟨Finset.mem_image.mpr ⟨sqEdge p 0, hp 0, rfl⟩, hp⟩
  unfold squareCount moment completeWeight
  have hm (p : Pt) : ((if ∀ i, flags n p i = true then 1 else 0) : ℤ) =
      if ∀ i, sqEdge p i ∈ DE n then 1 else 0 := by simp [flags]
  simp only [hm, ← Finset.sum_filter, hSquares]
  simp

/-- The six-step weight identity is a finite check over the four edge flags and two parities. -/
lemma weight_cert : ∀ (b : Bool) (f : Dir → Bool),
    iterWeight 6 b f = 4 * iterWeight 5 b f - 5 * iterWeight 4 b f + 4 * iterWeight 3 b f
      - 6 * iterWeight 2 b f + 4 * iterWeight 1 b f := by
  decide +kernel

lemma square_six (n : ℕ) :
    squareCount (n+6) = 4*squareCount (n+5)-5*squareCount (n+4)+4*squareCount (n+3)
      -6*squareCount (n+2)+4*squareCount (n+1) := by
  simp only [square_moment]
  rw [moment_iter n 6, moment_iter n 5, moment_iter n 4, moment_iter n 3,
    moment_iter n 2, moment_iter n 1]
  simp only [moment, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl λ p _ ↦ weight_cert _ _

def residual (n : ℕ) : ℤ :=
  squareCount (n+3) - squareCount (n+2) - 2*squareCount n

lemma residual_step (n : ℕ) :
    residual (n+3) = 3*residual (n+2)-2*residual (n+1) := by
  dsimp only [residual]
  change squareCount (n+6) - squareCount (n+5) - 2*squareCount (n+3) =
    3*(squareCount (n+5)-squareCount (n+4)-2*squareCount (n+2))
      -2*(squareCount (n+4)-squareCount (n+3)-2*squareCount (n+1))
  linear_combination square_six n

lemma residual_eq (n : ℕ) : residual n = 2^n-1 := by
  induction n using strong with
  | h n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> decide +kernel
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
      rw [residual_step, ih (m+2) (by omega), ih (m+1) (by omega)]
      simp only [pow_succ]
      ring

lemma square_recurrence (n : ℕ) :
    squareCount (n+3) = squareCount (n+2)+2*squareCount n+2^n-1 := by
  have h := residual_eq n
  dsimp only [residual] at h
  linarith
open Finset

def incidentSquare : GE × Bool → (ℤ × ℤ) × Dir
  | (.horiz x y, false) => ((x, y), 0)
  | (.horiz x y, true) => ((x, y - 1), 1)
  | (.vert x y, false) => ((x, y), 2)
  | (.vert x y, true) => ((x - 1, y), 3)

def orientedEdge (q : (ℤ × ℤ) × Dir) : GE × Bool :=
  (sqEdge q.1 q.2, q.2 == 1 || q.2 == 3)

lemma oriented_incident (e : GE × Bool) :
    orientedEdge (incidentSquare e) = e := by
  rcases e with ⟨e, b⟩
  cases e <;> cases b <;> simp [orientedEdge, incidentSquare, sqEdge]

lemma incident_oriented (q : (ℤ × ℤ) × Dir) :
    incidentSquare (orientedEdge q) = q := by
  rcases q with ⟨s, i⟩
  obtain ⟨x, y⟩ := s
  fin_cases i <;> simp [orientedEdge, incidentSquare, sqEdge]

lemma incident_square (e : GE × Bool) :
    (incidentSquare e).1 = if e.2 then s₂ e.1 else s₁ e.1 := by
  rcases e with ⟨e, b⟩
  cases e <;> cases b <;> rfl

lemma complete_square_bounded (n : ℕ) (s : ℤ × ℤ)
    (h : ∀ i : Dir, sqEdge s i ∈ DE n) : ¬ EX n s := by
  have noStep (t : ℤ × ℤ) : ¬ DA n s t := by
    rintro ⟨e, he, sides⟩
    rcases sides with ⟨hs, _⟩ | ⟨_, hs⟩
    · subst s
      cases e with
      | horiz x y => exact he (by simpa [sqEdge, s₁] using h 0)
      | vert x y => exact he (by simpa [sqEdge, s₁] using h 2)
    · subst s
      cases e with
      | horiz x y => exact he (by simpa [sqEdge, s₂] using h 1)
      | vert x y => exact he (by simpa [sqEdge, s₂] using h 3)
  have onlySelf {t : ℤ × ℤ} (path : RT (DA n) s t) : t = s := by
    induction path with
    | refl => rfl
    | tail _ hlast ih =>
      rw [ih] at hlast
      exact (noStep _ hlast).elim
  intro hExterior
  obtain ⟨t, ht, path⟩ := hExterior (s.1.natAbs + s.2.natAbs + 1)
  rw [onlySelf path] at ht
  omega

lemma sides_count (n : ℕ) (h : ∀ s, ¬ EX n s →
    ∀ i : Dir, sqEdge s i ∈ DE n) :
    DP n + 4 * (completeSquares n).card = 2 * (DE n).card := by
  classical
  let edges := DE n ×ˢ (univ : Finset Bool)
  let isOutside (e : GE × Bool) := EX n (incidentSquare e).1
  have hs (s : ℤ × ℤ) : s ∈ completeSquares n ↔ ¬ EX n s := by
    constructor
    · intro hm
      exact complete_square_bounded n s (mem_filter.mp hm).2
    · intro hm
      have hall := h s hm
      exact mem_filter.mpr ⟨mem_image.mpr ⟨sqEdge s 0, hall 0, rfl⟩, hall⟩
  have hOut : (edges.filter isOutside).card = DP n := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    unfold DP
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    simp [isOutside, incident_square, add_comm]
  have hIn : (edges.filter (λ e ↦ ¬ isOutside e)).card = (completeSquares n).card * 4 := by
    calc
      _ = ((completeSquares n) ×ˢ (univ : Finset (Dir))).card := by
        refine card_nbij' incidentSquare orientedEdge ?_ ?_
          (λ e _ ↦ oriented_incident e) (λ q _ ↦ incident_oriented q)
        · intro e he
          exact mem_product.mpr ⟨(hs _).mpr (mem_filter.mp he).2, mem_univ _⟩
        · intro q hq
          have hm := (mem_filter.mp (mem_product.mp hq).1).2
          refine mem_filter.mpr ⟨mem_product.mpr ⟨hm q.2, mem_univ _⟩, ?_⟩
          simpa only [isOutside, incident_oriented] using (hs _).mp (mem_product.mp hq).1
      _ = _ := by simp
  have hf := edges.card_filter_add_card_filter_not isOutside
  rw [hOut, hIn] at hf
  have ht : edges.card = (DE n).card * 2 := by simp [edges]
  rw [ht] at hf
  omega

lemma trace_length (p d : ℤ × ℤ) (ts : WordB) :
    (TE p d ts).length = ts.length + 1 := by
  induction ts generalizing p d with
  | nil => rfl
  | cons t ts ih => simp [TE, ih, Nat.add_comm]

lemma turn_length (n : ℕ) : (DT n).length + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DT, lenApp, lenCons, List.length_nil,
      List.length_map, lenRev, pow_succ]
    omega

def candidate (n : ℕ) : ℤ := 2 * 2 ^ n - 4 * (completeSquares n).card

lemma candidate_eq (h : ∀ n : ℕ, ((completeSquares (n + 3)).card : ℤ) =
    (completeSquares (n + 2)).card + 2 * (completeSquares n).card + 2 ^ n - 1)
    (n : ℕ) : candidate n = a227036 n := by
  induction n using strong with
  | h n ih =>
    by_cases hsmall : n < 4
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [a227036, ← ih (m + 3) (by omega), ← ih (m + 2) (by omega),
        ← ih (m + 1) (by omega), ← ih m (by omega)]
      have hc := h m
      have hc' := h (m + 1)
      change ((completeSquares (m + 4)).card : ℤ) = _ at hc'
      unfold candidate
      simp only [pow_succ] at hc hc' ⊢
      linarith

lemma perimeter_exact (n : ℕ) : (DP n : ℤ) = a227036 n := by
  have he : (DE n).card = 2 ^ n := by
    unfold DE
    rw [List.toFinset_card_of_nodup (edge_nodup n), trace_length, turn_length]
  have hs := sides_count n (bounded_complete n)
  rw [he] at hs
  have hs' : (DP n : ℤ) + 4 * (completeSquares n).card = 2 * 2 ^ n := by
    exact_mod_cast hs
  rw [← candidate_eq square_recurrence n, candidate]
  omega

end OMA.S_oeis_a227036

theorem OMA.solution : type_of% @OMA.S_oeis_a227036.main :=
  OMA.S_oeis_a227036.perimeter_exact
