import OMAStatements.S_oeis_a227036

/-!
The alternating diagonal subdivision gives the two child edges of every
parent edge. The even endpoint and its incidence ray recover the parent.
Missing ports around a parent square lift dual paths to the new grid.
The same local subdivision gives a finite recurrence for enclosed squares.
-/

namespace OMA.S_oeis_a227036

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

def walk (p d : Pt) : List Bool → List Dart
  | [] => [(p, d)]
  | t :: ts => (p, d) :: walk (p + d) (turn t d) ts

def parents (l : List Dart) : List GridEdge := l.map fun x => stepEdge x.1 x.2

lemma walk_edges (p d : Pt) (ts : List Bool) :
    parents (walk p d ts) = traceEdges p d ts := by
  induction ts generalizing p d with
  | nil => rfl
  | cons t ts ih =>
    change stepEdge p d :: parents (walk (p + d) (turn t d) ts) =
      stepEdge p d :: traceEdges (p + d) (turn t d) ts
    rw [ih]

lemma turn_unit {d : Pt} (h : cardDir d) (t : Bool) : cardDir (turn t d) := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;> unfold cardDir <;> decide

lemma far_unit {d : Pt} (h : cardDir d) (t : Bool) : cardDir (far t d) := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;> unfold cardDir <;> decide

lemma near_unit {d : Pt} (h : cardDir d) (t : Bool) : cardDir (near t d) := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;> unfold cardDir <;> decide

lemma neg_unit {d : Pt} (h : cardDir d) : cardDir (-d) := by
  rcases h with rfl | rfl | rfl | rfl <;> unfold cardDir <;> decide

lemma walk_unit {p d : Pt} (h : cardDir d) (ts : List Bool) :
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

lemma diagonal_inj : Function.Injective diagonal := by
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  change (x-y,x+y) = (z-w,z+w) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (by omega) (by omega)

lemma diagonal_step (p d : Pt) (b : Bool) :
    diagonal p + near b d + far b d = diagonal (p + d) := by
  cases b <;> apply Prod.ext <;> simp [near, far, diagonal, ccw] <;> ring

lemma black_step (p : Pt) {d : Pt} (h : cardDir d) :
    black (p + d) = !black p := by
  by_cases h₀ : (p.1 + p.2) % 2 = 0
  all_goals
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [black, h₀] <;> omega

lemma near_inj (b : Bool) : Function.Injective (near b) := by
  cases b
  · rintro ⟨x,y⟩ ⟨z,w⟩ h
    change (-y,x) = (-w,z) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₂ (by omega)
  · exact fun _ _ h => h

lemma reverse_near (b : Bool) (d : Pt) : near (!b) (-d) = -far b d := by
  cases b <;> apply Prod.ext <;> simp [near, far, ccw]

lemma middle_dir (b : Bool) (d : Pt) : turn b (near b d) = far b d := by
  cases b <;> apply Prod.ext <;> simp [turn, near, far, ccw]

lemma connecting_dir (b t : Bool) (d : Pt) :
    turn t (far b d) = near (!b) (turn t d) := by
  cases b <;> cases t <;> apply Prod.ext <;> simp [turn, near, far, ccw]

def refineEdge (x : Dart) : List GridEdge :=
  [stepEdge (diagonal x.1) (near (black x.1) x.2),
   stepEdge (diagonal x.1 + near (black x.1) x.2) (far (black x.1) x.2)]

def expand (b : Bool) : List Bool → List Bool
  | [] => [b]
  | t :: ts => b :: t :: expand (!b) ts

lemma trace_expand (p d : Pt) (ts : List Bool) (h : cardDir d) :
    (walk p d ts).flatMap refineEdge =
      traceEdges (diagonal p) (near (black p) d) (expand (black p) ts) := by
  induction ts generalizing p d with
  | nil =>
    change [stepEdge (diagonal p) (near (black p) d),
      stepEdge (diagonal p + near (black p) d) (far (black p) d)] =
      stepEdge (diagonal p) (near (black p) d) ::
        traceEdges (diagonal p + near (black p) d) (turn (black p) (near (black p) d)) []
    rw [middle_dir]
    rfl
  | cons t ts ih =>
    change refineEdge (p,d) ++ (walk (p + d) (turn t d) ts).flatMap refineEdge =
      stepEdge (diagonal p) (near (black p) d) ::
        traceEdges (diagonal p + near (black p) d) (turn (black p) (near (black p) d))
          (t :: expand (!black p) ts)
    rw [middle_dir, ih (p + d) (turn t d) (turn_unit h t)]
    change refineEdge (p,d) ++ _ = stepEdge (diagonal p) (near (black p) d) ::
      stepEdge (diagonal p + near (black p) d) (far (black p) d) ::
      traceEdges (diagonal p + near (black p) d + far (black p) d)
        (turn t (far (black p) d)) (expand (!black p) ts)
    rw [diagonal_step, connecting_dir, black_step p h]
    rfl

def endFlag (b : Bool) (l : List Bool) : Bool :=
  if l.length % 2 = 0 then b else !b

lemma endFlag_cons (b u : Bool) (l : List Bool) :
    endFlag b (u :: l) = endFlag (!b) l := by
  unfold endFlag
  simp only [List.length_cons]
  by_cases h : l.length % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    simp

lemma expand_append_single (b t : Bool) (l : List Bool) :
    expand b (l ++ [t]) = expand b l ++ [t, !endFlag b l] := by
  induction l generalizing b with
  | nil => simp [expand, endFlag]
  | cons u l ih =>
    simp only [List.cons_append, expand, endFlag_cons, ih]

def mirror (l : List Bool) : List Bool := l.reverse.map (! ·)

lemma expand_mirror (b t : Bool) (l : List Bool) :
    expand b (l ++ t :: mirror l) = expand b l ++ t :: mirror (expand b l) := by
  induction l generalizing b with
  | nil => simp [expand, mirror]
  | cons u l ih =>
    have hm : mirror (u :: l) = mirror l ++ [!u] := by simp [mirror]
    have hm' : mirror (expand b (u :: l)) = mirror (expand (!b) l) ++ [!u, !b] := by
      simp [mirror, expand]
    have hef : endFlag (!b) (l ++ t :: mirror l) = b := by
      have hh : (l ++ t :: mirror l).length % 2 ≠ 0 := by
        simp only [List.length_append, List.length_cons, mirror, List.length_map, List.length_reverse]
        omega
      rw [endFlag, if_neg hh]
      simp
    have hsplit : l ++ t :: (mirror l ++ [!u]) = (l ++ t :: mirror l) ++ [!u] := by
      simp
    rw [hm, hm']
    simp only [List.cons_append, expand]
    rw [hsplit, expand_append_single, ih, hef]
    simp

lemma dragon_unfold (n : ℕ) : dragonTurns (n + 1) =
    dragonTurns n ++ true :: mirror (dragonTurns n) := by
  simp [dragonTurns, mirror]

lemma dragon_expand (n : ℕ) : expand true (dragonTurns n) = dragonTurns (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      expand true (dragonTurns (n + 1)) = expand true (dragonTurns n ++ true :: mirror (dragonTurns n)) := by
        rw [dragon_unfold n]
      _ = expand true (dragonTurns n) ++ true :: mirror (expand true (dragonTurns n)) := expand_mirror _ _ _
      _ = dragonTurns (n + 1 + 1) := by rw [ih, dragon_unfold (n+1)]

def ends : GridEdge → Pt × Pt
  | .horiz x y => ((x, y), (x+1, y))
  | .vert x y => ((x, y), (x, y+1))

def rootRay (e : GridEdge) : Pt × Pt :=
  if black (ends e).1 then ((ends e).1, (ends e).2 - (ends e).1)
  else ((ends e).2, (ends e).1 - (ends e).2)

lemma reverse_edge (p : Pt) {d : Pt} (h : cardDir d) :
    stepEdge p d = stepEdge (p+d) (-d) := by
  rcases p with ⟨x, y⟩
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [stepEdge, sub_eq_add_neg]

lemma ray_of_step {p d : Pt} (hp : black p = true) (hd : cardDir d) :
    rootRay (stepEdge p d) = (p,d) := by
  have hp0 : black (p+d) = false := by rw [black_step p hd, hp]; rfl
  rcases p with ⟨x,y⟩
  rcases hd with rfl | rfl | rfl | rfl
  · simp [rootRay, stepEdge, ends, hp]
  · have hb : black (x-1,y) = false := by simpa [sub_eq_add_neg] using hp0
    simp [rootRay, stepEdge, ends, hb]
  · simp [rootRay, stepEdge, ends, hp]
  · have hb : black (x,y-1) = false := by simpa [sub_eq_add_neg] using hp0
    simp [rootRay, stepEdge, ends, hb]

lemma second_child (p : Pt) {d : Pt} (h : cardDir d) :
    stepEdge (diagonal p + near (black p) d) (far (black p) d) =
      stepEdge (diagonal (p+d)) (near (black (p+d)) (-d)) := by
  rw [reverse_edge (diagonal p + near (black p) d) (far_unit h _), diagonal_step,
    black_step p h, reverse_near]

lemma parent_of_child {p d : Pt} {e : GridEdge} (hd : cardDir d)
    (he : e ∈ refineEdge (p,d)) :
    ∃ q r : Pt, stepEdge p d = stepEdge q r ∧ rootRay e = (diagonal q, near (black q) r) := by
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
  refine List.nodup_flatMap.mpr ⟨fun x hx => refineEdge_nodup x.1 (hu x hx), ?_⟩
  change List.Pairwise (· ≠ ·) (l.map (fun x => stepEdge x.1 x.2)) at hn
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

theorem edge_nodup (n : ℕ) : (traceEdges (0, 0) (1, 0) (dragonTurns n)).Nodup := by
  induction n with
  | zero => simp [dragonTurns, traceEdges]
  | succ n ih =>
    have h : cardDir (1,0) := Or.inl rfl
    have hu := walk_unit (p := (0,0)) h (dragonTurns n)
    have hp : (parents (walk (0,0) (1,0) (dragonTurns n))).Nodup := by rwa [walk_edges]
    have hr := refine_nodup hu hp
    rw [trace_expand _ _ _ h] at hr
    change (traceEdges (0,0) (1,0) (expand true (dragonTurns n))).Nodup at hr
    rwa [dragon_expand] at hr

lemma step_eq_cases {p q d r : Pt} (hd : cardDir d) (hr : cardDir r)
    (he : stepEdge p d = stepEdge q r) :
    (q = p ∧ r = d) ∨ (q = p+d ∧ r = -d) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
    simp [stepEdge, sub_eq_add_neg] at he ⊢ <;> omega

lemma children_of_dragon (n : ℕ) (e : GridEdge) :
    e ∈ dragonEdges (n+1) ↔
      ∃ x ∈ walk (0,0) (1,0) (dragonTurns n), e ∈ refineEdge x := by
  rw [← List.mem_flatMap]
  have h := trace_expand (0,0) (1,0) (dragonTurns n) (Or.inl rfl)
  change (walk (0,0) (1,0) (dragonTurns n)).flatMap refineEdge =
    traceEdges (0,0) (1,0) (expand true (dragonTurns n)) at h
  rw [h, dragon_expand]
  exact List.mem_toFinset

/-- The ray leaving the image of an old vertex is present exactly when its old edge is present. -/
lemma refine_mem (n : ℕ) (p : Pt) {d : Pt} (hd : cardDir d) :
    stepEdge (diagonal p) (near (black p) d) ∈ dragonEdges (n+1) ↔
      stepEdge p d ∈ dragonEdges n := by
  have htrace : ∀ e : GridEdge, e ∈ dragonEdges n ↔
      ∃ x ∈ walk (0,0) (1,0) (dragonTurns n), stepEdge x.1 x.2 = e := by
    intro e
    simp only [dragonEdges, List.mem_toFinset, ← walk_edges, parents, List.mem_map]
  rw [children_of_dragon, htrace]
  constructor
  · rintro ⟨⟨q,r⟩, hq, he⟩
    have hr : cardDir r := walk_unit (Or.inl rfl) (dragonTurns n) (q,r) hq
    obtain ⟨v,u,hvu,hRay⟩ := parent_of_child hr he
    rw [ray_of_step (diagonal_black p) (near_unit hd _)] at hRay
    obtain ⟨hv, hu⟩ := Prod.mk.inj hRay
    have hpv := diagonal_inj hv
    subst v
    have hdu := near_inj (black p) hu
    subst u
    exact ⟨(q,r), hq, hvu⟩
  · rintro ⟨⟨q,r⟩, hq, he⟩
    have hr : cardDir r := walk_unit (Or.inl rfl) (dragonTurns n) (q,r) hq
    rcases step_eq_cases hr hd he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(p,d), hq, by simp [refineEdge]⟩
    · refine ⟨(q,r), hq, ?_⟩
      rw [← second_child q hr]
      simp [refineEdge]

def sqEdge (p : Pt) (i : Fin 4) : GridEdge :=
  ![.horiz p.1 p.2, .horiz p.1 (p.2+1), .vert p.1 p.2, .vert (p.1+1) p.2] i

def around (p : Pt) (i : Fin 4) : Pt :=
  let z := diagonal p
  ![z, (z.1-1,z.2+1), (z.1-1,z.2), (z.1,z.2+1)] i

def tileIndex (b t : Bool) : Fin 4 :=
  if b then (if t then 1 else 0) else (if t then 3 else 2)

def tile (p : Pt) (t : Bool) : Pt := around p (tileIndex (black p) t)

lemma black_around (p : Pt) (i : Fin 4) :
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
    simpa [sub_eq_add_neg] using (black_step p (show cardDir (-1,0) from Or.inr (Or.inl rfl)))
  have flipY (p : Pt) : black (p-(0,1)) = !black p := by
    simpa [sub_eq_add_neg] using (black_step p (show cardDir (0,-1) from Or.inr (Or.inr (Or.inr rfl))))
  unfold untile
  split
  · rename_i hq
    have hq' := (phase (x,y)).mp hq
    dsimp only
    split
    · rename_i hp
      apply Prod.ext <;> simp [tile, hp, tileIndex, around, diagonal] <;> omega
    · rename_i hp
      have hf : black (((x + y) / 2, (y - x) / 2) - (0,1)) = true := by
        rw [flipY, Bool.eq_false_of_not_eq_true hp]; rfl
      rw [tile, hf]
      apply Prod.ext <;> simp [tileIndex, around, diagonal] <;> omega
  · rename_i hq
    have hq' : (x+y)%2 ≠ 0 := fun h => hq ((phase _).mpr h)
    dsimp only
    split
    · rename_i hp
      have hf : black (((x + 1 + y) / 2, (y - x - 1) / 2) - (1,0)) = false := by
        rw [flipX, hp]; rfl
      rw [tile, hf]
      apply Prod.ext <;> simp [tileIndex, around, diagonal] <;> omega
    · rename_i hp
      have hf : black ((x + 1 + y) / 2, (y - x - 1) / 2) = false := Bool.eq_false_of_not_eq_true hp
      rw [tile, hf]
      apply Prod.ext <;> simp [tileIndex, around, diagonal] <;> omega
lemma black_shift (p q : Pt) : black (p+q) = (black p == black q) := by
  cases hp : black p <;> cases hq : black q <;>
    simp [black, Prod.fst_add, Prod.snd_add] at hp hq ⊢ <;> omega

def sourceSide (b t : Bool) : Fin 4 → Fin 4 :=
  if b then (if t then ![2,1,1,3] else ![0,3,2,0])
  else (if t then ![0,3,1,3] else ![2,1,2,0])

lemma tile_edges (n : ℕ) (p : Pt) (t : Bool) (i : Fin 4) :
    sqEdge (tile p t) i ∈ dragonEdges (n+1) ↔ sqEdge p (sourceSide (black p) t i) ∈ dragonEdges n := by
  have go {P : Prop}
      (h : P := by
        have hr := refine_mem n (p + q) (d := d) (by dsimp [d]; unfold cardDir; decide)
        have hc : black (p + q) = color := by dsimp [q, color]; rw [black_shift, hb]; rfl
        simpa [q, d, color, sourceSide, sqEdge, tile, tileIndex, around, hb, diagonal, near, ccw, hc,
          stepEdge, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hr) : P := h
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

def port (p : Pt) (i : Fin 4) : GridEdge :=
  let z := diagonal p
  ![.vert z.1 z.2, .horiz z.1 (z.2+1), .horiz (z.1-1) (z.2+1), .vert z.1 (z.2+1)] i

def portSide (b : Bool) : Fin 4 → Fin 4 := if b then ![2,3,2,3] else ![0,0,1,1]

lemma port_edges (n : ℕ) (p : Pt) (i : Fin 4) :
    port p i ∈ dragonEdges (n+1) ↔ sqEdge p (portSide (black p) i) ∈ dragonEdges n := by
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
      stepEdge, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hr

def flags (n : ℕ) (p : Pt) (i : Fin 4) : Bool := decide (sqEdge p i ∈ dragonEdges n)

lemma flag_absent (n : ℕ) (p : Pt) (i : Fin 4) :
    flags n p i = false ↔ sqEdge p i ∉ dragonEdges n := by simp [flags]

lemma tile_flags (n : ℕ) (p : Pt) (t : Bool) (i : Fin 4) :
    flags (n+1) (tile p t) i = flags n p (sourceSide (black p) t i) := by
  simp [flags, tile_edges]

abbrev noOppositeOnly (f : Fin 4 → Bool) : Prop :=
  ¬ (f 0 = true ∧ f 1 = true ∧ f 2 = false ∧ f 3 = false) ∧
  ¬ (f 0 = false ∧ f 1 = false ∧ f 2 = true ∧ f 3 = true)

lemma noOpposite_table :
    ∀ (b t : Bool) (f : Fin 4 → Bool), noOppositeOnly (f ∘ sourceSide b t) := by
  decide +kernel

lemma noOpposite (n : ℕ) (p : Pt) : noOppositeOnly (flags n p) := by
  cases n with
  | zero =>
    rcases p with ⟨x,y⟩
    simp [noOppositeOnly, flags, sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge]
    omega
  | succ n =>
    rcases hqt : untile p with ⟨q,t⟩
    have h : tile q t = p := by simpa [hqt] using tile_right p
    rw [← h]
    have hf : flags (n+1) (tile q t) = flags n q ∘ sourceSide (black q) t := by
      funext i; exact tile_flags n q t i
    rw [hf]
    exact noOpposite_table _ _ _

def linkA : Fin 4 → Fin 4 := ![0,0,1,1]
def linkB : Fin 4 → Fin 4 := ![2,3,2,3]

abbrev portMove (b : Bool) (f : Fin 4 → Bool) (i j : Fin 4) : Prop :=
  ∃ k : Fin 4, f (portSide b k) = false ∧
    ((i = linkA k ∧ j = linkB k) ∨ (i = linkB k ∧ j = linkA k))

abbrev shortPath (b : Bool) (f : Fin 4 → Bool) (i j : Fin 4) : Prop :=
  i = j ∨ portMove b f i j ∨
    (∃ k : Fin 4, portMove b f i k ∧ portMove b f k j) ∨
    (∃ k l : Fin 4, portMove b f i k ∧ portMove b f k l ∧ portMove b f l j)

private instance portMoveDec (b : Bool) (f : Fin 4 → Bool) (i j : Fin 4) :
    Decidable (portMove b f i j) := inferInstance

private instance shortPathDec (b : Bool) (f : Fin 4 → Bool) (i j : Fin 4) :
    Decidable (shortPath b f i j) := inferInstance

lemma join_table : ∀ (b : Bool) (f : Fin 4 → Bool) (i j : Fin 4),
    noOppositeOnly f → f i = false → f j = false → shortPath b f i j := by
  decide +kernel

lemma start_table : ∀ (b t : Bool) (f : Fin 4 → Bool) (i : Fin 4),
    f (sourceSide b t i) = false →
    ∃ j : Fin 4, f j = false ∧ shortPath b f (tileIndex b t) j := by
  decide +kernel

lemma port_adj (n : ℕ) (p : Pt) (k : Fin 4) (h : port p k ∉ dragonEdges (n+1)) :
    DualAdj (n+1) (around p (linkA k)) (around p (linkB k)) := by
  refine ⟨port p k, h, ?_⟩
  fin_cases k <;> simp [linkA,linkB,port,around,side1,side2,Prod.ext_iff]

lemma dual_symm {n : ℕ} {p q : Pt} : DualAdj n p q → DualAdj n q p := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e,he,Or.inr h⟩
  · exact ⟨e,he,Or.inl h⟩

lemma port_move_dual {n : ℕ} {p : Pt} {i j : Fin 4}
    (h : portMove (black p) (flags n p) i j) : DualAdj (n+1) (around p i) (around p j) := by
  obtain ⟨k, hk, hir | hir⟩ := h
  all_goals
    have hh : port p k ∉ dragonEdges (n+1) := fun he =>
      (flag_absent n p _).mp hk ((port_edges n p k).mp he)
    rcases hir with ⟨rfl,rfl⟩
  · exact port_adj n p k hh
  · exact dual_symm (port_adj n p k hh)

lemma short_dual {n : ℕ} {p : Pt} {i j : Fin 4}
    (h : shortPath (black p) (flags n p) i j) :
    Relation.ReflTransGen (DualAdj (n+1)) (around p i) (around p j) := by
  rcases h with rfl | h | ⟨k,h₁,h₂⟩ | ⟨k,l,h₁,h₂,h₃⟩
  · exact .refl
  · exact .single (port_move_dual h)
  · exact (Relation.ReflTransGen.single (port_move_dual h₁)).tail (port_move_dual h₂)
  · exact ((Relation.ReflTransGen.single (port_move_dual h₁)).tail (port_move_dual h₂)).tail (port_move_dual h₃)

lemma around_shared (e : GridEdge) : ∃ i j : Fin 4,
    sqEdge (side1 e) i = e ∧ sqEdge (side2 e) j = e ∧
    around (side1 e) i = around (side2 e) j := by
  cases e with
  | horiz x y =>
    refine ⟨0,1,?_,?_,?_⟩ <;> first | rfl | (simp [sqEdge, side1, side2, around, diagonal]; try (ring_nf <;> simp))
  | vert x y =>
    refine ⟨2,3,?_,?_,?_⟩ <;> first | rfl | (simp [sqEdge, side1, side2, around, diagonal]; try (ring_nf <;> simp))

lemma dual_across {n : ℕ} {p q : Pt} (h : DualAdj n p q) : ∃ i j : Fin 4,
    sqEdge p i ∉ dragonEdges n ∧ sqEdge q j ∉ dragonEdges n ∧ around p i = around q j := by
  obtain ⟨e,he,hs | hs⟩ := h
  · obtain ⟨i,j,hi,hj,hh⟩ := around_shared e
    rcases hs with ⟨rfl,rfl⟩
    exact ⟨i,j,by simpa only [hi] using he,by simpa only [hj] using he,hh⟩
  · obtain ⟨i,j,hi,hj,hh⟩ := around_shared e
    rcases hs with ⟨rfl,rfl⟩
    exact ⟨j,i,by simpa only [hj] using he,by simpa only [hi] using he,hh.symm⟩

lemma lift_path {n : ℕ} {p q : Pt} {i : Fin 4}
    (hi : sqEdge p i ∉ dragonEdges n) (h : Relation.ReflTransGen (DualAdj n) p q) :
    ∃ j : Fin 4, sqEdge q j ∉ dragonEdges n ∧
      Relation.ReflTransGen (DualAdj (n+1)) (around p i) (around q j) := by
  induction h with
  | refl => exact ⟨i,hi,.refl⟩
  | @tail q r _ hlast ih =>
    obtain ⟨j,hj,h⟩ := ih
    obtain ⟨s,t,hs,ht,he⟩ := dual_across hlast
    have hop := short_dual (join_table (black q) (flags n q) j s (noOpposite n q)
      ((flag_absent n q j).mpr hj) ((flag_absent n q s).mpr hs))
    exact ⟨t,ht,he ▸ h.trans hop⟩

lemma radius_around (p : Pt) (i : Fin 4) :
    p.1.natAbs + p.2.natAbs ≤ (around p i).1.natAbs + (around p i).2.natAbs + 2 := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> simp [around, diagonal] <;> omega

lemma move_right_zero (p : Pt) (k : ℕ) :
    Relation.ReflTransGen (DualAdj 0) p (p + ((k : ℤ),0)) := by
  induction k with
  | zero =>
    have hz : p + ((0 : ℤ), 0) = p := Prod.ext (by simp) (by simp)
    rw [Nat.cast_zero, hz]
  | succ k ih =>
    refine ih.tail ⟨.vert (p.1+(k+1)) p.2, ?_, Or.inr ⟨?_,?_⟩⟩
    · simp [dragonEdges, dragonTurns, traceEdges, stepEdge]
    · apply Prod.ext <;> simp [side1, Nat.cast_succ]
    · apply Prod.ext <;> simp [side2] <;> omega

lemma exterior_zero (p : Pt) : IsExterior 0 p := by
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
lemma edge_exterior (n : ℕ) (p : Pt) (i : Fin 4)
    (hi : sqEdge p i ∉ dragonEdges n) : IsExterior n p := by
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
    change Relation.ReflTransGen (DualAdj (n+1)) (tile q t) (around q j) at hfirst
    exact ⟨around r s, by omega, hp ▸ hfirst.trans hend⟩

lemma bounded_complete (n : ℕ) (p : Pt) (hp : ¬ IsExterior n p) :
    ∀ i : Fin 4, sqEdge p i ∈ dragonEdges n := by
  intro i
  by_contra h
  exact hp (edge_exterior n p i h)
lemma tile_black (p : Pt) (t : Bool) : black (tile p t) = black p := by
  cases hp : black p <;> cases t <;> simp [tile, tileIndex, hp, black_around]

lemma tile_inj : Function.Injective (fun q : Pt × Bool => tile q.1 q.2) := by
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
  (dragonEdges n).image side1 ∪ (dragonEdges n).image side2

lemma squareSupport_iff (n : ℕ) (p : Pt) :
    p ∈ squareSupport n ↔ ∃ i : Fin 4, sqEdge p i ∈ dragonEdges n := by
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
      | horiz x y => exact ⟨1, by simpa [sqEdge,side2] using he⟩
      | vert x y => exact ⟨3, by simpa [sqEdge,side2] using he⟩
  · rintro ⟨i, hi⟩
    unfold squareSupport
    rw [Finset.mem_union]
    fin_cases i
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hi, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, hi, by simp [sqEdge,side2]⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hi, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, hi, by simp [sqEdge,side2]⟩)

abbrev Weight := Bool → (Fin 4 → Bool) → ℤ

def completeWeight : Weight := fun _ f => if ∀ i, f i = true then 1 else 0

def shiftWeight (w : Weight) : Weight := fun b f =>
  w b (f ∘ sourceSide b false) + w b (f ∘ sourceSide b true)

def moment (n : ℕ) (w : Weight) : ℤ :=
  ∑ p ∈ squareSupport n, w (black p) (flags n p)

lemma moment_shift (n : ℕ) (w : Weight) (hzero : ∀ b, w b (fun _ => false) = 0) :
    moment (n+1) w = moment n (shiftWeight w) := by
  let source := squareSupport n ×ˢ (Finset.univ : Finset Bool)
  let target := source.image (fun q : Pt × Bool => tile q.1 q.2)
  have hsub : squareSupport (n+1) ⊆ target := by
    intro p hp
    rcases ht : untile p with ⟨q,t⟩
    have he : tile q t = p := by simpa [ht] using tile_right p
    obtain ⟨i,hi⟩ := (squareSupport_iff _ _).mp hp
    rw [← he, tile_edges] at hi
    have hq : q ∈ squareSupport n := (squareSupport_iff n q).mpr ⟨_,hi⟩
    exact Finset.mem_image.mpr ⟨(q,t), Finset.mem_product.mpr ⟨hq,Finset.mem_univ _⟩, he⟩
  have hzero' (p : Pt) (hp : p ∉ squareSupport (n+1)) : w (black p) (flags (n+1) p) = 0 := by
    have hf : flags (n+1) p = fun _ => false := by
      funext i
      exact (flag_absent _ _ _).mpr fun hi => hp ((squareSupport_iff _ _).mpr ⟨i,hi⟩)
    rw [hf, hzero]
  unfold moment
  rw [Finset.sum_subset hsub (fun p _ hp => hzero' p hp)]
  unfold target source
  rw [Finset.sum_image (fun _ _ _ _ h => tile_inj h), Finset.sum_product]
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

lemma weight_zero (k : ℕ) (b : Bool) : iterWeight k b (fun _ => false) = 0 := by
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
  ((dragonEdges n).image side1).filter fun s => ∀ i : Fin 4, sqEdge s i ∈ dragonEdges n

def squareCount (n : ℕ) : ℤ := (completeSquares n).card

lemma square_moment (n : ℕ) : squareCount n = moment n completeWeight := by
  have hSquares : completeSquares n =
      (squareSupport n).filter (fun s => ∀ i : Fin 4, sqEdge s i ∈ dragonEdges n) := by
    ext p
    simp only [completeSquares, Finset.mem_filter]
    constructor
    · rintro ⟨_, hp⟩
      exact ⟨(squareSupport_iff n p).mpr ⟨0,hp 0⟩, hp⟩
    · rintro ⟨_, hp⟩
      exact ⟨Finset.mem_image.mpr ⟨sqEdge p 0, hp 0, rfl⟩, hp⟩
  unfold squareCount moment completeWeight
  have hm (p : Pt) : ((if ∀ i, flags n p i = true then 1 else 0) : ℤ) =
      if ∀ i, sqEdge p i ∈ dragonEdges n then 1 else 0 := by simp [flags]
  simp only [hm, ← Finset.sum_filter, hSquares]
  simp

/-- The six-step weight identity is a finite check over the four edge flags and two parities. -/
lemma weight_cert : ∀ (b : Bool) (f : Fin 4 → Bool),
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
  exact Finset.sum_congr rfl fun p _ => weight_cert _ _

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
  induction n using Nat.strong_induction_on with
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

def incidentSquare : GridEdge × Bool → (ℤ × ℤ) × Fin 4
  | (.horiz x y, false) => ((x, y), 0)
  | (.horiz x y, true) => ((x, y - 1), 1)
  | (.vert x y, false) => ((x, y), 2)
  | (.vert x y, true) => ((x - 1, y), 3)

def orientedEdge (q : (ℤ × ℤ) × Fin 4) : GridEdge × Bool :=
  (sqEdge q.1 q.2, q.2 == 1 || q.2 == 3)

lemma oriented_incident (e : GridEdge × Bool) :
    orientedEdge (incidentSquare e) = e := by
  rcases e with ⟨e, b⟩
  cases e <;> cases b <;> simp [orientedEdge, incidentSquare, sqEdge]

lemma incident_oriented (q : (ℤ × ℤ) × Fin 4) :
    incidentSquare (orientedEdge q) = q := by
  rcases q with ⟨s, i⟩
  obtain ⟨x, y⟩ := s
  fin_cases i <;> simp [orientedEdge, incidentSquare, sqEdge]

lemma incident_square (e : GridEdge × Bool) :
    (incidentSquare e).1 = if e.2 then side2 e.1 else side1 e.1 := by
  rcases e with ⟨e, b⟩
  cases e <;> cases b <;> rfl

lemma complete_square_bounded (n : ℕ) (s : ℤ × ℤ)
    (h : ∀ i : Fin 4, sqEdge s i ∈ dragonEdges n) : ¬ IsExterior n s := by
  have noStep (t : ℤ × ℤ) : ¬ DualAdj n s t := by
    rintro ⟨e, he, sides⟩
    rcases sides with ⟨hs, _⟩ | ⟨_, hs⟩
    · subst s
      cases e with
      | horiz x y => exact he (by simpa [sqEdge, side1] using h 0)
      | vert x y => exact he (by simpa [sqEdge, side1] using h 2)
    · subst s
      cases e with
      | horiz x y => exact he (by simpa [sqEdge, side2] using h 1)
      | vert x y => exact he (by simpa [sqEdge, side2] using h 3)
  have onlySelf {t : ℤ × ℤ} (path : Relation.ReflTransGen (DualAdj n) s t) : t = s := by
    induction path with
    | refl => rfl
    | tail _ hlast ih =>
      rw [ih] at hlast
      exact (noStep _ hlast).elim
  intro hExterior
  obtain ⟨t, ht, path⟩ := hExterior (s.1.natAbs + s.2.natAbs + 1)
  rw [onlySelf path] at ht
  omega

lemma sides_count (n : ℕ) (h : ∀ s, ¬ IsExterior n s →
    ∀ i : Fin 4, sqEdge s i ∈ dragonEdges n) :
    dragonPerimeter n + 4 * (completeSquares n).card = 2 * (dragonEdges n).card := by
  classical
  let edges := dragonEdges n ×ˢ (univ : Finset Bool)
  let isOutside (e : GridEdge × Bool) := IsExterior n (incidentSquare e).1
  have hs (s : ℤ × ℤ) : s ∈ completeSquares n ↔ ¬ IsExterior n s := by
    constructor
    · intro hm
      exact complete_square_bounded n s (mem_filter.mp hm).2
    · intro hm
      have hall := h s hm
      exact mem_filter.mpr ⟨mem_image.mpr ⟨sqEdge s 0, hall 0, rfl⟩, hall⟩
  have hOut : (edges.filter isOutside).card = dragonPerimeter n := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    unfold dragonPerimeter
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    simp [isOutside, incident_square, add_comm]
  have hIn : (edges.filter (fun e => ¬ isOutside e)).card = (completeSquares n).card * 4 := by
    calc
      _ = ((completeSquares n) ×ˢ (univ : Finset (Fin 4))).card := by
        refine card_nbij' incidentSquare orientedEdge ?_ ?_
          (fun e _ => oriented_incident e) (fun q _ => incident_oriented q)
        · intro e he
          exact mem_product.mpr ⟨(hs _).mpr (mem_filter.mp he).2, mem_univ _⟩
        · intro q hq
          have hm := (mem_filter.mp (mem_product.mp hq).1).2
          refine mem_filter.mpr ⟨mem_product.mpr ⟨hm q.2, mem_univ _⟩, ?_⟩
          simpa only [isOutside, incident_oriented] using (hs _).mp (mem_product.mp hq).1
      _ = _ := by simp
  have hf := edges.card_filter_add_card_filter_not isOutside
  rw [hOut, hIn] at hf
  have ht : edges.card = (dragonEdges n).card * 2 := by simp [edges]
  rw [ht] at hf
  omega

lemma trace_length (p d : ℤ × ℤ) (ts : List Bool) :
    (traceEdges p d ts).length = ts.length + 1 := by
  induction ts generalizing p d with
  | nil => rfl
  | cons t ts ih => simp [traceEdges, ih, Nat.add_comm]

lemma turn_length (n : ℕ) : (dragonTurns n).length + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dragonTurns, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_reverse, pow_succ]
    omega

def candidate (n : ℕ) : ℤ := 2 * 2 ^ n - 4 * (completeSquares n).card

lemma candidate_eq (h : ∀ n : ℕ, ((completeSquares (n + 3)).card : ℤ) =
    (completeSquares (n + 2)).card + 2 * (completeSquares n).card + 2 ^ n - 1)
    (n : ℕ) : candidate n = a227036 n := by
  induction n using Nat.strong_induction_on with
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

lemma perimeter_exact (n : ℕ) : (dragonPerimeter n : ℤ) = a227036 n := by
  have he : (dragonEdges n).card = 2 ^ n := by
    unfold dragonEdges
    rw [List.toFinset_card_of_nodup (edge_nodup n), trace_length, turn_length]
  have hs := sides_count n (bounded_complete n)
  rw [he] at hs
  have hs' : (dragonPerimeter n : ℤ) + 4 * (completeSquares n).card = 2 * 2 ^ n := by
    exact_mod_cast hs
  rw [← candidate_eq square_recurrence n, candidate]
  omega

end OMA.S_oeis_a227036

theorem OMA.solution : type_of% @OMA.S_oeis_a227036.main :=
  OMA.S_oeis_a227036.perimeter_exact
