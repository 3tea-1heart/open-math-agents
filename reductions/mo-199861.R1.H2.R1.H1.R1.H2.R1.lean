import OMAReductions.R_mo_199861_R1_H2_R1_H1_R1

-- Reduction mo-199861.R1.H2.R1.H1.R1.H2.R1 of step mo-199861.R1.H2.R1.H1.R1.H2
-- Credit: @czm111111

namespace OMA.R_mo_199861_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_199861

/-!
An omitted pair of neighbours forces the entire sequence of turns at
the corner. It suffices to test the first two visits, with no prescribed
visiting times. The excursion between them winds around the torus.
In particular it visits every column strictly between the two hits.

We keep the two coordinates in ℤ until projecting back to the torus.
For the second corner type it is the path with the first and last edges
removed that has horizontal initial and vertical final direction.
-/

private theorem east_next {n : ℕ} (t : ℕ) :
    st n (1,0) (t+1) = step (st n (1,0) t) := Function.iterate_succ_apply' ..

private theorem next_pos {n : ℕ} (t : ℕ) :
    (st n (1,0) (t+1)).pos = (st n (1,0) t).pos +
      (((st n (1,0) (t+1)).dir.1 : ZMod n), ((st n (1,0) (t+1)).dir.2 : ZMod 6)) := by
  rw [east_next]
  rfl

private theorem direction (n t : ℕ) :
    (t % 2 = 0 ∧ ((st n (1,0) t).dir = (1,0) ∨ (st n (1,0) t).dir = (-1,0))) ∨
    (t % 2 = 1 ∧ ((st n (1,0) t).dir = (0,1) ∨ (st n (1,0) t).dir = (0,-1))) := by
  induction t with
  | zero => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | succ t ih =>
    rw [east_next]
    rcases ih with ⟨ht,h⟩|⟨ht,h⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rcases h with h|h <;> cases b : (st n (1,0) t).black (st n (1,0) t).pos <;> simp [step,h,b]
    · refine Or.inl ⟨by omega, ?_⟩
      rcases h with h|h <;> cases b : (st n (1,0) t).black (st n (1,0) t).pos <;> simp [step,h,b]

/-- Signed displacement and the intermediate value property for the
horizontal projection of any time interval. -/
theorem lift_interval (n u v : ℕ) (huv : u ≤ v) :
    ∃ a b : ℤ,
      (st n (1,0) v).pos.1 = (st n (1,0) u).pos.1 + (a : ZMod n) ∧
      (st n (1,0) v).pos.2 = (st n (1,0) u).pos.2 + (b : ZMod 6) ∧
      |a| ≤ (↑(v / 2) : ℤ) - ↑(u / 2) ∧
      a % 2 = ((↑(v / 2) : ℤ) - ↑(u / 2)) % 2 ∧
      b % 2 = ((↑((v+1) / 2) : ℤ) - ↑((u+1) / 2)) % 2 ∧
      ∀ z : ℤ, min 0 a ≤ z → z ≤ max 0 a →
        ∃ t, u ≤ t ∧ t ≤ v ∧ (st n (1,0) t).pos.1 = (st n (1,0) u).pos.1 + (z : ZMod n) := by
  induction v, huv using Nat.le_induction with
  | base =>
    refine ⟨0,0,by simp,by simp,by simp,by simp,by simp,?_⟩
    intro z zl zh
    have hz : z = 0 := by omega
    exact ⟨u, le_rfl, le_rfl, by simp [hz]⟩
  | succ v huv ih =>
    obtain ⟨a,b,hx,hy,ha,pa,pb,meet⟩ := ih
    let d := (st n (1,0) (v+1)).dir
    have stepX : (st n (1,0) (v+1)).pos.1 =
        (st n (1,0) u).pos.1 + ((a + d.1 : ℤ) : ZMod n) := by
      rw [next_pos v, Prod.fst_add, hx, Int.cast_add, add_assoc]
    have stepY : (st n (1,0) (v+1)).pos.2 =
        (st n (1,0) u).pos.2 + ((b + d.2 : ℤ) : ZMod 6) := by
      rw [next_pos v, Prod.snd_add, hy, Int.cast_add, add_assoc]
    have dirs : ((v+1) % 2 = 0 ∧ (d.1 = 1 ∨ d.1 = -1) ∧ d.2 = 0) ∨
        ((v+1) % 2 = 1 ∧ d.1 = 0 ∧ (d.2 = 1 ∨ d.2 = -1)) := by
      unfold d
      rcases direction n (v+1) with ⟨h,g|g⟩|⟨h,g|g⟩ <;> simp [h,g]
    refine ⟨a+d.1, b+d.2, stepX, stepY, ?_, ?_, ?_, ?_⟩
    · rw [abs_le] at ha ⊢
      omega
    · omega
    · omega
    · intro z zl zh
      by_cases eq : z = a + d.1
      · subst z
        exact ⟨v+1,by omega,le_rfl,stepX⟩
      obtain ⟨t,lt,ht,et⟩ := meet z (by omega) (by omega)
      exact ⟨t,lt,by omega,et⟩

/-- A closed interval from a horizontal to a vertical arrival winds
nontrivially because its vertical displacement is a multiple of six. -/
theorem span {n u v : ℕ} (hn : 5 ≤ n) (lt : u < v)
    (hu : u % 2 = 0) (hv : v % 2 = 1)
    (same : (st n (1,0) u).pos = (st n (1,0) v).pos) :
    2*n+1 ≤ v-u ∧ (v-u) % 4 = 3 ∧
      ∀ c : ZMod n, ∃ t, u ≤ t ∧ t ≤ v ∧ (st n (1,0) t).pos.1 = c := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,hx,hy,ha,pa,pb,meet⟩ := lift_interval n u v lt.le
  rw [← same] at hx hy
  have dx : (n : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp
    (add_left_cancel (hx.symm.trans (add_zero _).symm))
  have dy : (6 : ℤ) ∣ b := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd b 6).mp
      (add_left_cancel (hy.symm.trans (add_zero _).symm))
    exact_mod_cast this
  have nz : a ≠ 0 := by omega
  have ad : (n : ℤ) ∣ |a| := by
    rcases le_total 0 a with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, dvd_neg]
  have len : (n : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.mpr nz) ad
  refine ⟨by omega, by omega, ?_⟩
  intro c
  let x := (st n (1,0) u).pos.1
  rcases le_total 0 a with pos|neg
  · rw [abs_of_nonneg pos] at len
    have h := (c-x).val_lt
    obtain ⟨t,l,r,eq⟩ := meet (↑(c-x).val) (by omega) (by omega)
    refine ⟨t,l,r,?_⟩
    change (st n (1,0) t).pos.1 = x + ((↑(c-x).val : ℤ) : ZMod n) at eq
    simpa using eq
  · rw [abs_of_nonpos neg] at len
    have h := (x-c).val_lt
    obtain ⟨t,l,r,eq⟩ := meet (-↑(x-c).val) (by omega) (by omega)
    refine ⟨t,l,r,?_⟩
    change (st n (1,0) t).pos.1 = x + ((-↑(x-c).val : ℤ) : ZMod n) at eq
    rw [eq, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    abel

private theorem predecessor {n : ℕ} (hn : 5 ≤ n) (t : ℕ) :
    ∃ i, (st n (1,0) i).pos = (st n (1,0) t).pos -
      (((st n (1,0) t).dir.1 : ZMod n), ((st n (1,0) t).dir.2 : ZMod 6)) := by
  cases t with
  | zero =>
    have : Fact (1 < n) := ⟨by omega⟩
    refine ⟨3, ?_⟩
    have h6 : (1 : ZMod 6) ≠ 0 := by decide
    simp [st, Function.iterate_succ_apply', step, h6]
  | succ t =>
    refine ⟨t, ?_⟩
    rw [next_pos t, add_sub_cancel_right]

private theorem unchanged {n : ℕ} (q : ZMod n × ZMod 6)
    {u v : ℕ} (h : u ≤ v) (gap : ∀ i, u ≤ i → i < v → (st n (1,0) i).pos ≠ q) :
    (st n (1,0) v).black q = (st n (1,0) u).black q := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    have e := (gap v hv (Nat.lt_succ_self v)).symm
    rw [east_next]
    simp only [step, Function.update_of_ne e]
    exact ih (fun i hi hi' => gap i hi (by omega))

/-- A black visit guarantees the existence of the first two visits,
even when the supplied white visit was later than that black visit. -/
theorem first_two {n : ℕ} (q : ZMod n × ZMod 6) (t : ℕ)
    (hit : (st n (1,0) t).pos = q) (black : (st n (1,0) t).black q = true) :
    ∃ u v : ℕ, u < v ∧ v ≤ t ∧
      (st n (1,0) u).pos = q ∧ (st n (1,0) v).pos = q ∧
      (st n (1,0) u).black q = false ∧ (st n (1,0) v).black q = true ∧
      (∀ i < u, (st n (1,0) i).pos ≠ q) ∧
      (∀ i, u < i → i < v → (st n (1,0) i).pos ≠ q) := by
  classical
  have ex : ∃ i, (st n (1,0) i).pos = q := ⟨t, hit⟩
  let u := Nat.find ex
  have hu : (st n (1,0) u).pos = q := Nat.find_spec ex
  have early : ∀ i < u, (st n (1,0) i).pos ≠ q := fun _ e => Nat.find_min ex e
  have wu : (st n (1,0) u).black q = false :=
    unchanged q (Nat.zero_le u) (fun i _ e => early i e)
  have hu' : u < t := lt_of_le_of_ne (Nat.find_min' ex hit) (fun e => by
    change u = t at e
    rw [e, black] at wu
    contradiction)
  have ret : ∃ j, u < j ∧ (st n (1,0) j).pos = q := ⟨t, hu', hit⟩
  let v := Nat.find ret
  have hv : u < v ∧ (st n (1,0) v).pos = q := Nat.find_spec ret
  have gap : ∀ i, u < i → i < v → (st n (1,0) i).pos ≠ q :=
    fun _ h1 h2 eq => Nat.find_min ret h2 ⟨h1, eq⟩
  refine ⟨u,v,hv.1,Nat.find_min' ret ⟨hu',hit⟩,hu,hv.2,wu,?_,early,gap⟩
  rw [unchanged q (show u+1 ≤ v from hv.1) (fun i h e => gap i h e), east_next]
  simp [step, hu, wu]

/-- All possible turns at a point whose north neighbour is missed.
Each alternative also determines a horizontal neighbour that was used. -/
theorem forced {n : ℕ} (hn : 5 ≤ n) {x : ZMod n} {y : ZMod 6}
    (noN : ¬ ∃ t, (st n (1,0) t).pos = (x,y+1))
    {t : ℕ} (hit : (st n (1,0) t).pos = (x,y)) :
    let s := st n (1,0) t
    let V := fun c => ∃ i, (st n (1,0) i).pos = (c,y)
    (s.black (x,y) = false → (s.dir = (1,0) ∧ V (x-1)) ∨ (s.dir = (0,1) ∧ V (x+1))) ∧
    (s.black (x,y) = true → (s.dir = (0,1) ∧ V (x-1)) ∨ (s.dir = (-1,0) ∧ V (x+1))) := by
  obtain ⟨i,hi⟩ := predecessor hn t
  rw [hit] at hi
  dsimp only
  constructor
  · intro w
    rcases direction n t with ⟨_,d|d⟩|⟨_,d|d⟩
    · exact Or.inl ⟨d,i,by simpa [d] using hi⟩
    · exact (noN ⟨t+1,by simp [east_next, step, hit, w, d]⟩).elim
    · exact Or.inr ⟨d,t+1,by simp [east_next, step, hit, w, d]⟩
    · exact (noN ⟨i,by simpa [d] using hi⟩).elim
  · intro b
    rcases direction n t with ⟨_,d|d⟩|⟨_,d|d⟩
    · exact (noN ⟨t+1,by simp [east_next, step, hit, b, d]⟩).elim
    · exact Or.inr ⟨d,i,by simpa [d] using hi⟩
    · exact Or.inl ⟨d,t+1,by simp [east_next, step, hit, b, d, sub_eq_add_neg]⟩
    · exact (noN ⟨i,by simpa [d] using hi⟩).elim

/-- East on white, north on black. The first step preserves the column. -/
theorem east_north {n u v : ℕ} (hn : 5 ≤ n) (lt : u < v)
    (same : (st n (1,0) u).pos = (st n (1,0) v).pos)
    (h : (st n (1,0) u).dir = (1,0)) (k : (st n (1,0) v).dir = (0,1)) :
    2*n+1 ≤ v-u ∧ (v-u) % 4 = 3 ∧
      ∀ c : ZMod n, ∃ t, u < t ∧ t < v ∧ (st n (1,0) t).pos.1 = c := by
  have hu : u % 2 = 0 := by
    rcases direction n u with a|a
    · exact a.1
    · simp [h] at a
  have hv : v % 2 = 1 := by
    rcases direction n v with a|a
    · simp [k] at a
    · exact a.1
  obtain ⟨len,rem,meet⟩ := span hn lt hu hv same
  refine ⟨len,rem,?_⟩
  intro c
  obtain ⟨t,lo,up,ht⟩ := meet c
  by_cases e : t = u ∨ t = v
  · refine ⟨u+1,by omega,by omega,?_⟩
    have hh : (st n (1,0) u).pos.1 = c := by
      rcases e with rfl|rfl
      · exact ht
      · rw [same,ht]
    rw [east_next]
    cases b : (st n (1,0) u).black (st n (1,0) u).pos <;> simp [step,h,b,hh]
  exact ⟨t,by omega,by omega,ht⟩

/-- North on white, west on black. The two horizontal edges at the
corner cancel, leaving a winding excursion at the east neighbour. -/
theorem north_west {n u v : ℕ} (hn : 5 ≤ n) (lt : u < v)
    (same : (st n (1,0) u).pos = (st n (1,0) v).pos)
    (w : (st n (1,0) u).black (st n (1,0) u).pos = false)
    (h : (st n (1,0) u).dir = (0,1)) (k : (st n (1,0) v).dir = (-1,0)) :
    2*n+3 ≤ v-u ∧ (v-u) % 4 = 1 ∧
      ∀ c : ZMod n, ∃ t, u < t ∧ t < v ∧ (st n (1,0) t).pos.1 = c := by
  have hu : u % 2 = 1 := by
    rcases direction n u with a|a
    · simp [h] at a
    · exact a.1
  have hv : v % 2 = 0 := by
    rcases direction n v with a|a
    · exact a.1
    · simp [k] at a
  have first : (st n (1,0) (u+1)).pos = (st n (1,0) u).pos + (1,0) := by
    simp [east_next, step, h, w]
  have last : (st n (1,0) (v-1)).pos = (st n (1,0) v).pos + (1,0) := by
    have back := next_pos (n := n) (v-1)
    rw [show v-1+1=v by omega,k] at back
    simpa [sub_eq_add_neg] using (eq_sub_of_add_eq back.symm)
  have large : u+1 < v-1 := by
    have ne : v ≠ u+1 := by
      rintro rfl
      have : Fact (1 < n) := ⟨by omega⟩
      have nz : (1 : ZMod n) ≠ 0 := one_ne_zero
      have eq := congrArg Prod.fst (same.trans first)
      simp [nz] at eq
    omega
  have inner : (st n (1,0) (u+1)).pos = (st n (1,0) (v-1)).pos := by
    rw [first, last, same]
  obtain ⟨len,rem,meet⟩ := span hn large (by omega) (by omega) inner
  refine ⟨by omega,by omega,?_⟩
  intro c
  obtain ⟨t,lo,up,ht⟩ := meet c
  exact ⟨t,by omega,by omega,ht⟩

/-- A column containing no run of three visited cells is a disjoint union
of vertical pairs and isolated cells. -/
private theorem unique_partner {n : ℕ} {c : ZMod n} {V : ZMod n × ZMod 6 → Prop}
    (no : ¬ ∃ y, V (c,y-1) ∧ V (c,y) ∧ V (c,y+1))
    {p q r : ZMod n × ZMod 6} (hp : V p) (hq : V q) (hr : V r)
    (pc : p.1 = c) (qc : q.1 = p.1) (rc : r.1 = p.1)
    (pq : q.2 = p.2+1 ∨ q.2 = p.2-1)
    (pr : r.2 = p.2+1 ∨ r.2 = p.2-1) : q = r := by
  obtain ⟨x,y⟩ := p
  obtain ⟨w,z⟩ := q
  obtain ⟨b,d⟩ := r
  dsimp at pc qc rc pq pr
  subst x w b
  rcases pq with rfl|rfl <;> rcases pr with rfl|rfl
  · rfl
  · exact (no ⟨y,hr,hp,hq⟩).elim
  · exact (no ⟨y,hq,hp,hr⟩).elim
  · rfl

private theorem vertical {n i : ℕ} (ie : i % 2 = 0) :
    let p := (st n (1,0) i).pos
    let q := (st n (1,0) (i+1)).pos
    q.1 = p.1 ∧ (q.2 = p.2+1 ∨ q.2 = p.2-1) ∧ q ≠ p := by
  dsimp only
  have hn : (1 : ZMod 6) ≠ 0 := by decide
  rw [next_pos]
  rcases direction n (i+1) with a|⟨_,d|d⟩
  · omega
  · simp [d,hn]
  · simp [d,hn,sub_eq_add_neg]

/-- A vertical pair has matched colours at every even time as long as
neither endpoint has another visited vertical neighbour. -/
theorem matched {n T : ℕ} {c : ZMod n} {V : ZMod n × ZMod 6 → Prop}
    (seen : ∀ i, i ≤ T → V (st n (1,0) i).pos)
    (no : ¬ ∃ y, V (c,y-1) ∧ V (c,y) ∧ V (c,y+1))
    {p q : ZMod n × ZMod 6} (hp : V p) (hq : V q)
    (pc : p.1 = c) (qc : q.1 = p.1)
    (pq : q.2 = p.2+1 ∨ q.2 = p.2-1) (ne : q ≠ p)
    (i : ℕ) (ie : i % 2 = 0) (it : i ≤ T) :
    (st n (1,0) i).black p = (st n (1,0) i).black q := by
  have qp : p.2 = q.2+1 ∨ p.2 = q.2-1 := by
    rcases pq with e|e
    · right; rw [e,add_sub_cancel_right]
    · left; rw [e,sub_add_cancel]
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => omega
  | more i ih _ =>
    have ei : i % 2 = 0 := by omega
    have prev := ih ei (by omega)
    let a := (st n (1,0) i).pos
    let b := (st n (1,0) (i+1)).pos
    have ha : V a := seen i (by omega)
    have hb : V b := seen (i+1) (by omega)
    have ba : b.1 = a.1 ∧ (b.2 = a.2+1 ∨ b.2 = a.2-1) ∧ b ≠ a := vertical ei
    have ab : a.2 = b.2+1 ∨ a.2 = b.2-1 := by
      rcases ba.2.1 with e|e
      · right; rw [e,add_sub_cancel_right]
      · left; rw [e,sub_add_cancel]
    have pairs : (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b) := by
      by_cases ap : a = p
      · rw [ap] at ba
        exact Or.inl ⟨ap, unique_partner no hp hb hq pc ba.1 qc ba.2.1 pq⟩
      by_cases aq : a = q
      · rw [aq] at ba
        exact Or.inr (Or.inl ⟨aq,unique_partner no hq hb hp (qc.trans pc) ba.1 qc.symm ba.2.1 qp⟩)
      by_cases bp : b = p
      · rw [bp] at ba ab
        exact (aq (unique_partner no hp ha hq pc ba.1.symm qc ab pq)).elim
      by_cases bq : b = q
      · rw [bq] at ba ab
        exact (ap (unique_partner no hq ha hp (qc.trans pc) ba.1.symm qc.symm ab qp)).elim
      exact Or.inr (Or.inr ⟨Ne.symm ap,Ne.symm bp,Ne.symm aq,Ne.symm bq⟩)
    have flip (r : ZMod n × ZMod 6) : (st n (1,0) (i+2)).black r =
        (if r = b then !(if b = a then !(st n (1,0) i).black a else (st n (1,0) i).black b)
         else if r = a then !(st n (1,0) i).black a else (st n (1,0) i).black r) := by
      have upd (j : ℕ) (s : ZMod n × ZMod 6) : (st n (1,0) (j+1)).black s =
          (if s = (st n (1,0) j).pos then !(st n (1,0) j).black (st n (1,0) j).pos
            else (st n (1,0) j).black s) := by
        rw [east_next]
        simp only [step,Function.update_apply]
      rw [upd (i+1),upd i,upd i]
    rw [flip p, flip q]
    rcases pairs with ⟨ap,bq⟩|⟨aq,bp⟩|⟨pa,pb,qa,qb⟩
    · simp [ap,bq,ne,ne.symm,prev]
    · simp [aq,bp,ne,ne.symm,prev]
    · simp [pa,pb,qa,qb,prev]

/-- Two equal colours give two equal turns, hence a reflection. -/
theorem reflect {n T : ℕ} {c : ZMod n} {V : ZMod n × ZMod 6 → Prop}
    (seen : ∀ i, i ≤ T → V (st n (1,0) i).pos)
    (no : ¬ ∃ y, V (c,y-1) ∧ V (c,y) ∧ V (c,y+1))
    {i : ℕ} (ie : i % 2 = 0) (it : i+1 ≤ T) (x : (st n (1,0) i).pos.1 = c) :
    (st n (1,0) (i+2)).dir = -(st n (1,0) i).dir := by
  obtain ⟨col,adj,ne⟩ := vertical (n := n) ie
  have same := matched seen no (seen i (by omega)) (seen (i+1) it) x col adj ne i ie (by omega)
  have hc : (st n (1,0) (i+1)).black (st n (1,0) (i+1)).pos =
      (st n (1,0) i).black (st n (1,0) i).pos := by
    rw [same]
    conv => lhs; arg 1; rw [east_next]
    exact Function.update_of_ne ne ..
  rw [east_next (i+1)]
  simp only [step, hc]
  rw [east_next]
  cases b : (st n (1,0) i).black (st n (1,0) i).pos <;> ext <;> simp [step,b]

private theorem seam {n : ℕ} (hn : 5 ≤ n) (c x : ZMod n) :
    (if x+1 = c then n else (x+1-c).val) = (x-c).val+1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hlt := (x-c).val_lt
  have e : (x+1-c).val = ((x-c).val + 1) % n := by
    rw [show x+1-c = x-c+1 by abel, ZMod.val_add, ZMod.val_one]
  by_cases h : x+1 = c
  · rw [if_pos h]
    rw [h,sub_self,ZMod.val_zero] at e
    by_contra ne
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  · rw [if_neg h]
    have ne : (x-c).val + 1 ≠ n := by
      intro bad
      rw [bad, Nat.mod_self] at e
      exact h (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp e))
    rwa [Nat.mod_eq_of_lt (by omega)] at e

/-- Cut the torus open at a column with no visited triple. The horizontal
walk reflects there. Duplicate that column, using endpoint n for eastward
arrivals and 0 for westward arrivals. Each two ant steps now change the
new coordinate by exactly one. Opposite crossings of a horizontal edge
at equal times modulo four are impossible on this interval. -/
theorem triple {n u v : ℕ} (hn : 5 ≤ n) (lt : u < v)
    (ue : u % 2 = 0) (ve : v % 2 = 0) (phase : (v-u) % 4 = 0)
    (du : (st n (1,0) u).dir = (1,0)) (dv : (st n (1,0) v).dir = (-1,0))
    (edge : (st n (1,0) u).pos.1 = (st n (1,0) v).pos.1 + 1) :
    let V := fun c y => ∃ i ≤ v, (st n (1,0) i).pos = (c,y)
    ∀ c, ∃ y, V c (y-1) ∧ V c y ∧ V c (y+1) := by
  intro V c
  by_contra no
  let U := fun p => ∃ i ≤ v, (st n (1,0) i).pos = p
  have seen : ∀ i, i ≤ v → U (st n (1,0) i).pos := fun i h => ⟨i,h,rfl⟩
  let X := fun i => (st n (1,0) i).pos.1
  let D := fun i => (st n (1,0) i).dir
  let F := fun i => if X i = c ∧ D i = (1,0) then n else (X i - c).val
  have swap (i : ℕ) (ie : i % 2 = 0) (iv : i+2 ≤ v) :
      F (i+2) = F i + 1 ∨ F i = F (i+2) + 1 := by
    have hc : X i = c → D (i+2) = - D i := reflect seen (c := c) no ie (by omega)
    have next : X (i+2) = X i + ((D (i+2)).1 : ZMod n) := by
      dsimp only [X,D]
      rw [next_pos (i+1),Prod.fst_add,(vertical (n := n) ie).1]
    have hor : D i = (1,0) ∨ D i = (-1,0) := by
      rcases direction n i with a|a
      · exact a.2
      · omega
    have hor' : D (i+2) = (1,0) ∨ D (i+2) = (-1,0) := by
      rcases direction n (i+2) with a|a
      · exact a.2
      · omega
    rcases hor' with e|e
    · left
      have h : ¬ (X i = c ∧ D i = (1,0)) := by
        rintro ⟨x,d⟩
        have bad := hc x
        simp [e,d] at bad
      have stepX : X (i+2) = X i + 1 := by simpa [e] using next
      change F (i+2) = (if X i = c ∧ D i = (1,0) then n else (X i - c).val) + 1
      rw [if_neg h]
      simpa [F,e,stepX] using seam hn c (X i)
    · right
      have h : X i = c → D i = (1,0) := by
        intro x
        rcases hor with d|d
        · exact d
        · have bad := hc x
          simp [e,d] at bad
      have stepX : X (i+2) + 1 = X i := by rw [next]; simp [e]
      have cut := seam hn c (X (i+2))
      rw [stepX] at cut
      by_cases x : X i = c
      · simpa [F,e,x,h x] using cut
      · simpa [F,e,x] using cut
  have parity (i : ℕ) (ie : i % 2 = 0) (iv : i ≤ v) : (F i + i/2) % 2 = F 0 % 2 := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => omega
    | more i ih _ =>
      have a := ih (by omega) (by omega)
      have b := swap i (by omega) iv
      omega
  have hu := parity u ue lt.le
  have hv := parity v ve le_rfl
  have diff : F u = F v + 1 := by
    simpa [F,X,D,du,dv,edge] using seam hn c (st n (1,0) v).pos.1
  omega

/- The remaining tests concern first returns at a specified corner.
The open time interval must meet every column. In the closed prefix up
to the indicated bound each column must even contain a consecutive
triple. The visits making up a triple need not be consecutive in time. -/

/-- East to north, the horizontal edge to the west is traversed both ways. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ (x : ZMod n) (y : ZMod 6) (u v : ℕ),
    let P := fun i => (st n (1,0) i).pos
    let V := fun a b => ∃ i ≤ v+1, P i = (a,b)
    u < v → P u = (x,y) → P v = (x,y) →
    (∀ i < u, P i ≠ (x,y)) → (∀ i, u < i → i < v → P i ≠ (x,y)) →
    (st n (1,0) u).dir = (1,0) → (st n (1,0) v).dir = (0,1) →
    2*n+1 ≤ v-u → (v-u) % 4 = 3 →
    (∀ c, ∃ i, u < i ∧ i < v ∧ (P i).1 = c) →
    (∀ c, ∃ z, V c (z-1) ∧ V c z ∧ V c (z+1)) →
    (∃ i, P i = (x+1,y)) ∨ ∃ i, P i = (x,y+1)

/-- North to west, the horizontal edge to the east is traversed both ways. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ (x : ZMod n) (y : ZMod 6) (u v : ℕ),
    let P := fun i => (st n (1,0) i).pos
    let V := fun a b => ∃ i ≤ v, P i = (a,b)
    u < v → P u = (x,y) → P v = (x,y) →
    (∀ i < u, P i ≠ (x,y)) → (∀ i, u < i → i < v → P i ≠ (x,y)) →
    (st n (1,0) u).dir = (0,1) → (st n (1,0) v).dir = (-1,0) →
    2*n+3 ≤ v-u → (v-u) % 4 = 1 →
    (∀ c, ∃ i, u < i ∧ i < v ∧ (P i).1 = c) →
    (∀ c, ∃ z, V c (z-1) ∧ V c z ∧ V c (z+1)) →
    (∃ i, P i = (x-1,y)) ∨ ∃ i, P i = (x,y+1)

theorem main : H1 → H2 → OMA.R_mo_199861_R1_H2_R1_H1_R1.H2 := by
  intro ne nw n hn odd x y _u t _a _b V _ ht _ bt
  obtain ⟨u,v,lt,_,pu,pv,wu,bv,early,gap⟩ := first_two (x,y) t ht bt
  constructor
  · intro _ _
    by_contra missing
    have noE : ¬ V (x+1) y := fun h => missing (Or.inl h)
    have noN : ¬ V x (y+1) := fun h => missing (Or.inr h)
    have du := ((forced hn noN pu).1 wu).resolve_right (fun h => noE h.2) |>.1
    have dv := ((forced hn noN pv).2 bv).resolve_right (fun h => noE h.2) |>.1
    obtain ⟨len,rem,meet⟩ := east_north hn lt (pu.trans pv.symm) du dv
    have ue : u % 2 = 0 := by
      rcases direction n u with a|a
      · exact a.1
      · simp [du] at a
    have stepD : (st n (1,0) (v+1)).dir = (-1,0) := by
      simp [east_next,step,dv,pv,bv]
    have edge : (st n (1,0) u).pos.1 = (st n (1,0) (v+1)).pos.1 + 1 := by
      rw [next_pos,stepD,pu,pv]
      simp
    have runs := triple hn (show u < v+1 by omega) ue (by omega) (by omega) du stepD edge
    exact missing (ne n hn odd x y u v lt pu pv early gap du dv len rem meet runs)
  · intro _ _
    by_contra missing
    have noW : ¬ V (x-1) y := fun h => missing (Or.inl h)
    have noN : ¬ V x (y+1) := fun h => missing (Or.inr h)
    have du := ((forced hn noN pu).1 wu).resolve_left (fun h => noW h.2) |>.1
    have dv := ((forced hn noN pv).2 bv).resolve_left (fun h => noW h.2) |>.1
    obtain ⟨len,rem,meet⟩ := north_west hn lt (pu.trans pv.symm) (by rwa [pu]) du dv
    have ve : v % 2 = 0 := by
      rcases direction n v with a|a
      · exact a.1
      · simp [dv] at a
    have stepD : (st n (1,0) (u+1)).dir = (1,0) := by
      simp [east_next,step,du,pu,wu]
    have edge : (st n (1,0) (u+1)).pos.1 = (st n (1,0) v).pos.1 + 1 := by
      rw [next_pos,stepD,pu,pv]
      simp
    have runs := triple hn (show u+1 < v by omega) (by omega) ve (by omega) stepD dv edge
    exact missing (nw n hn odd x y u v lt pu pv early gap du dv len rem meet runs)

end OMA.R_mo_199861_R1_H2_R1_H1_R1_H2_R1
