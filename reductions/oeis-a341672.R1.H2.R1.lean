import OMAReductions.R_oeis_a341672_R1

-- Reduction oeis-a341672.R1.H2.R1 of step oeis-a341672.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a341672_R1_H2_R1

-- The columns occupied by the ball grow monotonically. Compare the new
-- layer to twice their number by tracking both ends of each column.
-- An old end which still survives has a prime label. Around such a point,
-- every prime-free square perimeter far enough from the origin gives many
-- cells with arrival times close to n. Counting incidences controls every
-- bounded local prime multiplicity. Only the dense neighborhoods remain.

open OMA.S_oeis_a341672 Filter
open scoped Classical Topology
noncomputable section

/-- Cells first reached at time n strictly inside the vertical range of their
column at that time contribute sublinearly. -/
def H1 : Prop :=
  let B (n : ℕ) := {p : ℤ × ℤ | ∃ j < n, R j p}
  let h (s : Bool) (p : ℤ × ℤ) := if s then p.2 else -p.2
  let peak (n : ℕ) (s : Bool) (p : ℤ × ℤ) :=
    p ∈ B n ∧ ∀ q ∈ B n, q.1 = p.1 → h s q ≤ h s p
  ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop,
    let L := {p : ℤ × ℤ | R n p ∧ ∀ i < n, ¬R i p}
    ({p ∈ L | ∀ s, ¬peak (n+1) s p}.ncard : ℝ) ≤ u*n

/-- On arbitrarily large fixed scales t, at most n/t old column ends survive
to time n with more than t prime labels within sup distance 8t², eventually in n. -/
def H2 : Prop :=
  let B (n : ℕ) := {p : ℤ × ℤ | ∃ j < n, R j p}
  let h (s : Bool) (p : ℤ × ℤ) := if s then p.2 else -p.2
  let peak (n : ℕ) (s : Bool) (p : ℤ × ℤ) :=
    p ∈ B n ∧ ∀ q ∈ B n, q.1 = p.1 → h s q ≤ h s p
  let d (p q : ℤ × ℤ) := max (q.1-p.1).natAbs (q.2-p.2).natAbs
  ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧ ∀ᶠ n : ℕ in atTop,
    let S := {p ∈ B n | ∃ s, peak (n+1) s p}
    {p ∈ S | t < {q | d p q ≤ 4*(2*t^2) ∧ (num q).Prime}.ncard}.ncard * t ≤ n

lemma walk_info {i : ℕ} {p : (ℤ × ℤ)} (h : R i p) :
    p.1.natAbs + p.2.natAbs ≤ i ∧ (p.1+p.2-(i:ℤ))%2 = 0 := by
  induction i generalizing p with
  | zero => simp [R] at h; subst p; decide
  | succ i ih =>
    rw [R] at h
    obtain ⟨q,hq,_,hr⟩ := h
    have := ih hr
    unfold adj at hq
    omega

lemma extension {p q : (ℤ × ℤ)} {j : ℕ} (h : R j p) (hp : ¬(num p).Prime)
    (ha : adj q p) : R (j+1) q := by
  rw [R]
  exact ⟨p,ha,hp,h⟩

lemma split_bound {α : Type} (A B : Set α) (ha : A.Finite) (hb : B.Finite) :
    A.ncard ≤ (A \ B).ncard + B.ncard := by
  rw [Set.ncard_sdiff_add_ncard _ _ ha hb]
  exact Set.ncard_le_ncard Set.subset_union_left (ha.union hb)

lemma straight (f : ℤ → (ℤ × ℤ)) (ha : ∀ x y : ℤ, (x-y).natAbs = 1 → adj (f x) (f y))
    {i : ℕ} {u v : ℤ} (h : R i (f u))
    (hc : ∀ w, min u v ≤ w → w ≤ max u v → ¬(num (f w)).Prime) :
    R (i+(v-u).natAbs) (f v) := by
  generalize he : (v-u).natAbs = d
  induction d generalizing v with
  | zero =>
    have : v = u := by omega
    subst v
    exact h
  | succ d ih =>
    let w := if u < v then v-1 else v+1
    have hw : min u v ≤ w ∧ w ≤ max u v := by unfold w; split <;> omega
    have h₁ : (w-u).natAbs = d := by unfold w; split <;> omega
    have h₂ : (v-w).natAbs = 1 := by unfold w; split <;> omega
    have h₃ := ih (v:=w) (fun z lo hi => hc z (by omega) (by omega)) h₁
    exact extension h₃ (hc w hw.1 hw.2) (ha _ _ h₂)

lemma horiz (y : ℤ) (x z : ℤ) (h : (x-z).natAbs = 1) : adj (x,y) (z,y) := by
  simp [adj,h]

lemma vert (x : ℤ) (y z : ℤ) (h : (y-z).natAbs = 1) : adj (x,y) (x,z) := by
  simp [adj,h]

lemma incidence {U V : Set (ℤ × ℤ)} (hu : U.Finite) (hv : V.Finite) (r : (ℤ × ℤ) → (ℤ × ℤ) → Prop)
    {a b : ℕ} (hl : ∀ p ∈ U, a ≤ {q ∈ V | r p q}.ncard)
    (hh : ∀ q ∈ V, {p ∈ U | r p q}.ncard ≤ b) :
    U.ncard * a ≤ V.ncard * b := by
  rw [Set.ncard_eq_toFinset_card _ hu,Set.ncard_eq_toFinset_card _ hv]
  apply Finset.card_mul_le_card_mul r
  · intro p hp
    have e : (Finset.bipartiteAbove r hv.toFinset p : Set (ℤ × ℤ)) = {q ∈ V | r p q} := by
      ext; simp [Finset.bipartiteAbove]
    rw [← Set.ncard_coe_finset,e]
    exact hl p (hu.mem_toFinset.mp hp)
  · intro q hq
    have e : (Finset.bipartiteBelow r hu.toFinset q : Set (ℤ × ℤ)) = {p ∈ U | r p q} := by
      ext; simp [Finset.bipartiteBelow]
    rw [← Set.ncard_coe_finset,e]
    exact hh q (hv.mem_toFinset.mp hq)

lemma accumulate (ball : ℕ → Set (ℤ × ℤ))
    (ball_step_size : ∀ n, a n + (ball n).ncard = (ball (n+1)).ncard)
    {s t v : ℕ} (h : ∀ j, s ≤ j → j < t → a j ≤ v) (hle : s ≤ t) :
    (ball t).ncard ≤ (ball s).ncard + (t-s)*v := by
  induction t,hle using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have x := ih (fun j hj he => h j hj (by omega))
    have y := h t ht (by omega)
    rw [← ball_step_size, show t+1-s = t-s+1 by omega,Nat.succ_mul]
    omega

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → OMA.R_oeis_a341672_R1.H2 := by
  let ball (n : ℕ) : Set (ℤ × ℤ) := {p | ∃ i < n, R i p}
  let layer (n : ℕ) : Set (ℤ × ℤ) := {p | R n p ∧ ∀ i < n, ¬R i p}

  have ball_le {m n : ℕ} (hmn : m ≤ n) : ball m ⊆ ball n := by
    rintro p ⟨i,hi,h⟩
    exact ⟨i,hi.trans_le hmn,h⟩

  have layer_iff {n : ℕ} {p : (ℤ × ℤ)} :
      p ∈ layer n ↔ p ∈ ball (n+1) ∧ p ∉ ball n := by
    constructor
    · rintro ⟨h,he⟩
      exact ⟨⟨n,by omega,h⟩,fun ⟨i,hi,hr⟩ => he i hi hr⟩
    · rintro ⟨⟨i,hi,hr⟩,h⟩
      have e : i = n := by
        by_contra hn
        exact h ⟨i,by omega,hr⟩
      subst i
      exact ⟨hr,fun j hj r => h ⟨j,hj,r⟩⟩

  have ball_fin (n : ℕ) : (ball n).Finite := by
    apply (Set.finite_Icc (-(n:ℤ),-(n:ℤ)) ((n:ℤ),(n:ℤ))).subset
    rintro p ⟨i,hi,h⟩
    have a := (walk_info h).1
    rw [Set.mem_Icc]
    change (-(n:ℤ) ≤ p.1 ∧ -(n:ℤ) ≤ p.2) ∧ p.1 ≤ n ∧ p.2 ≤ n
    omega

  have layer_fin (n : ℕ) : (layer n).Finite :=
    (ball_fin (n+1)).subset fun _ h => (layer_iff.mp h).1

  have step_ball {p q : (ℤ × ℤ)} {n : ℕ}
      (h : p ∈ ball n) (ha : adj q p) (hp : ¬(num p).Prime) : q ∈ ball (n+1) := by
    obtain ⟨i,hi,hr⟩ := h
    exact ⟨i+1,by omega,by rw [R]; exact ⟨p,ha,hp,hr⟩⟩

  let cols (n : ℕ) : Set ℤ := Prod.fst '' ball n
  let sides (n : ℕ) : Set (ℤ × Bool) := cols n ×ˢ Set.univ

  let ht (s : Bool) (p : (ℤ × ℤ)) : ℤ := if s then p.2 else -p.2
  let Peak (n : ℕ) (s : Bool) (p : (ℤ × ℤ)) : Prop :=
    p ∈ ball n ∧ ∀ q ∈ ball n, q.1 = p.1 → ht s q ≤ ht s p

  let inside (n : ℕ) := {p ∈ layer n | ∀ s, ¬Peak (n+1) s p}
  let stale (n : ℕ) := {p ∈ ball n | ∃ s, Peak (n+1) s p}

  have cols_le {m n : ℕ} (h : m ≤ n) : cols m ⊆ cols n :=
    Set.image_mono (ball_le h)

  have sides_fin (n : ℕ) : (sides n).Finite :=
    ((ball_fin n).image _).prod (Set.finite_univ)

  have sides_count (n : ℕ) : (sides n).ncard = 2 * (cols n).ncard := by
    simp [sides,Set.ncard_prod,mul_comm]

  have peak_ex {n : ℕ} {x : ℤ} (hx : x ∈ cols n) (s : Bool) :
      ∃ p, p.1=x ∧ Peak n s p := by
    let A := {p ∈ ball n | p.1=x}
    have f : A.Finite := (ball_fin _).subset fun _ h => h.1
    obtain ⟨p,hp,e⟩ := hx
    obtain ⟨q,⟨hq,eq⟩,hm⟩ := Set.exists_max_image A (ht s) f ⟨p,hp,e⟩
    exact ⟨q,eq,hq,fun v hv h => hm v ⟨hv,h.trans eq⟩⟩

  have peak_unique {n : ℕ} {s : Bool} {p q : (ℤ × ℤ)}
      (hp : Peak n s p) (hq : Peak n s q) (e : p.1=q.1) : p=q := by
    have a := hp.2 q hq.1 e.symm
    have b := hq.2 p hp.1 e
    apply Prod.ext e
    cases s <;> simp [ht] at a b <;> omega

  have singleton_peak {n : ℕ} {s t : Bool} {p : (ℤ × ℤ)}
      (a : Peak (n+1) s p) (b : Peak (n+1) t p)
      (h : p.1 ∈ cols n) (hu : p ∉ ball n) : s=t := by
    obtain ⟨q,hq,e⟩ := h
    have hd : q ∈ ball (n+1) := ball_le (Nat.le_succ _) hq
    have ha := a.2 q hd e
    have hb := b.2 q hd e
    by_contra hne
    have he : q.2 = p.2 := by
      cases s <;> cases t <;> simp [ht] at ha hb hne <;> omega
    exact hu ((Prod.ext e he : q=p) ▸ hq)

  -- Count both ends of each occupied column.
  have layer_upper (n : ℕ) : a n ≤ 2*(cols (n+1)).ncard + (inside n).ncard := by
    let turn := fun p => if Peak (n+1) true p then true else false
    let code := fun p : (ℤ × ℤ) => (p.1,turn p)
    have hpeak (p) (h : p ∈ layer n \ inside n) : Peak (n+1) (turn p) p := by
      unfold turn
      split
      · assumption
      · next a =>
        by_contra b
        exact h.2 ⟨h.1,by rintro (_|_) <;> assumption⟩
    have fi : (inside n).Finite := (layer_fin n).subset fun _ h => h.1
    apply (split_bound _ _ (layer_fin n) fi).trans
    apply Nat.add_le_add_right
    rw [← sides_count]
    apply Set.ncard_le_ncard_of_injOn code _ _ (sides_fin _)
    · intro p hp
      exact ⟨⟨p,(hpeak _ hp).1,rfl⟩,Set.mem_univ _⟩
    intro p hp q hq he
    have hs : turn p = turn q := congrArg Prod.snd he
    have h := hpeak p hp
    rw [hs] at h
    exact peak_unique h (hpeak q hq) (congrArg (fun z : ℤ × Bool => z.1) he)

  let crown (n : ℕ) (k : ℤ × Bool) : (ℤ × ℤ) :=
    if h : k.1 ∈ cols n then (peak_ex h k.2).choose else (0,0)

  have crown_spec {k : ℤ × Bool} {n : ℕ} (hk : k ∈ sides n) :
      (crown (n+1) k).1 = k.1 ∧ Peak (n+1) k.2 (crown (n+1) k) := by
    have h := cols_le (Nat.le_succ n) hk.1
    unfold crown
    rw [dif_pos h]
    exact (peak_ex h k.2).choose_spec

  let stuck (n : ℕ) := {k ∈ sides n | crown (n+1) k ∈ ball n}

  have layer_lower (n : ℕ) : 2*(cols n).ncard ≤ a n + (stuck n).ncard := by
    rw [← sides_count]
    have fs : (stuck n).Finite := (sides_fin n).subset fun _ h => h.1
    apply (split_bound _ _ (sides_fin n) fs).trans
    apply Nat.add_le_add_right
    apply Set.ncard_le_ncard_of_injOn (crown (n+1)) _ _ (layer_fin n)
    · intro k hk
      exact layer_iff.mpr ⟨(crown_spec hk.1).2.1,fun h => hk.2 ⟨hk.1,h⟩⟩
    intro k hk l hl he
    obtain ⟨a,b⟩ := crown_spec hk.1
    obtain ⟨c,d⟩ := crown_spec hl.1
    rw [← he] at c d
    exact Prod.ext (a.symm.trans c) (singleton_peak b d (a.symm ▸ hk.1.1) (fun h => hk.2 ⟨hk.1,h⟩))

  have stuck_le (n : ℕ) : (stuck n).ncard ≤ 2 * (stale n).ncard := by
    have fs : (stale n).Finite := (ball_fin n).subset fun _ h => h.1
    have h : (stuck n).ncard ≤ (stale n ×ˢ (Set.univ : Set Bool)).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun k => (crown (n+1) k,k.2)) _ _ (fs.prod Set.finite_univ)
      · intro k hk
        exact ⟨⟨hk.2,k.2,(crown_spec hk.1).2⟩,Set.mem_univ _⟩
      intro k hk l hl e
      have eq : crown (n+1) k = crown (n+1) l := congrArg Prod.fst e
      exact Prod.ext ((crown_spec hk.1).1.symm.trans
        ((congrArg Prod.fst eq).trans (crown_spec hl.1).1)) (congrArg (fun z : (ℤ × ℤ) × Bool => z.2) e)
    simpa [Set.ncard_prod,mul_comm] using h

  have drop_bound {n m : ℕ} (h : n < m) :
      a n ≤ a m + (inside n).ncard + 2*(stale m).ncard := by
    have h₁ := layer_upper n
    have h₂ := layer_lower m
    have h₃ := stuck_le m
    have h₄ := Set.ncard_le_ncard (cols_le (show n+1 ≤ m from h)) ((ball_fin _).image _)
    omega

  let ahead (s : Bool) (p : (ℤ × ℤ)) : (ℤ × ℤ) :=
    (p.1,if s then p.2+1 else p.2-1)

  have past_peak {p : (ℤ × ℤ)} {n : ℕ} {s : Bool} (h : Peak n s p) :
      ahead s p ∉ ball n := by
    intro ha
    have u := h.2 _ ha rfl
    cases s <;> simp [ht,ahead] at u

  have stale_prime {p : (ℤ × ℤ)} {n : ℕ} (h : p ∈ stale n) : (num p).Prime := by
    obtain ⟨hb,s,hs⟩ := h
    by_contra he
    apply past_peak hs
    apply step_ball hb _ he
    unfold adj
    cases s <;> simp [ahead]

  -- Travel around a square perimeter free of prime labels.
  let boxDist (p q : (ℤ × ℤ)) := max (q.1-p.1).natAbs (q.2-p.2).natAbs

  let vacant (p : (ℤ × ℤ)) (r : ℕ) :=
    ∀ z : (ℤ × ℤ), boxDist p z = r → ¬ (num z).Prime

  have crossing {p q : (ℤ × ℤ)} {r n : ℕ} (h : R n q)
      (ho : r ≤ boxDist p (0,0)) (hq : boxDist p q ≤ r) :
      ∃ z : (ℤ × ℤ), boxDist p z = r ∧ ∃ j ≤ n, R j z := by
    induction n generalizing q with
    | zero =>
      rw [R] at h
      subst q
      exact ⟨(0,0),by omega,0,le_rfl,by simp [R]⟩
    | succ n ih =>
      by_cases e : boxDist p q = r
      · exact ⟨q,e,n+1,le_rfl,h⟩
      rw [R] at h
      obtain ⟨u,ha,_,hu⟩ := h
      have g : boxDist p u ≤ r := by
        unfold adj at ha
        unfold boxDist at *
        omega
      obtain ⟨z,hz,j,hj,h⟩ := ih hu g
      exact ⟨z,hz,j,by omega,h⟩

  let transfer (u v : (ℤ × ℤ)) (k : ℕ) : Prop :=
    ∀ i, R i u → ∃ j ≤ i+k, R j v

  let linked (u v : (ℤ × ℤ)) (k : ℕ) : Prop := transfer u v k ∧ transfer v u k

  have follow {u v w : (ℤ × ℤ)} {i j : ℕ} (a : transfer u v i) (b : transfer v w j) :
      transfer u w (i+j) := by
    intro n hn
    obtain ⟨k,hk,h⟩ := a n hn
    obtain ⟨m,hm,g⟩ := b k h
    exact ⟨m,by omega,g⟩

  have join_link {u v w : (ℤ × ℤ)} {i : ℕ} (a : linked u v i) (b : linked v w i) :
      linked u w (2*i) := by
    rw [two_mul]
    exact ⟨follow a.1 b.1,follow b.2 a.2⟩

  have segment (f : ℤ → (ℤ × ℤ)) (ha : ∀ x y : ℤ, (x-y).natAbs = 1 → adj (f x) (f y))
      {p : (ℤ × ℤ)} {r : ℕ} (hc : vacant p r) {u v : ℤ} (hu : (v-u).natAbs ≤ 2*r)
      (hs : ∀ z, min u v ≤ z → z ≤ max u v → boxDist p (f z) = r) :
      linked (f u) (f v) (2*r) := by
    constructor
    · intro i hi
      exact ⟨i+(v-u).natAbs,by omega,straight f ha hi (fun w a b => hc _ (hs w a b))⟩
    · intro i hi
      exact ⟨i+(u-v).natAbs,by omega,
        straight f ha hi (fun w a b => hc _ (hs w (by omega) (by omega)))⟩

  let corner (p : (ℤ × ℤ)) (r : ℕ) : (ℤ × ℤ) := (p.1+r,p.2+r)

  have corner_reach {p q : (ℤ × ℤ)} {r : ℕ} (hc : vacant p r) (hq : boxDist p q = r) :
      linked q (corner p r) (4*r) := by
    unfold boxDist at hq
    rw [show 4*r = 2*(2*r) by omega]
    by_cases h : (q.1-p.1).natAbs = r
    · have a := segment (fun y => (q.1,y)) (vert q.1) hc (u:=q.2) (v:=p.2+r) (by omega)
        (by intro z lo hi; simp only [boxDist]; omega)
      have b := segment (fun x => (x,p.2+r)) (horiz _) hc (u:=q.1) (v:=p.1+r) (by omega)
        (by intro z lo hi; simp only [boxDist]; omega)
      exact join_link a b
    · have a := segment (fun x => (x,q.2)) (horiz q.2) hc (u:=q.1) (v:=p.1+r) (by omega)
        (by intro z lo hi; simp only [boxDist]; omega)
      have b := segment (fun y => (p.1+r,y)) (vert _) hc (u:=q.2) (v:=p.2+r) (by omega)
        (by intro z lo hi; simp only [boxDist]; omega)
      exact join_link a b

  have around {p q z : (ℤ × ℤ)} {r : ℕ} (hc : vacant p r)
      (hq : boxDist p q = r) (hz : boxDist p z = r) :
      transfer q z (8*r) := by
    rw [show 8*r = 4*r + 4*r by omega]
    exact follow (corner_reach hc hq).1 (corner_reach hc hz).2

  let band (n k : ℕ) := ball (n+16*k) \ ball (n-16*k)

  have marked_ring {p : (ℤ × ℤ)} {n k r : ℕ} (hp : p ∈ stale n)
      (hfar : 2*k ≤ boxDist p (0,0)) (hr : 0 < r) (hk : r ≤ 2*k)
      (hc : vacant p r) {q : (ℤ × ℤ)} (hq : boxDist p q = r) : q ∈ band n k := by
    obtain ⟨⟨i,hi,hi'⟩,s,hs⟩ := hp
    obtain ⟨z,hz,j,hj,ha⟩ := crossing hi' (hk.trans hfar) (by simp [boxDist])
    obtain ⟨t,htime,h⟩ := around hc hz hq j ha
    refine ⟨⟨t,by omega,h⟩,?_⟩
    rintro ⟨b,hb,hb'⟩
    let u : (ℤ × ℤ) := (p.1, if s then p.2+r else p.2-r)
    have hu : boxDist p u = r := by
      cases s <;> simp [boxDist,u]
    obtain ⟨l,hl,h'⟩ := around hc hq hu b hb'
    have h₀ := hs.2 u ⟨l,by omega,h'⟩ rfl
    cases s <;> simp [u,ht] at h₀ <;> omega

  -- Count incidences between endpoints and nearby arrivals.
  let cloud (p : (ℤ × ℤ)) (k : ℕ) : Set (ℤ × ℤ) :=
    {q | boxDist p q ≤ 4*k ∧ (num q).Prime}

  have cloud_fin (p : (ℤ × ℤ)) (k : ℕ) : (cloud p k).Finite := by
    apply (Set.finite_Icc (p.1-4*(k:ℤ),p.2-4*k) (p.1+4*(k:ℤ),p.2+4*k)).subset
    rintro q ⟨h,_⟩
    rw [Set.mem_Icc]
    change (p.1-4*(k:ℤ) ≤ q.1 ∧ p.2-4*k ≤ q.2) ∧ q.1 ≤ p.1+4*(k:ℤ) ∧ q.2 ≤ p.2+4*k
    unfold boxDist at h
    omega

  let radii (p : (ℤ × ℤ)) (k : ℕ) := Set.Icc (k+1) (2*k) \ (boxDist p '' cloud p k)

  have usable {p : (ℤ × ℤ)} {k r : ℕ} (h : r ∈ radii p k) :
      k < r ∧ r ≤ 2*k ∧ vacant p r := by
    obtain ⟨⟨hl,hu⟩,hs⟩ := h
    refine ⟨hl,hu,?_⟩
    intro z he hp
    exact hs ⟨z,⟨by omega,hp⟩,he⟩

  have usual_count {p : (ℤ × ℤ)} {k u : ℕ} (h : (cloud p k).ncard ≤ u) :
      k-u ≤ (radii p k).ncard := by
    have a := Set.ncard_image_le (f:=boxDist p) (cloud_fin p k)
    have b := split_bound _ _ (Set.finite_Icc (k+1) (2*k)) ((cloud_fin p k).image (boxDist p))
    rw [Set.ncard_Icc_nat] at b
    unfold radii
    omega

  let diffuse (n k u : ℕ) : Set (ℤ × ℤ) :=
    {p ∈ stale n | 2*k ≤ boxDist p (0,0) ∧ (cloud p k).ncard ≤ u}

  let emit (p : (ℤ × ℤ)) (k : ℕ) (a : ℕ × Fin k) : (ℤ × ℤ) :=
    (p.1 + (a.2.val:ℤ),p.2 + (a.1:ℤ))

  have emit_inj (p : (ℤ × ℤ)) (k : ℕ) : Function.Injective (emit p k) := by
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    simp only [emit,Prod.mk.injEq] at h
    exact Prod.ext (show r=s by omega) (Fin.ext (show i.val=j.val by omega))

  have marked_many {p : (ℤ × ℤ)} {k n u : ℕ} (h : p ∈ diffuse n k u) :
      (k-u)*k ≤ {q ∈ band n k | boxDist p q ≤ 2*k}.ncard := by
    have fb : (band n k).Finite := (ball_fin _).sdiff
    have fa : {q ∈ band n k | boxDist p q ≤ 2*k}.Finite := fb.subset fun _ a => a.1
    have f : (k-u)*k ≤ ((radii p k) ×ˢ (Set.univ : Set (Fin k))).ncard := by
      rw [Set.ncard_prod,Set.ncard_univ,Nat.card_fin]
      exact Nat.mul_le_mul_right _ (usual_count h.2.2)
    refine f.trans (Set.ncard_le_ncard_of_injOn (emit p k) ?_ (emit_inj p k).injOn fa)
    rintro ⟨r,i⟩ ⟨hr,_⟩
    obtain ⟨hl,hu,hc⟩ := usable (p:=p) (k:=k) (r:=r) hr
    have hd : boxDist p (emit p k (r,i)) = r := by
      simp only [emit,boxDist]
      omega
    exact ⟨marked_ring h.1 h.2.1 (by omega) hu hc hd,hd.le.trans hu⟩

  have stale_fin (n : ℕ) : (stale n).Finite := (ball_fin n).subset fun _ h => h.1

  have diffuse_count (n k u : ℕ) :
      (diffuse n k u).ncard * ((k-u)*k) ≤ (band n k).ncard * u := by
    have hu : (diffuse n k u).Finite := (stale_fin n).subset fun _ h => h.1
    have hv : (band n k).Finite := (ball_fin _).sdiff
    refine incidence hu hv (fun p q => boxDist p q ≤ 2*k) (fun _ h => marked_many h) ?_
    intro q _
    let F := {p ∈ diffuse n k u | boxDist p q ≤ 2*k}
    change F.ncard ≤ u
    rcases F.eq_empty_or_nonempty with he|⟨p,hp⟩
    · simp [he]
    have sub : F ⊆ cloud p k := by
      rintro w ⟨hw,hd⟩
      have hq := hp.2
      refine ⟨?_,stale_prime hw.1⟩
      unfold boxDist at hq hd ⊢
      omega
    exact (Set.ncard_le_ncard sub (cloud_fin _ _)).trans hp.1.2.2

  -- Telescope the recent layers to bound the size of the band.
  have ball_step_size (n : ℕ) : a n + (ball n).ncard = (ball (n+1)).ncard := by
    have e : layer n = ball (n+1) \ ball n := Set.ext fun _ => layer_iff
    change (layer n).ncard + _ = _
    rw [e]
    exact Set.ncard_sdiff_add_ncard_of_subset (ball_le (Nat.le_succ _)) (ball_fin _)

  have cols_bound (n : ℕ) : (cols (n+1)).ncard ≤ 2*n + 1 := by
    let I := Finset.Icc (-(n:ℤ)) (n:ℤ)
    have h : cols (n+1) ⊆ (I : Set ℤ) := by
      rintro x ⟨p,⟨i,hi,hr⟩,rfl⟩
      have := (walk_info hr).1
      change p.1 ∈ Finset.Icc (-(n:ℤ)) (n:ℤ)
      rw [Finset.mem_Icc]
      omega
    have hb := Set.ncard_le_ncard h I.finite_toSet
    rw [Set.ncard_coe_finset,Int.card_Icc] at hb
    omega

  have band_size {n k : ℕ} (hkn : 16*k ≤ n)
      (h : ∀ j ≥ n-16*k, (inside j).ncard ≤ j) : (band n k).ncard ≤ 448*n*k := by
    have hb : ∀ j, n-16*k ≤ j → j < n+16*k → a j ≤ 14*n := by
      intro j hj hu
      have := layer_upper j
      have := cols_bound j
      have := h j hj
      omega
    have he : n-16*k ≤ n+16*k := by omega
    have ht := accumulate ball ball_step_size hb he
    have hs : (band n k).ncard + (ball (n-16*k)).ncard = (ball (n+16*k)).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (ball_le he) (ball_fin _)
    rw [show (n+16*k)-(n-16*k) = 32*k by omega,
      show 32*k*(14*n) = 448*n*k by ring] at ht
    omega

  -- Trade the area contributed by each endpoint against the overlap.
  let scale (t : ℕ) := 2*t^2
  let denseEnds (n t : ℕ) := {p ∈ stale n | t < (cloud p (scale t)).ncard}
  let center (k : ℕ) : Set (ℤ × ℤ) := Set.Icc (-2*(k:ℤ),-2*(k:ℤ)) (2*(k:ℤ),2*(k:ℤ))

  have decomposition (n t : ℕ) :
      (stale n).ncard ≤ (denseEnds n t).ncard + (center (scale t)).ncard +
        (diffuse n (scale t) t).ncard := by
    have f := stale_fin n
    have f₁ : (denseEnds n t).Finite := f.subset fun _ h => h.1
    have f₂ : (center (scale t)).Finite := Set.finite_Icc _ _
    have f₃ : (diffuse n (scale t) t).Finite := f.subset fun _ h => h.1
    have sub : stale n ⊆ denseEnds n t ∪ center (scale t) ∪ diffuse n (scale t) t := by
      intro p hp
      by_cases h : t < (cloud p (scale t)).ncard
      · exact Or.inl (Or.inl ⟨hp,h⟩)
      by_cases g : 2*scale t ≤ boxDist p (0,0)
      · exact Or.inr ⟨hp,g,le_of_not_gt h⟩
      apply Or.inl
      apply Or.inr
      unfold center
      rw [Set.mem_Icc]
      change (-2*(scale t:ℤ) ≤ p.1 ∧ -2*(scale t:ℤ) ≤ p.2) ∧
        p.1 ≤ 2*(scale t:ℤ) ∧ p.2 ≤ 2*(scale t:ℤ)
      simp only [boxDist] at g
      omega
    apply (Set.ncard_le_ncard sub ((f₁.union f₂).union f₃)).trans
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)

  have cancel_area {d n t k : ℕ} (ht : 0 < t) (hk : k = scale t)
      (h : d*((k-t)*k) ≤ 448*n*k*t) : d*t ≤ 448*n := by
    have h₁ : t*t ≤ k-t := by
      rw [hk]
      unfold scale
      rw [sq]
      have := Nat.le_mul_of_pos_left t ht
      omega
    have hp : 0 < t*k := by rw [hk]; unfold scale; positivity
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = d*(t*t*k) := by ring
      _ ≤ d*((k-t)*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)
      _ ≤ 448*n*k*t := h
      _ = _ := by ring

  have thin_bound {n t : ℕ} (ht : 0 < t) (hkn : 16*scale t ≤ n)
      (h : ∀ j ≥ n-16*scale t, (inside j).ncard ≤ j)
      (hc : (center (scale t)).ncard*t ≤ n)
      (hd : (denseEnds n t).ncard*t ≤ n) :
      (stale n).ncard*t ≤ 450*n := by
    have h₀ := diffuse_count n (scale t) t
    have hu := h₀.trans (Nat.mul_le_mul_right _ (band_size hkn h))
    have hv := cancel_area ht rfl hu
    have he := Nat.mul_le_mul_right t (decomposition n t)
    rw [add_mul,add_mul] at he
    omega

  have stale_sparse
      (inward : ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, ((inside n).ncard:ℝ) ≤ u*n)
      (sparse : ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧ ∀ᶠ n : ℕ in atTop, (denseEnds n t).ncard * t ≤ n)
      (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop, ((stale n).ncard : ℝ) ≤ e*n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (inward 1 one_pos)
    obtain ⟨M,hM⟩ := exists_nat_gt (450/e)
    obtain ⟨t,ht,hd⟩ := sparse M
    have ht' : 450/e < (t:ℝ) := hM.trans_le (by exact_mod_cast ht)
    have ht0 : 0 < (t:ℝ) := lt_trans (by positivity) ht'
    have hs := (div_lt_iff₀ he).mp ht'
    filter_upwards [hd,eventually_ge_atTop ((center (scale t)).ncard*t),
      eventually_ge_atTop (N+16*scale t)] with n hn hc he'
    have h : ∀ j ≥ n-16*scale t, (inside j).ncard ≤ j := by
      intro j hj
      have hk := hN j (by omega)
      rw [one_mul] at hk
      exact_mod_cast hk
    have bound := thin_bound (t:=t) (by exact_mod_cast ht0) (by omega) h hc hn
    apply le_of_mul_le_mul_right _ ht0
    calc
      _ ≤ 450 * (n:ℝ) := by exact_mod_cast bound
      _ ≤ (t:ℝ) * e * n := mul_le_mul_of_nonneg_right hs.le (by positivity)
      _ = _ := by ring

  -- Apply the comparison in both orders in the half-window.
  have assemble
      (inward : ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, ((inside n).ncard:ℝ) ≤ u*n)
      (sparse : ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧ ∀ᶠ n : ℕ in atTop, (denseEnds n t).ncard * t ≤ n) :
      OMA.R_oeis_a341672_R1.H2 := by
    intro e he
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((inward (e/8) (by positivity)).and (stale_sparse inward sparse (e/8) (by positivity)))
    refine ⟨1/2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (2*N)] with n hn m hm
    obtain ⟨l,r⟩ := abs_le.mp hm
    have hnm : (n:ℝ) ≤ 2*m := by linarith
    have hn' : N ≤ n := by omega
    have hm' : N ≤ m := by
      have : n ≤ 2*m := by exact_mod_cast hnm
      omega
    have ea : 0 ≤ e*n := by positivity
    have eb := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ 2*n by linarith) he.le
    have step {x y : ℕ} (h : x<y) : (a x:ℝ) ≤ a y + ((inside x).ncard:ℝ) + 2*((stale y).ncard:ℝ) := by
      exact_mod_cast drop_bound h
    constructor
    · intro h
      rcases h.eq_or_lt with rfl | t
      · linarith
      linarith only [step t,(hN n hn').1,(hN m hm').2,ea,eb]
    · intro h
      rcases h.eq_or_lt with rfl | t
      · linarith
      linarith only [step t,(hN m hm').1,(hN n hn').2,ea,eb]
  exact assemble

end
end OMA.R_oeis_a341672_R1_H2_R1
