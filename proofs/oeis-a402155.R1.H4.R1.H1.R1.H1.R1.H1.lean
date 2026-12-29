import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
# An energy envelope for all A402155 landing sites
Credit: @Magicalliuning (Liuning Peng), assisted by OpenAI Codex (GPT-6).
Source: Alper Ferudun, https://oeis.org/A402155/a402155.txt, sections 3.1 and 3.5.
The notes prove an asymptotically stronger logarithmic bound. We give a different
finite-energy proof of the explicit square-root bound for the step by @Zihanbubu.
The walk, termination, volume and energy identities below are adapted from
@kamn and @joaotiagojose as credited at each source. The new argument begins
in namespace RotorEnergy. It does not bound the integer doubling defect.
-/

-- Credit: @kamn, selected H3 lemmas, crossesLeft made public.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/proofs/oeis-a402155.R1.H3.lean#L11-L739 (via LTS Wiki)
namespace A402155Work

open OMA.S_oeis_a402155

def atAxis (t : ℕ) : Prop := (st t).pos.2 = 0
instance : DecidablePred atAxis := fun t => inferInstanceAs (Decidable ((st t).pos.2 = 0))

private theorem start_x : (st 0).pos.1 = 0 := rfl
theorem landingIndex (t : ℕ) (ht : atAxis t) :
    a (Nat.count atAxis t + 1) = (st t).pos.1 := by
  change (st (Nat.nth atAxis ((Nat.count atAxis t + 1) - 1))).pos.1 = _
  rw [Nat.add_sub_cancel, Nat.nth_count ht]

end A402155Work


namespace A402155Work
open OMA.S_oeis_a402155

theorem evolution (t : ℕ) : st (t+1) = step (st t) :=
  Function.iterate_succ_apply' step t init

def visited (t : ℕ) (v : ℤ × ℤ) : Prop := ∃ i < t, (st i).pos = v

theorem freshSouth (t : ℕ) (v : ℤ × ℤ) (hf : ¬visited t v) : (st t).rot v = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev : ¬visited t v := fun ⟨i,hi,he⟩ => hf ⟨i, by omega, he⟩
    have ne : v ≠ (st t).pos := fun he => hf ⟨t, by omega, he.symm⟩
    rw [evolution]
    simp only [step]
    split
    · exact ih prev
    · simpa [Function.update_of_ne ne] using ih prev

theorem firstSouth {T : ℕ} {x y : ℤ} (hy : y ≠ 0) (seen : visited T (x,y)) :
    ∃ i < T, (st i).pos = (x,y) ∧ (st (i+1)).pos = (x,y-1) := by
  classical
  let i := Nat.find seen
  have hi : i < T ∧ (st i).pos = (x,y) := Nat.find_spec seen
  have hf : ¬visited i (x,y) := by
    rintro ⟨j,hj,hjv⟩
    exact Nat.find_min seen hj ⟨by omega,hjv⟩
  refine ⟨i, hi.1, hi.2, ?_⟩
  rw [evolution]
  simp [step, hi.2, hy, freshSouth i (x,y) hf, dir, sub_eq_add_neg]

theorem columnLanded (T : ℕ) (endAtAxis : (st T).pos.2 = 0) (x : ℤ) (height : ℕ)
    (seen : visited T (x, (height : ℤ) + 1)) : ∃ j ≤ T, (st j).pos = (x,0) := by
  induction height with
  | zero =>
    obtain ⟨i,hi,_,hs⟩ := firstSouth (by norm_num : (0:ℤ)+1 ≠ 0) seen
    exact ⟨i+1,by omega,by simpa using hs⟩
  | succ h ih =>
    obtain ⟨i,hi,_,hs⟩ := firstSouth (by omega : (h.succ : ℤ)+1 ≠ 0) seen
    have below : (st (i+1)).pos = (x,(h:ℤ)+1) := by simpa using hs
    have earlier : i+1 < T := by
      by_contra! hle
      have eqt : i+1 = T := by omega
      rw [eqt] at below
      have := congrArg Prod.snd below
      simp only at this
      omega
    exact ih ⟨_, earlier, below⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

theorem altitude (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [evolution]
    simp only [step]
    split
    · exact zero_le_one
    · simp only [Prod.snd_add, dir]
      split_ifs <;> dsimp <;> omega

theorem posStep (t : ℕ) :
    (st (t+1)).pos.1 = 0 ∨ (st (t+1)).pos.1 ≤ (st t).pos.1+1 := by
  rw [evolution]
  simp only [step]
  split
  · exact Or.inl rfl
  · right
    simp only [Prod.fst_add, dir]
    split_ifs <;> dsimp <;> omega

theorem crosses {i : ℕ} {m : ℤ} (hm : 1 ≤ m) (hi : m ≤ (st i).pos.1) :
    ∃ s ≤ i, (st s).pos.1 = m := by
  induction i with
  | zero => change m ≤ (0:ℤ) at hi; omega
  | succ i ih =>
    by_cases he : m ≤ (st i).pos.1
    · obtain ⟨s,hs,ha⟩ := ih he
      exact ⟨s,by omega,ha⟩
    · have := posStep i
      exact ⟨i+1,le_rfl,by omega⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

def atSite (v : ℤ × ℤ) (i : ℕ) : Prop := (st i).pos = v
instance (v : ℤ × ℤ) : DecidablePred (atSite v) := fun _ => inferInstanceAs (Decidable (_ = v))

theorem rotCount (v : ℤ × ℤ) (hy : v.2 ≠ 0) (t : ℕ) :
    (st t).rot v = Nat.count (atSite v) t % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolution, Nat.count_succ]
    by_cases he : (st t).pos = v
    · simp [step,he,hy,atSite,ih,Nat.add_mod]
    · simp only [step]
      split <;> simp [atSite,he,Function.update_of_ne (Ne.symm he),ih]

theorem secondEast {T : ℕ} {x y : ℤ} (hy : y ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < T)
    (h1 : atSite (x,y) i) (h2 : atSite (x,y) j) :
    ∃ t < T, atSite (x,y) t ∧ (st (t+1)).pos = (x+1,y) := by
  let p := atSite (x,y)
  let t := Nat.nth p 1
  have ci : Nat.count p i < Nat.count p j := Nat.count_strict_mono h1 hij
  have cj : Nat.count p j < Nat.count p T := Nat.count_strict_mono h2 hj
  have bound : 1 < Nat.count p T := by omega
  have ht : t < T := Nat.nth_lt_of_lt_count bound
  have good : ∀ hf : (Set.ofPred p).Finite, 1 < hf.toFinset.card := by
    intro hf
    have := Nat.count_le_card hf T
    omega
  have hp : p t := Nat.nth_mem 1 good
  have ct : Nat.count p t = 1 := Nat.count_nth good
  have hs : (st t).pos = (x,y) := hp
  have hr : (st t).rot (x,y) = 1 := by rw [rotCount (x,y) hy,show Nat.count _ t = 1 from ct]
  exact ⟨t, ht, hp,by rw [evolution]; simp [step,hs,hy,hr,dir]⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

def sendsEast (T : ℕ) (x y : ℤ) : Prop :=
  ∃ t < T, atSite (x,y) t ∧ (st (t+1)).pos = (x+1,y)

theorem beforeAxis {T j : ℕ} {x y : ℤ} (done : atAxis T) (hj : j ≤ T)
    (hs : (st j).pos = (x,y)) (hy : y ≠ 0) : j < T := by
  change (st T).pos.2 = 0 at done
  by_contra! h
  have e : j = T := by omega
  subst j
  rw [hs] at done
  exact hy done

theorem downLevels {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 1 ≤ b) (k : ℕ)
    (seen : visited T (x,b+(k:ℤ))) : visited T (x,b) := by
  induction k with
  | zero => simpa using seen
  | succ k ih =>
    obtain ⟨i,hi,_,hn⟩ := firstSouth (by omega : b + (k.succ:ℤ) ≠ 0) seen
    have hs : (st (i+1)).pos = (x,b+(k:ℤ)) := by convert hn using 2 ; omega
    exact ih ⟨_,beforeAxis done (by omega) hs (by omega),hs⟩

theorem floorSeen {T t : ℕ} {b : ℤ} (done : atAxis T) (hb : 1 ≤ b)
    (ht : t < T) (hh : b ≤ (st t).pos.2) : visited T ((st t).pos.1,b) := by
  apply downLevels done hb ((st t).pos.2-b).toNat
  exact ⟨t,ht,Prod.ext rfl (by omega)⟩

theorem higherStep {t : ℕ} {b : ℤ} (hb : 2 ≤ b)
    (ho : (st t).pos.2 < b) (hn : b ≤ (st (t+1)).pos.2) :
    (st t).pos.2 = b-1 ∧ (st (t+1)).pos.1 = (st t).pos.1 ∧
    (st t).rot (st t).pos % 4 = 2 := by
  rw [evolution] at hn ⊢
  simp only [step] at hn ⊢
  split at hn
  · change b ≤ 1 at hn
    omega
  · rename_i h
    simp only [h,if_false,Prod.snd_add,Prod.fst_add,dir] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all <;> omega

theorem horizontalStep (t : ℕ) (hp : (st t).pos.2 ≠ 0) :
    (st t).pos.1 - 1 ≤ (st (t+1)).pos.1 ∧ (st (t+1)).pos.1 ≤ (st t).pos.1 + 1 := by
  rw [evolution]
  simp only [step,hp,if_false,Prod.fst_add,dir]
  split_ifs <;> dsimp <;> omega

theorem eastBeforeNorth {T t : ℕ} {x y : ℤ} (hy : y ≠ 0) (ht : t < T)
    (hp : (st t).pos = (x,y)) (hr : (st t).rot (st t).pos % 4 = 2) : sendsEast T x y := by
  rw [hp,rotCount (x,y) hy,Nat.mod_mod] at hr
  let p := atSite (x,y)
  have hc : 1 < Nat.count p t := by change 1 < Nat.count (atSite (x,y)) t; omega
  have h0 : Nat.nth p 0 < t := Nat.nth_lt_of_lt_count (by omega : 0 < Nat.count p t)
  have nz : p (Nat.nth p 0) := Nat.nth_mem 0 (by
    intro hf
    have := Nat.count_le_card hf t
    omega)
  exact secondEast hy h0 ht nz hp

theorem entryChain {T : ℕ} {b : ℤ} (done : atAxis T) (hb : 2 ≤ b) (t : ℕ)
    (ht : t < T) (high : b ≤ (st t).pos.2) :
    ∃ j : ℤ, sendsEast T j (b-1) ∧
      ∀ k : ℤ, min j (st t).pos.1 ≤ k → k ≤ max j (st t).pos.1 → visited T (k,b) := by
  induction t with
  | zero => change b ≤ 1 at high; omega
  | succ t ih =>
    have cur := floorSeen done (by omega : 1 ≤ b) ht high
    by_cases prev : b ≤ (st t).pos.2
    · obtain ⟨j,he,hspan⟩ := ih (by omega) prev
      obtain ⟨hl,hr⟩ := horizontalStep t (by omega)
      refine ⟨j,he,fun k hk hk' => ?_⟩
      by_cases atCur : k = (st (t+1)).pos.1
      · simpa [atCur] using cur
      · exact hspan k (by omega) (by omega)
    · obtain ⟨hy,hx,hr⟩ := higherStep hb (by omega) high
      refine ⟨(st t).pos.1,eastBeforeNorth (by omega) (by omega) (Prod.ext rfl hy) hr,?_⟩
      intro k hl hh
      rw [hx,min_self] at hl
      rw [hx,max_self] at hh
      have hk : k = (st (t+1)).pos.1 := by omega
      simpa [hk] using cur

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

theorem walkEast {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (fromWest : sendsEast T (x-1) (b-1)) (fromNorth : visited T (x,b)) :
    sendsEast T x (b-1) := by
  obtain ⟨w,hw,pw,qw⟩ := fromWest
  obtain ⟨n,hn,pn,qn⟩ := firstSouth (by omega : b ≠ 0) fromNorth
  have qw' : (st (w+1)).pos = (x,b-1) := by simpa using qw
  have wlt := beforeAxis done (by omega : w+1 ≤ T) qw' (by omega)
  have nlt := beforeAxis done (by omega : n+1 ≤ T) qn (by omega)
  have ne : w ≠ n := by
    intro he
    subst w
    change (st n).pos = (x-1,b-1) at pw
    have bad := congrArg Prod.fst (pw.symm.trans pn)
    simp only at bad
    omega
  rcases lt_or_gt_of_ne ne with hl | hl
  · exact secondEast (by omega) (by omega : w+1 < n+1) nlt qw' qn
  · exact secondEast (by omega) (by omega : n+1 < w+1) wlt qn qw'

theorem rowForward {T : ℕ} {j b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (origin : sendsEast T j (b-1)) (d : ℕ)
    (occupied : ∀ k, j ≤ k → k ≤ j+(d:ℤ) → visited T (k,b)) :
    sendsEast T (j+(d:ℤ)) (b-1) := by
  induction d with
  | zero => simpa using origin
  | succ d ih =>
    apply walkEast done hb
    · convert ih (fun k h₁ h₂ => occupied k h₁ (by omega)) using 1 ; omega
    · exact occupied _ (by omega) le_rfl

theorem southeast {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (seen : visited T (x,b)) : visited T (x+1,b-1) := by
  obtain ⟨t,ht,hp⟩ := seen
  have hy : (st t).pos.2 = b := congrArg Prod.snd hp
  obtain ⟨j,hj,interval⟩ := entryChain done hb t ht (by omega)
  rw [hp] at interval
  simp only at interval
  by_cases h : j ≤ x
  · have e : j + ((x-j).toNat:ℤ) = x := by omega
    have he := rowForward done hb hj (x-j).toNat (fun k h₁ h₂ => interval k (by omega) (by omega))
    rw [e] at he
    obtain ⟨s,hs,_,hse⟩ := he
    exact ⟨_,beforeAxis done (by omega) hse (by omega),hse⟩
  · have upper := interval (x+1) (by omega) (by omega)
    obtain ⟨s,hs,_,hse⟩ := firstSouth (by omega : b ≠ 0) upper
    exact ⟨_,beforeAxis done (by omega) hse (by omega),hse⟩

theorem diagonalFoot {T : ℕ} {x : ℤ} (done : atAxis T) (h : ℕ)
    (seen : visited T (x,(h:ℤ)+1)) : visited T (x+(h:ℤ),1) := by
  induction h generalizing x with
  | zero => simpa using seen
  | succ h ih =>
    have hs := southeast done (by omega : 2 ≤ (h.succ:ℤ)+1) seen
    have hs' : visited T (x+1,(h:ℤ)+1) := by convert hs using 2 ; omega
    convert ih hs' using 2 ; omega

theorem diagonalLanding {T : ℕ} {x : ℤ} (done : atAxis T) (h : ℕ)
    (seen : visited T (x,(h:ℤ)+1)) : ∃ i ≤ T, (st i).pos = (x+(h:ℤ),0) := by
  obtain ⟨s,hs,_,dest⟩ := firstSouth (by decide : (1:ℤ) ≠ 0) (diagonalFoot done h seen)
  exact ⟨s+1,by omega,by simpa using dest⟩

end A402155Work

namespace A402155Work

open OMA.S_oeis_a402155

private theorem negStep (t : ℕ) :
    (st (t+1)).pos.1 = 0 ∨ (st t).pos.1-1 ≤ (st (t+1)).pos.1 := by
  by_cases h : (st t).pos.2 = 0
  · exact Or.inl (by rw [evolution]; simp [step,h])
  · exact Or.inr (horizontalStep t h).1

theorem crossesLeft {t : ℕ} {x : ℤ} (nonpos : x ≤ 0)
    (reached : (st t).pos.1 ≤ x) : ∃ s ≤ t, (st s).pos.1 = x := by
  induction t with
  | zero =>
    change (0:ℤ) ≤ x at reached
    exact ⟨0,le_rfl,by change (0:ℤ)=x; omega⟩
  | succ t ih =>
    by_cases old : (st t).pos.1 ≤ x
    · obtain ⟨s,hs,eq⟩ := ih old
      exact ⟨s,by omega,eq⟩
    · have := negStep t
      exact ⟨t+1,le_rfl,by omega⟩

/-- A column occupied anywhere in a completed prefix has a landing no later
than the endpoint, including when its first certified occurrence was interior. -/
theorem occupiedColumn {T s : ℕ} (done : atAxis T) (hs : s ≤ T) :
    ∃ j ≤ T, (st j).pos = ((st s).pos.1,0) := by
  by_cases hz : (st s).pos.2=0
  · exact ⟨s,hs,Prod.ext rfl hz⟩
  · have nonneg := altitude s
    let h := ((st s).pos.2 - 1).toNat
    have he : (h:ℤ)+1 = (st s).pos.2 := by dsimp [h]; omega
    have pos : (st s).pos = ((st s).pos.1,(h:ℤ)+1) := Prod.ext rfl he.symm
    exact columnLanded T done _ h
      ⟨s,beforeAxis done hs pos (by omega),pos⟩

end A402155Work
namespace A402155Work.Energy
open OMA.S_oeis_a402155

abbrev Site := ℤ × ℤ

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sum of four neighbour differences from the central value. -/
def lap (f : Site → K) (v : Site) : K :=
  f (v + (0,-1)) + f (v + (1,0)) + f (v + (0,1)) + f (v + (-1,0)) - 4*f v

/-- Potential carried by the rotor in each of its four positions. The north
move is the one on which a full discrete Laplacian is charged. -/
def phase (f : Site → K) (v : Site) (k : ℕ) : K :=
  if k%4=0 then 0 else if k%4=1 then f (v+(0,-1))-f v
  else if k%4=2 then f (v+(0,-1))+f (v+(1,0))-2*f v
  else f v-f (v+(-1,0))

def allowance (f : Site → K) (v : Site) : K :=
  max (max (max 0 (f (v+(0,-1))-f v)) (f (v+(0,-1))+f (v+(1,0))-2*f v))
    (f v-f (v+(-1,0)))

theorem phase_le (f : Site → K) (v : Site) (k : ℕ) : phase f v k ≤ allowance f v := by
  unfold phase allowance
  split_ifs <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rotorIncrement (f : Site → K) (v : Site) (k : ℕ) :
    f (v+dir k)-f v =
      phase f v ((k+1)%4) - phase f v k + (if k%4=2 then lap f v else 0) := by
  have bound := Nat.mod_lt k (by decide : 0<4)
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h
  all_goals
    have hn : (k+1)%4=(k%4+1)%4 := by omega
    simp [phase, lap, dir, hn, h] <;> ring

def floorTimes (t : ℕ) : Finset ℕ := (Finset.range t).filter atAxis

def rotorSum (f : Site → K) (D : Finset Site) (t : ℕ) : K :=
  ∑ v ∈ D, phase f v ((st t).rot v)

def defects (f : Site → K) (t : ℕ) : K :=
  ∑ i ∈ Finset.range t,
    (if ¬atAxis i ∧ (st i).rot (st i).pos % 4 = 2 then lap f (st i).pos else 0)

def beforeRestart (f : Site → K) (t : ℕ) : K :=
  ∑ i ∈ floorTimes t, (f (st i).pos - f (0,1))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem beforeRestart_succ (f : Site → K) (t : ℕ) :
    beforeRestart f (t+1) = beforeRestart f t +
      (if atAxis t then f (st t).pos - f (0,1) else 0) := by
  classical
  simp only [beforeRestart, floorTimes, Finset.sum_filter, Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem defects_succ (f : Site → K) (t : ℕ) :
    defects f (t+1) = defects f t +
      (if ¬atAxis t ∧ (st t).rot (st t).pos % 4 = 2 then lap f (st t).pos else 0) := by
  simp [defects, Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rotorSum_stays (f : Site → K) (D : Finset Site) {t : ℕ} (h : atAxis t) :
    rotorSum f D (t+1)=rotorSum f D t := by
  change (st t).pos.2=0 at h
  simp [rotorSum,evolution,step,h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rotorSum_moves (f : Site → K) (D : Finset Site) {t : ℕ}
    (h : ¬atAxis t) (mem : (st t).pos ∈ D) :
    rotorSum f D (t+1)=rotorSum f D t +
      (phase f (st t).pos ((((st t).rot (st t).pos)+1)%4) -
       phase f (st t).pos ((st t).rot (st t).pos)) := by
  classical
  change (st t).pos.2≠0 at h
  let v := (st t).pos
  let delta := phase f v ((((st t).rot v)+1)%4) - phase f v ((st t).rot v)
  change rotorSum f D (t+1) = rotorSum f D t + delta
  calc
    rotorSum f D (t+1) = ∑ w ∈ D, (phase f w ((st t).rot w) + if w=v then delta else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      by_cases e : w=v
      · subst w
        simp [v,delta,evolution,step,h]
      · have ne : w ≠ (st t).pos := e
        simp [v,evolution,step,h,ne]
    _ = rotorSum f D t + delta := by
      simp [rotorSum,Finset.sum_add_distrib,v,mem]

/-- At an arbitrary time, the completed walks plus the current walk telescope
to the rotor phases and the Laplacians paid at north turns. -/
theorem prefixIdentity (f : Site → K) (D : Finset Site) (T : ℕ)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    beforeRestart f T + (f (st T).pos-f (0,1)) = rotorSum f D T + defects f T := by
  induction T with
  | zero =>
    change beforeRestart f 0 + (f (0,1)-f (0,1)) = (∑ v ∈ D, phase f v 0) + defects f 0
    simp [beforeRestart,floorTimes,phase,defects]
  | succ t ih =>
    have prev := ih (fun i hi ha => contains i (by omega) ha)
    rw [beforeRestart_succ,defects_succ]
    by_cases h : atAxis t
    · rw [rotorSum_stays f D h]
      have restart : (st (t+1)).pos=(0,1) := by
        change (st t).pos.2=0 at h
        simp [evolution,step,h]
      simpa [h,restart] using prev
    · rw [rotorSum_moves f D h (contains t (by omega) h)]
      have move : (st (t+1)).pos=(st t).pos+dir ((st t).rot (st t).pos) := by
        change (st t).pos.2≠0 at h
        simp [evolution,step,h]
      have incr := rotorIncrement f (st t).pos ((st t).rot (st t).pos)
      simp only [h,if_false,not_false_eq_true,true_and,add_zero,move]
      linarith only [prev,incr]

/-- The finite discrepancy on all landings through a completed time T,
including the landing at T itself. -/
theorem completedIdentity (f : Site → K) (D : Finset Site) (T : ℕ) (done : atAxis T)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) -
        ((floorTimes (T+1)).card : K)*f (0,1) = rotorSum f D T + defects f T := by
  have eqn := prefixIdentity f D T contains
  have full : beforeRestart f (T+1) = rotorSum f D T + defects f T := by
    simpa [beforeRestart_succ,done] using eqn
  simpa [beforeRestart,Finset.sum_sub_distrib,nsmul_eq_mul] using full

theorem completedBound (f : Site → K) (D : Finset Site) (T : ℕ) (done : atAxis T)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D)
    (superharmonic : ∀ v ∈ D, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) -
        ((floorTimes (T+1)).card : K)*f (0,1) ≤ ∑ v ∈ D, allowance f v := by
  rw [completedIdentity f D T done contains]
  have cost : defects f T ≤ 0 := by
    apply Finset.sum_nonpos
    intro t ht
    split_ifs with h
    · exact superharmonic _ (contains t (Finset.mem_range.mp ht) h.1)
    · exact le_rfl
  exact (add_le_of_nonpos_right cost).trans (Finset.sum_le_sum (fun v _ => phase_le f v _))

/-- The actual finite support of the off-axis moves of a completed prefix. -/
def activeSites (T : ℕ) : Finset Site :=
  ((Finset.range T).filter (fun t => ¬atAxis t)).image (fun t => (st t).pos)

theorem visitedBound (f : Site → K) (T : ℕ) (done : atAxis T)
    (superharmonic : ∀ v ∈ activeSites T, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ activeSites T, allowance f v := by
  apply completedBound f _ T done _ superharmonic
  intro t ht ha
  exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,ha⟩,rfl⟩

/-- Integer sites above the axis, from x=-m through the diagonal x+y=m. -/
noncomputable def triangle (m : ℤ) : Finset Site :=
  ((Finset.Icc (-m) (m-1)).product (Finset.Icc 1 (2*m))).filter (fun v => v.1+v.2 ≤ m)

theorem mem_triangle {m : ℤ} {v : Site} :
    v ∈ triangle m ↔ -m ≤ v.1 ∧ 1 ≤ v.2 ∧ v.1 + v.2 ≤ m := by
  rcases v with ⟨x,y⟩
  simp only [triangle,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc]
  omega

theorem triangleBound (f : Site → K) (m : ℤ) (T : ℕ) (done : atAxis T)
    (left : ∀ t < T, ¬atAxis t → -m ≤ (st t).pos.1)
    (diagonal : ∀ t < T, ¬atAxis t → (st t).pos.1 + (st t).pos.2 ≤ m)
    (superharmonic : ∀ v ∈ triangle m, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ triangle m, allowance f v := by
  apply completedBound f _ T done _ superharmonic
  intro t ht ha
  have alt := altitude t
  have nz : (st t).pos.2 ≠ 0 := ha
  exact mem_triangle.mpr ⟨left t ht ha,by omega,diagonal t ht ha⟩


/-- Number of completed walker landings strictly before the given time. -/
theorem card_floorTimes (t : ℕ) : (floorTimes t).card = Nat.count atAxis t :=
  (Nat.count_eq_card_filter_range atAxis t).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The native time-indexed reward equals the sum on the official positive
walker indices, including repeated landing coordinates with multiplicity. -/
theorem indexedLandings (f : Site → K) (t : ℕ) :
    ∑ i ∈ floorTimes t, f (st i).pos =
      ∑ k ∈ Finset.range (Nat.count atAxis t), f (a (k+1),0) := by
  induction t with
  | zero => simp [floorTimes]
  | succ t ih =>
    have inc : ∑ i ∈ floorTimes (t+1), f (st i).pos =
        (∑ i ∈ floorTimes t, f (st i).pos) + (if atAxis t then f (st t).pos else 0) := by
      simp only [floorTimes, Finset.sum_filter, Finset.sum_range_succ]
    rw [inc,ih,Nat.count_succ]
    by_cases h : atAxis t
    · have pos : (a (Nat.count atAxis t + 1),0) = (st t).pos :=
        Prod.ext (landingIndex t h) (by exact h.symm)
      simp [h,Finset.sum_range_succ,pos]
    · simp [h]

/-- The required distinct boundary sites count once each. Other nonnegative
landings, including repeat visits, can only increase the total measured reward. -/
theorem boundaryReward (f : Site → K) (T : ℕ) (A : Finset ℤ)
    (hit : ∀ x ∈ A, ∃ i ≤ T, (st i).pos = (x,0))
    (nonneg : ∀ i ∈ floorTimes (T+1), 0 ≤ f (st i).pos) :
    ∑ x ∈ A, f (x,0) ≤ ∑ i ∈ floorTimes (T+1), f (st i).pos := by
  let X : ℕ → ℤ := fun i => (st i).pos.1
  let g : ℤ → K := fun x => f (x,0)
  let L := floorTimes (T+1)
  have landed {i : ℕ} (hi : i ∈ L) : g (X i) = f (st i).pos := by
    have hz : (st i).pos.2 = 0 := (Finset.mem_filter.mp hi).2
    exact congrArg f (Prod.ext rfl hz.symm)
  have nonnegX (x : ℤ) (hx : x ∈ L.image X) : 0 ≤ g x := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (landed hi).symm ▸ nonneg i hi
  have covered : A ⊆ L.image X := by
    intro x hx
    obtain ⟨i,hi,he⟩ := hit x hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by exact congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
  calc
    ∑ x ∈ A, f (x,0) ≤ ∑ x ∈ L.image X, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg covered (fun x hx _ => nonnegX x hx)
    _ ≤ ∑ i ∈ L, g (X i) := Finset.sum_image_le_of_nonneg nonnegX
    _ = ∑ i ∈ floorTimes (T+1), f (st i).pos :=
      Finset.sum_congr rfl (fun _ hi => landed hi)

theorem boundaryRewardBound (f : Site → K) (D : Finset Site) (T : ℕ) (A : Finset ℤ)
    (done : atAxis T) (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D)
    (superharmonic : ∀ v ∈ D, lap f v ≤ 0)
    (hit : ∀ x ∈ A, ∃ i ≤ T, (st i).pos = (x,0))
    (nonneg : ∀ i ∈ floorTimes (T+1), 0 ≤ f (st i).pos) :
    (∑ x ∈ A, f (x,0)) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ D, allowance f v :=
  (sub_le_sub_right (boundaryReward f T A hit nonneg) _).trans
    (completedBound f D T done contains superharmonic)


end A402155Work.Energy

-- Credit: @joaotiagojose
-- Source: https://lefttoask.com/contribute/7c3892b50f80b9bbaf38
namespace HalfPlane
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

def A (_ : Site) (i : ℕ) : ℤ := if i%4=1 ∨ i%4=2 then 1 else 0
def F (v : Site) (i : ℕ) : ℤ :=
  if i%4 = 0 then 0 else if i%4 = 1 then 4*v.2-1 else if i%4 = 2 then 4*v.2 else -1
def value (f : Site → ℕ → ℤ) (D : Finset Site) (t : ℕ) :=
  ∑ v ∈ D, f v ((st t).rot v)

theorem one (v : Site) (k : ℕ) :
    (v+dir k).2 - v.2 + A v ((k+1)%4) - A v k = 0 ∧
    2*((v+dir k).2^2 - v.2^2) + F v ((k+1)%4) - F v k = 1 := by
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h
  all_goals
    have hn : (k+1)%4=(k%4+1)%4 := by omega
    norm_num [A, F, dir, hn, h]
    <;> ring

theorem updateValue (f : Site → ℕ → ℤ) (D : Finset Site) {t : ℕ}
    (h : ¬atAxis t) (mem : (st t).pos ∈ D) :
    value f D (t+1) = value f D t + (f (st t).pos (((st t).rot (st t).pos+1)%4)
      - f (st t).pos ((st t).rot (st t).pos)) := by
  -- Same point-update argument as the credited rotorSum_moves.
  change (st t).pos.2 ≠ 0 at h
  let v := (st t).pos
  let e := f v (((st t).rot v+1)%4) - f v ((st t).rot v)
  calc
    value f D (t+1) = ∑ w ∈ D, (f w ((st t).rot w)+if w=v then e else 0) := by
      apply sum_congr rfl
      intro w _
      by_cases hw : w=v
      · subst w
        simp [e,v,evolution,step,h]
      · have ne : w ≠ (st t).pos := hw
        simp [v,evolution,step,h,ne]
    _ = _ := by simp [value,sum_add_distrib,e,v,mem]

theorem account (D : Finset Site) (T : ℕ)
    (cover : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    value A D T + (st T).pos.2 = (Nat.count atAxis T:ℤ)+1 ∧
    value F D T + 2*(st T).pos.2^2 = (T:ℤ) + (Nat.count atAxis T:ℤ) + 2 := by
  induction T with
  | zero =>
    have h : st 0 = init := rfl
    simp [value,A,F,h,init]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => cover i (by omega))
    rw [Nat.count_succ]
    by_cases h : atAxis t
    · have h0 : (st t).pos.2=0 := h
      rw [h0] at a b
      simp only [evolution,step,h0,h,ite_true,value,Nat.cast_succ]
      unfold value at a b
      constructor <;> linarith
    · have m := cover t (by omega) h
      rw [updateValue A D h m,updateValue F D h m]
      have move : (st (t+1)).pos = (st t).pos+dir ((st t).rot (st t).pos) := by
        change (st t).pos.2 ≠ 0 at h
        simp [evolution,step,h]
      obtain ⟨a1,b1⟩ := one (st t).pos ((st t).rot (st t).pos)
      simp only [h,ite_false,add_zero,move,Nat.cast_succ]
      constructor <;> linarith

theorem inside (T : ℕ) : ∀ t < T, ¬atAxis t → (st t).pos ∈ activeSites T :=
  fun t ht h => mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,h⟩,rfl⟩

theorem ceiling (t : ℕ) : (st t).pos.2 ≤ (Nat.count atAxis t:ℤ)+1 := by
  have h := (account _ t (inside t)).1
  have k : 0 ≤ value A (activeSites t) t := by
    apply sum_nonneg
    intro v _
    unfold A
    split <;> decide
  omega

theorem timer {T : ℕ} (K : ℤ) (hk : 0 ≤ K) (hk' : (st T).pos.2 ≤ K)
    (high : ∀ v ∈ activeSites T, v.2 ≤ K) :
    (T:ℤ) + (Nat.count atAxis T:ℤ) + 2 ≤ 4*K*((Nat.count atAxis T:ℤ)+1) := by
  obtain ⟨a,b⟩ := account _ T (inside T)
  have f : value F (activeSites T) T ≤ 4*K*value A (activeSites T) T := by
    unfold value
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have := high v hv
    unfold F A
    split_ifs <;> norm_num <;> omega
  have h0 := altitude T
  nlinarith [congrArg (fun z : ℤ => 4*K*z) a]

theorem workBound (T : ℕ) :
    (T:ℤ) ≤ 4*((Nat.count atAxis T:ℤ)+1)^2 := by
  have h := timer ((Nat.count atAxis T:ℤ)+1) (by omega) (ceiling T) (by
    intro v hv
    obtain ⟨t,h,rfl⟩ := mem_image.mp hv
    have lt := mem_range.mp (mem_filter.mp h).1
    have c := Nat.count_monotone atAxis lt.le
    have y := ceiling t
    omega)
  nlinarith

theorem completed {N : ℕ} (hN : 0 < N) : ∃ T : ℕ, atAxis T ∧ Nat.count atAxis (T+1) = N := by
  have ex : ∃ t, N ≤ Nat.count atAxis t := by
    refine ⟨4*N^2+1, ?_⟩
    by_contra! h
    have b : (Nat.count atAxis (4*N^2+1):ℤ)+1 ≤ (N:ℤ) := by omega
    have e := workBound (4*N^2+1)
    push_cast at e
    nlinarith [sq_le_sq₀ (by omega : (0:ℤ) ≤ Nat.count atAxis (4*N^2+1) + (1:ℤ))
      (Int.natCast_nonneg N) |>.mpr b]
  have ok := Nat.find_spec ex
  have nn : Nat.find ex ≠ 0 := by
    intro e
    rw [e,Nat.count_zero] at ok
    omega
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero nn
  have h : ¬ N ≤ Nat.count atAxis t := Nat.find_min ex (by omega)
  rw [e,Nat.count_succ] at ok
  refine ⟨t,?_,?_⟩
  · by_contra a
    rw [if_neg a] at ok
    omega
  · rw [Nat.count_succ]
    split_ifs at * <;> omega

end HalfPlane

namespace HalfPlane
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

def steps (T : ℕ) : ℤ := T - (Nat.count atAxis T:ℤ)

theorem volume_cost (T : ℕ) : ((activeSites T).card : ℤ) ≤ steps T := by
  let E := (range T).filter (fun t => ¬atAxis t)
  have c : E.card + Nat.count atAxis T = T := by
    rw [Nat.count_eq_card_filter_range]
    simpa [E,add_comm] using card_filter_add_card_filter_not (s:=range T) atAxis
  have b : (activeSites T).card ≤ E.card := card_image_le
  unfold steps
  omega

theorem charges {T : ℕ} (ht : atAxis T) :
    value A (activeSites T) T = (Nat.count atAxis (T+1):ℤ) ∧
    value F (activeSites T) T = steps T + 2*(Nat.count atAxis (T+1):ℤ) := by
  obtain ⟨a,b⟩ := account _ _ (inside T)
  have e : (st T).pos.2 = 0 := ht
  rw [e] at a b
  simp only [Nat.count_succ,ht,ite_true,Nat.cast_succ,steps]
  constructor <;> linarith

theorem width_count (D : Finset Site) {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (bounds : ∀ v ∈ D, |v.1| ≤ m ∧ 1 ≤ v.2) :
    ((D.filter (fun v => v.2 ≤ k)).card:ℤ) ≤ (2*m+1)*k := by
  have sub : D.filter (fun v => v.2 ≤ k) ⊆ Icc (-m) m ×ˢ Icc 1 k := by
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    obtain ⟨x,y⟩ := bounds v a
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp x),mem_Icc.mpr ⟨y,b⟩⟩
  have card := card_le_card sub
  rw [card_product, Int.card_Icc, Int.card_Icc] at card
  apply le_trans (Int.ofNat_le.mpr card)
  rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring_nf
  exact le_rfl

theorem high_charges (D : Finset Site) (t : ℕ) {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (bounds : ∀ v ∈ D, |v.1| ≤ m ∧ 1 ≤ v.2) :
    4*(k+1)*(value A D t - (2*m+1)*k) ≤ value F D t + (D.card:ℤ) := by
  let low : Site → Prop := fun v => v.2 ≤ k
  let _ : DecidablePred low := fun v => inferInstanceAs (Decidable (v.2 ≤ k))
  have p : ∀ v ∈ D, 4*(k+1)*(A v ((st t).rot v) - (if low v then 1 else 0)) ≤
      F v ((st t).rot v) + 1 := by
    intro v hv
    have := (bounds v hv).2
    unfold F A low
    split_ifs <;> norm_num <;> omega
  have q := sum_le_sum p
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_filter] at q
  simp only [sum_const, nsmul_eq_mul, mul_one] at q
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (width_count D hm hk bounds) _)
    (by omega : 0 ≤ 4*(k+1))) q

theorem packing {n w z : ℤ} (hn : 0 ≤ n) (hw : 0 < w)
    (h : ∀ k : ℤ, 0 ≤ k → 4*(k+1)*(n-w*k) ≤ z) :
    n^2 ≤ w*z := by
  let k := n/(2*w)
  have hk : 0 ≤ k := Int.ediv_nonneg hn (by omega)
  have e : 2*w*k ≤ n := by
    rw [mul_comm]
    exact (Int.le_ediv_iff_mul_le (by omega : 0 < 2*w)).mp (le_refl k)
  have f : n < (k+1)*(2*w) := (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*w)).mp (by omega)
  have first : n*n ≤ (2*w*(k+1))*(2*(n-w*k)) :=
    mul_le_mul (by linarith) (by linarith) hn (by nlinarith)
  have last := mul_le_mul_of_nonneg_left (h k hk) hw.le
  linarith

theorem controls {T : ℕ} (ht : atAxis T) {m : ℤ} (hm : 0 ≤ m)
    (bound : ∀ v ∈ activeSites T, |v.1| ≤ m ∧ 1 ≤ v.2 ∧ v.2 ≤ 2*m+1) :
    let n : ℤ := Nat.count atAxis (T+1)
    let w := 2*m+1
    n ≤ ((activeSites T).card:ℤ) ∧ ((activeSites T).card:ℤ) ≤ w^2 ∧
    n^2 ≤ 4*w*steps T ∧ steps T ≤ 4*w*n := by
  intro n w
  have a : ∀ v ∈ activeSites T, |v.1| ≤ m ∧ 1 ≤ v.2 :=
    fun v hv => ⟨(bound v hv).1, (bound v hv).2.1⟩
  have h0 : 0 < w := by unfold w; omega
  obtain ⟨ea,ef⟩ := charges ht
  have b : n ≤ ((activeSites T).card:ℤ) := by
    change (Nat.count atAxis (T+1):ℤ) ≤ _
    rw [← ea]
    have h : value A (activeSites T) T ≤ ∑ _v ∈ activeSites T, (1:ℤ) := by
      apply sum_le_sum
      intro v _
      unfold A
      split <;> decide
    simpa using h
  have c : ((activeSites T).card:ℤ) ≤ w^2 := by
    have g := width_count _ hm h0.le a
    rw [filter_true_of_mem (fun v hv => (bound v hv).2.2)] at g
    exact g.trans_eq (by unfold w; ring)
  refine ⟨b,c,?_,?_⟩
  · have g := packing (n:=n) (Int.natCast_nonneg _) h0 (z:=4*steps T) (by
      intro k hk
      have u := high_charges _ T hm hk a
      rw [ea,ef] at u
      change 4*(k+1)*(n-w*k) ≤ steps T + 2*n + _ at u
      linarith [volume_cost T])
    linarith
  · have e := timer w h0.le (by rw [show (st T).pos.2 = 0 from ht]; omega)
      (fun v hv => (bound v hv).2.2)
    dsimp [n,steps]
    rw [Nat.count_succ, if_pos ht, Nat.cast_succ]
    linarith

end HalfPlane

namespace HalfPlane
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

theorem finite_estimates {n m v s : ℤ} (hn : 1 ≤ n) (_hm : 0 ≤ m)
    (rad : m^2 ≤ 24*n) (vol : v ≤ (2*m+1)^2) (vs : n ≤ v) (ss : v ≤ s)
    (lo : n^2 ≤ 4*(2*m+1)*s) (hi : s ≤ 4*(2*m+1)*n) :
    (2*m+1)^2 ≤ 121*n ∧ n^3 ≤ 1936*s^2 ∧ s^2 ≤ 1936*n^3 ∧ v ≤ 121*n := by
  have hw : (2*m+1)^2 ≤ 121*n := by nlinarith [sq_nonneg (m-5)]
  have l : (n^2)^2 ≤ (4*(2*m+1)*s)^2 := by gcongr
  have u : s^2 ≤ (4*(2*m+1)*n)^2 := by gcongr; omega
  refine ⟨hw,?_,?_,vol.trans hw⟩
  · apply le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg s)]
  · linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg n)]

end HalfPlane

-- Credit: @joaotiagojose
-- Source: https://lefttoask.com/contribute/210061e36231ab369c5f
namespace HalfPlane
open Finset
def Q (r : ℤ) (v : ℤ × ℤ) : ℤ := v.1^2 - v.2^2 - 4*v.1*v.2 + (4*r+1)*v.2
def cap (x y : ℤ) := max 0 (2*x + 1 - 4*y)
def bill (x y : ℤ) := (max 0 (x - 2*y))^2

theorem harmonic (r : ℤ) (v : ℤ × ℤ) :
    Q r (v+(0,-1)) + Q r (v+(1,0)) + Q r (v+(0,1)) + Q r (v+(-1,0)) - 4*Q r v = 0 := by
  rcases v with ⟨x,y⟩
  simp [Q]
  ring

theorem toll (r : ℤ) (v : ℤ × ℤ) (h : 1 ≤ v.2) (d : v.1+v.2 ≤ r+1) :
    max (max (max 0 (Q r (v+(0,-1))-Q r v))
      (Q r (v+(0,-1))+Q r (v+(1,0))-2*Q r v))
      (Q r v-Q r (v+(-1,0))) ≤ cap v.1 v.2 := by
  rcases v with ⟨x,y⟩
  simp only at h d
  simp only [Q, Prod.fst_add, Prod.snd_add, cap]
  refine max_le (max_le (max_le (le_max_left _ _) ?_) ?_) ?_
  · apply le_trans _ (le_max_left _ _)
    linarith
  · apply le_trans _ (le_max_right _ _)
    linarith
  · apply le_trans _ (le_max_right _ _)
    linarith

theorem payment (x y : ℤ) : 2*cap x (y+1) + bill x (y+1) ≤ bill x y := by
  unfold cap bill
  by_cases h : x - 2*(y+1) ≥ 0
  · rw [max_eq_right (by omega : 0 ≤ x - 2*(y+1)), max_eq_right (by omega : 0 ≤ x - 2*y),
       max_eq_right (by omega : 0 ≤ 2*x + 1 - 4*(y+1))]
    nlinarith
  · rw [max_eq_left (by omega : x - 2*(y+1) ≤ 0),
       max_eq_left (by omega : 2*x + 1 - 4*(y+1) ≤ 0)]
    simp

theorem insert_Icc (k : ℤ) (hk : 0 ≤ k) :
    Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
  ext i
  simp only [mem_insert, mem_Icc]
  omega

theorem column (x : ℤ) (n : ℕ) :
    2*(∑ y ∈ Icc 1 (n:ℤ), cap x y) + bill x n ≤ bill x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, insert_Icc _ (by omega), sum_insert (by simp)]
    linarith [payment x n]

noncomputable def reward (r : ℤ) := ∑ x ∈ Icc 1 r, x^2

theorem square_sum (n : ℕ) :
    6 * reward n = (n:ℤ)*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp [reward]
  | succ n ih =>
    unfold reward at *
    rw [Nat.cast_succ, insert_Icc _ (by omega), sum_insert (by simp)]
    linarith

theorem cubic (r : ℤ) (hr : 0 ≤ r) : r^3 ≤ 3 * reward r := by
  have E := square_sum r.toNat
  rw [Int.toNat_of_nonneg hr] at E
  nlinarith [sq_nonneg r]

theorem paid (D : Finset (ℤ × ℤ)) (r : ℤ) (n : ℕ)
    (bounds : ∀ v ∈ D, v.1 ≤ r ∧ 1 ≤ v.2 ∧ v.2 ≤ n) :
    2*(∑ v ∈ D, cap v.1 v.2) ≤ reward r := by
  let B := Icc 1 r ×ˢ Icc 1 (n:ℤ)
  let f : ℤ × ℤ → ℤ := fun v => cap v.1 v.2
  have eq : ∑ v ∈ D, f v = ∑ v ∈ D.filter (fun v => 1 ≤ v.1), f v := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv h
    obtain ⟨_,hy,_⟩ := bounds v hv
    have hno : ¬ 1 ≤ v.1 := fun h' => h (mem_filter.mpr ⟨hv,h'⟩)
    exact max_eq_left (by omega)
  have sub : D.filter (fun v => 1 ≤ v.1) ⊆ B := by
    intro v hv
    obtain ⟨h,hx⟩ := mem_filter.mp hv
    obtain ⟨h1,h2,h3⟩ := bounds v h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hx,h1⟩,mem_Icc.mpr ⟨h2,h3⟩⟩
  change 2*(∑ v ∈ D, f v) ≤ _
  rw [eq]
  have larger := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => le_max_left _ _)
  apply le_trans (mul_le_mul_of_nonneg_left larger (by decide : (0:ℤ) ≤ 2))
  unfold B
  rw [sum_product, mul_sum]
  apply sum_le_sum
  intro x hx
  have hx' := (mem_Icc.mp hx).1
  have h := column x n
  have e : bill x 0 = x^2 := by simp [bill,max_eq_right (by omega : 0 ≤ x)]
  rw [e] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h

end HalfPlane

namespace HalfPlane
open Finset
abbrev Cell := ℤ × ℤ
structure Current where
  S : ℤ
  E : ℤ
  N : ℤ
  W : ℤ

/-- All four counts differ by at most one with ties going to earlier directions. -/
def Ordered (p : Current) : Prop :=
  p.W ≤ p.N ∧ p.N ≤ p.E ∧ p.E ≤ p.S ∧ p.S ≤ p.W+1

def spend (p : Current) (h : Cell → ℤ) (v : Cell) :=
  p.S*(h (v+(0,-1))-h v) + p.E*(h (v+(1,0))-h v) +
  p.N*(h (v+(0,1))-h v) + p.W*(h (v+(-1,0))-h v)

theorem spend_cap (p : Current) (hp : Ordered p) (r : ℤ) (v : Cell)
    (hy : 1 ≤ v.2) (hd : v.1+v.2 ≤ r+1) :
    spend p (Q r) v ≤ cap v.1 v.2 := by
  obtain ⟨a,b,c,d⟩ := hp
  have t := toll r v hy hd
  simp only [max_le_iff] at t
  obtain ⟨⟨⟨u,i⟩,j⟩,k⟩ := t
  have e := congrArg (fun z : ℤ => z*p.N) (harmonic r v)
  unfold spend
  linarith only [e,mul_le_mul_of_nonneg_left u (by omega : 0 ≤ 1+p.W-p.S),
    mul_le_mul_of_nonneg_left i (by omega : 0 ≤ p.S-p.E),
    mul_le_mul_of_nonneg_left j (by omega : 0 ≤ p.E-p.N),
    mul_le_mul_of_nonneg_left k (by omega : 0 ≤ p.N-p.W)]

/-- A finite family of paths starts at (0,1) and ends at (x i,0).
Only its aggregate conservation equations and the shape bound are needed. -/
theorem aggregate {ι : Type*} (D : Finset Cell) (p : Cell → Current) (r : ℤ) (y : ℕ)
    (E : Finset ι) (x : ι → ℤ)
    (ordered : ∀ v ∈ D, Ordered (p v))
    (bounds : ∀ v ∈ D, 1 ≤ v.2 ∧ v.2 ≤ y ∧ v.1+v.2 ≤ r+1)
    (balance : ∀ h : Cell → ℤ, (∑ i ∈ E, h (x i,0)) - E.card*h (0,1)
      = ∑ v ∈ D, spend (p v) h v) :
    2*(∑ i ∈ E, (x i)^2) ≤ 8*r*E.card + reward r := by
  have a : ∑ v ∈ D, spend (p v) (Q r) v ≤ ∑ v ∈ D, cap v.1 v.2 :=
    sum_le_sum (fun v hv => spend_cap _ (ordered v hv) _ _
      (bounds v hv).1 (bounds v hv).2.2)
  have b := paid D r y (by
    intro v hv
    have := bounds v hv
    omega)
  have c := balance (Q r)
  have g : ∀ i, Q r (x i,0) = (x i)^2 := by intro i; simp [Q]
  simp only [g,show Q r (0,1) = 4*r by simp [Q]] at c
  linarith

theorem interval_lower {ι : Type*} (E : Finset ι) (x : ι → ℤ) (m : ℤ)
    (hits : ∀ j ∈ Icc 1 m, ∃ i ∈ E, |x i| = j) :
    reward m ≤ ∑ i ∈ E, (x i)^2 := by
  classical
  have sub : Icc 1 m ⊆ E.image (fun i => |x i|) := fun j hj => mem_image.mpr (hits j hj)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun z : ℤ => z^2) sub (fun z _ _ => sq_nonneg z)
  refine le_trans h ?_
  have e := sum_image_le_of_nonneg (s:=E) (g:=fun i => |x i|) (f:=fun z : ℤ => z^2)
      (fun z _ => sq_nonneg z)
  simpa only [sq_abs] using e

theorem radius {m r n K : ℤ} (hm : 0 ≤ m) (hr : r ≤ m) (hn : 0 ≤ n)
    (budget : 2*K ≤ 8*r*n + reward r) (hits : reward m ≤ K) :
    K ≤ 8*r*n ∧ m^2 ≤ 24*n := by
  have s : Icc 1 r ⊆ Icc 1 m := Icc_subset_Icc le_rfl hr
  have g : reward r ≤ reward m :=
    sum_le_sum_of_subset_of_nonneg s (fun z _ _ => sq_nonneg z)
  have k : K ≤ 8*r*n := by linarith
  refine ⟨k,?_⟩
  rcases hm.eq_or_lt with h|h
  · rw [← h]
    nlinarith
  apply le_of_mul_le_mul_left _ h
  linarith [cubic m hm, mul_le_mul_of_nonneg_right hr hn]

end HalfPlane

-- uses note #3161931
-- Credit: @joaotiagojose
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161930
namespace HalfPlane
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

/-- The diagonal landing lemma bounds the elevation above each column. -/
theorem geometry {T : ℕ} (ht : atAxis T) {m r : ℤ}
    (b : ∀ t ≤ T, |(st t).pos.1| ≤ m) (rb : ∀ t ≤ T, (st t).pos.1 ≤ r)
    (v : Site) (hv : v ∈ activeSites T) :
    -m ≤ v.1 ∧ v.1 ≤ r ∧ 1 ≤ v.2 ∧ v.1 + v.2 ≤ r+1 := by
  obtain ⟨t,h,rfl⟩ := mem_image.mp hv
  obtain ⟨ti,hz⟩ := mem_filter.mp h
  have tlt := mem_range.mp ti
  have ht0 : (st t).pos.2 ≠ 0 := hz
  have := altitude t
  let y := ((st t).pos.2-1).toNat
  have yp : (y:ℤ)+1 = (st t).pos.2 := by dsimp [y]; omega
  have occ : visited T ((st t).pos.1,(y:ℤ)+1) := ⟨t,tlt,Prod.ext rfl yp.symm⟩
  obtain ⟨u,hu,eq⟩ := diagonalLanding ht y occ
  have v1 := rb u hu
  rw [eq] at v1
  simp only at v1
  have v2 := abs_le.mp (b t (by omega))
  have v3 := rb t (by omega)
  omega

def cost (T : ℕ) : ℤ := ∑ t ∈ floorTimes (T+1), (st t).pos.1^2

theorem upper {T : ℕ} (ht : atAxis T) {m r : ℤ}
    (b : ∀ t ≤ T, |(st t).pos.1| ≤ m) (rb : ∀ t ≤ T, (st t).pos.1 ≤ r) :
    2 * cost T ≤ 8*r*(Nat.count atAxis (T+1):ℤ) + reward r := by
  have h := visitedBound (Q r) T ht (fun v _ => le_of_eq (harmonic r v))
  have rr : ∑ i ∈ floorTimes (T+1), Q r (st i).pos = cost T := by
    apply sum_congr rfl
    intro i hi
    have hh : (st i).pos.2 = 0 := (mem_filter.mp hi).2
    simp [Q,hh]
  rw [rr, card_floorTimes, show Q r (0,1) = 4*r by simp [Q]] at h
  have k : (∑ v ∈ activeSites T, allowance (Q r) v) ≤
      ∑ v ∈ activeSites T, cap v.1 v.2 := by
    apply sum_le_sum
    intro v hv
    have g := geometry ht b rb v hv
    exact toll r v g.2.2.1 g.2.2.2
  have a := paid (activeSites T) r (m+r+1).toNat (by
    intro v hv
    have g := geometry ht b rb v hv
    omega)
  linarith

-- uses note #3161933
-- Credit: @joaotiagojose
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161932
theorem lower {T : ℕ} (ht : atAxis T) (s : ℕ) (hs : s ≤ T) :
    reward |(st s).pos.1| ≤ cost T := by
  let f : Site → ℤ := fun v => v.1^2
  have nn (i : ℕ) (_ : i ∈ floorTimes (T+1)) : 0 ≤ f (st i).pos := sq_nonneg _
  by_cases pos : 0 ≤ (st s).pos.1
  · rw [abs_of_nonneg pos]
    apply boundaryReward f T _ _ nn
    intro x hx
    obtain ⟨i,hi,eq⟩ := crosses (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
    rw [← eq]
    exact occupiedColumn ht (le_trans hi hs)
  · rw [abs_of_neg (by omega : (st s).pos.1 < 0)]
    have hit (x : ℤ) (hx : x ∈ Icc (st s).pos.1 (-1)) :
        ∃ i ≤ T, (st i).pos = (x,0) := by
      obtain ⟨u,hu,eq⟩ := crossesLeft (t:=s) (x:=x) (by have := mem_Icc.mp hx; omega) (mem_Icc.mp hx).1
      rw [← eq]
      exact occupiedColumn ht (le_trans hu hs)
    have h := boundaryReward f T _ hit nn
    refine le_trans (le_of_eq ?_) h
    unfold reward
    refine sum_bij' (fun i _ => -i) (fun j _ => -j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_Icc.mp hi
      exact mem_Icc.mpr (by omega)
    · intro i hi
      have := mem_Icc.mp hi
      exact mem_Icc.mpr (by omega)
    · intros; simp
    · intros; simp
    · intros; simp [f]

theorem extremal (T : ℕ) (ht : atAxis T) :
    ∃ m : ℤ, 0 ≤ m ∧ (∀ t ≤ T, |(st t).pos.1| ≤ m) ∧
      m^2 ≤ 24 * (Nat.count atAxis (T+1):ℤ) ∧
      cost T ≤ 8*m*(Nat.count atAxis (T+1):ℤ) := by
  obtain ⟨s,hs,hh⟩ := exists_max_image (range (T+1)) (fun t => |(st t).pos.1|)
    ⟨0,mem_range.mpr (by omega)⟩
  let m := |(st s).pos.1|
  have hm : 0 ≤ m := abs_nonneg _
  have bound : ∀ t ≤ T, |(st t).pos.1| ≤ m := fun t h => hh t (mem_range.mpr (by omega))
  have h := upper ht bound (fun t h => (abs_le.mp (bound t h)).2)
  have g : reward m ≤ cost T := lower ht s (by have := mem_range.mp hs; omega)
  refine ⟨m,hm,bound,?_,by linarith⟩
  rcases hm.eq_or_lt with h0|h0
  · rw [← h0]; simp
  apply le_of_mul_le_mul_left _ h0
  linarith [cubic m hm]

end HalfPlane

namespace HalfPlane
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

-- uses note #3161936
-- Credit: @joaotiagojose
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161935
theorem growth {N : ℕ} (hN : 0 < N) : ∃ T : ℕ, atAxis T ∧ Nat.count atAxis (T+1) = N ∧
    T = Nat.nth atAxis (N-1) ∧
    (a N)^2 ≤ 24*(N:ℤ) ∧
    (∀ t ≤ T, (st t).pos.1^2 ≤ 24*(N:ℤ)) ∧
    (∀ t ≤ T, (st t).pos.2^2 ≤ 121*(N:ℤ)) ∧
    (∃ v ∈ activeSites T, (N:ℤ) ≤ 121*v.2^2) ∧
    (N:ℤ) ≤ (activeSites T).card ∧ ((activeSites T).card:ℤ) ≤ 121*N ∧
    (N:ℤ)^3 ≤ 1936*steps T^2 ∧ steps T^2 ≤ 1936*(N:ℤ)^3 ∧
    (∑ k ∈ range N, (a (k+1))^2)^2 ≤ 1536*(N:ℤ)^3 := by
  obtain ⟨T,ht,c⟩ := completed hN
  obtain ⟨m,hm,b,rad,g⟩ := extremal T ht
  have hb (v : Site) (hv : v ∈ activeSites T) :
      |v.1| ≤ m ∧ 1 ≤ v.2 ∧ v.2 ≤ 2*m+1 := by
    have gg := geometry ht b (fun t h => (abs_le.mp (b t h)).2) v hv
    rw [abs_le]
    omega
  have cont := controls ht hm hb
  dsimp only at cont
  rw [c] at cont rad g
  obtain ⟨vn,vw,l,u⟩ := cont
  have np : (1:ℤ) ≤ N := by omega
  obtain ⟨hw,ll,uu,vb⟩ := finite_estimates np hm rad vw vn (volume_cost T) l u
  have tc : Nat.count atAxis T + 1 = N := by simpa [Nat.count_succ,ht] using c
  have la : a N = (st T).pos.1 := by rw [← tc]; exact landingIndex T ht
  have tx (t : ℕ) (h : t ≤ T) : (st t).pos.1^2 ≤ 24*(N:ℤ) := by
    have p := abs_le.mp (b t h)
    nlinarith
  refine ⟨T,ht,c,?_,by rw [la];exact tx T le_rfl,tx,?_,?_,vn,vb,ll,uu,?_⟩
  · rw [← tc,Nat.add_sub_cancel,Nat.nth_count ht]
  · intro t ht'
    by_cases hz : atAxis t
    · rw [show (st t).pos.2 = 0 from hz]; simp
    have lt : t < T := lt_of_le_of_ne ht' (by rintro rfl; exact hz ht)
    have h := hb _ (inside T _ lt hz)
    nlinarith [h.2.1,h.2.2]
  · obtain ⟨v,hv,mx⟩ := exists_max_image (activeSites T) Prod.snd
      (card_pos.mp (by omega))
    have h1 := (hb _ hv).2.1
    have card := width_count (activeSites T) hm (by omega : 0 ≤ v.2)
      (fun z hz => ⟨(hb z hz).1,(hb z hz).2.1⟩)
    rw [filter_true_of_mem mx] at card
    have e : (N:ℤ)^2 ≤ ((2*m+1)*v.2)^2 := by gcongr; omega
    refine ⟨v,hv,?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℤ) by omega)
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg v.2)]
  · have eq := indexedLandings (fun v => v.1^2) (T+1)
    rw [c] at eq
    change cost T = _ at eq
    have nn : 0 ≤ cost T := sum_nonneg (fun _ _ => sq_nonneg _)
    change (∑ k ∈ range N, (a (k+1))^2)^2 ≤ _
    rw [← eq]
    have p : cost T ^ 2 ≤ (8*m*N)^2 := by gcongr
    linarith [mul_le_mul_of_nonneg_right rad (sq_nonneg (N:ℤ))]

end HalfPlane

noncomputable section
namespace RotorEnergy
open Real OMA.S_oeis_a402155

def r (t : ℝ) := 2 - cos t - √((2 - cos t)^2 - 1)

theorem roots (t : ℝ) : 0 ≤ r t ∧ r t ≤ 1 ∧
    r t ^ 2 + 1 = (4 - 2*cos t) * r t := by
  have h := cos_le_one t
  have s := sq_sqrt (show 0 ≤ (2 - cos t)^2 - 1 by nlinarith)
  have b := sqrt_nonneg ((2 - cos t)^2 - 1)
  unfold r
  exact ⟨by nlinarith, by nlinarith, by linarith⟩

def mode (x : ℤ) (y : ℕ) (t : ℝ) := r t ^ y * cos (x*t)
def P (x : ℤ) (y : ℕ) := (1/π)* ∫ t in (0:ℝ)..π, mode x y t
def kernel (m : ℤ) (v : ℤ × ℤ) := if 0 ≤ v.2 then P (m-v.1) v.2.toNat else 0

lemma mode_int (x : ℤ) (y : ℕ) :
    IntervalIntegrable (mode x y) MeasureTheory.volume 0 π := by
  apply Continuous.intervalIntegrable
  unfold mode r
  fun_prop

theorem P_bound (x : ℤ) (y : ℕ) : |P x y| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=π)
    (f:=mode x y) (C:=1) (by
      intro t _
      rw [Real.norm_eq_abs,mode,abs_mul,abs_of_nonneg (pow_nonneg (roots t).1 y)]
      exact mul_le_one₀ (pow_le_one₀ (roots t).1 (roots t).2.1) (abs_nonneg _) (abs_cos_le_one _))
  rw [Real.norm_eq_abs, sub_zero,abs_of_pos pi_pos,one_mul] at h
  unfold P
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<1/π)]
  calc
    _ ≤ (1/π)*π := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

theorem bottom (x : ℤ) : P x 0 = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · simp [P,h,mode,Real.pi_ne_zero]
  have hn : (x:ℝ) ≠ 0 := by exact_mod_cast h
  simp only [P,mode,pow_zero,one_mul,if_neg h]
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos]
  simp [Real.sin_int_mul_pi]

theorem recurrence (x : ℤ) (y : ℕ) :
    P x y + P (x-1) (y+1) + P x (y+2) + P (x+1) (y+1) = 4 * P x (y+1) := by
  unfold P
  rw [← mul_add, ← mul_add, ← mul_add, mul_left_comm (4:ℝ),
      ← intervalIntegral.integral_add (mode_int _ _) (mode_int _ _),
      ← intervalIntegral.integral_add ((mode_int _ _).add (mode_int _ _)) (mode_int _ _),
      ← intervalIntegral.integral_add (((mode_int _ _).add (mode_int _ _)).add (mode_int _ _)) (mode_int _ _),
      ← intervalIntegral.integral_const_mul (4:ℝ)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [mode,Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,cos_add,cos_sub,
    pow_succ]
  linear_combination (r t ^ y * cos (x*t)) * (roots t).2.2

theorem source (m : ℤ) : kernel m (0,1) = q m := by
  simp [kernel,P,q,mode,r]

theorem floor_value (m x : ℤ) : kernel m (x,0) = if x = m then 1 else 0 := by
  simp [kernel,bottom,sub_eq_zero,eq_comm]

end RotorEnergy
end

noncomputable section
namespace RotorEnergy
open Finset

def seg (k : ℕ) := Icc (-(k:ℤ)) (k:ℤ)
def dd (f : ℤ → ℝ) (x : ℤ) := f (x+1) + f (x-1) - 2*f x
def band (n : ℕ) (f : ℤ → ℝ) := ∑ i ∈ range n, ∑ x ∈ seg (n+i), f x

lemma boundary (k : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ seg k, dd f x = (f (k+1) + f (-(k:ℤ)-1)) - (f k + f (-k)) := by
  let g (i : ℕ) := f ((i:ℤ)-k) - f ((i:ℤ)-k-1)
  calc
    _ = ∑ i ∈ range (2*k+1), (g (i+1)-g i) := by
      refine sum_bij' (fun x _ => (x+k).toNat) (fun i _ => (i:ℤ)-k) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [seg,mem_Icc] at hx; rw [mem_range]; omega
      · intro i hi; rw [mem_range] at hi; simp only [seg,mem_Icc]; omega
      · intro x hx; simp only [seg,mem_Icc] at hx; omega
      · intro i _; omega
      · intro x hx
        simp only [seg,mem_Icc] at hx
        unfold g dd
        rw [show (((x+(k:ℤ)).toNat+1:ℕ):ℤ)-k=x+1 by omega,
            show ((x+(k:ℤ)).toNat:ℤ)-k=x by omega,add_sub_cancel_right]
        ring
    _ = _ := by
      rw [sum_range_sub]
      unfold g
      rw [show ((2*k+1:ℕ):ℤ)-k=k+1 by omega,add_sub_cancel_right]
      simp
      ring

theorem band_dd (n : ℕ) (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    band n (dd f) ≤ 2 := by
  let g (i : ℕ) := f ((n+i:ℕ):ℤ) + f (-((n+i:ℕ):ℤ))
  have e : band n (dd f) = g n - g 0 := by
    rw [← sum_range_sub g]
    apply sum_congr rfl
    intro i _
    rw [boundary]
    unfold g
    push_cast
    rw [show (n:ℤ)+(i+1)=n+i+1 by ring, show -((n:ℤ)+i+1)= -((n:ℤ)+i)-1 by ring]
  rw [e]
  unfold g
  exact sub_le_self _ (add_nonneg (hf _).1 (hf _).1) |>.trans
    (by linarith only [add_le_add (hf ((n+n:ℕ):ℤ)).2 (hf (-((n+n:ℕ):ℤ))).2])

lemma band_le (n : ℕ) (f : ℤ → ℝ) (hf : ∀ x, f x ≤ 2) :
    band n f ≤ 8 * (n:ℝ)^2 := by
  unfold band
  calc
    _ ≤ ∑ _i ∈ range n, (4*n:ℝ)*2 := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      have b : #(seg (n+i)) ≤ 4*n := by rw [seg,Int.card_Icc]; omega
      have h := sum_le_card_nsmul (seg (n+i)) f 2 (fun x _ => hf x)
      rw [nsmul_eq_mul] at h
      apply h.trans
      gcongr
      exact_mod_cast b
    _ = _ := by simp; ring

lemma band_swap (n : ℕ) (f : ℤ → ℤ → ℝ) :
    band n (fun x => band n (f x)) = band n (fun y => band n (fun x => f x y)) := by
  unfold band
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma band_add (n : ℕ) (f g : ℤ → ℝ) :
    band n (fun i => f i + g i) = band n f + band n g := by
  simp only [band,sum_add_distrib]

lemma band_single (n : ℕ) (m : ℤ) (r : ℝ) (hr : 0 ≤ r) :
    band n (fun i => if i=m then r else 0) ≤ n*r := by
  unfold band
  rw [show (n:ℝ)*r = ∑ _i ∈ range n, r by simp]
  apply sum_le_sum
  intro i _
  rw [sum_ite_eq']
  split <;> simp [hr]

end RotorEnergy
end

noncomputable section
namespace RotorEnergy
open Finset

def charge (u : ℤ × ℤ → ℝ) (m : ℤ) (v : ℤ × ℤ) : ℝ :=
  dd (fun z => u (z,v.2)) v.1 + dd (fun z => u (v.1,z)) v.2 +
     (if v.1 = m then (if v.2 = 0 then 4 else 0) else 0)

lemma band_mono (n : ℕ) {f g : ℤ → ℝ} (h : ∀ x, f x ≤ g x) :
    band n f ≤ band n g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

lemma band_zero (n : ℕ) : band n (fun _ => 0) = 0 := by simp [band]

lemma band_mass (n : ℕ) (m : ℤ) :
    band n (fun x => band n (fun y => if x=m then (if y=0 then 4 else 0) else 0)) ≤
      n * (n * 4 : ℝ) := by
  apply le_trans _ (band_single n m (n*4) (by positivity))
  apply band_mono
  intro x
  by_cases e : x=m
  · simp only [e,if_true]
    exact band_single n 0 4 (by norm_num)
  · simp only [if_neg e,band_zero,le_refl]

theorem plane (n : ℕ) (m : ℤ) (u : ℤ × ℤ → ℝ)
    (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1) :
    band n (fun x => band n (fun y => charge u m (x,y))) ≤ 20 * (n:ℝ)^2 := by
  let X (x y : ℤ) := dd (fun z => u (z,y)) x
  let Y (x y : ℤ) := dd (fun z => u (x,z)) y
  let Z (x y : ℤ) : ℝ := if x=m then (if y=0 then 4 else 0) else 0
  have hx : band n (fun x => band n (X x)) ≤ 8 * (n:ℝ)^2 := by
    rw [band_swap]
    exact band_le n _ fun y => band_dd n _ (fun z => hu (z,y))
  have hy : band n (fun x => band n (Y x)) ≤ 8 * (n:ℝ)^2 :=
    band_le n _ fun x => band_dd n _ (fun z => hu (x,z))
  have hz : band n (fun x => band n (Z x)) ≤ n*(n*4:ℝ) := band_mass n m
  change band n (fun x => band n (fun y => X x y + Y x y + Z x y)) ≤ _
  simp only [band_add]
  linarith only [hx,hy,hz]

lemma plane_lower (D : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) (hf : ∀ v, 0 ≤ f v)
    (n : ℕ) (hd : ∀ v ∈ D, v.1 ∈ seg n ∧ v.2 ∈ seg n) :
    (n:ℝ)^2 * (∑ v ∈ D, f v) ≤ band n (fun x => band n (fun y => f (x,y))) := by
  have sub (k : ℕ) (x : ℤ) (h : x ∈ seg n) : x ∈ seg (n+k) := by
    simp only [seg,mem_Icc] at *
    omega
  calc
    _ = ∑ _i ∈ range n, ∑ _j ∈ range n, ∑ v ∈ D, f v := by
      simp [sq,mul_assoc]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold band
      rw [sum_comm (s:=seg (n+i))]
      apply sum_le_sum
      intro j _
      rw [← sum_product]
      apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hf v)
      intro v hv
      exact mem_product.mpr ⟨sub _ _ (hd v hv).1, sub _ _ (hd v hv).2⟩

theorem finite_charge (D : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℝ) (m : ℤ)
    (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1) (hc : ∀ v, 0 ≤ charge u m v) :
    ∑ v ∈ D, charge u m v ≤ 20 := by
  let n := (D.sup fun v => v.1.natAbs + v.2.natAbs) + 1
  have hd : ∀ v ∈ D, v.1 ∈ seg n ∧ v.2 ∈ seg n := by
    intro v hv
    have h := le_sup (f:=fun w : ℤ × ℤ => w.1.natAbs + w.2.natAbs) hv
    simp only [seg,mem_Icc,n]
    omega
  have hp : 0 < n := Nat.succ_pos _
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  rw [mul_comm _ (20:ℝ)]
  exact (plane_lower D _ hc n hd).trans (plane n m u hu)

end RotorEnergy
end

noncomputable section
namespace RotorEnergy
open OMA.S_oeis_a402155 A402155Work A402155Work.Energy Finset

theorem harmonic (m : ℤ) (v : Site) (hv : 0 < v.2) : lap (kernel m) v = 0 := by
  rcases v with ⟨x,y⟩
  change 0 < y at hv
  let k := (y-1).toNat
  have e : y.toNat = k+1 := by unfold k; omega
  have u : (y+1).toNat = k+2 := by unfold k; omega
  have d : (y + -1).toNat = k := by unfold k; omega
  simp only [lap, kernel,Prod.fst_add,Prod.snd_add,add_zero,
    if_pos (show 0 ≤ y + -1 by omega),if_pos (show 0 ≤ y+1 by omega),if_pos hv.le,
    d,u,e,show m-(x+1)=m-x-1 by omega,show m-(x + -1)=m-x+1 by omega]
  exact sub_eq_zero.mpr (recurrence _ _)

def U (m : ℤ) (v : Site) := kernel m v ^ 2

lemma U_bound (m : ℤ) (v : Site) : 0 ≤ U m v ∧ U m v ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold U kernel
  split
  · have b := abs_le.mp (P_bound (m-v.1) v.2.toNat)
    nlinarith
  · norm_num

theorem charge_formula (m : ℤ) (v : Site) (hv : 0 < v.2) :
    charge (U m) m v =
    (kernel m (v+(0,-1))-kernel m v)^2 + (kernel m (v+(1,0))-kernel m v)^2 +
    (kernel m (v+(0,1))-kernel m v)^2 + (kernel m (v+(-1,0))-kernel m v)^2 := by
  have h := harmonic m v hv
  rcases v with ⟨x,y⟩
  have hy : y ≠ 0 := ne_of_gt hv
  simp only [charge,dd,lap,U,if_neg hy,ite_self,add_zero,Prod.mk_add_mk,
    show x + -1 = x-1 by omega,show y + -1 = y-1 by omega] at h ⊢
  linear_combination 2 * kernel m (x,y) * h

theorem charge_nonneg (m : ℤ) (v : Site) : 0 ≤ charge (U m) m v := by
  by_cases hv : 0 < v.2
  · rw [charge_formula m v hv]; positivity
  rcases v with ⟨x,y⟩
  change ¬0 < y at hv
  have h : 4*U m (x,y) = (if x=m then (if y=0 then (4:ℝ) else 0) else 0) := by
    rcases (not_lt.mp hv).eq_or_lt with h|h
    · subst y; simp [U,floor_value]
    · simp [U,kernel,not_le.mpr h,ne_of_lt h]
  simp only [charge,dd]
  rw [← h]
  linarith [(U_bound m (x+1,y)).1, (U_bound m (x-1,y)).1,
    (U_bound m (x,y+1)).1,(U_bound m (x,y-1)).1]

lemma phase_sq (m : ℤ) (v : Site) (hv : 0 < v.2) (k : ℕ) :
    phase (kernel m) v k ^ 2 ≤ 2 * charge (U m) m v := by
  rw [charge_formula m v hv]
  set a := kernel m (v+(0,-1))
  set b := kernel m (v+(1,0))
  set d := kernel m (v+(0,1))
  set e := kernel m (v+(-1,0))
  set u := kernel m v
  unfold phase
  split_ifs <;> nlinarith only [sq_nonneg (a-u),sq_nonneg (b-u),
    sq_nonneg (d-u),sq_nonneg (e-u),sq_nonneg (a-b)]

theorem energy (m : ℤ) (D : Finset Site) (hd : ∀ v ∈ D, 0 < v.2) (T : ℕ) :
    rotorSum (kernel m) D T ^ 2 ≤ 40 * (D.card:ℝ) := by
  let w (v : Site) := phase (kernel m) v ((st T).rot v)
  have b : (∑ v ∈ D, w v ^ 2) ≤ 40 := by
    calc
      _ ≤ ∑ v ∈ D, 2 * charge (U m) m v := sum_le_sum fun v h => phase_sq m v (hd v h) _
      _ ≤ 40 := by
        rw [← mul_sum]
        linarith [finite_charge D (U m) m (U_bound m) (charge_nonneg m)]
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rw [mul_comm (40:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left b (by positivity))

lemma landings (n : ℕ) (m : ℤ) :
    ∑ k ∈ range n, kernel m (a (k+1),0) = (c n m:ℝ) := by
  rw [c, ← sum_boole]
  simp only [floor_value]
  refine sum_bij' (fun k _ => k+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
  · intro k h; simp only [mem_range] at h; rw [mem_Icc]; omega
  · intro k h; rw [mem_Icc] at h; rw [mem_range]; omega
  · intro k _; omega
  · intro k h; rw [mem_Icc] at h; omega
  · intro k _; rfl

theorem envelope (n : ℕ) (m : ℤ) :
    ((c n m : ℝ) - n*q m)^2 ≤ 4840 * n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,c]
  obtain ⟨T,ht,e,_,_,_,_,_,_,vol,_⟩ := HalfPlane.growth h
  have inc (i : ℕ) (hi : i < T) (ha : ¬atAxis i) : (st i).pos ∈ activeSites T :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ha⟩,rfl⟩
  have above (v : Site) (hv : v ∈ activeSites T) : 0 < v.2 := by
    obtain ⟨t,hh,rfl⟩ := mem_image.mp hv
    exact lt_of_le_of_ne (altitude _) (Ne.symm (mem_filter.mp hh).2)
  have z : defects (kernel m) T = 0 := by
    apply sum_eq_zero
    intro i hi
    split_ifs with a
    · exact harmonic m _ (above _ (inc _ (mem_range.mp hi) a.1))
    · rfl
  have eq := completedIdentity (kernel m) _ T ht inc
  rw [indexedLandings,card_floorTimes,e,landings,source,z,add_zero] at eq
  rw [eq]
  have bound : ((activeSites T).card:ℝ) ≤ 121*n := by exact_mod_cast vol
  linarith [energy m (activeSites T) above T]

end RotorEnergy
end

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1.H1 := by
  exact ⟨4840, by norm_num, fun n => RotorEnergy.envelope n 0⟩
