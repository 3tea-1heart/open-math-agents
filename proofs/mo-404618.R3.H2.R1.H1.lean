import OMAReductions.R_mo_404618_R3_H2_R1

-- Registered step mo-404618.R3.H2.R1.H1. Lower half of the two-ant mirror descent.
-- Credit: @mjkang-estrella for the signed classification, strengthened board invariant,
-- bridge from the exchange simulation to the translating tails, and combined proof.
-- Credit: Rocky (@jeremymccartycollective-ai) for the split and @Cameron-Lyons for R3.
-- Source: https://mathoverflow.net/questions/404618
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R3.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R3.lean
-- Credit: @mattdax for the least-return bridge and the application of the drift lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R3.H1.R1.H2.lean

/- For a negative vertical offset the solo ant band leaves a finite triangle.
   The certificate below classifies every point in it using the signed offset
   itself. A head-on exchange forces the first return to be four times an odd
   number. A translating pair of forward regions rules out a return forever.
   Either conclusion contradicts a mirror at 4n with all the positive boards
   at multiples of four up to that time nonempty. -/

open OMA.S_mo_404618 Function
namespace AntBridge
open OMA.R_mo_404618_R3
def Good (x y : ℤ) : Prop :=
  ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

theorem exclude (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs)
    (h : Good x y) (n : ℕ) (hn : 0 < n)
    (r : step^[4*n+4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y)) :
    step^[4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
  classical
  have e : ∃ t, 0 < t ∧ Returns 0 (x,y) t :=
    ⟨4*n+4*n, by omega, (returns_form 0 (x,y) _).mpr (.inl r)⟩
  have least : IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} (Nat.find e) :=
    ⟨Nat.find_spec e, fun _ hu => Nat.find_min' e hu⟩
  have ox : Odd (((0 : Cell).1 - (x,y).1).natAbs) := by simpa using ho
  have ey : Even (((0 : Cell).2 - (x,y).2).natAbs) := by simpa using he
  have d := least_divides ox ey least r
  have ret := (return_phase ox ey least.1.2).2
  obtain ⟨k,hk⟩ := h _ least
  have dv : Nat.find e ∣ 4*n := by
    obtain ⟨t,ht⟩ := d
    rw [hk] at ht ⊢
    rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
    · refine ⟨u,?_⟩
      rw [hu, Nat.mul_add] at ht
      omega
    · have eq : 4*(2*k+1)*t = 8*((2*k+1)*u+k)+4 := by rw [hu]; ring
      rw [eq] at ht
      omega
  obtain ⟨m,hm⟩ := dv
  rw [hm]
  exact periodic_extension ret m 0
end AntBridge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.lean
-- Credit: @Aranduil, with the diagonal-band approach motivated by @Chihiro-g and @alinamuliak.
namespace SoloBand
lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x=y then y ∉ S else y ∈ S := by
  by_cases h : x=y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]

lemma position_sum (p q : Cell) (t : ℕ) (h : Returns p q t) (u : ℕ) :
    let a := step^[u] (initial p q)
    let b := step^[u%t] (initial p q)
    a.first.position.1 + a.second.position.1 =
      b.first.position.1 + b.second.position.1 := by
  let swap := fun s : Configuration => (⟨s.black,s.second,s.first⟩ : Configuration)
  have hc : Function.Commute step swap := by
    intro s
    have hh : toggle (toggle s.black s.second.position) s.first.position =
        toggle (toggle s.black s.first.position) s.second.position := by
      ext z
      simp only [toggle_mem]
      split_ifs <;> simp
    simp [step,swap,hh]
  let s := initial p q
  have ext (x y : Configuration) (hb : x.black=y.black) (h₁ : x.first=y.first)
      (h₂ : x.second=y.second) : x=y := by cases x; cases y; simp_all only
  have he : step^[t] s = s ∨ step^[t] s = swap s := by
    change (step^[t] s).black = s.black ∧ _ at h
    obtain ⟨hb,hf⟩ := h
    change (step^[t] s).first=s.first ∧ (step^[t] s).second=s.second ∨
      (step^[t] s).first=s.second ∧ (step^[t] s).second=s.first at hf
    rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (ext _ _ hb h₁ h₂)
    · exact Or.inr (ext _ _ hb h₁ h₂)
  let f := fun a : Configuration => a.first.position.1 + a.second.position.1
  have one (n : ℕ) : f (step^[n+t] s) = f (step^[n] s) := by
    rw [iterate_add_apply]
    rcases he with e|e
    · rw [e]
    · rw [e,hc.iterate_left n s]; exact add_comm _ _
  have aux (n m : ℕ) : f (step^[n+t*m] s) = f (step^[n] s) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, one, ih]
  change f (step^[u] s) = f (step^[u%t] s)
  simpa only [Nat.mod_add_div] using aux (u%t) (u/t)

/- Separated ants are governed by a common bit tape. Its column i is
    29 minus the horizontal displacement. Its row j is 48 minus x-y.
    A cut w discards the first w columns, which are never read again. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem escape (p q : Cell) (N : ℕ)
    (sep : ∀ i j u v : ℕ,
      i ≤ 54 + 2*N → u ≤ 54 + 2*N →
      j < 83 → (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76) →
      v < 83 → (u ≤ 48 ∧ u ≤ v+3 ∧ v ≤ u+41 ∨ 49 ≤ u ∧ 66 ≤ v ∧ v ≤ 76) →
      q.1 - p.1 = (u:ℤ) - i → q.1 - p.1 - (q.2-p.2) ≠ (v:ℤ) - j)
    (T : ℕ) (ht : 0 < T) (hr : Returns p q T) (hu : T ≤ 10296 + 104*N) : False := by
  let good := fun (i j : ℕ) => j < 83 ∧ (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76)
  let turn := fun (B i j d : ℕ) =>
    (d + (if B.testBit (83*i+j) then 3 else 1)) % 4
  let nextI := fun (i e : ℕ) => if e=1 then i-1 else if e=3 then i+1 else i
  let nextJ := fun (j e : ℕ) => if e=1 ∨ e=2 then j-1 else j+1
  let safe := fun (i j e : ℕ) => (e≠1 ∨ 0 < i) ∧ ((e≠1 ∧ e≠2) ∨ 0 < j)
  let change := fun (B i j : ℕ) => B ^^^ (1 <<< (83*i+j))
  let cap := fun (w : ℕ) => if w=0 then 52 else 5
  let run := fun (w n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) f
      (fun _ g B i j d =>
        let e := turn B i j d
        decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j e) &&
          g (change B i j) (nextI i e) (nextJ j e) e) n
  let tape := 0x330000000000000000000728000000000000000000afc00000000000000000197c0000000000000000
  let ready := fun (cut B i j d : ℕ) =>
    decide (B >>> (83*cut) = tape) && decide (i = cut+2) && decide (j = 72) && decide (d = 0)

  let cell := fun (z : Cell) (i j : ℕ) =>
    ((z.1 + 29 - i, z.2 - 19 - i + j) : Cell)
  let face := fun (d : ℕ) => if d=0 then ((0,1) : Cell) else if d=1 then (1,0)
    else if d=2 then (0,-1) else (-1,0)
  let agree := fun (s : Configuration) (B w : ℕ) =>
    ∀ i j : ℕ, w+i ≤ 54+2*N → good (w+i) j →
      (cell p (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true) ∧
      (cell q (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
  let matchAt := fun (s : Configuration) (w B i j d : ℕ) =>
    agree s B w ∧ s.first = ⟨cell p (w+i) j, face d⟩ ∧
    s.second = ⟨cell q (w+i) j, face d⟩ ∧ d < 4
  have apart (i j u v : ℕ) (hli : i ≤ 54+2*N) (hlv : u ≤ 54+2*N) (hi : good i j) (hu : good u v) :
      cell p i j ≠ cell q u v := by
    intro h
    simp only [cell, Prod.mk.injEq] at h
    exact sep i j u v hli hlv hi.1 hi.2 hu.1 hu.2 (by omega) (by omega)
  have inj (z : Cell) (w i j u v : ℕ) (hi : good (w+i) j) (hu : good (w+u) v) :
      cell z (w+i) j = cell z (w+u) v ↔ 83*i+j = 83*u+v := by
    simp only [cell, Prod.mk.injEq]
    have := hi.1
    have := hu.1
    omega
  have changeBit (B i j u v : ℕ) :
      (change B i j).testBit (83*u+v) = true ↔
      if 83*i+j=83*u+v then ¬ B.testBit (83*u+v) = true else B.testBit (83*u+v) = true := by
    simp only [change, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split <;> rename_i hh <;> simp [hh]
  have update (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) :
      agree (step s) (change B i j) w := by
    intro u v hv hu
    have ha := apart _ _ _ _ hi hv hg hu
    have hb := (apart _ _ _ _ hv hi hu hg).symm
    obtain ⟨hp,hq⟩ := hs.1 u v hv hu
    simp only [step, hs.2.1, hs.2.2.1, toggle_mem, if_neg ha, if_neg hb,
      inj _ w i j u v hg hu, hp, hq, changeBit]
    exact ⟨trivial,trivial⟩

  have move (s : Configuration) (w B i j d : ℕ) (z : Cell)
      (hs : cell z (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
      (hd : d < 4) (he : safe i j (turn B i j d)) :
      moveAnt s.black ⟨cell z (w+i) j, face d⟩ =
        ⟨cell z (w+nextI i (turn B i j d)) (nextJ j (turn B i j d)), face (turn B i j d)⟩ := by
    have aux (e : ℕ) (h : e < 4) (he : safe i j e) :
        cell z (w+i) j + face e = cell z (w+nextI i e) (nextJ j e) := by
      interval_cases e <;> norm_num [cell, face, safe, nextI, nextJ] at he ⊢ <;>
        omega
    let e := turn B i j d
    have hdir : (if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)) = face e := by
      simp only [hs]
      unfold e turn
      interval_cases d <;> split <;> norm_num [face]
    have haux := aux e (Nat.mod_lt _ (by decide)) he
    let v := if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)
    change (⟨cell z (w+i) j + v, v⟩ : Ant) = _
    have hv : v = face e := hdir
    rw [hv,haux]
  have advance (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) (he : safe i j (turn B i j d)) :
      matchAt (step s) w (change B i j) (nextI i (turn B i j d))
        (nextJ j (turn B i j d)) (turn B i j d) := by
    obtain ⟨hp,hq⟩ := hs.1 i j hi hg
    refine ⟨update _ _ _ _ _ _ hs hi hg,?_,?_,Nat.mod_lt _ (by decide)⟩
    · change moveAnt s.black s.first = _
      rw [hs.2.1]
      exact move _ _ _ _ _ _ _ hp hs.2.2.2 he
    · change moveAnt s.black s.second = _
      rw [hs.2.2.1]
      exact move _ _ _ _ _ _ _ hq hs.2.2.2 he

  have cut (s : Configuration) (w B i j d m : ℕ) (hm : m ≤ i)
      (hs : matchAt s w B i j d) :
      matchAt s (w+m) (B >>> (83*m)) (i-m) j d := by
    refine ⟨?_,?_,?_,hs.2.2.2⟩
    · intro u v hv hu
      rw [add_assoc] at hu
      rw [Nat.testBit_shiftRight, add_assoc,
        show 83*m + (83*u+v) = 83*(m+u)+v by omega]
      exact hs.1 _ _ (by omega) hu
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.1
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.2.1
  let mass := fun s : Configuration => s.first.position.1+s.second.position.1
  have check (n w m B i j d : ℕ) (s : Configuration) (hs : matchAt s w B i j d)
      (hw : w + cap w ≤ 54+2*N) (h : run w n (ready m) B i j d = true) :
      matchAt (step^[n] s) (w+m) tape 2 72 0 ∧
        ∀ t < n, p.1+q.1+58-2*((w+cap w : ℕ) : ℤ) ≤ mass (step^[t] s) := by
    induction n generalizing s B i j d with
    | zero =>
      change ready m B i j d = true at h
      simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hB,hi⟩,hj⟩,hd⟩ := h
      have hh := cut s w B i j d m (by omega) hs
      rw [hB, show i-m=2 by omega, hj, hd] at hh
      exact ⟨hh,by simp⟩
    | succ n ih =>
      change (decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j (turn B i j d)) &&
        run w n (ready m) (change B i j) (nextI i (turn B i j d))
          (nextJ j (turn B i j d)) (turn B i j d)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [iterate_succ_apply]
      have hcap := h.1.1.1
      have hh := ih _ _ _ _ _ (advance _ _ _ _ _ _ hs (by omega) h.1.1.2 h.1.2) h.2
      refine ⟨hh.1, ?_⟩
      intro t ht
      cases t with
      | zero =>
        simp only [iterate_zero_apply, mass, hs.2.1, hs.2.2.1, cell]
        omega
      | succ t =>
        rw [iterate_succ_apply]
        exact hh.2 _ (by omega)
  have start : matchAt (initial p q) 0 0 29 48 0 := by
    refine ⟨?_,?_,?_,by decide⟩
    · intro i j _ _
      simp [initial]
    · change (⟨p,(0,1)⟩ : Ant) = ⟨cell p (0+29) 48, face 0⟩
      have hh : cell p (0+29) 48 = p := by ext <;> simp [cell]; omega
      rw [hh]; rfl
    · change (⟨q,(0,1)⟩ : Ant) = ⟨cell q (0+29) 48, face 0⟩
      have hh : cell q (0+29) 48 = q := by ext <;> simp [cell]; omega
      rw [hh]; rfl

  have initial_certificate : run 0 10296 (ready 49) 0 29 48 0 = true := by decide +kernel
  have block (w : ℕ) (hw : 49 ≤ w) :
      run w 104 (ready 2) tape 2 72 0 = true := by
    have hrun (n : ℕ) : run w n (ready 2) = run 49 n (ready 2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        funext B i j d
        have hgood : good (w+i) j ↔ good (49+i) j := by simp only [good]; omega
        have hdec : decide (good (w+i) j) = decide (good (49+i) j) := by simp [hgood]
        have hcap : cap w = cap 49 := by simp [cap, show w ≠ 0 by omega]
        change (decide (i ≤ cap w) && decide (good (w+i) j) && _ && run w n (ready 2) _ _ _ _) =
          (decide (i ≤ cap 49) && decide (good (49+i) j) && _ && run 49 n (ready 2) _ _ _ _)
        rw [ih, hdec, hcap]
    rw [hrun]
    decide +kernel

  have travels (n : ℕ) (hn : n ≤ N+1) :
      matchAt (step^[10296+104*n] (initial p q)) (49+2*n) tape 2 72 0 ∧
      ∀ t < 10296+104*n, p.1+q.1+58-2*((52+2*n : ℕ) : ℤ) ≤
        mass (step^[t] (initial p q)) := by
    induction n with
    | zero =>
      simpa only [cap, if_true, zero_add, mul_zero, add_zero] using
        check 10296 0 49 0 29 48 0 _ start (by simp [cap]; omega) initial_certificate
    | succ n ih =>
      have hw : cap (49+2*n) = 5 := by simp [cap]
      have h := ih (by omega)
      have hh := check 104 (49+2*n) 2 _ _ _ _ _ h.1 (by omega) (block _ (by omega))
      constructor
      · rw [show 10296+104*(n+1)=104+(10296+104*n) by omega, iterate_add_apply,
          show 49+2*(n+1)=49+2*n+2 by omega]
        exact hh.1
      · intro t hlt
        by_cases he : t < 10296+104*n
        · have := h.2 t he
          omega
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
          rw [hr, add_comm (10296+104*n) r, iterate_add_apply]
          have := hh.2 r (by omega)
          omega
  let L := 10296+104*(N+1)
  have he : mass (step^[L] (initial p q)) = mass (step^[L%T] (initial p q)) :=
    position_sum _ _ _ hr L
  have hbound := (travels N (by omega)).2 (L%T) (lt_of_lt_of_le (Nat.mod_lt _ ht) hu)
  rw [← he] at hbound
  have last := (travels (N+1) (by omega)).1
  unfold L mass at hbound
  rw [last.2.1, last.2.2.1] at hbound
  simp only [cell] at hbound
  omega
end SoloBand

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R2.H1.R2.H1.lean
-- Credit: @longvvy. The invariant here also witnesses an address for every black point
-- so that after the exchange simulation we can check a translating infinite tail.
namespace OMA.Exchange404618
open S_mo_404618 Function

/- An index r in a strip of width w represents (r - k * (r / w), r / w).
   The pitch k may differ from w by one to follow a diagonal path. -/
def cell (w k r : ℕ) : Cell :=
  ((r : ℤ) - k * (↑(r / w) : ℤ), ↑(r / w))

def margin (w d r : ℕ) : Bool :=
  Nat.ble d (Nat.mod r w) && Nat.ble (Nat.add (Nat.mod r w) (Nat.add d 1)) w &&
  Nat.ble d (Nat.div r w)

def sign (i : ℕ) : ℤ := if i = 0 then 1 else -1

def vec (h : Bool) (i : ℕ) : Cell :=
  if h then (sign i, 0) else (0, sign i)

def hop (a p i : ℕ) := Nat.sub (Nat.add p a) (Nat.mul (Nat.mul 2 a) i)

def pitch (k : ℕ) (h : Bool) := if h then 1 else k

lemma bounds {w d r : ℕ} : margin w d r = true ↔
    d ≤ r % w ∧ r % w + d < w ∧ d ≤ r / w := by
  simp only [margin, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, and_assoc]
  rfl

set_option maxHeartbeats 800000 in
lemma walk {w k p i d : ℕ} (h : Bool) (hw : w ≤ k+1 ∧ k ≤ w+1)
    (hp : margin w (d+1) p = true) (hi : i ≤ 1) :
    let q := hop (pitch k h) p i
    cell w k q = cell w k p + vec h i ∧ margin w d q = true := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := bounds.mp hp
  have mul := Nat.mod_add_div p w
  have wp : 0 < w := by omega
  have low : w ≤ w * (p / w) := Nat.le_mul_of_pos_right _ (by omega)
  have aux (q j : ℕ) (a : w*j + d ≤ q) (b : q + d < w*j+w) (c : d ≤ j) :
      q/w = j ∧ margin w d q = true := by
    have eq : q / w = j :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
        (by rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]; omega)
    refine ⟨eq, bounds.mpr ?_⟩
    have m := Nat.mod_add_div q w
    rw [eq] at m ⊢
    omega
  cases h <;> interval_cases i <;>
    simp only [pitch, Bool.false_eq_true, ↓reduceIte, hop, Nat.mul_zero, Nat.mul_one,
      Nat.sub_zero, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  · obtain ⟨e,m⟩ := aux (p+k) (p/w+1) (by rw [Nat.mul_add,Nat.mul_one]; omega)
      (by rw [Nat.mul_add,Nat.mul_one]; omega) (by omega)
    exact ⟨Prod.ext (by simp [cell,vec,sign,e]; ring) (by simp [cell,vec,sign,e]),m⟩
  · have sub : w*(p/w-1) = w*(p/w)-w := by rw [Nat.mul_sub, Nat.mul_one]
    obtain ⟨e,m⟩ := aux (p+k-2*k) (p/w-1) (by rw [sub]; omega)
      (by rw [sub]; omega) (by omega)
    have E : (↑((p+k-2*k)/w) : ℤ) = ↑(p/w)-1 := by omega
    have P : (↑(p+k-2*k) : ℤ) = ↑p-↑k := by omega
    refine ⟨?_,m⟩
    simp only [cell, E, P, vec, Bool.false_eq_true, ↓reduceIte, sign, one_ne_zero,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  · obtain ⟨e,m⟩ := aux (p+1) (p/w) (by omega) (by omega) (by omega)
    exact ⟨Prod.ext (by simp [cell,vec,sign,e]; ring) (by simp [cell,vec,e]),m⟩
  · obtain ⟨e,m⟩ := aux (p+1-2) (p/w) (by omega) (by omega) (by omega)
    exact ⟨Prod.ext (by simp only [cell,vec,sign,e, Prod.fst_add, ↓reduceIte, one_ne_zero]; omega)
      (by simp only [cell,vec,e,Prod.snd_add,↓reduceIte,add_zero]),m⟩

def flip (b p : ℕ) := Nat.xor b (Nat.shiftLeft 1 p)
def readBit (b p : ℕ) := Nat.land (Nat.shiftRight b p) 1
def angle (h : Bool) (b p i : ℕ) :=
  Nat.xor (if h then i else Nat.xor i 1) (readBit b p)

def board (w k : ℕ) (o : Cell) (S : Finset Cell) (b : ℕ) :=
  (∀ z ∈ S, ∃ r, cell w k r - o = z) ∧
  ∀ r, cell w k r - o ∈ S ↔ b.testBit r = true

lemma update {w k b : ℕ} {o : Cell} {S : Finset Cell} (p : ℕ) (hb : board w k o S b) :
    board w k o (toggle S (cell w k p - o)) (flip b p) := by

  constructor
  · intro z hz
    by_cases he : cell w k p - o = z
    · exact ⟨p,he⟩
    rw [SoloBand.toggle_mem, if_neg he] at hz
    exact hb.1 _ hz
  intro r
  have eq : cell w k p - o = cell w k r - o ↔ p = r := by
    rw [sub_left_inj]
    refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
    simp only [cell, Prod.mk.injEq] at e
    rw [e.2] at e -- replace the row in the first equality
    omega
  simp only [SoloBand.toggle_mem, eq, hb.2 r, flip, Nat.xor_eq, Nat.shiftLeft_eq', Nat.testBit_xor,
    Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : p = r <;> simp [h]

lemma bit_value (b p : ℕ) : readBit b p = if b.testBit p then 1 else 0 := by
  have h := Nat.testBit_zero (b >>> p)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at h
  simp only [readBit, Nat.land_eq, Nat.shiftRight_eq', Nat.and_one_is_mod, h, decide_eq_true_eq]
  have := Nat.mod_lt (b >>> p) (by decide : 0 < 2)
  split <;> omega

lemma drive {w k p b i d : ℕ} {o : Cell} {S : Finset Cell} (h : Bool)
    (hw : w ≤ k+1 ∧ k ≤ w+1) (hb : board w k o S b)
    (hp : margin w (d+1) p = true) (hi : i ≤ 1) :
    let u := angle h b p i
    let x := hop (pitch k h) p u
    moveAnt S ⟨cell w k p - o, vec (!h) i⟩ = ⟨cell w k x - o, vec h u⟩ ∧
    margin w d x = true ∧ u ≤ 1 := by
  let u := angle h b p i
  have hu : u ≤ 1 := by
    unfold u angle
    rw [bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  obtain ⟨e,m⟩ := walk h hw hp hu
  refine ⟨?_,m,hu⟩
  have turn : (if cell w k p - o ∈ S then (-(vec (!h) i).2, (vec (!h) i).1)
      else ((vec (!h) i).2, -(vec (!h) i).1)) = vec h u := by
    simp only [hb.2 p, u, angle, bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  let a := if cell w k p - o ∈ S then (-(vec (!h) i).2, (vec (!h) i).1)
      else ((vec (!h) i).2, -(vec (!h) i).1)
  change (⟨cell w k p - o + a,a⟩ : Ant) = ⟨cell w k (hop (pitch k h) p u) - o,vec h u⟩
  rw [show a = vec h u from turn,e,sub_add_eq_add_sub]

def Rep (w k : ℕ) (o : Cell) (h : Bool) (s : Configuration) (b p q i j : ℕ) :=
  board w k o s.black b ∧
  s.first = ⟨cell w k p - o, vec (!h) i⟩ ∧ s.second = ⟨cell w k q - o, vec (!h) j⟩ ∧
  i ≤ 1 ∧ j ≤ 1

abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def once (k : ℕ) (h : Bool) (f : Test) : Test := fun b p q i j =>
  let u := angle h b p i
  let v := angle h b q j
  f (flip (flip b p) q) (hop (pitch k h) p u) (hop (pitch k h) q v) u v

lemma advance {w k p q b i j d : ℕ} {o : Cell} {s : Configuration} {h : Bool}
    (hw : w ≤ k+1 ∧ k ≤ w+1) (hs : Rep w k o h s b p q i j)
    (hp : margin w (d+1) p = true) (hq : margin w (d+1) q = true) :
    let u := angle h b p i
    let v := angle h b q j
    let x := hop (pitch k h) p u
    let y := hop (pitch k h) q v
    Rep w k o (!h) (step s) (flip (flip b p) q) x y u v ∧
    margin w d x = true ∧ margin w d y = true := by
  obtain ⟨hb,ha,hc,hi,hj⟩ := hs
  obtain ⟨ea,ma,ia⟩ := drive h hw hb hp hi
  obtain ⟨ec,mc,ic⟩ := drive h hw hb hq hj
  simp only [Rep,step,ha,hc,Bool.not_not]
  exact ⟨⟨update q (update p hb),ea,ec,ia,ic⟩,ma,mc⟩

def pairs (k n : ℕ) (f : Test) : Test :=
  Nat.rec (motive := fun _ => Test) f
    (fun _ g b p q i j =>
      let u := Nat.xor i (Nat.land (Nat.shiftRight b p) 1)
      let v := Nat.xor j (Nat.land (Nat.shiftRight b q) 1)
      let s := Nat.xor (Nat.xor b (Nat.shiftLeft 1 p)) (Nat.shiftLeft 1 q)
      let x := Nat.sub (Nat.add p 1) (Nat.mul 2 u)
      let y := Nat.sub (Nat.add q 1) (Nat.mul 2 v)
      let a := Nat.xor (Nat.xor u 1) (Nat.land (Nat.shiftRight s x) 1)
      let c := Nat.xor (Nat.xor v 1) (Nat.land (Nat.shiftRight s y) 1)
      let t := Nat.xor (Nat.xor s (Nat.shiftLeft 1 x)) (Nat.shiftLeft 1 y)
      g t (Nat.sub (Nat.add x k) (Nat.mul (Nat.mul 2 k) a))
        (Nat.sub (Nat.add y k) (Nat.mul (Nat.mul 2 k) c)) a c) n

lemma pairs_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (f : Test) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j)
    (hp : margin w (2*n) p = true) (hq : margin w (2*n) q = true)
    (ht : pairs k n f b p q i j = true) :
    ∃ B P Q I J, Rep w k o true (step^[2*n] s) B P Q I J ∧ f B P Q I J = true := by
  induction n generalizing s b p q i j with
  | zero => exact ⟨b,p,q,i,j,hs,ht⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hp hq ⊢
    obtain ⟨ha,pa,qa⟩ := advance hw hs hp hq
    obtain ⟨hb,pb,qb⟩ := advance hw ha pa qa
    rw [iterate_succ_apply,iterate_succ_apply]
    exact ih _ _ _ _ _ _ hb pb qb ht

/- A single margin check suffices for twelve moves. The remainder is
   checked separately so that an endpoint need not be padded in time. -/
def guardRun (w k n : ℕ) (f : Test) : Test := fun b p q i j =>
  margin w (2*n) p && margin w (2*n) q && pairs k n f b p q i j

def chunks (w k n : ℕ) (f : Test) : Test :=
  Nat.rec (motive := fun _ => Test) f (fun _ g => guardRun w k 6 g) n

lemma chunks_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (f : Test) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j) (ht : chunks w k n f b p q i j = true) :
    ∃ B P Q I J, Rep w k o true (step^[12*n] s) B P Q I J ∧ f B P Q I J = true := by
  induction n generalizing s b p q i j with
  | zero => exact ⟨b,p,q,i,j,hs,ht⟩
  | succ n ih =>
    change guardRun w k 6 (chunks w k n f) b p q i j = true at ht
    simp only [guardRun, Bool.and_eq_true] at ht
    obtain ⟨B,P,Q,I,J,hB,hf⟩ := pairs_ok hw 6 (chunks w k n f) s b p q i j hs
      ht.1.1 ht.1.2 ht.2
    rw [Nat.mul_succ,iterate_add_apply]
    exact ih _ B P Q I J hB hf

def exchange (s : Configuration) : Prop :=
  s.first = ⟨s.second.position - s.second.direction,-s.second.direction⟩

def finish (w k : ℕ) : Test := fun b p q i j =>
  margin w 1 p && margin w 1 q &&
    once k true (fun _ x y u v =>
      decide (cell w k x = cell w k y - vec true v ∧ vec true u = -vec true v)) b p q i j

def run (w k n : ℕ) : Test :=
  chunks w k (n/6) (guardRun w k (n%6) (finish w k))

lemma run_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j) (ht : run w k n b p q i j = true) :
    exchange (step^[2*n+1] s) := by
  obtain ⟨B,P,Q,I,J,hB,hf⟩ := chunks_ok hw (n/6) (guardRun w k (n%6) (finish w k))
    s b p q i j hs ht
  simp only [guardRun,Bool.and_eq_true] at hf
  obtain ⟨b',p',q',i',j',hs',he⟩ := pairs_ok hw (n%6) (finish w k) _ B P Q I J hB
    hf.1.1 hf.1.2 hf.2
  simp only [finish, Bool.and_eq_true] at he
  obtain ⟨⟨_,ha,hc,_,_⟩,_,_⟩ := advance (d := 0) hw hs' he.1.1 he.1.2
  have eq := he.2
  simp only [once,decide_eq_true_eq] at eq
  rw [iterate_succ_apply',show 2*n = 2*(n%6)+12*(n/6) by omega,iterate_add_apply]
  simp only [exchange,ha,hc,Bool.not_not,eq.1,eq.2,sub_right_comm _ o]

end OMA.Exchange404618

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R2.H1.R2.H2.lean
-- Credit: @longvvy. On the final 104 moves we certify both forward quadrants.
namespace Travelling

-- Rows have width w. A northward move adds v to the address.
-- Permitting a shear of one column keeps long diagonal paths compact.
structure Grid where
  v : ℕ
  w : ℕ
  h : ℕ
  X : ℤ
  Y : ℤ

def Grid.ok (g : Grid) := 1 ≤ g.v ∧ g.v ≤ g.w+1 ∧ g.w ≤ g.v+1 ∧ 10 ≤ g.w ∧ 10 ≤ g.h

def Grid.row (g : Grid) (z : Cell) := g.Y + z.2
def Grid.col (g : Grid) (z : Cell) := g.X + z.1 + ((g.v:ℤ)-g.w)*z.2
def Grid.addr (g : Grid) (z : Cell) := g.X + g.w*g.Y + z.1 + g.v*z.2
def Grid.idx (g : Grid) (z : Cell) := (g.addr z).toNat
def Grid.fits (g : Grid) (z : Cell) (m : ℤ) :=
  m ≤ g.row z ∧ g.row z + m < g.h ∧ m ≤ g.col z ∧ g.col z + m < g.w

def Grid.holds (g : Grid) (S : Finset Cell) (b : ℕ) :=
  (∀ z ∈ S, g.fits z 4) ∧
  ∀ z, g.fits z 0 → (z ∈ S ↔ b.testBit (g.idx z) = true)

def low (k : ℕ) := (1 <<< k) - 1

lemma low_bit (k i : ℕ) : (low k).testBit i = decide (i < k) := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

def rows (w d h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => d ||| (t <<< w)) h

lemma rows_bit (w d h j i : ℕ) (hd : ∀ a ≥ w, d.testBit a = false)
    (hj : j < h) (hi : i < w) :
    (rows w d h).testBit (w*j+i) = d.testBit i := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    change (d ||| (rows w d h <<< w)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [Nat.not_le.mpr hi]
    | succ j =>
      rw [Nat.mul_succ, hd _ (by omega), decide_eq_true (by omega : w*j+w+i ≥ w),
        show w*j+w+i-w = w*j+i by omega, ih j (by omega)]
      simp

def Grid.safe (g : Grid) :=
  rows g.w ((low (g.w-8)) <<< 4) (g.h-8) <<< (g.w*4)

variable {g : Grid}

lemma split_addr (g : Grid) (z : Cell) : g.addr z = g.w*g.row z + g.col z := by
  unfold Grid.addr Grid.row Grid.col
  ring

lemma index_eq {z : Cell} (hz : g.fits z 0) :
    g.idx z = g.w*(g.row z).toNat + (g.col z).toNat ∧ (g.idx z:ℤ) = g.addr z := by
  have e : ((g.w*(g.row z).toNat + (g.col z).toNat : ℕ) : ℤ) = g.addr z := by
    rw [split_addr, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hz.1,
      Int.toNat_of_nonneg hz.2.2.1]
  unfold Grid.idx
  omega

lemma unique_idx {p q : Cell} (hp : g.fits p 0) (hq : g.fits q 0)
    (h : g.idx p = g.idx q) : p = q := by
  have he := (index_eq hp).1.symm.trans (h.trans (index_eq hq).1)
  have hw := hp.2.2.1
  have cp : (g.col p).toNat < g.w := by have := hp.2.2.2; omega
  have cq : (g.col q).toNat < g.w := by have := hq.2.2.2; omega
  have er := congrArg (fun n => n / g.w) he
  simp only [Nat.add_comm (g.w * _), Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
    Nat.div_eq_of_lt cp, Nat.div_eq_of_lt cq] at er
  have ep := (index_eq hp).2
  have eq := (index_eq hq).2
  have rp := hp.1
  have rq := hq.1
  unfold Grid.row at er rp rq
  have ey : p.2 = q.2 := by omega
  unfold Grid.addr at ep eq
  rw [ey] at ep
  exact Prod.ext (by omega) ey

lemma relax {z : Cell} (h : g.fits z 4) : g.fits z 0 := by
  unfold Grid.fits at *
  omega

lemma safe_sound (hg : g.ok) {z : Cell} (hz : g.fits z 0)
    (h : g.safe.testBit (g.idx z) = true) : g.fits z 4 := by
  have hw := hg.2.2.2.1
  have hh := hg.2.2.2.2
  rw [Grid.safe, (index_eq hz).1, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  let i := (g.col z).toNat
  let j := (g.row z).toNat
  have hi : i < g.w := by unfold i; have := hz.2.2.2; omega
  have hj : 4 ≤ j := by
    by_contra! H
    have := Nat.mul_le_mul_left g.w (show j+1 ≤ 4 by omega)
    rw [Nat.mul_succ] at this
    change g.w*4 ≤ g.w*j+i ∧ _ at h
    omega
  have hd : ∀ a ≥ g.w, (low (g.w-8) <<< 4).testBit a = false := by
    intro a ha
    rw [Nat.testBit_shiftLeft, low_bit, decide_eq_false (by omega : ¬ a-4 < g.w-8)]
    simp
  have r := h.2
  change (rows _ _ _).testBit (g.w*j+i-g.w*4) = true at r
  rw [show g.w*j+i-g.w*4 = g.w*(j-4)+i by
    rw [Nat.mul_sub]; have := Nat.mul_le_mul_left g.w hj; omega] at r
  have jt : j-4 < g.h-8 := by
    by_contra! hn
    have aux : ∀ n k, n ≤ k → (rows g.w (low (g.w-8) <<< 4) n).testBit (g.w*k+i) = false := by
      intro n
      induction n with
      | zero => intro k _; exact Nat.zero_testBit _
      | succ n ih =>
        rintro (_|k) hk
        · omega
        change (_ ||| (rows _ _ n <<< g.w)).testBit _ = false
        rw [Nat.testBit_or, Nat.mul_succ, hd _ (by omega), Nat.testBit_shiftLeft,
          show g.w*k+g.w+i-g.w = g.w*k+i by omega, ih _ (by omega)]
        simp
    rw [aux _ _ hn] at r
    contradiction
  rw [rows_bit _ _ _ _ _ hd jt hi, Nat.testBit_shiftLeft, low_bit] at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  unfold i j at *
  unfold Grid.fits at *
  omega

lemma inside_move (hg : g.ok) {p d : Cell} (hp : g.fits p 4)
    (hx : d.1.natAbs ≤ 2) (hy : d.2.natAbs ≤ 2) : g.fits (p+d) 0 := by
  have dxy : ((g.v:ℤ)-g.w)*d.2 = 0 ∨ ((g.v:ℤ)-g.w)*d.2 = d.2 ∨
      ((g.v:ℤ)-g.w)*d.2 = -d.2 := by
    unfold Grid.ok at hg
    rcases (show (g.v:ℤ)-g.w = 0 ∨ (g.v:ℤ)-g.w = 1 ∨ (g.v:ℤ)-g.w = -1 by omega)
      with e | e | e <;> simp [e]
  simp only [Grid.fits, Grid.row, Grid.col, Prod.fst_add, Prod.snd_add, mul_add] at hp ⊢
  omega

lemma toggle_sound {S : Finset Cell} {b : ℕ} (hb : g.holds S b)
    {p : Cell} (hp : g.fits p 4) :
    g.holds (toggle S p) (b ^^^ (1 <<< g.idx p)) := by
  constructor
  · intro z hz
    rw [SoloBand.toggle_mem] at hz
    split at hz
    · subst z; exact hp
    · exact hb.1 z hz
  · intro z hz
    rw [SoloBand.toggle_mem, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : p = z
    · subst z; simp [hb.2 p (relax hp)]
    · have hn : g.idx p ≠ g.idx z := fun e => h (unique_idx (relax hp) hz e)
      simp [h, hn, hb.2 z hz]

end Travelling

namespace Travelling

abbrev Cont := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def face (c u : ℕ) : Cell :=
  if c = 0 then (0, if u = 0 then 1 else -1)
  else (if u = 0 then 1 else -1, 0)

def pose (g : Grid) (a : Ant) (c x u : ℕ) :=
  g.fits a.position 0 ∧ g.idx a.position = x ∧ a.direction = face c u ∧ u ≤ 1

def state (g : Grid) (s : Configuration) (c b x y u v : ℕ) :=
  g.holds s.black b ∧ pose g s.first c x u ∧ pose g s.second c y v

def sign (b i u c : ℕ) := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b i))
def shift (x t u : ℕ) := Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) u)
def stride (g : Grid) (c : ℕ) := if c = 0 then 1 else g.v

lemma bit_val (b i : ℕ) : 1 &&& (b >>> i) = if b.testBit i then 1 else 0 := by
  have h : (b >>> i).testBit 0 = b.testBit i := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.one_and_eq_mod_two, ← h, Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

lemma legal_eq (a e x y : ℕ) :
    Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 = true ↔
      a.testBit x = true ∧ e.testBit y = true := by
  rw [Nat.beq_eq]
  change (1 &&& (a >>> x) &&& (e >>> y)) = 1 ↔ _
  rw [bit_val]
  cases a.testBit x <;> simp only [Bool.false_eq_true, if_false, if_true,
    Nat.zero_and, bit_val] <;> cases e.testBit y <;> decide

variable {g : Grid} {s : Configuration} {S : Finset Cell} {c b x y u v : ℕ}

lemma advance (hg : g.ok) (hc : c ≤ 1) (hb : g.holds S b)
    {a : Ant} (ha : pose g a c x u) (hs : g.safe.testBit x = true)
    (i t : ℕ) (he : t.testBit i = b.testBit x) :
    pose g (moveAnt S a) (1-c) (shift x (stride g c) (sign t i u c)) (sign t i u c) := by
  obtain ⟨ha,rfl,hd,hu⟩ := ha
  have hp := safe_sound hg ha hs
  have e := hb.2 _ ha
  let d := sign t i u c
  have rot : moveAnt S a = ⟨a.position + face (1-c) d, face (1-c) d⟩ ∧ d ≤ 1 := by
    have ed : d = (u ^^^ c ^^^ (if b.testBit (g.idx a.position) then 1 else 0)) := by
      change u ^^^ c ^^^ (1 &&& (t >>> i)) = _
      rw [bit_val, he]
    rw [ed]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      cases he' : b.testBit (g.idx a.position) <;>
      simp [moveAnt, hd, e, he', face, Prod.ext_iff]
  rw [rot.1]
  have hmove : g.fits (a.position + face (1-c) d) 0 := by
    apply inside_move hg hp <;> unfold face <;> split_ifs <;> decide
  refine ⟨hmove, ?_, rfl, rot.2⟩
  change g.idx (a.position + face (1-c) d) = shift _ _ d
  have h₁ := (index_eq hmove).2
  have h₂ := (index_eq ha).2
  have hd' := rot.2
  change _ = (_ + stride g c - (stride g c + stride g c)*d)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
    rcases (show d = 0 ∨ d = 1 by omega) with h|h <;>
    simp [h, stride, face, Grid.addr, mul_add] at h₁ h₂ ⊢ <;> omega

lemma actual (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v)
    (hx : g.safe.testBit x = true) (hy : g.safe.testBit y = true)
    (t i j : ℕ) (hi : t.testBit i = b.testBit x) (hj : t.testBit j = b.testBit y) :
    let m := sign t i u c
    let n := sign t j v c
    state g (step s) (1-c) (b ^^^ ((1 <<< x) ^^^ (1 <<< y)))
      (shift x (stride g c) m) (shift y (stride g c) n) m n := by
  refine ⟨?_, advance hg hc h.1 h.2.1 hx i t hi, advance hg hc h.1 h.2.2 hy j t hj⟩
  rw [← Nat.xor_assoc, ← h.2.1.2.1, ← h.2.2.2.1]
  rw [← h.2.1.2.1] at hx
  rw [← h.2.2.2.1] at hy
  exact toggle_sound (toggle_sound h.1 (safe_sound hg h.2.1.1 hx)) (safe_sound hg h.2.2.1 hy)

def act (a e t c : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let m := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b x))
  let n := Nat.xor (Nat.xor v c) (Nat.land 1 (Nat.shiftRight b y))
  Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 &&
    f (Nat.xor b (Nat.xor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)))
      (Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) m))
      (Nat.sub (Nat.add y t) (Nat.mul (Nat.add t t) n)) m n

lemma act_sound (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v) {f : Cont}
    (ok : act g.safe g.safe (stride g c) c f b x y u v = true) :
    ∃ B X Y U V, state g (step s) (1-c) B X Y U V ∧ f B X Y U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  exact ⟨_,_,_,_,_,actual hg hc h ok.1.1 ok.1.2 b x y rfl rfl,ok.2⟩

end Travelling
namespace Travelling

abbrev front (d p z : Cell) :=
  d.1*p.1 ≤ d.1*z.1 ∧ d.2*p.2 ≤ d.2*z.2

def agrees (s t : Configuration) (d p : Cell) :=
  (∀ z ∈ s.black, front d p z → z+d ∈ t.black) ∧
  (∀ z ∈ t.black, front d p (z-d) → z-d ∈ s.black)

abbrev speed (d : Cell) := d.1.natAbs = 2 ∧ d.2.natAbs = 2

-- Align both boards with a common margin to avoid negative shifts.
-- The horizontal part of the cut depends on the row in a sheared grid.
def diff (g : Grid) (b t : ℕ) (d : Cell) :=
  (b <<< (2*g.v+2)) ^^^
    (t <<< ((2*g.v+2:ℤ) - (d.1 + g.v*d.2)).toNat)

def line (g : Grid) (D : ℕ) (d p : Cell) (j : ℕ) : Bool :=
  let y := (j:ℤ)-g.Y
  let k := g.X + p.1 + ((g.v:ℤ)-g.w)*y
  let b := (D >>> (2*g.v+2+g.w*j)) &&& low g.w
  if d.2*p.2 ≤ d.2*y then
    if 0 < d.1 then decide (b >>> k.toNat = 0)
    else decide (b &&& low (k+1).toNat = 0)
  else true

def every (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun j k => f j && k) n

lemma every_spec {n : ℕ} {f : ℕ → Bool} (h : every n f = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every n f) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact h.1
    · exact ih h.2 j lt

def compareAt (g : Grid) (b t : ℕ) (d p : Cell) :=
  every g.h (line g (diff g b t d) d p)

variable {g : Grid} {s t : Configuration} {b f : ℕ} {d p z : Cell}

lemma row_clear {B : ℕ} {k : ℤ} {i : ℕ} (hd : speed d) (hf : d.1*k ≤ d.1*(i:ℤ))
    (h : (if 0 < d.1 then decide (B >>> k.toNat = 0)
        else decide (B &&& low (k+1).toNat = 0)) = true) : B.testBit i = false := by
  have dx : d.1 = 2 ∨ d.1 = -2 := by have := hd.1; omega
  split at h
  · have hh : k.toNat ≤ i := by rcases dx with e|e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit (i-k.toNat)) (of_decide_eq_true h)
    rwa [Nat.testBit_shiftRight, Nat.add_sub_of_le hh, Nat.zero_testBit] at a
  · have hh : i < (k+1).toNat := by rcases dx with e|e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit i) (of_decide_eq_true h)
    rwa [Nat.testBit_and,low_bit,decide_eq_true hh,Bool.and_true,Nat.zero_testBit] at a

lemma same_bit (hd : speed d) (ok : compareAt g b f d p = true)
    (hz : g.fits z 0) (hz' : g.fits (z+d) 0) (hf : front d p z) :
    b.testBit (g.idx z) = f.testBit (g.idx (z+d)) := by
  have hi : (g.col z).toNat < g.w := by have := hz.2.2.2; have := hz.2.2.1; omega
  have hj : (g.row z).toNat < g.h := by have := hz.1; have := hz.2.1; omega
  have hl := every_spec ok _ hj
  dsimp only [line] at hl
  rw [show ((g.row z).toNat:ℤ)-g.Y = z.2 by
        rw [Int.toNat_of_nonneg hz.1,Grid.row]; omega, if_pos hf.2] at hl
  have hc : d.1*(g.X+p.1+((g.v:ℤ)-g.w)*z.2) ≤ d.1*((g.col z).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hz.2.2.1,Grid.col]
    linarith only [hf.1]
  have h := row_clear hd hc hl
  rw [Nat.testBit_and,low_bit,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight,
    Nat.add_assoc (2*g.v+2),← (index_eq hz).1,diff,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft] at h
  have delta : (g.idx (z+d):ℤ) = g.idx z + (d.1 + g.v*d.2) := by
    rw [(index_eq hz').2,(index_eq hz).2]
    simp only [Grid.addr,Prod.fst_add,Prod.snd_add]
    ring
  have dx := hd.1
  have dy := hd.2
  have hp : d.1 + g.v*d.2 ≤ (2*g.v+2:ℤ) := by
    rcases (show d.2 = 2 ∨ d.2 = -2 by omega) with e|e <;> rw [e] <;> omega
  let a := ((2*g.v+2:ℤ)-(d.1+g.v*d.2)).toNat
  have eq : 2*g.v+2+g.idx z = a + g.idx (z+d) := by unfold a; omega
  rw [decide_eq_true (by omega : 2*g.v+2+g.idx z ≥ 2*g.v+2), Bool.true_and,
    Nat.add_sub_cancel_left,eq,decide_eq_true (by omega : a+g.idx (z+d) ≥ a),
    Bool.true_and,Nat.add_sub_cancel_left] at h
  cases e : b.testBit (g.idx z) <;> cases e' : f.testBit (g.idx (z+d)) <;> simp [e,e'] at h <;> rfl

lemma agree_sound (hg : g.ok) (hs : g.holds s.black b) (ht : g.holds t.black f)
    (hd : speed d) (h : compareAt g b f d p = true) : agrees s t d p := by
  constructor
  · intro z hz hf
    have a := relax (hs.1 z hz)
    have e := inside_move hg (hs.1 z hz) hd.1.le hd.2.le
    exact (ht.2 _ e).2 ((same_bit hd h a e hf).symm.trans ((hs.2 z a).1 hz))
  · intro z hz hf
    have e := ht.1 z hz
    have a : g.fits (z-d) 0 := by
      rw [sub_eq_add_neg]
      apply inside_move hg e <;> simp [hd.1,hd.2]
    have u : g.fits (z-d+d) 0 := by simpa using relax e
    apply (hs.2 _ a).2
    rw [same_bit hd h a u hf, sub_add_cancel]
    exact (ht.2 _ (relax e)).1 hz

end Travelling

namespace Travelling

def decode (g : Grid) (i : ℕ) : Cell :=
  let y := (i / g.w : ℕ) - (g.Y:ℤ)
  ((i % g.w : ℕ) - g.X - ((g.v:ℤ)-g.w)*y,y)

def ant (g : Grid) (c i u : ℕ) : Ant := ⟨decode g i,face c u⟩

variable {g : Grid} {s : Configuration} {c b x y u v : ℕ}

lemma pose_eq {a : Ant} (h : pose g a c x u) : ant g c x u = a := by
  obtain ⟨ha,rfl,hd,_⟩ := h
  have hi : (g.col a.position).toNat < g.w := by
    have := ha.2.2.1; have := ha.2.2.2; omega
  have q := (index_eq ha).1
  rw [Nat.add_comm] at q
  have z : decode g (g.idx a.position) = a.position := by
    dsimp only [decode]
    rw [q,Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
      Nat.div_eq_of_lt hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,zero_add,
      Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg ha.2.2.1,Grid.col,Grid.row]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [ant,z,← hd]

structure Cut where
  a : Cell
  b : Cell
  p : Cell
  q : Cell

abbrev Cut.ok (d : Cut) :=
  d.p.1.natAbs ≤ 1215 ∧ d.p.2.natAbs ≤ 1215 ∧ d.q.1.natAbs ≤ 1215 ∧ d.q.2.natAbs ≤ 1215 ∧
  speed d.a ∧ speed d.b ∧
  (d.a = d.b ∨ (d.a.1 = -d.b.1 ∧ d.a.1*d.q.1 < d.a.1*d.p.1) ∨
    (d.a.2 = -d.b.2 ∧ d.a.2*d.q.2 < d.a.2*d.p.2))

abbrev EndTest := ℕ → Cont

def follow (g : Grid) (d : Cut) (f : EndTest) (n : ℕ) : EndTest :=
  Nat.rec (motive := fun _ => EndTest) f (fun _ k c b x y u v =>
    decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
    act g.safe g.safe (stride g c) c (k (1-c)) b x y u v) n

def stays (d : Cut) (s : Configuration) (n : ℕ) :=
  ∀ i : ℕ, i < n → front d.a d.p (step^[i] s).first.position ∧
    front d.b d.q (step^[i] s).second.position

lemma follow_sound (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v)
    (d : Cut) (f : EndTest) (n : ℕ) (ok : follow g d f n c b x y u v = true) :
    stays d s n ∧ ∃ C B X Y U V, state g (step^[n] s) C B X Y U V ∧ f C B X Y U V = true := by
  induction n generalizing s c b x y u v with
  | zero => exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,_,_,_,_,_,_,h,ok⟩
  | succ n ih =>
    change (decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
      act g.safe g.safe (stride g c) c (follow g d f n (1-c)) b x y u v) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,_,_,_,h₁,h₂⟩ := act_sound hg hc h ok.2
    obtain ⟨hs,he⟩ := ih (by omega : 1-c ≤ 1) h₁ h₂
    rw [iterate_succ_apply]
    refine ⟨?_,he⟩
    intro i hi
    cases i with
    | zero =>
      change front _ _ s.first.position ∧ front _ _ s.second.position
      rw [← pose_eq h.2.1, ← pose_eq h.2.2]
      exact ok.1
    | succ i => rw [iterate_succ_apply]; exact hs i (by omega)

def moved (a : Ant) (d : Cell) : Ant := ⟨a.position+d,a.direction⟩

def close (g : Grid) (d : Cut) : EndTest := fun c b x y u v =>
  follow g d (fun C B X Y U V =>
    decide (ant g C X U = moved (ant g c x u) d.a ∧
      ant g C Y V = moved (ant g c y v) d.b) &&
    compareAt g b B d.a d.p && compareAt g b B d.b d.q) 104 c b x y u v

def success (s : Configuration) (d : Cut) :=
  let t := step^[104] s
  stays d s 104 ∧ t.first = moved s.first d.a ∧ t.second = moved s.second d.b ∧
  agrees s t d.a d.p ∧ agrees s t d.b d.q

lemma close_sound (hg : g.ok) (h : state g s c b x y u v)
    (hc : c ≤ 1) (d : Cut) (hd : d.ok) (ok : close g d c b x y u v = true) :
    success s d := by
  unfold close at ok
  obtain ⟨hs,_,_,_,_,_,_,ht,e⟩ := follow_sound hg hc h d _ 104 ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, pose_eq ht.2.1, pose_eq ht.2.2,
    pose_eq h.2.1, pose_eq h.2.2] at e
  exact ⟨hs,e.1.1.1,e.1.1.2,agree_sound hg h.1 ht.1 hd.2.2.2.2.1 e.1.2,
    agree_sound hg h.1 ht.1 hd.2.2.2.2.2.1 e.2⟩

def point (i : ℕ) : Cell := ((2*(i/45)+1:ℕ), (2*(i%45):ℕ) - (44:ℤ))
def solved (z : Cell) :=
  ∃ N : ℕ, N ≤ 72904 ∧ ∃ d : Cut, d.ok ∧ success (step^[N] (initial (0,0) z)) d
-- The translation proof from mo-404618.R2.H1.R2, applied to twice the period.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.H1.R2.lean#L1561-L1708 (via LTS Wiki)
-- Credit: @kumagi
lemma shifted_move (s t : Finset Cell) (u v : Ant) (d : Cell)
    (e : v = ⟨u.position + d, u.direction⟩)
    (h : u.position + d ∈ t ↔ u.position ∈ s) :
    moveAnt t v = ⟨(moveAnt s u).position + d, (moveAnt s u).direction⟩ := by
  subst v
  rcases u with ⟨p,⟨x,y⟩⟩
  change p + d ∈ t ↔ p ∈ s at h
  by_cases k : p ∈ s <;> simp [moveAnt, h, k, Prod.ext_iff] <;> constructor <;> ring

lemma shifted_toggles (s t : Finset Cell) (x y z a b : Cell)
    (h : z + a ∈ t ↔ z ∈ s)
    (hy : y + b = z + a ↔ y = z) :
    z + a ∈ toggle (toggle t (x+a)) (y+b) ↔ z ∈ toggle (toggle s x) y := by
  simp only [SoloBand.toggle_mem, hy, add_left_inj, h]

/-- Propagate the two local board comparisons simultaneously. Positions outside
the forward regions are unconstrained, including all debris behind the ants. -/
lemma repeat_block (s : Configuration) (L : ℕ) (a b : Cell) (U V : Cell → Prop)
    (ua : ∀ z, U z → U (z+a)) (vb : ∀ z, V z → V (z+b))
    (sep : a = b ∨ ∀ z, U z → V z → False)
    (path : ∀ i < L, U (step^[i] s).first.position ∧ V (step^[i] s).second.position)
    (fa : (step^[L] s).first = ⟨s.first.position + a, s.first.direction⟩)
    (fb : (step^[L] s).second = ⟨s.second.position + b, s.second.direction⟩)
    (ca : ∀ z, U z → (z+a ∈ (step^[L] s).black ↔ z ∈ s.black))
    (cb : ∀ z, V z → (z+b ∈ (step^[L] s).black ↔ z ∈ s.black)) (m : ℕ) :
    (step^[L*m] s).first.position = s.first.position + m • a := by
  let matchAt := fun (n : ℕ) (r t : Configuration) =>
    t.first = ⟨r.first.position + n • a, r.first.direction⟩ ∧
    t.second = ⟨r.second.position + n • b, r.second.direction⟩ ∧
    (∀ z, U z → (z+n • a ∈ t.black ↔ z ∈ r.black)) ∧
    (∀ z, V z → (z+n • b ∈ t.black ↔ z ∈ r.black))
  have advance (W : Cell → Prop) (d : Cell) (cl : ∀ z, W z → W (z+d))
      (z : Cell) (h : W z) (n : ℕ) : W (z+n • d) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact cl _ ih
  have pair (n : ℕ) (x y : Cell) (hx : U x) (hy : V y) :
      x+n • a = y+n • b ↔ x = y := by
    rcases sep with eq | disj
    · rw [eq, add_left_inj]
    constructor
    · intro e
      exact (disj _ (advance U a ua x hx n) (e.symm ▸ advance V b vb y hy n)).elim
    · rintro rfl
      exact (disj x hx hy).elim
  have sameStep (n : ℕ) (r t : Configuration) (h : matchAt n r t)
      (x : U r.first.position) (y : V r.second.position) :
      matchAt n (step r) (step t) := by
    obtain ⟨f,g,c,d⟩ := h
    refine ⟨shifted_move _ _ _ _ _ f (c _ x), shifted_move _ _ _ _ _ g (d _ y), ?_, ?_⟩
    · intro z hz
      simp only [step,f,g]
      apply shifted_toggles _ _ _ _ _ _ _ (c z hz)
      rw [eq_comm, pair _ _ _ hz y, eq_comm]
    · intro z hz
      simp only [step,f,g,SoloBand.toggle_mem, add_left_inj,
        pair n _ _ x hz, d z hz]
  have all (n : ℕ) : matchAt n s (step^[L*n] s) := by
    induction n with
    | zero => simp [matchAt]
    | succ n ih =>
      have block (i : ℕ) (hi : i ≤ L) :
          matchAt n (step^[i] s) (step^[i] (step^[L*n] s)) := by
        induction i with
        | zero => exact ih
        | succ i ih' =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step i]
          exact sameStep _ _ _ (ih' (by omega)) (path i hi).1 (path i hi).2
      obtain ⟨f,g,c,d⟩ := block L le_rfl
      rw [Nat.mul_succ, Nat.add_comm (L*n) L, Function.iterate_add_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [f,fa,succ_nsmul, add_comm (n • a), ← add_assoc]
      · rw [g,fb,succ_nsmul, add_comm (n • b), ← add_assoc]
      · intro z hz
        rw [succ_nsmul, add_comm (n • a), ← add_assoc, c _ (ua _ hz), ca _ hz]
      · intro z hz
        rw [succ_nsmul, add_comm (n • b), ← add_assoc, d _ (vb _ hz), cb _ hz]
  exact congrArg Ant.position (all m).1

lemma board_agrees (s t : Finset Cell) (d : Cell) (U : Cell → Prop)
    (hc : (∀ z ∈ s, U z → z+d ∈ t) ∧ (∀ z ∈ t, U (z-d) → z-d ∈ s)) :
    ∀ z, U z → (z+d ∈ t ↔ z ∈ s) := by
  intro z hz
  constructor
  · intro hit
    have back := hc.2 (z+d) hit
    rw [add_sub_cancel_right] at back
    exact back hz
  · exact fun h => hc.1 z h hz

lemma drift_ne (x a : Cell) (m : ℕ) (hm : 0 < m) (ha : a.1.natAbs = 2) :
    x ≠ x + m • a := by
  intro shift
  have dx := congrArg Prod.fst shift
  change x.1 = x.1 + m • a.1 at dx
  rw [nsmul_eq_mul] at dx
  have hn : (m : ℤ) * a.1 = 0 := by omega
  rcases mul_eq_zero.mp hn with e | e <;> omega

/-- After a return, the labelled positions repeat after at most twice as many steps.
A certified translation of a forward quadrant contradicts this periodicity. -/
lemma good_of_solved (x y : ℤ) (u : solved (x,y)) : AntBridge.Good x y := by
  intro T least
  obtain ⟨N,_,⟨a,b,p,q⟩,⟨_,_,_,_,⟨xa,_⟩,_,sep⟩,path,fa,fb,ca,cb⟩ := u
  dsimp only at xa sep
  let s := step^[N] (initial (0,0) (x,y))
  have cl (d c z : Cell) (hz : front d c z) : front d c (z+d) := by
    simp only [front, Prod.fst_add, Prod.snd_add] at *
    constructor
    · nlinarith [sq_nonneg d.1,hz.1]
    · nlinarith [sq_nonneg d.2,hz.2]
  have dis : a = b ∨ ∀ z, front a p z → front b q z → False := by
    rcases sep with eq | ⟨u,v⟩ | ⟨u,v⟩
    · exact Or.inl eq
    · right
      intro z hz hw
      rw [u] at v
      have h1 := hz.1
      rw [u] at h1
      linarith [hw.1]
    · right
      intro z hz hw
      rw [u] at v
      have h2 := hz.2
      rw [u] at h2
      linarith [hw.2]
  have shift := repeat_block s 104 a b (front a p) (front b q) (cl a p) (cl b q)
    dis path fa fb (board_agrees s.black (step^[104] s).black a (front a p) ca)
    (board_agrees s.black (step^[104] s).black b (front b q) cb) (T + T)
  have ret := OMA.R_mo_404618_R3.twice least.1.2
  have rep : step^[104*(T+T)] s = s := by
    unfold s
    rw [← Function.iterate_add_apply, Nat.mul_comm]
    exact OMA.R_mo_404618_R3.periodic_extension ret 104 N
  rw [rep] at shift
  exact (drift_ne _ a (T+T) (Nat.add_pos_left least.1.1 _) xa shift).elim

end Travelling

namespace Lower
open OMA.Exchange404618
open Travelling (Grid Cut point)
open OMA.R_mo_404618_R3 (meet_mod)

/- Use one rectangular bit tape for both kinds of certificate. Its first
   coordinate can be sheared by ±1 to follow a long nearly diagonal run.
   We record that every black point has an address, including when close
   to the edge, before comparing a pair of entire forward regions. -/
def box (w k h : ℕ) (o : Cell) : Grid :=
  ⟨k, w, h, o.1 + ((k:ℤ)-w) * o.2, o.2⟩

variable {w k h b p q i j : ℕ} {o : Cell} {s : Configuration}

set_option maxHeartbeats 3000000 in
lemma layout (w k h : ℕ) (o : Cell) (r : ℕ) :
    let g := box w k h o
    let z := cell w k r - o
    g.idx z = r ∧ g.row z = (r/w : ℕ) ∧ g.col z = (r%w : ℕ) := by
  simp only [Grid.idx, Grid.row, Grid.col, Grid.addr, box, cell, Prod.fst_sub, Prod.snd_sub]
  refine ⟨?_, by ring, ?_⟩
  · apply Eq.trans (b := Int.toNat (r : ℤ)) _ (Int.toNat_natCast _)
    congr 1
    ring
  · have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div r w)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    linarith

set_option maxHeartbeats 3000000 in
lemma fits (r : ℕ) (hw : 0 < w) (hr : r < h*w) :
    (box w k h o).fits (cell w k r - o) 0 := by
  obtain ⟨_,a,c⟩ := layout w k h o r
  have ht := (Nat.div_lt_iff_lt_mul hw).mpr hr
  have hx := Nat.mod_lt r hw
  rw [Grid.fits, a, c]
  simp only [box, add_zero]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ht,Int.natCast_nonneg _,Int.ofNat_lt.mpr hx⟩

set_option maxHeartbeats 3000000 in
lemma convertBoard (hg : (box w k h o).ok) (hb : board w k o s.black b)
    (hm : b &&& (box w k h o).safe = b) (ht : b >>> (h*w) = 0) :
    (box w k h o).holds s.black b := by
  let g := box w k h o
  have hw : 0 < w := lt_of_lt_of_le (by decide : 0 < 10) hg.2.2.2.1
  constructor
  · intro z hz
    obtain ⟨r,rfl⟩ := hb.1 z hz
    have bit := (hb.2 r).mp hz
    have hr : r < h*w := by
      by_contra! he
      have t := congrArg (fun n : ℕ => n.testBit (r-h*w)) ht
      simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le he, bit, Nat.zero_testBit] at t
      contradiction
    apply Travelling.safe_sound hg (fits r hw hr)
    rw [(layout w k h o r).1]
    have t := congrArg (fun n : ℕ => n.testBit r) hm
    simpa only [Nat.testBit_and, bit, Bool.true_and] using t
  · intro z hz
    let r := g.idx z
    have hr : r < h*w := by
      obtain ⟨e,_⟩ := Travelling.index_eq hz
      have hc : (g.col z).toNat < w := by
        have hh : g.col z + 0 < (w:ℤ) := hz.2.2.2
        omega
      have ha : (g.row z).toNat < h := by
        have dh : 10 ≤ h := hg.2.2.2.2
        have hh : g.row z + 0 < (h:ℤ) := hz.2.1
        omega
      change g.idx z < h*w
      rw [e]
      have hl := Nat.mul_le_mul_left w ha
      rw [Nat.mul_succ] at hl
      change w * (g.row z).toNat + (g.col z).toNat < h * w
      rw [Nat.mul_comm h]
      omega
    have he : cell w k r - o = z :=
      Travelling.unique_idx (fits r hw hr) hz (layout w k h o r).1
    exact (show z ∈ s.black ↔ b.testBit r = true from he ▸ hb.2 r)

set_option maxHeartbeats 3000000 in
lemma convertState (hg : (box w k h o).ok) (hs : Rep w k o true s b p q i j)
    (hm : b &&& (box w k h o).safe = b) (ht : b >>> (h*w) = 0)
    (hp : p < h*w) (hq : q < h*w) :
    Travelling.state (box w k h o) s 0 b p q i j := by
  have hw : 0 < w := lt_of_lt_of_le (by decide : 0 < 10) hg.2.2.2.1
  obtain ⟨hb,ha,hc,hi,hj⟩ := hs
  refine ⟨convertBoard hg hb hm ht, ?_, ?_⟩
  · rw [ha]
    exact ⟨fits p hw hp, (layout w k h o p).1, rfl, hi⟩
  · rw [hc]
    exact ⟨fits q hw hq, (layout w k h o q).1, rfl, hj⟩

set_option maxHeartbeats 3000000 in
lemma start (z : Cell) (e : cell w k q - cell w k p = z) :
    Rep w k (cell w k p) true (initial (0,0) z) 0 p q 0 0 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · simp [board, initial]
  · simp only [sub_self]
    rfl
  · rw [e]
    rfl

def Covered (a : ℕ) :=
  ∀ z : ℕ, a.testBit z = true → AntBridge.Good (point z).1 (point z).2

set_option maxHeartbeats 3000000 in
lemma leaf (z : ℕ) (hs : AntBridge.Good (point z).1 (point z).2) : Covered (1 <<< z) := by
  intro i hi
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  subst i
  exact hs

lemma join {a b : ℕ} (ha : Covered a) (hb : Covered b) : Covered (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

def headOn (z w k p q n : ℕ) :=
  decide (w ≤ k+1 ∧ k ≤ w+1 ∧ cell w k q - cell w k p = point z) &&
    run w k n 0 p q 0 0

set_option maxHeartbeats 3000000 in
theorem hit (z w k p q n : ℕ) (ok : headOn z w k p q n = true) :
    Covered (1 <<< z) := by
  unfold headOn at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨h,h',e⟩,t⟩ := ok
  have hm := run_ok ⟨h,h'⟩ n _ _ _ _ _ _ (start _ e) t
  apply leaf
  intro T least
  have ho : Odd (((0 : Cell).1 - (point z).1).natAbs) := by
    refine ⟨z/45, ?_⟩
    dsimp [point]
    omega
  have he : Even (((0 : Cell).2 - (point z).2).natAbs) := by
    apply Nat.even_iff.mpr
    dsimp [point]
    omega
  have hh := (meet_mod ho he least hm).1
  exact ⟨T/8, by omega⟩

def finalTest (w k h : ℕ) (o : Cell) (d : Cut) : Test := fun b x y u v =>
  let g := box w k h o
  decide (b &&& g.safe = b ∧ b >>> (h*w) = 0 ∧ x < h*w ∧ y < h*w) &&
    Travelling.close g d 0 b x y u v

local instance gridDec (g : Grid) : Decidable g.ok := by unfold Grid.ok; infer_instance

def drifts (z w k p q h n : ℕ) (d : Cut) :=
  decide ((box w k h (cell w k p)).ok ∧ cell w k q - cell w k p = point z ∧
    12*n ≤ 72904 ∧ d.ok) &&
    chunks w k n (finalTest w k h (cell w k p) d) 0 p q 0 0

set_option maxHeartbeats 3000000 in
theorem drift (z w k p q h n : ℕ) (d : Cut) (ok : drifts z w k p q h n d = true) :
    Covered (1 <<< z) := by
  unfold drifts at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hg,e,hn,hd⟩,t⟩ := ok
  obtain ⟨B,X,Y,U,V,hs,te⟩ := chunks_ok (w := w) (k := k)
    ⟨hg.2.2.1,hg.2.1⟩ n _ _ _ _ _ _ _ (start _ e) t
  simp only [finalTest, Bool.and_eq_true, decide_eq_true_eq] at te
  obtain ⟨⟨hm,ht,hx,hy⟩,hc⟩ := te
  have e' := Travelling.close_sound hg (convertState hg hs hm ht hx hy) (by decide) d hd hc
  exact leaf z (Travelling.good_of_solved _ _ ⟨12*n, hn, d, hd, e'⟩)

end Lower

/- Split the three largest board traversals at exact intermediate states.
   The oracle supplies sparse bit strings. At every seam Lean compares
   all the bits as well as both addresses and directions. -/
namespace Lower
open OMA.Exchange404618
open Travelling (Cut point)

def loadWords (xs : List ℕ) : ℕ :=
  xs.foldl (fun b t => Nat.lor (Nat.shiftLeft b (Nat.shiftRight t 24))
    (Nat.land t 16777215)) 0

structure Mark where
  bits : ℕ
  x : ℕ
  y : ℕ
  i : ℕ
  j : ℕ

def Mark.launch (a : Mark) (w k n : ℕ) (f : Test) :=
  chunks w k n f a.bits a.x a.y a.i a.j

def Mark.matchesAt (a : Mark) : Test := fun b p q i j =>
  decide (b = a.bits ∧ p = a.x ∧ q = a.y ∧ i = a.i ∧ j = a.j)

def Reached (z w k p n : ℕ) (a : Mark) :=
  w ≤ k + 1 ∧ k ≤ w + 1 ∧
  Rep w k (cell w k p) true (step^[12*n] (initial (0,0) (point z))) a.bits a.x a.y a.i a.j

set_option maxHeartbeats 3000000 in
lemma beginAt (z w k p q : ℕ)
    (h : w ≤ k+1 ∧ k ≤ w+1 ∧ cell w k q - cell w k p = point z) :
    Reached z w k p 0 ⟨0,p,q,0,0⟩ := ⟨h.1,h.2.1,start _ h.2.2⟩

set_option maxHeartbeats 3000000 in
lemma more {z w k p n : ℕ} {a : Mark} (s : Reached z w k p n a) (m : ℕ) (b : Mark)
    (h : a.launch w k m b.matchesAt = true) : Reached z w k p (m+n) b := by
  obtain ⟨B,X,Y,U,V,r,t⟩ := chunks_ok ⟨s.1,s.2.1⟩ m b.matchesAt _ _ _ _ _ _ s.2.2 h
  simp only [Mark.matchesAt, decide_eq_true_eq] at t
  rw [t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2] at r
  refine ⟨s.1,s.2.1,?_⟩
  rw [Nat.mul_add,iterate_add_apply]
  exact r

set_option maxHeartbeats 3000000 in
lemma endAt {z w k p n : ℕ} {a : Mark} (s : Reached z w k p n a) (m h : ℕ)
    (d : Cut) (hg : (box w k h (cell w k p)).ok ∧ 12*(m+n) ≤ 72904 ∧ d.ok)
    (t : a.launch w k m (finalTest w k h (cell w k p) d) = true) : Covered (1 <<< z) := by
  obtain ⟨B,X,Y,U,V,hs,te⟩ := chunks_ok ⟨s.1,s.2.1⟩ m
    (finalTest w k h (cell w k p) d) _ _ _ _ _ _ s.2.2 t
  simp only [finalTest, Bool.and_eq_true, decide_eq_true_eq] at te
  obtain ⟨⟨hm,ht,hx,hy⟩,hc⟩ := te
  have e := Travelling.close_sound hg.1 (convertState hg.1 hs hm ht hx hy) (by decide) d hg.2.2 hc
  rw [← iterate_add_apply, ← Nat.mul_add] at e
  exact leaf z (Travelling.good_of_solved _ _ ⟨12*(m+n),hg.2.1,d,hg.2.2,e⟩)

end Lower

namespace Lower
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m138_1 : Mark := ⟨(loadWords [
    0xcfff3,0xb7320079,0xb7b000c7,0xb6848025,0x9d000001,0x1d3802b3,0xa10001cd,0x18820897,0x9c000669,0x198dece5,0x9a0001c7,0x1c5734dd,
    0xa000ab89,0x18e57c41,0x9f01175f,0x18b67a37,0x9e00ddf1,0x186dab5d,0x98000d0f,0x1aa23b45,0xa1030583,0x18236009,0x9b00b371,0x1c64ed47,
    0x9d047b21,0x1ae36339,0x9f104ed3,0x187a9447,0x9d325b81,0x1ae90d39,0x86000001,0x19379ef9,0x189ad047,0x84000001,0x1a42a303,0x19ae9539,
    0x83000001,0x1c23de03,0x18167647,0x83000001,0x1c84f2ff,0x18e62539,0x86000019,0x180c9ff3,0x197a0647,0x8500002f,0x19691ddb,0x1934c539,
    0x84000023,0x1bee15ad,0x18fa4647,0x84000023,0x1b5941f5,0x18f04539,0x8700024b,0x1824537d,0x18a08647,0x8600031f,0x18f8df2f,0x19210539,
    0x8600006f,0x19c4f123,0x181a0647,0x85000149,0x19508b19,0x19f80539,0x84000199,0x1ad5b0ab,0x19600647,0x83000179,0x18abfd09,0x1c000539,
    0x80000059,0x1a8d8089,0x1d000647,0x7f00007b,0x19332049,0x1f000539,0x7b00001d,0x1b866023,0x21000647,0x78000007,0x18bbc3cd,0x27000539,
    0x7e0004ad,0x1961e63f,0x20000647,0x7f0038dd,0x18861881,0x20000539,0x7c000c33,0x1b000207,0x20000647,0x7b000e67,0x1b000225,0x21000539,
    0x7a00112b,0x1806002d,0x25000647,0x7b00fc33,0x18f032ab,0x24000539,0x78003d8d,0x1a1bcb4b,0x25000647,0x760008af,0x19000481,0x28000539,
    0x7500044b,0x1902c223,0x29000647,0x750005e3,0x1aae9efb,0x28000539,0x760031e5,0x18f4055d,0x29000647,0x72000b27,0x183d2121,0x2d000539,
    0x7100091f,0x1a1f86d5,0x2c000647,0x73002e39,0x18907f31,0x2c000539,0x71000487,0x19998011,0x2d000647,0x70001a3b,0x1870eaf9,0x2f000539,
    0x6e0012f3,0x19e001c9,0x30000647,0x6f0087db,0x18ece581,0x30000539,0x6e0102c7,0x189fb115,0x31000647,0x6600021d,0x1e0a180d,0x33000539,
    0x660003f9,0x1a44c359,0x37000647,0x69002a95,0x186affa1,0x36000539,0x66001223,0x1b26e007,0x36000647,0x6801214b,0x18061581,0x37000539,
    0x6400386f,0x18615ba7,0x3b000647,0x67005a77,0x18e9eed3,0x38000539,0x6706861d,0x18f5b6c9,0x38000647,0x660ad75b,0x19224c81,0x38000539,
    0x61012367,0x1d048281,0x39000647,0x652553f7,0x187f00c1,0x3a000539,0x620476c9,0x1aaadcfd,0x3b000647,0x6208c4af,0x18c51b3f,0x3d000539,
    0x6005326d,0x18581f33,0x3f000647,0x5400009f,0x18ea4c11,0x4b000539,0x50000013,0x180d26e3,0x4f000647,0x4b000001,0x1bc0427f,0x51000539,
    0x618e3119,0x56000647,0x5f284c79,0x58000539,0x5d10b30f,0x5a000647,0x53001c3b,0x64000539,0x4f000381,0x68000647,0x4b000021,0x6c000539,
    0x4900000f,0x6e000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xba0029cb,0xb7003229,0xb70029a1,0xb70032a1,
    0xb7002ac1,0xb70033dd,0xb600104f,0xb8002adf,0xb7001b65,0xb700afff,0xb7005189,0xb70baf7f,0xb71e8929,0xb71710a7,0xb71917b9,0xb704f3c7,
    0xb7066539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb700065f,0xb60002a7,0xb50000dd,0xb6000059,0xb7000077,
    0xb6000033,0x2a470000000]),212756,173169,0,1⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m138_2 : Mark := ⟨(loadWords [
    0xf,0xc100842d,0xbd842073,0xad0045f1,0x189327cf,0x9f005e99,0x18a325e1,0x9e004a17,0x19115f01,0x9d035255,0x19a86e79,0x9d065259,
    0x1874a9c1,0x9b01773f,0x1a932d7f,0x9e047fd5,0x18c7dbed,0x9f3918a3,0x18a6f479,0x9d23a325,0x199aea79,0x9b131e91,0x1bdbc207,0x85000003,
    0x1878de3d,0x1907070d,0x80000003,0x1af420a9,0x1a0380c1,0x81000003,0x19594ab5,0x1cf26ba9,0x8400002d,0x19b0d645,0x19b64c73,0x7f000001,
    0x1a5aad31,0x1e2185cf,0x8600010d,0x19595c2d,0x186b4825,0x81000013,0x1a394ca5,0x1b481d05,0x82000023,0x1936e2a3,0x1abb22cd,0x84000041,
    0x194af559,0x18dfee17,0x8a0004c1,0x18a85431,0x189e9093,0x8300006b,0x1b8121f7,0x199a5e79,0x85000073,0x1803cadb,0x1aa47d47,0x80000001,
    0x1deab905,0x1935ea9f,0x82000007,0x1a4d813f,0x19cb8171,0x8400002f,0x19237e73,0x183a260f,0x80000001,0x1a6f91a9,0x1b4a3b8d,0x8300001b,
    0x19b5eaad,0x19f79ee3,0x8200000d,0x199458a9,0x1b6a4829,0x870002c3,0x1895afa3,0x18923b5d,0x7d000001,0x1bdbc373,0x1e4c0619,0x86000109,
    0x18c1f059,0x1869010d,0x86000041,0x19151533,0x18dcec17,0x84000161,0x1a227137,0x18d18ab7,0x830000e9,0x19192dfb,0x19db1713,0x8400004f,
    0x1ad2749f,0x18ed9a7f,0x850000b3,0x1ae2d1d1,0x183292c7,0x850003ad,0x1a592887,0x18eac2d9,0x87001def,0x182e9955,0x18ee9e87,0x860008db,
    0x18f62b2f,0x19867639,0x86000a27,0x18515f49,0x19746647,0x85003c8d,0x1a93bd97,0x184f1d39,0x8607bdd5,0x1967b3e1,0x189a0647,0x873b4c9f,
    0x18778af3,0x18f80539,0x87a26c83,0x187c41eb,0x18100647,0x6f000001,0x18d6f329,0x186ba341,0x18500539,0x854e600b,0x1a0407af,0x18e00647,
    0x825c90c7,0x1c077d1b,0x19c00539,0x6d000007,0x182cb65b,0x1989b531,0x19800647,0x6b000001,0x1835ae7b,0x1bb83423,0x19000539,0x6c000001,
    0x18d00b95,0x18ec1e0f,0x1b000647,0x7f11e0c9,0x190a2d3d,0x1f000539,0x7f31e99f,0x1cfd5a73,0x1c000647,0x6a000003,0x18bde80f,0x19874459,
    0x1c000539,0x6b00001d,0x183aa8bd,0x18360f07,0x1c000647,0x6a000003,0x18bb168d,0x185fd51d,0x1d000539,0x77001701,0x18d488e3,0x28000647,
    0x7c02e523,0x1a4f44e1,0x21000539,0x6a000003,0x1932cbdf,0x189c174f,0x1c000647,0x6a00000b,0x194f31c3,0x182ab411,0x1c000539,0x69000009,
    0x181f40fb,0x1aaa18f7,0x1c000647,0x6a000017,0x181450a7,0x183051d7,0x1d000539,0x7e91fba3,0x1a3e1621,0x1f000647,0x65000003,0x184b5539,
    0x1a5fcee5,0x20000539,0x67000025,0x18f15439,0x182bc471,0x20000647,0x66000043,0x187b5f4f,0x1810f1b1,0x21000539,0x62000011,0x1beb9895,
    0x18438919,0x22000647,0x63000047,0x189623ad,0x19a1a931,0x23000539,0x6000000f,0x18e244c9,0x1b729101,0x24000647,0x60000015,0x1a9c024f,
    0x18b27339,0x25000539,0x5d000009,0x1baf4f8f,0x18c30175,0x27000647,0x5b000009,0x1b53d2d1,0x18e3aba3,0x29000539,0x57000001,0x18c37c35,
    0x1cafea83,0x2c000647,0x5b000005,0x18be1163,0x187ff471,0x2c000539,0x5800000d,0x1a314567,0x19f39317,0x2c000647,0x5a0000ad,0x187658ed,
    0x18762507,0x2d000539,0x58000091,0x18b2c875,0x18e7b3cf,0x2f000647,0x57000095,0x184f8089,0x18d85127,0x30000539,0x56000047,0x186ca303,
    0x18f0e39d,0x31000647,0x54000023,0x1812c32b,0x19750401,0x32000539,0x54000053,0x18245a4d,0x18678801,0x33000647,0x52000027,0x18f875c9,
    0x1884bbbd,0x35000539,0x4f000009,0x188647b1,0x1a397d07,0x36000647,0x4b000001,0x1bc0697f,0x1a2fcd81,0x37000539,0x618e3179,0x1e165331,
    0x38000647,0x5f284c79,0x1f0c1d1d,0x39000539,0x5d10b30f,0x1f14114b,0x3b000647,0x53001c3b,0x270e3091,0x3d000539,0x4f000381,0x270093f3,
    0x41000647,0x4b000021,0x29003003,0x43000539,0x4900000f,0x6e000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xba0029cb,0xb7003229,0xb70029a1,0xb70032a1,0xb7002ac1,0xb70033dd,0xb600104f,0xb8002adf,0xb7001b65,0xb700afff,0xb7005189,0xb70baf7f,
    0xb71e8929,0xb71710a7,0xb71917b9,0xb704f3c7,0xb7066539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,
    0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb7000647,0xb7000539,0xb700065f,0xb60002a7,0xb50000dd,
    0xb500002d,0xb500000f,0xb5000003,0x15756000000]),225482,88257,1,1⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m498_1 : Mark := ⟨(loadWords [
    0x3,0xdf00002b,0xdd000047,0xdd00004d,0xdd0000bb,0xdd000395,0xdd0007d3,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,0xdd000713,0xdd0004e5,
    0xdd000713,0xdd0004e5,0xdd000713,0x763300cf,0x670004e5,0x76cc8217,0x67000713,0x65000167,0x19fc4d33,0x5f0004e5,0x6500024f,0x1903c9c9,
    0x5f000713,0x66000599,0x180b4f47,0x5f0004e5,0x650001d1,0x1851035f,0x60000713,0x60000009,0x1b992e11,0x620004e5,0x6100002d,0x1820ec7d,
    0x64000713,0x5f0000d9,0x18827b5b,0x660004e5,0x5d0000a7,0x1a681551,0x66000713,0x5f00056b,0x18025a81,0x660004e5,0x5f0007b1,0x181c8e81,
    0x66000713,0x5d000acf,0x1967d2f1,0x670004e5,0x5c00065d,0x18fcaa91,0x69000713,0x5b000017,0x188665f1,0x6a0004e5,0x5b0010ab,0x188802c1,
    0x6a000713,0x5a000bef,0x18d29a81,0x6b0004e5,0x5800041d,0x19339c01,0x6c000713,0x580058f3,0x18172ce1,0x6d0004e5,0x540013df,0x1a938b11,
    0x6f000713,0x5400265b,0x18c10721,0x710004e5,0x4e000115,0x1c0fd379,0x73000713,0x4e0003d7,0x1aa349f1,0x750004e5,0x4e00029f,0x187bce27,
    0x77000713,0x46000003,0x1c34a00b,0x7b0004e5,0x49000055,0x19ef9f29,0x7b000713,0x4700002f,0x199d9bd9,0x7d0004e5,0x44000051,0x1a5bb22d,
    0x7f000713,0x42000059,0x19c082dd,0x820004e5,0x43000117,0x18d8902f,0x82000713,0x3b000001,0x1f6e957d,0x830004e5,0x40000025,0x183b7193,
    0x85000713,0x3e6019fb,0x18023f23,0x870004e5,0x3b330f85,0x18a6c531,0x8a000713,0x3a5c9381,0x19ae2c21,0x8a0004e5,0x230000c1,0x18323cff,
    0x18a1d251,0x8a000713,0x1c000007,0x1886e66f,0x1ea0bb15,0x8b0004e5,0x1f0000f3,0x19cc306f,0x18e2c081,0x8d000713,0x18000007,0x196c1695,
    0x1b05b029,0x910004e5,0x1d0003dd,0x18b8a837,0x186478b9,0x90000713,0x1b0001a9,0x18bf4209,0x19df9675,0x910004e5,0x1b01e40b,0x18a9620f,
    0x1860c343,0x92000713,0x1a02f217,0x189fe30f,0x18500545,0x91000139,0x19813a61,0x19305989,0x184dfb4b,0x91000071,0x19608545,0x1a565b27,
    0x18189b39,0x94000139,0x198209f5,0x18e9735f,0x18108bf9,0x92000071,0x1ac2e9a7,0x1834a01b,0x18562db1,0xa34e5289,0x1ee51e11,0x1bf2f1b9,
    0x90000007,0x1926a0cb,0x199b4c9f,0x1a6d0d19,0x93000013,0x18962a1f,0x18ad2e95,0x18efff29,0xa771d3e9,0x1add3bf5,0x1b4bf2dd,0x92000001,
    0x183bb111,0x19bdd393,0x1ae8bd89,0x93000003,0x189ef67b,0x192f6cf7,0x189ea829,0x93000001,0x1802d2db,0x18250739,0x18253cd9,0xab69bf6b,
    0x18752057,0x189e6b6d,0xa8048929,0x180b22e7,0x18bda395,0xa90091cd,0x1a90b5f7,0x1ce3106f,0xa902e65d,0x1b2420bd,0x181f082b,0xaa041c7f,
    0x19fa2ddd,0x181bc8e1,0xad38f049,0x18937c27,0x191d30ef,0xab391f75,0x18fdce99,0x187eaead,0xa801044d,0x1af41fe9,0x1a1c5bd3,0xa60039e3,
    0x20213afd,0x18705471,0xab03b1f1,0x1868817d,0x1a8bcec1,0xab0119ad,0x181fd2c9,0x198c26b1,0xac01d097,0x1856e197,0x18494039,0xaa001219,
    0x19fb7e69,0x19d54a99,0xa9004619,0x184ff7fb,0x1a690181,0xab00e7b5,0x18176ded,0x19dc1e51,0xac00f211,0x1810f06d,0x197d41a1,0xa9001845,
    0x181a6c27,0x1b0220b1,0xa7000039,0x1c9b1e6d,0x18039039,0xa900005f,0x1a7a3803,0x18dfe00f,0xaa0000ed,0x1dd54003,0xcc28ec75,0x1a00b871,
    0xc340a3df,0x19001d8b,0xc342645d,0x1902f925,0xc221c40b,0x1a038f49,0xc109bc01,0x1b012003,0xbe00cc81,0x1e00cbe5,0xbd0000ff,0x1f00008d,
    0xdd000261,0xdc000201,0xdb000081,0xdb00003f,0x146e000000]),79948,11825,0,1⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m1188_1 : Mark := ⟨(loadWords [
    0xcfff3,0x29c320079,0x29cb000c7,0x29b848025,0x282000001,0x1d3802b3,0x2860001cd,0x18820897,0x281000669,0x198dece5,0x27f0001c7,0x1c5734dd,
    0x25e0cfff3,0x2700ab89,0x18e57c41,0x25d320079,0x2701175f,0x18b67a37,0x241000003,0x1cb000c7,0x2600ddf1,0x186dab5d,0x24200000f,0x1bf08025,
    0x20000d0f,0x1aa23b45,0x24c0011b7,0x19d802b3,0x21030583,0x18236009,0x24a003941,0x1b820897,0x1b00b371,0x1c64ed47,0x24b00d5b1,0x180dece5,
    0x1f047b21,0x1ae36339,0x24a016195,0x189734dd,0x22104ed3,0x187a9447,0x24901092f,0x1ae57c41,0x1f325b81,0x1ae90d39,0x238000001,0x1a1cfadb,
    0x197a3701,0x19379ef9,0x189ad047,0x2370000c1,0x1960943b,0x19d5ae81,0x1a42a303,0x19ae9539,0x2370003c1,0x196f1c51,0x18da2801,0x1c23de03,
    0x18167647,0x237000b43,0x1805d2a3,0x19c01201,0x1c84f2ff,0x18e62539,0x23a009659,0x183ddb27,0x19d47019,0x180c9ff3,0x197a0647,0x23a00aaf1,
    0x1849e71b,0x1819c82f,0x19691ddb,0x1934c539,0x23800483f,0x181c7af5,0x19511c23,0x1bee15ad,0x18fa4647,0x23700eb09,0x187668e9,0x1a34e423,
    0x1b5941f5,0x18f04539,0x23a0e813d,0x19f499ad,0x1908e24b,0x1824537d,0x18a08647,0x23a089721,0x19b06ae9,0x1853931f,0x18f8df2f,0x19210539,
    0x23a054209,0x19903167,0x1864706f,0x19c4f123,0x181a0647,0x23a6e3221,0x184ff331,0x1829c949,0x19508b19,0x19f80539,0x2340659d3,0x1aba803d,
    0x1b190719,0x1ad5b0ab,0x19600647,0x2365bca69,0x1afa5a69,0x188a74f9,0x18abfd09,0x1c000539,0x2320f4e17,0x1a454dbf,0x199db399,0x1a8d8089,
    0x1d000647,0x23102d0b1,0x1a0d321f,0x1908c6eb,0x19332049,0x1f000539,0x2324cad37,0x18f45aad,0x190bda73,0x18866023,0x21000647,0x22d075a2d,
    0x18c923a7,0x18b896c7,0x18c7c3cd,0x27000539,0x226000801,0x19ccd9f1,0x181304fb,0x1c1330f3,0x29000647,0x227002465,0x1a62725b,0x185a0817,
    0x18afb0c3,0x2b000539,0x218000001,0x18e61963,0x1850daab,0x19549849,0x3b000647,0x22a0ed0bb,0x19ab3edb,0x19e41d69,0x40000539,0x22b108543,
    0x1a6c105b,0x18009af7,0x3f000647,0x22b1e0c31,0x18990e49,0x1ac264e9,0x3f000539,0x22d00a043,0x18304027,0x18780571,0x3f000647,0x22a0006ef,
    0x1a3cce71,0x1800038d,0x40000539,0x22600032d,0x1ac3c873,0x1a000033,0x42000647,0x227003edd,0x188619a1,0x19000003,0x44000539,0x224000f2d,
    0x1b000ec1,0x5d000647,0x21f0000db,0x1f000831,0x5e000539,0x21e000003,0x1e000249,0x60000647,0x21f000bcd,0x1b0000cf,0x62000539,0x21f001ce9,
    0x7d000647,0x21e00092d,0x7e000539,0x21c000303,0x80000647,0x21a000003,0x82000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,
    0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,
    0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,
    0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c000647,0x29c000539,0x29c00065f,0x29b0002a7,0x29a0000dd,
    0x29b000059,0x29c000069,0x29b00002d,0x29a000003,0x29a000003,0x6e2cc000000]),453945,502126,0,1⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m1188_2 : Mark := ⟨(loadWords [
    0x3f,0x29c000081,0x29c003807,0x29b006e25,0x2a0cfff3,0x26e00162f,0x2e320079,0x255000003,0x1acf448b,0x2db000c7,0x256000019,0x1831275f,
    0x2d848025,0x251000001,0x187b1fd3,0x19e00001,0x1903802b,0x254000013,0x19a0a9d3,0x1e00039b,0x180410b9,0x24b000009,0x1b144529,0x1c0019a5,
    0x1a6f6299,0x24b000075,0x1ab69041,0x1d0071c1,0x19b9a10d,0x24d000357,0x186c1129,0x1e015713,0x18caf91f,0x24b001063,0x1a957321,0x1d008baf,
    0x18db3ff9,0x24d003e13,0x19113251,0x1a000ddf,0x192db513,0x24f003805,0x198b9eed,0x1d01a1e5,0x1923b1f5,0x24b008a39,0x1967b4e1,0x1d0182c1,
    0x1891b02d,0x24e01c33b,0x1821d1dd,0x1b00b371,0x1dc9dc87,0x2450006cd,0x18950315,0x24047b21,0x1971b29d,0x24a00bfc1,0x1aea8479,0x21104ed3,
    0x19f53c87,0x24a047f8b,0x189cb17d,0x1f325b81,0x19748a9d,0x239000001,0x1b0aedd1,0x1846a301,0x1a6f3df3,0x1835c087,0x2360000c1,0x1ac15e39,
    0x18ff3981,0x1a42a303,0x18575e9d,0x2380003c1,0x196f1349,0x18012701,0x1c23de03,0x192cdc87,0x236000b43,0x190e941b,0x189c6a01,0x1b42797f,
    0x18f3149d,0x23b009659,0x19fc508f,0x1814d019,0x180c9ff3,0x1af44487,0x235000aaf,0x1a76a873,0x1a39c82f,0x19691ddb,0x181a709d,0x23c0241f9,
    0x1afcdf2d,0x187bc231,0x18dc2b5b,0x18f4c487,0x233001d61,0x1ab10b8d,0x1b756423,0x1916507d,0x19f8309d,0x23c1d0279,0x18c396cf,0x1910e24b,
    0x1948a6fb,0x18414487,0x23a112e41,0x18ba1d6d,0x1827931f,0x18f8df2f,0x1810909d,0x23b05420f,0x1898d551,0x196c706f,0x19c4f123,0x19344487,
    0x2360dc645,0x1813c86b,0x1ba9c949,0x19508b19,0x187c109d,0x2350659d3,0x1b700535,0x1a510719,0x1ad5b0ab,0x1ac04487,0x236b794d1,0x18c03ead,
    0x193274f9,0x18abfd09,0x1b00109d,0x2367a70b9,0x18aa9d8f,0x1821b399,0x1a8d8089,0x1e004487,0x23002d0b1,0x1a01329d,0x1938c6eb,0x19332049,
    0x1e00109d,0x2334cad37,0x18f75c07,0x196bda73,0x18866023,0x22004487,0x22a01d68b,0x19e491eb,0x19fc96c7,0x18c7c3cd,0x2600109d,0x227000801,
    0x18666cf9,0x191824fb,0x1c1330f3,0x2a004487,0x226002465,0x19313935,0x19260817,0x18afb0c3,0x2a00109d,0x219000001,0x18e61963,0x1850e9c7,
    0x19549849,0x3c004487,0x22b3b42ed,0x18567e79,0x18e41d69,0x3f00109d,0x22c108543,0x1a6c1667,0x18009af7,0x40004487,0x22a1e0c31,0x18990e5b,
    0x1ac264e9,0x3e00109d,0x22e00a043,0x183040b7,0x18780571,0x40004487,0x2290006ef,0x1a3cccc1,0x1800038d,0x3f00109d,0x22700032d,0x1ac3c83d,
    0x1a000033,0x43004487,0x226003edd,0x188619a7,0x19000003,0x4300109d,0x225000f2d,0x1b000ed9,0x5e004487,0x21e0000db,0x1f000831,0x5d00109d,
    0x21f000003,0x1e000249,0x61004487,0x21e000bcd,0x1b0000cf,0x6100109d,0x220001ce9,0x7e004487,0x21d00092d,0x7d00109d,0x21d000303,0x81004487,
    0x219000003,0x8100109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,
    0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29e004487,0x29a00109d,0x29c001121,0x29c00109d,0x29d002241,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,
    0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29c002247,0x29c002139,0x29d00448b,0x29a00109b,
    0x29b000891,0x29c000849,0x29e002241,0x29a00087f,0x29c0008e5,0x29b000879,0x299000231,0x29e001029,0x29b0011a9,0x29a000429,0x29a000129,0x29a000063,
    0x4edce000000]),507443,397828,1,0⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m1188_3 : Mark := ⟨(loadWords [
    0x3,0x29a000003,0x29e00002d,0x29e000123,0x29c00015d,0x29c0000cf,0x29b0000db,0x29b0c3e25,0x294003089,0x184c0033,0x28400382f,0x18ca00f9,
    0x284016441,0x184802c7,0x28200f611,0x1944621f,0x282002d8f,0x18d06511,0x28302188f,0x18d139c9,0x280007961,0x1cc62447,0x2800cd88d,0x1cfe3139,
    0x26c000003,0x188ea6eb,0x18ec4647,0x2510cfff3,0x1a000005,0x19bbcfc5,0x18ac6939,0x251320079,0x1b000011,0x187734bd,0x18f1cc47,0x251b000c7,
    0x1b00001b,0x18b3cc6f,0x185fd539,0x250848025,0x1800000d,0x191e5385,0x1b0f9647,0x236000001,0x1d3802b3,0x19000305,0x18828fb9,0x18649d39,
    0x236000003,0x189b0411,0x1ab800b3,0x19e2a18f,0x1b36ce47,0x23a000669,0x198dece5,0x180008f5,0x189c1b45,0x192c0d39,0x2360001c7,0x1a15cd37,
    0x19800209,0x1a643abb,0x19872e47,0x234000157,0x192795f1,0x1d80325d,0x19725783,0x193c8d39,0x237001175,0x18fb67a3,0x187011bd,0x19bf936d,
    0x1c57d647,0x23a00ddf1,0x186dab5d,0x1802210b,0x1988d67d,0x19c34539,0x233000d0f,0x1aa23b45,0x1d04084f,0x19afdd2d,0x191d8647,0x237030583,
    0x18236009,0x18008421,0x1b87dde1,0x1a420539,0x23300b371,0x1c64ed47,0x1b0c8647,0x1889b38d,0x1a038647,0x235047b21,0x1ae36339,0x1b2f34ed,
    0x184dc071,0x1a3a0539,0x237104ed3,0x187a9447,0x1c8c7171,0x18d6b3ef,0x19838647,0x235325b81,0x1ae90d39,0x1b4617d9,0x199bc329,0x193a0539,
    0x223000023,0x1879ef99,0x18ad0471,0x182585f3,0x18fbbc91,0x19838647,0x220000011,0x1a2a3035,0x19e95393,0x181fc951,0x18c75111,0x193a0539,
    0x21b000001,0x1c23de03,0x18167647,0x1c69527f,0x18c3bb11,0x19838647,0x220000021,0x1a2797ff,0x183129c9,0x18479b45,0x194d9e11,0x193a0539,
    0x21e000019,0x180c9ff3,0x1af40c83,0x188aa3b7,0x1b781811,0x19838647,0x21d00002f,0x19691ddb,0x1bd314e9,0x1895b27f,0x1a606011,0x193a0539,
    0x221000463,0x18b856b7,0x18e9db09,0x189bdd03,0x1a400011,0x19838647,0x221000461,0x186507d7,0x18c1196b,0x18471309,0x1a800011,0x193a0539,
    0x222001259,0x18229bed,0x1805eea5,0x186bf429,0x19000011,0x19838647,0x21e00031f,0x18f8df2f,0x18112e9b,0x1a81e79b,0x1b000011,0x193a0539,
    0x219000003,0x19f62789,0x1a6399a7,0x18fffda7,0x1f000011,0x19838647,0x215000001,0x18492845,0x188cbedd,0x1d963039,0x21000011,0x193a0539,
    0x224019935,0x19d85599,0x18ea9aa9,0x2e000011,0x19838647,0x22402f357,0x18fa1203,0x18bf6b39,0x2f000011,0x193a0539,0x218000059,0x1a8d8089,
    0x2167b3c5,0x30000011,0x19838647,0x21700007b,0x19332049,0x220c0bd5,0x31000011,0x193a0539,0x21300001d,0x1b866023,0x22013685,0x33000011,
    0x19838647,0x210000007,0x18bbc3cd,0x2701c721,0x34000011,0x193a0539,0x20c000001,0x1aad30f3,0x29013e7d,0x34000011,0x19838647,0x20c000007,
    0x18dbb0c3,0x2a00c50f,0x35000011,0x193a0539,0x214000f2d,0x390008ef,0x36000011,0x19838647,0x20f0000db,0x3d001c6d,0x37000011,0x193a0539,
    0x20e000003,0x3d002351,0x38000011,0x19838647,0x20f000bcd,0x3b00712d,0x39000011,0x193a0539,0x20f001ce9,0x390046df,0x3b000011,0x19838647,
    0x20e00092d,0x38007133,0x3d000011,0x193a0539,0x20c000303,0x3400046d,0x43000011,0x19838647,0x20a000003,0x34000713,0x45000011,0x193a0539,
    0x23c00046d,0x47000011,0x19838647,0x23a000713,0x49000011,0x193a0539,0x23800046d,0x4b000011,0x19838647,0x236000713,0x4d000011,0x193a0539,
    0x23400046d,0x4f000011,0x19838647,0x232000713,0x51000011,0x193a0539,0x23000046d,0x53000011,0x19838647,0x22e000713,0x55000011,0x193a0539,
    0x22c00046d,0x57000011,0x19838647,0x22a000713,0x59000011,0x193a0539,0x22800046d,0x5b000011,0x19838647,0x226000713,0x5d000011,0x193a0539,
    0x22400046d,0x5f000011,0x19838647,0x222000713,0x61000011,0x193a0539,0x22000046d,0x63000011,0x19838647,0x21e000713,0x65000011,0x193a0539,
    0x21c00046d,0x67000011,0x1983865f,0x21a000713,0x69000011,0x181d02a7,0x21900046d,0x67000001,0x1a5070dd,0x219000713,0x69000001,0x1923a059,
    0x21800046d,0x6b000001,0x19283871,0x216000713,0x6d000001,0x1811d035,0x21500046d,0x85450705,0x215000713,0x7d00111d,0x21d00046d,0x81004507,
    0x219000713,0x8100111d,0x21900046d,0x85004507,0x215000713,0x8500111d,0x21500046d,0x89004507,0x211000713,0x8900111d,0x21100046d,0x8d004507,
    0x20d000713,0x8d00111d,0x20d00046d,0x91004507,0x209000713,0x9100111d,0x20900046d,0x95004507,0x205000713,0x9500111d,0x20500046d,0x99004507,
    0x201000713,0x9900111d,0x20100046d,0x9d004507,0x1fd000713,0x9d00111d,0x1fd00046d,0xa1004507,0x1f9000713,0xa100111d,0x1f900046d,0xa5004507,
    0x1f5000713,0xa500111d,0x1f500046d,0xa9004507,0x1f1000713,0xa900111d,0x1f100046d,0xad004507,0x1ed000713,0xad00111d,0x1ed00046d,0xb1004507,
    0x1e9000713,0xb100111d,0x1e900046d,0xb5004507,0x1e5000713,0xb500111d,0x1e500046d,0xb9004507,0x1e1000713,0xb900111d,0x1e100046d,0xbd004507,
    0x1dd000713,0xbd00111d,0x1dd00046d,0xc1004507,0x1d9000713,0xc100111d,0x1d900046d,0xc5004507,0x1d5000713,0xc500111d,0x1d500046d,0xc9004507,
    0x1d1000713,0xc900111d,0x1d100046d,0xcd004507,0x1cd000713,0xcd00111d,0x1cd00046d,0xd1004507,0x1c9000713,0xd100111d,0x1c900046d,0xd5004507,
    0x1c5000713,0xd500111d,0x1c500046d,0xd9004507,0x1c1000713,0xd900111d,0x1c100046d,0xdd004507,0x1bd000713,0xdd00111d,0x1bd00046d,0xe1004507,
    0x1b9000713,0xe100111d,0x1b900046d,0xe5004507,0x1b5000713,0xe500111d,0x1b500046d,0xe9004507,0x1b1000713,0xe900111d,0x1b100046d,0xed004507,
    0x1ad000713,0xed00111d,0x1ad00046d,0xf1004507,0x1a9000713,0xf100111d,0x1a900046d,0xf5004507,0x1a5000713,0xf500111d,0x1a500046d,0xf9004507,
    0x1a1000713,0xf900111d,0x1a100046d,0xfd004507,0x19d000713,0xfd00111d,0x19d00046d,0x101004507,0x199000713,0x10100111d,0x19900046d,0x105004507,
    0x195000713,0x10500111d,0x19500046d,0x109004507,0x191000713,0x10900111d,0x19100046d,0x10d004507,0x18d000713,0x10d00111d,0x18d00046d,0x111004507,
    0x189000713,0x11100111d,0x18900046d,0x115004507,0x185000713,0x11500111d,0x18500046d,0x119004507,0x181000713,0x11900111d,0x18100046d,0x11d004507,
    0x17d000713,0x11d00111d,0x17d00046d,0x121004507,0x179000713,0x12100111d,0x17900046d,0x125004507,0x175000713,0x12500111d,0x17500046d,0x129004507,
    0x171000713,0x12900111d,0x17100046d,0x12d004507,0x16d000713,0x12d00111d,0x16d00046d,0x131004507,0x169000713,0x13100111d,0x16900046d,0x135004507,
    0x165000713,0x13500111d,0x16500046d,0x139004507,0x161000713,0x13900111d,0x16100046d,0x13d004507,0x15d000713,0x13d00111d,0x15d00046d,0x141004507,
    0x159000713,0x14100111d,0x15900046d,0x145004507,0x155000713,0x14500111d,0x15500046d,0x149004507,0x151000713,0x14900111d,0x15100046d,0x14d004507,
    0x14d000713,0x14d00111d,0x14d00046d,0x151004507,0x149000713,0x15100111d,0x14900046d,0x155004507,0x145000713,0x15500111d,0x14500046d,0x159004507,
    0x141000713,0x15900111d,0x14100046d,0x15d004507,0x13d000713,0x15d00111d,0x13d00046d,0x161004507,0x139000713,0x16100111d,0x13900046d,0x165004507,
    0x135000713,0x16500111d,0x13500046d,0x169004507,0x131000713,0x16900111d,0x13100046d,0x16d004507,0x12d000713,0x16d00111d,0x12d00046d,0x171004507,
    0x129000713,0x17100111d,0x12900046d,0x175004507,0x125000713,0x17500111d,0x12500046d,0x179004507,0x121000713,0x17900111d,0x12100046d,0x17d004507,
    0x11d000713,0x17d00111d,0x11d00046d,0x181004507,0x119000713,0x18100111d,0x11900046d,0x185004507,0x115000713,0x18500111d,0x11500046d,0x189004507,
    0x111000713,0x18900111d,0x11100046d,0x18d004507,0x10d0007d3,0x18d00111d,0x10d00045d,0x191004507,0x1090007cb,0x19100111d,0x10900038d,0x195004507,
    0x10500009f,0x19500111d,0x105000033,0x199004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,
    0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,
    0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,
    0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,
    0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,0x29a00111d,0x29e004507,
    0x2a2111d03,0x29c114109,0x29c111de7,0x29b08a1c5,0x2980088c5,0x29d0114d9,0x29c011161,0x29c0117f1,0x29b00890d,0x29a002391,0x299000879,0x299000231,
    0x29e001029,0x29b0011a9,0x29a000429,0x29a000129,0x29a000063,0x4edce000000]),465957,375520,1,0⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
def m1188_4 : Mark := ⟨(loadWords [
    0x3,0x29a000003,0x29e00002d,0x29e000123,0x29c00015d,0x29c0000cf,0x29e0006db,0x29cc3e259,0x290003089,0x184b7033,0x28400382f,0x18e9e0f9,
    0x284016441,0x183482c7,0x28301ec39,0x18e4621f,0x2810016c9,0x1962a511,0x282010c4f,0x191859c9,0x28407961d,0x18167447,0x26e000003,0x18362879,
    0x1aa51393,0x26d000071,0x18d55711,0x19c191e7,0x24b0cfff3,0x1f0000ab,0x18bd17e9,0x188e9387,0x24d320079,0x1d000045,0x18dc9967,0x196e6305,
    0x24eb000c7,0x1f0001bb,0x18faca93,0x185d57b9,0x24c848025,0x1d0001a1,0x1b000b8b,0x18d96647,0x232000001,0x1d3802b3,0x1b000c1b,0x19436e01,
    0x18c4ea1f,0x238000073,0x18608225,0x18c0059f,0x1a6e9505,0x186d9c41,0x2360000cd,0x1aa37b39,0x1980047f,0x18f0edab,0x1a0fccfd,0x2360001c7,
    0x1a15cd37,0x1980020b,0x1bdbabef,0x18f04d6f,0x234000157,0x192795f1,0x1d803259,0x1a478175,0x18b53b59,0x23a008baf,0x18db3d1b,0x18808de7,
    0x1a49672f,0x18d71687,0x236000ddf,0x1a5b6ad7,0x19811083,0x1a699ab1,0x19a34039,0x233000d0f,0x1aa23b45,0x1f10210d,0x18422b1b,0x189e9247,
    0x237030583,0x18236009,0x1b042105,0x18fb33d1,0x1a474d39,0x23300b371,0x1c64ed47,0x1b0c8613,0x18c5c74d,0x1a076647,0x235047b21,0x1ae36339,
    0x190bcd13,0x1aad4f31,0x1a390539,0x237104ed3,0x187a9447,0x1b46388f,0x19d7c5ef,0x19870647,0x235325b81,0x1ae90d39,0x1c8c2cd7,0x18acef29,
    0x19390539,0x223000023,0x1879ef99,0x18ad0471,0x1825850f,0x189b7c91,0x19870647,0x220000011,0x1a2a3035,0x19e95393,0x181fd131,0x18925111,
    0x19390539,0x21b000001,0x1c23de03,0x18167647,0x1b34b19f,0x19e5bb11,0x19870647,0x220000021,0x1a2797ff,0x183129c9,0x198f4c7d,0x18359e11,
    0x19390539,0x21e000019,0x1b64ff99,0x18e81907,0x181567a3,0x1a181811,0x19870647,0x21d00002f,0x19691ddb,0x181a629d,0x1aca9875,0x1b606011,
    0x19390539,0x221000463,0x18b856b7,0x18e9db09,0x189a1955,0x1a400011,0x19870647,0x221000461,0x186507d7,0x18c1196b,0x18465e29,0x1a800011,
    0x19390539,0x222001259,0x18229bed,0x1805eea5,0x1868f0c9,0x19000011,0x19870647,0x21e00031f,0x18f8df2f,0x18112e9b,0x1a81e5eb,0x1b000011,
    0x19390539,0x219000003,0x19f62789,0x1a6399a7,0x18fffdbf,0x1f000011,0x19870647,0x215000001,0x18492845,0x188cbedd,0x1d96303f,0x21000011,
    0x19390539,0x224019935,0x19d85599,0x18ea9aa9,0x2e000011,0x19870647,0x22402f357,0x18fa1203,0x18bf6b39,0x2f000011,0x19390539,0x218000059,
    0x1a8d8089,0x2167b3c5,0x30000011,0x19870647,0x21700007b,0x19332049,0x220c0bd5,0x31000011,0x19390539,0x21300001d,0x1b866023,0x22013685,
    0x33000011,0x19870647,0x210000007,0x18bbc3cd,0x2701c721,0x34000011,0x19390539,0x20c000001,0x1aad30f3,0x29013e7d,0x34000011,0x19870647,
    0x20c000007,0x18dbb0c3,0x2a00c50f,0x35000011,0x19390539,0x214000f2d,0x390008ef,0x36000011,0x19870647,0x20f0000db,0x3d001c6d,0x37000011,
    0x19390539,0x20e000003,0x3d002351,0x38000011,0x19870647,0x20f000bcd,0x3b00712d,0x39000011,0x19390539,0x20f001ce9,0x390046df,0x3b000011,
    0x19870647,0x20e00092d,0x38007133,0x3d000011,0x19390539,0x20c000303,0x3400046d,0x43000011,0x19870647,0x20a000003,0x34000713,0x45000011,
    0x19390539,0x23c00046d,0x47000011,0x19870647,0x23a000713,0x49000011,0x19390539,0x23800046d,0x4b000011,0x19870647,0x236000713,0x4d000011,
    0x19390539,0x23400046d,0x4f000011,0x19870647,0x232000713,0x51000011,0x19390539,0x23000046d,0x53000011,0x19870647,0x22e000713,0x55000011,
    0x19390539,0x22c00046d,0x57000011,0x19870647,0x22a000713,0x59000011,0x19390539,0x22800046d,0x5b000011,0x19870647,0x226000713,0x5d000011,
    0x19390539,0x22400046d,0x5f000011,0x19870647,0x222000713,0x61000011,0x19390539,0x22000046d,0x63000011,0x19870647,0x21e000713,0x65000011,
    0x19390539,0x21c00046d,0x67000011,0x19870647,0x21a000713,0x69000011,0x19390539,0x21800046d,0x6b000011,0x19870647,0x216000713,0x6d000011,
    0x19390539,0x21400046d,0x6f000011,0x19870647,0x212000713,0x71000011,0x19390539,0x21000046d,0x73000011,0x19870647,0x20e000713,0x75000011,
    0x19390539,0x20c00046d,0x77000011,0x19870647,0x20a000713,0x79000011,0x19390539,0x20800046d,0x7b000011,0x19870647,0x206000713,0x7d000011,
    0x19390539,0x20400046d,0x7f000011,0x19870647,0x202000713,0x81000011,0x19390539,0x20000046d,0x83000011,0x19870647,0x1fe000713,0x85000011,
    0x19390539,0x1fc00046d,0x87000011,0x19870647,0x1fa000713,0x89000011,0x19390539,0x1f800046d,0x8b000011,0x19870647,0x1f6000713,0x8d000011,
    0x19390539,0x1f400046d,0x8f000011,0x19870647,0x1f2000713,0x91000011,0x19390539,0x1f000046d,0x93000011,0x19870647,0x1ee000713,0x95000011,
    0x19390539,0x1ec00046d,0x97000011,0x19870647,0x1ea000713,0x99000011,0x19390539,0x1e800046d,0x9b000011,0x19870647,0x1e6000713,0x9d000011,
    0x19390539,0x1e400046d,0x9f000011,0x19870647,0x1e2000713,0xa1000011,0x19390539,0x1e000046d,0xa3000011,0x19870647,0x1de000713,0xa5000011,
    0x19390539,0x1dc00046d,0xa7000011,0x19870647,0x1da000713,0xa9000011,0x19390539,0x1d800046d,0xab000011,0x19870647,0x1d6000713,0xad000011,
    0x19390539,0x1d400046d,0xaf000011,0x19870647,0x1d2000713,0xb1000011,0x19390539,0x1d000046d,0xb3000011,0x19870647,0x1ce000713,0xb5000011,
    0x19390539,0x1cc00046d,0xb7000011,0x19870647,0x1ca000713,0xb9000011,0x19390539,0x1c800046d,0xbb000011,0x19870647,0x1c6000713,0xbd000011,
    0x19390539,0x1c400046d,0xbf000011,0x19870647,0x1c2000713,0xc1000011,0x19390539,0x1c000046d,0xc3000011,0x19870647,0x1be000713,0xc5000011,
    0x19390539,0x1bc00046d,0xc7000011,0x19870647,0x1ba000713,0xc9000011,0x19390539,0x1b800046d,0xcb000011,0x19870647,0x1b6000713,0xcd000011,
    0x19390539,0x1b400046d,0xcf000011,0x19870647,0x1b2000713,0xd1000011,0x19390539,0x1b000046d,0xd3000011,0x19870647,0x1ae000713,0xd5000011,
    0x19390539,0x1ac00046d,0xd7000011,0x19870647,0x1aa000713,0xd9000011,0x19390539,0x1a800046d,0xdb000011,0x19870647,0x1a6000713,0xdd000011,
    0x19390539,0x1a400046d,0xdf000011,0x19870647,0x1a2000713,0xe1000011,0x19390539,0x1a000046d,0xe3000011,0x19870647,0x19e000713,0xe5000011,
    0x19390539,0x19c00046d,0xe7000011,0x19870647,0x19a000713,0xe9000011,0x19390539,0x19800046d,0xeb000011,0x19870647,0x196000713,0xed000011,
    0x19390539,0x19400046d,0xef000011,0x19870647,0x192000713,0xf1000011,0x19390539,0x19000046d,0xf3000011,0x19870647,0x18e000713,0xf5000011,
    0x19390539,0x18c00046d,0xf7000011,0x19870647,0x18a000713,0xf9000011,0x19390539,0x18800046d,0xfb000011,0x19870647,0x186000713,0xfd000011,
    0x19390539,0x18400046d,0xff000011,0x19870647,0x182000713,0x101000011,0x19390539,0x18000046d,0x103000011,0x19870647,0x17e000713,0x105000011,
    0x19390539,0x17c00046d,0x107000011,0x19870647,0x17a000713,0x109000011,0x19390539,0x17800046d,0x10b000011,0x19870647,0x176000713,0x10d000011,
    0x19390539,0x17400046d,0x10f000011,0x19870647,0x172000713,0x111000011,0x19390539,0x17000046d,0x113000011,0x19870647,0x16e000713,0x115000011,
    0x19390539,0x16c00046d,0x117000011,0x19870647,0x16a000713,0x119000011,0x19390539,0x16800046d,0x11b000011,0x19870647,0x166000713,0x11d000011,
    0x19390539,0x16400046d,0x11f000011,0x19870647,0x162000713,0x121000011,0x19390539,0x16000046d,0x123000011,0x19870647,0x15e000713,0x125000011,
    0x19390539,0x15c00046d,0x127000011,0x19870647,0x15a000713,0x129000011,0x19390539,0x15800046d,0x12b000011,0x19870647,0x156000713,0x12d000011,
    0x19390539,0x15400046d,0x12f000011,0x19870647,0x152000713,0x131000011,0x19390539,0x15000046d,0x133000011,0x19870647,0x14e000713,0x135000011,
    0x19390539,0x14c00046d,0x137000011,0x19870647,0x14a000713,0x139000011,0x19390539,0x14800046d,0x13b000011,0x19870647,0x146000713,0x13d000011,
    0x19390539,0x14400046d,0x13f000011,0x19870647,0x142000713,0x141000011,0x19390539,0x14000046d,0x143000011,0x19870647,0x13e000713,0x145000011,
    0x19390539,0x13c00046d,0x147000011,0x19870647,0x13a000713,0x149000011,0x19390539,0x13800046d,0x14b000011,0x19870647,0x136000713,0x14d000011,
    0x19390539,0x13400046d,0x14f000011,0x19870647,0x132000713,0x151000011,0x19390539,0x13000046d,0x153000011,0x19870647,0x12e000713,0x155000011,
    0x19390539,0x12c00046d,0x157000011,0x19870647,0x12a000713,0x159000011,0x19390539,0x12800046d,0x15b000011,0x19870647,0x126000713,0x15d000011,
    0x19390539,0x12400046d,0x15f000011,0x19870647,0x122000713,0x161000011,0x19390539,0x12000046d,0x163000011,0x19870647,0x11e000713,0x165000011,
    0x19390539,0x11c00046d,0x167000011,0x19870647,0x11a000713,0x169000011,0x19390539,0x11800046d,0x16b000011,0x19870647,0x116000713,0x16d000011,
    0x19390539,0x11400046d,0x16f000011,0x19870647,0x112000713,0x171000011,0x19390539,0x11000046d,0x173000011,0x19870647,0x10e000713,0x175000011,
    0x19390539,0x10c00046d,0x177000011,0x19870647,0x10a000713,0x179000011,0x19390539,0x10800046d,0x17b000011,0x19870647,0x106000713,0x17d000011,
    0x19390539,0x10400046d,0x17f000011,0x19870647,0x102000713,0x181000011,0x19390539,0x10000046d,0x183000011,0x19870647,0xfe000713,0x185000011,
    0x19390539,0xfc00046d,0x187000011,0x19870647,0xfa000713,0x189000011,0x19390539,0xf800046d,0x18b000011,0x19870647,0xf6000713,0x18d000011,
    0x19390539,0xf400046d,0x18f000011,0x19870647,0xf2000713,0x191000011,0x19390539,0xf000046d,0x193000011,0x19870647,0xee000713,0x195000011,
    0x19390539,0xec00046d,0x197000011,0x19870647,0xea000713,0x199000011,0x19390539,0xe800046d,0x19b000011,0x19870647,0xe6000713,0x19d000011,
    0x19390539,0xe400046d,0x19f000011,0x19870647,0xe2000713,0x1a1000011,0x19390539,0xe000046d,0x1a3000011,0x19870647,0xde000713,0x1a5000011,
    0x19390539,0xdc00046d,0x1a7000011,0x19870647,0xda000713,0x1a9000011,0x19390539,0xd800046d,0x1ab000011,0x19870647,0xd6000713,0x1ad000011,
    0x19390539,0xd400046d,0x1af000011,0x19870647,0xd2000713,0x1b1000011,0x19390539,0xd000046d,0x1b3000011,0x19870647,0xce000713,0x1b5000011,
    0x19390539,0xcc00046d,0x1b7000011,0x19870647,0xca000713,0x1b9000011,0x19390539,0xc800046d,0x1bb000011,0x19870647,0xc6000713,0x1bd000011,
    0x19390539,0xc400046d,0x1bf000011,0x19870647,0xc2000713,0x1c1000011,0x19390539,0xc000046d,0x1c3000011,0x19870647,0xbe000713,0x1c5000011,
    0x19390539,0xbc00046d,0x1c7000011,0x19870647,0xba000713,0x1c9000011,0x19390539,0xb800046d,0x1cb000011,0x19870647,0xb6000713,0x1cd000011,
    0x19390539,0xb400046d,0x1cf000011,0x19870647,0xb2000713,0x1d1000011,0x19390539,0xb000046d,0x1d3000011,0x19870647,0xae000713,0x1d5000011,
    0x19390539,0xac00046d,0x1d7000011,0x19870647,0xaa000713,0x1d9000011,0x19390539,0xa800046d,0x1db000011,0x19870647,0xa6000713,0x1dd000011,
    0x19390539,0xa400046d,0x1df000011,0x19870647,0xa2000713,0x1e1000011,0x19390539,0xa000046d,0x1e3000011,0x19870647,0x9e000713,0x1e5000011,
    0x19390539,0x9c00046d,0x1e7000011,0x19870647,0x9a000713,0x1e9000011,0x19390539,0x9800046d,0x1eb000011,0x19870647,0x96000713,0x1ed000011,
    0x19390539,0x9400046d,0x1ef000011,0x19870647,0x92000713,0x1f1000011,0x19390539,0x9000046d,0x1f3000011,0x1987065f,0x8e000713,0x1f5000011,
    0x181c82a7,0x8d00046d,0x1f3000001,0x1a50e0dd,0x8d000713,0x1f5000001,0x19239059,0x8c00046d,0x1f7000001,0x19287071,0x8a000713,0x1f9000001,
    0x1811c835,0x8900046d,0x211450e05,0x89000713,0x211111c85,0x8900046d,0x2131143f1,0x87000713,0x215111c07,0x8500046d,0x21608a1c5,0x84000713,
    0x2140088c5,0x8600046d,0x2170114d9,0x83000713,0x219011161,0x8100046d,0x21b0117f1,0x7f000713,0x21c00890d,0x7e00046d,0x21c002391,0x7e000713,
    0x21b000879,0x7f00046d,0x21a000231,0x80000713,0x21e001029,0x7c00046d,0x21f0011a9,0x7b000713,0x21f000429,0x7b00046d,0x21f000129,0x7b000713,
    0x21f000063,0x7b00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,0x29a000713,0x29a00046d,
    0x29a000713,0x29a00046d,0x29a0007d3,0x29a0000dd,0x29a00052b,0x29a00038d,0x29a00009f,0x29a000033,0x2ea37000000]),495395,193036,0,1⟩

/- The finite classification uses 445 exchanges and 149 translating pairs.
   In each line z encodes x = 2*(z/45)+1 and y = 2*(z%45)-44.
   Each bit of the mask is certified by the signed start itself. -/
set_option maxHeartbeats 1800000000 in
set_option maxRecDepth 131072 in
theorem table : Covered 0x20000000000180000000000e0000000000780000000003e0000000001f8000000000fe0000000007f8000000003fe000000001ff800000000ffe000000007ff800000003ffe00000001ffff0000000ffffc0000007ffff0000003ffffc000001fffff000000fffffc000007ffffe000003fffff000001fffff800000fffffc000007ffffe000003fffff000001fffff800000fffffc000007ffffe000003fffff000001fffff800000fffffc000007ffffe000003fffff000000fffff8000003ffffc000000ffffe0000003ffff := by
  have c17 : Covered (1 <<< 17) :=
    hit 17 40 40 1138 739 194 (by decide +kernel)
  have c16 : Covered (1 <<< 16) :=
    hit 16 38 38 1158 703 200 (by decide +kernel)
  have c15 : Covered (1 <<< 15) :=
    hit 15 45 45 1460 831 590 (by decide +kernel)
  have c14 : Covered (1 <<< 14) :=
    hit 14 63 63 2804 1797 2561 (by decide +kernel)
  have c13 : Covered (1 <<< 13) :=
    hit 13 57 57 2302 1277 2722 (by decide +kernel)
  have c12 : Covered (1 <<< 12) :=
    hit 12 137 138 8582 5823 19320 (by decide +kernel)
  have c11 : Covered (1 <<< 11) :=
    hit 11 53 53 2193 1028 1494 (by decide +kernel)
  have c10 : Covered (1 <<< 10) :=
    hit 10 57 57 2528 1161 2156 (by decide +kernel)
  have c9 : Covered (1 <<< 9) :=
    hit 9 102 103 16272 13595 6246 (by decide +kernel)
  have c8 : Covered (1 <<< 8) :=
    drift 8 126 125 7849 4350 135 1024 ⟨(2,2),(-2,2),(100,51),(-3,10)⟩ (by decide +kernel)
  have c7 : Covered (1 <<< 7) :=
    hit 7 76 76 4897 2618 4573 (by decide +kernel)
  have c6 : Covered (1 <<< 6) :=
    hit 6 60 60 3680 1761 2787 (by decide +kernel)
  have c5 : Covered (1 <<< 5) :=
    hit 5 82 82 5615 2828 5914 (by decide +kernel)
  have c4 : Covered (1 <<< 4) :=
    hit 4 83 83 5840 2853 7990 (by decide +kernel)
  have c3 : Covered (1 <<< 3) :=
    hit 3 117 117 8455 4010 11119 (by decide +kernel)
  have c2 : Covered (1 <<< 2) :=
    drift 2 80 80 5957 2758 109 858 ⟨(-2,-2),(-2,-2),(-20,4),(-19,-36)⟩ (by decide +kernel)
  have c1 : Covered (1 <<< 1) :=
    drift 1 80 80 6117 2758 111 858 ⟨(-2,-2),(-2,-2),(-20,4),(-19,-38)⟩ (by decide +kernel)
  have c0 : Covered (1 <<< 0) :=
    drift 0 80 80 6277 2758 113 858 ⟨(-2,-2),(-2,-2),(-20,4),(-19,-40)⟩ (by decide +kernel)
  have c63 : Covered (1 <<< 63) :=
    hit 63 37 37 904 611 90 (by decide +kernel)
  have c62 : Covered (1 <<< 62) :=
    hit 62 41 41 1165 758 244 (by decide +kernel)
  have c61 : Covered (1 <<< 61) :=
    hit 61 72 71 7162 6313 2555 (by decide +kernel)
  have c60 : Covered (1 <<< 60) :=
    hit 60 47 47 1524 869 1027 (by decide +kernel)
  have c59 : Covered (1 <<< 59) :=
    hit 59 52 52 1788 959 829 (by decide +kernel)
  have c58 : Covered (1 <<< 58) :=
    hit 58 60 60 2180 1103 1173 (by decide +kernel)
  have c57 : Covered (1 <<< 57) :=
    hit 57 72 72 2828 1391 1976 (by decide +kernel)
  have c56 : Covered (1 <<< 56) :=
    hit 56 55 55 2275 1068 1481 (by decide +kernel)
  have c55 : Covered (1 <<< 55) :=
    hit 55 99 99 5571 3198 4861 (by decide +kernel)
  have c54 : Covered (1 <<< 54) :=
    hit 54 106 107 17866 15087 8634 (by decide +kernel)
  have c53 : Covered (1 <<< 53) :=
    hit 53 73 73 4554 2513 3973 (by decide +kernel)
  have c52 : Covered (1 <<< 52) :=
    hit 52 61 61 3619 1792 2686 (by decide +kernel)
  have c51 : Covered (1 <<< 51) :=
    hit 51 82 82 5040 2419 8246 (by decide +kernel)
  have c50 : Covered (1 <<< 50) :=
    hit 50 109 109 8566 4863 6269 (by decide +kernel)
  have c49 : Covered (1 <<< 49) :=
    hit 49 149 148 14949 9624 8070 (by decide +kernel)
  have c48 : Covered (1 <<< 48) :=
    drift 48 80 80 5795 2758 107 849 ⟨(-2,-2),(-2,-2),(-18,6),(-15,-32)⟩ (by decide +kernel)
  have c47 : Covered (1 <<< 47) :=
    drift 47 80 80 5955 2758 109 849 ⟨(-2,-2),(-2,-2),(-18,6),(-15,-34)⟩ (by decide +kernel)
  have c46 : Covered (1 <<< 46) :=
    drift 46 80 80 6115 2758 111 849 ⟨(-2,-2),(-2,-2),(-18,6),(-15,-36)⟩ (by decide +kernel)
  have c45 : Covered (1 <<< 45) :=
    drift 45 80 80 6275 2758 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(-15,-38)⟩ (by decide +kernel)
  have c109 : Covered (1 <<< 109) :=
    hit 109 45 45 1055 790 404 (by decide +kernel)
  have c108 : Covered (1 <<< 108) :=
    hit 108 51 51 1649 1246 699 (by decide +kernel)
  have c107 : Covered (1 <<< 107) :=
    hit 107 44 44 1337 902 357 (by decide +kernel)
  have c106 : Covered (1 <<< 106) :=
    hit 106 49 49 1638 1055 787 (by decide +kernel)
  have c105 : Covered (1 <<< 105) :=
    hit 105 46 46 1492 853 465 (by decide +kernel)
  have c104 : Covered (1 <<< 104) :=
    hit 104 61 61 2098 1127 1375 (by decide +kernel)
  have c103 : Covered (1 <<< 103) :=
    hit 103 80 80 3789 2354 8267 (by decide +kernel)
  have c102 : Covered (1 <<< 102) :=
    hit 102 82 82 3382 1747 2174 (by decide +kernel)
  have c101 : Covered (1 <<< 101) :=
    hit 101 64 64 2644 1241 1975 (by decide +kernel)
  have c100 : Covered (1 <<< 100) :=
    hit 100 62 62 2996 1513 2342 (by decide +kernel)
  have c99 : Covered (1 <<< 99) :=
    hit 99 62 62 3120 1513 2349 (by decide +kernel)
  have c98 : Covered (1 <<< 98) :=
    hit 98 123 122 7656 4245 6539 (by decide +kernel)
  have c97 : Covered (1 <<< 97) :=
    hit 97 64 64 3796 1881 2845 (by decide +kernel)
  have c96 : Covered (1 <<< 96) :=
    hit 96 84 84 5162 2479 8246 (by decide +kernel)
  have c95 : Covered (1 <<< 95) :=
    hit 95 79 79 5560 2879 12376 (by decide +kernel)
  have c94 : Covered (1 <<< 94) :=
    hit 94 82 82 5768 2821 6861 (by decide +kernel)
  have c93 : Covered (1 <<< 93) :=
    hit 93 91 91 7217 3764 9215 (by decide +kernel)
  have c92 : Covered (1 <<< 92) :=
    hit 92 132 132 9853 4578 6418 (by decide +kernel)
  have c91 : Covered (1 <<< 91) :=
    drift 91 82 82 6267 2828 111 849 ⟨(-2,-2),(-2,-2),(-18,6),(-13,-36)⟩ (by decide +kernel)
  have c90 : Covered (1 <<< 90) :=
    drift 90 82 82 6431 2828 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(-13,-38)⟩ (by decide +kernel)
  have c155 : Covered (1 <<< 155) :=
    hit 155 39 40 797 644 86 (by decide +kernel)
  have c154 : Covered (1 <<< 154) :=
    hit 154 45 45 1099 836 384 (by decide +kernel)
  have c153 : Covered (1 <<< 153) :=
    hit 153 50 50 1718 1325 706 (by decide +kernel)
  have c152 : Covered (1 <<< 152) :=
    hit 152 44 44 1250 817 238 (by decide +kernel)
  have c151 : Covered (1 <<< 151) :=
    hit 151 44 44 1338 817 223 (by decide +kernel)
  have c150 : Covered (1 <<< 150) :=
    hit 150 56 56 1812 1035 838 (by decide +kernel)
  have c149 : Covered (1 <<< 149) :=
    hit 149 77 77 3492 2267 4225 (by decide +kernel)
  have c148 : Covered (1 <<< 148) :=
    hit 148 85 86 10496 8955 3413 (by decide +kernel)
  have c147 : Covered (1 <<< 147) :=
    hit 147 58 58 2226 1073 1568 (by decide +kernel)
  have c146 : Covered (1 <<< 146) :=
    hit 146 59 59 2439 1148 1932 (by decide +kernel)
  have c145 : Covered (1 <<< 145) :=
    hit 145 80 80 4276 2363 6998 (by decide +kernel)
  have c144 : Covered (1 <<< 144) :=
    hit 144 64 64 3220 1563 2391 (by decide +kernel)
  have c143 : Covered (1 <<< 143) :=
    hit 143 65 65 3725 1912 2670 (by decide +kernel)
  have c142 : Covered (1 <<< 142) :=
    drift 142 92 92 5739 2986 98 1049 ⟨(-2,-2),(-2,-2),(-18,6),(-7,-43)⟩ (by decide +kernel)
  have c141 : Covered (1 <<< 141) :=
    hit 141 66 66 4046 1941 2739 (by decide +kernel)
  have c140 : Covered (1 <<< 140) :=
    hit 140 74 74 4690 2181 4239 (by decide +kernel)
  have c139 : Covered (1 <<< 139) :=
    hit 139 81 81 6024 3115 9530 (by decide +kernel)
  have a138_0 : Reached 138 183 182 220408 0 ⟨0,220408,213499,0,0⟩ := beginAt 138 183 182 220408 213499 (by decide +kernel)
  have a138_1 : Reached 138 183 182 220408 2018 m138_1 := more a138_0 2018 m138_1 (by decide +kernel)
  have a138_2 : Reached 138 183 182 220408 4036 m138_2 := more a138_1 2018 m138_2 (by decide +kernel)
  have c138 : Covered (1 <<< 138) :=
    endAt a138_2 2018 1263 ⟨(2,2),(-2,-2),(40,-26),(-1211,-1185)⟩ (by unfold Travelling.Grid.ok; decide +kernel) (by decide +kernel)
  have c137 : Covered (1 <<< 137) :=
    drift 137 152 152 12567 6494 117 1143 ⟨(-2,-2),(-2,-2),(-84,-61),(-11,-34)⟩ (by decide +kernel)
  have c136 : Covered (1 <<< 136) :=
    hit 136 136 136 10423 4718 6504 (by decide +kernel)
  have c135 : Covered (1 <<< 135) :=
    drift 135 84 84 6587 2898 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(-11,-38)⟩ (by decide +kernel)
  have c201 : Covered (1 <<< 201) :=
    hit 201 45 45 917 836 152 (by decide +kernel)
  have c200 : Covered (1 <<< 200) :=
    drift 200 123 122 17280 16801 178 950 ⟨(2,2),(-2,-2),(15,17),(-117,-120)⟩ (by decide +kernel)
  have c199 : Covered (1 <<< 199) :=
    hit 199 57 57 1676 1343 1132 (by decide +kernel)
  have c198 : Covered (1 <<< 198) :=
    hit 198 44 45 1165 814 196 (by decide +kernel)
  have c197 : Covered (1 <<< 197) :=
    hit 197 52 52 1477 966 598 (by decide +kernel)
  have c196 : Covered (1 <<< 196) :=
    hit 196 54 54 1641 1002 678 (by decide +kernel)
  have c195 : Covered (1 <<< 195) :=
    hit 195 50 50 1620 929 457 (by decide +kernel)
  have c194 : Covered (1 <<< 194) :=
    hit 194 58 58 1992 1073 1063 (by decide +kernel)
  have c193 : Covered (1 <<< 193) :=
    drift 193 164 163 57961 55036 404 2634 ⟨(-2,-2),(-2,-2),(-262,-333),(-19,16)⟩ (by decide +kernel)
  have c192 : Covered (1 <<< 192) :=
    hit 192 89 89 3850 2079 4975 (by decide +kernel)
  have c191 : Covered (1 <<< 191) :=
    hit 191 65 65 2685 1264 1758 (by decide +kernel)
  have c190 : Covered (1 <<< 190) :=
    hit 190 66 66 3188 1613 2344 (by decide +kernel)
  have c189 : Covered (1 <<< 189) :=
    hit 189 72 72 3984 2121 3561 (by decide +kernel)
  have c188 : Covered (1 <<< 188) :=
    hit 188 127 126 7904 4385 6180 (by decide +kernel)
  have c187 : Covered (1 <<< 187) :=
    hit 187 72 72 4272 2121 3090 (by decide +kernel)
  have c186 : Covered (1 <<< 186) :=
    hit 186 86 86 6556 3813 5009 (by decide +kernel)
  have c185 : Covered (1 <<< 185) :=
    hit 185 90 90 5976 2925 7569 (by decide +kernel)
  have c184 : Covered (1 <<< 184) :=
    hit 184 92 92 6468 3165 8519 (by decide +kernel)
  have c183 : Covered (1 <<< 183) :=
    hit 183 100 100 7249 3458 5519 (by decide +kernel)
  have c182 : Covered (1 <<< 182) :=
    drift 182 156 155 77422 71231 531 2984 ⟨(2,2),(-2,-2),(30,-44),(-503,-476)⟩ (by decide +kernel)
  have c181 : Covered (1 <<< 181) :=
    drift 181 88 88 6725 3038 111 854 ⟨(-2,-2),(-2,-2),(-18,5),(-9,-36)⟩ (by decide +kernel)
  have c180 : Covered (1 <<< 180) :=
    drift 180 124 124 9745 4298 113 1009 ⟨(-2,-2),(-2,-2),(-54,-31),(-9,-38)⟩ (by decide +kernel)
  have c246 : Covered (1 <<< 246) :=
    hit 246 50 50 1018 929 433 (by decide +kernel)
  have c245 : Covered (1 <<< 245) :=
    hit 245 54 54 1530 1325 875 (by decide +kernel)
  have c244 : Covered (1 <<< 244) :=
    hit 244 53 53 1292 985 624 (by decide +kernel)
  have c243 : Covered (1 <<< 243) :=
    hit 243 46 47 1217 852 238 (by decide +kernel)
  have c242 : Covered (1 <<< 242) :=
    hit 242 48 49 1365 886 399 (by decide +kernel)
  have c241 : Covered (1 <<< 241) :=
    hit 241 67 67 2234 1441 2107 (by decide +kernel)
  have c240 : Covered (1 <<< 240) :=
    hit 240 60 60 1940 1111 831 (by decide +kernel)
  have c239 : Covered (1 <<< 239) :=
    hit 239 68 68 3081 2004 3603 (by decide +kernel)
  have c238 : Covered (1 <<< 238) :=
    hit 238 88 88 3555 1982 5871 (by decide +kernel)
  have c237 : Covered (1 <<< 237) :=
    hit 237 75 76 2955 1446 2086 (by decide +kernel)
  have c236 : Covered (1 <<< 236) :=
    hit 236 63 63 2603 1228 1999 (by decide +kernel)
  have c235 : Covered (1 <<< 235) :=
    hit 235 68 68 3420 1799 2588 (by decide +kernel)
  have c234 : Covered (1 <<< 234) :=
    hit 234 73 73 4038 2151 3135 (by decide +kernel)
  have c233 : Covered (1 <<< 233) :=
    hit 233 150 149 9351 5190 10635 (by decide +kernel)
  have c232 : Covered (1 <<< 232) :=
    hit 232 74 74 4390 2181 3029 (by decide +kernel)
  have c231 : Covered (1 <<< 231) :=
    hit 231 80 80 5140 2591 3353 (by decide +kernel)
  have c230 : Covered (1 <<< 230) :=
    hit 230 117 118 7783 3782 9963 (by decide +kernel)
  have c229 : Covered (1 <<< 229) :=
    hit 229 97 97 6834 3353 13033 (by decide +kernel)
  have c228 : Covered (1 <<< 228) :=
    hit 228 99 99 7156 3405 7343 (by decide +kernel)
  have c227 : Covered (1 <<< 227) :=
    hit 227 158 157 19638 13369 8012 (by decide +kernel)
  have c226 : Covered (1 <<< 226) :=
    hit 226 138 138 10573 4788 6411 (by decide +kernel)
  have c225 : Covered (1 <<< 225) :=
    drift 225 88 88 6899 3038 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(-7,-38)⟩ (by decide +kernel)
  have c291 : Covered (1 <<< 291) :=
    hit 291 55 55 1120 1023 669 (by decide +kernel)
  have c290 : Covered (1 <<< 290) :=
    hit 290 53 53 1184 985 429 (by decide +kernel)
  have c289 : Covered (1 <<< 289) :=
    hit 289 59 59 1439 1098 826 (by decide +kernel)
  have c288 : Covered (1 <<< 288) :=
    hit 288 53 54 1399 980 464 (by decide +kernel)
  have c287 : Covered (1 <<< 287) :=
    hit 287 57 57 1616 1059 729 (by decide +kernel)
  have c286 : Covered (1 <<< 286) :=
    hit 286 84 83 2890 1907 1824 (by decide +kernel)
  have c285 : Covered (1 <<< 285) :=
    hit 285 62 62 2004 1149 1225 (by decide +kernel)
  have c284 : Covered (1 <<< 284) :=
    hit 284 66 66 2991 1948 3373 (by decide +kernel)
  have c283 : Covered (1 <<< 283) :=
    drift 283 165 164 10454 7515 318 2594 ⟨(2,2),(-2,-2),(292,234),(-3,-32)⟩ (by decide +kernel)
  have c282 : Covered (1 <<< 282) :=
    hit 282 79 79 3421 1854 3693 (by decide +kernel)
  have c281 : Covered (1 <<< 281) :=
    hit 281 78 78 3305 1602 4148 (by decide +kernel)
  have c280 : Covered (1 <<< 280) :=
    hit 280 148 147 8635 5120 8723 (by decide +kernel)
  have c279 : Covered (1 <<< 279) :=
    hit 279 150 149 10101 6240 13159 (by decide +kernel)
  have c278 : Covered (1 <<< 278) :=
    drift 278 105 106 6026 3071 298 2056 ⟨(-2,2),(-2,2),(-94,99),(-207,222)⟩ (by decide +kernel)
  have c277 : Covered (1 <<< 277) :=
    hit 277 94 94 6143 3336 7787 (by decide +kernel)
  have c276 : Covered (1 <<< 276) :=
    hit 276 74 74 4756 2401 2873 (by decide +kernel)
  have c275 : Covered (1 <<< 275) :=
    drift 275 188 187 70016 63671 423 2527 ⟨(-2,2),(-2,-2),(-24,33),(-269,-352)⟩ (by decide +kernel)
  have c274 : Covered (1 <<< 274) :=
    hit 274 189 188 14234 7479 35173 (by decide +kernel)
  have c273 : Covered (1 <<< 273) :=
    hit 273 84 84 6076 2897 6010 (by decide +kernel)
  have c272 : Covered (1 <<< 272) :=
    hit 272 90 90 6688 3101 5431 (by decide +kernel)
  have c271 : Covered (1 <<< 271) :=
    hit 271 138 138 10571 4788 6378 (by decide +kernel)
  have c270 : Covered (1 <<< 270) :=
    drift 270 164 163 30058 22899 218 1582 ⟨(-2,-2),(-2,-2),(-186,-163),(27,-67)⟩ (by decide +kernel)
  have c336 : Covered (1 <<< 336) :=
    hit 336 59 59 1200 1097 537 (by decide +kernel)
  have c335 : Covered (1 <<< 335) :=
    hit 335 59 59 1318 1097 562 (by decide +kernel)
  have c334 : Covered (1 <<< 334) :=
    hit 334 61 61 1486 1135 859 (by decide +kernel)
  have c333 : Covered (1 <<< 333) :=
    hit 333 59 59 1554 1097 503 (by decide +kernel)
  have c332 : Covered (1 <<< 332) :=
    hit 332 53 54 1505 980 478 (by decide +kernel)
  have c331 : Covered (1 <<< 331) :=
    hit 331 64 64 1940 1187 1068 (by decide +kernel)
  have c330 : Covered (1 <<< 330) :=
    hit 330 107 106 4857 3388 7571 (by decide +kernel)
  have c329 : Covered (1 <<< 329) :=
    hit 329 71 71 2651 1530 3366 (by decide +kernel)
  have c328 : Covered (1 <<< 328) :=
    hit 328 75 76 3554 2201 4307 (by decide +kernel)
  have c327 : Covered (1 <<< 327) :=
    hit 327 66 67 2600 1275 1219 (by decide +kernel)
  have c326 : Covered (1 <<< 326) :=
    drift 326 130 129 5388 2565 390 1768 ⟨(2,2),(2,2),(36,20),(369,328)⟩ (by decide +kernel)
  have c325 : Covered (1 <<< 325) :=
    hit 325 92 92 6659 4466 8914 (by decide +kernel)
  have c324 : Covered (1 <<< 324) :=
    hit 324 152 151 9171 5260 8680 (by decide +kernel)
  have c323 : Covered (1 <<< 323) :=
    hit 323 154 153 9599 5330 13857 (by decide +kernel)
  have c322 : Covered (1 <<< 322) :=
    hit 322 81 81 4806 2391 5447 (by decide +kernel)
  have c321 : Covered (1 <<< 321) :=
    hit 321 76 76 4884 2467 2874 (by decide +kernel)
  have c320 : Covered (1 <<< 320) :=
    hit 320 93 93 6449 3302 15641 (by decide +kernel)
  have c319 : Covered (1 <<< 319) :=
    hit 319 85 85 5556 2511 5910 (by decide +kernel)
  have c318 : Covered (1 <<< 318) :=
    hit 318 160 159 11878 5851 12057 (by decide +kernel)
  have c317 : Covered (1 <<< 317) :=
    hit 317 162 161 24346 17921 8688 (by decide +kernel)
  have c316 : Covered (1 <<< 316) :=
    drift 316 164 163 23006 16175 175 1399 ⟨(-2,-2),(2,-2),(-144,-121),(17,-65)⟩ (by decide +kernel)
  have c315 : Covered (1 <<< 315) :=
    drift 315 130 130 10213 4508 113 1011 ⟨(-2,-2),(-2,-2),(-54,-31),(-3,-38)⟩ (by decide +kernel)
  have c381 : Covered (1 <<< 381) :=
    hit 381 61 61 1240 1135 497 (by decide +kernel)
  have c380 : Covered (1 <<< 380) :=
    hit 380 73 73 2357 2082 1750 (by decide +kernel)
  have c379 : Covered (1 <<< 379) :=
    hit 379 61 61 1484 1135 500 (by decide +kernel)
  have c378 : Covered (1 <<< 378) :=
    hit 378 57 58 1503 1056 472 (by decide +kernel)
  have c377 : Covered (1 <<< 377) :=
    hit 377 69 69 2576 1903 1592 (by decide +kernel)
  have c376 : Covered (1 <<< 376) :=
    hit 376 83 83 3188 2209 4358 (by decide +kernel)
  have c375 : Covered (1 <<< 375) :=
    hit 375 91 91 3034 1777 3114 (by decide +kernel)
  have c374 : Covered (1 <<< 374) :=
    hit 374 71 72 2577 1442 1987 (by decide +kernel)
  have c373 : Covered (1 <<< 373) :=
    hit 373 121 120 22315 20172 11018 (by decide +kernel)
  have c372 : Covered (1 <<< 372) :=
    hit 372 77 77 3254 1731 2381 (by decide +kernel)
  have c371 : Covered (1 <<< 371) :=
    hit 371 146 147 7511 4294 16804 (by decide +kernel)
  have c370 : Covered (1 <<< 370) :=
    hit 370 72 72 3188 1477 3371 (by decide +kernel)
  have c369 : Covered (1 <<< 369) :=
    hit 369 154 153 9291 5330 9236 (by decide +kernel)
  have c368 : Covered (1 <<< 368) :=
    hit 368 128 127 7454 3915 6508 (by decide +kernel)
  have c367 : Covered (1 <<< 367) :=
    hit 367 96 97 6288 3395 9151 (by decide +kernel)
  have c366 : Covered (1 <<< 366) :=
    hit 366 76 76 4656 2241 2752 (by decide +kernel)
  have c365 : Covered (1 <<< 365) :=
    drift 365 175 174 11617 5718 237 1894 ⟨(2,2),(-2,-2),(169,150),(-1,-20)⟩ (by decide +kernel)
  have c364 : Covered (1 <<< 364) :=
    drift 364 186 185 67970 61327 413 2664 ⟨(-2,-2),(-2,-2),(-32,28),(-361,-345)⟩ (by decide +kernel)
  have c363 : Covered (1 <<< 363) :=
    hit 363 105 105 7599 3626 14247 (by decide +kernel)
  have c362 : Covered (1 <<< 362) :=
    drift 362 96 96 7141 3318 109 852 ⟨(-2,-2),(2,2),(-18,5),(30,-13)⟩ (by decide +kernel)
  have c361 : Covered (1 <<< 361) :=
    hit 361 167 167 14136 7139 7110 (by decide +kernel)
  have c360 : Covered (1 <<< 360) :=
    drift 360 132 132 10369 4578 113 1011 ⟨(-2,-2),(-2,-2),(-54,-31),(-1,-38)⟩ (by decide +kernel)
  have c426 : Covered (1 <<< 426) :=
    hit 426 103 104 26828 26639 8271 (by decide +kernel)
  have c425 : Covered (1 <<< 425) :=
    hit 425 197 198 53334 52561 13158 (by decide +kernel)
  have c424 : Covered (1 <<< 424) :=
    hit 424 63 63 1532 1173 529 (by decide +kernel)
  have c423 : Covered (1 <<< 423) :=
    hit 423 74 74 2391 1818 2164 (by decide +kernel)
  have c422 : Covered (1 <<< 422) :=
    drift 422 110 109 4762 3691 150 740 ⟨(2,2),(-2,-2),(92,85),(2,-23)⟩ (by decide +kernel)
  have c421 : Covered (1 <<< 421) :=
    hit 421 73 73 2285 1428 2112 (by decide +kernel)
  have c420 : Covered (1 <<< 420) :=
    hit 420 80 81 2741 1626 1711 (by decide +kernel)
  have c419 : Covered (1 <<< 419) :=
    hit 419 71 71 2505 1388 2165 (by decide +kernel)
  have c418 : Covered (1 <<< 418) :=
    drift 418 77 78 9962 8577 169 709 ⟨(-2,2),(2,-2),(-7,22),(117,-112)⟩ (by decide +kernel)
  have c417 : Covered (1 <<< 417) :=
    hit 417 72 72 3981 2560 2558 (by decide +kernel)
  have c416 : Covered (1 <<< 416) :=
    hit 416 73 74 3094 1485 2087 (by decide +kernel)
  have c415 : Covered (1 <<< 415) :=
    hit 415 78 78 4154 2301 3178 (by decide +kernel)
  have c414 : Covered (1 <<< 414) :=
    hit 414 78 78 4310 2301 3127 (by decide +kernel)
  have c413 : Covered (1 <<< 413) :=
    hit 413 166 165 10351 5750 11234 (by decide +kernel)
  have c412 : Covered (1 <<< 412) :=
    hit 412 88 88 5748 3127 5261 (by decide +kernel)
  have c411 : Covered (1 <<< 411) :=
    hit 411 80 80 5140 2599 2874 (by decide +kernel)
  have c410 : Covered (1 <<< 410) :=
    drift 410 114 115 7585 3694 186 1211 ⟨(-2,-2),(-2,2),(1,-39),(-87,100)⟩ (by decide +kernel)
  have c409 : Covered (1 <<< 409) :=
    hit 409 90 90 5882 2661 5323 (by decide +kernel)
  have c408 : Covered (1 <<< 408) :=
    hit 408 110 110 8608 4447 10954 (by decide +kernel)
  have c407 : Covered (1 <<< 407) :=
    drift 407 168 168 14555 7854 130 1157 ⟨(-2,-2),(-2,2),(-88,-65),(-5,25)⟩ (by decide +kernel)
  have c406 : Covered (1 <<< 406) :=
    drift 406 168 167 18862 11867 147 1276 ⟨(-2,-2),(-2,-2),(-116,-93),(37,-60)⟩ (by decide +kernel)
  have c405 : Covered (1 <<< 405) :=
    drift 405 134 134 10525 4648 113 1011 ⟨(-2,-2),(-2,-2),(-54,-31),(1,-38)⟩ (by decide +kernel)
  have c471 : Covered (1 <<< 471) :=
    hit 471 73 73 1553 1428 1270 (by decide +kernel)
  have c470 : Covered (1 <<< 470) :=
    hit 470 70 70 1910 1651 1096 (by decide +kernel)
  have c469 : Covered (1 <<< 469) :=
    hit 469 129 128 5211 4464 9948 (by decide +kernel)
  have c468 : Covered (1 <<< 468) :=
    hit 468 83 83 2759 2116 2366 (by decide +kernel)
  have c467 : Covered (1 <<< 467) :=
    hit 467 76 76 2300 1561 2079 (by decide +kernel)
  have c466 : Covered (1 <<< 466) :=
    hit 466 73 73 2429 1574 1759 (by decide +kernel)
  have c465 : Covered (1 <<< 465) :=
    hit 465 73 74 2431 1416 2399 (by decide +kernel)
  have c464 : Covered (1 <<< 464) :=
    hit 464 67 68 2366 1299 1149 (by decide +kernel)
  have c463 : Covered (1 <<< 463) :=
    hit 463 79 79 3340 1939 2988 (by decide +kernel)
  have c462 : Covered (1 <<< 462) :=
    hit 462 78 78 3530 1991 2396 (by decide +kernel)
  have c461 : Covered (1 <<< 461) :=
    hit 461 78 78 3686 1991 2455 (by decide +kernel)
  have c460 : Covered (1 <<< 460) :=
    hit 460 78 78 3764 1913 2430 (by decide +kernel)
  have c459 : Covered (1 <<< 459) :=
    hit 459 166 165 10019 5750 11039 (by decide +kernel)
  have c458 : Covered (1 <<< 458) :=
    hit 458 81 81 5367 3120 4307 (by decide +kernel)
  have c457 : Covered (1 <<< 457) :=
    hit 457 79 79 4681 2332 2716 (by decide +kernel)
  have c456 : Covered (1 <<< 456) :=
    drift 456 154 153 81197 76322 558 3056 ⟨(-2,-2),(-2,-2),(-423,-507),(-17,-20)⟩ (by decide +kernel)
  have c455 : Covered (1 <<< 455) :=
    hit 455 151 150 11519 6440 14387 (by decide +kernel)
  have c454 : Covered (1 <<< 454) :=
    hit 454 88 88 5748 2601 4248 (by decide +kernel)
  have c453 : Covered (1 <<< 453) :=
    hit 453 108 109 8474 4353 10937 (by decide +kernel)
  have c452 : Covered (1 <<< 452) :=
    hit 452 98 98 7476 3577 14846 (by decide +kernel)
  have c451 : Covered (1 <<< 451) :=
    drift 451 176 176 15953 8582 134 1181 ⟨(-2,-2),(-2,2),(-94,-71),(-5,25)⟩ (by decide +kernel)
  have c450 : Covered (1 <<< 450) :=
    drift 450 136 136 10681 4718 113 1008 ⟨(-2,-2),(-2,-2),(-54,-31),(3,-38)⟩ (by decide +kernel)
  have c516 : Covered (1 <<< 516) :=
    drift 516 99 100 3103 2926 154 697 ⟨(-2,2),(-2,2),(-93,103),(-17,11)⟩ (by decide +kernel)
  have c515 : Covered (1 <<< 515) :=
    hit 515 87 87 2551 2226 5045 (by decide +kernel)
  have c514 : Covered (1 <<< 514) :=
    hit 514 75 75 2045 1618 1767 (by decide +kernel)
  have c513 : Covered (1 <<< 513) :=
    hit 513 75 75 2045 1468 1564 (by decide +kernel)
  have c512 : Covered (1 <<< 512) :=
    hit 512 75 75 2345 1618 1702 (by decide +kernel)
  have c511 : Covered (1 <<< 511) :=
    hit 511 76 76 2377 1488 1515 (by decide +kernel)
  have c510 : Covered (1 <<< 510) :=
    hit 510 94 94 4449 3156 5656 (by decide +kernel)
  have c509 : Covered (1 <<< 509) :=
    hit 509 72 73 2541 1396 1360 (by decide +kernel)
  have c508 : Covered (1 <<< 508) :=
    hit 508 77 77 2946 1583 2113 (by decide +kernel)
  have c507 : Covered (1 <<< 507) :=
    hit 507 114 114 6537 4280 14798 (by decide +kernel)
  have c506 : Covered (1 <<< 506) :=
    hit 506 87 87 5765 3874 7156 (by decide +kernel)
  have c505 : Covered (1 <<< 505) :=
    drift 505 97 97 8762 6457 131 1064 ⟨(-2,2),(-2,-2),(-3,20),(15,-69)⟩ (by decide +kernel)
  have c504 : Covered (1 <<< 504) :=
    hit 504 76 77 4588 2609 3090 (by decide +kernel)
  have c503 : Covered (1 <<< 503) :=
    drift 503 101 102 25197 22364 280 1390 ⟨(2,-2),(-2,-2),(232,-230),(-15,-10)⟩ (by decide +kernel)
  have c502 : Covered (1 <<< 502) :=
    drift 502 160 159 10758 6011 232 1507 ⟨(2,2),(2,-2),(159,144),(47,-50)⟩ (by decide +kernel)
  have c501 : Covered (1 <<< 501) :=
    hit 501 82 82 5022 2421 2764 (by decide +kernel)
  have c500 : Covered (1 <<< 500) :=
    drift 500 308 309 166876 156393 584 4238 ⟨(-2,2),(2,-2),(-10,25),(297,-522)⟩ (by decide +kernel)
  have c499 : Covered (1 <<< 499) :=
    hit 499 90 90 5878 2661 4567 (by decide +kernel)
  have a498_0 : Reached 498 221 220 20176 0 ⟨0,20176,11839,0,0⟩ := beginAt 498 221 220 20176 11839 (by decide +kernel)
  have a498_1 : Reached 498 221 220 20176 2525 m498_1 := more a498_0 2525 m498_1 (by decide +kernel)
  have c498 : Covered (1 <<< 498) :=
    endAt a498_1 2525 959 ⟨(2,2),(2,2),(953,847),(53,-14)⟩ (by unfold Travelling.Grid.ok; decide +kernel) (by decide +kernel)
  have c497 : Covered (1 <<< 497) :=
    hit 497 93 93 6910 3213 5761 (by decide +kernel)
  have c496 : Covered (1 <<< 496) :=
    drift 496 172 171 15526 8367 125 1182 ⟨(-2,-2),(2,2),(-94,-71),(34,-9)⟩ (by decide +kernel)
  have c495 : Covered (1 <<< 495) :=
    drift 495 174 173 89134 81545 547 3054 ⟨(2,2),(-2,-2),(41,-51),(-519,-492)⟩ (by decide +kernel)
  have c561 : Covered (1 <<< 561) :=
    drift 561 140 141 24128 23871 214 1299 ⟨(2,-2),(-2,2),(205,-153),(6,18)⟩ (by decide +kernel)
  have c560 : Covered (1 <<< 560) :=
    hit 560 85 85 2315 2000 2583 (by decide +kernel)
  have c559 : Covered (1 <<< 559) :=
    hit 559 77 77 1945 1508 1631 (by decide +kernel)
  have c558 : Covered (1 <<< 558) :=
    hit 558 129 128 7154 6155 12863 (by decide +kernel)
  have c557 : Covered (1 <<< 557) :=
    hit 557 77 77 2253 1508 1468 (by decide +kernel)
  have c556 : Covered (1 <<< 556) :=
    drift 556 130 129 5896 4373 241 1405 ⟨(-2,2),(2,2),(-19,4),(219,175)⟩ (by decide +kernel)
  have c555 : Covered (1 <<< 555) :=
    drift 555 114 114 6317 4746 117 1443 ⟨(2,-2),(-2,2),(-15,-38),(5,42)⟩ (by decide +kernel)
  have c554 : Covered (1 <<< 554) :=
    hit 554 79 79 3575 2336 2149 (by decide +kernel)
  have c553 : Covered (1 <<< 553) :=
    hit 553 82 82 4038 2587 3032 (by decide +kernel)
  have c552 : Covered (1 <<< 552) :=
    hit 552 89 89 4386 2631 5379 (by decide +kernel)
  have c551 : Covered (1 <<< 551) :=
    hit 551 81 82 4156 2377 3367 (by decide +kernel)
  have c550 : Covered (1 <<< 550) :=
    hit 550 79 80 3975 2080 2581 (by decide +kernel)
  have c549 : Covered (1 <<< 549) :=
    hit 549 77 78 4264 2261 3267 (by decide +kernel)
  have c548 : Covered (1 <<< 548) :=
    drift 548 153 152 24680 20449 197 1392 ⟨(2,-2),(-2,-2),(44,-37),(-141,-140)⟩ (by decide +kernel)
  have c547 : Covered (1 <<< 547) :=
    drift 547 176 175 46699 41474 299 1830 ⟨(-2,-2),(2,2),(-187,-246),(18,-7)⟩ (by decide +kernel)
  have c546 : Covered (1 <<< 546) :=
    hit 546 98 98 6012 2901 4489 (by decide +kernel)
  have c545 : Covered (1 <<< 545) :=
    hit 545 146 146 10695 5756 26843 (by decide +kernel)
  have c544 : Covered (1 <<< 544) :=
    hit 544 104 105 6811 3056 6386 (by decide +kernel)
  have c543 : Covered (1 <<< 543) :=
    hit 543 177 176 13490 6827 18599 (by decide +kernel)
  have c542 : Covered (1 <<< 542) :=
    drift 542 104 105 11389 7214 142 1488 ⟨(2,-2),(2,2),(82,-90),(29,-2)⟩ (by decide +kernel)
  have c541 : Covered (1 <<< 541) :=
    hit 541 158 158 12092 5481 6584 (by decide +kernel)
  have c540 : Covered (1 <<< 540) :=
    drift 540 102 102 7991 3528 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(7,-38)⟩ (by decide +kernel)
  have c606 : Covered (1 <<< 606) :=
    hit 606 79 79 2153 2022 2003 (by decide +kernel)
  have c605 : Covered (1 <<< 605) :=
    hit 605 307 307 34711 33510 11518 (by decide +kernel)
  have c604 : Covered (1 <<< 604) :=
    hit 604 88 88 2931 2430 2843 (by decide +kernel)
  have c603 : Covered (1 <<< 603) :=
    hit 603 92 92 3796 3087 3576 (by decide +kernel)
  have c602 : Covered (1 <<< 602) :=
    hit 602 86 86 2605 1772 3986 (by decide +kernel)
  have c601 : Covered (1 <<< 601) :=
    hit 601 91 91 4392 3327 3754 (by decide +kernel)
  have c600 : Covered (1 <<< 600) :=
    hit 600 103 103 5386 3971 6822 (by decide +kernel)
  have c599 : Covered (1 <<< 599) :=
    hit 599 84 85 3721 2388 2666 (by decide +kernel)
  have c598 : Covered (1 <<< 598) :=
    hit 598 82 83 3797 2330 2663 (by decide +kernel)
  have c597 : Covered (1 <<< 597) :=
    hit 597 88 88 4332 2599 4537 (by decide +kernel)
  have c596 : Covered (1 <<< 596) :=
    hit 596 93 94 4783 2742 6827 (by decide +kernel)
  have c595 : Covered (1 <<< 595) :=
    hit 595 76 77 4053 2232 2693 (by decide +kernel)
  have c594 : Covered (1 <<< 594) :=
    hit 594 79 80 4370 2317 2751 (by decide +kernel)
  have c593 : Covered (1 <<< 593) :=
    hit 593 86 87 4940 2531 5278 (by decide +kernel)
  have c592 : Covered (1 <<< 592) :=
    hit 592 78 79 4630 2287 2768 (by decide +kernel)
  have c591 : Covered (1 <<< 591) :=
    hit 591 190 189 13351 7330 20877 (by decide +kernel)
  have c590 : Covered (1 <<< 590) :=
    hit 590 167 166 32447 26830 12920 (by decide +kernel)
  have c589 : Covered (1 <<< 589) :=
    hit 589 87 88 5689 2548 4656 (by decide +kernel)
  have c588 : Covered (1 <<< 588) :=
    hit 588 194 193 16334 9027 12669 (by decide +kernel)
  have c587 : Covered (1 <<< 587) :=
    drift 587 131 132 9777 4524 109 1352 ⟨(-2,-2),(2,-2),(-42,-18),(61,-51)⟩ (by decide +kernel)
  have c586 : Covered (1 <<< 586) :=
    drift 586 176 175 15182 7859 121 1164 ⟨(-2,-2),(2,2),(-90,-67),(47,-20)⟩ (by decide +kernel)
  have c585 : Covered (1 <<< 585) :=
    drift 585 142 142 11149 4928 113 1010 ⟨(-2,-2),(-2,-2),(-54,-31),(9,-38)⟩ (by decide +kernel)
  have c651 : Covered (1 <<< 651) :=
    hit 651 92 92 2876 2721 3445 (by decide +kernel)
  have c650 : Covered (1 <<< 650) :=
    hit 650 89 89 3584 3257 4764 (by decide +kernel)
  have c649 : Covered (1 <<< 649) :=
    hit 649 88 88 3364 2865 3071 (by decide +kernel)
  have c648 : Covered (1 <<< 648) :=
    hit 648 100 100 6324 5553 10886 (by decide +kernel)
  have c647 : Covered (1 <<< 647) :=
    hit 647 88 88 3808 2957 3419 (by decide +kernel)
  have c646 : Covered (1 <<< 646) :=
    drift 646 150 149 6953 5194 139 1208 ⟨(2,2),(-2,2),(122,72),(-7,23)⟩ (by decide +kernel)
  have c645 : Covered (1 <<< 645) :=
    drift 645 205 204 68734 65907 551 6056 ⟨(2,2),(2,2),(249,196),(83,-42)⟩ (by decide +kernel)
  have c644 : Covered (1 <<< 644) :=
    hit 644 86 87 3809 2446 2666 (by decide +kernel)
  have c643 : Covered (1 <<< 643) :=
    hit 643 84 85 3973 2472 3184 (by decide +kernel)
  have c642 : Covered (1 <<< 642) :=
    drift 642 161 160 43851 40680 306 1779 ⟨(-2,-2),(2,2),(-206,-253),(24,-1)⟩ (by decide +kernel)
  have c641 : Covered (1 <<< 641) :=
    hit 641 91 91 5571 3598 5636 (by decide +kernel)
  have c640 : Covered (1 <<< 640) :=
    drift 640 117 118 44632 41829 419 2246 ⟨(2,-2),(2,-2),(11,-46),(373,-362)⟩ (by decide +kernel)
  have c639 : Covered (1 <<< 639) :=
    drift 639 167 166 45650 41363 307 1763 ⟨(-2,-2),(2,2),(-200,-253),(18,-7)⟩ (by decide +kernel)
  have c638 : Covered (1 <<< 638) :=
    hit 638 78 79 4475 2292 3786 (by decide +kernel)
  have c637 : Covered (1 <<< 637) :=
    hit 637 82 83 5118 2657 4345 (by decide +kernel)
  have c636 : Covered (1 <<< 636) :=
    drift 636 183 182 65201 59406 411 2761 ⟨(-2,-2),(2,-2),(-291,-336),(54,-52)⟩ (by decide +kernel)
  have c635 : Covered (1 <<< 635) :=
    hit 635 99 99 6268 2931 10691 (by decide +kernel)
  have c634 : Covered (1 <<< 634) :=
    hit 634 86 87 5623 2520 4545 (by decide +kernel)
  have c633 : Covered (1 <<< 633) :=
    hit 633 149 149 10799 5166 6169 (by decide +kernel)
  have c632 : Covered (1 <<< 632) :=
    hit 632 92 93 6852 3161 8024 (by decide +kernel)
  have c631 : Covered (1 <<< 631) :=
    hit 631 178 177 28170 20765 9603 (by decide +kernel)
  have c630 : Covered (1 <<< 630) :=
    drift 630 98 99 7694 3367 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(11,-38)⟩ (by decide +kernel)
  have c696 : Covered (1 <<< 696) :=
    hit 696 90 90 2990 2841 5097 (by decide +kernel)
  have c695 : Covered (1 <<< 695) :=
    hit 695 90 90 2990 2661 2863 (by decide +kernel)
  have c694 : Covered (1 <<< 694) :=
    hit 694 90 90 3170 2661 3001 (by decide +kernel)
  have c693 : Covered (1 <<< 693) :=
    hit 693 90 90 3350 2661 2863 (by decide +kernel)
  have c692 : Covered (1 <<< 692) :=
    hit 692 90 90 3530 2661 3565 (by decide +kernel)
  have c691 : Covered (1 <<< 691) :=
    hit 691 90 90 3710 2661 2899 (by decide +kernel)
  have c690 : Covered (1 <<< 690) :=
    hit 690 90 90 3890 2661 3049 (by decide +kernel)
  have c689 : Covered (1 <<< 689) :=
    hit 689 317 316 28747 23722 15851 (by decide +kernel)
  have c688 : Covered (1 <<< 688) :=
    drift 688 161 160 44012 41163 307 1789 ⟨(-2,-2),(2,2),(-206,-253),(26,1)⟩ (by decide +kernel)
  have c687 : Covered (1 <<< 687) :=
    hit 687 84 85 4141 2472 2998 (by decide +kernel)
  have c686 : Covered (1 <<< 686) :=
    drift 686 165 164 45104 41527 307 1780 ⟨(-2,-2),(2,2),(-202,-253),(22,-3)⟩ (by decide +kernel)
  have c685 : Covered (1 <<< 685) :=
    hit 685 91 92 4859 2682 3897 (by decide +kernel)
  have c684 : Covered (1 <<< 684) :=
    drift 684 84 85 4651 2472 212 1200 ⟨(2,-2),(-2,2),(29,-34),(-122,138)⟩ (by decide +kernel)
  have c683 : Covered (1 <<< 683) :=
    drift 683 155 156 8880 4543 172 1991 ⟨(2,2),(-2,2),(57,29),(-88,95)⟩ (by decide +kernel)
  have c682 : Covered (1 <<< 682) :=
    drift 682 168 167 14326 9347 120 1130 ⟨(-2,-2),(-2,-2),(-88,-65),(49,-48)⟩ (by decide +kernel)
  have c681 : Covered (1 <<< 681) :=
    drift 681 155 154 17709 12812 150 1373 ⟨(2,2),(-2,-2),(22,14),(-96,-94)⟩ (by decide +kernel)
  have c680 : Covered (1 <<< 680) :=
    hit 680 84 85 5748 2889 4866 (by decide +kernel)
  have c679 : Covered (1 <<< 679) :=
    hit 679 86 87 6058 2957 5318 (by decide +kernel)
  have c678 : Covered (1 <<< 678) :=
    drift 678 91 92 19150 15685 245 1529 ⟨(2,-2),(2,2),(179,-191),(28,-1)⟩ (by decide +kernel)
  have c677 : Covered (1 <<< 677) :=
    drift 677 104 105 9416 5247 125 1065 ⟨(-2,-2),(-2,-2),(-18,6),(37,-70)⟩ (by decide +kernel)
  have c676 : Covered (1 <<< 676) :=
    drift 676 94 95 7190 3231 111 849 ⟨(-2,-2),(-2,-2),(-18,6),(13,-36)⟩ (by decide +kernel)
  have c675 : Covered (1 <<< 675) :=
    drift 675 96 97 7536 3299 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(13,-38)⟩ (by decide +kernel)
  have c741 : Covered (1 <<< 741) :=
    hit 741 99 99 3096 2931 3657 (by decide +kernel)
  have c740 : Covered (1 <<< 740) :=
    hit 740 149 148 80519 79960 18264 (by decide +kernel)
  have c739 : Covered (1 <<< 739) :=
    hit 739 95 95 3348 2811 3221 (by decide +kernel)
  have c738 : Covered (1 <<< 738) :=
    hit 738 153 152 49478 48295 18034 (by decide +kernel)
  have c737 : Covered (1 <<< 737) :=
    drift 737 163 162 51893 50306 352 2045 ⟨(-2,-2),(2,2),(-258,-299),(61,-12)⟩ (by decide +kernel)
  have c736 : Covered (1 <<< 736) :=
    hit 736 157 156 46374 44535 11972 (by decide +kernel)
  have c735 : Covered (1 <<< 735) :=
    drift 735 167 166 53499 51208 354 2024 ⟨(-2,-2),(2,2),(-256,-300),(62,-15)⟩ (by decide +kernel)
  have c734 : Covered (1 <<< 734) :=
    drift 734 161 160 43851 41324 306 1809 ⟨(-2,-2),(2,2),(-206,-253),(28,3)⟩ (by decide +kernel)
  have c733 : Covered (1 <<< 733) :=
    hit 733 171 170 8950 5923 14938 (by decide +kernel)
  have c732 : Covered (1 <<< 732) :=
    drift 732 165 164 45104 41857 307 1790 ⟨(-2,-2),(2,2),(-202,-253),(24,-1)⟩ (by decide +kernel)
  have c731 : Covered (1 <<< 731) :=
    hit 731 92 93 4725 2712 5180 (by decide +kernel)
  have c730 : Covered (1 <<< 730) :=
    hit 730 99 99 5274 2931 7086 (by decide +kernel)
  have c729 : Covered (1 <<< 729) :=
    hit 729 82 83 4537 2412 3700 (by decide +kernel)
  have c728 : Covered (1 <<< 728) :=
    hit 728 108 109 6211 3192 9135 (by decide +kernel)
  have c727 : Covered (1 <<< 727) :=
    hit 727 158 158 9349 4642 10029 (by decide +kernel)
  have c726 : Covered (1 <<< 726) :=
    hit 726 115 115 7618 3971 10202 (by decide +kernel)
  have c725 : Covered (1 <<< 725) :=
    hit 725 136 136 15293 10702 8756 (by decide +kernel)
  have c724 : Covered (1 <<< 724) :=
    drift 724 176 175 50382 44115 321 2043 ⟨(-2,-2),(-2,-2),(-288,-265),(51,-54)⟩ (by decide +kernel)
  have c723 : Covered (1 <<< 723) :=
    hit 723 86 87 6230 2957 5536 (by decide +kernel)
  have c722 : Covered (1 <<< 722) :=
    drift 722 180 179 19126 11999 141 1277 ⟨(-2,-2),(-2,-2),(-110,-86),(51,-58)⟩ (by decide +kernel)
  have c721 : Covered (1 <<< 721) :=
    drift 721 92 93 7036 3163 111 862 ⟨(-2,-2),(-2,-2),(-20,3),(15,-36)⟩ (by decide +kernel)
  have c720 : Covered (1 <<< 720) :=
    drift 720 94 95 7378 3231 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(15,-38)⟩ (by decide +kernel)
  have c786 : Covered (1 <<< 786) :=
    hit 786 101 101 3158 2991 4001 (by decide +kernel)
  have c785 : Covered (1 <<< 785) :=
    hit 785 134 133 4464 3967 8607 (by decide +kernel)
  have c784 : Covered (1 <<< 784) :=
    hit 784 103 104 3631 3042 7352 (by decide +kernel)
  have c783 : Covered (1 <<< 783) :=
    hit 783 101 101 3764 2991 3852 (by decide +kernel)
  have c782 : Covered (1 <<< 782) :=
    hit 782 100 101 3927 2952 3873 (by decide +kernel)
  have c781 : Covered (1 <<< 781) :=
    hit 781 96 97 3961 2832 3618 (by decide +kernel)
  have c780 : Covered (1 <<< 780) :=
    hit 780 96 97 4155 2832 3931 (by decide +kernel)
  have c779 : Covered (1 <<< 779) :=
    hit 779 92 93 4165 2712 3773 (by decide +kernel)
  have c778 : Covered (1 <<< 778) :=
    hit 778 92 93 4351 2712 3919 (by decide +kernel)
  have c777 : Covered (1 <<< 777) :=
    hit 777 88 89 4337 2592 3364 (by decide +kernel)
  have c776 : Covered (1 <<< 776) :=
    hit 776 86 87 4411 2532 3109 (by decide +kernel)
  have c775 : Covered (1 <<< 775) :=
    hit 775 96 97 5125 2832 13775 (by decide +kernel)
  have c774 : Covered (1 <<< 774) :=
    hit 774 255 256 14064 7443 24566 (by decide +kernel)
  have c773 : Covered (1 <<< 773) :=
    drift 773 170 169 15686 10989 127 1278 ⟨(-2,-2),(-2,-2),(-94,-71),(53,-46)⟩ (by decide +kernel)
  have c772 : Covered (1 <<< 772) :=
    hit 772 78 79 4627 2292 3605 (by decide +kernel)
  have c771 : Covered (1 <<< 771) :=
    hit 771 84 85 5577 2892 4877 (by decide +kernel)
  have c770 : Covered (1 <<< 770) :=
    hit 770 90 91 6153 3094 5415 (by decide +kernel)
  have c769 : Covered (1 <<< 769) :=
    drift 769 312 312 24491 13294 236 3593 ⟨(2,2),(-2,-2),(139,97),(-9,-26)⟩ (by decide +kernel)
  have c768 : Covered (1 <<< 768) :=
    drift 768 180 179 19126 12359 141 1296 ⟨(-2,-2),(-2,-2),(-110,-87),(53,-56)⟩ (by decide +kernel)
  have c767 : Covered (1 <<< 767) :=
    hit 767 182 181 34990 27785 9797 (by decide +kernel)
  have c766 : Covered (1 <<< 766) :=
    hit 766 95 96 7267 3270 5322 (by decide +kernel)
  have c765 : Covered (1 <<< 765) :=
    drift 765 92 93 7220 3163 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(17,-38)⟩ (by decide +kernel)
  have c831 : Covered (1 <<< 831) :=
    hit 831 100 100 3224 3061 3284 (by decide +kernel)
  have c830 : Covered (1 <<< 830) :=
    drift 830 223 222 46282 45431 273 1901 ⟨(-2,2),(-2,2),(-212,-178),(-49,46)⟩ (by decide +kernel)
  have c829 : Covered (1 <<< 829) :=
    drift 829 138 138 6131 5340 79 924 ⟨(-2,-2),(-2,-2),(-40,-17),(55,-24)⟩ (by decide +kernel)
  have c828 : Covered (1 <<< 828) :=
    hit 828 134 134 4985 3950 9351 (by decide +kernel)
  have c827 : Covered (1 <<< 827) :=
    hit 827 100 101 4225 3252 4242 (by decide +kernel)
  have c826 : Covered (1 <<< 826) :=
    hit 826 104 104 4292 3081 4176 (by decide +kernel)
  have c825 : Covered (1 <<< 825) :=
    hit 825 168 167 7456 5155 15593 (by decide +kernel)
  have c824 : Covered (1 <<< 824) :=
    hit 824 103 103 4662 3051 7665 (by decide +kernel)
  have c823 : Covered (1 <<< 823) :=
    hit 823 92 93 4349 2712 3284 (by decide +kernel)
  have c822 : Covered (1 <<< 822) :=
    hit 822 90 91 4435 2652 3462 (by decide +kernel)
  have c821 : Covered (1 <<< 821) :=
    hit 821 103 103 5280 3051 8535 (by decide +kernel)
  have c820 : Covered (1 <<< 820) :=
    hit 820 86 87 4583 2532 3240 (by decide +kernel)
  have c819 : Covered (1 <<< 819) :=
    hit 819 92 93 5093 2712 5014 (by decide +kernel)
  have c818 : Covered (1 <<< 818) :=
    drift 818 141 141 8064 4153 161 1609 ⟨(-2,-2),(2,2),(14,-28),(94,82)⟩ (by decide +kernel)
  have c817 : Covered (1 <<< 817) :=
    hit 817 88 89 5665 3032 4894 (by decide +kernel)
  have c816 : Covered (1 <<< 816) :=
    hit 816 86 87 5709 2962 5010 (by decide +kernel)
  have c815 : Covered (1 <<< 815) :=
    hit 815 84 85 5745 2892 5263 (by decide +kernel)
  have c814 : Covered (1 <<< 814) :=
    drift 814 180 179 18406 11999 137 1270 ⟨(-2,-2),(-2,-2),(-104,-81),(55,-54)⟩ (by decide +kernel)
  have c813 : Covered (1 <<< 813) :=
    hit 813 182 181 17882 11041 7326 (by decide +kernel)
  have c812 : Covered (1 <<< 812) :=
    drift 812 177 177 13904 6861 113 1119 ⟨(-2,-2),(-2,-2),(-80,-56),(55,-58)⟩ (by decide +kernel)
  have c811 : Covered (1 <<< 811) :=
    drift 811 88 89 6728 3027 111 849 ⟨(-2,-2),(-2,-2),(-18,6),(19,-36)⟩ (by decide +kernel)
  have c810 : Covered (1 <<< 810) :=
    drift 810 90 91 7062 3095 113 849 ⟨(-2,-2),(-2,-2),(-18,6),(19,-38)⟩ (by decide +kernel)
  have c876 : Covered (1 <<< 876) :=
    hit 876 106 106 3738 3565 8764 (by decide +kernel)
  have c875 : Covered (1 <<< 875) :=
    hit 875 106 106 3526 3141 4338 (by decide +kernel)
  have c874 : Covered (1 <<< 874) :=
    hit 874 136 135 4934 4163 9020 (by decide +kernel)
  have c873 : Covered (1 <<< 873) :=
    hit 873 106 106 4268 3459 5494 (by decide +kernel)
  have c872 : Covered (1 <<< 872) :=
    hit 872 160 159 85486 83935 18524 (by decide +kernel)
  have c871 : Covered (1 <<< 871) :=
    hit 871 106 106 4374 3141 4440 (by decide +kernel)
  have c870 : Covered (1 <<< 870) :=
    hit 870 101 102 4371 2982 4527 (by decide +kernel)
  have c869 : Covered (1 <<< 869) :=
    hit 869 111 111 5028 3291 4905 (by decide +kernel)
  have c868 : Covered (1 <<< 868) :=
    hit 868 149 150 37001 34340 29926 (by decide +kernel)
  have c867 : Covered (1 <<< 867) :=
    hit 867 105 105 5172 3111 8662 (by decide +kernel)
  have c866 : Covered (1 <<< 866) :=
    hit 866 111 111 5694 3291 12990 (by decide +kernel)
  have c865 : Covered (1 <<< 865) :=
    hit 865 104 105 5553 3072 5865 (by decide +kernel)
  have c864 : Covered (1 <<< 864) :=
    hit 864 146 146 8057 4300 10566 (by decide +kernel)
  have c863 : Covered (1 <<< 863) :=
    hit 863 92 93 5737 3172 4857 (by decide +kernel)
  have c862 : Covered (1 <<< 862) :=
    drift 862 176 175 19406 14195 145 1318 ⟨(-2,-2),(-2,-2),(-112,-89),(57,-48)⟩ (by decide +kernel)
  have c861 : Covered (1 <<< 861) :=
    hit 861 105 106 7715 4362 16253 (by decide +kernel)
  have c860 : Covered (1 <<< 860) :=
    hit 860 86 87 5881 2962 5068 (by decide +kernel)
  have c859 : Covered (1 <<< 859) :=
    hit 859 182 181 32442 25965 9436 (by decide +kernel)
  have c858 : Covered (1 <<< 858) :=
    drift 858 176 176 12767 6118 107 1103 ⟨(-2,-2),(2,2),(-76,-53),(31,8)⟩ (by decide +kernel)
  have c857 : Covered (1 <<< 857) :=
    drift 857 84 85 6252 2891 109 849 ⟨(-2,-2),(-2,-2),(-18,6),(21,-34)⟩ (by decide +kernel)
  have c856 : Covered (1 <<< 856) :=
    drift 856 86 87 6574 2959 111 849 ⟨(-2,-2),(-2,-2),(-18,6),(21,-36)⟩ (by decide +kernel)
  have c921 : Covered (1 <<< 921) :=
    hit 921 111 111 4024 3843 4816 (by decide +kernel)
  have c920 : Covered (1 <<< 920) :=
    hit 920 110 110 5088 4689 7870 (by decide +kernel)
  have c919 : Covered (1 <<< 919) :=
    hit 919 113 113 3988 3351 6124 (by decide +kernel)
  have c918 : Covered (1 <<< 918) :=
    hit 918 112 112 4176 3321 6233 (by decide +kernel)
  have c917 : Covered (1 <<< 917) :=
    hit 917 110 110 4320 3261 5748 (by decide +kernel)
  have c916 : Covered (1 <<< 916) :=
    hit 916 108 108 4456 3201 4102 (by decide +kernel)
  have c915 : Covered (1 <<< 915) :=
    hit 915 108 109 5217 3732 4896 (by decide +kernel)
  have c914 : Covered (1 <<< 914) :=
    hit 914 121 121 6562 4667 7187 (by decide +kernel)
  have c913 : Covered (1 <<< 913) :=
    drift 913 106 107 6183 4298 93 881 ⟨(-2,-2),(-2,-2),(-18,6),(59,-37)⟩ (by decide +kernel)
  have c912 : Covered (1 <<< 912) :=
    hit 912 132 133 7191 4572 5886 (by decide +kernel)
  have c911 : Covered (1 <<< 911) :=
    hit 911 100 101 5633 3452 5103 (by decide +kernel)
  have c910 : Covered (1 <<< 910) :=
    hit 910 103 104 6007 3552 6917 (by decide +kernel)
  have c909 : Covered (1 <<< 909) :=
    drift 909 187 186 12401 7606 794 4393 ⟨(2,2),(2,-2),(751,707),(29,-49)⟩ (by decide +kernel)
  have c908 : Covered (1 <<< 908) :=
    hit 908 94 95 5861 3242 6024 (by decide +kernel)
  have c907 : Covered (1 <<< 907) :=
    hit 907 92 93 5921 3172 4846 (by decide +kernel)
  have c906 : Covered (1 <<< 906) :=
    hit 906 148 148 9833 5138 6376 (by decide +kernel)
  have c905 : Covered (1 <<< 905) :=
    hit 905 182 181 18064 11951 7416 (by decide +kernel)
  have c904 : Covered (1 <<< 904) :=
    drift 904 92 93 6479 3172 105 861 ⟨(-2,-2),(-2,-2),(-20,3),(23,-30)⟩ (by decide +kernel)
  have c903 : Covered (1 <<< 903) :=
    drift 903 144 144 10420 4989 134 1248 ⟨(-2,-2),(2,2),(18,-18),(73,40)⟩ (by decide +kernel)
  have c902 : Covered (1 <<< 902) :=
    drift 902 84 85 6251 2892 109 849 ⟨(-2,-2),(-2,-2),(-18,6),(23,-34)⟩ (by decide +kernel)
  have c966 : Covered (1 <<< 966) :=
    drift 966 152 151 29230 28971 231 1623 ⟨(-2,-2),(-2,-2),(-196,-173),(55,-27)⟩ (by decide +kernel)
  have c965 : Covered (1 <<< 965) :=
    hit 965 150 150 5765 5208 12568 (by decide +kernel)
  have c964 : Covered (1 <<< 964) :=
    drift 964 166 167 7883 6924 232 2010 ⟨(2,-2),(-2,2),(1,-30),(-115,167)⟩ (by decide +kernel)
  have c963 : Covered (1 <<< 963) :=
    hit 963 134 134 5677 4648 5506 (by decide +kernel)
  have c962 : Covered (1 <<< 962) :=
    hit 962 152 151 28614 27147 9048 (by decide +kernel)
  have c961 : Covered (1 <<< 961) :=
    hit 961 112 113 5185 3872 6011 (by decide +kernel)
  have c960 : Covered (1 <<< 960) :=
    hit 960 125 125 8153 6446 7972 (by decide +kernel)
  have c959 : Covered (1 <<< 959) :=
    drift 959 110 111 5535 3802 94 915 ⟨(-2,-2),(-2,2),(-18,6),(17,25)⟩ (by decide +kernel)
  have c958 : Covered (1 <<< 958) :=
    hit 958 143 144 8900 6351 27915 (by decide +kernel)
  have c957 : Covered (1 <<< 957) :=
    hit 957 155 155 8440 5383 6064 (by decide +kernel)
  have c956 : Covered (1 <<< 956) :=
    hit 956 166 166 10041 6432 6332 (by decide +kernel)
  have c955 : Covered (1 <<< 955) :=
    drift 955 174 173 18316 14207 140 1244 ⟨(-2,-2),(2,2),(-108,-85),(31,8)⟩ (by decide +kernel)
  have c954 : Covered (1 <<< 954) :=
    hit 954 176 175 27150 22643 8780 (by decide +kernel)
  have c953 : Covered (1 <<< 953) :=
    hit 953 287 287 19019 11026 26562 (by decide +kernel)
  have c952 : Covered (1 <<< 952) :=
    hit 952 94 95 6049 3242 5113 (by decide +kernel)
  have c951 : Covered (1 <<< 951) :=
    drift 951 134 135 8919 4642 101 932 ⟨(-2,-2),(-2,-2),(-36,-13),(25,-26)⟩ (by decide +kernel)
  have c950 : Covered (1 <<< 950) :=
    hit 950 184 183 49726 43547 11798 (by decide +kernel)
  have c949 : Covered (1 <<< 949) :=
    hit 949 186 185 22738 16121 7966 (by decide +kernel)
  have c948 : Covered (1 <<< 948) :=
    drift 948 96 97 6955 3312 107 869 ⟨(-2,-2),(-2,-2),(-22,1),(25,-32)⟩ (by decide +kernel)
  have c1011 : Covered (1 <<< 1011) :=
    hit 1011 140 140 5093 4858 5610 (by decide +kernel)
  have c1010 : Covered (1 <<< 1010) :=
    hit 1010 140 140 5373 4858 5604 (by decide +kernel)
  have c1009 : Covered (1 <<< 1009) :=
    hit 1009 140 140 5653 4858 5605 (by decide +kernel)
  have c1008 : Covered (1 <<< 1008) :=
    hit 1008 140 140 5933 4858 5605 (by decide +kernel)
  have c1007 : Covered (1 <<< 1007) :=
    hit 1007 139 139 6168 4823 5568 (by decide +kernel)
  have c1006 : Covered (1 <<< 1006) :=
    hit 1006 147 147 6822 5103 5867 (by decide +kernel)
  have c1005 : Covered (1 <<< 1005) :=
    hit 1005 175 174 40825 38434 15630 (by decide +kernel)
  have c1004 : Covered (1 <<< 1004) :=
    hit 1004 139 140 43129 40934 17760 (by decide +kernel)
  have c1003 : Covered (1 <<< 1003) :=
    drift 1003 170 169 39826 36829 271 1800 ⟨(-2,-2),(-2,-2),(-236,-213),(63,-36)⟩ (by decide +kernel)
  have c1002 : Covered (1 <<< 1002) :=
    hit 1002 172 171 97742 94367 19562 (by decide +kernel)
  have c1001 : Covered (1 <<< 1001) :=
    hit 1001 174 173 33454 29693 11408 (by decide +kernel)
  have c1000 : Covered (1 <<< 1000) :=
    drift 1000 176 175 35246 31091 235 1652 ⟨(-2,-2),(-2,-2),(-202,-179),(61,-44)⟩ (by decide +kernel)
  have c999 : Covered (1 <<< 999) :=
    hit 999 435 434 26403 15164 23666 (by decide +kernel)
  have c998 : Covered (1 <<< 998) :=
    hit 998 183 182 13225 8174 6803 (by decide +kernel)
  have c997 : Covered (1 <<< 997) :=
    drift 997 182 181 18246 12861 135 1225 ⟨(-2,-2),(-2,-2),(-104,-81),(63,-48)⟩ (by decide +kernel)
  have c996 : Covered (1 <<< 996) :=
    drift 996 184 183 14030 8219 111 1122 ⟨(-2,-2),(2,2),(-80,-57),(31,8)⟩ (by decide +kernel)
  have c995 : Covered (1 <<< 995) :=
    drift 995 186 185 31666 25421 205 1526 ⟨(-2,-2),(-2,-2),(-174,-150),(63,-52)⟩ (by decide +kernel)
  have c994 : Covered (1 <<< 994) :=
    drift 994 92 93 6475 3172 105 849 ⟨(-2,-2),(-2,-2),(-18,6),(27,-30)⟩ (by decide +kernel)
  have c1056 : Covered (1 <<< 1056) :=
    hit 1056 144 144 5239 4998 5662 (by decide +kernel)
  have c1055 : Covered (1 <<< 1055) :=
    hit 1055 144 144 5527 4998 5656 (by decide +kernel)
  have c1054 : Covered (1 <<< 1054) :=
    hit 1054 144 144 5815 4998 5678 (by decide +kernel)
  have c1053 : Covered (1 <<< 1053) :=
    hit 1053 144 144 6103 4998 5658 (by decide +kernel)
  have c1052 : Covered (1 <<< 1052) :=
    hit 1052 144 144 6391 4998 5652 (by decide +kernel)
  have c1051 : Covered (1 <<< 1051) :=
    drift 1051 166 165 26938 25005 199 1488 ⟨(-2,-2),(-2,-2),(-164,-141),(65,-30)⟩ (by decide +kernel)
  have c1050 : Covered (1 <<< 1050) :=
    hit 1050 168 167 14494 12203 7014 (by decide +kernel)
  have c1049 : Covered (1 <<< 1049) :=
    drift 1049 152 152 7663 5278 91 967 ⟨(-2,-2),(-2,2),(-44,-21),(23,23)⟩ (by decide +kernel)
  have c1048 : Covered (1 <<< 1048) :=
    hit 1048 172 171 11054 8023 6472 (by decide +kernel)
  have c1047 : Covered (1 <<< 1047) :=
    drift 1047 174 173 43546 40133 285 1873 ⟨(-2,-2),(-2,-2),(-254,-230),(26,-35)⟩ (by decide +kernel)
  have c1046 : Covered (1 <<< 1046) :=
    drift 1046 176 175 22926 19123 165 1350 ⟨(-2,-2),(2,-2),(-132,-109),(49,-45)⟩ (by decide +kernel)
  have c1045 : Covered (1 <<< 1045) :=
    drift 1045 178 177 18202 14001 137 1235 ⟨(-2,-2),(-2,-2),(-106,-83),(65,-42)⟩ (by decide +kernel)
  have c1044 : Covered (1 <<< 1044) :=
    drift 1044 180 179 19126 14519 141 1245 ⟨(-2,-2),(-2,-2),(-108,-85),(65,-44)⟩ (by decide +kernel)
  have c1043 : Covered (1 <<< 1043) :=
    hit 1043 159 159 9928 5523 6127 (by decide +kernel)
  have c1042 : Covered (1 <<< 1042) :=
    drift 1042 100 101 6435 3452 99 849 ⟨(-2,-2),(-2,-2),(-18,6),(29,-24)⟩ (by decide +kernel)
  have c1041 : Covered (1 <<< 1041) :=
    drift 1041 100 101 6637 3452 101 853 ⟨(-2,-2),(-2,-2),(-18,5),(29,-26)⟩ (by decide +kernel)
  have c1040 : Covered (1 <<< 1040) :=
    drift 1040 96 97 6563 3312 103 849 ⟨(-2,-2),(-2,-2),(-18,6),(29,-28)⟩ (by decide +kernel)
  have c1101 : Covered (1 <<< 1101) :=
    hit 1101 148 148 5385 5138 5714 (by decide +kernel)
  have c1100 : Covered (1 <<< 1100) :=
    hit 1100 148 148 5681 5138 5714 (by decide +kernel)
  have c1099 : Covered (1 <<< 1099) :=
    drift 1099 150 150 8009 7158 118 3189 ⟨(2,-2),(2,2),(21,-36),(27,45)⟩ (by decide +kernel)
  have c1098 : Covered (1 <<< 1098) :=
    hit 1098 148 148 6273 5138 5730 (by decide +kernel)
  have c1097 : Covered (1 <<< 1097) :=
    drift 1097 166 165 50842 49241 346 2112 ⟨(-2,-2),(2,2),(-308,-285),(81,-2)⟩ (by decide +kernel)
  have c1096 : Covered (1 <<< 1096) :=
    hit 1096 168 167 34654 32699 10134 (by decide +kernel)
  have c1095 : Covered (1 <<< 1095) :=
    hit 1095 170 169 12966 10649 6778 (by decide +kernel)
  have c1094 : Covered (1 <<< 1094) :=
    hit 1094 172 171 44078 41391 13392 (by decide +kernel)
  have c1093 : Covered (1 <<< 1093) :=
    hit 1093 174 173 32410 29345 9609 (by decide +kernel)
  have c1092 : Covered (1 <<< 1092) :=
    drift 1092 176 175 31374 27923 213 1560 ⟨(-2,-2),(-2,-2),(-182,-158),(65,-40)⟩ (by decide +kernel)
  have c1091 : Covered (1 <<< 1091) :=
    hit 1091 178 177 37782 33937 10288 (by decide +kernel)
  have c1090 : Covered (1 <<< 1090) :=
    hit 1090 180 179 64846 60599 14132 (by decide +kernel)
  have c1089 : Covered (1 <<< 1089) :=
    drift 1089 182 181 39358 34701 251 1727 ⟨(-2,-2),(2,2),(-220,-197),(31,8)⟩ (by decide +kernel)
  have c1146 : Covered (1 <<< 1146) :=
    drift 1146 190 189 30096 29769 205 2305 ⟨(-2,-2),(-2,-2),(-154,-139),(45,-44)⟩ (by decide +kernel)
  have c1145 : Covered (1 <<< 1145) :=
    hit 1145 152 152 5835 5278 5764 (by decide +kernel)
  have c1144 : Covered (1 <<< 1144) :=
    hit 1144 152 152 6139 5278 5766 (by decide +kernel)
  have c1143 : Covered (1 <<< 1143) :=
    drift 1143 166 165 14654 13385 127 1174 ⟨(-2,-2),(-2,2),(-92,-69),(37,21)⟩ (by decide +kernel)
  have c1142 : Covered (1 <<< 1142) :=
    hit 1142 160 160 7427 5878 5970 (by decide +kernel)
  have c1141 : Covered (1 <<< 1141) :=
    hit 1141 183 182 39587 37454 16133 (by decide +kernel)
  have c1140 : Covered (1 <<< 1140) :=
    hit 1140 172 171 49582 47239 12266 (by decide +kernel)
  have c1139 : Covered (1 <<< 1139) :=
    drift 1139 174 173 43546 40829 285 1873 ⟨(-2,-2),(-2,-2),(-254,-230),(65,-39)⟩ (by decide +kernel)
  have c1138 : Covered (1 <<< 1138) :=
    hit 1138 176 175 53550 50451 12678 (by decide +kernel)
  have c1137 : Covered (1 <<< 1137) :=
    drift 1137 178 177 40986 37497 272 1789 ⟨(-2,-2),(-2,2),(-234,-211),(21,24)⟩ (by decide +kernel)
  have c1136 : Covered (1 <<< 1136) :=
    hit 1136 183 182 52387 48434 12362 (by decide +kernel)
  have c1135 : Covered (1 <<< 1135) :=
    hit 1135 192 191 54008 49475 12591 (by decide +kernel)
  have c1191 : Covered (1 <<< 1191) :=
    hit 1191 157 157 6342 6081 5828 (by decide +kernel)
  have c1190 : Covered (1 <<< 1190) :=
    drift 1190 194 193 43532 42813 269 2588 ⟨(-2,-2),(-2,-2),(-218,-203),(47,-46)⟩ (by decide +kernel)
  have c1189 : Covered (1 <<< 1189) :=
    drift 1189 166 165 44534 43597 312 1952 ⟨(-2,-2),(-2,-2),(-272,-249),(71,-24)⟩ (by decide +kernel)
  have a1188_0 : Reached 1188 666 667 502063 0 ⟨0,502063,496780,0,0⟩ := beginAt 1188 666 667 502063 496780 (by decide +kernel)
  have a1188_1 : Reached 1188 666 667 502063 1176 m1188_1 := more a1188_0 1176 m1188_1 (by decide +kernel)
  have a1188_2 : Reached 1188 666 667 502063 2353 m1188_2 := more a1188_1 1177 m1188_2 (by decide +kernel)
  have a1188_3 : Reached 1188 666 667 502063 3530 m1188_3 := more a1188_2 1177 m1188_3 (by decide +kernel)
  have a1188_4 : Reached 1188 666 667 502063 4707 m1188_4 := more a1188_3 1177 m1188_4 (by decide +kernel)
  have c1188 : Covered (1 <<< 1188) :=
    endAt a1188_4 1177 799 ⟨(2,-2),(2,-2),(-31,-32),(729,-734)⟩ (by unfold Travelling.Grid.ok; decide +kernel) (by decide +kernel)
  have c1187 : Covered (1 <<< 1187) :=
    hit 1187 180 179 11756 10019 6975 (by decide +kernel)
  have c1186 : Covered (1 <<< 1186) :=
    drift 1186 172 171 23782 21783 184 1386 ⟨(-2,-2),(-2,2),(-142,-118),(41,28)⟩ (by decide +kernel)
  have c1185 : Covered (1 <<< 1185) :=
    drift 1185 174 173 38674 36305 257 1755 ⟨(-2,-2),(-2,-2),(-226,-203),(69,-34)⟩ (by decide +kernel)
  have c1184 : Covered (1 <<< 1184) :=
    hit 1184 179 178 21529 18734 8046 (by decide +kernel)
  have c1183 : Covered (1 <<< 1183) :=
    hit 1183 181 180 72811 69624 15375 (by decide +kernel)
  have c1182 : Covered (1 <<< 1182) :=
    drift 1182 180 179 47926 44399 301 1942 ⟨(-2,-2),(2,2),(-270,-246),(85,-12)⟩ (by decide +kernel)
  have c1181 : Covered (1 <<< 1181) :=
    hit 1181 182 181 91774 87845 17880 (by decide +kernel)
  have c1236 : Covered (1 <<< 1236) :=
    hit 1236 162 162 6869 6600 5897 (by decide +kernel)
  have c1235 : Covered (1 <<< 1235) :=
    hit 1235 166 165 58478 57873 13954 (by decide +kernel)
  have c1234 : Covered (1 <<< 1234) :=
    hit 1234 168 167 8782 7835 6120 (by decide +kernel)
  have c1233 : Covered (1 <<< 1233) :=
    hit 1233 170 169 10416 9119 6428 (by decide +kernel)
  have c1232 : Covered (1 <<< 1232) :=
    hit 1232 168 168 8471 6846 6078 (by decide +kernel)
  have c1231 : Covered (1 <<< 1231) :=
    hit 1231 174 173 16750 14729 7298 (by decide +kernel)
  have c1230 : Covered (1 <<< 1230) :=
    hit 1230 179 178 21887 19450 8100 (by decide +kernel)
  have c1229 : Covered (1 <<< 1229) :=
    drift 1229 178 177 40630 37853 263 1780 ⟨(-2,-2),(2,-2),(-232,-209),(55,-40)⟩ (by decide +kernel)
  have c1228 : Covered (1 <<< 1228) :=
    drift 1228 162 162 9137 6276 91 976 ⟨(-2,-2),(-2,-2),(-46,-23),(73,-36)⟩ (by decide +kernel)
  have c1227 : Covered (1 <<< 1227) :=
    hit 1227 171 171 9308 5943 6168 (by decide +kernel)
  have c1281 : Covered (1 <<< 1281) :=
    hit 1281 166 165 20962 20689 8044 (by decide +kernel)
  have c1280 : Covered (1 <<< 1280) :=
    hit 1280 168 167 9118 8507 6198 (by decide +kernel)
  have c1279 : Covered (1 <<< 1279) :=
    hit 1279 170 169 10246 9289 6328 (by decide +kernel)
  have c1278 : Covered (1 <<< 1278) :=
    hit 1278 172 171 8990 7679 6154 (by decide +kernel)
  have c1277 : Covered (1 <<< 1277) :=
    hit 1277 174 173 17098 15425 7356 (by decide +kernel)
  have c1276 : Covered (1 <<< 1276) :=
    hit 1276 176 175 21166 19123 7894 (by decide +kernel)
  have c1275 : Covered (1 <<< 1275) :=
    drift 1275 170 170 9251 6928 89 1000 ⟨(-2,-2),(2,-2),(-52,-29),(49,-37)⟩ (by decide +kernel)
  have c1274 : Covered (1 <<< 1274) :=
    hit 1274 179 179 10283 7476 6324 (by decide +kernel)
  have c1273 : Covered (1 <<< 1273) :=
    hit 1273 170 170 8911 5908 6094 (by decide +kernel)
  have c1326 : Covered (1 <<< 1326) :=
    hit 1326 168 167 9454 9179 6234 (by decide +kernel)
  have c1325 : Covered (1 <<< 1325) :=
    hit 1325 170 169 10586 9969 6406 (by decide +kernel)
  have c1324 : Covered (1 <<< 1324) :=
    hit 1324 172 171 9334 8367 6212 (by decide +kernel)
  have c1323 : Covered (1 <<< 1323) :=
    hit 1323 184 183 20480 19075 8171 (by decide +kernel)
  have c1322 : Covered (1 <<< 1322) :=
    hit 1322 179 178 22603 20882 9958 (by decide +kernel)
  have c1321 : Covered (1 <<< 1321) :=
    drift 1321 172 172 9015 7010 87 1000 ⟨(-2,-2),(2,-2),(-52,-29),(47,-35)⟩ (by decide +kernel)
  have c1320 : Covered (1 <<< 1320) :=
    hit 1320 178 178 10045 7612 6224 (by decide +kernel)
  have c1319 : Covered (1 <<< 1319) :=
    hit 1319 174 174 9121 6396 6130 (by decide +kernel)
  have c1371 : Covered (1 <<< 1371) :=
    hit 1371 170 169 10926 10649 6442 (by decide +kernel)
  have c1370 : Covered (1 <<< 1370) :=
    hit 1370 182 181 12250 11587 7027 (by decide +kernel)
  have c1369 : Covered (1 <<< 1369) :=
    hit 1369 174 173 18664 17687 7624 (by decide +kernel)
  have c1368 : Covered (1 <<< 1368) :=
    hit 1368 176 175 21870 20531 8000 (by decide +kernel)
  have c1367 : Covered (1 <<< 1367) :=
    drift 1367 174 174 8771 7092 85 1000 ⟨(-2,-2),(2,-2),(-52,-29),(45,-33)⟩ (by decide +kernel)
  have c1366 : Covered (1 <<< 1366) :=
    hit 1366 180 179 10486 8399 6302 (by decide +kernel)
  have c1365 : Covered (1 <<< 1365) :=
    drift 1365 212 211 15340 12447 246 1950 ⟨(-2,-2),(2,2),(-68,-52),(184,152)⟩ (by decide +kernel)
  have c1416 : Covered (1 <<< 1416) :=
    hit 1416 172 171 10882 10603 6480 (by decide +kernel)
  have c1415 : Covered (1 <<< 1415) :=
    hit 1415 174 173 18490 17861 7524 (by decide +kernel)
  have c1414 : Covered (1 <<< 1414) :=
    hit 1414 176 175 22222 21235 8064 (by decide +kernel)
  have c1413 : Covered (1 <<< 1413) :=
    drift 1413 176 176 8519 7174 83 1000 ⟨(-2,-2),(2,-2),(-52,-29),(43,-31)⟩ (by decide +kernel)
  have c1412 : Covered (1 <<< 1412) :=
    hit 1412 180 179 10846 9119 6338 (by decide +kernel)
  have c1411 : Covered (1 <<< 1411) :=
    hit 1411 182 181 10238 8129 6261 (by decide +kernel)
  have c1461 : Covered (1 <<< 1461) :=
    hit 1461 174 173 18838 18557 7602 (by decide +kernel)
  have c1460 : Covered (1 <<< 1460) :=
    hit 1460 176 175 22574 21939 8106 (by decide +kernel)
  have c1459 : Covered (1 <<< 1459) :=
    drift 1459 178 177 8590 7593 83 1000 ⟨(-2,-2),(2,-2),(-52,-29),(41,-29)⟩ (by decide +kernel)
  have c1458 : Covered (1 <<< 1458) :=
    hit 1458 187 186 25672 24249 10426 (by decide +kernel)
  have c1457 : Covered (1 <<< 1457) :=
    hit 1457 185 184 11889 10114 6590 (by decide +kernel)
  have c1506 : Covered (1 <<< 1506) :=
    drift 1506 209 208 42701 42352 504 5212 ⟨(2,2),(2,-2),(371,278),(29,-27)⟩ (by decide +kernel)
  have c1505 : Covered (1 <<< 1505) :=
    drift 1505 178 177 8590 7949 83 1000 ⟨(-2,-2),(2,-2),(-52,-29),(39,-27)⟩ (by decide +kernel)
  have c1504 : Covered (1 <<< 1504) :=
    hit 1504 180 179 11566 10559 6469 (by decide +kernel)
  have c1503 : Covered (1 <<< 1503) :=
    hit 1503 185 184 12259 10854 6644 (by decide +kernel)
  have c1551 : Covered (1 <<< 1551) :=
    drift 1551 178 177 8590 8305 83 1000 ⟨(-2,-2),(2,-2),(-52,-29),(37,-25)⟩ (by decide +kernel)
  have c1550 : Covered (1 <<< 1550) :=
    hit 1550 183 182 13225 12566 6798 (by decide +kernel)
  have c1549 : Covered (1 <<< 1549) :=
    hit 1549 182 181 11694 10677 6438 (by decide +kernel)
  have c1596 : Covered (1 <<< 1596) :=
    hit 1596 183 182 13591 13298 6852 (by decide +kernel)
  have c1595 : Covered (1 <<< 1595) :=
    hit 1595 199 198 16779 16058 9898 (by decide +kernel)
  have c1641 : Covered (1 <<< 1641) :=
    hit 1641 182 181 12422 12133 6544 (by decide +kernel)
  exact (join (join (join (join (join (join (join (join (join c17 c16) (join c15 c14)) (join (join c13 c12) (join c11 (join c10 c9)))) (join (join (join c8 c7) (join c6 c5)) (join (join c4 c3) (join c2 (join c1 c0))))) (join (join (join (join c63 c62) (join c61 c60)) (join (join c59 c58) (join c57 (join c56 c55)))) (join (join (join c54 c53) (join c52 (join c51 c50))) (join (join c49 c48) (join c47 (join c46 c45)))))) (join (join (join (join (join c109 c108) (join c107 c106)) (join (join c105 c104) (join c103 (join c102 c101)))) (join (join (join c100 c99) (join c98 c97)) (join (join c96 c95) (join c94 (join c93 c92))))) (join (join (join (join c91 c90) (join c155 c154)) (join (join c153 c152) (join c151 (join c150 c149)))) (join (join (join c148 c147) (join c146 (join c145 c144))) (join (join c143 c142) (join c141 (join c140 c139))))))) (join (join (join (join (join (join c138 c137) (join c136 c135)) (join (join c201 c200) (join c199 (join c198 c197)))) (join (join (join c196 c195) (join c194 c193)) (join (join c192 c191) (join c190 (join c189 c188))))) (join (join (join (join c187 c186) (join c185 c184)) (join (join c183 c182) (join c181 (join c180 c246)))) (join (join (join c245 c244) (join c243 (join c242 c241))) (join (join c240 c239) (join c238 (join c237 c236)))))) (join (join (join (join (join c235 c234) (join c233 c232)) (join (join c231 c230) (join c229 (join c228 c227)))) (join (join (join c226 c225) (join c291 c290)) (join (join c289 c288) (join c287 (join c286 c285))))) (join (join (join (join c284 c283) (join c282 c281)) (join (join c280 c279) (join c278 (join c277 c276)))) (join (join (join c275 c274) (join c273 (join c272 c271))) (join (join c270 c336) (join c335 (join c334 c333)))))))) (join (join (join (join (join (join (join c332 c331) (join c330 c329)) (join (join c328 c327) (join c326 (join c325 c324)))) (join (join (join c323 c322) (join c321 c320)) (join (join c319 c318) (join c317 (join c316 c315))))) (join (join (join (join c381 c380) (join c379 c378)) (join (join c377 c376) (join c375 (join c374 c373)))) (join (join (join c372 c371) (join c370 (join c369 c368))) (join (join c367 c366) (join c365 (join c364 c363)))))) (join (join (join (join (join c362 c361) (join c360 c426)) (join (join c425 c424) (join c423 (join c422 c421)))) (join (join (join c420 c419) (join c418 c417)) (join (join c416 c415) (join c414 (join c413 c412))))) (join (join (join (join c411 c410) (join c409 c408)) (join (join c407 c406) (join c405 (join c471 c470)))) (join (join (join c469 c468) (join c467 (join c466 c465))) (join (join c464 c463) (join c462 (join c461 c460))))))) (join (join (join (join (join (join c459 c458) (join c457 c456)) (join (join c455 c454) (join c453 (join c452 c451)))) (join (join (join c450 c516) (join c515 c514)) (join (join c513 c512) (join c511 (join c510 c509))))) (join (join (join (join c508 c507) (join c506 c505)) (join (join c504 c503) (join c502 (join c501 c500)))) (join (join (join c499 c498) (join c497 (join c496 c495))) (join (join c561 c560) (join c559 (join c558 c557)))))) (join (join (join (join (join c556 c555) (join c554 c553)) (join (join c552 c551) (join c550 (join c549 c548)))) (join (join (join c547 c546) (join c545 (join c544 c543))) (join (join c542 c541) (join c540 (join c606 c605))))) (join (join (join (join c604 c603) (join c602 c601)) (join (join c600 c599) (join c598 (join c597 c596)))) (join (join (join c595 c594) (join c593 (join c592 c591))) (join (join c590 c589) (join c588 (join c587 c586))))))))) (join (join (join (join (join (join (join (join c585 c651) (join c650 c649)) (join (join c648 c647) (join c646 (join c645 c644)))) (join (join (join c643 c642) (join c641 c640)) (join (join c639 c638) (join c637 (join c636 c635))))) (join (join (join (join c634 c633) (join c632 c631)) (join (join c630 c696) (join c695 (join c694 c693)))) (join (join (join c692 c691) (join c690 (join c689 c688))) (join (join c687 c686) (join c685 (join c684 c683)))))) (join (join (join (join (join c682 c681) (join c680 c679)) (join (join c678 c677) (join c676 (join c675 c741)))) (join (join (join c740 c739) (join c738 c737)) (join (join c736 c735) (join c734 (join c733 c732))))) (join (join (join (join c731 c730) (join c729 c728)) (join (join c727 c726) (join c725 (join c724 c723)))) (join (join (join c722 c721) (join c720 (join c786 c785))) (join (join c784 c783) (join c782 (join c781 c780))))))) (join (join (join (join (join (join c779 c778) (join c777 c776)) (join (join c775 c774) (join c773 (join c772 c771)))) (join (join (join c770 c769) (join c768 c767)) (join (join c766 c765) (join c831 (join c830 c829))))) (join (join (join (join c828 c827) (join c826 c825)) (join (join c824 c823) (join c822 (join c821 c820)))) (join (join (join c819 c818) (join c817 (join c816 c815))) (join (join c814 c813) (join c812 (join c811 c810)))))) (join (join (join (join (join c876 c875) (join c874 c873)) (join (join c872 c871) (join c870 (join c869 c868)))) (join (join (join c867 c866) (join c865 c864)) (join (join c863 c862) (join c861 (join c860 c859))))) (join (join (join (join c858 c857) (join c856 c921)) (join (join c920 c919) (join c918 (join c917 c916)))) (join (join (join c915 c914) (join c913 (join c912 c911))) (join (join c910 c909) (join c908 (join c907 c906)))))))) (join (join (join (join (join (join (join c905 c904) (join c903 c902)) (join (join c966 c965) (join c964 (join c963 c962)))) (join (join (join c961 c960) (join c959 c958)) (join (join c957 c956) (join c955 (join c954 c953))))) (join (join (join (join c952 c951) (join c950 c949)) (join (join c948 c1011) (join c1010 (join c1009 c1008)))) (join (join (join c1007 c1006) (join c1005 (join c1004 c1003))) (join (join c1002 c1001) (join c1000 (join c999 c998)))))) (join (join (join (join (join c997 c996) (join c995 c994)) (join (join c1056 c1055) (join c1054 (join c1053 c1052)))) (join (join (join c1051 c1050) (join c1049 c1048)) (join (join c1047 c1046) (join c1045 (join c1044 c1043))))) (join (join (join (join c1042 c1041) (join c1040 c1101)) (join (join c1100 c1099) (join c1098 (join c1097 c1096)))) (join (join (join c1095 c1094) (join c1093 (join c1092 c1091))) (join (join c1090 c1089) (join c1146 (join c1145 c1144))))))) (join (join (join (join (join (join c1143 c1142) (join c1141 c1140)) (join (join c1139 c1138) (join c1137 (join c1136 c1135)))) (join (join (join c1191 c1190) (join c1189 c1188)) (join (join c1187 c1186) (join c1185 (join c1184 c1183))))) (join (join (join (join c1182 c1181) (join c1236 c1235)) (join (join c1234 c1233) (join c1232 (join c1231 c1230)))) (join (join (join c1229 c1228) (join c1227 (join c1281 c1280))) (join (join c1279 c1278) (join c1277 (join c1276 c1275)))))) (join (join (join (join (join c1274 c1273) (join c1326 c1325)) (join (join c1324 c1323) (join c1322 (join c1321 c1320)))) (join (join (join c1319 c1371) (join c1370 (join c1369 c1368))) (join (join c1367 c1366) (join c1365 (join c1416 c1415))))) (join (join (join (join c1414 c1413) (join c1412 c1411)) (join (join c1461 c1460) (join c1459 (join c1458 c1457)))) (join (join (join c1506 c1505) (join c1504 (join c1503 c1551))) (join (join c1550 c1549) (join c1596 (join c1595 c1641))))))))))

end Lower

namespace Lower

def required (z : Cell) :=
  z.2 < 0 ∧ 11 ≤ z.1 - z.2 ∧
    (z.1 - z.2 ≤ 75 ∨ (z.1 ≤ 47 ∧ z.1 - z.2 ≤ 81))

local instance requiredDec (z : Cell) : Decidable (required z) := by
  unfold required
  infer_instance

set_option maxRecDepth 131072 in
set_option maxHeartbeats 50000000 in
theorem complete (x y : ℤ) (hx : 0 < x) (ho : Odd x.natAbs) (he : Even y.natAbs)
    (hy : y < 0) (hd : 11 ≤ x.natAbs + y.natAbs) : AntBridge.Good x y := by
  intro T lt
  obtain ⟨s,hs⟩ := ho
  obtain ⟨r,hr⟩ := he
  have region : -44 ≤ y ∧ (x-y ≤ 75 ∨ (x ≤ 47 ∧ x-y ≤ 81)) := by
    by_contra hn
    refine SoloBand.escape 0 (x,y) T ?_ T lt.1.1 lt.1.2 (by omega)
    intro i j u v _ _ hj hi hv hu h₀ h₃
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h₀ h₃
    omega
  let z := 45*s + (y+44).toNat/2
  have hz : z < 1665 := by unfold z; omega
  have pt : Travelling.point z = (x,y) := by
    unfold Travelling.point z
    apply Prod.ext <;> dsimp <;> omega
  have hrq : required (Travelling.point z) := by
    rw [pt]
    exact ⟨hy, by dsimp; omega, region.2⟩
  have mask : Travelling.every 1665 (fun j =>
      decide (required (Travelling.point j) → (0x20000000000180000000000e0000000000780000000003e0000000001f8000000000fe0000000007f8000000003fe000000001ff800000000ffe000000007ff800000003ffe00000001ffff0000000ffffc0000007ffff0000003ffffc000001fffff000000fffffc000007ffffe000003fffff000001fffff800000fffffc000007ffffe000003fffff000001fffff800000fffffc000007ffffe000003fffff000001fffff800000fffffc000007ffffe000003fffff000000fffff8000003ffffc000000ffffe0000003ffff : ℕ).testBit j = true)) = true := by
    decide +kernel
  have hg := table z ((of_decide_eq_true (Travelling.every_spec mask z hz)) hrq)
  rw [pt] at hg
  exact hg T lt

end Lower

theorem OMA.solution : OMA.R_mo_404618_R3_H2_R1.H1 := by
  intro x y hx ho he hy hd
  dsimp only
  intro n hn _ nonempty mirror
  have hr := (OMA.R_mo_404618_R3.mirror_criterion x y ho (4*n)).mp mirror
  have hm := AntBridge.exclude x y ho he (Lower.complete x y hx ho he hy hd) n hn hr
  have h := nonempty n hn le_rfl
  rw [hm] at h
  exact (h rfl).elim
