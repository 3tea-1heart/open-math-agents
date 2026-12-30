import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from the length-14 support and interval certificates in
-- sun-consecutive-lcm at commit 5cb1ddc. Long runs of zeros or ones
-- in a bit mask are represented exactly by shifting and adding or
-- subtracting the remaining low bits.
namespace SunCheck14
def addDigits (a n b : Nat) := (a <<< n) + b
def subDigits (a n b : Nat) := (a <<< n) - b
end SunCheck14

-- SunRaster
section
namespace SunRaster

abbrev Site := Nat × List Nat

def roll (scale bits prev : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if prev ≤ x then (bits ||| roll scale bits x xs) <<< ((x-prev)*scale)
    else 0

def pack (clip pitch : Nat) : List Site → Nat
  | [] => 1
  | u :: us =>
    let tail := pack clip pitch us
    clip &&& roll (pitch+u.1) tail 0 u.2

def collect (pitch t j bits : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let part := (bits >>> (pitch*(t-x))) &&& ((1 <<< pitch) - 1)
    (part <<< (x*j)) ||| collect pitch t j bits xs

structure Grid where
  width : Nat
  t : Nat
  pivot : Site
  rest : List Site
  out : Nat

def Grid.sites (g : Grid) : List Site := g.pivot :: g.rest

def Grid.pitch (g : Grid) := g.width * g.t + 1

def Grid.ok (g : Grid) : Bool :=
  let clip := (1 <<< (g.pitch*(g.t+1))) - 1
  let bits := pack clip g.pitch g.rest
  g.sites.all (fun u => decide (u.1 ≤ g.width)) &&
  g.pivot.2.all (fun x => decide (x ≤ g.t)) &&
  g.out &&& collect g.pitch g.t g.pivot.1 bits g.pivot.2 == g.out

end SunRaster
end

-- SunRows
section
open Finset

namespace SunRows

def Cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Guard {k : ℕ} (P R : ℕ) (d : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
    Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
    p ^ (Cap i).factorization p ∣ d i

def Hit (k T z : ℕ) : Prop :=
  ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
    (∀ i, 0 < a i ∧ a i ∣ Cap i) ∧ Guard P R a ∧
    (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
    z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def Cover (k : ℕ) : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T → Hit k T z

end SunRows

namespace SunSupports

def HasMoment {k : ℕ} (d : Fin k → ℕ) (S Z : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ d i ∣ a i ∧ a i ∣ SunRows.Cap i) ∧
    (∑ i, a i) = S ∧ (∑ i, a i * i.val) = Z

def Span {k : ℕ} (d : Fin k → ℕ) (S lo hi : ℕ) : Prop :=
  ∀ Z, lo ≤ Z → Z < hi → HasMoment d S Z

end SunSupports

namespace SunRows
open SunSupports

def Conditions {k : ℕ} (T P R S : ℕ) (d : Fin k → ℕ) : Prop :=
  0 < P ∧ R < P ∧ Guard P R d ∧ S ≤ (k-1).factorial ∧ S * P ∣ T

theorem hit {k T P R S Z z : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (support : HasMoment d S Z)
    (eq : z ≡ S * R + Z [MOD S * P]) : Hit k T z := by
  obtain ⟨hp,hr,g,small,period⟩ := c
  obtain ⟨a,ha,mass,moment⟩ := support
  refine ⟨P,R,a,hp,hr,fun i => ⟨(ha i).1,(ha i).2.2⟩,?_,?_,?_,?_⟩
  · exact fun p prime lt i e => (g p prime lt i e).trans (ha i).2.1
  · exact mass.le.trans small
  · rwa [mass]
  · rwa [mass, moment]

theorem span_hit {k T P R S lo hi Z z : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (support : Span d S lo hi)
    (l : lo ≤ Z) (h : Z < hi)
    (eq : z ≡ S * R + Z [MOD S * P]) : Hit k T z :=
  hit c (support Z l h) eq

end SunRows
end

-- SunRasterSound
section
namespace SunRaster

inductive Choice : List Site → ℕ → ℕ → Prop where
  | nil : Choice [] 0 0
  | cons {u : Site} {x t y : ℕ} {us} :
    x ∈ u.2 → Choice us t y → Choice (u :: us) (x+t) (u.1*x+y)

theorem inside {a b i : ℕ} (sub : a &&& b = a)
    (hit : a.testBit i = true) : b.testBit i = true := by
  have e := congrArg (fun n : ℕ => n.testBit i) sub
  simpa only [Nat.testBit_and, hit, Bool.true_and] using e

theorem rolling {scale bits prev n : ℕ} {xs : List ℕ}
    (hit : (roll scale bits prev xs).testBit n = true) :
    ∃ x ∈ xs, ∃ c, n + prev*scale = c + x*scale ∧ bits.testBit c = true := by
  induction xs generalizing prev n with
  | nil => simp [roll] at hit
  | cons x xs ih =>
    by_cases h : prev ≤ x
    · simp only [roll, if_pos h, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true] at hit
      have e : (x-prev)*scale + prev*scale = x*scale := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h]
      rcases hit with ⟨_,one|more⟩
      · exact ⟨x, List.mem_cons_self, _, by omega, one⟩
      · obtain ⟨w,hw,c,hc,hb⟩ := ih more
        exact ⟨w,List.mem_cons_of_mem x hw,c,by omega,hb⟩
    · simp [roll,h] at hit

theorem packed {clip pitch w code : ℕ} {l : List Site}
    (hw : ∀ u ∈ l, u.1 ≤ w)
    (h : (pack clip pitch l).testBit code = true) :
    ∃ a b : ℕ, code = pitch*a + b ∧ b ≤ w*a ∧ Choice l a b := by
  induction l generalizing code with
  | nil =>
    simp only [pack, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,0, by simp [h], Nat.zero_le _, Choice.nil⟩
  | cons u us ih =>
    simp only [pack, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨x,hx,c,e,hc⟩ := rolling h.2
    obtain ⟨t,y,ec,lim,proof⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem u hv)) hc
    have l := Nat.mul_le_mul_right x (hw u (List.mem_cons_self ..))
    refine ⟨x+t, u.1*x+y, ?_, ?_, Choice.cons hx proof⟩
    · rw [Nat.zero_mul, Nat.add_zero, ec, Nat.mul_comm x, Nat.add_mul] at e
      rw [Nat.mul_add]
      omega
    · rw [Nat.mul_add]; omega

theorem collected {p t j y bits : ℕ} {xs : List ℕ}
    (h : (collect p t j bits xs).testBit y = true) :
    ∃ x ∈ xs, ∃ z < p, y = j*x + z ∧ bits.testBit (p*(t-x)+z) = true := by
  induction xs with
  | nil => simp [collect] at h
  | cons x xs ih =>
    simp only [collect, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight] at h
    rcases h with ⟨le,bit,mask⟩ | rest
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at mask
      refine ⟨x, List.mem_cons_self, _, mask, by rw [Nat.mul_comm j]; omega, ?_⟩
      simpa only [Nat.add_comm] using bit
    · obtain ⟨x,hx,ok⟩ := ih rest
      exact ⟨x,List.mem_cons_of_mem _ hx,ok⟩

theorem slice {a b w t s z : ℕ}
    (small : s ≤ t) (bound : b ≤ w*a) (hz : z < w*t+1)
    (h : (w*t+1)*s + z = (w*t+1)*a + b) : s = a ∧ z = b := by
  rcases lt_trichotomy a s with lt|eq|gt
  · have m := Nat.mul_le_mul_left (w*t+1) (show a+1 ≤ s from lt)
    have n := Nat.mul_le_mul_left w (show a ≤ t by omega)
    rw [Nat.mul_succ] at m
    omega
  · subst a; exact ⟨rfl, Nat.add_left_cancel h⟩
  · have m := Nat.mul_le_mul_left (w*t+1) (show s+1 ≤ a from gt)
    rw [Nat.mul_succ] at m
    omega

theorem Grid.sound {g : Grid} (ok : g.ok = true) {y : ℕ}
    (h : g.out.testBit y = true) : Choice g.sites g.t y := by
  simp only [Grid.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨x,hx,z,hz,e,hb⟩ := collected (inside ok.2 h)
  have hw : ∀ u ∈ g.rest, u.1 ≤ g.width :=
    fun u hu => ok.1.1 u (List.mem_cons_of_mem _ hu)
  obtain ⟨a,b,eq,lim,c⟩ := packed hw hb
  obtain ⟨rfl,rfl⟩ := slice (Nat.sub_le g.t x) lim hz eq
  rw [e]
  have step := Choice.cons (u:=g.pivot) hx c
  rwa [Nat.add_sub_of_le (ok.1.2 x hx)] at step

end SunRaster
end

-- SunPanels
section
namespace SunRaster
abbrev Panel := ℕ × List ℕ

def masks : List Panel → ℕ
  | [] => 0
  | p :: ps => p.1 ||| masks ps

def stretch (d L : ℕ) (sel : List ℕ) : ℕ :=
  if d = 1 then L else roll d 1 0 sel

def check (q low high goal : ℕ) (ps : List Panel) : Bool :=
  let want := (1 <<< q) - 1
  (want &&& masks ps == want) &&
    ps.all (fun p =>
       (goal &&& roll 1 high 0 p.2 == goal) &&
       p.2.all (fun j => p.1 &&& (low >>> (q*j)) == p.1))

theorem stretch_bit {d L i : ℕ} {sel : List ℕ}
    (valid : ∀ x ∈ sel, L.testBit x = true)
    (h : (stretch d L sel).testBit i = true) :
    ∃ x, L.testBit x = true ∧ i = d*x := by
  by_cases e : d = 1
  · exact ⟨i,by simpa [stretch,e] using h,by simp [e]⟩
  rw [stretch,if_neg e] at h
  obtain ⟨x,hx,c,eq,hc⟩ := rolling h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hc
  exact ⟨x,valid x hx,by simpa [hc,Nat.mul_comm] using eq⟩

theorem mask_hit {r : ℕ} {ps : List Panel} (h : (masks ps).testBit r = true) :
    ∃ p ∈ ps, p.1.testBit r = true := by
  induction ps with
  | nil => simp [masks] at h
  | cons p ps ih =>
    simp only [masks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨p,List.mem_cons_self,a⟩
    · obtain ⟨v,hv,bit⟩ := ih b
      exact ⟨v,List.mem_cons_of_mem p hv,bit⟩

theorem panel_hit {q X Y goal r b : ℕ} {ps : List Panel}
    (ok : check q X Y goal ps = true)
    (hr : r < q) (hb : goal.testBit b = true) :
    ∃ x y, X.testBit x = true ∧ Y.testBit y = true ∧ q*b+r = x + q*y := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have bit : ((1 <<< q)-1 : ℕ).testBit r = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hr
  obtain ⟨p,hp,hm⟩ := mask_hit (inside ok.1 bit)
  obtain ⟨a,c⟩ := ok.2 p hp
  obtain ⟨j,hj,y,e,hit⟩ := rolling (inside a hb)
  have hi := inside (c j hj) hm
  rw [Nat.testBit_shiftRight] at hi
  simp only [Nat.mul_one, Nat.add_zero] at e
  exact ⟨_,y,hi,hit,by rw [e,Nat.mul_add];omega⟩

structure Panels where
  d : ℕ
  q : ℕ
  off : ℕ
  sel : List ℕ
  goal : ℕ
  rows : List Panel

def Panels.ok (p : Panels) (L H : ℕ) : Bool :=
  decide (0 < p.q) &&
  p.sel.all (fun x => L.testBit x) &&
  check p.q (stretch p.d L p.sel <<< p.off) H p.goal p.rows

theorem Panels.apply {p : Panels} {L H r b : ℕ}
    (ok : p.ok L H = true)
    (hr : r < p.q) (hb : p.goal.testBit b = true) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      p.q*b + r = p.off + p.d*x + p.q*y := by
  simp only [Panels.ok, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨a,y,hh,hy,e⟩ := panel_hit ok.2 hr hb
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨x,hx,eq⟩ := stretch_bit ok.1.2 hh.2
  exact ⟨x,y,hx,hy,by omega⟩

end SunRaster
end

-- SunRasterStep
section
namespace SunRaster
open Finset SunRows SunSupports

def Legal {k : ℕ} (need : Fin k → ℕ) (i : Fin k) (x : ℕ) : Prop :=
  0 < x ∧ need i ∣ x ∧ x ∣ Cap i

instance {k : ℕ} (need : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    Decidable (Legal need i x) := by unfold Legal; infer_instance

def ids (l : ℕ) (us : List Site) : List ℕ := us.map fun u => l + u.1

def menu {k : ℕ} (need a : Fin k → ℕ) (l d : ℕ) (u : Site) : Bool :=
  if h : l+u.1 < k then
    let i : Fin k := ⟨l+u.1,h⟩
    u.2.all fun x => decide (Legal need i (a i+d*x))
  else false

variable {k : ℕ} {need a : Fin k → ℕ} {l d t y : ℕ} {us : List Site}

theorem use_choice (c : Choice us t y)
    (goods : us.all (menu need a l d) = true)
    (nd : (ids l us).Nodup)
    (base : ∀ i, Legal need i (a i)) :
    ∃ f : Fin k → ℕ, (∀ i, Legal need i (f i)) ∧
      (∀ i : Fin k, i.val ∉ ids l us → f i = a i) ∧
      (∑ i, f i) = (∑ i, a i) + d*t ∧
      (∑ i, f i * i.val) = (∑ i, a i * i.val) + d*(l*t + y) := by
  induction c with
  | nil => exact ⟨a,base,fun _ _ => rfl,by simp,by simp⟩
  | @cons u x t y us hx _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at goods
    rw [show ids l (u::us) = (l+u.1) :: ids l us by rfl, List.nodup_cons] at nd
    obtain ⟨f,hf,off,w,z⟩ := ih goods.2 nd.2
    have idx : l+u.1 < k := by
      by_contra h
      have bad := goods.1
      simp [menu,h] at bad
    let p : Fin k := ⟨l+u.1,idx⟩
    have eq : f p = a p := off p nd.1
    let g := fun j : Fin k => f j + if j = p then d*x else 0
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = p
      · subst j
        have valid := goods.1
        simp only [menu, dif_pos idx, List.all_eq_true, decide_eq_true_eq] at valid
        simpa only [g, if_true, eq] using valid _ hx
      · simpa only [g, if_neg h, Nat.add_zero] using hf j
    · intro j hj
      have n : j.val ≠ l+u.1 ∧ j.val ∉ ids l us := by simpa only [ids,List.map_cons,List.mem_cons,not_or] using hj
      have e : j ≠ p := fun h => n.1 (congrArg Fin.val h)
      simp [g,e,off j n.2]
    · simp only [g, sum_add_distrib, w, Finset.sum_ite_eq', mem_univ, if_true]
      ring
    · simp only [g, Nat.add_mul, sum_add_distrib, z, ite_mul, Nat.zero_mul,
        sum_ite_eq', mem_univ, if_true, p]
      ring

theorem agree {b : Fin k → ℕ} (g : us.all (menu need a l d) = true)
    (eq : ∀ i : Fin k, i.val ∈ ids l us → b i = a i) :
    us.all (menu need b l d) = true := by
  rw [List.all_eq_true] at g ⊢
  intro u hu
  have h := g u hu
  by_cases e : l + u.1 < k
  · have he := eq ⟨l+u.1,e⟩ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simpa only [menu, dif_pos e, he] using h
  · simp [menu, e] at h

theorem two {b q r z : ℕ} {L H : Grid}
    (left : L.ok = true) (right : H.ok = true)
    (base : ∀ i, Legal need i (a i))
    (ls : L.sites.all (menu need a l d) = true)
    (hs : H.sites.all (menu need a r q) = true)
    (nd : (ids l L.sites ++ ids r H.sites).Nodup)
    (x : L.out.testBit b = true) (y : H.out.testBit z = true) :
    HasMoment need ((∑ i, a i) + d*L.t + q*H.t)
      ((∑ i, a i * i.val) + d*(l*L.t + b) + q*(r*H.t + z)) := by
  rw [List.nodup_append] at nd
  obtain ⟨f,ok,off,w,u⟩ := use_choice (Grid.sound left x) ls nd.1 base
  have ready := agree (b:=f) hs (fun i hi => off i (fun e => nd.2.2 i.val e i.val hi rfl))
  obtain ⟨g,h,_,w',u'⟩ := use_choice (Grid.sound right y) ready nd.2.1 ok
  exact ⟨g,h,by rw [w',w],by rw [u',u]⟩

end SunRaster
end

-- SunReflect
section
namespace SunRows
open Finset

private theorem rev_cap {k : ℕ} (i : Fin k) : Cap i.rev = Cap i := by
  unfold Cap
  have u : k-1-i.rev.val = i.val := by rw [Fin.val_rev]; omega
  have v : i.rev.val = k-1-i.val := by rw [Fin.val_rev]; omega
  rw [u,v,mul_comm]

theorem rev_guard {k P R Q : ℕ} {a : Fin k → ℕ} (g : Guard P R a)
    (q : P ∣ R + Q + (k-1)) : Guard P Q (fun i => a i.rev) := by
  intro p hp pk i h
  rw [← rev_cap i]
  apply g p hp pk
  have s := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans q) h
  rwa [show R+Q+(k-1) - (Q+i.val) = R+i.rev.val by rw [Fin.val_rev]; omega] at s

theorem rev_moment {k : ℕ} (a : Fin k → ℕ) :
    (∑ i, a i * i.val) + (∑ i : Fin k, a i.rev * i.val) = (∑ i, a i) * (k-1) := by
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin k => a i.rev * i.val)
  change ∑ i : Fin k, a i.rev.rev * i.rev.val = ∑ i : Fin k, a i.rev * i.val at h
  simp only [Fin.rev_rev] at h
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  congr 1
  rw [Fin.val_rev]
  omega

theorem reflect {k T z w : ℕ} (h : Hit k T z) (e : T ∣ z+w) : Hit k T w := by
  obtain ⟨P,R,a,hp,_,ha,g,small,per,hz⟩ := h
  let Q := (P - (R + (k-1)) % P) % P
  have q : P ∣ R+Q+(k-1) := by
    apply Nat.dvd_of_mod_eq_zero
    let u := R+(k-1)
    have s := Nat.mod_lt u hp
    rw [show R+Q+(k-1) = u + ((P-u%P)%P) by dsimp [Q,u]; omega]
    rw [Nat.add_mod_mod,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le s.le,Nat.mod_self]
  have mass : (∑ i : Fin k, a i.rev) = ∑ i, a i := Equiv.sum_comp Fin.revPerm a
  refine ⟨P,Q,(fun i => a i.rev),hp,Nat.mod_lt _ hp,?_,rev_guard g q,?_,?_,?_⟩
  · intro i
    simpa only [rev_cap] using ha i.rev
  · rwa [mass]
  · rwa [mass]
  rw [mass]
  apply Nat.ModEq.add_left_cancel hz
  apply (Nat.modEq_zero_iff_dvd.mpr (per.trans e)).trans
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  have idn :
      (∑ i, a i) * R + (∑ i, a i * i.val) +
        ((∑ i, a i) * Q + (∑ i : Fin k, a i.rev * i.val)) =
        (∑ i, a i) * (R+Q+(k-1)) := by
    rw [Nat.mul_add, Nat.mul_add, ← rev_moment a]
    omega
  rw [idn]
  exact Nat.mul_dvd_mul_left _ q

end SunRows
end

-- SunIntervals
section
open SunSupports
namespace SunRows

/-- A whole congruence class is good at the final common period T. -/
def Good (k T m x : ℕ) : Prop := ∀ z, z ≡ x [MOD m] → Hit k T z

/-- A chosen representative of an interval need not be reduced modulo m. -/
def Run (k T m a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → Good k T m x

theorem Good.induce {k T m x u y : ℕ} (h : Good k T m x)
    (d : m ∣ u) (e : y ≡ x [MOD m]) : Good k T u y :=
  fun z hz => h z ((hz.of_dvd d).trans e)

theorem run_of_span {k T P R S lo hi : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (s : Span d S lo hi) :
    Run k T (S*P) (S*R+lo) (S*R+hi) := by
  intro x l h z eq
  apply span_hit (Z := x-S*R) c s (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show S*R ≤ x by omega)]

theorem Run.trim {k T m a b c d : ℕ} (p : Run k T m a b)
    (l : a ≤ c) (h : d ≤ b) : Run k T m c d :=
  fun x lo hi => p x (l.trans lo) (hi.trans_le h)

theorem Run.join {k T m a b c d : ℕ} (p : Run k T m a b)
    (q : Run k T m c d) (l : c ≤ b) : Run k T m a d := by
  intro x lo hi
  by_cases e : x < b
  · exact p x lo e
  · exact q x (by omega) hi

theorem Run.translate {k T m a b c d u : ℕ} (p : Run k T m a b)
    (div : m ∣ u) (start : c ≡ a [MOD m]) (width : a+d ≤ b+c) :
    Run k T u c d := by
  intro x lo hi
  apply (p (a+(x-c)) (by omega) (by omega)).induce div
  have s := start.add_right (x-c)
  rwa [Nat.add_sub_of_le lo] at s

theorem Good.reflect {k T m x y : ℕ} (h : Good k T m x)
    (pos : 0 < T) (d : m ∣ T) (e : m ∣ x+y) : Good k T m y := by
  intro z hz
  let w := T - z%T
  have sum : T ∣ w+z := by
    have q : T ∣ w+z%T := by
      dsimp [w]
      rw [Nat.sub_add_cancel (Nat.mod_lt z pos).le]
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod_mod]
    exact Nat.mod_eq_zero_of_dvd q
  have e' : w+z ≡ x+y [MOD m] := (Nat.modEq_zero_iff_dvd.mpr
    (d.trans sum)).trans (Nat.modEq_zero_iff_dvd.mpr e).symm
  exact SunRows.reflect (h w (Nat.ModEq.add_right_cancel hz e')) sum

theorem Run.reverse {k T m a b c d : ℕ} (p : Run k T m a b)
    (pos : 0 < T) (dv : m ∣ T) (start : m ∣ b-1+c)
    (width : a+d ≤ b+c) : Run k T m c d := by
  intro y lo hi
  let x := b-1-(y-c)
  have xx : x+y = b-1+c := by dsimp [x]; omega
  apply (p x (by omega) (by omega)).reflect pos dv
  rwa [xx]

/-- A gap list may be redundant, unsorted or overlapping. -/
abbrev Ranges := List (ℕ × ℕ)
def Inside (x : ℕ) (g : Ranges) : Prop := ∃ j ∈ g, j.1 ≤ x ∧ x < j.2

def Screen (k T m : ℕ) (g : Ranges) : Prop :=
  ∀ z, z < T → Hit k T z ∨ Inside (z % m) g

theorem Screen.start (k T m : ℕ) (pos : 0 < m) : Screen k T m [(0,m)] :=
  fun z _ => Or.inr ⟨(0,m),by simp,Nat.zero_le _,Nat.mod_lt z pos⟩

theorem Screen.finish {k T m : ℕ} (p : Screen k T m []) (pos : 0 < T) : Cover k := by
  refine ⟨T,pos,fun z hz => (p z hz).resolve_right ?_⟩
  rintro ⟨i,h,_⟩
  exact List.not_mem_nil h

theorem Screen.lift {k T m n : ℕ} {g h : Ranges} (p : Screen k T m g)
    (d : m ∣ n) (pos : 0 < n)
    (copy : ∀ x, x < n → Inside (x % m) g → Inside x h) : Screen k T n h := by
  intro z hz
  apply (p z hz).imp_right
  intro a
  apply copy _ (Nat.mod_lt z pos)
  rwa [Nat.mod_mod_of_dvd _ d]

def cut (a b : ℕ) (g : Ranges) : Ranges :=
  g.flatMap fun j =>
    (if j.1 < min j.2 a then [(j.1,min j.2 a)] else []) ++
    (if max j.1 b < j.2 then [(max j.1 b,j.2)] else [])

theorem Screen.subtract {k T m a b : ℕ} {g : Ranges} (p : Screen k T m g)
    (r : Run k T m a b) : Screen k T m (cut a b g) := by
  intro z hz
  rcases p z hz with yes | ⟨j,hj,l,u⟩
  · exact Or.inl yes
  by_cases lo : a ≤ z % m
  · by_cases hi : z % m < b
    · exact Or.inl (r _ lo hi z (Nat.mod_modEq z m).symm)
    · right
      refine ⟨(max j.1 b,j.2),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
        (Or.inr ?_)⟩,max_le l (by omega),u⟩
      simp [show max j.1 b < j.2 by omega]
  · right
    refine ⟨(j.1,min j.2 a),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
      (Or.inl ?_)⟩,l,lt_min u (by omega)⟩
    simp [show j.1 < min j.2 a by omega]
end SunRows
end

-- SunSweep
section
namespace SunRows

def copies (m f : ℕ) (g : Ranges) : Ranges :=
  (List.range f).flatMap fun i => g.map (fun j => (j.1 + m*i,j.2 + m*i))

theorem Screen.replicate {k T m f : ℕ} {g : Ranges} (s : Screen k T m g)
    (hm : 0 < m) (hf : 0 < f) : Screen k T (m*f) (copies m f g) := by
  refine s.lift (dvd_mul_right m f) (Nat.mul_pos hm hf) ?_
  intro x h inside
  rcases inside with ⟨j,hj,l,u⟩
  have lim : x / m < f := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
  refine ⟨(j.1+m*(x/m),j.2+m*(x/m)),List.mem_flatMap.mpr
    ⟨x/m,List.mem_range.mpr lim,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,?_,?_⟩ <;>
    dsimp only <;> have := Nat.mod_add_div x m <;> omega

def sweep (g : Ranges) : Ranges → Ranges
  | [] => g
  | j::js => sweep (cut j.1 j.2 g) js

theorem Screen.sweep {k T m : ℕ} {g rays : Ranges} (s : Screen k T m g)
    (h : ∀ j ∈ rays, Run k T m j.1 j.2) :
    Screen k T m (SunRows.sweep g rays) := by
  induction rays generalizing g with
  | nil => exact s
  | cons j js ih =>
    exact ih (s.subtract (h j (List.mem_cons_self ..)))
      (fun l hl => h l (List.mem_cons_of_mem j hl))

structure Stage where
  factor : ℕ
  rays : Ranges

def ValidStage (k T m : ℕ) (s : Stage) : Prop :=
  0 < s.factor ∧ ∀ j ∈ s.rays, Run k T (m*s.factor) j.1 j.2

def Sound (k T m : ℕ) : List Stage → Prop
  | [] => True
  | s::ss => ValidStage k T m s ∧ Sound k T (m*s.factor) ss

def gaps (m : ℕ) (g : Ranges) : List Stage → Ranges
  | [] => g
  | s::ss => gaps (m*s.factor) (sweep (copies m s.factor g) s.rays) ss

theorem Screen.complete {k T m : ℕ} {g : Ranges} {stages : List Stage}
    (s : Screen k T m g) (hp : 0 < m) (ht : 0 < T)
    (h : Sound k T m stages) (done : gaps m g stages = []) : Cover k := by
  induction stages generalizing m g with
  | nil =>
    simp only [gaps] at done
    subst g
    exact s.finish ht
  | cons a as ih =>
    simp only [Sound] at h
    exact ih ((s.replicate hp h.1.1).sweep h.1.2) (Nat.mul_pos hp h.1.1) h.2 done

theorem certified {k T : ℕ} {stages : List Stage}
    (ht : 0 < T) (h : Sound k T 1 stages)
    (done : gaps 1 [(0,1)] stages = []) : Cover k :=
  (Screen.start k T 1 (by decide)).complete (by decide) ht h done

theorem certified_from {k T m : ℕ} {stages : List Stage}
    (ht : 0 < T) (hm : 0 < m) (h : Sound k T m stages)
    (done : gaps m [(0,m)] stages = []) : Cover k :=
  (Screen.start k T m hm).complete hm ht h done

end SunRows
end

-- SunBands14
section
namespace SunBands

def Band (k T P R S : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ b ∈ xs, SunRows.Run k T (S*P) (S*R+b.1) (S*R+b.2)






















































































































































































def needed14_38 : List (ℕ × ℕ) := [(3907652,11847812)]

def Needed14_38 : Prop := Band 14 5443200000 840 175 1080000 needed14_38

def needed14_40 : List (ℕ × ℕ) := [(6122418,9429938)]

def Needed14_40 : Prop := Band 14 5443200000 840 124 1080000 needed14_40

def needed14_42 : List (ℕ × ℕ) := [(3763659,9359139)]

def Needed14_42 : Prop := Band 14 5443200000 840 129 1080000 needed14_42

def needed14_44 : List (ℕ × ℕ) := [(2465824,12411004)]

def Needed14_44 : Prop := Band 14 5443200000 840 271 1080000 needed14_44

def needed14_45 : List (ℕ × ℕ) := [(7977391,9139471), (9141091,9734011), (6577171,6749971), (6751051,6890371)]

def Needed14_45 : Prop := Band 14 5443200000 840 9 1080000 needed14_45

def needed14_46 : List (ℕ × ℕ) := [(3047151,10835841)]

def Needed14_46 : Prop := Band 14 5443200000 840 401 1080000 needed14_46

def needed14_47 : List (ℕ × ℕ) := [(3440082,11977842)]

def Needed14_47 : Prop := Band 14 5443200000 840 66 1080000 needed14_47

def needed14_48 : List (ℕ × ℕ) := [(3440082,11977842)]

def Needed14_48 : Prop := Band 14 5443200000 840 306 1080000 needed14_48

def needed14_50 : List (ℕ × ℕ) := [(6265044,11769300)]

def Needed14_50 : Prop := Band 14 5443200000 840 41 1080000 needed14_50

def needed14_51 : List (ℕ × ℕ) := [(3734314,12527134)]

def Needed14_51 : Prop := Band 14 5443200000 840 391 1080000 needed14_51

def needed14_52 : List (ℕ × ℕ) := [(4376597,12570017)]

def Needed14_52 : Prop := Band 14 5443200000 840 100 1080000 needed14_52

def needed14_56 : List (ℕ × ℕ) := [(2955408,8490948)]

def Needed14_56 : Prop := Band 14 5443200000 840 409 1080000 needed14_56

def needed14_57 : List (ℕ × ℕ) := [(3751653,11945073)]

def Needed14_57 : Prop := Band 14 5443200000 840 313 1080000 needed14_57

def needed14_58 : List (ℕ × ℕ) := [(2423699,9790379)]

def Needed14_58 : Prop := Band 14 5443200000 840 256 1080000 needed14_58

def needed14_59 : List (ℕ × ℕ) := [(1975369,10752529)]

def Needed14_59 : Prop := Band 14 5443200000 840 16 1080000 needed14_59

def needed14_60 : List (ℕ × ℕ) := [(4501046,12648566)]

def Needed14_60 : Prop := Band 14 5443200000 840 91 1080000 needed14_60

def needed14_61 : List (ℕ × ℕ) := [(2315897,11482937)]

def Needed14_61 : Prop := Band 14 5443200000 840 136 1080000 needed14_61















































































end SunBands
end

-- SunRasterBands
section
namespace SunRaster
open SunRows SunSupports SunBands Finset

def circle (lo hi : ℕ) := ((1 <<< (hi-lo))-1 : ℕ) <<< lo

theorem bit_circle {lo hi i : ℕ} (hl : lo ≤ i) (hu : i < hi) :
    (circle lo hi).testBit i = true := by
  rw [circle, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

def window (w : ℕ) (p : Panels) (b : ℕ × ℕ) : Bool :=
  let lo := (b.1-w)/p.q
  let hi := (b.2-w)/p.q
  let c := circle lo hi
  w + p.q*lo == b.1 && w + p.q*hi == b.2 && c &&& p.goal == c

theorem represent {w L H Z : ℕ} {p : Panels} {b : ℕ × ℕ}
    (ok : p.ok L H = true)
    (test : window w p b = true)
    (low : b.1 ≤ Z) (high : Z < b.2) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      Z = w + p.off + p.d*x + p.q*y := by
  have hq := ok
  simp only [Panels.ok,Bool.and_eq_true,decide_eq_true_eq] at hq
  have pos := hq.1.1
  simp only [window,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,c⟩,mask⟩ := test
  have lw : w ≤ Z := (Nat.le_add_right _ _).trans (a.le.trans low)
  rw [← a] at low
  rw [← c] at high
  have bot : (b.1-w)/p.q ≤ (Z-w)/p.q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  have top : (Z-w)/p.q < (b.2-w)/p.q := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm]
    omega
  have goal := inside mask (bit_circle bot top)
  obtain ⟨x,y,u,v,e⟩ := Panels.apply ok (Nat.mod_lt (Z-w) pos) goal
  have eq := Nat.mod_add_div (Z-w) p.q
  exact ⟨x,y,u,v,by omega⟩

def guardTest {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) : Prop :=
  ∀ p : Fin k, p.val.Prime → ∀ i : Fin k,
    Nat.gcd P (p.val ^ Nat.log p.val k) ∣ R + i.val →
    p.val ^ (Cap i).factorization p.val ∣ need i

instance {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) :
    Decidable (guardTest P R need) := by unfold guardTest; infer_instance

def Inputs {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Prop :=
  (0 < P ∧ R < P ∧ guardTest P R need ∧ S ≤ (k-1).factorial ∧ S*P ∣ T) ∧
  (∀ i : Fin k, Legal need i (a i)) ∧
  L.sites.all (menu need a l p.d) = true ∧
  H.sites.all (menu need a r p.q) = true ∧
  (ids l L.sites ++ ids r H.sites).Nodup ∧
  (∑ i, a i) + p.d*L.t + p.q*H.t = S ∧
  (∑ i, a i * i.val) + p.d*(l*L.t) + p.q*(r*H.t) = w + p.off

instance {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Decidable (Inputs T P R S w l r need a L H p) := by
  unfold Inputs; infer_instance

theorem bands {k T P R S w l r : ℕ} {need a : Fin k → ℕ}
    {L H : Grid} {p : Panels} {xs : List (ℕ × ℕ)}
    (gl : L.ok = true) (gh : H.ok = true)
    (valid : Inputs T P R S w l r need a L H p)
    (ok : p.ok L.out H.out = true) (all : xs.all (window w p) = true) :
    Band k T P R S xs := by
  obtain ⟨⟨hp,hr,guard,sm,dv⟩,base,ls,hs,nd,sum,mom⟩ := valid
  have cond : Conditions T P R S need :=
    ⟨hp,hr,fun p pr hi => guard ⟨p,hi⟩ pr,sm,dv⟩
  intro b hb
  apply run_of_span cond
  intro Z lo hi
  obtain ⟨x,y,u,v,e⟩ := represent ok (List.all_eq_true.mp all b hb) lo hi
  have good := two gl gh base ls hs nd u v
  rw [sum] at good
  rw [e,← mom]
  convert good using 1
  ring

end SunRaster
end

-- Raster14R038
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL38 : Grid := ⟨10, 1421, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399]), [(10, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1133, 1151, 1259, 1279, 1343]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 899, 944, 959, 1007, 1049, 1119, 1133, 1151, 1199, 1259, 1343, 1399])], addDigits 0x8002280000008000002000000208000001200000200000080208002288218400080000000000080002000080202 12884 0x20000000080000000000000000000000000000000004800000000020004000000000000000000820000800000020880000800020000000000000020000008000800000800000020000004000800000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000200000000800000208000008001008000000240200204800000008203881000a4820100800004800b000281208000800208a400000000002010808888002080040000000000000000208800000200000000020000000000000600020000001001000000000000000010000001000000000000000000000000001000000800000000800000000000000000000000000000020000000000000000000000801000000000000004000000000000004000000004000000000a00000000000000000000000000200004181110ba976d39e884133589740499108a49269000600210108100100144158a6028d094005c4f4427a4300a442a05682485054007542031ba11a40420f34240510d601000008000000000244000008000000000040000000000000000000000000000040000000000000040000000000000000000000000000000200008200200200000000000200200000000000000000000000020000000002000080000000008000a0000000800000002000020080000000000080000100020000800020020020800000000000000400820028030000020000200020808004000004200820020020000000800020820080800002028062800020820020120802820022100022828000000010000000000000000002000000000000000000000000000000000200000000000000000000008000000000000000000000000008000000000000000000000000000000000000800000000000000000000001008002048000000000120000000040100000004000000100080020008840004d0a0000000000000000000000000000002010002402012000000000080200020000000000000200800008000009000000000001000000400000001001021000000000000000010000000008000001020000000000000021008000020000000158434c46454892c61531cc4064817946c365a4d04de797c9edcf50b4cd74bac24586562e60b4812081504b87650ad50085d168d20dc8218d4c44cc49f1ce0495372cd002010000082906808a808001200440008041800008000000000000000000844040000081000000002002e200000440a102022000002120010002a2000081000024010202000000210000000002400000000000000000000300000000000000000002010000000000000100800000000000000080000000000000000000010000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000080000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000800000000000000000000000000000000020a00800080004000000000000000080000000200000000000000000002000020020800000000000020000120a0000080002000210003402002002200000002000000101002010100000081020002002080000102082000000000000000000088002000802081000000000002008010020200200002010210000000000203220000000000000101010000100000001001004000000000100000000001000000000000000000000001010000400104000000000000010100000001000000010000000100000100000000010001400000000000000000000001001000010001000000000000000000100400080100100005000000110101100401000011000000000000100100000100010010010004004000000100100010000550040504400504400100110004005140004005000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL38 : gridL38.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH38 : Grid := ⟨10, 1833, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 165, 209, 297, 341, 374, 385, 429, 451, 484, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1375, 1397, 1529, 1573]), [(0, [0, 33, 99, 198, 495, 627, 1023, 1122, 1287]), (9, [0, 33, 99, 132, 198, 297, 429, 495, 891]), (3, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635, 1115, 1275]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 205]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 203, 273, 329, 413, 441]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 255])], subDigits 0x3f8 17520 0x4000000000000080000000000400200000000000200000240880655820040120088224c002050050214873ffffffb8f4295000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH38 : gridH38.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R038
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need38 : Fin 14 → ℕ := ![25025, 11264, 891, 1, 1, 675, 1, 7, 27, 1024, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base38 : Fin 14 → ℕ := ![25025, 11264, 17820, 1, 1, 2700, 1, 3780, 540, 1024, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels38 : Panels := ⟨1, 540, 1983903, [], subDigits 0x4 21204 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x400800800028000000880808802008000008000000000000800800000800080000000020020000000800800000002a00202822002820000800880020028a00020028, [3674, 3690]), (0x80000000000000000000000000000080080000000000000000000080000080000000000002000000000000000000000000, [3674, 3693]), (0x8000000000000000000000000000000000, [3675, 3684]), (0x808000200082000000000000008080000000800000008000000080000080000000008000a000000000000000000000000008000080008000000000000000000802, [3675, 3690]), (0x10400000000000010000080100000000010001080000000000011000000000000000808000000800000008000000000000000800000000000000000000000000000, [3676, 3677]), (0x8000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000, [3676, 3681]), (0x8000000000000000000000000000000000000020000000000000000000000000000000000000000, [3676, 3691]), (0x40000001000000000000000000000001000100000000000000000000000000000000008000000000000000000000000000000000000000000, [3676, 3692]), (0x4000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3676, 3697]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3677, 3684]), (0x10000000000000000000000010400000400000000000012010010000000000010000000000010080000000400100010010400000010410000000000000000000440010, [3677, 3693]), (0x400000000000000000000000000000000000000000000000000000000, [3678, 3681]), (0x100000040000000000000000000000000000100000000000000000000000, [3678, 3687]), (0x1000, [3678, 3691]), (0x10000000000000000000000000000400000000000000000000000000000000010400000000002000000000000000040000000000000000000000000000000, [3678, 3693]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000, [3679, 3681]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3679, 3684]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3679, 3687]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3680, 3684]), (0x100000000000000000000000000000000000000000000000000000008000000000000000000000000000000040000000000000000000000000000000000000000, [3681, 3684]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3681, 3687]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3681, 3689]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3681, 3690]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000, [3682, 3684]), (0x200000000000000000000000000000000000000000000000000000000000008000100000108000000000000000800000000000, [3682, 3687]), (0x4000000000000000000000004000000000000000000000000000000001000000000000000000, [3682, 3688]), (0x800004148340454000008002200040004000040000000000000000000220200000408000000010013100000220500101000000001000000150000000000012008001, [3682, 3690]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3682, 3693]), (0x100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3682, 3697]), (0x800000000000000000000100, [3682, 3698]), (0xac21a62322a449630a98e6203240bca361b2d26826f3cbe4f6e7a85a66ba5d6122c32b17305a409040a825c3b2856a8042e8b46906e410c6a6226624f8e7024a9b96680, [3683]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3684, 3687]), (0x100000000000000000000000000000000000000000000000000000000000000000000, [3684, 3690]), (0x400000000000000000001004000000000000000000000000000002000000000008008000000000000000080000000000000000000000000000000008000000000000000, [3684, 3692]), (0x100000000000000100000000100000000, [3684, 3698]), (0x100000000000000000000000000000000000000000000000000000, [3685, 3687]), (0x80400102400000000001000000002000000000000000000004001000400000268000000000000000000000000000000010080012000010000000000, [3685, 3690]), (0x200000000000000000042000000400000000000000000000000000000000000000010080000000000, [3685, 3693]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3686, 3687]), (0x400000000000000000000000000400000000000000000000000000000000000040000000, [3686, 3693]), (0x1000000000000000000000001000000001000000000000000000000, [3687, 3688]), (0x20000001401800000000010001000400000000200001001000000000000000041000040000000002000001001001000040040000000001000400000000000000000000, [3687, 3690]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [3687, 3693]), (0x40000000000000000000000000000000000000040000001000000040001000000000000001000000000040000000000001000000000040000000000000000000000, [3687, 3695]), (0x1000000000000000000000000000000000000000, [3687, 3696]), (0x1000000000000000, [3688, 3689]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3688, 3691]), (0x40000000000040000000000000000000000000004000000000000040000000000000000000000000, [3688, 3693]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3688, 3694]), (0x20000040000000000200000000000000000000000000000200000000000000200000000000000000000000000000000000040001001000000000, [3689, 3690]), (0x8000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3689, 3697]), (0x20000000000000020000000000000000000000000000000000000000000000000, [3690, 3691]), (0x1000000000000000000000041000000000000040000000000000000000000000000000400000000000000000000000200000000000000000000000000, [3690, 3695]), (0x4000000000004000000000000000000000000000000000040000000040, [3690, 3698]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3691, 3695]), (0x4000000000000000000000000000000, [3691, 3696]), (0x4000000000, [3692, 3693]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3692, 3695]), (0x4, [3692, 3698]), (0x4000000, [3693, 3698])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs38 :
    Inputs 5443200000 840 175 1080000 396572 3 2 need38 base38 gridL38 gridH38 panels38 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows38 : panels38.ok gridL38.out gridH38.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected38 : Needed14_38 :=
  bands doneL38 doneH38 inputs38 rows38
    (xs := needed14_38) (by decide +kernel)

end SunCheck14
end

-- Raster14R040
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL40 : Grid := ⟨13, 959, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 755, 767, 799, 809, 863, 899, 944]), [(0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 599, 629, 639, 647, 674, 699, 799]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 566, 575, 599, 629, 639, 671, 674, 719, 767, 799, 809, 863])], addDigits 0x400000010010002643000e804c800024800009909800244844141c0500c0a896002084802486924096402820ca02240808b04a0824002080124092010108412882480a024248000841301020008100800000210c2000000011000000100020000200000000000000000000000020000000000018000000010008000000400000200610008009000a400400482002000000002008282000002084480000002c059c6d144049a7d3c9ac7b707783777f587d7c544547f3d9953143e350c515576157df7147d96965966135d55f153918f75749255758745d558d936d14df553ed71d1155c19597df759e0285db3366c3700000892a2000200001800908000000000000282020040002028800800a0000880000022800000800020000802004430080800080020022003020002000204000402c023c4008008001483004400000080600008400000010030000320008200304010002800000200002210a0102000820000c0240102000040001000000240008000201012208045100080900000000000000004008000001091180c8101008239a41b096480c0000048102240880020001820a000002208a20002238080108a80008200200002808c2038020008000002080a103a2a808000080820082c00020a082040002200200080320cc08108a239263bcb6480c00100481203008800b0283820a200802228822212232280008a8010c1a0200802908ca032080c08200280690a1a3aba822402c80c22082800820a2a0082820200a208c4b00cc093c8fffff76f5dfffdffffcfff6f5ffffffffffffd7effffffff7ff7ffffbfdffff7ffffffff7fffff7fffdffff7ffffbfcf77f7ffffff7ffdfffcfdffbffffdfbfffbff3fde7bff7fffffebfcffbffeffffffbf7fdf7d7ffffeffcffffcdffffdf7ffbffffef5ffffff7fffddef3fefdfff7fffffbfdbdefdffffdfffefffffffff7fffff5fef7dfd7fbfefff3f7fffffffffffffff7fffffffffff7fe7fbffffff7ddffbe5f5ffffffffefbfffffff7fffdfbfeffedfffff7d5fffffef9fddfff77dffff3f7bffffffffdfffeffffff7df7ffffffdefeddd7fbefdff7ffffffffffffffdff7bff5fffffef7ee5f7fffebf5bc6dfe46a9a7f3c9beff784e93775f587b5c747567f7d99d33c9c3dccc55566957df77659f6b4db6617dd45f357dd9fff5cf3df6da51575bec976d74f67c7ed75d1d55fdbdb5dff5be4eec7ffa76ebfffe4dfee9a127b3edfeff79cddb7fdff6fbdb3cf66fdfd8bf37d9d6dfcef55bfff7fefbbdbeebfbf7e3fff6fff7fbdbfff5cf7f7efd5bf7f3aeffe7f6fffeffdf5d3f7ffdbdffdffdffeefe5ff8f7fffffffffffdffffffffff7fffffffffffffffffffdffffbfffffdf7ff7ff7fffff7fffffddffdffffffffbfffffdffbbeff7fffff7ff7fffdf7dffffbdfffffbfffbfdbfdcbfffdff7fffb7dfdbb7ffff77ddff9f535fffffffeffbf7ffeff7fffdfdfefffddfffffddfffffffdfddffff7dffff7e7ffffffdeffb7ffffffbf7dffdff9e7df7cf4dffdbfdbffbfdefdbfffffdfdff7d7dfffffdf73b7ff37efc37820104902a010200200840608008000800001211010042c4a408c08860220a0082000020000042820120008000804c308801008a0080820282028142809200020c244223a02020080005820248410040a23820099f6c80834000009810c08008b84a68a8b280803228030040b30aa0d1ea0208ad8629014498e8222804282e4080220ca280d0ea0a402480689080181002082a8280042208240a102a041901400403200924c984c02028086222080a02204a4cb3bb0282760c80e38ac1300a48008000c5a430406011a00080008840308821000000186020431201828000b4020c24600124200000000d1208407081000412042220810443243048612608000a4040041209020244a4c2418202382a804080100004114b248140009a08a04270888108a892ea00a0433601c0301804128e2e48812424a200a415931840a19000202808328124000104100081140080005000300100004080804000104004a0080000000000412 332 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL40 : gridL40.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH40 : Grid := ⟨11, 1424, (8, [0, 7, 14, 21, 35, 49, 56, 77, 119, 161, 182, 245, 371, 497, 560, 749, 1127]), [(11, [0, 176, 352, 528, 704]), (3, [0, 16, 48, 64, 160, 208, 496, 640]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715]), (4, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (7, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729, 918, 1053]), (5, [0, 5, 10, 25, 30, 40, 65, 85, 100, 130, 205, 265, 310, 400, 625, 805, 940])], addDigits 0x20122a353e4647d760138ca8341a9524a80eb690cc31830f0b4241b2de42aa5a5544216de9deece179bd36ab0264578bd5022a8ec2ec1908e236ba295aca5ce0f6529b2f1d27ce2ea1dbe79912ab43127ab0964e19c4a10e8a122bdf0b81795b5be1dfaf87f89596993513ff65aae2b97a4a3360519bd2f4997f39729bdf48dae393eadb06699dcec1ffe9ec4e6f9a11aa4f0ae378fb17330f4fd363eb3fd4f3799766edfbaeb6dd2bb88bf8adfbefd8f37caf1d4583fbad5668a13b4bef0db9a8f3ff7840beff169bb8b60f78bf8f3f6f634fb22c6ffc4f5fbdeb99f527549db7ed3a7fdfeaaad9e2283f1e49fde36df7565f2fbdeb6a45ac1fb4a163f95eefa2f139fc3fdf3fd11fea3f3dbebcc8f4aafddfb1bf7cf5bf4fcea32ab3557dfe7fbfa52f557457edc3d7be3f67d3d3cba3ee3db937b7eef3ecb7ddfabb37dfa8ffeef6f3bebfb16e972f79f8f0b9e73feefdf951bf3aaf2ebfff3797f7f75e9f3c18bffd3319fdfddfaf7fb7bcd3a0d7b3ef59ff3f1fde7f6f71dfeea9db6fde8ee7a9f7977ef399ef66d3f3d9fbf3b5dd4bebbdfbafff9ffdfddaa3fffb453f241784ffdee7fce6daff93df7e7fbb1f6bf0ffed5faba7ffeb93e6dac8b7f72fb6c4e3dbfbdcca53939febc6ba6cfadcd9aba97f6ff1d9bb777fae5a25e0ff56ba377f7bbf5927d17fef7e7f3f2b8736975ab4fe3b364fcd619fc6effaebdb6f217ff783a6dee3bf2be39b9f75ce7afd5df7c7b75da8f4b378b6936f52b471ecf7f9743f6fd725f2f3f93d3c7b6fba8bf2b04b797ce6ae25ba65ff5f0b7cfdfa0c8fcdf3a963a63aadbdbcebf763ff49f73faecaf6d6faedbeb41db7b2fef37bf5ee55b5ef93f18fd1549dee372a120deecb70a49f18ab9d752beaadea3fabbb08ebef9bfaf6b2041 6132 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH40 : gridH40.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R040
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need40 : Fin 14 → ℕ := ![143, 275, 6237, 1, 1024, 27, 25, 1, 27, 7, 1, 22275, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base40 : Fin 14 → ℕ := ![143, 35200, 6237, 1, 5120, 17280, 3200, 1, 17280, 4480, 1, 22275, 56320, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels40 : Panels := ⟨1, 640, 911360, [], addDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 7572 0x0, [(0x1000000000000000000000000000000000000000000002000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1427, 1429, 1430, 1433, 1435, 1438]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1428, 1429, 1430, 1431, 1432, 1442]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1431, 1432, 1433, 1435, 1436]), (0x40000000400000040000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1433, 1435, 1438, 1440]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1429, 1430, 1438, 1439, 1441, 1442]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1425, 1430, 1431, 1434, 1435, 1436, 1437, 1439]), (0x1000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1426, 1428, 1429, 1430, 1431, 1432, 1442]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1426, 1429, 1430, 1431, 1434, 1439, 1442]), (0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1436]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1440]), (0x8000001240000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1438]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1430, 1431, 1432, 1433, 1434, 1439, 1442]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1430, 1431, 1433, 1436, 1439, 1441]), (0x20000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1427, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1429, 1430, 1431, 1432, 1434, 1435, 1440]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1429, 1430, 1434, 1436, 1437, 1439, 1441]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1428, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x40000000000000040200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1442]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1429, 1430, 1431, 1432, 1433, 1434, 1439]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1424, 1429, 1430, 1432, 1435, 1436, 1438, 1440]), (0x8000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1427, 1428, 1429, 1430, 1431, 1432, 1442]), (0x100000000000, [1425, 1426, 1427, 1429, 1430, 1433, 1434, 1435, 1438]), (0x400000000000000000000000000000000000000400000000000000000000000000000000000000400000000000000000000000000000000000000800000000, [1425, 1426, 1427, 1429, 1430, 1435, 1438, 1440]), (0x10000200000600008000000000010010002440400408000000a00000000000000400001000080008000000001000000000000000001000000000208240000202000000001000000000000, [1425, 1426, 1428, 1429, 1430, 1433, 1434, 1435, 1442]), (0x100800000000000000020000000000000004004001000000000004020040000000, [1425, 1426, 1428, 1429, 1431, 1432, 1433, 1434, 1439]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1428, 1429, 1432, 1433, 1434, 1439]), (0x200000000000000000000000000000000000200000000000000000000200000000000000000000000000000000000000000000, [1425, 1426, 1428, 1430, 1431, 1434, 1436, 1439]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1431, 1432, 1433, 1438, 1442]), (0x400000000000000000000000000000200000000000000000000010000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x2000000000400000000000000000000000400000200000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000200000, [1425, 1426, 1429, 1430, 1432, 1433, 1434, 1435, 1440]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1432, 1433, 1435, 1440]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1432, 1433, 1437, 1438, 1440]), (0x800000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1432, 1435, 1438, 1440]), (0x40000008000200000000000000000000000080000200000000008000000000000000000000000000000000000000080000000000000000000000000000000000000000000000008000, [1425, 1426, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x100000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1433, 1435, 1438, 1440]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1430, 1433, 1435, 1438, 1442]), (0x10000000000000000000000040000000000000000000000, [1425, 1426, 1429, 1430, 1434, 1438, 1439, 1442]), (0x2000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000, [1425, 1426, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x40000000000000000000000000000000000, [1425, 1426, 1431, 1432, 1433, 1434, 1437, 1439, 1442]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1428, 1429, 1430, 1431, 1433, 1435]), (0x800000000000400000000000000000000000000000000000000000, [1425, 1427, 1428, 1429, 1431, 1432, 1433, 1440]), (0x20000000000000000000, [1425, 1427, 1428, 1429, 1431, 1434, 1435, 1437, 1440]), (0x10000, [1425, 1427, 1428, 1430, 1431, 1432, 1433, 1434, 1438]), (0x8000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1428, 1430, 1431, 1432, 1433, 1435, 1442]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1428, 1430, 1431, 1434, 1435, 1436, 1439]), (0x2000000000000000000000000000000000000000000080080400000000000010400000000002000000000000080400000002400000000001000000080000400000400000000000000, [1425, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1429, 1430, 1431, 1433, 1434, 1437, 1439]), (0x2000000000000000000000000000000000000000000000000000000000, [1425, 1427, 1429, 1430, 1431, 1433, 1435, 1438, 1442]), (0x10000000000000000000000000000000000000000000000002000002000000000000000000000080000000000000000000080000000000000000000000000002080800000002002000000000000000, [1425, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x400000000002400000000000000000000000001000000000000000000000000000000000000000, [1425, 1427, 1429, 1430, 1433, 1434, 1435, 1438, 1442]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1428, 1429, 1430, 1431, 1433, 1435, 1438, 1440]), (0x800000000000000000000000000000000000000000000000000000000, [1425, 1428, 1429, 1432, 1433, 1434, 1435, 1436, 1437, 1439]), (0x40000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1428, 1430, 1431, 1432, 1434, 1435, 1436, 1437]), (0x10000000000000000000000000000000000000, [1425, 1428, 1430, 1431, 1433, 1434, 1435, 1440, 1442]), (0x800000000000, [1425, 1428, 1431, 1432, 1435, 1436, 1437, 1438, 1439]), (0x2008000000000000000000000000000000000000, [1425, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437]), (0x80000000002080000000000000002000000000000000000000080000000000000008000000000001000, [1425, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1442]), (0x80000010010000000000, [1425, 1429, 1430, 1431, 1434, 1438, 1439, 1442]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1425, 1429, 1430, 1432, 1433, 1434, 1435, 1436, 1440]), (0x80000000000000000000000000000000000000000000000000000000000000, [1425, 1429, 1430, 1433, 1434, 1435, 1436, 1438, 1442]), (0x10000000000000000010020080000000000000000000000000000000000000001000000000, [1425, 1429, 1430, 1435, 1436, 1437, 1438, 1440]), (0x200000000000000000000000000000000000000000000000000000, [1425, 1430, 1432, 1433, 1434, 1435, 1436, 1437, 1439]), (0x800000, [1425, 1431, 1432, 1433, 1434, 1435, 1436, 1437, 1438]), (0x20000000000000000000000000000, [1425, 1431, 1433, 1434, 1435, 1436, 1437, 1439]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1428, 1429, 1430, 1431, 1439, 1442]), (0x8000000000000000000000000000000000000000, [1426, 1427, 1428, 1429, 1430, 1433, 1435, 1438, 1441]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1431, 1432, 1433, 1435, 1438]), (0x80000000080000000000000000000000000000000000000000000000800000000000000000000000000000000000000002000000000000000000000000000, [1426, 1427, 1429, 1430, 1431, 1433, 1434, 1435, 1436]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1431, 1433, 1434, 1439, 1442]), (0x80000000000000000000000004000100000100000000000000040000000040000004000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1432, 1433, 1434, 1435, 1440]), (0x200100408080000000000000000000000820800000200800000001000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x4000000000000000000000000020000000000000000000000000000000000000000000000000000000000000020000000004000000000000000100000000000000000000000000000100000, [1426, 1427, 1429, 1430, 1433, 1434, 1435, 1440]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1429, 1431, 1432, 1433, 1435, 1436, 1437]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1430, 1431, 1432, 1433, 1435, 1436, 1439]), (0x10000000010000000000000000000000000000000000000000000000000000000000000000008000000000000, [1426, 1427, 1430, 1431, 1433, 1434, 1435, 1436, 1441]), (0x800000000000000000000000020000000200000020000000000000000000000800000000000000000000000000000000000102000000000000000000000000000000000000000000000000100, [1426, 1427, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1427, 1430, 1431, 1434, 1436, 1439, 1441]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000, [1426, 1428, 1429, 1430, 1433, 1434, 1435, 1436, 1437]), (0x800000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000, [1426, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x800000000000000000000000000000000000, [1426, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1442]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1432, 1435, 1436, 1438, 1442]), (0x20000000000000000000000000000220000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1433, 1435, 1436, 1438, 1440]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1426, 1429, 1430, 1433, 1435, 1438, 1440, 1441]), (0x200000000000000000000000000000000000, [1426, 1430, 1431, 1433, 1434, 1435, 1436, 1437, 1441]), (0x2000080000000000000000000000000000000000000000000, [1427, 1428, 1429, 1430, 1431, 1433, 1434, 1435, 1436]), (0x80000000000000000000000000000000000000, [1427, 1428, 1429, 1430, 1431, 1433, 1434, 1435, 1440]), (0x200000000000000000000004000000000000000000000000000000000000000002000000080000000000000000, [1427, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1439]), (0x200000000, [1427, 1428, 1429, 1432, 1434, 1435, 1437, 1442]), (0x200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000200000000000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1432, 1434, 1435, 1436, 1437]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000, [1427, 1428, 1430, 1431, 1432, 1436, 1439, 1441]), (0x8000000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1433, 1434, 1435, 1436, 1441]), (0x8000000000000000000000000000000000000000000000000000000020000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1434, 1435, 1436, 1437, 1438]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000040, [1427, 1428, 1430, 1431, 1434, 1435, 1436, 1441]), (0x200000000000000000000000000000000000000000000000000, [1427, 1428, 1430, 1431, 1436, 1437, 1439, 1442]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1428, 1431, 1432, 1435, 1436, 1437, 1438, 1439]), (0x80000000000000000082020000000000000000000000800000000080000080000000000000000000000002000000000, [1427, 1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1431, 1433, 1434, 1435, 1437, 1440]), (0x10000000400000080080000008000008008000000001004010000001200208080208000008000200040020000000040000000008000000200000000000000000000000000002000000080000, [1427, 1429, 1430, 1431, 1433, 1434, 1435, 1442]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1431, 1433, 1434, 1436, 1437, 1439]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1432, 1433, 1434, 1435, 1436, 1440]), (0x40000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000, [1427, 1429, 1430, 1433, 1434, 1435, 1437, 1442]), (0x4000000, [1427, 1431, 1432, 1433, 1435, 1436, 1437, 1438, 1439]), (0x8000000200000000008000000000000200000000000008000000000000000000000000008000000000000000000000000000000000000000000002000000000000000000000000000000000000, [1428, 1429, 1430, 1431, 1432, 1433, 1434, 1439]), (0x20000000000000000000000000, [1428, 1429, 1431, 1433, 1434, 1437, 1439, 1442]), (0x800000000000000000000000000000000000000000000000, [1428, 1429, 1432, 1433, 1434, 1435, 1437, 1441]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1428, 1430, 1431, 1432, 1433, 1434, 1435, 1436, 1437]), (0x8000000, [1428, 1430, 1431, 1432, 1434, 1435, 1436, 1437, 1438]), (0x598451440012793c9ac7b704483775f507958144447d3d0953141c250c415526157de7105986941966135d45f153918f755492556505055518c936114d6543ed71d1155c19595df759e02845b3066c37, [1429, 1430, 1431, 1432, 1433, 1434, 1435, 1440]), (0x8000000000000000000000000000000008000000000000000000000000000, [1429, 1430, 1431, 1432, 1433, 1434, 1439, 1442]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1429, 1430, 1431, 1432, 1433, 1435, 1437, 1440]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1429, 1430, 1431, 1432, 1433, 1435, 1438, 1440]), (0x8000000000000000000000000000000000000000000, [1429, 1430, 1431, 1433, 1434, 1435, 1436, 1437, 1442]), (0x20000000800000000000020000000000000000020000000000000000000000000000000000000000000000400000000000000000000000, [1429, 1431, 1432, 1433, 1434, 1435, 1437, 1439]), (0x20000000000010000000100000000200000000000000000000000000000000000000000000000008000000400000200610008001000200040040200000000000000028200000200448000000280, [1430, 1431, 1432, 1433, 1434, 1435, 1436, 1441]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000, [1430, 1432, 1433, 1434, 1435, 1436, 1438, 1441]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000008, [1431, 1432, 1433, 1434, 1435, 1436, 1437, 1442])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs40 :
    Inputs 5443200000 840 124 1080000 1275058 0 1 need40 base40 gridL40 gridH40 panels40 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows40 : panels40.ok gridL40.out gridH40.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected40 : Needed14_40 :=
  bands doneL40 doneH40 inputs40 rows40
    (xs := needed14_40) (by decide +kernel)

end SunCheck14
end

-- Raster14R042
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL42 : Grid := ⟨11, 969, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 159, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 255, 279, 299, 314, 323, 349, 377, 419, 449, 479, 485, 503, 524, 575]), [(11, [0, 143, 286, 429, 572, 715, 858]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 869, 880, 913]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 95, 99, 104, 125, 127, 149, 167, 188, 224, 279, 431, 511, 599, 863, 895]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 215, 223, 224, 255, 287, 299, 314, 335, 359, 377, 383, 399, 447, 449, 479])], subDigits 0x4049249a6db2da692cb2d9fe9aef2ebe6bffbfff3effffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 9180 0x4049249a6db2da692cb2d9fe9aef2ebe6bffbfff3effffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfb6db65964d2596d36d26017511d141d4004004c1400040000000000000000000000000000000000000000440441551000115555f55d8000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL42 : gridL42.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH42 : Grid := ⟨11, 1672, (2, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711, 999, 1143, 1251, 1431]), [(6, [0, 128, 256, 384, 896, 1280]), (11, [0, 99, 297, 396, 594, 693, 891]), (5, [0, 15, 45, 90, 105, 195, 225, 405, 465, 825, 945]), (8, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 497, 665, 889, 1001, 1337])], addDigits 0x120824120020004020904024920824920924800120800804904020900120120920120820924924820924020924120804804904924920920920124920124824124900924924820924920824904920900120920120920004924824804824020920120124924124820924800924920920920804924820824924924924024924924924900920920024924024124024924824920920824920904924904920904920900924924924824924924920904824904920924924924924924924124824920124924824924924924924924920924924924824924804924824924924924904924924924924924924924920904924924124924924924124924924824924824924924924924924924924924920904924924924924924924920924920924924924924924924924924924924924924924924924924924924924924824924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924920924924924924924924904924924924924924924924924924924924924924924924924924924924924924904924924924924924924924924924924924924924924924924924924924924924924904924924924924924920924824924924924924924924924924924924924924924924924924924924924924924924924924924924924924920904924124920924924924924924924924904924124924924924124924924924924924924924924924924924924924924924924924924904924924924924124924924924924924924924124924924924924924924924924924924924924920924924924924824924924924924924924924924924924924904924924924920924924924824924924924920920924924924924924924924924904924924924924824924924924924924924924924924904924920924924924924924924924924924924924924124924924924824924924904924924924924924924924924924924924924924924924924920924924924924824924924924924924924924924924924924920924924920924924824924924924924924924924924924924924924924924924924924924924920924924920924924924924924924824924924924904904924924804924920924924924924924924924924924924924920924924824924924924924924920924924124924924924920924924924924920924924924924924824920924924924920924804924924924924924924924924924924920924924924924924924924924924924924124824124924924924924124924924124924924924824824924924924924924924904924924924924924924924924924924924924924824924924924924924924924924924924924920920924924904824824924024924924924924924924924824924924924924924924924924924824924104124904924924924904920924924824904824824920924924924924920920924924124924924924924804924824924920924924904124924824120824124924924920924924924924924124924924924920820824924904924924900824900824904124920124924024924924924804120924120820924920820904820900824124920824924904924924124920124924824924924824924900924120924924820904924824104824120820020804100124120924920824824924824904920900920924020924800820904924920804924100924804820920024920120824120924920124900804920820024124124904820004104920004824024804 3328 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH42 : gridH42.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R042
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need42 : Fin 14 → ℕ := ![34749, 275, 11, 243, 7, 1, 2025, 256, 1, 243, 1, 1925, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base42 : Fin 14 → ℕ := ![34749, 29700, 11, 4860, 3780, 1, 8100, 34560, 1, 4860, 1, 1925, 53460, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels42 : Panels := ⟨1, 540, 904818, [], subDigits 0x1 15372 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffbaaaa82a8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1675, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [1676, 1677, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1693, 1694]), (0x400000400000002000, [1676, 1678, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1694]), (0x101249269a6cb69a4324b67fa2bb8baf8affeffecfafffeffffffffffffffffffffffffffffffffbfffffbfeefeef8abb, [1676, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694]), (0x455557d575fffffffffffffffffffffffffefedb6d964934965b4d349805944345065001000304000100000000000000000000000000000000000000000000000000, [1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693]), (0x1000000000800000400400010000001001000000000000000000000000000000000000000000001101105544, [1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs42 :
    Inputs 5443200000 840 129 1080000 1058259 2 1 need42 base42 gridL42 gridH42 panels42 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows42 : panels42.ok gridL42.out gridH42.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected42 : Needed14_42 :=
  bands doneL42 doneH42 inputs42 rows42
    (xs := needed14_42) (by decide +kernel)

end SunCheck14
end

-- Raster14R044
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL44 : Grid := ⟨7, 1195, (0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 41, 44, 49, 53, 55, 62, 63, 69, 74, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 503, 511, 524, 559, 566, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 80, 95, 139, 149, 159, 167, 188, 191, 209, 215, 255, 279, 349, 399, 404, 447, 449, 485, 524, 559, 566, 639, 671, 674, 699, 767, 799, 809, 839, 863, 899, 944, 959, 971, 1007, 1049]), (3, [0, 1, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 139, 149, 159, 161, 167, 174, 188, 199, 224, 255, 269, 279, 299, 319, 323, 359, 377, 399, 404, 447, 449, 479, 524, 539, 559, 599, 639, 809, 839, 863, 895, 899, 959, 1007, 1079]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 143, 149, 159, 174, 188, 191, 199, 215, 224, 255, 269, 279, 287, 314, 319, 323, 335, 349, 377, 383, 399, 404, 447, 449, 479, 503, 524, 539, 559, 575, 629, 639, 671, 674, 699, 719, 755, 767, 799, 809, 863, 895, 899, 959, 1007, 1079, 1119, 1133])], addDigits 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000007ffffffffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffff8000000000000000000000020000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000007fffffffffffffffffffffedfffffffffffffffffdffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff8000000100000000000000120000000000000000020100000000000020000000000000800000000000000000000000000000000000020000020000000000000000000007ffffffeffffffffffffffeffffffffffffffffffdfeffffffffffffdfefffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff8000000000000000000000020000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000007ffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff8 2892 0x100000100000000100000000100000004000100100000000000000000000000000800000000000000000000000004000000000020000000000000020000000000000000000100100496fffffffdffffeffffffffffffffeffffffffffffffefffffffffff7fffffffffffffffffffffffffbffffffffffdfffffdffffffffdffffffffffff8000100000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000007fffefffffeffffffffeffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffeffeffb69000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL44 : gridL44.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH44 : Grid := ⟨13, 1566, (4, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 287, 335, 383, 447, 575]), [(11, [0, 33, 99, 132, 198, 231, 297]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 319, 374]), (8, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 279, 447])], subDigits 0x69813cf8fdfdfffefffffebf3ff9afbfbffffffffffffffff 19760 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000000002000000001000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000001000202022022022220002004000000000020000120020201000022000022012020010092002002320212000000002022000003012820825614086822222e361314365b2e0057351e023122ab31237577121337b3a1473351772313351e1b03322f25373b1d337f17563b7d3b2334567740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH44 : gridH44.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R044
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need44 : Fin 14 → ℕ := ![143, 11264, 6237, 1, 5, 27, 1, 1, 27, 35840, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base44 : Fin 14 → ℕ := ![77220, 11264, 6237, 1, 540, 540, 1, 1, 540, 35840, 1, 17820, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels44 : Panels := ⟨1, 540, 3585, [], subDigits 0x8 19968 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffdffdffdff6d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 12, 14, 15, 17, 19]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000, [7, 8, 13, 15, 16, 18, 20]), (0x92dfffdffdbffffdfffffff7fffdbfdffffffffffffbfdffffffffffeffffffffffffffffffffffffff7ffffffffffbfffffbffffffffbffffffffffff, [7, 9, 12, 14, 15, 17, 19]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 12, 14, 16, 17, 19]), (0x20000000000000000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 12, 14, 16, 19]), (0x20000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000004000000000000, [7, 10, 12, 14, 15, 17, 19]), (0x20000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000, [7, 10, 12, 14, 16, 17]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 12, 13, 14, 17, 18, 19]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [8, 10, 12, 14, 15, 17, 19]), (0x20000000020000000000000000800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 14, 15, 17, 19])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs44 :
    Inputs 5443200000 840 271 1080000 1626664 3 0 need44 base44 gridL44 gridH44 panels44 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows44 : panels44.ok gridL44.out gridH44.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected44 : Needed14_44 :=
  bands doneL44 doneH44 inputs44 rows44
    (xs := needed14_44) (by decide +kernel)

end SunCheck14
end

-- Raster14R045
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL45 : Grid := ⟨8, 1059, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 20, 24, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 62, 63, 69, 89, 111, 134, 139, 149, 159, 174, 179, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959]), [(6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 24, 39, 47, 62, 63, 174]), (3, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 133, 161, 168, 182, 273, 308, 329, 518, 693]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 880, 979, 1045]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 104, 111, 119, 127, 139, 143, 159, 179, 215, 242, 377])], subDigits 0xa01557faefffffffffffebbaaaaaa8000000004 7600 0xa01557faefffffffffffebbaaaaaa80000000040000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL45 : gridL45.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH45 : Grid := ⟨12, 1549, (2, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711, 999, 1143, 1251]), [(6, [0, 128, 256, 384, 896, 1280]), (12, [0, 143, 286, 429, 572, 715, 858, 1001]), (5, [0, 15, 45, 90, 105, 195, 225, 405, 465, 825, 945]), (10, [0, 55, 110, 165, 275, 330, 385, 605, 715, 825, 1100, 1265]), (8, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143]), (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100, 1265, 1485])], addDigits 0x498a4ad220828826c238a402ba2c82348022286d02024bae8c0374812a2a88280213282383400210ed12874a222898624ab2208a328586a022220a8583440f2a68a420c413aa6a2bec812628d82ad2880a60e088b22c89802488aa88aa308982b43a20e4832a182aaa9f922091328af62a0880608222c8320638061650228e226284103c83820fa20003908e2fa2488ba7e8a202502b82caa4dc202ea092228a2369a2a600906a5032aaa2b2a8b03208220ec92038ab228b8b6c192880932b6c100a4a188aba3460f2248a2288082c47aa2ee00b6a950a27080a8d862a0312e8b4116882088eae928f2868ab0c620a0f3a3aa9a9a0091b84cea2a8a0262fb0a00f28ebe538678a2822ae28700360baa0fa8820e1bae890a60cb0aea8d0218334288868a922b868aa28a02e9ae22e0da2a816a82a20a2bba02008003edab2825a2aa82aeba2a50bbbb6a092ac288aaaa3c08d086a0aea801a2c8ba86288af28b2a36880ac94a620b2a28ae0b208a3aa6aa3a872b6b808fa824a2bc3ee8b2a203092ec2a8b2a8263eba2e844aaca5f50a8088a0a2a054000228a2122926fa0aa08a242582ea20ba22c0940a8026e8a230480a28ea2a80ea62880a2e08220a8222aa8a428888a4ba1e00e020bc8e8a9ab10bab220020a00a020281008d282b08aba492a0208a6e088e28a8832088ac8028203b28238820a8af22ca22aaa0363ab4560aaa6acaa8281a20b29aae488b228203f882ca00222a979410a00a0aa0808824202828a20223824228b842c18e40848224a3022880a4288806c8a0b08ba02029a01882e0baa2818b0a008048020a4830e02e800a4962aa89002a726e4222c0888bb02622800280043248a88a8a86e88944a20a31a8480c0a20028802809a2a0292a8a6022289628a81c80a00a2380911000100c82ea882208d2b22a22802e2c8a8018b82220a80a008020008c2c004e0280010860802a0080a82c1243b88462a08002c8a0ac884a02a102c88082ea80216f8e8008a002001220002180aa02a29b880238222b4020400800b02d289086a0220820b8820280280060800807a0b88200a4030a80a00a020210a22002008a4208ca082020923a0b3080013064222890202d20020020026800800b00888020883c220228008241a4e00c82910420128800c802800c0b004c0a00002c0802408c8020902908a0938a829240220a0e000041a20020480aa0280130800b840512008200801300600b884802608280822022a2000c002881320488200820380802002020280aa040020084000c80020a0100a0b2 5432 0x4000000000000000200000000000200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH45 : gridH45.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R045
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need45 : Fin 14 → ℕ := ![34749, 275, 11, 243, 1, 7, 2025, 256, 1, 243, 1, 275, 18711, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base45 : Fin 14 → ℕ := ![34749, 29700, 11, 4860, 1, 7, 8100, 34560, 1, 4860, 1, 29700, 18711, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels45 : Panels := ⟨1, 540, 838578, [], addDigits 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 8596 0x0, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7faaa014400000000000511555555fffffffff, [1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566]), (0x280555febbfffffffffffaeeaaaaaa000000000, [1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs45 :
    Inputs 5443200000 840 9 1080000 1933711 2 1 need45 base45 gridL45 gridH45 panels45 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows45 : panels45.ok gridL45.out gridH45.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected45 : Needed14_45 :=
  bands doneL45 doneH45 inputs45 rows45
    (xs := needed14_45) (by decide +kernel)

end SunCheck14
end

-- Raster14R046
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL46 : Grid := ⟨6, 1228, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 89, 95, 99, 104, 111, 119, 125, 127, 134, 143, 149, 159, 174, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 349, 359, 377, 383, 399, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 575, 599, 629, 639, 671, 674, 699, 719, 755, 767, 799, 839, 863, 899, 944, 959, 1007, 1023, 1049]), [(0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 55, 62, 63, 69, 74, 79, 80, 83, 89, 99, 104, 119, 125, 134, 149, 159, 161, 174, 179, 188, 199, 224, 242, 269, 314, 319, 349, 383, 399, 404, 419, 449, 524, 566, 674, 944]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 111, 125, 127, 134, 139, 149, 159, 174, 188, 199, 209, 223, 224, 251, 255, 279, 299, 314, 319, 323, 349, 383, 399, 404, 431, 447, 479, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1079, 1119, 1133, 1151, 1199])], addDigits 0x400000000000000000000000000100000000000000000000000000000100414000000004000000000100400500000000000000000000000000000400000000014000000000000400400100010000000400400400000004400000400000010400000000100000000000400000000000000000004000400000000000000000000000000000000000000000000000000000000000000400000000000000000400000000000000000000000400100000000000000000000000010eeffeffffffffebeffedbbebbfbbfbffffffffffffffffffffbffbfffefffffffffefffffffbffeffbfbafbeffeffffbeffffbeefefffffffffffefffffeffffbffbfffefffffefbfebbfffffeffbc0000000000000400010000400000000000010000000000000000000000000000000000000000000010000000004000100100004000000000000004000004000000000000000000000100000004000fffeffbebfebfffffbbfffefeffeffbffaffbffbfffffffffffbfffffffffffafbfffffffebfffffffffffbbffbffefbfebffffefbffbffbffffbffbbffeffbffffbfefbffffbbffefbefbfffeffbc0000400000000100000000000000104000000010000000004000100000000000000000000004000000000100000000100000000004000000000000000000000000000000000010000500004000000114000000000000100024404404400004004000104000100004000010100000000010104000400000404500100000000100004000000000010100000000400004000000100000102040401440aa91400000000001 1908 0x40000000000000001000000004000000000000000000040000000000000000001001000000040001100000000000001005244045044000001004000000000000044000001000001040100000004001000045041000000001040040000000000000040000000000040040001000041040005040000004112ffea0000412dfbfeb6efeefeefffbefbeefffbeffffbffbefffffbfbfffffffffbfbefffebffbfefeebbfbffffffefbeffeffbffffffffbfbfffffffeffffaffeffffbfffffbe7eeeffaafd55aaaa00057fffffb480⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL46 : gridL46.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH46 : Grid := ⟨12, 1399, (5, [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 15, 19, 23, 29, 31, 39, 47, 59, 63, 79, 95, 119, 127, 159, 191, 239, 255, 319, 383, 479, 511, 639]), [(4, [0, 27, 81, 189, 405, 837]), (0, [0, 143, 286, 429, 572, 715, 1001]), (10, [0, 27, 81, 108, 189, 243, 405, 513, 837, 1053]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045]), (9, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 26, 31, 35, 47, 53, 63, 71, 95, 107, 127, 143, 191, 215, 255, 287, 383, 431, 511, 575, 767])], subDigits 0xb2ffffb6ffbfbffff7f6efffffffffffffffffbffdf6fbafbfffffbffff7dfffbfffffffbffffffffffffffbefbffbffdfeffffffffffffbeffffffff7ffffffeffffefbffbfffffffffffffffeffffffffffffffffffffffffffffff 14860 0x40000000000000004040000100000000000000000000000000004000000000000109000000004180100201800942080000000400800008005008404c20811000050088410001c0310100000000000000000800000000002204000080000000000000020000000000000000000000000000000080000000000004000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000004000000000000000000000000000000000000000200000100000400811002040002100030000122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH46 : gridH46.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R046
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need46 : Fin 14 → ℕ := ![143, 2673, 11, 1, 1215, 7, 1, 20736, 1, 5, 243, 11, 77, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base46 : Fin 14 → ℕ := ![90090, 2673, 11, 1, 17010, 630, 1, 20736, 1, 630, 17010, 6930, 6930, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels46 : Panels := ⟨1, 630, 2456, [], subDigits 0x8 15600 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 4, 11]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 6, 11]), (0x2a80014faffaed200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 9, 11]), (0x10500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3, 11, 13]), (0x100000000000000000000000000000000000000000000000000000000000000000000000, [4, 5, 8]), (0x4000000000000000000000000010000000000004100000000000000000000000000000000000000000000000000100000000000000000000000100000004100000000, [4, 5, 11]), (0x4000000000000000000000000000004000, [4, 6, 10]), (0x400000000100000000000000100000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000, [4, 8, 9]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000, [4, 8, 11]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000004000000000004000000000000004000000000000000000000000000000000000000, [4, 9, 10]), (0x112fbaa00000128fbeeb6efaebeebeebeebeeffebeffffbffbeefeffbfbffffebeffbfbeffaebffbfefeebaebfebffbefbaffefbbebfeffefbfbefbeeffebfefaffeffbebfffeebe7aaebeaafd15aa, [4, 9, 11]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [4, 10, 12]), (0x4000000000000100000000004010010000000000000000000000000000010000000000500000000000010010004000400000010010010000000110000010000000410000000004000000000000, [4, 11, 13]), (0x4000000000000000000000000000000000000000000000000000000000000000100000000000000, [5, 6, 9]), (0x4400000000000004000910110110000000000000000000000100000004000000000400000010000000114004000000004000100000000000000000000000000100000004000004000010000000000, [5, 7, 9]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 9, 12]), (0x10000000000000000010000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000, [5, 10, 11]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 11, 13]), (0x10, [5, 12, 13]), (0x100000000000000000000000000, [5, 12, 14]), (0x100000000000000000000000000000000000000000000000000100000000000, [6, 8, 10]), (0x400000000000000000000000000000000000000000000000000000, [6, 12, 14]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 10]), (0x10000000000000000000000000000010010000410000400000000040000000000000410000000000000000000000000000000000000000040400000001000000000000000000008100005102aa45, [7, 9, 11]), (0x4000000000000000004000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000, [8, 9, 11]), (0x400000000000000000000000000000000000000000400000000000000000000000000000, [9, 11, 12])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs46 :
    Inputs 5443200000 840 401 1080000 1005951 2 0 need46 base46 gridL46 gridH46 panels46 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows46 : panels46.ok gridL46.out gridH46.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected46 : Needed14_46 :=
  bands doneL46 doneH46 inputs46 rows46
    (xs := needed14_46) (by decide +kernel)

end SunCheck14
end

-- Raster14R047
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL47 : Grid := ⟨5, 1238, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 111, 127, 134, 139, 161, 174, 179, 188, 199, 215, 223, 224, 239, 242, 255, 279, 314, 319, 335, 349, 399, 404, 431, 447, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 127, 134, 139, 159, 174, 179, 188, 199, 209, 223, 224, 239, 255, 279, 299, 314, 319, 335, 349, 399, 447, 479, 524, 559, 575, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007, 1023, 1049, 1079, 1119, 1151, 1199]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 111, 119, 125, 127, 134, 143, 159, 167, 174, 188, 209, 215, 223, 224, 255, 279, 287, 299, 314, 319, 323, 349, 399, 404, 447, 479, 503, 524, 539, 559, 566, 575, 639, 647, 674, 699, 719, 799, 839, 863, 895, 944, 1007, 1049, 1079, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 99, 104, 107, 111, 119, 127, 134, 159, 167, 174, 188, 191, 199, 215, 223, 224, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 419, 431, 447, 503, 511, 524, 539, 559, 575, 629, 639, 671, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 1007, 1023, 1049, 1151, 1199])], subDigits 0x6fdffffffffffffffffffdffd7dff7fffffddfff7fd77d7dd7fffff7dfffffdfffdf7fffdfffffffffffffdfffdfdf7fffff7dffffffff7dfffffd7dffdd7fffffffffffffffffffff5df7ffff77de4000000000200000000000008000000080088002002208000000000000000000008200000000000000002000003f7dffffffffffffffffffffffffffff7dffffffffffffffffffffff7ffffffdfffffdffffffffffffffffffdfff7dff7ffdfffffffffffff7dd7fffff7dfffffdf7fffffffdfffffffffffffdfffdfffffffff7dfffffffffdfffffd7ffffdf7ffff7fff7fffffffffff7df7fffff7fffffdffffffdfffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffdfffffffffffdfffffc00000000208000000000800000a0000082000020002000000000002882000022000000800000080000000002000000000020000000802080000000000020000020800000000800000000000820001 3260 0x80000000000000000000000000000000000000000000000000000000003f7dfffffdf7fffff7fdf7fffff5f7ff75fffffffffffffffff7fffd77dfffffdf7ffdffffffffffffffffffffff7dff7ffdffdffffffdfff7dd7fffff7ffffffffffdfffffdfffffffffffffffffdfdf7fffff7dfffffffffdfffffd7fffdd7fffffffffffffffffffff7df7ffff77ffff7dfffffffffffffffff7ffdf7fdfff7ffffffffffffdf75fffffdf7fffff7dffffffff5fffffffffffff7fff7f7dffffffffffffffffffffffffffff7ddffffdfffdffffffffffff7ffffffdfffffdff7fffffffffffffffdfff7dff7ffffffffdfffdf7f7dd77ffff7dd7fd7ddffffffffdfffffffff7fffdfffdfffffff108200000200020000028000228800008000800000020000a20800008800008220000020000000000800208020008008008200020208a20000208a00a08a00800000a0000000020020800080820003c0000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL47 : gridL47.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH47 : Grid := ⟨12, 1389, (3, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 26, 31, 35, 47, 53, 63, 71, 95, 107, 127, 143, 191, 215, 255, 287, 383, 431, 511, 575, 767, 863]), [(8, [0, 27, 81, 189, 405, 837]), (12, [0, 143, 286, 429, 572, 715, 1001, 1144]), (2, [0, 27, 81, 108, 189, 243, 405, 513, 837, 1053]), (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177])], addDigits 0x318630ca7d4fa9f736e79c739e72ce59c3b9772ee7dcfb9e73ce718ab1d63ac758fb1f636e75cdb9c73ce79cf39c71ce3bc7b9d73ee7dcf19ff1ee7dc7f9ff3ee7dcfb9f73de7fc5b9f736e7dcf99d737c7fcff9ff3fe67cff9ff3ee6fcfb9b734e6fcf79ff37e7fcff9ff3ee7dcff9ff3fe7fcff9ff3eefdddb9f737effdffbdf77effdd7bff7de7f0df9df3de7f4ffb9fffef3dffbf77fef3dffbef7defbdff9ff3de77eff9ff5fef7ffffffff6ffdffffff7efffd5fffffffffffbdf75ef7df7fffffef7df7bf7ffeffddfbefffffffffbff5ffffffffffdfffffdffffffff7ffffff7feffdefbdf7fcffddfbdf7ffffff7ffffffffdffdffffff7f7ffffffffdffffffffffffffffffffffffdfffdf7fffffffffffffffdfff7feffddfbdf7fffffdffff77fffdf7dfffffffdffffffffffddfffff7ffffffffff7ffffffffff7fffffffbfffffffffffff7fffddfffff7ffffdffff77fffff7ffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffbffffdfffff7feffffffff5fefff7ffff5fefdd7fff7fffffdfffff7dfdfffffff7ffffffffff7ffffffffff7ffffffffff7ffffdffffffffdfdfffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffff7ffffffffffffffffffdfffff7fffffff7ffffffffffffffffffffffffff7ffffffff7dfffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffefff7fffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffffffff7ffffffffff7fffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffff7ffff7ff7ffffffffffdffffffffffffffffffffffff7ffffddff7fffffffffff77ffffffffff7fffffffdff7fb7fff7fffffffffffffffffff7fffffffffdffffffffffffffffffffffdfffffffffdfffff7fffffdfffdffffffffbfff7fffffdffff7fffffffff7fffffffffff7ffff7dfff7ffffffffff37ffffdffff7ffffffffffff7fdfddfffffffff7d77ffffffddfffff7f7ffdf7ff3fffdd5bff7fffffdfffff7ff7ff7bfd73ffffffffd7f7ffffffff7777fffdfff777ff7dddff7f7ef5ddffdfd77f5dddbfff7ffdd5dfff57ffdddfb5f7f5f5f5bfd75ff67dfff7717fdf5dbfd773ff7f5f7d737d77f1fbd75bdf5d4f7df7fcfdd5db55bb775d733d7d7ff7d97c775f73754d3d73edf7f76e57135f5d7bdd65fef75d9fff57625c63ddf965f15572dfd5f75c59bd71dd45df89d7d77b6d1 1464 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH47 : gridH47.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R047
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need47 : Fin 14 → ℕ := ![34749, 11, 11, 243, 35, 1, 20736, 1, 1, 1215, 1, 77, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base47 : Fin 14 → ℕ := ![34749, 6930, 6930, 17010, 630, 1, 20736, 1, 1, 17010, 1, 6930, 2673, 90090]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels47 : Panels := ⟨1, 630, 881260, [], subDigits 0x8 16420 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3f7dfffc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1398, 1403, 1405, 1406, 1407]), (0x2000000000000000000000000000000000000000000000000, [1399, 1400, 1402, 1403, 1404, 1406]), (0x2000000000800000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1402, 1403, 1405, 1406]), (0x3bdf7fffff7fdf7fffff5f7ff75dffffdfffdfffffff7fffd77dffffddf79000000000000000000000002000000000002000000802000000000000000000000080000000000000000000000, [1399, 1403, 1405, 1406, 1407]), (0x6fdf77fffff7fffffffffdffd7dff7ffdffddfdf7fd77d7dd77ffff7dd7fd7dd7fdf7fffd7ffffffff7ff7dfffd, [1399, 1403, 1405, 1406, 1408]), (0x820000000000000000000000000000820000000000000000000000000000000000020000000000000000000000820080000000000000000822800000800000000000000002000000000000000002, [1400, 1401, 1402, 1403, 1405]), (0x20000000000000000000000002000000000000000000000000000000000020000020000000000000000000000020000, [1400, 1401, 1403, 1404, 1405]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1400, 1402, 1403, 1404, 1405]), (0x2000020002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000, [1400, 1403, 1404, 1406, 1407]), (0x80000000000000000000000000000000020000000000080000002802802000000000000000000800000000, [1400, 1403, 1405, 1406, 1408]), (0x208000000000800000a0000080000000000000000000002082000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1403, 1404, 1406]), (0x20000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1404, 1405, 1407, 1408]), (0x800000000000000000000000000, [1401, 1403, 1404, 1405, 1408]), (0x800000000000000000000000000000000000000000000000000000000000000000000800000000000000000, [1401, 1403, 1404, 1406, 1408]), (0x800000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000000000, [1402, 1403, 1405, 1406, 1407]), (0x800000000000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000800000, [1403, 1404, 1406, 1407, 1408])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs47 :
    Inputs 5443200000 840 66 1080000 1631352 5 1 need47 base47 gridL47 gridH47 panels47 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows47 : panels47.ok gridL47.out gridH47.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected47 : Needed14_47 :=
  bands doneL47 doneH47 inputs47 rows47
    (xs := needed14_47) (by decide +kernel)

end SunCheck14
end

-- Raster14R048
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL48 : Grid := ⟨5, 1238, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 111, 127, 134, 139, 161, 174, 179, 188, 199, 215, 223, 224, 239, 242, 255, 279, 314, 319, 335, 349, 399, 404, 431, 447, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 44, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 127, 134, 139, 159, 174, 179, 188, 199, 209, 223, 224, 239, 255, 279, 299, 314, 319, 335, 349, 399, 447, 479, 524, 559, 575, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007, 1023, 1049, 1079, 1119, 1151, 1199]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 111, 119, 125, 127, 134, 143, 159, 167, 174, 188, 209, 215, 223, 224, 255, 279, 287, 299, 314, 319, 323, 349, 399, 404, 447, 479, 503, 524, 539, 559, 566, 575, 639, 647, 674, 699, 719, 799, 839, 863, 895, 944, 1007, 1049, 1079, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 83, 89, 99, 104, 107, 111, 119, 127, 134, 159, 167, 174, 188, 191, 199, 215, 223, 224, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 419, 431, 447, 503, 511, 524, 539, 559, 575, 629, 639, 671, 674, 699, 755, 767, 799, 839, 863, 895, 899, 944, 1007, 1023, 1049, 1151, 1199])], subDigits 0x6fdffffffffffffffffffdffd7dff7fffffddfff7fd77d7dd7fffff7dfffffdfffdf7fffdfffffffffffffdfffdfdf7fffff7dffffffff7dfffffd7dffdd7fffffffffffffffffffff5df7ffff77de4000000000200000000000008000000080088002002208000000000000000000008200000000000000002000003f7dffffffffffffffffffffffffffff7dffffffffffffffffffffff7ffffffdfffffdffffffffffffffffffdfff7dff7ffdfffffffffffff7dd7fffff7dfffffdf7fffffffdfffffffffffffdfffdfffffffff7dfffffffffdfffffd7ffffdf7ffff7fff7fffffffffff7df7fffff7fffffdffffffdfffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffdfffffffffffdfffffc00000000208000000000800000a0000082000020002000000000002882000022000000800000080000000002000000000020000000802080000000000020000020800000000800000000000820001 3260 0x80000000000000000000000000000000000000000000000000000000003f7dfffffdf7fffff7fdf7fffff5f7ff75fffffffffffffffff7fffd77dfffffdf7ffdffffffffffffffffffffff7dff7ffdffdffffffdfff7dd7fffff7ffffffffffdfffffdfffffffffffffffffdfdf7fffff7dfffffffffdfffffd7fffdd7fffffffffffffffffffff7df7ffff77ffff7dfffffffffffffffff7ffdf7fdfff7ffffffffffffdf75fffffdf7fffff7dffffffff5fffffffffffff7fff7f7dffffffffffffffffffffffffffff7ddffffdfffdffffffffffff7ffffffdfffffdff7fffffffffffffffdfff7dff7ffffffffdfffdf7f7dd77ffff7dd7fd7ddffffffffdfffffffff7fffdfffdfffffff108200000200020000028000228800008000800000020000a20800008800008220000020000000000800208020008008008200020208a20000208a00a08a00800000a0000000020020800080820003c0000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL48 : gridL48.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH48 : Grid := ⟨12, 1389, (3, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 26, 31, 35, 47, 53, 63, 71, 95, 107, 127, 143, 191, 215, 255, 287, 383, 431, 511, 575, 767, 863]), [(8, [0, 27, 81, 189, 405, 837]), (12, [0, 143, 286, 429, 572, 715, 1001, 1144]), (2, [0, 27, 81, 108, 189, 243, 405, 513, 837, 1053]), (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045, 1309]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177])], addDigits 0x318630ca7d4fa9f736e79c739e72ce59c3b9772ee7dcfb9e73ce718ab1d63ac758fb1f636e75cdb9c73ce79cf39c71ce3bc7b9d73ee7dcf19ff1ee7dc7f9ff3ee7dcfb9f73de7fc5b9f736e7dcf99d737c7fcff9ff3fe67cff9ff3ee6fcfb9b734e6fcf79ff37e7fcff9ff3ee7dcff9ff3fe7fcff9ff3eefdddb9f737effdffbdf77effdd7bff7de7f0df9df3de7f4ffb9fffef3dffbf77fef3dffbef7defbdff9ff3de77eff9ff5fef7ffffffff6ffdffffff7efffd5fffffffffffbdf75ef7df7fffffef7df7bf7ffeffddfbefffffffffbff5ffffffffffdfffffdffffffff7ffffff7feffdefbdf7fcffddfbdf7ffffff7ffffffffdffdffffff7f7ffffffffdffffffffffffffffffffffffdfffdf7fffffffffffffffdfff7feffddfbdf7fffffdffff77fffdf7dfffffffdffffffffffddfffff7ffffffffff7ffffffffff7fffffffbfffffffffffff7fffddfffff7ffffdffff77fffff7ffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffbffffdfffff7feffffffff5fefff7ffff5fefdd7fff7fffffdfffff7dfdfffffff7ffffffffff7ffffffffff7ffffffffff7ffffdffffffffdfdfffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffff7ffffffffffffffffffdfffff7fffffff7ffffffffffffffffffffffffff7ffffffff7dfffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffefff7fffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffffffff7ffffffffff7fffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffff7ffff7ff7ffffffffffdffffffffffffffffffffffff7ffffddff7fffffffffff77ffffffffff7fffffffdff7fb7fff7fffffffffffffffffff7fffffffffdffffffffffffffffffffffdfffffffffdfffff7fffffdfffdffffffffbfff7fffffdffff7fffffffff7fffffffffff7ffff7dfff7ffffffffff37ffffdffff7ffffffffffff7fdfddfffffffff7d77ffffffddfffff7f7ffdf7ff3fffdd5bff7fffffdfffff7ff7ff7bfd73ffffffffd7f7ffffffff7777fffdfff777ff7dddff7f7ef5ddffdfd77f5dddbfff7ffdd5dfff57ffdddfb5f7f5f5f5bfd75ff67dfff7717fdf5dbfd773ff7f5f7d737d77f1fbd75bdf5d4f7df7fcfdd5db55bb775d733d7d7ff7d97c775f73754d3d73edf7f76e57135f5d7bdd65fef75d9fff57625c63ddf965f15572dfd5f75c59bd71dd45df89d7d77b6d1 1464 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH48 : gridH48.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R048
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need48 : Fin 14 → ℕ := ![34749, 11, 77, 243, 5, 1, 20736, 1, 1, 8505, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base48 : Fin 14 → ℕ := ![34749, 6930, 6930, 17010, 630, 1, 20736, 1, 1, 17010, 1, 6930, 2673, 90090]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels48 : Panels := ⟨1, 630, 881260, [], subDigits 0x8 16420 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3f7dfffc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1398, 1403, 1405, 1406, 1407]), (0x2000000000000000000000000000000000000000000000000, [1399, 1400, 1402, 1403, 1404, 1406]), (0x2000000000800000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1402, 1403, 1405, 1406]), (0x3bdf7fffff7fdf7fffff5f7ff75dffffdfffdfffffff7fffd77dffffddf79000000000000000000000002000000000002000000802000000000000000000000080000000000000000000000, [1399, 1403, 1405, 1406, 1407]), (0x6fdf77fffff7fffffffffdffd7dff7ffdffddfdf7fd77d7dd77ffff7dd7fd7dd7fdf7fffd7ffffffff7ff7dfffd, [1399, 1403, 1405, 1406, 1408]), (0x820000000000000000000000000000820000000000000000000000000000000000020000000000000000000000820080000000000000000822800000800000000000000002000000000000000002, [1400, 1401, 1402, 1403, 1405]), (0x20000000000000000000000002000000000000000000000000000000000020000020000000000000000000000020000, [1400, 1401, 1403, 1404, 1405]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1400, 1402, 1403, 1404, 1405]), (0x2000020002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000, [1400, 1403, 1404, 1406, 1407]), (0x80000000000000000000000000000000020000000000080000002802802000000000000000000800000000, [1400, 1403, 1405, 1406, 1408]), (0x208000000000800000a0000080000000000000000000002082000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1403, 1404, 1406]), (0x20000000000000000000000000000000000000000000000000000000000, [1401, 1402, 1404, 1405, 1407, 1408]), (0x800000000000000000000000000, [1401, 1403, 1404, 1405, 1408]), (0x800000000000000000000000000000000000000000000000000000000000000000000800000000000000000, [1401, 1403, 1404, 1406, 1408]), (0x800000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000000000, [1402, 1403, 1405, 1406, 1407]), (0x800000000000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000800000, [1403, 1404, 1406, 1407, 1408])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs48 :
    Inputs 5443200000 840 306 1080000 1631352 5 1 need48 base48 gridL48 gridH48 panels48 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows48 : panels48.ok gridL48.out gridH48.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected48 : Needed14_48 :=
  bands doneL48 doneH48 inputs48 rows48
    (xs := needed14_48) (by decide +kernel)

end SunCheck14
end

-- Raster14R050
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL50 : Grid := ⟨6, 1103, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 447, 479, 485, 503, 511, 524, 559, 566, 599, 671, 674, 944]), [(0, [0, 143, 286, 429, 572, 715, 858]), (6, [0, 1, 2, 4, 5, 9, 17, 19, 31, 125, 209, 223, 255, 323, 359, 377, 447, 503, 559, 566, 599, 639, 647, 699, 719, 767, 799, 809, 839, 863]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 451, 517, 539, 583, 605, 649, 693, 759, 869]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 24, 26, 27, 31, 34, 35, 41, 44, 47, 49, 53, 55, 62, 63, 71, 74, 79, 89, 104, 107, 111, 119, 125, 139, 143, 149, 159, 167, 174, 179, 188, 191, 209, 215, 239, 269, 279, 314, 335, 349, 383, 399, 419, 503, 559, 629, 674, 699, 839, 944, 959, 1049])], subDigits 0x1 5760 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL50 : gridL50.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH50 : Grid := ⟨8, 1548, (8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 187, 209, 220, 253, 264, 286, 297, 319, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1089, 1144, 1177, 1221, 1309, 1375]), [(0, [0, 135, 405, 810, 945]), (3, [0, 144, 216, 864, 1224]), (6, [0, 27, 81, 108, 162, 189, 243, 351, 513, 729]), (4, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 168, 203, 273, 329, 343, 413, 518, 553, 693, 833]), (5, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 130, 135, 175, 205, 235, 265, 275, 310, 355, 415, 535, 625]), (7, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 264, 297, 319, 374, 385, 429, 451, 484, 539, 605, 649, 682, 759, 781, 814, 913, 979, 1144, 1309, 1375])], subDigits 0x6060a0e04808040f17090d088283a3c333180950104c69260b2f8f8508cded35f071353c9c2e9e8a2527b7a3b1d3f0e2fc76ba902e74cbce97d7d7dd91f5b2fa79b31b4bfed36f6797c307ed2de4f87bf5fdcd3d9fcc2fba5ff797f1b9fffaf67ef7be7efffcefefbfeff7afe5fff9fdfdfffbfdbfbf7f7fdfef67f7f7fff7edffffffffff7fffdfcfdfbffffffff9fffffffffffffffffff7bfffdffffffffffffeffffffffdffffffffffbfffffffdfffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 10108 0x1000010000000000000100200000000000000000000000000000000008000000000000000200000002000000000c00000000000000000000000000000000000000020000000000000000000000000000000000000000000020000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004008010460040080100a0164248490923264188190921242585b0bc648c718ebac75ceb15e6bcd79ab3df37f6dedbdf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH50 : gridH50.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R050
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need50 : Fin 14 → ℕ := ![143, 18711, 11, 1, 1215, 1, 1, 20736, 7, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base50 : Fin 14 → ℕ := ![143, 18711, 11, 1, 77760, 1, 1, 20736, 4032, 2880, 15552, 6336, 6336, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels50 : Panels := ⟨1, 576, 3566592, [], subDigits 0x1 18200 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [6193, 6194, 6195, 6196, 6197, 6198, 6199, 6200, 6201])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs50 :
    Inputs 5443200000 840 41 1080000 1286100 0 4 need50 base50 gridL50 gridH50 panels50 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows50 : panels50.ok gridL50.out gridH50.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected50 : Needed14_50 :=
  bands doneL50 doneH50 inputs50 rows50
    (xs := needed14_50) (by decide +kernel)

end SunCheck14
end

-- Raster14R051
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL51 : Grid := ⟨10, 1205, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 485, 503, 511, 524, 566, 599, 629, 639, 647, 674, 839, 863, 944]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 31, 39, 47, 53, 55, 59, 503, 511, 559, 566, 699, 755, 799, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 125, 127, 134, 139, 143, 149, 167, 174, 188, 191, 209, 255, 269, 279, 287, 319, 349, 377, 399, 449, 559, 599, 629, 674, 699]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 99, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 255, 269, 279, 314, 319, 323, 349, 359, 399, 404, 449, 524, 559, 566, 575, 629, 639, 671, 699, 719, 767, 799, 809, 839, 863, 895, 944, 959, 1151])], subDigits 0x1ffffd90000000000000000000000000000009b6bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e000000001fffbd900016440006fb7fe26e000000000009afbfffffffffbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffff7fffffbeff7fffffffffbffff7ffff7fffffbffbffffffffb040000000004000040000000000000000004000000000008004000040000000000000000000000000000008000004100800000000040000800008000004004000000004fbfffffffffbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffff7fffffbeff6000026ffffffff7ffffffffffbffbfffffff600400000000040000400000000000000000040000000000080040000400000000000000000000000000001d91ffffffffe000426ffffffffffffffffffffffffffffff659401400018040000400000000000000000040000000000080040000400000000000000000000000000001d91ffffffffe000426fffe9bbfff904801d91fffffffffff65ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffbffffffffffffffffffbfffffffffff7ffbffffc 7876 0x1ffffd90000000000000000000000000000009b6bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d11ffffbeff7fffffffffa89bf7f800001d91bffbffffffffb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e00000000000000000057640007ffffe26e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9200000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL51 : gridL51.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH51 : Grid := ⟨11, 1613, (2, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 767, 895, 1007]), [(9, [0, 33, 99, 132, 198, 231, 297, 429]), (11, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287]), (0, [0, 33, 231, 429, 495, 627, 891, 1023, 1122, 1287]), (6, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273, 441, 553]), (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 605]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639])], subDigits 0x1b7050396405aef286fe4503976c08b482bddf5fffdf6bab3effff56fffffbfffff7ff77bfffffffffdfffffffff7fffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 16584 0x1000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000004000400002000100000000800000004000000020002000000000010000000000000000000000000010000000000000000080000000000000000000000000100000200000000004000000400000000000000008000000000000000000000400100000004800000000000100800000000000000000400000000400000822000401800a520060004101200822001040104000c000a082000800020200210000020a12c101815b00020007020400632000d233a2500820e61005566a10062077a68928f3d264a491e320c4e0e360a4eb4f707056e0b3366378d05933be627e507e73f7a8b79279fedbc89ffe777fde77b3a6eb375bf3f5b7b7f3ff70fafdd73bf7f753bd7bf3336edf731d3ff733efb75331ff73b3f6ff33f95ff7bbf6ebfbff7bfdfff7ff76effff7b3dffff3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH51 : gridH51.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R051
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need51 : Fin 14 → ℕ := ![143, 78848, 891, 1, 5, 27, 1, 1, 189, 5120, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base51 : Fin 14 → ℕ := ![143, 78848, 17820, 1, 540, 540, 1, 1, 3780, 5120, 1, 17820, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels51 : Panels := ⟨1, 540, 1742040, [], subDigits 0x4 20480 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x900140001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3244, 3246]), (0x40000000004000040000000000000000004000000000008004000040000000000000000000000000000000000000000000000000000000000000000000000000000000, [3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3241, 3242, 3243, 3245]), (0x6bfebfffe7fbffffbffffffffffffffffffbfffffffffff7ffbffffbffffffffffffffffffffffffffffe26e00000000000000000000000000000000000000000000000, [3226, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3236, 3237, 3238, 3239, 3240, 3241, 3244, 3246, 3247]), (0x8000004100800000000000000800000000004004000000004, [3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3245]), (0x1d11ffffbeff6000026fffa89bf7f800001d91bffbfffffff60, [3227, 3228, 3229, 3230, 3231, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3246]), (0x40000000000000000000000000000000001, [3227, 3228, 3229, 3230, 3231, 3233, 3234, 3235, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3246, 3248]), (0x1fffbd90000000000000000000000000000009a, [3227, 3228, 3229, 3230, 3231, 3233, 3234, 3235, 3237, 3238, 3239, 3240, 3241, 3246, 3247, 3248]), (0x40000000008000000000000000000, [3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245]), (0x1200001040000000000000000000, [3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3246]), (0x16440006fb7fe26e0000000000000, [3228, 3229, 3230, 3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3243, 3244, 3246, 3247])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs51 :
    Inputs 5443200000 840 391 1080000 1466854 0 2 need51 base51 gridL51 gridH51 panels51 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows51 : panels51.ok gridL51.out gridH51.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected51 : Needed14_51 :=
  bands doneL51 doneH51 inputs51 rows51
    (xs := needed14_51) (by decide +kernel)

end SunCheck14
end

-- Raster14R052
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL52 : Grid := ⟨6, 1329, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1119, 1133, 1151, 1199, 1214, 1259, 1279]), [(4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 55, 63, 69, 79, 95, 99, 111, 125, 127, 139, 149, 159, 174, 188, 199, 223, 239, 255, 299, 319, 349, 377, 399, 431, 447, 479, 559, 639, 699, 755, 767, 799, 809, 895, 959, 1119, 1279]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 49, 53, 55, 62, 69, 71, 74, 80, 99, 104, 107, 111, 134, 139, 161, 174, 179, 188, 199, 224, 251, 269, 279, 314, 319, 349, 377, 404, 431, 524, 539, 559, 566, 575, 629, 639, 647, 674, 719, 755, 799, 944, 1007, 1119, 1133]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 26, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 69, 71, 79, 80, 83, 104, 107, 111, 119, 125, 127, 139, 159, 161, 167, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295])], subDigits 0x1fffffffffffffffefb7ffffffdfefbfffedffffffbfffefffffeefefffffeffffffffeebfffefbfebfffeefffffffeffefffffeffeefffbeffffffffeffeffefffffffe000000000000000100000000000000000100000000000000000010000000100000000100000000000000000000000100000000000000000100000000000000100000000000000000000000004000000000004000020000004000100000110000000000000000104000100000000010000000000000000000010000000000000000000100000001ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff 5992 0x100000000000000000000000004000000000104000020000004000100000100000000000000000004000000000000010000000000000000000000000000000000000000000000001fffffffffffffffefffffffffffefffffeffffffffffffffffffefffffffeffffffffefffffefffffffffffffffffefffffffffffefffffeffffffffffffffefffffffffffffffffffffffeff7ffffffdfefffffeffffffffffffffffffffffffffeffffffffffffffffbfffffffffffffffefffffffffffefffffeffffffffefffffffffffffe000000000000000100000000000100000100000000000000000010000000100000000110000000000000000000000100000000000110000100000000000100100000000000000000000000100000000000000000100000000000000000000000000100000000000000000000000000000000100000000000100000100000000000000000000001fffffffffffffffffffffffffffefbffffffffffffffffffffffeffffffffffffffffeefffffffffffffeffffffffffffffffffffeeffffffffffffffffeffefffffffe000000000000000100800000020004000100000000000000000010000000100000000100000104000000000000000100000000000000000100000000100000100000001fffffffffffffffffffffffffffffbffffffffffffffffffffffefeffffffffffffffefbfffefffffffffffffffffffffffffffffffffffeffffffffffffffefffffffffffffffffffffffefb7ffffffdfefffffedffffffbfffefffffeffffffffefffffffffeffffffbfebfffeefffffffeffefffffeffeefffbeffffffffeffeffffffffffffffffffffffffffffb7ffffffdfefbffffdffffffbfffefffffeffefffffefffffffffebfffefbfebffffefffffffeffefffffeffeffffbfffffffffeffeffffffffffffffffffffffffffeffffffffffffffffff0000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL52 : gridL52.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH52 : Grid := ⟨12, 1582, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375]), [(4, [0, 35, 105, 245, 525, 1085]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 625, 715, 835, 955]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119])], addDigits 0x358af26abeac6c174f703439a6951abc51522f5ae06ff72f74b5f314ba3b25c4d93dbafa6e9e5c6d575d6f39faaee7deb5d2d1af3ec9ebe3bf64b74bfd3a7b31e4dd3dbbdaae8ed77ff55d5bb7cba6aedffdd3f3cfdee97fb69f75f7eb9bbafbf9bfdd3dfefaeebfdf7bb74d6fbffba7b7dfedd3dfff76ebeff7bf65f7eb5fba7bf1eddd769effeebfdf6fff4f7fbffba7ffdffdd7dbeffeebffffff75fffffffadb7dbfdd7ffeffee9eff7ff74ffffefba7fe5ffdd7dfeffeebfffffff4fffbffbafffdfffd7ffefffebefffff75f7ffffbafffdffcd7dfefffebeff7fff5fffbfffafffffffd7ffeffeebffffff74f7fbffbafffffffd7ffffffebfdf7fff5fffbfffa7ffdfffdbfffffeeffdffff75ffffffbbffffffdd7ffffffe9fff7fff5fffb7ffaffffffdd7fbefffebfffffff7fffffffbffffffdd7ffffffebfffffff5ffffffbbfffffffd7dfffffeffffffff5fffbfffafffffffd7ffffffebfffffff7fffffffbfffffffdffbffffeffffffff5fffffffafffffffd7fffffeeffffffff7fffffffaffffffddfffffffebfffffff5fffffffafffffffdfffffffeffffffff5fffffffafffffffd7ffffffebfffffff7fffffffafffffffdfffffffeffffffff7fffffffbfffffffd7ffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffd7ffffffeffffffff5fffffffbfffffffdfffffffeffffffff5fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff5fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffafffffffdfffffffeffffffff7fffffffbfffffffd7ffffffeffffffff7fffffffbfffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff5fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbffffffddfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffaffffbffdfffffffefffffff77fffffffbfffffffd7ffffffeffffffff7fffffffafffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffafffffffdfffffffeffffffff7ffffffbafffffffdfffffffeffffffff7fffffffafffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffafffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdffffffeeffffffff7fffffffbfffffffdfffffffebfffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdfffffffefffff7ff7fffffffafffffffdfffffffeffffffff7fefffffbfffffffdfffffffefffff7ff7fffffffbffffbffdfffffffeffffffff7fffffffbffffbffdfffffffeffffffff7ffff7ffbfffffffdfffffffeffffffff7ffffffbbfffffffdfffffffeffffffff7fefffffbfffffffdfffffffefffffff77fffffffbfffffffdfffffffeffffefff7fffffffbfffffffdfffffffeffffffff7fffffffbfffffffdbffffffefffbefff7fefffffbbffffffdffbffffeffefffff7fffffffbfffffffdfffffffefffffff77fffffffbfffffffdffbffbeeffffffff7fffffffbfffffffdffbfdffeffffffff7ffffffbbfffffff9ffffdffeffffffb77fffffffbfffffffdfffffffeffffffff7fefffffbffffdfddfffffffeffffffff7fffffffbdfffffddfffffffeffffffff7fffffffbfffffffdffffffeefffffff77ffffefbbffff9ffdffffffeeffffffff7fefffffbffffbffdfffffffeffffe7f77fffffffaffffbffdffbb7feeffffffff5fffffffafffffefdffbfebfeffffffff5feefffbbfffffffdefbffffeffcfffff5ffffffbbfffff7fdfffffffefffffff77fffdfffbffffbfddffbcefeebfff6fff7ffcffbbbffff9ffd7ffffffefbffffff5fdfb7ffafffff7fd7fbefdeefffffff77ffefefbbff77bfddfffeffeebfefffff5fefdefbafffffffd7fde77febffbf7b77fef7efbafffffffd7fbcfbfebfffbfff7ffefefbafffeffdd77fefbc6bffffff77ffffefbafdbdafddffff77febffbef775ff5fffaaffffaffd7fb6fffe9effeff75f6fb6fbaffeddfd9fdbfdfeebfeff4f74f3ffb6bafbfdffdd3f8de7bebf7f6fb75bee3ffb2fefeefdd7fbef96ebeceebf35fbf9ffbaff2fffcd3fdc5beebeffe6f35fefbafba7de8f7c97db7e8eedf4b3be3492a1e78abeadcbcd4ff8b86eabd937f15f7fb372aedbfff4d79bcdbee9adbebc24de7bafaa2329bbdd6dbae8ee9eefe7d6492e96a2a4be9c249761e93eeaeff7d974fef55fba6ce53bdd6c80dea41fda7bd15f6232aaa3cecbf8936b4d8ae9fc953574d0f0e6086967904 2212 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH52 : gridH52.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R052
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need52 : Fin 14 → ℕ := ![3575, 11, 891, 1, 1024, 4725, 1, 1, 27, 1, 25, 891, 78848, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base52 : Fin 14 → ℕ := ![3575, 5940, 17820, 1, 1024, 18900, 1, 1, 540, 1, 2700, 17820, 78848, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels52 : Panels := ⟨1, 540, 858267, [], subDigits 0x4 18984 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1597, 1598, 1599, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1594, 1595, 1597, 1598, 1600]), (0x8000000000000000000000000000000000000000000000000000080000000000, [1590, 1591, 1593, 1594, 1595, 1599, 1600]), (0x80000000000000000000000000000, [1590, 1591, 1593, 1594, 1597, 1598, 1599, 1600]), (0xa000000000000000080000080000002000000000000000000000000, [1590, 1591, 1593, 1595, 1596, 1599, 1600]), (0x2000000000000000010000002000080000080000000000000000000000000000000008000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1595, 1596, 1600, 1601]), (0x400000010000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000080000000000000, [1590, 1591, 1595, 1596, 1597, 1599, 1600]), (0x80000000000000000000000000000000080000000000000000000000000000000000000000, [1590, 1591, 1597, 1598, 1599, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1593, 1595, 1596, 1599, 1600]), (0x2000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1593, 1595, 1596, 1600, 1601]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1594, 1595, 1596, 1600, 1601]), (0x80000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1595, 1596, 1598, 1599, 1600, 1601]), (0x80000000000000000000000, [1591, 1592, 1597, 1598, 1599, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000, [1591, 1593, 1594, 1595, 1596, 1599, 1600]), (0x8000000000000000000000000000, [1591, 1593, 1594, 1595, 1599, 1600, 1601]), (0x8000000000000000080000000000000000000000000000000000000000000000000000000080000000, [1592, 1594, 1595, 1598, 1599, 1601, 1602]), (0xffffffffffffffff7dbffffffeff7dffff6ffffffdffff7fffff77f7fffff7ffffffff75ffff7dff5ffff77fffffff7ff7fffff7ff77ffdf7ffffffff7ff7ff7fffffff, [1593, 1595, 1596, 1599, 1600, 1603])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs52 :
    Inputs 5443200000 840 100 1080000 2317577 3 1 need52 base52 gridL52 gridH52 panels52 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows52 : panels52.ok gridL52.out gridH52.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected52 : Needed14_52 :=
  bands doneL52 doneH52 inputs52 rows52
    (xs := needed14_52) (by decide +kernel)

end SunCheck14
end

-- Raster14R056
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL56 : Grid := ⟨13, 1455, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 19, 20, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 199, 239, 251, 279, 287, 299, 314, 319, 335, 349, 359, 419, 479, 503, 511, 524, 539, 647]), [(0, [0, 143, 286, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 429, 484, 583, 605, 913]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 49, 53, 55, 63, 79, 99, 127]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 55, 59, 62, 63, 71, 80, 83, 89, 95, 104, 111, 119, 125, 134, 188])], subDigits 0x3c70c1d7dfffffffffffffffbfffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffdffff7f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffdffff7f7f0000000c0000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000010000200008080ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc38f3e2820000000000000004000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002000080000000000c0000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000010000200008080000080000800000000088400081048800000010088088010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bfffffeffffdf003403ffffffffffffffffffffffffffffffffffffffffc38f3e282000000000000000400000440000000002000000000000000000000000000000000000000010000200008080fffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffdffff7f7f0000000c00000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000800c0800000000088400081048800000010088088010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bfffffeffffdf003403f0000000000000000000000000000000000000003c70c1d7dfffffffffffffffbfffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc38f3e282000000000000000400000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000200008000fffffff3fffffffffffffffffffffffffffffffcb8fbe292248e002000102016828824cb0000338ca60095360020648a0a6c996da007ffd45a2bffffffffffff003c0c 5404 0x20000000000000000000000000000000000000000100002000080800000800c0800000000088400081048800000010088088010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bffffffffffff003c03ffffffff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL56 : gridL56.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH56 : Grid := ⟨7, 1542, (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 319, 447, 559, 639, 895, 1119, 1279]), [(6, [0, 128, 256, 384, 896, 1280]), (0, [0, 55, 110, 165, 275, 330, 385, 605, 935, 1100, 1265, 1485]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1287]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 497]), (5, [0, 5, 10, 15, 25, 30, 35, 55, 65, 75, 100, 115, 135, 155, 205, 235, 275, 315, 415, 475, 555, 835]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447])], subDigits 0x1488881042a812808060000a000898020840400280221000008020044889c08080440aa3c58806208a98f6a6083b3628c802e40a1208b8862384a8c0048ccae0b1d690a1c1bc32a858a31ad836fbc28ab7b1b804e9abebbfaf9a8d293932a2ddab3a8e0aead5e58f8fb66f8833e56ff99efff9d4fbaeafb9f5fffee1faefe3fd7f57a89b6b8bfbddfdbe77bbfdbfcebd9f9fb7bdff9efdfefbf3ebffbfde7ffffffbf9fffbfeffffdffbfdffffcfbbffdbffffbfbffbfffbffffffffffbffffffffffffffdfbffffffffffffffeffffffffffc 8644 0x80000008000000000000200000080000100a12080022222022a0a0aa89008ab82910ca223882f2904a2aa82c088e0248860a0a0a02a222a200002a29aa2020a20383cea1f8bdfffffeffab63d5eceaad1fcaa78a209a08881a1acda2fafd7eb307f8e8b88e0f479ff000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH56 : gridH56.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R056
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need56 : Fin 14 → ℕ := ![143, 275, 891, 1, 7, 27, 25, 256, 27, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base56 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 3780, 540, 2700, 34560, 540, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels56 : Panels := ⟨1, 540, 832680, [], subDigits 0x1 11904 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1555, 1557, 1558, 1560, 1562, 1566, 1568, 1569, 1571, 1573, 1574, 1575]), (0xffff7ff3f7fffffffff77bfff7efb77ffffffefc30f36282000000000000000400000440000000000000000000000000000000000000000000000000000000000000000, [1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1555, 1559, 1560, 1566, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575]), (0x347041d6ddb71ffdfffefdfe97d77db34ffffcc7359ff6ac9ffdf9b75f59366925ff8002ba5d4000000000000ffc3f40, [1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1556, 1559, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575, 1576]), (0x2000000000000000000000000000000000000000000000000000080, [1543, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1556, 1558, 1560, 1562, 1567, 1568, 1569, 1571, 1573, 1574, 1575, 1576]), (0x80000800000000088400081048800000010008008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1555, 1557, 1559, 1560, 1561, 1566, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575]), (0x80080010248e0020001020128288208b0000338c860095360020648a0a6c996da007ffd45a2bfffffeffffdf003403f, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1556, 1557, 1559, 1561, 1567, 1568, 1570, 1571, 1572, 1573, 1574, 1575, 1576]), (0x10000200008000, [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1556, 1560, 1562, 1563, 1567, 1568, 1569, 1571, 1573, 1574, 1575, 1576])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs56 :
    Inputs 5443200000 840 409 1080000 2062788 0 1 need56 base56 gridL56 gridH56 panels56 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows56 : panels56.ok gridL56.out gridH56.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected56 : Needed14_56 :=
  bands doneL56 doneH56 inputs56 rows56
    (xs := needed14_56) (by decide +kernel)

end SunCheck14
end

-- Raster14R057
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL57 : Grid := ⟨10, 1148, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 47, 49, 53, 55, 59, 62, 63, 74, 79, 80, 89, 95, 99, 107, 111, 119, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 287, 299, 335, 349, 377, 399, 419, 447, 449, 479, 503, 524, 566, 639, 674, 699, 755, 809, 863, 944]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 4, 5, 8, 19, 31, 62, 69, 223, 314, 349, 419, 447, 503, 524, 539, 559, 629, 639, 674, 699, 719, 755, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 29, 31, 34, 35, 39, 44, 49, 53, 55, 62, 63, 69, 74, 80, 83, 89, 95, 99, 104, 107, 125, 134, 143, 159, 174, 179, 188, 199, 224, 242, 251, 314, 323, 377, 399, 404, 524, 566, 674]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 47, 53, 55, 63, 69, 71, 79, 80, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 287, 314, 319, 323, 335, 377, 383, 404, 419, 431, 447, 479, 511, 539, 559, 575, 647, 671, 863, 944, 1007, 1079])], subDigits 0x17dfffffffef8011fffff00080000400010000000000000000000000000400000000010100400000400400000414000000010d004000000000000000000000000000004000000000000000000000000000000000000000011011fffffffbeffeffbffffbffffebeffbfffffbffbfffffbebfffffffef2ffbfffffffffefbfffffffffefffffffbe82000000000080000000fff7ffffbfffeffefffaaeaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001177ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8712 0x17dfffffffef8011fffff00080000400010000000000000000000000000400000000010100400000400400000414000000010d00400000000000000000000000000000417dfffffffef8011fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff7ffffbfffeffefffbbebbfffffffbeffeffbffffbffffebeffbfffffbffbfffffbebfffffffef2ffbfffffffffefbfffffffffefffffffbe820000000117fffff000fff7ffffbfffeffefffaaeaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001177ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011155ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee880001000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL57 : gridL57.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH57 : Grid := ⟨12, 1446, (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119]), [(11, [0, 55, 110, 165, 275, 330, 385]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495]), (12, [0, 143, 286, 429, 572, 858, 1001, 1144, 1287]), (8, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 329, 441, 665]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 559]), (0, [0, 11, 22, 33, 44, 66, 77, 143, 154, 165, 187, 209, 220, 253, 341, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221])], subDigits 0x200189808a800860aabf275e938a7c7bec9add1f9be3d2f9f5ee951b501f9e3fff5cffeffdfdff7fff9fcff7effdf7f7bfffffdfdfffffb5fbfdffffffffffffdffffffffffffffffffffffffffffff 16396 0x20000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000020000000000000004000000000000000000000000000000000000000000000000000000000000000000020000000040000000001004000000000000000000000000000000000000000000000000000000000000000800000000000008022400001000020000000000000000110020000002082210100c00000000002000000000080008800004000000120800400000000000000000040000000008100300040004800008844100000000000000008320480010401400000000084230000004000000000100518004405081224400020040004840040040104400804980004000025000200004860510000420038050164820824140110204340080ec4140041008165921100169069220d0100903048c14460431b234440d1430ee86b1471c1297049f5d441404468c2f47c4705611089418514040810cb00b945b2508e4429e2f1ec89057c4a793b1ca4491107a0f02c10499b13643912758095d820860e3c3015f1c1ec44931261f057179a1995bbc555fcd10d853c7770d1d994c65fbe486d96ff43b5ef7c3cb7b989223d8193cc7dc9bb0e762d7b61ad55a72cb7576f7cff46ad89954359712c4097c6078c3f7fd837d15ea3ea952c058e748e5a3dc59290290e2563ff0151655f38bfdc70b2915d8d64fd73b2d5f69b0ffed97d7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH57 : gridH57.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R057
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need57 : Fin 14 → ℕ := ![143, 11, 155925, 1, 1, 27, 1, 6400, 27, 7, 1, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base57 : Fin 14 → ℕ := ![143, 5940, 155925, 1, 1, 540, 1, 6400, 540, 3780, 1, 17820, 29700, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels57 : Panels := ⟨1, 540, 780840, [], subDigits 0x8 18488 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462]), (0x800004000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1446, 1447, 1448, 1449, 1450, 1451, 1452, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1466]), (0xfff7ffffbfffeffefffaaeaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001077ee00000, [1446, 1447, 1448, 1449, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1464]), (0x10011ff000, [1446, 1447, 1448, 1449, 1452, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1464, 1467]), (0x144000000041001000000040000040000000000000000000000000000000000000000000104000000000100000000000000000000000000000, [1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462]), (0x400000000010100400000400400000414000000010d004000000000000000000000000000004000000000000000000000, [1447, 1448, 1449, 1450, 1451, 1452, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1466]), (0x17cfffffffee800000fff, [1447, 1448, 1449, 1450, 1451, 1452, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1467]), (0x1000000000000000000, [1447, 1448, 1449, 1450, 1451, 1452, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1463, 1467]), (0x11011fffffffbeffeffbffffbffffebeffbfffffbffbfffffbebfffffffef2ffbfffffffffefbfffffffffefffffffbe82000000000080000000, [1447, 1448, 1449, 1450, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1465])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs57 :
    Inputs 5443200000 840 313 1080000 1959933 0 1 need57 base57 gridL57 gridH57 panels57 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows57 : panels57.ok gridL57.out gridH57.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected57 : Needed14_57 :=
  bands doneL57 doneH57 inputs57 rows57
    (xs := needed14_57) (by decide +kernel)

end SunCheck14
end

-- Raster14R058
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL58 : Grid := ⟨12, 1251, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 40, 46, 48, 52, 58, 61, 62, 68, 70, 73, 78, 79, 82, 88, 94, 103, 106, 110, 118, 124, 126, 133, 138, 148, 158, 160, 166, 173, 178, 187, 190, 198, 214, 222, 223, 238, 250, 254, 268, 278, 286, 298, 313, 322, 334, 348, 358, 376, 382, 398, 403, 418, 430, 446, 448, 478, 502, 523, 558, 565, 574, 598, 628, 646, 673, 943, 958]), [(12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 451, 484, 583, 605, 649, 693]), (0, [0, 11, 22, 33, 55, 66, 77, 99, 143, 154, 220, 286, 297, 319, 341, 374, 385, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 40, 46, 48, 52, 58, 61, 62, 68, 70, 73, 78, 79, 82, 88, 94, 103, 106, 110, 118, 124, 126, 133, 138, 148, 158, 160, 166, 173, 178, 187, 190, 198, 214, 222, 223, 238, 250, 254, 268, 278, 286, 298, 313, 322, 334, 358, 376, 382, 398, 403, 446, 448, 478, 628])], addDigits 0x33800000000000630440000000008d19c32800000080218630c4000228660ce19c130670ce0843180304a1983386704a09c330270c61803086304c001002024008010020040080100202400801002004008000020040480500206000001002004008000020040080100a00404805002000008050020040080101a030048000000000000000000000000000000020000000000000000000000000000000020000000000000000000000000000000000040000000000000000000000000000020040000500a0100280500a0040280500a0040080000a01402805002004028050000040080100801400801002004008010020040080100200400801002000008010020000080001102204c0081102200409811002054088130220040080102204c088130000480980103204c0881302604c098010b20040981b0220442080903600c0d813002144098590b40600cc1803006c0c01b0320640d8180330680c03a1301640c81a0320661dc3b0340724c8181721640c89b0300f80c81f03a0605c03803e0740cc9f0360685cc1907d2020140000500a01400801000014008010020140080510200402805002014000410820144290510a010028800020040280000a4144284500a0000288000a004c284000a3fcff9ff1fe7fcff9f33fe7fcff9fe3ee7fcff9ff3fe7ecff9f33fe3fcbf9ff3be77cfe9ff3fe7fcff9ff3fe7fcfe97f3fe7f4ff9ff3be7f4be9ff3fa7fcff8ff2be7f4e600d0182340680c01a0300600c0182300600c0180140680c01a0304604c0082500e00c01a1300280c0180300600409a0300604c0080500604c0180300600c18a3704201517a1f41e8fc1f82f02e8fc0fa3f45e01d0381f43e8ec0e80f01e03d1ba0f00a0350381b00e80c1aa1f4768fc03a2742e8bd1ba3305a85d1b81f4268dd0fa2300a81d08e41c031c600e41c8301720e4180392602c45c8310520e0180300724c058028b520c45c2390602a45c4300730e4548b81630c01c8a90502e45cc305732e4188297636a5503306602c198330660c4198330660cc188030660ce198320620c419833067046188331460c419c310220cc088319620c40a8b10670c6188b112208c4883107708408ca39ce39c7d8e71ce39c738f71ce39c718e71fe39c738e71cf39c7b8e31ea39c79ce79ce3bc7b8e71ef3dc7b8f71ce394738f71ea39c73ce71ca3dc7f8f71ee38474cf31df2fe5fcb397f2fe5fcbf97f2fe5fcaf97f2ee5fcbf97f2fe5fcbf97f2fe5fca797f2fe4fcbf97f2fe5bcbf96f2fe4fcbf90f27e5fcbf97f27e4bcbf92f2fe5fcbf96f27e30c618cf18630c618c018632c618d3184318618c3386300600c118630c739de394308738c1180700640c0190300f18c21f4384601c0380384740c41d0308619c7194790ee0dc1b03706e0dc1ba3706e0dc1a83704e0dc1b83706e89d1ba3706e0ce1b03706e0cc1ba3746e8d91ba3647e84c1b8360668dd1ba174668c91ba3246e0dc0b8360268011022044088110220440881102204408a11022044088104220440881100200408811002044088100220440881182204408811022046088110220040881102300408c01da6b4de9bd35a6b4dc82d3586f4d79b905a2b4de9ad2522a41c92d37a2e4d58280722b4948390521a41e8290520341487f07a0a41480905a0b41c82d0520e40483901a 5220 0x1001000000000000000140080000400001001000008000000000000200000400400000000008000000040040000308e11c218c708e11c4184708e31c2380728e11c638c610640c0184308a31c0280710e0180180200600c21003006014438050020080188310200c4100300e20802807004620c4102210620c010830060080182210600c4108110620c010031440480082100420c4181210200c010030062044980200404c4088110604c010030060085883204220009012004048090100040482901200004009012024048000000040080903200414809012014008000020040080181202000801002004008010020040080900300400c01cff9ff31e7fcff9ff3fe7fcdf9ff2de7fcef9ff3fc7ecfe9ff3fe7bcfb9de2186f4ff8db3ee7e8fe9bf3f66fcff0f73fe0bc7b9fa3f87fc7b8bf3b62fcff9e238a6b86c1002004a000100200000801000005008011020000000000200400841040004808000032040080100240400900003080009018020040000084340040d01000104509019000000004000000040c0000020040081000000000000010004080000000060000000000000000000000000000000000080000000000000002000000000000000080000000200401401006010009000040100000120441401801002010010050000000050000240401005204410020000064040010000041c83825200008021002080040100220240880a0a2120100210140401b0480200ec088220a42000502b0060882c05b1742dc2982804612c5000a0900401981101414424000142028000320900400105104014800000000000000000002e000000000000500a3000000000181506d00000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL58 : gridL58.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH58 : Grid := ⟨9, 1592, (2, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 62, 63, 83, 111, 125, 143, 167, 191, 223, 251, 255, 383, 447, 575, 671, 895, 1007, 1151]), [(1, [0, 7, 14, 21, 28, 203, 217, 245, 273]), (0, [0, 33, 99, 132, 231, 429, 495, 627, 1023, 1122, 1287]), (9, [0, 33, 99, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (8, [0, 7, 14, 21, 28, 105, 161, 203, 217, 245, 273, 308, 329, 413, 441]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 159, 223]), (7, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 41, 47, 55, 62, 71, 83, 127, 191])], subDigits 0xc0006400b687e9bbb1ff7fffdffdf5fffffffffffffffffffe 13788 0x40184088298a8aabbbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH58 : gridH58.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R058
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need58 : Fin 14 → ℕ := ![146432, 11, 891, 7, 5, 27, 1, 1, 27648, 5, 7, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base58 : Fin 14 → ℕ := ![146432, 11, 17820, 3780, 540, 540, 2, 2, 27648, 540, 3780, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels58 : Panels := ⟨1, 540, 1720624, [], subDigits 0x8 17176 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3188, 3191, 3198, 3200, 3201, 3206, 3213]), (0x4000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3189, 3194, 3196, 3199, 3201, 3208]), (0x8000000000000100000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3189, 3196, 3198, 3199, 3200, 3205, 3208]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3190, 3196, 3199, 3201, 3208, 3209]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3190, 3197, 3199, 3201, 3208, 3209]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3194, 3200, 3201, 3204, 3206, 3213]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3196, 3198, 3200, 3201, 3207, 3208, 3209]), (0x20000000000000400800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3197, 3202, 3203, 3204, 3206, 3212]), (0x2000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3191, 3198, 3200, 3201, 3205, 3206, 3213]), (0x200000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3193, 3194, 3197, 3199, 3200, 3205, 3206, 3208]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3186, 3195, 3201, 3203, 3206, 3208, 3213]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3188, 3199, 3200, 3202, 3208, 3210, 3212]), (0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3189, 3192, 3198, 3199, 3200, 3202, 3208]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000, [3187, 3190, 3193, 3199, 3200, 3202, 3205, 3212]), (0x10000000000000000000001000004000000000000000, [3187, 3190, 3196, 3199, 3201, 3202, 3208, 3209]), (0x1002000000010000000080000200000000002000008000000040080000200400001000000000000000000000000000400000002000000000000040000000, [3187, 3190, 3196, 3199, 3201, 3206, 3208, 3209]), (0x8000000000000100000000000000004008000000000000000000000001000004008000000000000000000000001000000000000000000000000000000000000000000, [3187, 3191, 3192, 3194, 3199, 3200, 3201, 3206]), (0x80000200000000000004008000020000080000200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3191, 3194, 3196, 3198, 3200, 3201, 3206]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3191, 3194, 3199, 3200, 3201, 3206, 3207]), (0x20000000000000400001000000008000020040000100200400800000000008010000040080000200000001000004000000000000080000200000001000000008000, [3187, 3191, 3197, 3200, 3202, 3209, 3210]), (0x80000200000000000000008000000000000000000400000000004000000000000080000000000000000000000000000000000000000000000000000000000000000, [3187, 3191, 3198, 3200, 3201, 3206, 3210]), (0x1000000000000060000000000000000900200000008020040080000020240000801004008800010000040000020200000001000000010000040000, [3187, 3191, 3198, 3200, 3201, 3206, 3213]), (0x10000000000000000000000000000000000000000000000000000000000000000000000, [3187, 3192, 3198, 3199, 3200, 3202, 3207, 3208, 3209]), (0x4000000000000000000000000000000000000, [3187, 3194, 3199, 3200, 3201, 3206, 3211, 3212]), (0x801000000000000000040000000000000800000000000000020040000000200000001000000008000000000000100200000000000000008000000040000100000, [3187, 3196, 3198, 3199, 3200, 3205, 3206, 3208]), (0x10000000000000000000000000010000000040000000000000000000000000000000000000, [3187, 3196, 3198, 3199, 3201, 3206, 3208]), (0x2000000000000000000100200000000000004000000000000000000000000001000000000000000000000000000000, [3187, 3196, 3198, 3199, 3202, 3204, 3206, 3208]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3188, 3189, 3197, 3199, 3201, 3203, 3208, 3209]), (0x20040000100200000800000000000010000040080100200000001000000000000020040000100000000000002004000000000040080100000000000000004000000020, [3188, 3191, 3193, 3196, 3198, 3200, 3202, 3207]), (0x1000000000010000000000100000000000000004000000000000000000000000000002000000000000000000000000000000000000000000000000000, [3188, 3191, 3194, 3196, 3198, 3200, 3201, 3206, 3207]), (0x100000000000002004000000000000000000000000000000004000000020040000000000400001000000008000020000000100200000000002004, [3188, 3191, 3194, 3200, 3201, 3203, 3206, 3213]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000, [3188, 3191, 3195, 3200, 3201, 3203, 3206, 3213]), (0x100000400000000004000000000000000100000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000, [3188, 3191, 3198, 3200, 3201, 3203, 3206, 3210]), (0x40000000000000000000000000000000000000000000400000000004000000000000080100000000800000000000010020000, [3188, 3191, 3198, 3200, 3201, 3203, 3206, 3213]), (0x400001000000000000000000000100200400000002000008000000000000, [3188, 3191, 3198, 3200, 3201, 3206, 3207, 3213]), (0x4000000000000000000000000000000000, [3188, 3193, 3199, 3200, 3205, 3206, 3207, 3212]), (0x2000000000000000000000000000, [3188, 3197, 3199, 3202, 3204, 3206, 3208, 3209]), (0x400000000004008000000000000000000400000000004000000000000000000000000000000000008000000000000000200000000000000008000000, [3189, 3191, 3196, 3198, 3200, 3202, 3207, 3208]), (0x400400000000000000000000000000000000000800000000000000000040000000000000001000000, [3190, 3193, 3199, 3200, 3203, 3205, 3212]), (0x100000000000000000000000000000080000000000800000000000000000000080, [3190, 3196, 3199, 3201, 3202, 3207, 3208, 3209]), (0x80000000000000000000010000000000000000000000000000000008000000000000000000400001000000000010000000000000000400001000000000010000, [3190, 3196, 3199, 3201, 3203, 3208, 3209]), (0x100200400000000000008000000040000100000000000000000000010000000000000000000800002004008000020000080100200000000000000008010000000080100, [3190, 3196, 3199, 3201, 3204, 3206, 3208, 3209]), (0x20000000000000000000000000000000000000000000000400000000004000010, [3190, 3199, 3200, 3201, 3203, 3208, 3209]), (0x10000040080000000400801000000000010020040000000000000800000000000010000000000000000000000002000000000000000000000000000800000000000, [3191, 3192, 3194, 3199, 3200, 3201, 3204, 3206]), (0x1002004008010000040080100200000001002004008000000040080100200000001002004008000020040080100200000801002000008010020040080100200000800, [3191, 3192, 3197, 3202, 3203, 3204, 3206, 3212]), (0x400801002004008010020040080100200400801000004008010020040080000000400801002000008010020040000100200400800000004008010020040080000200000, [3191, 3193, 3196, 3198, 3203, 3204, 3205, 3206]), (0x100000400800000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3191, 3194, 3196, 3198, 3200, 3201, 3205, 3206, 3207]), (0x4008010020040080000200400801000000008010020000000100200000800000000008000000000000000000000000000000000000000000000000000000000000000, [3191, 3194, 3196, 3199, 3200, 3201, 3204, 3206]), (0x2004008010020040000100200400800002004008000020000000100200400000002000000000000000000000000000000000000000000000000000000000000000000, [3191, 3194, 3196, 3200, 3201, 3202, 3204, 3206]), (0x800000000000010000000000000400800800000000008030000000080000200c01003002004008010020000180100200c0000100600000801000, [3191, 3194, 3200, 3201, 3204, 3206, 3213]), (0x2000000000000000000000000000000000000, [3191, 3195, 3200, 3201, 3202, 3204, 3206, 3213]), (0x400000000000000000000000000000000000000, [3191, 3196, 3197, 3202, 3203, 3204, 3206, 3212]), (0x1000000000000000000000000000000800002000000000000000080000200000800000000000000020000000000000000800002000000000000, [3191, 3196, 3198, 3200, 3201, 3202, 3207, 3208, 3209]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3191, 3196, 3198, 3201, 3203, 3206, 3208]), (0x10000000080100200000800002004000000000000080000000000001000000000000000000000100000400800002000008010020040000100000000800002000000000, [3191, 3197, 3200, 3202, 3204, 3209, 3210]), (0x40000000000000800002000000000000000080000200000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3191, 3198, 3200, 3201, 3203, 3206, 3208, 3210]), (0x20040000000000000000002000008000000000000000000400000002004008000000040, [3191, 3198, 3200, 3201, 3203, 3206, 3208, 3213]), (0x200000000000000000000000000080000000000000000000000000000000080100200400000000000008010000040080100200400000000000008, [3191, 3198, 3200, 3201, 3204, 3206, 3213]), (0x2000000000000000000000200000800000000000000020000000000000000000000000000000020000000, [3191, 3198, 3200, 3201, 3205, 3206, 3207, 3213]), (0x10000000000000000000000000000000000000000000000000000000000000, [3192, 3193, 3194, 3199, 3200, 3201, 3205, 3206, 3207]), (0x400800000000000000000000000000000000000000004000000000000000000000400001, [3192, 3195, 3197, 3201, 3202, 3203, 3205, 3207]), (0x80000000000000000000000000000000000100000400, [3192, 3197, 3199, 3202, 3204, 3206, 3208, 3209]), (0x2000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000002004000, [3193, 3194, 3199, 3200, 3203, 3205, 3206, 3211, 3212]), (0x800000000, [3193, 3194, 3199, 3200, 3205, 3206, 3207, 3212]), (0x200400000002004000010020000080000000400001002000000010000000080100000400800002004000010020040080000000400801002004000010020000080000200, [3193, 3198, 3199, 3200, 3203, 3205, 3206, 3208]), (0x800000000000000020000000000000400800000000000000020000000100000000000000000000000000040000000000000801000004000000020000000000, [3194, 3196, 3199, 3201, 3204, 3206, 3208]), (0x10000000000000000000000000000000000000000000000000000000, [3195, 3196, 3201, 3202, 3203, 3206, 3208]), (0x10000000000000000000000000004000010000000080000000000000000004000000000000080000000400000002, [3195, 3200, 3201, 3202, 3206, 3207, 3208]), (0x20000000000000000000000000000000000000, [3196, 3198, 3199, 3201, 3203, 3206, 3208])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs58 :
    Inputs 5443200000 840 256 1080000 513719 1 2 need58 base58 gridL58 gridH58 panels58 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows58 : panels58.ok gridL58.out gridH58.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected58 : Needed14_58 :=
  bands doneL58 doneH58 inputs58 rows58
    (xs := needed14_58) (by decide +kernel)

end SunCheck14
end

-- Raster14R059
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL59 : Grid := ⟨10, 1272, (0, [0, 5, 6, 10, 14, 18, 22, 23, 25, 26, 33, 38, 43, 48, 54, 61, 62, 70, 78, 79, 82, 88, 103, 110, 118, 124, 126, 138, 142, 158, 160, 173, 187, 190, 198, 222, 241, 254, 268, 286, 298, 313, 348, 376, 382, 398, 403, 418, 430, 446, 448, 484, 502, 510, 523, 538, 558, 565, 574, 598, 628, 638, 646, 670, 673, 698, 718, 754, 766, 798, 808, 838, 862, 894, 898, 943, 958, 970, 1006, 1048, 1078, 1118, 1132, 1150, 1198, 1213, 1258]), [(10, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (7, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 19, 20, 26, 27, 31, 34, 39, 41, 44, 47, 53, 79, 89, 104, 134, 149, 159, 174, 242, 255]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 63, 69, 71, 79, 80, 83, 95, 99, 107, 111, 127, 139, 143, 149, 174, 188, 255, 279, 319, 383, 399, 419, 559, 566, 599, 639]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 89, 95, 104, 111, 125, 127, 143, 159, 161, 174, 179, 188, 191, 209, 215, 224, 239, 269, 287, 299, 314, 319, 335, 377, 383, 399, 404, 431, 447, 449, 479, 503, 524, 539, 566, 575, 599, 629, 639, 699, 809, 839, 863, 959])], subDigits 0x1002 11840 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffefffffffefffffeffffff7fffffffffffffffffff7ffffffffffffff7fffffffff7ffdf7fb6da200000000000000000004c3cfffffffffec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00010000000100000100000080000000000000000000800000000000000800000000080020804925dfffffffffffffffffffb3c3000000000140000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL59 : gridL59.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH59 : Grid := ⟨11, 1512, (3, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 251, 255, 287]), [(4, [0, 7, 21, 28, 49, 63, 105, 133, 217, 273]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 627, 891, 1122]), (11, [0, 77, 154, 231, 308, 539, 616, 847, 1078, 1155, 1309, 1463]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 187, 319, 341, 374, 385, 429, 517, 605, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 287])], subDigits 0x401004042900121481800803120400048021414004103060004c122441630e402cf0e645556e4c032714e4198b4ac6068528522e50840102205164c945341127cdb751d7f0cdb24b71fedf3f9ffb7fbff7fdffffbf7efddd5ffffffdffd77f3effffbf7f77dfdfedeffffdf5f7bffffdfbdefffcfdefcfcfbeffeff7fffefdffff7ffffffffffffffffffffff8 15420 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000002000080000000010080002000000002000000280000000002000000000008010400000223002200410010000000240808400080280042c8863408000008001020ed63242ac220122c619280052180408252308048081800a0001008000184902000240020020321472041108025a04ec02891eed68f2bc4798c560d025bcc188c7119c6e99e9176ebb9e6dbb3afe7fdffffcfde7eaeef6efbbef2fcffbfbd6ffedeb5ef8000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH59 : gridH59.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R059
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need59 : Fin 14 → ℕ := ![146432, 11, 891, 1, 5, 189, 1, 1, 27648, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base59 : Fin 14 → ℕ := ![146432, 5940, 17820, 2, 540, 3780, 1, 1, 27648, 540, 1, 17820, 41580, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels59 : Panels := ⟨1, 540, 820299, [], subDigits 0x8 18084 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffff7fffffff7fffff7fffffbfffffffffffffffffffbffffffffffffffbfffffffffbffefbfdb6d10000000000000000000261e7fffffffff600000000000000000000, [1519, 1522, 1524, 1525, 1526, 1527, 1528, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x800, [1521, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541]), (0x8000000080000080000040000000000000000000400000000000000400000000040010402492efffffffffffffffffffd9e180000000009fffffffffffffffff7ff, [1522, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs59 :
    Inputs 5443200000 840 16 1080000 985549 3 1 need59 base59 gridL59 gridH59 panels59 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows59 : panels59.ok gridL59.out gridH59.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected59 : Needed14_59 :=
  bands doneL59 doneH59 inputs59 rows59
    (xs := needed14_59) (by decide +kernel)

end SunCheck14
end

-- Raster14R060
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL60 : Grid := ⟨9, 945, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 485, 503, 511, 524, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 799, 839, 863, 895]), [(0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 35, 39, 44, 47, 59, 62, 63, 69, 71, 74, 80, 89, 95, 99, 104, 111, 159, 188, 209, 224, 239, 242, 251, 269, 279, 287, 323, 335, 377, 383, 404, 447, 449, 479, 485, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 839, 863]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 419, 447, 449, 479, 503, 524, 539, 575, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 863])], addDigits 0x40000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002 7672 0x7f5ffd7ffdffdfbdbf7ffbbbffffbfdbdef7fbffffdeffffd9ffffff7dfdfffffd7bdddfffffbd7dd7fffff7ff7f77fffbff7ffbf7ff5ff7ffdffd7fffffffffffffdff800000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040000040000000040000000000000000000000000000040200000000000000000000008000000000000000000000000000000000000000000002000800200204240800444000040042108040000210000260000008202000002842220000042822800000800808800040080040800a00a002002800000000000002007ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff802000800200204200800404000000242108040000210000060000008202000002802220000042822800000800800800040080040800a008002002800000000000002007fdfff7ffdffdfbdff7ffbfbffffbfdbdef7fbffffdeffffd9ffffff7dfdfffffd7fdddfffffbd7dd7fffff7ff7ff7fffbff7ffbf7ff5ff5ffdffd7fffffffffffffdffff7ffdffffffffffbfffffbfffffbfdfffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff800000000200004040800444000040242108000000210000260000008202000002842020000042822800000800808800040080040800a00a002002800000000000002007fffffffffffffffbfffffbfffffbfffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfff7ffdffdfbdff7ffbfbfffffffbdef7ffffffdefffff9ffffff7dfdfffffd7fdfdfffffbd7dd7fffff7ff7ff7fffbff7ffbf7ff5ff5ffdffd7fffffffffffffdff80a0028000002002000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL60 : gridL60.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH60 : Grid := ⟨10, 1587, (2, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 55, 63, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 767, 895, 1007, 1151, 1343]), [(9, [0, 33, 132, 198, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 11, 22, 33, 44, 55, 1221, 1309, 1375, 1397, 1529, 1573]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122, 1287]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 413, 833, 1113]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 79, 111, 127]), (7, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63])], subDigits 0xaebffffffbfc8340c137fbeff7fffffbdfffbf7f6deeddfffffbfffffffffffffffffffffffffe 15516 0x20002000002000020000002000000008812000d0001001046000024202800a8244000d24248320a8000180082000244c345040400c2826a882fa64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH60 : gridH60.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R060
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need60 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5, 27648, 1, 7, 27, 5, 1, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base60 : Fin 14 → ℕ := ![1001, 11, 17820, 1, 540, 27648, 1, 3780, 540, 540, 1, 17820, 5940, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels60 : Panels := ⟨1, 540, 1714905, [], subDigits 0x8 19008 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3175, 3176, 3177, 3180, 3182, 3189]), (0x4001000000400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3175, 3177, 3179, 3181, 3182, 3183]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3176, 3177, 3178, 3181, 3182, 3185, 3186]), (0xfebffafffbffbf7b7efff777ffff7fb7bdeff7ffffbdffffb3fffffefbfbfffffaf7bbbfffff7afbafffffeffefeeffff7fefff7effebfebffbffaffffffffffffffbff, [3176, 3177, 3179, 3180, 3182, 3187]), (0x80000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, [3176, 3177, 3179, 3181, 3183, 3184]), (0x80000080000000000000000000000000000000000000000000080000000000000000000000010000000000000000000000000000000000000000000, [3176, 3178, 3180, 3182, 3183, 3184]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3176, 3178, 3182, 3183, 3184, 3190]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3176, 3178, 3182, 3183, 3185, 3190]), (0x4000080010008080000000842100000004200000c0000010404000005004040000085045000001001001000080100081001401000400500000000000000400, [3177, 3178, 3179, 3181, 3182, 3183]), (0x400000000000000000000000, [3177, 3178, 3179, 3182, 3183, 3187])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs60 :
    Inputs 5443200000 840 91 1080000 2382626 1 2 need60 base60 gridL60 gridH60 panels60 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows60 : panels60.ok gridL60.out gridH60.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected60 : Needed14_60 :=
  bands doneL60 doneH60 inputs60 rows60
    (xs := needed14_60) (by decide +kernel)

end SunCheck14
end

-- Raster14R061
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL61 : Grid := ⟨7, 1118, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 242, 251, 269, 279, 287, 299, 314, 319, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 755, 799, 809, 895, 944, 1049, 1079]), [(7, [0, 6, 12, 13, 14, 18, 19, 48, 54, 103, 124, 166, 187, 198, 222, 223, 241, 286, 313, 348, 403, 418, 430, 446, 448, 478, 484, 510, 523, 538, 558, 565, 628, 673, 698, 754, 766, 798, 808, 862, 894, 898, 943, 1006]), (3, [0, 1, 2, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 71, 74, 79, 80, 89, 95, 104, 107, 125, 134, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 287, 314, 319, 349, 377, 383, 404, 419, 447, 449, 524, 559, 575, 639, 647, 671, 674, 719, 767, 799, 809, 863, 1007, 1049, 1079]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 104, 107, 111, 125, 127, 139, 143, 149, 159, 161, 174, 179, 188, 191, 199, 209, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 431, 447, 449, 479, 503, 524, 566, 575, 599, 629, 639, 647, 671, 674, 699, 767, 799, 809, 863, 895, 899, 1007, 1049, 1079])], subDigits 0x200000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 3944 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdf800000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL61 : gridL61.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH61 : Grid := ⟨12, 1457, (8, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 575, 671, 895]), [(12, [0, 143, 286, 429, 572, 858, 1001, 1144, 1287]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122]), (0, [0, 11, 22, 33, 44, 297, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), (3, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 217, 245, 441, 497, 665, 889]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 220, 253, 297, 385, 429, 451]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 279])], subDigits 0x42ca13491a52660f61d8bd73a3228d18a252633b131e95b7e4d3f39578da11bff7d3eeffdbfbddbffbfffefff7fdffbfffffffffffefffffffffffffffffffffffffffffffffffffffff8 16552 0x80000000000000000000000000000000000000000400000000000000000000080000000848000000080000102380410400000880080c040400120000c0520000580240080a087a0000c000092098008400d242102c0b6274c101f2ae63437311a1784f80f8ae3e0000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH61 : gridH61.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R061
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need61 : Fin 14 → ℕ := ![146432, 11, 891, 1, 35, 27, 1, 1, 27648, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base61 : Fin 14 → ℕ := ![146432, 5940, 17820, 1, 3780, 540, 1, 1, 27648, 540, 2, 6237, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels61 : Panels := ⟨1, 540, 790144, [], subDigits 0x4 18616 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1464, 1466, 1467, 1469, 1475, 1476]), (0x4000200000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1465, 1466, 1467, 1468, 1469, 1470, 1471]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1465, 1469, 1470, 1471, 1473, 1475]), (0x40000000000000, [1465, 1467, 1468, 1469, 1470, 1471]), (0xfffdffffffffffffffffefffffffffffffffffffffffffffffffffffbfffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff, [1469, 1470, 1471, 1472, 1473, 1475])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs61 :
    Inputs 5443200000 840 136 1080000 1429217 3 1 need61 base61 gridL61 gridH61 panels61 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows61 : panels61.ok gridL61.out gridH61.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected61 : Needed14_61 :=
  bands doneL61 doneH61 inputs61 rows61
    (xs := needed14_61) (by decide +kernel)

end SunCheck14
end














open SunRows SunBands SunCheck14
theorem orient {a b d : ℕ} (h : Run 14 5443200000 (5443200000/d) a b)
    (dv : 5443200000/d ∣ 5443200000) :
    ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → Hit 14 5443200000 z := by
  intro x lo hi z e
  rcases e with e|e
  · exact h x lo hi z e
  · exact (h x lo hi).reflect (by decide) dv e z (Nat.ModEq.refl _)
theorem item38_0 : Run 14 5443200000 (5443200000/6) 192907652 200847812 :=
  selected38 (needed14_38[0]) (List.getElem_mem _)
theorem item40_0 : Run 14 5443200000 (5443200000/6) 140042418 143349938 :=
  selected40 (needed14_40[0]) (List.getElem_mem _)
theorem item42_0 : Run 14 5443200000 (5443200000/6) 143083659 148679139 :=
  selected42 (needed14_42[0]) (List.getElem_mem _)
theorem item44_0 : Run 14 5443200000 (5443200000/6) 295145824 305091004 :=
  selected44 (needed14_44[0]) (List.getElem_mem _)
theorem item45_0 : Run 14 5443200000 (5443200000/6) 17697391 18859471 :=
  selected45 (needed14_45[0]) (List.getElem_mem _)
theorem item45_1 : Run 14 5443200000 (5443200000/6) 18861091 19454011 :=
  selected45 (needed14_45[1]) (List.getElem_mem _)
theorem item45_2 : Run 14 5443200000 (5443200000/6) 16297171 16469971 :=
  selected45 (needed14_45[2]) (List.getElem_mem _)
theorem item45_3 : Run 14 5443200000 (5443200000/6) 16471051 16610371 :=
  selected45 (needed14_45[3]) (List.getElem_mem _)
theorem item46_0 : Run 14 5443200000 (5443200000/6) 436127151 443915841 :=
  selected46 (needed14_46[0]) (List.getElem_mem _)
theorem item47_0 : Run 14 5443200000 (5443200000/6) 74720082 83257842 :=
  selected47 (needed14_47[0]) (List.getElem_mem _)
theorem item48_0 : Run 14 5443200000 (5443200000/6) 333920082 342457842 :=
  selected48 (needed14_48[0]) (List.getElem_mem _)
theorem item50_0 : Run 14 5443200000 (5443200000/6) 50545044 56049300 :=
  selected50 (needed14_50[0]) (List.getElem_mem _)
theorem item51_0 : Run 14 5443200000 (5443200000/6) 426014314 434807134 :=
  selected51 (needed14_51[0]) (List.getElem_mem _)
theorem item52_0 : Run 14 5443200000 (5443200000/6) 112376597 120570017 :=
  selected52 (needed14_52[0]) (List.getElem_mem _)
theorem item56_0 : Run 14 5443200000 (5443200000/6) 444675408 450210948 :=
  selected56 (needed14_56[0]) (List.getElem_mem _)
theorem item57_0 : Run 14 5443200000 (5443200000/6) 341791653 349985073 :=
  selected57 (needed14_57[0]) (List.getElem_mem _)
theorem item58_0 : Run 14 5443200000 (5443200000/6) 278903699 286270379 :=
  selected58 (needed14_58[0]) (List.getElem_mem _)
theorem item59_0 : Run 14 5443200000 (5443200000/6) 19255369 28032529 :=
  selected59 (needed14_59[0]) (List.getElem_mem _)
theorem item60_0 : Run 14 5443200000 (5443200000/6) 102781046 110928566 :=
  selected60 (needed14_60[0]) (List.getElem_mem _)
theorem item61_0 : Run 14 5443200000 (5443200000/6) 149195897 158362937 :=
  selected61 (needed14_61[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact ⟨⟨⟨⟨orient (d := 6) item38_0 (by decide),orient (d := 6) item40_0 (by decide)⟩,⟨orient (d := 6) item42_0 (by decide),⟨orient (d := 6) item44_0 (by decide),orient (d := 6) item45_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item45_1 (by decide),orient (d := 6) item45_2 (by decide)⟩,⟨orient (d := 6) item45_3 (by decide),⟨orient (d := 6) item46_0 (by decide),orient (d := 6) item47_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item48_0 (by decide),orient (d := 6) item50_0 (by decide)⟩,⟨orient (d := 6) item51_0 (by decide),⟨orient (d := 6) item52_0 (by decide),orient (d := 6) item56_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item57_0 (by decide),orient (d := 6) item58_0 (by decide)⟩,⟨orient (d := 6) item59_0 (by decide),⟨orient (d := 6) item60_0 (by decide),orient (d := 6) item61_0 (by decide)⟩⟩⟩⟩⟩
