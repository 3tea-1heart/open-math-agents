import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R3
import Mathlib

/-
Adapted from Nilradical v2.0.0, Kourovka 21.80 (including 21.79),
https://github.com/alunik/kourovka-lean/tree/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem2180
Based on the labelled line of Hyde, Lodha, Navas and Rivas and the
encoding methods of Le Roux and Mann, and Belk, Hyde and Matucci.
Ported to the OMA Mathlib revision and reorganized for Kourovka 8.8a.
-/
noncomputable section

section
namespace L88.Recurrence
abbrev Labels:=ℤ→ Bool
def Syndetic (P:ℤ→ Prop):Prop :=
 ∃ B:ℤ,0 < B∧∀ a:ℤ,∃ b:ℤ,a ≤ b∧b < a + B∧P b
def Straight (ρ:Labels) (r:ℕ) (x y:ℤ):Prop :=
 x % 2= y % 2∧∀ i:ℤ,i.natAbs ≤ r→ ρ (x + i)= ρ (y + i)
def Reversed (ρ:Labels) (r:ℕ) (x y:ℤ):Prop :=
 x % 2= y % 2∧∀ i:ℤ,i.natAbs ≤ r→ ρ (x + i)= !(ρ (y - i))
def Same (ρ:Labels) (r:ℕ) (x y:ℤ):Prop :=
 Straight ρ r x y ∨ Reversed ρ r x y
structure QuasiPeriodic (ρ:Labels):Prop where
 copies:∀ (r:ℕ) (x:ℤ),Syndetic (Straight ρ r x)
 mirrors:∀ (r:ℕ) (x:ℤ),Syndetic (Reversed ρ r x)
variable {ρ:Labels} {r s:ℕ} {x y z:ℤ} {P Q:ℤ→ Prop}
lemma Syndetic.mono (h:Syndetic P) (hp:∀ t,P t→ Q t):Syndetic Q:=by
 obtain ⟨B,hB,h⟩:=h
 refine ⟨B,hB,fun a => ?_⟩
 obtain ⟨b,ha,hb,hpb⟩:=h a
 exact ⟨b,ha,hb,hp b hpb⟩
lemma Syndetic.exists_site (h:Syndetic P):∃ t,P t:=by
 obtain ⟨_,_,hs⟩:=h
 obtain ⟨t,_,_,ht⟩:=hs 0
 exact ⟨t,ht⟩
lemma syndetic_of_progression (a d:ℤ) (hd:0 < d)
   (h:∀ k:ℤ,P (a + d * k)):Syndetic P:=by
 refine ⟨d,hd,fun t => ?_⟩
 have hn:=Int.emod_nonneg (a - t) (ne_of_gt hd)
 have hl:=Int.emod_lt_of_pos (a - t) hd
 refine ⟨t + (a - t) % d,by omega,by omega,?_⟩
 have he:t + (a - t) % d= a + d * (-((a - t) / d)):=by
   rw [mul_neg]
   have:=Int.emod_add_mul_ediv (a - t) d
   omega
 rw [he]
 exact h _
section Example
def digit (t:ℤ):Bool :=
 if _h:t= 0 then false
 else if _k:t % 3= 0 then digit (t / 3)
 else decide (t % 3= 1)
termination_by t.natAbs
decreasing_by omega
private lemma digit_three (t:ℤ):digit (3 * t)= digit t:=by
 by_cases ht:t= 0
 · rw [ht,mul_zero]
 have hne:3 * t≠0:=by omega
 have hm:(3 * t) % 3= 0:=by omega
 have hd:(3 * t) / 3= t:=by omega
 conv_lhs => rw [digit]
 simp [hne,hm,hd]
private lemma digit_one {t:ℤ} (ht:t % 3= 1):digit t= true:=by
 have hne:t≠0:=by omega
 rw [digit]
 simp [hne,ht]
private lemma digit_two {t:ℤ} (ht:t % 3= 2):digit t= false:=by
 have hne:t≠0:=by omega
 rw [digit]
 simp [hne,ht]
lemma digit_period (n:ℕ) :
   ∃ p:ℤ,0 < p∧p % 2= 1 ∧
     ∀ t:ℤ,t≠0→ t.natAbs ≤ n→ ∀ k:ℤ,
       digit (t + p * k)= digit t∧digit (-t + p * k)= !(digit t):=by
 induction n with
 | zero =>
   refine ⟨1,by omega,by omega,?_⟩
   intro t ht hn
   omega
 | succ n ih =>
   obtain ⟨p,hp,hpodd,hs⟩:=ih
   refine ⟨3 * p,by omega,by omega,?_⟩
   intro t ht hn k
   rw [mul_assoc (3:ℤ) p k]
   have hc:t % 3= 0 ∨ t % 3= 1 ∨ t % 3= 2:=by omega
   rcases hc with h | h | h
   · have he:t= 3 * (t / 3):=by omega
     have ha:t + 3 * (p * k)= 3 * (t / 3 + p * k):=by omega
     have hb:-t + 3 * (p * k)= 3 * (-(t / 3) + p * k):=by omega
     have ht':digit t= digit (t / 3) :=
       (congrArg digit he).trans (digit_three _)
     rw [ha,hb,digit_three,digit_three,ht']
     exact hs (t / 3) (by omega) (by omega) k
   · have ha:(t + 3 * (p * k)) % 3= 1:=by omega
     have hb:(-t + 3 * (p * k)) % 3= 2:=by omega
     rw [digit_one ha,digit_two hb,digit_one h]
     exact ⟨rfl,rfl⟩
   · have ha:(t + 3 * (p * k)) % 3= 2:=by omega
     have hb:(-t + 3 * (p * k)) % 3= 1:=by omega
     rw [digit_two ha,digit_one hb,digit_two h]
     exact ⟨rfl,rfl⟩
def ternary:Labels:=fun x => digit (2 * x + 1)
lemma ternary_quasiPeriodic:QuasiPeriodic ternary:=by
 constructor
 · intro r x
   obtain ⟨p,hp,_,hs⟩:=digit_period (2 * x.natAbs + 2 * r + 1)
   apply syndetic_of_progression x (2 * p) (by omega)
   intro k
   refine ⟨?_,?_⟩
   · rw [mul_assoc (2:ℤ) p k]
     omega
   intro i hi
   change digit (2 * (x + i) + 1)= digit (2 * (x + 2 * p * k + i) + 1)
   rw [show 2 * (x + 2 * p * k + i) + 1 =
       2 * (x + i) + 1 + p * (4 * k) by ring]
   exact (hs (2 * (x + i) + 1) (by omega) (by omega) (4 * k)).1.symm
 · intro r x
   obtain ⟨p,hp,hodd,hs⟩:=digit_period (2 * x.natAbs + 2 * r + 1)
   apply syndetic_of_progression (-x - 1 + p) (2 * p) (by omega)
   intro k
   refine ⟨?_,?_⟩
   · rw [mul_assoc (2:ℤ) p k]
     omega
   intro i hi
   change digit (2 * (x + i) + 1)= !(digit (2 * (-x - 1 + p + 2 * p * k - i) + 1))
   rw [show 2 * (-x - 1 + p + 2 * p * k - i) + 1 =
       -(2 * (x + i) + 1) + p * (2 + 4 * k) by ring]
   rw [(hs (2 * (x + i) + 1) (by omega) (by omega) (2 + 4 * k)).2,Bool.not_not]
end Example
section Comparisons
lemma Same.parity (h:Same ρ r x y):x % 2= y % 2 :=
 h.elim (fun he => he.1) (fun he => he.1)
lemma Same.refl (ρ:Labels) (r:ℕ) (x:ℤ):Same ρ r x x :=
 Or.inl ⟨rfl,fun _ _ => rfl⟩
lemma Same.shrink (h:Same ρ r x y) (hs:s ≤ r):Same ρ s x y:=by
 rcases h with h | h
 · exact Or.inl ⟨h.1,fun i hi => h.2 i (hi.trans hs)⟩
 · exact Or.inr ⟨h.1,fun i hi => h.2 i (hi.trans hs)⟩
lemma Same.symm (h:Same ρ r x y):Same ρ r y x:=by
 rcases h with h | h
 · exact Or.inl ⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩
 · refine Or.inr ⟨h.1.symm,?_⟩
   intro i hi
   have he:=h.2 (-i) (by omega)
   rw [show x + -i= x - i by omega,show y - -i= y + i by omega] at he
   rw [he,Bool.not_not]
lemma Same.trans (h:Same ρ r x y) (k:Same ρ r y z):Same ρ r x z:=by
 have hp:=h.parity.trans k.parity
 rcases h with h | h <;> rcases k with k | k
 · exact Or.inl ⟨hp,fun i hi => (h.2 i hi).trans (k.2 i hi)⟩
 · exact Or.inr ⟨hp,fun i hi => (h.2 i hi).trans (k.2 i hi)⟩
 · refine Or.inr ⟨hp,?_⟩
   intro i hi
   have he:=k.2 (-i) (by omega)
   rw [show y + -i= y - i by omega,show z + -i= z - i by omega] at he
   rw [h.2 i hi,he]
 · refine Or.inl ⟨hp,?_⟩
   intro i hi
   have he:=k.2 (-i) (by omega)
   rw [show y + -i= y - i by omega,show z - -i= z + i by omega] at he
   rw [h.2 i hi,he,Bool.not_not]
private lemma sign_ne_complement (b:Bool):b≠!b:=by
 cases b <;> simp
lemma no_near_reversal (hd:(y - x).natAbs ≤ r):¬ Reversed ρ r x y:=by
 rintro ⟨hp,hw⟩
 let i:ℤ:=(y - x) / 2
 have hi:i.natAbs ≤ r:=by dsimp [i]; omega
 have he:x + i= y - i:=by dsimp [i]; omega
 have h:=hw i hi
 rw [he] at h
 exact sign_ne_complement _ h
lemma Reversed.center (h:Reversed ρ r x y):ρ x= !(ρ y):=by
 simpa using h.2 0 (by simp)
lemma Straight.center (h:Straight ρ r x y):ρ x= ρ y:=by
 simpa using h.2 0 (by simp)
end Comparisons
section UniformSeparation
lemma QuasiPeriodic.no_period (hρ:QuasiPeriodic ρ) {d:ℤ} (hd:d≠0) :
   ¬ Function.Periodic ρ d:=by
 intro hp
 obtain ⟨c,hc⟩:=(hρ.mirrors d.natAbs 0).exists_site
 let i:=(c / 2) % d
 have hn:0 ≤ i:=Int.emod_nonneg _ hd
 have hl:i < (d.natAbs:ℤ):=by
   rw [← Int.abs_eq_natAbs]
   exact Int.emod_lt_abs _ hd
 have hm:=hc.2 i (by omega)
 have hc2:0 % 2= c % 2:=hc.1
 have he:i + d * (c / 2 / d)= c / 2:=Int.emod_add_mul_ediv _ _
 have hi:c - i= i + 2 * (c / 2 / d) * d:=by
   calc
     c - i= 2 * (i + d * (c / 2 / d)) - i:=by omega
     _= i + 2 * (c / 2 / d) * d:=by ring
 have hper:ρ (i + 2 * (c / 2 / d) * d)= ρ i:=by
   simpa using hp.int_mul (2 * (c / 2 / d)) i
 rw [zero_add,hi,hper] at hm
 exact sign_ne_complement _ hm
lemma QuasiPeriodic.mismatches (hρ:QuasiPeriodic ρ) {d:ℤ} (hd:d≠0) :
   Syndetic (fun t => ρ t≠ρ (t + d)):=by
 have hw:∃ x:ℤ,ρ x≠ρ (x + d):=by
   by_contra! h
   exact hρ.no_period hd (fun t => (h t).symm)
 obtain ⟨t,ht⟩:=hw
 refine (hρ.copies d.natAbs t).mono ?_
 intro y hy
 have h0:=hy.center
 have h1:=hy.2 d le_rfl
 exact fun e => ht (h0.trans (e.trans h1.symm))
lemma QuasiPeriodic.uniform_separation (hρ:QuasiPeriodic ρ) (L:ℕ) :
   ∃ r:ℕ,L ≤ r ∧
     ∀ x y:ℤ,x < y→ y ≤ x + L→ ¬ Same ρ r x y:=by
 induction L with
 | zero =>
   refine ⟨0,le_rfl,?_⟩
   intro x y hxy hy
   omega
 | succ L ih =>
   obtain ⟨r,_,hr⟩:=ih
   obtain ⟨B,hB,hdiff⟩ :=
     hρ.mismatches (d:=(L:ℤ) + 1) (by omega)
   let R:=r + (L + 1) + B.toNat
   have hR:L + 1 ≤ R:=by dsimp [R]; omega
   have hB':B ≤ (R:ℤ):=by dsimp [R]; omega
   have hr':r ≤ R:=by dsimp [R]; omega
   refine ⟨R,hR,?_⟩
   intro x y hxy hy he
   by_cases hsmall:y ≤ x + L
   · exact hr x y hxy hsmall (he.shrink hr')
   rcases he with he | he
   · obtain ⟨t,ht,ht',hne⟩:=hdiff x
     have hm:=he.2 (t - x) (by omega)
     rw [show x + (t - x)= t by omega,
         show y + (t - x)= t + ((L:ℤ) + 1) by omega] at hm
     exact hne hm
   · exact no_near_reversal (by omega) he
end UniformSeparation
section Cuts
def Next (P:ℤ→ Prop) (x y:ℤ):Prop :=
 P x∧P y∧x < y∧∀ t:ℤ,x < t→ t < y→ ¬ P t
lemma Syndetic.has_next (h:Syndetic P) (hx:P x):∃ y,Next P x y:=by
 classical
 obtain ⟨_,_,hs⟩:=h
 obtain ⟨y,hy,_,hpy⟩:=hs (x + 1)
 let S:=(Finset.Ioc x y).filter P
 have hS:S.Nonempty :=
   ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩,hpy⟩⟩
 have hm:S.min' hS∈ Finset.Ioc x y∧P (S.min' hS) :=
   Finset.mem_filter.mp (S.min'_mem hS)
 have hi:=Finset.mem_Ioc.mp hm.1
 refine ⟨S.min' hS,hx,hm.2,hi.1,?_⟩
 intro t h1 h2 ht
 have ht':t∈ S :=
   Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1,h2.le.trans hi.2⟩,ht⟩
 exact (not_lt_of_ge (S.min'_le t ht')) h2
lemma Syndetic.has_prev (h:Syndetic P) (hx:P x):∃ y,Next P y x:=by
 classical
 obtain ⟨B,_,hs⟩:=h
 obtain ⟨y,_,hy,hpy⟩:=hs (x - B)
 let S:=(Finset.Ico y x).filter P
 have hS:S.Nonempty :=
   ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,hpy⟩⟩
 have hm:S.max' hS∈ Finset.Ico y x∧P (S.max' hS) :=
   Finset.mem_filter.mp (S.max'_mem hS)
 have hi:=Finset.mem_Ico.mp hm.1
 refine ⟨S.max' hS,hm.2,hx,hi.2,?_⟩
 intro t h1 h2 ht
 have ht':t∈ S :=
   Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.1.trans h1.le,h2⟩,ht⟩
 exact (not_lt_of_ge (S.le_max' t ht')) h1
lemma Syndetic.bounded_gaps (h:Syndetic P) :
   ∃ B:ℤ,0 < B∧∀ x y,Next P x y→ y ≤ x + B:=by
 obtain ⟨B,hB,hs⟩:=h
 refine ⟨B,hB,?_⟩
 intro x y hn
 obtain ⟨t,ht,ht',hpt⟩:=hs (x + 1)
 by_contra! h
 exact hn.2.2.2 t (by omega) (by omega) hpt
end Cuts
section LocalTypes
abbrev Offset (r:ℕ):=↥(Finset.Icc (-(r:ℤ)) (r:ℤ))
abbrev Window (r:ℕ):=Fin 2 × (Offset r→ Bool)
def frontWord (ρ:Labels) (r:ℕ) (x:ℤ):Window r :=
 (⟨(x % 2).toNat,by omega⟩,fun i => ρ (x + i.val))
def backWord (ρ:Labels) (r:ℕ) (x:ℤ):Window r :=
 (⟨(x % 2).toNat,by omega⟩,fun i => !(ρ (x - i.val)))
def tag (ρ:Labels) (r:ℕ) (x:ℤ):Set (Window r) :=
 {frontWord ρ r x,backWord ρ r x}
private lemma offset_le (i:Offset r):i.val.natAbs ≤ r:=by
 have h:=Finset.mem_Icc.mp i.property
 omega
lemma straight_iff_frontWord:Straight ρ r x y↔frontWord ρ r x= frontWord ρ r y:=by
 constructor
 · intro h
   refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
   funext i
   exact h.2 i.val (offset_le i)
 · intro h
   have hp:(x % 2).toNat= (y % 2).toNat :=
     congrArg (fun w:Window r => w.1.val) h
   refine ⟨by omega,?_⟩
   intro i hi
   let t:Offset r:=⟨i,Finset.mem_Icc.mpr (by omega)⟩
   exact congrArg (fun w:Window r => w.2 t) h
lemma reversed_iff_backWord:Reversed ρ r x y↔frontWord ρ r x= backWord ρ r y:=by
 constructor
 · intro h
   refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
   funext i
   exact h.2 i.val (offset_le i)
 · intro h
   have hp:(x % 2).toNat= (y % 2).toNat :=
     congrArg (fun w:Window r => w.1.val) h
   refine ⟨by omega,?_⟩
   intro i hi
   let t:Offset r:=⟨i,Finset.mem_Icc.mpr (by omega)⟩
   exact congrArg (fun w:Window r => w.2 t) h
end LocalTypes
section RealOccurrences
lemma Syndetic.real_occurrences (h:Syndetic P) :
   ∃ B:ℝ,0 ≤ B∧∀ a:ℝ,∃ i:ℤ,P i∧a ≤ (i:ℝ) / 2 ∧
     (i:ℝ) / 2 ≤ a + B:=by
 obtain ⟨M,hM,hs⟩:=h
 refine ⟨((M:ℝ) + 1) / 2,by positivity,?_⟩
 intro a
 obtain ⟨i,hi,hi',hpi⟩:=hs ⌈2 * a⌉
 have hm:(⌈2 * a⌉:ℝ) ≤ (i:ℝ):=by exact_mod_cast hi
 have hn:(i:ℝ) < (⌈2 * a⌉:ℝ) + (M:ℝ):=by exact_mod_cast hi'
 exact ⟨i,hpi,by linarith [Int.le_ceil (2 * a)],
   by linarith [Int.ceil_lt_add_one (2 * a)]⟩
lemma QuasiPeriodic.real_copies (hρ:QuasiPeriodic ρ) (r:ℕ) (v:ℝ)
   (T C:ℝ→ Prop)
   (ht:∀ i:ℤ,Straight ρ r 0 i→ T ((i:ℝ) / 2))
   (hc:∀ i:ℤ,Reversed ρ r 0 i→ C ((i:ℝ) / 2)) :
   ∃ R:ℝ,0 ≤ R∧∀ a:ℝ,∃ t c:ℝ,
     v + t∈ Set.Icc a (a + R)∧c - v∈ Set.Icc a (a + R)∧T t∧C c:=by
 obtain ⟨B,hB,hstraight⟩:=(hρ.copies r 0).real_occurrences
 obtain ⟨D,hD,hreverse⟩:=(hρ.mirrors r 0).real_occurrences
 refine ⟨B + D,add_nonneg hB hD,?_⟩
 intro a
 obtain ⟨i,hi,hi₁,hi₂⟩:=hstraight (a - v)
 obtain ⟨j,hj,hj₁,hj₂⟩:=hreverse (a + v)
 exact ⟨(i:ℝ) / 2,(j:ℝ) / 2,⟨by linarith,by linarith⟩,
   ⟨by linarith,by linarith⟩,ht i hi,hc j hj⟩
end RealOccurrences
end L88.Recurrence
end

section
namespace L88.Selectors
open L88.Recurrence
structure Occ where
 site:ℤ
 pos:Bool
 deriving DecidableEq
def Occ.atOffset (p:Occ) (i:ℤ):ℤ :=
 if p.pos then p.site + i else p.site - i
def Occ.move (p:Occ) (k:ℤ):Occ :=
 ⟨p.atOffset (2 * k),p.pos⟩
def sign (ρ:Labels) (p:Occ) (i:ℤ):Bool :=
 if p.pos then ρ (p.site + i) else !(ρ (p.site - i))
def word (ρ:Labels) (r:ℕ) (p:Occ):Window r :=
 (⟨(p.site % 2).toNat,by omega⟩,fun i => sign ρ p i.val)
variable {ρ σ:Labels} {p q:Occ} {r s n:ℕ} {i k:ℤ}
@[simp] lemma Occ.move_zero (p:Occ):p.move 0= p:=by
 rcases p with ⟨x,b⟩
 cases b <;> simp [move,atOffset]
lemma Occ.move_parity (p:Occ) (k:ℤ):(p.move k).site % 2= p.site % 2:=by
 rcases p with ⟨x,b⟩
 cases b <;> simp [move,atOffset]
lemma sign_move (ρ:Labels) (p:Occ) (k i:ℤ) :
   sign ρ (p.move k) i= sign ρ p (2 * k + i):=by
 rcases p with ⟨x,b⟩
 cases b <;> simp [sign,Occ.move,Occ.atOffset,add_assoc,sub_sub]
private lemma offset_bound (i:Offset r):i.val.natAbs ≤ r:=by
 have h:=Finset.mem_Icc.mp i.property
 omega
lemma word_eq :
   word ρ r p= word σ r q ↔
     p.site % 2= q.site % 2 ∧
     ∀ i:ℤ,i.natAbs ≤ r→ sign ρ p i= sign σ q i:=by
 constructor
 · intro h
   have hp:(p.site % 2).toNat= (q.site % 2).toNat :=
     congrArg (fun w:Window r => w.1.val) h
   refine ⟨by omega,?_⟩
   intro i hi
   let t:Offset r:=⟨i,Finset.mem_Icc.mpr (by omega)⟩
   exact congrArg (fun w:Window r => w.2 t) h
 · rintro ⟨hp,hs⟩
   refine Prod.ext (Fin.ext (congrArg Int.toNat hp)) ?_
   funext i
   exact hs i.val (offset_bound i)
lemma word_shrink (h:word ρ r p= word σ r q) (hs:s ≤ r) :
   word ρ s p= word σ s q:=by
 obtain ⟨hp,hh⟩:=word_eq.mp h
 exact word_eq.mpr ⟨hp,fun i hi => hh i (hi.trans hs)⟩
lemma word_move (h:word ρ r p= word σ r q) (hk:2 * k.natAbs + s ≤ r) :
   word ρ s (p.move k)= word σ s (q.move k):=by
 obtain ⟨hp,hh⟩:=word_eq.mp h
 refine word_eq.mpr ⟨by rw [Occ.move_parity,Occ.move_parity,hp],?_⟩
 intro i hi
 rw [sign_move,sign_move]
 exact hh _ (by omega)
lemma word_same (h:word ρ r p= word ρ r q):Same ρ r p.site q.site:=by
 rcases p with ⟨x,b⟩
 rcases q with ⟨y,c⟩
 cases b <;> cases c
 · obtain ⟨hp,hw⟩:=word_eq.mp h
   refine Or.inl ⟨hp,?_⟩
   intro i hi
   simpa [sign,sub_neg_eq_add] using hw (-i) (by omega)
 · exact Same.symm (Or.inr (reversed_iff_backWord.mpr h.symm))
 · exact Or.inr (reversed_iff_backWord.mpr h)
 · exact Or.inl (straight_iff_frontWord.mpr h)
lemma word_unique_at_site (h:word ρ r p= word ρ r q) (hs:p.site= q.site) :
   p= q:=by
 rcases p with ⟨x,b⟩
 rcases q with ⟨y,c⟩
 change x= y at hs
 subst y
 have h0:=(word_eq.mp h).2 0 (by simp)
 cases b <;> cases c <;> cases hv:ρ x <;> simp [sign,hv] at h0 ⊢
def Spaced (ρ:Labels) (r L:ℕ):Prop :=
 ∀ p q,word ρ r p= word ρ r q→ (p.site - q.site).natAbs ≤ L→ p= q
lemma basic_partition (hρ:QuasiPeriodic ρ) (L:ℕ) :
   ∃ r:ℕ,1 ≤ r∧Finite (Window r)∧Spaced ρ r L:=by
 obtain ⟨r,hr,hs⟩:=hρ.uniform_separation (L + 1)
 refine ⟨r,by omega,by classical exact inferInstance,?_⟩
 intro p q h hd
 have hw:=word_same h
 apply word_unique_at_site h
 rcases lt_trichotomy p.site q.site with hlt | he | hgt
 · exact (hs _ _ hlt (by omega) hw).elim
 · exact he
 · exact (hs _ _ hgt (by omega) hw.symm).elim
end L88.Selectors
end

section
namespace L88.Localized
open Set
open scoped commutatorElement
section
abbrev Line:=ℝ ≃o ℝ
abbrev Site:=ℤ × Bool
def chart (p:Site) (t:ℝ):ℝ :=
 (p.1:ℝ) + if p.2 then t else -t
def shift (k:ℤ) (p:Site):Site :=
 (p.1 + if p.2 then k else -k,p.2)
def J:Set ℝ:=Ioo (1 / 4) (3 / 8)
def I₀:Set ℝ:=Ioo (-2) 2
def translate (k:ℤ) (g:Line):Line where
 toFun t:=g (t + k) - k
 invFun t:=g.symm (t + k) - k
 left_inv t:=by simp
 right_inv t:=by simp
 map_rel_iff':=by
   intro a b
   change g (a + k) - k ≤ g (b + k) - k↔a ≤ b
   simp
lemma chart_shift (p:Site) (k:ℤ) (t:ℝ) :
   chart (shift k p) (t - k)= chart p t:=by
 rcases p with ⟨n,b⟩
 cases b <;> simp [chart,shift]
 ring
lemma shift_cancel (p:Site) (k:ℤ):shift k (shift (-k) p)= p:=by
 rcases p with ⟨n,b⟩
 cases b <;> simp [shift]
def region (C:Set Site) (I:Set ℝ):Set ℝ :=
 {x | ∃ p∈ C,∃ t∈ I,chart p t= x}
def SuppIn (I:Set ℝ) (f:Line):Prop :=
 ∀ x ∉ I,f x= x
def Induces (I:Set ℝ) (p:Site) (f F:Line):Prop :=
 ∀ t∈ I,F (chart p t)= chart p (f t)
structure Placed (C:Set Site) (I:Set ℝ) (f F:Line):Prop where
 supp:SuppIn I f
 inside:∀ p∈ C,Induces I p f F
 outside:SuppIn (region C I) F
variable {I K:Set ℝ} {C D:Set Site} {p:Site} {f g F G:Line} {k:ℤ}
lemma SuppIn.one (I:Set ℝ):SuppIn I 1:=fun _ _ => rfl
lemma SuppIn.maps (h:SuppIn I f) {t:ℝ} (ht:t∈ I):f t∈ I:=by
 by_contra hn
 exact hn ((f.injective (h (f t) hn)).symm ▸ ht)
lemma SuppIn.mul (h:SuppIn I f) (k:SuppIn I g):SuppIn I (f * g):=by
 intro t ht
 change f (g t)= t
 rw [k t ht,h t ht]
lemma SuppIn.inv (h:SuppIn I f):SuppIn I f⁻¹:=by
 intro t ht
 apply f.injective
 exact (f.apply_symm_apply t).trans (h t ht).symm
lemma Induces.mul (hf:Induces I p f F) (hg:Induces I p g G) (sg:SuppIn I g) :
   Induces I p (f * g) (F * G):=by
 intro t ht
 change F (G (chart p t))= chart p (f (g t))
 rw [hg _ ht,hf _ (sg.maps ht)]
lemma Induces.inv (hf:Induces I p f F) (sf:SuppIn I f) :
   Induces I p f⁻¹ F⁻¹:=by
 intro t ht
 apply F.injective
 rw [hf _ (sf.inv.maps ht)]
 change F (F.symm (chart p t))= chart p (f (f.symm t))
 rw [F.apply_symm_apply,f.apply_symm_apply]
lemma Placed.one (C:Set Site) (I:Set ℝ):Placed C I 1 1 :=
 ⟨SuppIn.one _,fun _ _ _ _ => rfl,SuppIn.one _⟩
lemma Placed.mul (h:Placed C I f F) (l:Placed C I g G):Placed C I (f*g) (F*G) :=
 ⟨h.supp.mul l.supp,fun p hp => (h.inside p hp).mul (l.inside p hp) l.supp,
   h.outside.mul l.outside⟩
lemma Placed.inv (h:Placed C I f F):Placed C I f⁻¹ F⁻¹ :=
 ⟨h.supp.inv,fun p hp => (h.inside p hp).inv h.supp,h.outside.inv⟩
lemma Placed.shrink (h:Placed C I f F) (sub:K⊆ I) (sf:SuppIn K f) :
   Placed C K f F:=by
 refine ⟨sf,fun p hp t ht => h.inside p hp t (sub ht),?_⟩
 intro x hx
 by_cases hi:x∈ region C I
 · obtain ⟨p,hp,t,ht,rfl⟩:=hi
   rw [h.inside p hp t ht,sf t (fun h' => hx ⟨p,hp,t,h',rfl⟩)]
 · exact h.outside x hi
lemma Placed.shifted (h:Placed D I (translate k g) G)
   (sub:∀ t∈ K,t - (k:ℝ)∈ I) (sg:SuppIn K g) :
   Placed (shift k ⁻¹' D) K g G:=by
 refine ⟨sg,?_,?_⟩
 · intro p hp t ht
   calc
     G (chart p t)= G (chart (shift k p) (t - k)):=by rw [chart_shift]
     _= chart (shift k p) (translate k g (t - k)) :=
       h.inside _ hp _ (sub _ ht)
     _= chart p (g t):=by
       change chart (shift k p) (g (t - k + k) - k)= _
       rw [sub_add_cancel,chart_shift]
 · intro x hx
   by_cases hi:x∈ region D I
   · obtain ⟨p,hp,t,ht,rfl⟩:=hi
     have hu:t + k ∉ K:=by
       intro hu
       apply hx
       exact ⟨shift (-k) p,show shift k (shift (-k) p)∈ D by rwa [shift_cancel],
         t + k,hu,by simpa using chart_shift p (-k) t⟩
     rw [h.inside p hp _ ht]
     change chart p (g (t + k) - k)= chart p t
     rw [sg _ hu,add_sub_cancel_right]
   · exact h.outside _ hi
def Sepd (C:Set Site) (I:Set ℝ):Prop :=
 ∀ p∈ C,∀ q∈ C,∀ t∈ I,∀ u∈ I,chart p t= chart q u→ p= q
lemma Sepd.mono (h:Sepd C I) (sub:D⊆ C):Sepd D I :=
 fun p hp q hq => h p (sub hp) q (sub hq)
lemma separated_I₀ (dist:∀ p∈ C,∀ q∈ C,p≠q →
   p.1 + 4 ≤ q.1 ∨ q.1 + 4 ≤ p.1):Sepd C I₀:=by
 have bounds (p:Site) (t:ℝ) (ht:t∈ I₀) :
     (p.1:ℝ) - 2 < chart p t∧chart p t < (p.1:ℝ) + 2:=by
   change -2 < t∧t < 2 at ht
   unfold chart
   split <;> constructor <;> linarith [ht.1,ht.2]
 intro p hp q hq t ht u hu e
 by_contra hne
 obtain ⟨pt,tp⟩:=bounds p t ht
 obtain ⟨qu,uq⟩:=bounds q u hu
 rcases dist p hp q hq hne with h | h
 · have:(p.1:ℝ) + 4 ≤ q.1:=by exact_mod_cast h
   linarith
 · have:(q.1:ℝ) + 4 ≤ p.1:=by exact_mod_cast h
   linarith
lemma chart_injective (p:Site):Function.Injective (chart p):=by
 intro x y e
 rcases p with ⟨n,b⟩
 cases b <;> simpa [chart] using e
lemma Placed.enlarge (h:Placed C K f F) (sub:K⊆ I) (sep:Sepd C I) :
   Placed C I f F:=by
 refine ⟨fun x hx => h.supp x (fun h' => hx (sub h')),?_,?_⟩
 · intro p hp t ht
   by_cases hk:t∈ K
   · exact h.inside p hp t hk
   rw [h.supp _ hk]
   apply h.outside
   rintro ⟨q,hq,u,hu,e⟩
   obtain rfl:=sep q hq p hp u (sub hu) t ht e
   exact hk (chart_injective _ e ▸ hu)
 · intro x hx
   apply h.outside
   rintro ⟨p,hp,t,ht,rfl⟩
   exact hx ⟨p,hp,t,sub ht,rfl⟩
end
end L88.Localized
end

section
namespace L88.LocalRules
open Set L88.Localized L88.Recurrence L88.Selectors
section
variable {ρ:Labels} {r n:ℕ} {a:Window r}
variable {Γ H K:Subgroup Line} {C D:Set Site} {I:Set ℝ} {f F G:Line}
def doubled (p:Site):Occ:=⟨2 * p.1,p.2⟩
lemma doubled_injective:Function.Injective doubled:=by
 intro p q h
 have h₁:2 * p.1= 2 * q.1:=congrArg Occ.site h
 exact Prod.ext (by omega) (congrArg Occ.pos h)
lemma doubled_shift (p:Site) (k:ℤ) :
   doubled (shift k p)= (doubled p).move k:=by
 rcases p with ⟨n,b⟩
 cases b <;> simp [doubled,shift,Occ.move,Occ.atOffset] <;> omega
def locations (ρ:Labels) (a:Window r):Set Site :=
 {p | word ρ r (doubled p)= a}
lemma separated_atom (hs:Spaced ρ r 10) (a:Window r) :
   Sepd (locations ρ a) I₀:=by
 apply separated_I₀
 intro p hp q hq hne
 by_contra hn
 apply hne
 apply doubled_injective
 apply hs _ _ (Eq.trans hp (Eq.symm hq))
 change (2 * p.1 - 2 * q.1).natAbs ≤ 10
 omega
def WindowRule (ρ:Labels) (n:ℕ) (C:Set Site):Prop :=
 ∀ p q,word ρ n (doubled p)= word ρ n (doubled q)→ (p∈ C↔q∈ C)
private def cell (p:Site):Set ℝ:=Ioo ((p.1:ℝ) - 2) ((p.1:ℝ) + 2)
private lemma chart_mem (p:Site) {t:ℝ} (ht:t∈ I₀):chart p t∈ cell p:=by
 change -2 < t∧t < 2 at ht
 change (p.1:ℝ) - 2 < chart p t∧chart p t < (p.1:ℝ) + 2
 unfold chart
 split <;> constructor <;> linarith [ht.1,ht.2]
private lemma cell_rep {p:Site} {x:ℝ} (hx:x∈ cell p) :
   ∃ t∈ I₀,chart p t= x:=by
 change (p.1:ℝ) - 2 < x∧x < (p.1:ℝ) + 2 at hx
 unfold chart
 by_cases h:p.2= true
 · refine ⟨x - p.1,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
   rw [if_pos h]
   ring
 · refine ⟨(p.1:ℝ) - x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
   rw [if_neg h]
   ring
private lemma chart_lt (p:Site) (f:Line) {t u:ℝ} (h:chart p t < chart p u) :
   chart p (f t) < chart p (f u):=by
 rcases p with ⟨m,b⟩
 cases b <;> simp only [chart,Bool.false_eq_true,↓reduceIte] at h ⊢
 · have h':=f.strictMono (show u < t by linarith)
   linarith
 · have h':=f.strictMono (show t < u by linarith)
   linarith
private structure Paste (C:Set Site) (f:Line) (u:ℝ→ ℝ):Prop where
 inside:∀ p∈ C,∀ t∈ I₀,u (chart p t)= chart p (f t)
 outside:∀ x ∉ region C I₀,u x= x
private lemma paste_exists (sep:Sepd C I₀) (f:Line) :
   ∃ u:ℝ→ ℝ,Paste C f u:=by
 have point (x:ℝ):∃ y:ℝ,
     (∀ p∈ C,∀ t∈ I₀,chart p t= x→ y= chart p (f t)) ∧
     (x ∉ region C I₀→ y= x):=by
   by_cases hx:x∈ region C I₀
   · obtain ⟨p,hp,t,ht,rfl⟩:=hx
     refine ⟨chart p (f t),?_,fun hn => (hn ⟨p,hp,t,ht,rfl⟩).elim⟩
     intro q hq s hs e
     obtain rfl:=sep q hq p hp s hs t ht e
     obtain rfl:=chart_injective _ e
     rfl
   · exact ⟨x,fun p hp t ht e => (hx ⟨p,hp,t,ht,e⟩).elim,fun _ => rfl⟩
 choose u hu using point
 exact ⟨u,fun p hp t ht => (hu _).1 p hp t ht rfl,fun x => (hu x).2⟩
variable {u v:ℝ→ ℝ}
private lemma Paste.leftInv (hu:Paste C f u) (hv:Paste C f⁻¹ v)
   (sf:SuppIn I₀ f):Function.LeftInverse v u:=by
 intro x
 by_cases hx:x∈ region C I₀
 · obtain ⟨p,hp,t,ht,rfl⟩:=hx
   rw [hu.inside _ hp _ ht,hv.inside _ hp _ (sf.maps ht)]
   exact congrArg (chart p) (f.symm_apply_apply t)
 · rw [hu.outside _ hx,hv.outside _ hx]
private lemma Paste.stays (hu:Paste C f u) (sf:SuppIn I₀ f)
   {p:Site} (hp:p∈ C) {x:ℝ} (hx:x∈ cell p):u x∈ cell p:=by
 obtain ⟨t,ht,rfl⟩:=cell_rep hx
 rw [hu.inside _ hp _ ht]
 exact chart_mem _ (sf.maps ht)
private lemma Paste.strictMono (hu:Paste C f u) (hv:Paste C f⁻¹ v)
   (sf:SuppIn I₀ f):StrictMono u:=by
 intro x y hxy
 by_cases same:∃ p∈ C,x∈ cell p∧y∈ cell p
 · obtain ⟨p,hp,hx,hy⟩:=same
   obtain ⟨t,ht,rfl⟩:=cell_rep hx
   obtain ⟨s,hs,rfl⟩:=cell_rep hy
   rw [hu.inside _ hp _ ht,hu.inside _ hp _ hs]
   exact chart_lt _ _ hxy
 have hxy':u x < y:=by
   by_cases hx:x∈ region C I₀
   · obtain ⟨p,hp,t,ht,rfl⟩:=hx
     have hc:=chart_mem p ht
     have hy:(p.1:ℝ) + 2 ≤ y:=by
       by_contra! h
       exact same ⟨p,hp,hc,lt_trans hc.1 hxy,h⟩
     exact lt_of_lt_of_le (hu.stays sf hp hc).2 hy
   · rwa [hu.outside _ hx]
 by_cases hy:y∈ region C I₀
 · obtain ⟨p,hp,t,ht,rfl⟩:=hy
   have hc:=chart_mem p ht
   have hx:u x ≤ (p.1:ℝ) - 2:=by
     by_contra! h
     have hux:u x∈ cell p:=⟨h,lt_trans hxy' hc.2⟩
     have hx:=hv.stays sf.inv hp hux
     rw [hu.leftInv hv sf x] at hx
     exact same ⟨p,hp,hx,hc⟩
   exact lt_of_le_of_lt hx (hu.stays sf hp hc).1
 · rwa [hu.outside _ hy]
lemma exists_placed (sep:Sepd C I₀) (sf:SuppIn I₀ f) :
   ∃ F:Line,Placed C I₀ f F:=by
 obtain ⟨u,hu⟩:=paste_exists sep f
 obtain ⟨v,hv⟩:=paste_exists sep f⁻¹
 have hi:Paste C (f⁻¹)⁻¹ u:=by simpa using hu
 have onto:Function.Surjective u:=(hv.leftInv hi sf.inv).surjective
 exact ⟨StrictMono.orderIsoOfSurjective u (hu.strictMono hv sf) onto,sf,hu.inside,hu.outside⟩
end
end L88.LocalRules
end

section
namespace L88.Barriers
open Set
section
abbrev Line:=ℝ ≃o ℝ
variable {α ι P:Type*} {F G:α→ Line} {w:List α}
variable {L R H M D:ℝ} {x:ℝ} {S:Set ℝ}
def eval (F:α→ Line) (w:List α):Line:=(w.map F).prod
lemma eval_nil (F:α→ Line) (x:ℝ):eval F [] x= x:=rfl
lemma eval_cons (F:α→ Line) (a:α) (w:List α) (x:ℝ) :
   eval F (a :: w) x= F a (eval F w x):=rfl
def Inside (F:α→ Line) (w:List α) (x:ℝ) (S:Set ℝ):Prop :=
 ∀ p q:List α,p ++ q= w→ eval F q x∈ S
lemma Inside.start (h:Inside F w x S):x∈ S:=by
 simpa only [eval_nil] using h w [] (List.append_nil _)
lemma Inside.tail {a:α} (h:Inside F (a :: w) x S):Inside F w x S:=by
 intro p q hpq
 exact h (a :: p) q (by rw [List.cons_append,hpq])
lemma Inside.finish (h:Inside F w x S):eval F w x∈ S :=
 h [] w (List.nil_append _)
def Matches (F G:α→ Line) (w:List α) (S:Set ℝ):Prop :=
 ∀ a∈ w,∀ y∈ S,F a y= G a y
lemma Inside.transfer (h:Inside F w x S) (e:Matches F G w S) :
   eval F w x= eval G w x:=by
 induction w with
 | nil => rfl
 | cons a t ih =>
   rw [eval_cons,eval_cons,e a (List.mem_cons_self ..) _ h.tail.finish]
   exact congrArg (G a) (ih h.tail (fun b hb => e b (List.mem_cons_of_mem a hb)))
lemma Inside.transfer_suffix (h:Inside F w x S) (e:Matches F G w S)
   (p q:List α) (hpq:p ++ q= w):eval F q x= eval G q x:=by
 subst w
 have hq:Inside F q x S:=by
   intro r s hrs
   exact h (p ++ r) s (by rw [List.append_assoc,hrs])
 exact hq.transfer (fun a ha => e a (List.mem_append.mpr (Or.inr ha)))
def Budget (F:α→ Line) (w:List α) (L:ℝ):Prop :=
 ∀ (x:ℝ) (p q:List α),p ++ q= w→ |eval F q x - x| ≤ L
lemma eval_displacement (h:∀ a∈ w,∀ y,|F a y - y| ≤ R) (x:ℝ) :
   |eval F w x - x| ≤ w.length * R:=by
 induction w with
 | nil => simp [eval_nil]
 | cons a t ih =>
   rw [eval_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
   calc
     _ ≤ |F a (eval F t x) - eval F t x| + |eval F t x - x|:=abs_sub_le _ _ _
     _ ≤ R + t.length * R:=add_le_add (h a (List.mem_cons_self ..) _)
       (ih fun b hb => h b (List.mem_cons_of_mem a hb))
     _= _:=by ring
lemma budget_of_letters (hR:0 ≤ R) (h:∀ a∈ w,∀ y,|F a y - y| ≤ R)
   (hL:w.length * R ≤ L):Budget F w L:=by
 intro x p q hpq
 subst w
 apply (eval_displacement (w:=q) (fun a ha => h a (List.mem_append.mpr (Or.inr ha))) x).trans
 apply le_trans _ hL
 rw [List.length_append,Nat.cast_add]
 exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hR
def Witnesses (F:α→ Line) (w:List α) (H:ℝ):Prop :=
 ∀ a:ℝ,∃ x y,Inside F w x (Icc a (a + H))∧Inside F w y (Icc a (a + H)) ∧
   eval F w x < x∧y < eval F w y
lemma witnesses_of_recurring_moves (h:Budget F w L)
   (hR:∀ a:ℝ,∃ x∈ Icc a (a + R),∃ y∈ Icc a (a + R),
     eval F w x < x∧y < eval F w y)
   (hH:R + 2 * L ≤ H):Witnesses F w H:=by
 intro a
 obtain ⟨x,hx,y,hy,h₁,h₂⟩:=hR (a + L)
 have margin:∀ z∈ Icc (a + L) (a + L + R),Inside F w z (Icc a (a + H)):=by
   intro z hz p q hpq
   obtain ⟨hl,hu⟩:=abs_le.mp (h z p q hpq)
   exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
 exact ⟨x,y,margin x hx,margin y hy,h₁,h₂⟩
lemma Witnesses.fixed (h:Witnesses F w H) (a:ℝ)
   (e:Matches F G w (Icc a (a + H))) :
   ∃ z∈ Icc a (a + H),eval G w z= z:=by
 obtain ⟨x,y,hx,hy,h₁,h₂⟩:=h a
 rw [hx.transfer e] at h₁
 rw [hy.transfer e] at h₂
 exact isPreconnected_Icc.intermediate_value₂ hx.start hy.start
   (eval G w).continuous.continuousOn continuousOn_id h₁.le h₂.le
structure Tile where
 lo:ℝ
 hi:ℝ
 ordered:lo ≤ hi
def Tile.carrier (t:Tile):Set ℝ:=Icc t.lo t.hi
def signed (σ:α→ Bool) (F:α→ Line) (a:α):Line :=
 if σ a then (F a)⁻¹ else F a
lemma inv_displacement {f:Line} (h:∀ z,|f z - z| ≤ R) (y:ℝ) :
   |f⁻¹ y - y| ≤ R:=by
 have h':=h (f.symm y)
 rw [f.apply_symm_apply,abs_sub_comm] at h'
 exact h'
lemma maps_tile {f:Line} {t:Tile} (hl:f t.lo= t.lo) (hr:f t.hi= t.hi) :
   MapsTo f t.carrier t.carrier:=by
 intro y hy
 have h₁:=f.monotone hy.1
 have h₂:=f.monotone hy.2
 rw [hl] at h₁
 rw [hr] at h₂
 exact ⟨h₁,h₂⟩
def Copy (F:α→ Line) (w:List α) (x:ℝ) (φ:ℝ→ ℝ):Prop :=
 ∀ (p:List α) (a:α) (q:List α),p ++ (a :: q)= w →
   F a (φ (eval F q x))= φ (F a (eval F q x))
lemma Copy.endpoint {φ:ℝ→ ℝ} (h:Copy F w x φ) :
   eval F w (φ x)= φ (eval F w x):=by
 induction w with
 | nil => rfl
 | cons a t ih =>
   have tail:Copy F t x φ :=
     fun p b q hpq => h (a :: p) b q (by rw [List.cons_append,hpq])
   rw [eval_cons,eval_cons,ih tail]
   exact h [] a t (List.nil_append _)
lemma witnesses_of_copies (h:Budget F w L) (hm:eval F w x≠x)
   (copies:∀ a:ℝ,∃ t c:ℝ,x + t∈ Icc a (a + R)∧c - x∈ Icc a (a + R) ∧
     Copy F w x (fun y => y + t)∧Copy F w x (fun y => c - y))
   (hH:R + 2 * L ≤ H):Witnesses F w H:=by
 apply witnesses_of_recurring_moves h _ hH
 intro a
 obtain ⟨t,c,ht,hc,et,ec⟩:=copies a
 have ht':eval F w (x + t)= eval F w x + t:=et.endpoint
 have hc':eval F w (c - x)= c - eval F w x:=ec.endpoint
 rcases lt_or_gt_of_ne hm with hl | hr
 · exact ⟨x + t,ht,c - x,hc,by linarith,by linarith⟩
 · exact ⟨c - x,hc,x + t,ht,by linarith,by linarith⟩
lemma fragment {f:Line} {t:Tile} (hl:f t.lo= t.lo) (hr:f t.hi= t.hi) :
   ∃ g:Line,(∀ y∈ t.carrier,g y= f y)∧(∀ y ∉ t.carrier,g y= y):=by
 classical
 let g:ℝ→ ℝ:=fun y => if y∈ t.carrier then f y else y
 have inside:∀ y∈ t.carrier,g y= f y:=fun y hy => if_pos hy
 have outside:∀ y ∉ t.carrier,g y= y:=fun y hy => if_neg hy
 have maps:=maps_tile hl hr
 have mono:StrictMono g:=by
   intro y z hyz
   by_cases hy:y∈ t.carrier
   · rw [inside y hy]
     by_cases hz:z∈ t.carrier
     · rw [inside z hz]
       exact f.strictMono hyz
     · rw [outside z hz]
       have hz':t.hi < z:=lt_of_not_ge (fun h => hz ⟨hy.1.trans hyz.le,h⟩)
       exact (maps hy).2.trans_lt hz'
   · rw [outside y hy]
     by_cases hz:z∈ t.carrier
     · rw [inside z hz]
       have hy':y < t.lo:=lt_of_not_ge (fun h => hy ⟨h,hyz.le.trans hz.2⟩)
       exact hy'.trans_le (maps hz).1
     · rwa [outside z hz]
 have onto:Function.Surjective g:=by
   intro y
   by_cases hy:y∈ t.carrier
   · have h₁:f.symm t.lo= t.lo:=by
       exact (congrArg f.symm hl.symm).trans (f.symm_apply_apply _)
     have h₂:f.symm t.hi= t.hi:=by
       exact (congrArg f.symm hr.symm).trans (f.symm_apply_apply _)
     exact ⟨f.symm y,(inside _ (maps_tile h₁ h₂ hy)).trans (f.apply_symm_apply y)⟩
   · exact ⟨y,outside y hy⟩
 exact ⟨StrictMono.orderIsoOfSurjective g mono onto,inside,outside⟩
lemma splice {f g:Line} {c:ℝ} (he:f c= g c) :
   ∃ h:Line,(∀ y,y ≤ c→ h y= f y)∧(∀ y,c ≤ y→ h y= g y):=by
 let h:ℝ→ ℝ:=fun y => if y ≤ c then f y else g y
 have left:∀ y,y ≤ c→ h y= f y:=fun y hy => if_pos hy
 have right:∀ y,c ≤ y→ h y= g y:=by
   intro y hy
   rcases hy.eq_or_lt with e | e
   · subst y
     exact (left c le_rfl).trans he
   · exact if_neg e.not_ge
 have mono:StrictMono h:=by
   intro y z hyz
   rcases le_or_gt z c with hz | hz
   · rw [left y (hyz.le.trans hz),left z hz]
     exact f.strictMono hyz
   rcases le_or_gt c y with hy | hy
   · rw [right y hy,right z (hy.trans hyz.le)]
     exact g.strictMono hyz
   rw [left y hy.le,right z hz.le]
   exact (f.strictMono hy).trans (he.trans_lt (g.strictMono hz))
 have onto:Function.Surjective h:=by
   intro y
   rcases le_total y (f c) with hy | hy
   · obtain ⟨z,rfl⟩:=f.surjective y
     exact ⟨z,left z (f.le_iff_le.mp hy)⟩
   · rw [he] at hy
     obtain ⟨z,rfl⟩:=g.surjective y
     exact ⟨z,right z (g.le_iff_le.mp hy)⟩
 exact ⟨StrictMono.orderIsoOfSurjective h mono onto,left,right⟩
lemma two_points {a b p q:ℝ} (hab:a < b) (hpq:p < q) :
   ∃ f:Line,f a= p∧f b= q:=by
 let m:=(q - p) / (b - a)
 have hm:0 < m:=div_pos (sub_pos.mpr hpq) (sub_pos.mpr hab)
 let f (x:ℝ):=m * (x - a) + p
 have mono:StrictMono f:=by
   intro x y hxy
   exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) hm) p
 have onto:Function.Surjective f:=by
   intro y
   refine ⟨(y - p) / m + a,?_⟩
   dsimp [f]
   rw [add_sub_cancel_right,mul_div_cancel₀ _ hm.ne',sub_add_cancel]
 refine ⟨StrictMono.orderIsoOfSurjective f mono onto,?_,?_⟩
 · change f a= p
   simp [f]
 · change (q - p) / (b - a) * (b - a) + p= q
   rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne',sub_add_cancel]
end
end L88.Barriers
end

section
namespace L88.Baseline
open L88.Recurrence L88.Barriers
open L88.LocalRules
open L88.Localized (Site chart I₀ region Placed)
open L88.Selectors (word word_eq)
section
variable {ρ:Labels} {f g:Line} {M:ℝ} {r s:ℕ}
def RuleAt (ρ:Labels) (f:Line) (M:ℝ) (r:ℕ):Prop :=
 ∀ (a b:ℤ) (x:ℝ),|x - (a:ℝ) / 2| ≤ M →
   (Straight ρ r a b →
     f (x + ((b:ℝ) - a) / 2)= f x + ((b:ℝ) - a) / 2) ∧
   (Reversed ρ r a b →
     f (((b:ℝ) + a) / 2 - x)= ((b:ℝ) + a) / 2 - f x)
structure Rule (ρ:Labels) (f:Line):Prop where
 bounded:∃ D:ℝ,0 ≤ D∧∀ x,|f x - x| ≤ D
 windows:∀ M:ℝ,∃ r:ℕ,RuleAt ρ f M r
lemma RuleAt.enlarge (h:RuleAt ρ f M r) (hs:r ≤ s):RuleAt ρ f M s:=by
 intro a b x hx
 obtain ⟨ht,hc⟩:=h a b x hx
 exact ⟨fun e => ht ⟨e.1,fun i hi => e.2 i (hi.trans hs)⟩,
   fun e => hc ⟨e.1,fun i hi => e.2 i (hi.trans hs)⟩⟩
lemma Rule.one (ρ:Labels):Rule ρ 1:=by
 refine ⟨⟨0,le_rfl,fun x => ?_⟩,fun M => ⟨0,?_⟩⟩
 · change |x - x| ≤ (0:ℝ)
   simp
 · exact fun _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩
lemma Rule.mul (hf:Rule ρ f) (hg:Rule ρ g):Rule ρ (f * g):=by
 obtain ⟨D,hD,hd⟩:=hf.bounded
 obtain ⟨E,hE,he⟩:=hg.bounded
 refine ⟨⟨D + E,add_nonneg hD hE,fun x => ?_⟩,?_⟩
 · exact (abs_sub_le (f (g x)) (g x) x).trans (add_le_add (hd _) (he _))
 intro M
 obtain ⟨r,hr⟩:=hf.windows (E + M)
 obtain ⟨s,hs⟩:=hg.windows M
 refine ⟨max r s,?_⟩
 intro a b x hx
 have hy:=(abs_sub_le (g x) x ((a:ℝ) / 2)).trans (add_le_add (he x) hx)
 obtain ⟨tf,cf⟩:=hr.enlarge (le_max_left r s) a b (g x) hy
 obtain ⟨tg,cg⟩:=hs.enlarge (le_max_right r s) a b x hx
 constructor
 · intro e
   change f (g _)= f (g x) + _
   rw [tg e,tf e]
 · intro e
   change f (g _)= _ - f (g x)
   rw [cg e,cf e]
lemma Rule.inv (hf:Rule ρ f):Rule ρ f⁻¹:=by
 obtain ⟨D,hD,hd⟩:=hf.bounded
 have hi:=inv_displacement hd
 refine ⟨⟨D,hD,hi⟩,?_⟩
 intro M
 obtain ⟨r,hr⟩:=hf.windows (D + M)
 refine ⟨r,?_⟩
 intro a b x hx
 have hy:=(abs_sub_le (f⁻¹ x) x ((a:ℝ) / 2)).trans (add_le_add (hi x) hx)
 obtain ⟨ht,hc⟩:=hr a b (f⁻¹ x) hy
 have cancel (z:ℝ):f (f⁻¹ z)= z:=f.apply_symm_apply z
 constructor
 · intro e
   apply f.injective
   rw [cancel,ht e,cancel]
 · intro e
   apply f.injective
   rw [cancel,hc e,cancel]
variable {α:Type*} {F:α→ Line} {w:List α} {x:ℝ}
lemma Rule.signed (hF:∀ i,Rule ρ (F i)) (σ:α→ Bool) (i:α) :
   Rule ρ (signed σ F i):=by
 unfold Barriers.signed
 split
 · exact (hF i).inv
 · exact hF i
lemma Rule.eval (hF:∀ i,Rule ρ (F i)) (w:List α):Rule ρ (eval F w):=by
 induction w with
 | nil => exact Rule.one ρ
 | cons a t ih => exact (hF a).mul ih
lemma word_budget (hF:∀ i,Rule ρ (F i)) (w:List α) :
   ∃ L:ℝ,0 ≤ L∧Budget F w L:=by
 have bounds (u:List α):∃ D:ℝ,0 ≤ D∧∀ i∈ u,∀ z,|F i z - z| ≤ D:=by
   induction u with
   | nil => exact ⟨0,le_rfl,by simp⟩
   | cons a t ih =>
     obtain ⟨D,hD,hd⟩:=(hF a).bounded
     obtain ⟨E,_,he⟩:=ih
     refine ⟨max D E,hD.trans (le_max_left _ _),?_⟩
     intro i hi z
     rcases List.mem_cons.mp hi with rfl | hi
     · exact (hd z).trans (le_max_left _ _)
     · exact (he i hi z).trans (le_max_right _ _)
 obtain ⟨D,hD,hd⟩:=bounds w
 exact ⟨w.length * D,mul_nonneg (Nat.cast_nonneg _) hD,budget_of_letters hD hd le_rfl⟩
lemma word_windows (hF:∀ i,Rule ρ (F i)) (w:List α) (M:ℝ) :
   ∃ r:ℕ,∀ i∈ w,RuleAt ρ (F i) M r:=by
 induction w with
 | nil => exact ⟨0,by simp⟩
 | cons a t ih =>
   obtain ⟨r,hr⟩:=(hF a).windows M
   obtain ⟨s,hs⟩:=ih
   refine ⟨max r s,?_⟩
   intro i hi
   rcases List.mem_cons.mp hi with rfl | hi
   · exact hr.enlarge (le_max_left _ _)
   · exact (hs i hi).enlarge (le_max_right _ _)
lemma trajectory_copies (hρ:QuasiPeriodic ρ) (hF:∀ i,Rule ρ (F i))
   {L:ℝ} (hL:Budget F w L) (x:ℝ) :
   ∃ R:ℝ,0 ≤ R∧∀ a:ℝ,∃ t c:ℝ,
     x + t∈ Set.Icc a (a + R)∧c - x∈ Set.Icc a (a + R) ∧
     Copy F w x (fun y => y + t)∧Copy F w x (fun y => c - y):=by
 obtain ⟨r,hr⟩:=word_windows hF w (L + |x|)
 have step (p:List α) (i:α) (q:List α) (e:p ++ (i :: q)= w) (j:ℤ) :=
   hr i (by rw [← e]; simp) 0 j (eval F q x) (by
     have h:=hL x (p ++ [i]) q (by simpa using e)
     simpa using (abs_sub_le (eval F q x) x 0).trans
       (add_le_add h (le_refl |x - 0|)))
 apply hρ.real_copies r x (fun t => Copy F w x (fun y => y + t))
   (fun c => Copy F w x (fun y => c - y))
 · intro j hj p i q e
   simpa using (step p i q e j).1 hj
 · intro j hj p i q e
   simpa using (step p i q e j).2 hj
lemma witnesses (hρ:QuasiPeriodic ρ) (hF:∀ i,Rule ρ (F i))
   (hm:eval F w x≠x) :
   ∃ H:ℝ,0 < H∧Witnesses F w H:=by
 obtain ⟨L,hL,budget⟩:=word_budget hF w
 obtain ⟨R,hR,copies⟩:=trajectory_copies hρ hF budget x
 exact ⟨R + 2 * L + 1,by linarith,witnesses_of_copies budget hm copies (by linarith)⟩
variable {C:Set Site} {a b:ℤ} {N:ℕ}
private lemma reverse_swap (h:Reversed ρ r a b):Reversed ρ r b a:=by
 refine ⟨h.1.symm,?_⟩
 intro i hi
 have e:=h.2 (-i) (by omega)
 rw [show a + -i= a - i by omega,show b - -i= b + i by omega] at e
 rw [e,Bool.not_not]
private lemma straight_words (h:Straight ρ r a b) (d:Bool) :
   word ρ r ⟨a,d⟩= word ρ r ⟨b,d⟩:=by
 cases d
 · refine word_eq.mpr ⟨h.1,?_⟩
   intro i hi
   simpa [Selectors.sign,sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))
 · exact straight_iff_frontWord.mp h
private lemma reverse_words (h:Reversed ρ r a b) (d:Bool) :
   word ρ r ⟨a,d⟩= word ρ r ⟨b,!d⟩:=by
 cases d
 · exact (reversed_iff_backWord.mp (reverse_swap h)).symm
 · exact reversed_iff_backWord.mp h
private def Carries (C:Set Site) (φ:ℝ→ ℝ) (x:ℝ):Prop :=
 ∀ p∈ C,∀ t∈ I₀,chart p t= x →
   ∃ q∈ C,∀ u:ℝ,chart q u= φ (chart p u)
private lemma placed_transport (h:Placed C I₀ f g) {φ ψ:ℝ→ ℝ}
   (hx:Carries C φ x) (hy:Carries C ψ (φ x)) (hc:ψ (φ x)= x) :
   g (φ x)= φ (g x):=by
 by_cases hs:x∈ region C I₀
 · obtain ⟨p,hp,t,ht,rfl⟩:=hs
   obtain ⟨q,hq,e⟩:=hx p hp t ht rfl
   rw [h.inside p hp t ht,← e t,h.inside q hq t ht,e]
 · rw [h.outside x hs]
   apply h.outside
   rintro ⟨p,hp,t,ht,he⟩
   obtain ⟨q,hq,e⟩:=hy p hp t ht he
   exact hs ⟨q,hq,t,ht,(e t).trans ((congrArg ψ he).trans hc)⟩
private lemma close_center (hN:2 * M + 4 ≤ (N:ℝ))
   (hx:|x - (a:ℝ) / 2| ≤ M) {p:Site} {t:ℝ}
   (ht:t∈ I₀) (e:chart p t= x):(2 * p.1 - a).natAbs ≤ N:=by
 change -2 < t∧t < 2 at ht
 obtain ⟨h₁,h₂⟩:=abs_le.mp hx
 have hp:(p.1:ℝ) - 2 < x∧x < (p.1:ℝ) + 2:=by
   unfold chart at e
   split at e <;> constructor <;> linarith [ht.1,ht.2]
 have lo:-(N:ℤ) ≤ 2 * p.1 - a:=by
   exact_mod_cast (show -(N:ℝ) ≤ 2 * (p.1:ℝ) - a by linarith [hp.2])
 have hi:2 * p.1 - a ≤ (N:ℤ):=by
   exact_mod_cast (show 2 * (p.1:ℝ) - a ≤ (N:ℝ) by linarith [hp.1])
 omega
private lemma carries_straight (hw:WindowRule ρ r C) (hN:2 * M + 4 ≤ (N:ℝ))
   (hx:|x - (a:ℝ) / 2| ≤ M) (e:Straight ρ (r + N) a b) :
   Carries C (fun z => z + ((b:ℝ) - a) / 2) x:=by
 intro p hp t ht he
 have hnear:=close_center hN hx ht he
 have parity:=e.1
 let k:=(b - a) / 2
 have hk:2 * k= b - a:=by dsimp [k]; omega
 have hkr:2 * (k:ℝ)= (b:ℝ) - a:=by exact_mod_cast hk
 have st:Straight ρ r (2 * p.1) (2 * (p.1 + k)):=by
   refine ⟨by omega,?_⟩
   intro i hi
   have eq:=e.2 (2 * p.1 - a + i) (by omega)
   rw [show a + (2 * p.1 - a + i)= 2 * p.1 + i by omega,
       show b + (2 * p.1 - a + i)= 2 * (p.1 + k) + i by omega] at eq
   exact eq
 refine ⟨(p.1 + k,p.2),(hw p (p.1 + k,p.2) (straight_words st p.2)).mp hp,?_⟩
 intro u
 simp only [chart,Int.cast_add]
 linarith
private lemma carries_reverse (hw:WindowRule ρ r C) (hN:2 * M + 4 ≤ (N:ℝ))
   (hx:|x - (a:ℝ) / 2| ≤ M) (e:Reversed ρ (r + N) a b) :
   Carries C (fun z => ((b:ℝ) + a) / 2 - z) x:=by
 intro p hp t ht he
 have hnear:=close_center hN hx ht he
 have parity:=e.1
 let k:=(b + a) / 2
 have hk:2 * k= b + a:=by dsimp [k]; omega
 have hkr:2 * (k:ℝ)= (b:ℝ) + a:=by exact_mod_cast hk
 have rev:Reversed ρ r (2 * p.1) (2 * (k - p.1)):=by
   refine ⟨by omega,?_⟩
   intro i hi
   have eq:=e.2 (2 * p.1 - a + i) (by omega)
   rw [show a + (2 * p.1 - a + i)= 2 * p.1 + i by omega,
       show b - (2 * p.1 - a + i)= 2 * (k - p.1) - i by omega] at eq
   exact eq
 refine ⟨(k - p.1,!p.2),(hw p (k - p.1,!p.2) (reverse_words rev p.2)).mp hp,?_⟩
 intro u
 cases hd:p.2 <;> simp [chart,hd] <;> linarith
lemma placed_ruleAt (hw:WindowRule ρ r C) (h:Placed C I₀ f g)
   (hN:2 * M + 4 ≤ (N:ℝ)):RuleAt ρ g M (r + N):=by
 intro a b x hx
 obtain ⟨h₁,h₂⟩:=abs_le.mp hx
 constructor
 · intro e
   have es:Straight ρ (r + N) b a:=⟨e.1.symm,fun i hi => (e.2 i hi).symm⟩
   have hy:|x + ((b:ℝ) - a) / 2 - (b:ℝ) / 2| ≤ M :=
     abs_le.mpr ⟨by linarith,by linarith⟩
   exact placed_transport h (carries_straight hw hN hx e)
     (carries_straight hw hN hy es) (by ring)
 · intro e
   have hy:|((b:ℝ) + a) / 2 - x - (b:ℝ) / 2| ≤ M :=
     abs_le.mpr ⟨by linarith,by linarith⟩
   exact placed_transport h (carries_reverse hw hN hx e)
     (carries_reverse hw hN hy (reverse_swap e)) (by ring)
lemma placed_bound (h:Placed C I₀ f g) (x:ℝ):|g x - x| ≤ 4:=by
 by_cases hs:x∈ region C I₀
 · obtain ⟨p,hp,t,ht,rfl⟩:=hs
   have hu:=h.supp.maps ht
   change -2 < t∧t < 2 at ht
   change -2 < f t∧f t < 2 at hu
   rw [h.inside p hp t ht]
   unfold chart
   split <;> apply abs_le.mpr <;> constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
 · rw [h.outside x hs]
   norm_num
lemma placed_rule (hw:WindowRule ρ r C) (h:Placed C I₀ f g):Rule ρ g:=by
 refine ⟨⟨4,by norm_num,placed_bound h⟩,?_⟩
 intro M
 obtain ⟨N,hN⟩:=exists_nat_gt (2 * M + 4)
 exact ⟨r + N,placed_ruleAt hw h hN.le⟩
end
end L88.Baseline
end

section
namespace L88.Charts
section
abbrev Line:=ℝ ≃o ℝ
def dyad:Subring ℝ:=Subring.closure (Set.range fun n:ℤ => (2:ℝ) ^ n)
lemma two_pow (n:ℤ):(2:ℝ) ^ n∈ dyad:=Subring.subset_closure ⟨n,rfl⟩
lemma small_dyadic {ε:ℝ} (he:0 < ε):∃ δ∈ dyad,0 < δ∧δ < ε:=by
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one he (show (2:ℝ)⁻¹ < 1 by norm_num)
 refine ⟨(2:ℝ)⁻¹ ^ n,?_,by positivity,hn⟩
 rw [inv_pow,← zpow_natCast,← zpow_neg]
 exact two_pow _
end
end L88.Charts
namespace L88.DyadicPL
open L88.Charts Set
structure Chart (j:Line) (a b c d:ℝ):Prop where
 left:j a= c
 right:j b= d
variable {a b c d:ℝ} {j:Line}
lemma Chart.symm (h:Chart j a b c d):Chart j.symm c d a b:=by
 rw [← h.left,← h.right]
 exact ⟨j.symm_apply_apply _,j.symm_apply_apply _⟩
lemma Chart.maps (h:Chart j a b c d):MapsTo j (Icc a b) (Icc c d):=by
 intro x hx
 rw [← h.left,← h.right]
 exact ⟨j.monotone hx.1,j.monotone hx.2⟩
end L88.DyadicPL
end

section
namespace K88
def Question:Prop :=
 ∃ (G:Type) (_:Group G) (_:LinearOrder G),
   Nontrivial G∧Group.FG G∧(∀ a b c:G,b ≤ c→ a * b ≤ a * c) ∧
   ∀ x y:G,x≠1→ y≠1→ ∃ t:G,t * x * t⁻¹= y
end K88
end

section
open Filter
namespace K88
abbrev Word (d:ℕ):=List (Fin d × Bool)
abbrev Line:=ℝ ≃o ℝ
variable {H:Type} [Group H] {d:ℕ}
def eval (s:Fin d→ H) (w:Word d):H:=FreeGroup.lift s (FreeGroup.mk w)
structure Scheme (H:Type) [Group H] (d:ℕ) where
 stages:Set (Set (Fin d→ H))
 start:stages.Nonempty
 inhabited:∀ U∈ stages,U.Nonempty
 mark:Fin d
 marked:∀ U∈ stages,∀ s∈ U,s mark≠1
 refine:∀ U∈ stages,∀ g:Word d,∀ s∈ U,eval s g≠1 →
   ∃ V∈ stages,V⊆ U∧∃ w:Word d,
     ∀ t∈ V,eval t g= eval t w * t mark * (eval t w)⁻¹
lemma diagonal (S:Scheme H d) :
   ∃ s:ℕ→ Fin d→ H,(∀ n,s n S.mark≠1) ∧
     ∀ g:Word d,(∀ᶠ n in atTop,eval (s n) g= 1) ∨
       ∃ w:Word d,∀ᶠ n in atTop,
         eval (s n) g= eval (s n) w * s n S.mark * (eval (s n) w)⁻¹:=by
 classical
 obtain ⟨f,hf⟩:=exists_surjective_nat (Word d)
 let St:=↥S.stages
 have step (U:St) (n:ℕ) :
     ∃ V:St,V.val⊆ U.val∧((∀ t∈ V.val,eval t (f n)= 1) ∨
       ∃ w:Word d,∀ t∈ V.val,eval t (f n)= eval t w * t S.mark * (eval t w)⁻¹):=by
   by_cases h:∀ t∈ U.val,eval t (f n)= 1
   · exact ⟨U,Set.Subset.rfl,Or.inl h⟩
   push Not at h
   obtain ⟨s,hs,hn⟩:=h
   obtain ⟨V,hV,hVU,hw⟩:=S.refine U.val U.property (f n) s hs hn
   exact ⟨⟨V,hV⟩,hVU,Or.inr hw⟩
 choose nextS hnext using step
 obtain ⟨U,hU⟩:=S.start
 let seq:ℕ→ St:=Nat.rec ⟨U,hU⟩ fun n A => nextS A n
 have nested:Antitone (fun n => (seq n).val) :=
   antitone_nat_of_succ_le fun n => (hnext (seq n) n).1
 choose s hs using fun n => S.inhabited (seq n).val (seq n).property
 refine ⟨s,fun n => S.marked _ (seq n).property _ (hs n),?_⟩
 intro g
 obtain ⟨n,rfl⟩:=hf g
 rcases (hnext (seq n) n).2 with he | ⟨w,he⟩
 · exact Or.inl ((eventually_ge_atTop (n+1)).mono fun m hm => he (s m) (nested hm (hs m)))
 · exact Or.inr ⟨w,(eventually_ge_atTop (n+1)).mono fun m hm => he (s m) (nested hm (hs m))⟩
noncomputable abbrev Ultra (H:Type):=Germ (Filter.hyperfilter ℕ:Filter ℕ) H
lemma left_ultra [LinearOrder H] (left:∀ a b c:H,b ≤ c→ a*b ≤ a*c) :
   ∀ a b c:Ultra H,b ≤ c→ a*b ≤ a*c:=by
 intro a b c
 refine Germ.inductionOn₃ a b c ?_
 intro x y z h
 exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun n hn => left (x n) (y n) (z n) hn)
noncomputable def marks (s:ℕ→ Fin d→ H) (i:Fin d):Ultra H :=
 Germ.ofFun (fun n => s n i)
lemma eval_marks (s:ℕ→ Fin d→ H) (w:Word d) :
   eval (marks s) w= (Germ.ofFun (fun n => eval (s n) w):Ultra H):=by
 induction w with
 | nil => simp [eval]; rfl
 | cons a w ih =>
   rcases a with ⟨i,_ | _⟩ <;>
     simp only [eval,FreeGroup.lift_mk,List.map_cons,List.prod_cons,Bool.cond_false,Bool.cond_true] at ih ⊢ <;>
     rw [ih] <;> rfl
lemma from_scheme [LinearOrder H] (left:∀ a b c:H,b ≤ c→ a*b ≤ a*c)
   (S:Scheme H d):Question:=by
 obtain ⟨s,hi,htail⟩:=diagonal S
 let φ:FreeGroup (Fin d) →* Ultra H:=FreeGroup.lift (marks s)
 let P (g:Word d):=φ.rangeRestrict (FreeGroup.mk g)
 have hP (g:Word d):(P g:Ultra H)= eval (marks s) g:=rfl
 have onto:Function.Surjective P:=by
   intro x
   obtain ⟨w,rfl⟩:=φ.rangeRestrict_surjective x
   exact ⟨w.toWord,by simp only [P,FreeGroup.mk_toWord]⟩
 let r:=φ.rangeRestrict (FreeGroup.of S.mark)
 have hr:(r:Ultra H)= marks s S.mark:=FreeGroup.lift_apply_of
 refine ⟨φ.range,inferInstance,inferInstance,?_,
   Group.fg_of_surjective φ.rangeRestrict_surjective,?_,?_⟩
 · refine ⟨r,1,?_⟩
   intro h
   have e:marks s S.mark= (1:Ultra H):=hr.symm.trans (congrArg Subtype.val h)
   have ev:∀ᶠ n in (Filter.hyperfilter ℕ:Filter ℕ),s n S.mark= (1:H) :=
     Germ.coe_eq.mp e
   obtain ⟨n,hn⟩:=ev.exists
   exact hi n hn
 · intro a b c h
   exact left_ultra left a b c h
 · have all (x:φ.range) (hx:x≠1):∃ t:φ.range,x= t * r * t⁻¹:=by
     obtain ⟨g,rfl⟩:=onto x
     rcases htail g with he | ⟨w,he⟩
     · exfalso
       apply hx
       apply Subtype.ext
       rw [hP,eval_marks]
       exact Germ.coe_eq.mpr (he.filter_mono Nat.hyperfilter_le_atTop)
     · refine ⟨P w,?_⟩
       apply Subtype.ext
       rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,hr,hP,hP,
         eval_marks,eval_marks]
       exact Germ.coe_eq.mpr (he.filter_mono Nat.hyperfilter_le_atTop)
   intro x y hx hy
   obtain ⟨a,rfl⟩:=all x hx
   obtain ⟨b,rfl⟩:=all y hy
   exact ⟨b * a⁻¹,by group⟩
lemma line_order :
   ∃ _:LinearOrder Line,∀ a b c:Line,b ≤ c→ a * b ≤ a * c:=by
 obtain ⟨e,he⟩:=exists_surjective_nat ℚ
 let read (f:Line):Lex (ℕ→ ℝ):=toLex (fun n => f (e n:ℝ))
 have inj:Function.Injective read:=by
   intro f g h
   have hfg:(f:ℝ→ ℝ)= g:=by
     apply Continuous.ext_on (Rat.denseRange_cast (𝕜:=ℝ)) f.continuous g.continuous
     rintro _ ⟨q,rfl⟩
     obtain ⟨n,rfl⟩:=he q
     exact congrFun (congrArg ofLex h) n
   exact DFunLike.ext _ _ (congrFun hfg)
 let:=LinearOrder.lift' read inj
 refine ⟨inferInstance,?_⟩
 intro a b c h
 change read b ≤ read c at h
 change read (a * b) ≤ read (a * c)
 rcases h.eq_or_lt with h | h
 · rw [inj h]
 · obtain ⟨i,hi,hg⟩:=h
   exact le_of_lt ⟨i,fun j hj => congrArg (⇑a) (hi j hj),a.strictMono hg⟩
lemma answer_of_scheme (S:Scheme Line d):Question:=by
 obtain ⟨ord,left⟩:=line_order
 exact @from_scheme Line _ d ord left S
end K88
end

section
namespace K88.Correction
open Set
section
variable {I X:Type} [LinearOrder X]
structure Family (I X:Type) [LinearOrder X] where
 chart:I→ X→ ℝ
 inj:∀ i,Function.Injective (chart i)
 disj:Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j)))
 open_box:∀ i,IsOpen (range (chart i))
namespace Family
variable (F:Family I X)
def active:=⋃ i,range (F.chart i)
lemma mem (i:I) (x:X):F.chart i x∈ F.active :=
 mem_iUnion.mpr ⟨i,x,rfl⟩
lemma unique {i j:I} {x y:X} (e:F.chart i x= F.chart j y):i= j∧x= y:=by
 have hi:i= j:=by
   by_contra ne
   exact Set.disjoint_left.mp (F.disj ne) ⟨x,rfl⟩ ⟨y,e.symm⟩
 subst j
 exact ⟨rfl,F.inj i e⟩
def Follows (g:Line) (σ:Equiv.Perm I) (u:I→ X ≃o X):Prop :=
 ∀ i x,g (F.chart i x)= F.chart (σ i) (u i x)
lemma image_iff {g:Line} {σ:Equiv.Perm I} {u:I→ X ≃o X}
   (h:F.Follows g σ u) (y:ℝ):g y∈ F.active↔y∈ F.active:=by
 constructor
 · intro hy
   obtain ⟨i,hi⟩:=mem_iUnion.mp hy
   obtain ⟨x,hx⟩:=hi
   obtain ⟨j,rfl⟩:=σ.surjective i
   obtain ⟨z,rfl⟩:=(u j).surjective x
   rw [← h j z] at hx
   rw [← g.injective hx]
   exact F.mem _ _
 · intro hy
   obtain ⟨i,hi⟩:=mem_iUnion.mp hy
   obtain ⟨x,rfl⟩:=hi
   rw [h]
   exact F.mem _ _
lemma ext {f g:Line}
   (inside:∀ i x,f (F.chart i x)= g (F.chart i x))
   (outside:∀ y,y ∉ F.active→ f y= g y):f= g:=by
 ext y
 by_cases hy:y∈ F.active
 · obtain ⟨i,hi⟩:=mem_iUnion.mp hy
   obtain ⟨x,rfl⟩:=hi
   exact inside i x
 exact outside _ hy
lemma conjugate {h h₀ k:Line} (σ:Equiv.Perm I)
   (p:I→ X ≃o X) (q:I→ X ≃o X)
   (base:F.Follows h₀ σ (fun _ => 1))
   (word:F.Follows h σ q)
   (corr:F.Follows k 1 p)
   (edge:∀ i,q i * p i= p (σ i))
   (off:∀ y,y ∉ F.active→ h (k y)= k (h₀ y)) :
   h= k * h₀ * k⁻¹:=by
 have eq:h * k= k * h₀:=by
   apply F.ext
   · intro i x
     change h (k (F.chart i x))= k (h₀ (F.chart i x))
     rw [corr,base]
     change h (F.chart i (p i x))= k (F.chart (σ i) x)
     rw [word,corr]
     change F.chart (σ i) ((q i * p i) x)= F.chart (σ i) (p (σ i) x)
     rw [edge]
   · exact off
 rw [← eq,mul_inv_cancel_right]
lemma update {h h' h₀ k k':Line} (σ:Equiv.Perm I)
   (p p' q':I→ X ≃o X)
   (base:F.Follows h₀ σ (fun _ => 1))
   (prev:h= k * h₀ * k⁻¹)
   (corr:F.Follows k 1 p)
   (word':F.Follows h' σ q')
   (corr':F.Follows k' 1 p')
   (edge:∀ i,q' i * p' i= p' (σ i))
   (same_h:∀ y,y ∉ F.active→ h' y= h y)
   (same_k:∀ y,y ∉ F.active→ k' y= k y) :
   h'= k' * h₀ * k'⁻¹:=by
 apply F.conjugate σ p' q' base word' corr' edge
 intro y hy
 rw [same_k _ hy,same_h _ (mt (F.image_iff corr y).mp hy),
   same_k _ (mt (F.image_iff base y).mp hy)]
 have eq:h * k= k * h₀:=by rw [prev,inv_mul_cancel_right]
 exact DFunLike.congr_fun eq y
end Family
section Traces
variable {α:Type} (s t:α→ Line)
def run (s:α→ Line) (w:List α):Line:=(w.map s).prod
def reads (D:α→ Set ℝ):List α→ Set ℝ
 | [] => ∅
 | a :: v => reads D v ∪ (run s v) ⁻¹' D a
lemma first_visit (D:α→ Set ℝ) (same:∀ a y,y ∉ D a→ t a y= s a y)
   (w:List α) (y:ℝ) (hy:y ∉ reads s D w) :
   run t w y= run s w y:=by
 induction w with
 | nil => rfl
 | cons a v ih =>
   rw [reads,mem_union,not_or] at hy
   change t a (run t v y)= s a (run s v y)
   rw [ih hy.1]
   exact same _ _ hy.2
end Traces
end
end K88.Correction
end

section
namespace K88.History
open Set Correction
section
variable {d:ℕ}
abbrev Tuple (d:ℕ):=Fin d→ Line
def signed (s:Tuple d) (a:Fin d × Bool):Line :=
 if a.2 then s a.1 else (s a.1)⁻¹
lemma apply_eval (s:Tuple d) (w:Word d):eval s w= run (signed s) w:=by
 simp [eval,run,FreeGroup.lift_mk,Bool.cond_eq_ite]
 rfl
lemma append (s:Tuple d) (w v:Word d) :
   eval s (w ++ v)= eval s w * eval s v:=by
 simp [apply_eval,run]
structure Collapse (s t:Tuple d) where
 π:ℝ→ ℝ
 onto:Function.Surjective π
 mono:Monotone π
 letters:∀ a x,π (t a x)= s a (π x)
structure Lift (s t:Tuple d) extends Collapse s t where
 germs:∀ (w v:Word d) (U:Set ℝ),IsOpen U →
   EqOn (fun x => K88.eval s w x) (fun x => K88.eval s v x) U→ EqOn (fun x => K88.eval t w x) (fun x => K88.eval t v x) (π ⁻¹' U)
variable {s t:Tuple d}
lemma Collapse.signed_map (p:Collapse s t) (a:Fin d × Bool) (x:ℝ) :
   p.π (signed t a x)= signed s a (p.π x):=by
 rcases a with ⟨a,_|_⟩
 · change p.π ((t a).symm x)= (s a).symm (p.π x)
   apply (s a).injective
   rw [← p.letters,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
 exact p.letters _ _
lemma Collapse.marked (p:Collapse s t) (i:Fin d) (h:s i≠1):t i≠1:=by
 intro ht
 apply h
 ext x
 obtain ⟨y,rfl⟩:=p.onto x
 rw [← p.letters,ht]
 rfl
lemma Lift.eq (p:Lift s t) (w v:Word d) (h:eval s w= eval s v) :
   eval t w= eval t v:=by
 ext x
 exact p.germs w v univ isOpen_univ (by rw [h]; exact Set.eqOn_refl _ _) (mem_univ (p.π x))
def conjugating (i:Fin d) (v:Word d):Word d :=
 v ++ [(i,true)] ++ FreeGroup.invRev v
lemma conjugating_eval (i:Fin d) (v:Word d) (s:Tuple d) :
   eval s (conjugating i v)= eval s v * s i * (eval s v)⁻¹:=by
 rw [conjugating,append,append]
 have h:eval s [(i,true)]= s i:=by simp [eval,FreeGroup.lift_mk]
 rw [h]
 have hinv:eval s (FreeGroup.invRev v)= (eval s v)⁻¹:=by
   change (FreeGroup.lift s) ((FreeGroup.mk v)⁻¹)= _
   exact map_inv _ _
 rw [hinv]
structure Update (s t:Tuple d) (i:Fin d) (w k c:Word d) where
 I:Type
 F:Family I ℝ
 σ:Equiv.Perm I
 oldP:I→ Line
 newP:I→ Line
 newQ:I→ Line
 D:Fin d × Bool→ Set ℝ
 fixed:∀ a y,y ∉ D a→ signed t a y= signed s a y
 traced:reads (signed s) D w⊆ F.active
 reference:t i= s i
 background:eval t c= eval s c
 stable:∀ y,y ∉ F.active→ eval t k y= eval s k y
 base:F.Follows (eval s c * s i * (eval s c)⁻¹) σ (fun _ => 1)
 before:F.Follows (eval s k) 1 oldP
 after:F.Follows (eval t k) 1 newP
 word:F.Follows (eval t w) σ newQ
 edges:∀ j,newQ j * newP j= newP (σ j)
variable {i:Fin d} {w k c:Word d}
def Correct (s:Tuple d) (i:Fin d) (w k c:Word d):Prop :=
 eval s w= eval s (conjugating i (k ++ c))
lemma correct_iff :
   Correct s i w k c↔eval s w =
   eval s k * (eval s c * s i * (eval s c)⁻¹) * (eval s k)⁻¹:=by
 unfold Correct
 rw [conjugating_eval,append,mul_inv_rev]
 simp only [mul_assoc]
lemma Update.preserve (e:Update s t i w k c) (h:Correct s i w k c) :
   Correct t i w k c:=by
 rw [correct_iff,e.reference,e.background]
 apply e.F.update e.σ e.oldP e.newP e.newQ e.base (correct_iff.mp h) e.before
   e.word e.after e.edges _ e.stable
 intro y hy
 rw [apply_eval,apply_eval]
 exact first_visit _ _ e.D e.fixed w y (mt (@e.traced y) hy)
def Operation (i:Fin d) (w k c:Word d) (s t:Tuple d):Prop :=
 Nonempty (Lift s t) ∨ Nonempty (Update s t i w k c)
lemma persist (moves:Relation.ReflTransGen (Operation i w k c) s t)
   (start:Correct s i w k c):Correct t i w k c:=by
 induction moves with
 | refl => exact start
 | tail _ step ih =>
   cases step with
   | inl hp => exact (Classical.choice hp).eq _ _ ih
   | inr he => exact (Classical.choice he).preserve ih
end
end K88.History
end

section
namespace K88
open History Set
section
namespace Base
open L88.Recurrence L88.Selectors
structure Alphabet where
 r:ℕ
 spaced:Spaced ternary r 10
 m:ℕ
 B:Fin m→ Line
 j:Fin m
 marked:B j≠1
 law:∀ i,L88.Baseline.Rule ternary (B i)
 shifts:Subgroup.closure (range B)∈ (OMA.R_Kourovka_8_8_kourovka_8_8a_R3.transfers ternary).choose
 supply:OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H2
 d:ℕ
 index:Option (Fin m) ≃ Fin d
lemma available (h:OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H1) (u:OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H2):Nonempty Alphabet:=by
 obtain ⟨m,B,j,hB,hs⟩:=h ternary ternary_quasiPeriodic.copies ternary_quasiPeriodic.mirrors
 obtain ⟨ne,law⟩:=((OMA.R_Kourovka_8_8_kourovka_8_8a_R3.localTables ternary m).choose_spec _ _).mp hB
 obtain ⟨r,_,_,sp⟩:=basic_partition ternary_quasiPeriodic 10
 exact ⟨⟨r,sp,m,B,j,ne,fun i => ⟨(law i).1,(law i).2⟩,hs,u,_,Fintype.equivFin _⟩⟩
variable (A:Alphabet)
def ref:Fin A.d:=A.index (some A.j)
def extra:Fin A.d:=A.index none
def tuple (a:Line):Tuple A.d:=fun i => (A.index.symm i).elim a A.B
lemma aux (a:Line):tuple A a (extra A)= a:=by simp [extra,tuple]
lemma static (a:Line) (i:Fin A.m) :
   tuple A a (A.index (some i))= A.B i:=by simp [tuple]
lemma different:extra A≠ref A:=by
 unfold extra ref
 intro h
 cases A.index.injective h
lemma marked (a:Line):tuple A a (ref A)≠1:=by
 rw [ref,static]
 exact A.marked
def Over (s:Tuple A.d) (π:ℝ→ ℝ):Prop :=
 Function.Surjective π∧Monotone π ∧
 ∀ i,i≠extra A→ ∀ x,π (s i x)= tuple A 1 i (π x)
lemma over_marked {s:Tuple A.d} {π:ℝ→ ℝ} (h:Over A s π) :
   s (ref A)≠1:=by
 intro he
 apply marked A 1
 ext x
 obtain ⟨y,rfl⟩:=h.1 x
 rw [← h.2.2 _ (different A).symm,he]
 rfl
end Base
namespace Assembly
variable {d:ℕ}
structure Request (d:ℕ) where
 target:Word d
 repair:Word d
 chart:Word d
def Keeps (i:Fin d) (r:Request d) (s t:Tuple d) :=
 Relation.ReflTransGen (Operation i r.target r.repair r.chart) s t
structure Placement (U V:Set (Tuple d)) (i:Fin d) (g:Word d) where
 root:Tuple d
 repair:Word d
 chart:Word d
 h₀:Line
 sub:V⊆ U
 fixed:h₀= eval root chart * root i * (eval root chart)⁻¹
 acted:eval root g= eval root repair * h₀ * (eval root repair)⁻¹
 path:∀ t∈ V,Keeps i ⟨g,repair,chart⟩ root t
lemma Placement.read {U V:Set (Tuple d)} {i:Fin d} {g:Word d}
   (p:Placement U V i g) (t:Tuple d) (ht:t∈ V) :
   eval t g= eval t (p.repair ++ p.chart) * t i * (eval t (p.repair ++ p.chart))⁻¹:=by
 have h:Correct p.root i g p.repair p.chart:=by
   rw [correct_iff,← p.fixed]
   exact p.acted
 rw [← conjugating_eval]
 exact persist (p.path t ht) h
variable (A:Base.Alphabet)
structure Atlas where
 places:Set (Set (Tuple A.d))
 init:∃ U∈ places,Base.tuple A 1∈ U
 inhabited:∀ U∈ places,U.Nonempty
 descends:∀ U∈ places,∀ t∈ U,∃ π,Base.Over A t π
def CanPlace (B:Atlas A):Prop :=
 ∀ U∈ B.places,∀ g:Word A.d,∀ s∈ U,eval s g≠1 →
   ∃ V∈ B.places,Nonempty (Placement U V (Base.ref A) g)
def make (B:Atlas A) (step:CanPlace A B):Scheme Line A.d where
 stages:=B.places
 start:=by obtain ⟨U,hU,_⟩:=B.init; exact ⟨U,hU⟩
 inhabited:=B.inhabited
 mark:=Base.ref A
 marked:=by
   intro U hU t ht
   obtain ⟨π,h⟩:=B.descends _ hU _ ht
   exact Base.over_marked A h
 refine:=by
   intro U hU g s hs hm
   obtain ⟨V,hV,⟨p⟩⟩:=step _ hU g s hs hm
   exact ⟨V,hV,p.sub,p.repair ++ p.chart,p.read⟩
lemma answer_of_placement (B:Atlas A) (step:CanPlace A B):Question :=
 answer_of_scheme (make A B step)
end Assembly
end
end K88
end

section
namespace K88.Rc
open Set
section
abbrev Line:=ℝ ≃o ℝ
structure Chart where
 fn:ℝ→ ℝ
 sign:StrictMono fn ∨ StrictAnti fn
 cont:Continuous fn
instance:CoeFun Chart (fun _ => ℝ→ ℝ):=⟨Chart.fn⟩
namespace Chart
lemma inj (e:Chart):Function.Injective e :=
 e.sign.elim (fun h => h.injective) (fun h => h.injective)
lemma convex (e:Chart):OrdConnected (range e):=by
 apply ordConnected_def.mpr
 rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
 exact intermediate_value_univ a b e.cont
lemma open_range (e:Chart):IsOpen (range e):=by
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨x,rfl⟩
 obtain ⟨a,ha⟩:=exists_lt x
 obtain ⟨b,hb⟩:=exists_gt x
 rcases e.sign with h | h
 · exact Filter.mem_of_superset (Ioo_mem_nhds (h ha) (h hb))
     (Ioo_subset_Icc_self.trans (e.convex.out ⟨a,rfl⟩ ⟨b,rfl⟩))
 · exact Filter.mem_of_superset (Ioo_mem_nhds (h hb) (h ha))
     (Ioo_subset_Icc_self.trans (e.convex.out ⟨b,rfl⟩ ⟨a,rfl⟩))
def comp (e d:Chart):Chart :=
 ⟨e ∘ d,by
   rcases e.sign with he | he <;> rcases d.sign with hd | hd
   · exact .inl (he.comp hd)
   · exact .inr (he.comp_strictAnti hd)
   · exact .inr (he.comp_strictMono hd)
   · exact .inl (he.comp hd)
  ,e.cont.comp d.cont⟩
@[simp] lemma comp_apply (e d:Chart) (x:ℝ):e.comp d x= e (d x):=rfl
def whole (p:Line):Chart:=⟨p,.inl p.strictMono,p.continuous⟩
@[simp] lemma whole_apply (p:Line) (x:ℝ):whole p x= p x:=rfl
lemma change_lt (e:Chart) (p:Line) {a b:ℝ} (h:e a < e b) :
   e (p a) < e (p b):=by
 rcases e.sign with he | he
 · exact he (p.strictMono (he.lt_iff_lt.mp h))
 · exact he (p.strictMono (he.lt_iff_gt.mp h))
lemma lt_out (e:Chart) {a y:ℝ} (hy:y ∉ range e) (h:e a < y) (b:ℝ) :
   e b < y :=
 lt_of_not_ge fun h' => hy (e.convex.out ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨h.le,h'⟩)
lemma out_lt (e:Chart) {a x:ℝ} (hx:x ∉ range e) (h:x < e a) (b:ℝ) :
   x < e b :=
 lt_of_not_ge fun h' => hx (e.convex.out ⟨b,rfl⟩ ⟨a,rfl⟩ ⟨h',h.le⟩)
end Chart
variable {α β:Type*}
def Sepd (e:α→ Chart):Prop :=
 ∀ ⦃i j:α⦄ ⦃x y:ℝ⦄,e i x= e j y→ i= j
lemma Sepd.iff_disjoint {e:α→ Chart} :
   Sepd e↔Pairwise (fun i j => Disjoint (range (e i)) (range (e j))):=by
 constructor
 · intro h i j ne
   apply disjoint_left.mpr
   rintro _ ⟨x,rfl⟩ ⟨y,he⟩
   exact ne (h he.symm)
 · intro h i j x y he
   by_contra ne
   exact disjoint_left.mp (h ne) ⟨x,rfl⟩ ⟨y,he.symm⟩
def Hit (e:α→ Chart) (x:ℝ):Prop:=∃ i a,e i a= x
def write (e:α→ Chart) (p:α→ Line) (x:ℝ):ℝ:=by
 classical
 exact if h:Hit e x then e h.choose (p h.choose h.choose_spec.choose) else x
variable {e:α→ Chart}
lemma write_on (he:Sepd e) (p:α→ Line) (i:α) (x:ℝ) :
   write e p (e i x)= e i (p i x):=by
 have h:Hit e (e i x):=⟨i,x,rfl⟩
 rw [write,dif_pos h]
 have a:=h.choose_spec.choose_spec
 have b:h.choose= i:=he a
 generalize h.choose_spec.choose= z at a ⊢
 rw [b] at a ⊢
 rw [(e i).inj a]
lemma write_off (p:α→ Line) {x:ℝ} (hx:¬ Hit e x) :
   write e p x= x:=by rw [write,dif_neg hx]
lemma write_strict (he:Sepd e) (p:α→ Line):StrictMono (write e p):=by
 intro x y h
 by_cases hx:Hit e x
 · obtain ⟨i,a,rfl⟩:=hx
   rw [write_on he]
   by_cases hy:y∈ range (e i)
   · obtain ⟨b,rfl⟩:=hy
     rw [write_on he]
     exact (e i).change_lt (p i) h
   have h':=(e i).lt_out hy h (p i a)
   by_cases hy':Hit e y
   · obtain ⟨j,b,rfl⟩:=hy'
     rw [write_on he]
     have hn:e i (p i a) ∉ range (e j):=by
       rintro ⟨c,hc⟩
       have hij:j= i:=he hc
       exact hy ⟨b,by rw [hij]⟩
     exact (e j).out_lt hn h' _
   rw [write_off p hy']
   exact h'
 rw [write_off p hx]
 by_cases hy:Hit e y
 · obtain ⟨j,b,rfl⟩:=hy
   rw [write_on he]
   exact (e j).out_lt (fun h => hx ⟨j,h⟩) h _
 rw [write_off p hy]
 exact h
lemma write_onto (he:Sepd e) (p:α→ Line):Function.Surjective (write e p):=by
 intro x
 by_cases h:Hit e x
 · obtain ⟨i,a,rfl⟩:=h
   exact ⟨e i ((p i).symm a),by rw [write_on he,OrderIso.apply_symm_apply]⟩
 exact ⟨x,write_off p h⟩
def paste (he:Sepd e) (p:α→ Line):Line :=
 StrictMono.orderIsoOfSurjective _ (write_strict he p) (write_onto he p)
lemma paste_on (he:Sepd e) (p:α→ Line) (i:α) (x:ℝ) :
   paste he p (e i x)= e i (p i x):=write_on he p i x
lemma paste_off (he:Sepd e) (p:α→ Line) {x:ℝ} (hx:¬ Hit e x) :
   paste he p x= x:=write_off p hx
end
end K88.Rc
end

section
namespace K88.Rc
open Set
section
variable {α β:Type*} {e:α→ Chart} {t:β→ Chart}
structure Setup (e:α→ Chart) (t:β→ Chart):Prop where
 calls:Sepd e
 terminals:Sepd t
 apart:∀ (i:α) (j:β) (x y:ℝ),e i x≠t j y
def inside (e:α→ Chart) (t:β→ Chart):List α→ β→ Chart
 | [],j => t j
 | i :: w,j => (e i).comp (inside e t w j)
def slot (e:α→ Chart) (t:β→ Chart) (a:List α × β):Chart :=
 inside e t a.1 a.2
@[simp] lemma slot_nil (e:α→ Chart) (t:β→ Chart) (j:β) (x:ℝ) :
   slot e t ([],j) x= t j x:=rfl
@[simp] lemma slot_cons (e:α→ Chart) (t:β→ Chart)
   (i:α) (w:List α) (j:β) (x:ℝ) :
   slot e t (i::w,j) x= e i (slot e t (w,j) x):=rfl
lemma Setup.sep (h:Setup e t):Sepd (slot e t):=by
 rintro ⟨w,j⟩ ⟨v,k⟩ x y he
 induction w generalizing v with
 | nil =>
   cases v with
   | nil =>
     have a:j= k:=h.terminals he
     rw [a]
   | cons i u => exact (h.apart i j _ _ he.symm).elim
 | cons i w ih =>
   cases v with
   | nil => exact (h.apart i k _ _ he).elim
   | cons l u =>
     rw [slot_cons,slot_cons] at he
     have a:=h.calls he
     subst l
     have b:=ih u ((e i).inj he)
     have bw:=congrArg Prod.fst b
     have bj:=congrArg Prod.snd b
     change w= u at bw
     change j= k at bj
     rw [bw,bj]
lemma Setup.hit_call (h:Setup e t) (i:α) (x:ℝ) :
   Hit (slot e t) (e i x)↔Hit (slot e t) x:=by
 constructor
 · rintro ⟨⟨w,j⟩,y,he⟩
   cases w with
   | nil => exact (h.apart i j _ _ he.symm).elim
   | cons l v =>
     rw [slot_cons] at he
     have a:=h.calls he
     subst l
     exact ⟨(v,j),y,(e i).inj he⟩
 · rintro ⟨⟨w,j⟩,y,rfl⟩
   exact ⟨(i::w,j),y,rfl⟩
structure Solution (e:α→ Chart) (t:β→ Chart) (p:β→ Line) (q:Line):Prop where
 call:∀ i x,q (e i x)= e i (q x)
 terminal:∀ j x,q (t j x)= t j (p j x)
variable {p:β→ Line} {q:Line}
lemma Solution.at_slot (hq:Solution e t p q) (w:List α) (j:β) (x:ℝ) :
   q (slot e t (w,j) x)= slot e t (w,j) (p j x):=by
 induction w with
 | nil => exact hq.terminal j x
 | cons i w ih => rw [slot_cons,hq.call,ih,slot_cons]
lemma Solution.hit (hq:Solution e t p q) (x:ℝ) :
   Hit (slot e t) (q x)↔Hit (slot e t) x:=by
 constructor
 · rintro ⟨⟨w,j⟩,y,he⟩
   refine ⟨(w,j),(p j).symm y,q.injective ?_⟩
   rw [hq.at_slot,OrderIso.apply_symm_apply,he]
 · rintro ⟨⟨w,j⟩,y,rfl⟩
   exact ⟨(w,j),p j y,(hq.at_slot w j y).symm⟩
def solve (h:Setup e t) (p:β→ Line):Line :=
 paste h.sep (fun k => p k.2)
lemma solve_on (h:Setup e t) (p:β→ Line) (w:List α) (j:β) (x:ℝ) :
   solve h p (slot e t (w,j) x)= slot e t (w,j) (p j x) :=
 paste_on h.sep _ (w,j) x
lemma solve_off (h:Setup e t) (p:β→ Line) {x:ℝ}
   (hx:¬ Hit (slot e t) x):solve h p x= x:=paste_off h.sep _ hx
lemma solves (h:Setup e t) (p:β→ Line):Solution e t p (solve h p) where
 call i x:=by
   by_cases hx:Hit (slot e t) x
   · obtain ⟨⟨w,j⟩,y,rfl⟩:=hx
     rw [← slot_cons,solve_on,slot_cons,solve_on]
   · rw [solve_off h p (mt (h.hit_call i x).mp hx),solve_off h p hx]
 terminal j x:=solve_on h p [] j x
lemma solve_one (h:Setup e t):solve h (fun _ => 1)= 1:=by
 ext x
 by_cases hx:Hit (slot e t) x
 · obtain ⟨⟨w,j⟩,y,rfl⟩:=hx
   rw [solve_on]
   rfl
 · exact solve_off h _ hx
def change (h:Setup e t) (p p':β→ Line) (q:Line):Line :=
 solve h (fun j => p' j * (p j)⁻¹) * q
lemma change_solution (h:Setup e t) (p':β→ Line) (hq:Solution e t p q) :
   Solution e t p' (change h p p' q) where
 call i x:=by
   let r:=fun j => p' j * (p j)⁻¹
   change solve h r (q (e i x))= e i (solve h r (q x))
   rw [hq.call,(solves h r).call]
 terminal j x:=by
   let r:=fun j => p' j * (p j)⁻¹
   change solve h r (q (t j x))= t j (p' j x)
   rw [hq.terminal,(solves h r).terminal]
   change t j (p' j ((p j).symm (p j x)))= _
   rw [OrderIso.symm_apply_apply]
lemma change_on (h:Setup e t) (p':β→ Line) (hq:Solution e t p q)
   (w:List α) (j:β) (x:ℝ) :
   change h p p' q (slot e t (w,j) x)= slot e t (w,j) (p' j x) :=
 (change_solution h p' hq).at_slot w j x
lemma change_off (h:Setup e t) (p':β→ Line) (hq:Solution e t p q)
   {x:ℝ} (hx:¬ Hit (slot e t) x) :
   change h p p' q x= q x:=solve_off h (fun j => p' j * (p j)⁻¹) (mt (hq.hit x).mp hx)
lemma change_only (h:Setup e t) (p':β→ Line) (hq:Solution e t p q)
   {x:ℝ} (hx:∀ w j y,slot e t (w,j) y= x→ p' j= p j) :
   change h p p' q x= q x:=by
 by_cases hh:Hit (slot e t) x
 · obtain ⟨⟨w,j⟩,y,rfl⟩:=hh
   rw [change_on h p' hq,hq.at_slot,hx w j y rfl]
 · exact change_off h p' hq hh
end
end K88.Rc
end

section
namespace K88.Ports
open Rc Set
section
variable {α β T:Type}
structure Copies (α T:Type) where
 input:α→ Chart
 output:α→ Chart
 place:α→ T
 ins:Sepd input
 outs:Sepd output
variable (B:Copies α T)
def Carries (a:Line) (p:T→ Line):Prop :=
 ∀ j x,a (B.input j x)= B.output j (p (B.place j) x)
def modify (a:Line) (p p':T→ Line):Line :=
 paste B.outs (fun j => p' (B.place j) * (p (B.place j))⁻¹) * a
variable {B} {a:Line} {p:T→ Line}
lemma Carries.hit (h:Carries B a p) (x:ℝ) :
   Hit B.output (a x)↔Hit B.input x:=by
 constructor
 · rintro ⟨j,y,e⟩
   obtain ⟨z,rfl⟩:=(p (B.place j)).surjective y
   rw [← h j] at e
   exact ⟨j,z,a.injective e⟩
 · rintro ⟨j,z,rfl⟩
   exact ⟨j,_,(h _ _).symm⟩
lemma Carries.changed (h:Carries B a p) (p':T→ Line) :
   Carries B (modify B a p p') p':=by
 intro j x
 unfold modify
 rw [show ∀ (f g:K88.Line) x,(f * g) x= f (g x) from fun _ _ _ => rfl,h j x,paste_on]
 simp
lemma Carries.off (h:Carries B a p) (p':T→ Line) {x:ℝ}
   (hx:¬ Hit B.input x):modify B a p p' x= a x:=by
 unfold modify
 rw [show ∀ (f g:K88.Line) x,(f * g) x= f (g x) from fun _ _ _ => rfl]
 exact paste_off B.outs _ (mt (h.hit x).mp hx)
lemma Carries.undo (h:Carries B a p) (p' p'':T→ Line) :
   modify B (modify B a p p') p' p''= modify B a p p'':=by
 ext x
 by_cases hx:Hit B.input x
 · obtain ⟨j,y,rfl⟩:=hx
   rw [(h.changed p').changed p'',h.changed p'']
 · rw [(h.changed p').off p'' hx,h.off p' hx,h.off p'' hx]
lemma Carries.inv (h:Carries B a p) (j:α) (x:ℝ) :
   a⁻¹ (B.output j x)= B.input j ((p (B.place j))⁻¹ x):=by
 apply a.injective
 rw [h j]
 simp
lemma Carries.inv_off (h:Carries B a p) (p':T→ Line) {x:ℝ}
   (hx:¬ Hit B.output x):(modify B a p p')⁻¹ x= a⁻¹ x:=by
 have hh:¬ Hit B.input (a⁻¹ x):=by
   rw [← h.hit]
   simpa
 apply (modify B a p p').injective
 rw [h.off p' hh]
 simp
variable {U:Type} {L:T→ Copies β U} {r:U→ Line}
def descendants {e:α→ Chart} {t:β→ Chart} (s:Setup e t) :
   Copies (List α × β) β :=
 ⟨slot e t,slot e t,Prod.snd,s.sep,s.sep⟩
lemma stored {e:α→ Chart} {t:β→ Chart} (s:Setup e t)
   {v:β→ Line} {q:Line} (h:Solution e t v q) :
   Carries (descendants s) q v:=fun z x => h.at_slot z.1 z.2 x
end
end K88.Ports
end

section
namespace K88.Rc
open Set
section
variable {α β:Type*} {e:ℕ × α→ Chart} {t:β→ Chart} {S:Line}
structure Tower (e:ℕ × α→ Chart) (t:β→ Chart) (S:Line):Prop
   extends Setup e t where
 step:∀ n i x,S (e (n,i) x)= e (n+1,i) x
 quiet:∀ j x,S (t j x)= t j x
namespace Tower
variable (h:Tower e t S)
include h in
lemma first_sep:Sepd (fun i => e (0,i)) :=
 fun _ _ _ _ a => congrArg Prod.snd (h.calls a)
def entry (q:Line):Line:=paste h.first_sep (fun _ => q)
lemma entry_on (q:Line) (i:α) (x:ℝ) :
   h.entry q (e (0,i) x)= e (0,i) (q x):=paste_on h.first_sep _ i x
lemma entry_off (q:Line) {x:ℝ} (hx:¬ Hit (fun i => e (0,i)) x) :
   h.entry q x= x:=paste_off h.first_sep _ hx
lemma entry_high (q:Line) (n:ℕ) (i:α) (x:ℝ) :
   h.entry q (e (n+1,i) x)= e (n+1,i) x:=by
 apply h.entry_off
 rintro ⟨j,y,eq⟩
 exact Nat.succ_ne_zero n (congrArg Prod.fst (h.calls eq).symm)
lemma entry_quiet (q:Line) (j:β) (x:ℝ) :
   h.entry q (t j x)= t j x:=by
 apply h.entry_off
 rintro ⟨i,y,eq⟩
 exact h.apart (0,i) j y x eq
lemma solve_else (p:β→ Line) {x:ℝ} (he:¬ Hit e x) (ht:¬ Hit t x) :
   solve h.toSetup p x= x:=by
 apply solve_off
 rintro ⟨⟨w,j⟩,y,eq⟩
 cases w with
 | nil => exact ht ⟨j,y,eq⟩
 | cons i w => exact he ⟨i,_,eq⟩
lemma extract (p:β→ Line) :
   let q:=solve h.toSetup p
   q * S * q⁻¹ * S⁻¹= h.entry q:=by
 let q:=solve h.toSetup p
 have sol:Solution e t p q:=solves h.toSetup p
 have a:q * S= h.entry q * S * q:=by
   ext x
   change q (S x)= h.entry q (S (q x))
   by_cases he:Hit e x
   · obtain ⟨⟨n,i⟩,y,rfl⟩:=he
     rw [h.step,sol.call,sol.call,h.step,h.entry_high]
   by_cases ht:Hit t x
   · obtain ⟨j,y,rfl⟩:=ht
     rw [h.quiet,sol.terminal,h.quiet,h.entry_quiet]
   rw [show q x= x from h.solve_else p he ht]
   by_cases ha:Hit (fun i => e (0,i)) (S x)
   · obtain ⟨i,y,hy⟩:=ha
     rw [← hy,sol.call,h.entry_on]
   rw [h.entry_off q ha]
   apply h.solve_else
   · rintro ⟨⟨n,i⟩,y,hy⟩
     cases n with
     | zero => exact ha ⟨i,y,hy⟩
     | succ n =>
       rw [← h.step] at hy
       exact he ⟨(n,i),y,S.injective hy⟩
   · rintro ⟨j,y,hy⟩
     exact ht ⟨j,y,S.injective ((h.quiet j y).trans hy)⟩
 change q * S * q⁻¹ * S⁻¹= h.entry q
 rw [a]
 group
end Tower
lemma commute_of_pointwise (a b:Line) (h:∀ x,a x= x ∨ b x= x) :
   a * b= b * a:=by
 ext x
 change a (b x)= b (a x)
 by_cases ha:a x= x
 · rw [ha]
   rcases h (b x) with hv | hv
   · exact hv
   · rw [b.injective hv,ha]
 · have hb:=(h x).resolve_left ha
   rw [hb]
   exact ((h (a x)).resolve_left (fun he => ha (a.injective he))).symm
structure Stored (e:ℕ × α→ Chart) (t:β→ Chart) (S:Line)
   (p:β→ Line) (q K:Line):Prop extends Solution e t p q where
 extract:q * S * q⁻¹ * S⁻¹= K
 first:∀ i x,K (e (0,i) x)= e (0,i) (q x)
 high:∀ n i x,K (e (n+1,i) x)= e (n+1,i) x
 quiet:∀ j x,K (t j x)= t j x
namespace Tower
variable (h:Tower e t S)
lemma store (p:β→ Line) :
   Stored e t S p (solve h.toSetup p) (h.entry (solve h.toSetup p)) where
 toSolution:=solves h.toSetup p
 extract:=h.extract p
 first:=h.entry_on _
 high:=h.entry_high _
 quiet:=h.entry_quiet _
variable {p:β→ Line} {q K:Line}
lemma ratio_commutes (old:Stored e t S p q K) (r:β→ Line) :
   S * solve h.toSetup r * S⁻¹ * K= K * (S * solve h.toSetup r * S⁻¹):=by
 apply commute_of_pointwise
 intro x
 obtain ⟨y,rfl⟩:=S.surjective x
 change S (solve h.toSetup r (S.symm (S y)))= S y ∨ K (S y)= S y
 rw [S.symm_apply_apply]
 by_cases he:Hit e y
 · obtain ⟨⟨n,i⟩,a,rfl⟩:=he
   right
   rw [h.step,old.high]
 by_cases ht:Hit t y
 · obtain ⟨j,a,rfl⟩:=ht
   right
   rw [h.quiet,old.quiet]
 left
 rw [h.solve_else r he ht]
def adjust (p p':β→ Line) (K:Line):Line :=
 h.entry (solve h.toSetup (fun j => p' j * (p j)⁻¹)) * K
lemma revise (old:Stored e t S p q K) (p':β→ Line) :
   Stored e t S p' (change h.toSetup p p' q) (h.adjust p p' K) where
 toSolution:=change_solution h.toSetup p' old.toSolution
 extract:=by
   let r:=fun j => p' j * (p j)⁻¹
   let R:=solve h.toSetup r
   have hE:R * S * R⁻¹ * S⁻¹= h.entry R:=h.extract r
   have hc:S * R * S⁻¹ * K= K * (S * R * S⁻¹):=h.ratio_commutes old r
   change R * q * S * (R * q)⁻¹ * S⁻¹= h.entry R * K
   calc
     _= R * (q * S * q⁻¹ * S⁻¹) * (S * R * S⁻¹)⁻¹:=by group
     _= R * (S * R * S⁻¹)⁻¹ * K:=by
       rw [old.extract]
       have hh:K * (S * R * S⁻¹)⁻¹= (S * R * S⁻¹)⁻¹ * K :=
         (Commute.inv_left_iff.mpr (show Commute (S * R * S⁻¹) K from hc)).symm
       rw [mul_assoc,hh,← mul_assoc]
     _= _:=by rw [← hE]; group
 first i x:=by
   let R:=solve h.toSetup (fun j => p' j * (p j)⁻¹)
   change h.entry R (K (e (0,i) x))= e (0,i) (R (q x))
   rw [old.first,h.entry_on]
 high n i x:=by
   change h.entry _ (K (e (n+1,i) x))= _
   rw [old.high,h.entry_high]
 quiet j x:=by
   change h.entry _ (K (t j x))= _
   rw [old.quiet,h.entry_quiet]
end Tower
end
end K88.Rc
end

section
namespace K88.Rc
open Set
section
variable {α β:Type*}
namespace Chart
def interval (a b:ℝ) (h:a < b):Chart where
 fn x:=(a + b + (b-a) * (orderIsoIooNegOneOne ℝ x:ℝ)) / 2
 sign:=.inl (by
   intro x y hxy
   have h₁:(orderIsoIooNegOneOne ℝ x:ℝ) < (orderIsoIooNegOneOne ℝ y:ℝ) :=
     (orderIsoIooNegOneOne ℝ).strictMono hxy
   exact div_lt_div_of_pos_right (add_lt_add_right
     (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) _) (by norm_num))
 cont:=by
   have h₁:Continuous (fun x => (orderIsoIooNegOneOne ℝ x:ℝ)) :=
     continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous
   fun_prop
lemma interval_mem (a b:ℝ) (h:a < b) (x:ℝ) :
   interval a b h x∈ Ioo a b:=by
 let y:=orderIsoIooNegOneOne ℝ x
 change (a+b+(b-a)*(y:ℝ))/2∈ Ioo a b
 have hl:=mul_lt_mul_of_pos_left y.property.1 (sub_pos.mpr h)
 have hu:=mul_lt_mul_of_pos_left y.property.2 (sub_pos.mpr h)
 constructor <;> linarith
lemma interval_range (a b:ℝ) (h:a < b) :
   range (interval a b h)= Ioo a b:=by
 ext x
 constructor
 · rintro ⟨y,rfl⟩
   exact interval_mem a b h y
 · rintro ⟨hx,hy⟩
   have hh:0 < b-a:=sub_pos.mpr h
   have hz:(2*x-(a+b))/(b-a)∈ Ioo (-1:ℝ) 1 :=
     ⟨(lt_div_iff₀ hh).mpr (by linarith),(div_lt_iff₀ hh).mpr (by linarith)⟩
   let z:Ioo (-1:ℝ) 1:=⟨_,hz⟩
   refine ⟨(orderIsoIooNegOneOne ℝ).symm z,?_⟩
   change (a+b+(b-a)*(orderIsoIooNegOneOne ℝ
     ((orderIsoIooNegOneOne ℝ).symm z):ℝ))/2= x
   rw [OrderIso.apply_symm_apply]
   change (a+b+(b-a)*((2*x-(a+b))/(b-a)))/2= x
   rw [mul_div_cancel₀ _ hh.ne']
   ring
def flip (e:Chart):Chart:=e.comp
 ⟨fun x => -x,.inr (fun _ _ h => neg_lt_neg h),continuous_id.neg⟩
@[simp] lemma flip_apply (e:Chart) (x:ℝ):e.flip x= e (-x):=rfl
def put (e:Chart) (p:Line):Line :=
 paste (e:=fun _:Unit => e) (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => p)
@[simp] lemma put_on (e:Chart) (p:Line) (x:ℝ) :
   e.put p (e x)= e (p x) :=
 paste_on (e:=fun _:Unit => e) (fun _ _ _ _ _ => Subsingleton.elim _ _)
   (fun _ => p) () x
lemma put_off (e:Chart) (p:Line) {x:ℝ} (hx:x ∉ range e) :
   e.put p x= x:=by
 unfold put
 apply paste_off
 rintro ⟨_,a,rfl⟩
 exact hx ⟨a,rfl⟩
end Chart
def layer (S:Line) (b:Chart) (n:ℕ):=(Chart.whole (S ^ n)).comp b
def copies (S:Line) (b:Chart) (c:α→ Chart) (a:ℕ × α) :=
 (layer S b a.1).comp (c a.2)
@[simp] lemma layer_zero (S:Line) (b:Chart) (x:ℝ) :
   layer S b 0 x= b x:=by simp [layer]
lemma layer_step (S:Line) (b:Chart) (n:ℕ) (x:ℝ) :
   S (layer S b n x)= layer S b (n+1) x:=by
 simp only [layer,Chart.comp_apply,Chart.whole_apply,pow_succ']
 rfl
lemma copy_setup {c:α→ Chart} {t:β→ Chart} {S:Line} {b:Chart}
   (hc:Sepd c) (ht:Sepd t) (hw:Sepd (layer S b))
   (hS:∀ j x,S (t j x)= t j x) :
   Tower (copies S b c) t S where
 calls:=by
   rintro ⟨n,i⟩ ⟨m,j⟩ x y h
   change layer S b n (c i x)= layer S b m (c j y) at h
   have hn:=hw h
   subst m
   rw [hc ((layer S b n).inj h)]
 terminals:=ht
 apart:=by
   rintro ⟨n,i⟩ j x y h
   change layer S b n (c i x)= t j y at h
   have hh:=layer_step S b n (c i x)
   rw [h,hS] at hh
   exact Nat.succ_ne_self n (hw (hh.symm.trans h.symm))
 step:=fun n i x => layer_step S b n (c i x)
 quiet:=hS
def right:Line:=OrderIso.addRight (1:ℝ)
def small:Chart:=Chart.interval 0 1 (by norm_num)
def shift (D:Chart):=D.put right
lemma shifted (D:Chart) (n:ℕ) (x:ℝ) :
   layer (shift D) (D.comp small) n x= D (small x + n):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [← layer_step,ih,shift,Chart.put_on]
   change D (small x + n + 1)= _
   rw [Nat.cast_succ,add_assoc]
lemma shift_separated (D:Chart):Sepd (layer (shift D) (D.comp small)):=by
 intro n m x y h
 rw [shifted,shifted] at h
 have he:=D.inj h
 have hx:0 < small x∧small x < 1:=Chart.interval_mem _ _ _ x
 have hy:0 < small y∧small y < 1:=Chart.interval_mem _ _ _ y
 rcases lt_trichotomy n m with l | eq | g
 · have hn:(n:ℝ)+1 ≤ m:=by exact_mod_cast (show n+1 ≤ m by omega)
   linarith
 · exact eq
 · have hm:(m:ℝ)+1 ≤ n:=by exact_mod_cast (show m+1 ≤ n by omega)
   linarith
lemma make_tower {c:α→ Chart} {t:β→ Chart} (D:Chart)
   (hc:Sepd c) (ht:Sepd t) (hd:∀ j x,t j x ∉ range D) :
   Tower (copies (shift D) (D.comp small) c) t (shift D) :=
 copy_setup hc ht (shift_separated D) (fun j x => D.put_off _ (hd j x))
end
end K88.Rc
end

section
namespace K88.Rc
open Set
section
structure LiftRel where
 π:ℝ→ ℝ
 mono:Monotone π
 onto:Function.Surjective π
 maps:(ℝ→ ℝ)→ (ℝ→ ℝ)→ Prop
 proj:∀ {f g},maps f g→ ∀ x,π (g x)= f (π x)
 comp:∀ {f f' g g'},maps f f'→ maps g g'→ maps (f ∘ g) (f' ∘ g')
 unique:∀ {f g g'},maps f g→ maps f g'→ g= g'
namespace LiftRel
variable {α β:Type*} {L:LiftRel}
lemma agree {f g f' g':ℝ→ ℝ} (a:L.maps f f') (b:L.maps g g')
   (h:∀ x,f x= g x) (x:ℝ):f' x= g' x:=by
 have e:f= g:=funext h
 subst g
 exact congrFun (L.unique a b) x
lemma full {c d:Chart} (h:L.maps c d) (x:ℝ) :
   x∈ range d↔L.π x∈ range c:=by
 constructor
 · rintro ⟨y,rfl⟩
   exact ⟨L.π y,(L.proj h y).symm⟩
 · intro hx
   obtain ⟨y,hy⟩:=hx
   obtain ⟨a,ha⟩:∃ a,c a < c y:=by
     rcases c.sign with hc | hc
     · obtain ⟨a,ha⟩:=exists_lt y
       exact ⟨a,hc ha⟩
     · obtain ⟨a,ha⟩:=exists_gt y
       exact ⟨a,hc ha⟩
   obtain ⟨b,hb⟩:∃ b,c y < c b:=by
     rcases c.sign with hc | hc
     · obtain ⟨b,hb⟩:=exists_gt y
       exact ⟨b,hc hb⟩
     · obtain ⟨b,hb⟩:=exists_lt y
       exact ⟨b,hc hb⟩
   obtain ⟨u,rfl⟩:=L.onto a
   obtain ⟨v,rfl⟩:=L.onto b
   rw [← L.proj h,hy] at ha
   rw [← L.proj h,hy] at hb
   exact d.convex.out ⟨u,rfl⟩ ⟨v,rfl⟩
     ⟨le_of_not_gt (fun a => ha.not_ge (L.mono a.le)),
      le_of_not_gt (fun b => hb.not_ge (L.mono b.le))⟩
variable {e e':α→ Chart} {t t':β→ Chart}
lemma sep (he:∀ i,L.maps (e i) (e' i)) (a:Sepd e) :
   Sepd e':=by
 intro i j x y eq
 have h:=congrArg L.π eq
 rw [L.proj (he i),L.proj (he j)] at h
 exact a h
lemma setup (he:∀ i,L.maps (e i) (e' i))
   (ht:∀ j,L.maps (t j) (t' j)) (a:Setup e t):Setup e' t' where
 calls:=sep he a.calls
 terminals:=sep ht a.terminals
 apart i j x y eq:=by
   have h:=congrArg L.π eq
   rw [L.proj (he i),L.proj (ht j)] at h
   exact a.apart i j _ _ h
lemma slots (he:∀ i,L.maps (e i) (e' i))
   (ht:∀ j,L.maps (t j) (t' j)) (w:List α) (j:β) :
   L.maps (slot e t (w,j)) (slot e' t' (w,j)):=by
 induction w with
 | nil => exact ht j
 | cons i w ih =>
   have h:=L.comp (he i) ih
   exact h
lemma hit (he:∀ i,L.maps (e i) (e' i)) (x:ℝ) :
   Hit e' x↔Hit e (L.π x) :=
 exists_congr fun i => full (he i) x
variable {p p':β→ Line} {q q':Line}
lemma solution (he:∀ i,L.maps (e i) (e' i))
   (ht:∀ j,L.maps (t j) (t' j)) (hp:∀ j,L.maps (p j) (p' j))
   (hq:L.maps q q') (a:Solution e t p q):Solution e' t' p' q' where
 call i:=agree (L.comp hq (he i)) (L.comp (he i) hq) (a.call i)
 terminal j:=agree (L.comp hq (ht j)) (L.comp (ht j) (hp j)) (a.terminal j)
variable {E E':ℕ × α→ Chart} {S S' K K':Line}
lemma tower (he:∀ i,L.maps (E i) (E' i))
   (ht:∀ j,L.maps (t j) (t' j)) (hs:L.maps S S')
   (a:Tower E t S):Tower E' t' S' where
 toSetup:=setup he ht a.toSetup
 step n i:=agree (L.comp hs (he (n,i))) (he (n+1,i)) (a.step n i)
 quiet j:=agree (L.comp hs (ht j)) (ht j) (a.quiet j)
lemma stored (he:∀ i,L.maps (E i) (E' i))
   (ht:∀ j,L.maps (t j) (t' j)) (hp:∀ j,L.maps (p j) (p' j))
   (hq:L.maps q q') (hs:L.maps S S') (hk:L.maps K K')
   (a:Stored E t S p q K):Stored E' t' S' p' q' K' where
 toSolution:=solution he ht hp hq a.toSolution
 extract:=by
   have h:q * S= K * S * q:=by rw [← a.extract]; group
   have h':q' * S'= K' * S' * q':=by
     ext x
     exact agree (L.comp hq hs) (L.comp hk (L.comp hs hq))
       (fun y => DFunLike.congr_fun h y) x
   rw [h']
   group
 first i:=agree (L.comp hk (he (0,i))) (L.comp (he (0,i)) hq) (a.first i)
 high n i:=agree (L.comp hk (he (n+1,i))) (he (n+1,i)) (a.high n i)
 quiet j:=agree (L.comp hk (ht j)) (ht j) (a.quiet j)
end LiftRel
end
end K88.Rc
end

section
namespace K88
open History Rc Set L88.Recurrence L88.Baseline
section
structure Cover extends LiftRel where
 unit:maps id id
 germ:∀ {f g f' g':ℝ→ ℝ},maps f f'→ maps g g' →
   ∀ U:Set ℝ,IsOpen U→ EqOn f g U→ EqOn f' g' (π ⁻¹' U)
 shifts:∀ n:ℤ,maps (fun x => x + (n:ℝ) / 2) (fun x => x + (n:ℝ) / 2)
 flips:∀ n:ℤ,maps (fun x => (n:ℝ) / 2 - x) (fun x => (n:ℝ) / 2 - x)
 inverse:∀ {f g:Line},maps f g→ maps f.symm g.symm
namespace Cover
variable (L:Cover)
lemma continuous:Continuous L.π:=L.mono.continuous_of_surjective L.onto
lemma zero:L.π 0= 0:=by
 have e:=L.proj (L.flips 0) 0
 simp only [Int.cast_zero,zero_div,sub_zero,zero_sub] at e
 linarith
lemma half (n:ℤ):L.π ((n:ℝ) / 2)= (n:ℝ) / 2:=by
 simpa only [zero_add,L.zero] using L.proj (L.shifts n) 0
lemma bounded (x:ℝ):|L.π x - x| ≤ 1:=by
 let n:=⌊2*x⌋
 have hn:(n:ℝ) ≤ 2*x:=Int.floor_le _
 have hn':2*x < (n:ℝ)+1:=Int.lt_floor_add_one _
 have h:=L.mono (show (n:ℝ)/2 ≤ x by linarith)
 have k:=L.mono (show x ≤ ((↑(n+1:ℤ)):ℝ)/2 by push_cast; linarith)
 rw [L.half] at h k
 push_cast at k
 exact abs_le.mpr ⟨by linarith,by linarith⟩
variable {L} {f f':Line}
lemma rules (a:L.maps f f') (r:Rule ternary f):Rule ternary f':=by
 obtain ⟨D,hD,hd⟩:=r.bounded
 refine ⟨⟨D + 2,by linarith,?_⟩,?_⟩
 · intro x
   have h:=hd (L.π x)
   rw [← L.proj a] at h
   obtain ⟨a₁,a₂⟩:=abs_le.mp h
   obtain ⟨b₁,b₂⟩:=abs_le.mp (L.bounded x)
   obtain ⟨c₁,c₂⟩:=abs_le.mp (L.bounded (f' x))
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 intro M
 obtain ⟨n,hn⟩:=r.windows (M+2)
 refine ⟨n,?_⟩
 intro i j x hx
 let U:=Ioo ((i:ℝ)/2-(M+2)) ((i:ℝ)/2+(M+2))
 have hu (y:ℝ) (hy:y∈ U):|y - (i:ℝ)/2| ≤ M+2:=by
   change _ < y∧y < _ at hy
   exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
 have h:L.π x∈ U:=by
   obtain ⟨h₁,h₂⟩:=abs_le.mp hx
   obtain ⟨k₁,k₂⟩:=abs_le.mp (L.bounded x)
   exact ⟨by linarith,by linarith⟩
 constructor
 · intro e
   have k:=L.germ (L.comp a (L.shifts (j-i))) (L.comp (L.shifts (j-i)) a)
     U isOpen_Ioo (fun y hy => by
       simpa only [Function.comp_apply,Int.cast_sub] using (hn i j y (hu y hy)).1 e) (show x∈ L.π ⁻¹' U from h)
   simpa only [Function.comp_apply,Int.cast_sub] using k
 · intro e
   have k:=L.germ (L.comp a (L.flips (j+i))) (L.comp (L.flips (j+i)) a)
     U isOpen_Ioo (fun y hy => by
       simpa only [Function.comp_apply,Int.cast_add] using (hn i j y (hu y hy)).2 e) (show x∈ L.π ⁻¹' U from h)
   simpa only [Function.comp_apply,Int.cast_add] using k
variable {d:ℕ} {s t:Tuple d}
def Marks (L:Cover) (s t:Tuple d):Prop:=∀ i,L.maps (s i) (t i)
lemma Marks.signed_map (m:L.Marks s t) (i:Fin d × Bool) :
   L.maps (signed s i) (signed t i):=by
 rcases i with ⟨j,_|_⟩
 · exact L.inverse (f:=s j) (g:=t j) (m j)
 exact m j
lemma Marks.eval_map (m:L.Marks s t) (w:Word d):L.maps (⇑(eval s w:Line)) (⇑(eval t w:Line)):=by
 rw [apply_eval,apply_eval]
 induction w with
 | nil => exact L.unit
 | cons i w ih => have e:=L.comp (m.signed_map i) ih; exact e
def Marks.lift (m:L.Marks s t):Lift s t where
 π:=L.π
 mono:=L.mono
 onto:=L.onto
 letters i:=L.proj (m i)
 germs w v:=L.germ (m.eval_map w) (m.eval_map v)
lemma Marks.carries {α T:Type} {B B':Ports.Copies α T} {p p':T→ Line}
   (m:L.Marks s t) (i:Fin d)
   (hi:∀ a,L.maps (B.input a) (B'.input a))
   (ho:∀ a,L.maps (B.output a) (B'.output a))
   (he:∀ a,B'.place a= B.place a) (hp:∀ j,L.maps (p j) (p' j))
   (h:Ports.Carries B (s i) p):Ports.Carries B' (t i) p':=by
 intro a x
 rw [he]
 exact LiftRel.agree (L.comp (m i) (hi a)) (L.comp (ho a) (hp (B.place a))) (h a) x
end Cover
namespace Local
abbrev Law:=L88.Baseline.Rule ternary
variable {d:ℕ} {s:Tuple d}
lemma initial (A:Base.Alphabet) (i:Fin A.d):Law (Base.tuple A 1 i):=by
 obtain ⟨k,rfl⟩:=A.index.surjective i
 cases k with
 | none => rw [show A.index none= Base.extra A by rfl,Base.aux]; exact Rule.one _
 | some j => rw [Base.static]; exact A.law j
lemma signed_rule (h:∀ i,Law (s i)) (i:Fin d × Bool):Law (signed s i):=by
 unfold signed
 split
 · exact h _
 · exact (h _).inv
lemma eval_rule (h:∀ i,Law (s i)) (w:Word d):Law (eval s w):=by
 rw [apply_eval]
 exact Rule.eval (signed_rule h) w
lemma recurring (h:∀ i,Law (s i)) (w:Word d) (hm:eval s w≠1) :
   ∃ H:ℝ,0 < H∧L88.Barriers.Witnesses (signed s) w H:=by
 obtain ⟨x,hx⟩:∃ x,eval s w x≠x:=by
   by_contra! e
   exact hm (DFunLike.ext _ _ e)
 rw [apply_eval] at hx
 exact witnesses ternary_quasiPeriodic (signed_rule h) (w:=w) (x:=x) hx
end Local
end
end K88
end

section
namespace K88.Local
open Set L88.Recurrence L88.LocalRules L88.Selectors
open L88.Localized (Site chart I₀ Induces SuppIn Placed Sepd region chart_injective)
open L88.Baseline (placed_rule)
open Rc (Chart paste paste_off paste_on Hit)
section
def label (r:ℕ) (p:Site):=word ternary r (doubled p)
structure Sites where
 T:Set Site
 nonempty:T.Nonempty
 radius:ℕ
 rule:WindowRule ternary radius T
 sep:Sepd T I₀
variable {C:Sites} {β:Type*}
def Regular (u:C.T→ β):Prop :=
 ∃ r:ℕ,∀ p q:C.T,label r p= label r q→ u p= u q
lemma Regular.const (b:β):Regular (C:=C) (fun _ => b):=⟨0,fun _ _ _ => rfl⟩
lemma Regular.map {γ:Type*} {u:C.T→ β} (hu:Regular (C:=C) u) (f:β→ γ) :
   Regular (C:=C) (fun p => f (u p)):=by
 obtain ⟨r,h⟩:=hu
 exact ⟨r,fun p q he => congrArg f (h p q he)⟩
lemma Regular.zip {γ δ:Type*} {u:C.T→ β} {v:C.T→ γ}
   (hu:Regular (C:=C) u) (hv:Regular (C:=C) v) (f:β→ γ→ δ) :
   Regular (C:=C) (fun p => f (u p) (v p)):=by
 obtain ⟨r,h⟩:=hu
 obtain ⟨s,k⟩:=hv
 refine ⟨max r s,?_⟩
 intro p q e
 change f (u p) (v p)= f (u q) (v q)
 rw [h p q (word_shrink e (le_max_left _ _)),k p q (word_shrink e (le_max_right _ _))]
def Uses (C:Sites) (u:C.T→ Line) (g:Line):Prop :=
 (∀ p:C.T,Induces I₀ p (u p) g)∧SuppIn (region C.T I₀) g
lemma Uses.unique {u:C.T→ Line} {g g':Line} (a:Uses C u g) (b:Uses C u g') :
   g= g':=by
 ext x
 by_cases h:x∈ region C.T I₀
 · obtain ⟨p,hp,t,ht,rfl⟩:=h
   rw [a.1 ⟨p,hp⟩ t ht,b.1 ⟨p,hp⟩ t ht]
 rw [a.2 _ h,b.2 _ h]
lemma generate {u:C.T→ Line} (hu:Regular (C:=C) u) (hs:∀ p,SuppIn I₀ (u p)) :
   ∃ g,Uses C u g∧Law g:=by
 classical
 obtain ⟨r,hr⟩:=hu
 letI:=Fintype.ofFinite (Window r)
 have part (P:Finset (Window r)) :
     ∃ g:Line,Law g∧SuppIn (region C.T I₀) g∧∀ p:C.T,∀ x∈ I₀,
       g (chart p x)= chart p (if label r p∈ P then u p x else x):=by
   induction P using Finset.induction_on with
   | empty =>
     refine ⟨1,L88.Baseline.Rule.one _,SuppIn.one _,?_⟩
     intro p x hx
     simp
   | @insert a P ha ih =>
     obtain ⟨g,hg,sg,eg⟩:=ih
     by_cases hex:∃ p:C.T,label r p= a
     · obtain ⟨z,hz⟩:=hex
       let T:={p:Site | p∈ C.T∧label r p= a}
       have sub:T⊆ C.T:=fun _ h => h.1
       have rule:WindowRule ternary (max C.radius r) T:=by
         intro p q e
         have e₁:=C.rule p q (word_shrink e (le_max_left _ _))
         have e₂:label r p= label r q:=word_shrink e (le_max_right _ _)
         change (_∧label r p= a)↔(_∧label r q= a)
         rw [e₁,e₂]
       obtain ⟨f,hf⟩:=exists_placed (C.sep.mono sub) (hs z)
       refine ⟨g*f,hg.mul (placed_rule rule hf),sg.mul (fun x hx => hf.outside x ?_),?_⟩
       · rintro ⟨p,hp,t,ht,e⟩
         exact hx ⟨p,sub hp,t,ht,e⟩
       intro p x hx
       change g (f (chart p x))= _
       by_cases h:label r p= a
       · have ht:(p:Site)∈ T:=⟨p.property,h⟩
         rw [hf.inside p ht x hx,eg p _ ((hs z).maps hx),hr p z (h.trans hz.symm)]
         simp [h,ha]
       have hoff:chart p x ∉ region T I₀:=by
         rintro ⟨q,hq,y,hy,e⟩
         have he:=C.sep q (sub hq) p p.property y hy x hx e
         exact h ((congrArg (label r) he.symm).trans hq.2)
       rw [hf.outside _ hoff,eg p x hx]
       simp [h]
     · refine ⟨g,hg,sg,?_⟩
       intro p x hx
       have hn:label r p≠a:=fun h => hex ⟨p,h⟩
       rw [eg p x hx]
       simp [hn]
 obtain ⟨g,hg,sg,eg⟩:=part Finset.univ
 exact ⟨g,⟨fun p x hx => by simpa using eg p x hx,sg⟩,hg⟩
lemma Uses.law {u:C.T→ Line} {g:Line} (h:Uses C u g)
   (hu:Regular (C:=C) u) (hs:∀ p,SuppIn I₀ (u p)):Law g:=by
 obtain ⟨g',h',hl⟩:=generate hu hs
 rwa [h.unique h']
def pose (p:Site):Chart where
 fn:=chart p
 sign:=by
   cases h:p.2
   · right
     intro x y e
     simp [chart,h,e] <;> linarith
   · left
     intro x y e
     simp [chart,h,e] <;> linarith
 cont:=by
   unfold chart
   cases h:p.2 <;> simp <;> fun_prop
lemma pose_map (L:Cover) (p:Site):L.maps (pose p) (pose p):=by
 rcases p with ⟨i,_|_⟩
 · have h:=L.flips (2*i)
   change L.maps (fun x => (i:ℝ) + -x) (fun x => (i:ℝ) + -x)
   simpa [chart,sub_eq_add_neg] using h
 · have h:=L.shifts (2*i)
   change L.maps (fun x => (i:ℝ) + x) (fun x => (i:ℝ) + x)
   simpa [chart,add_comm] using h
variable {α:Type}
structure Pattern (α:Type) where
 c:α→ Chart
 sep:Rc.Sepd c
 inside:∀ i x,c i x∈ I₀
namespace Pattern
variable (a:Pattern α)
def boxes (C:Sites) (a:Pattern α) (k:C.T × α):=(pose k.1).comp (a.c k.2)
lemma apart (C:Sites):Rc.Sepd (boxes C a):=by
 rintro ⟨p,i⟩ ⟨q,j⟩ x y e
 change chart p (a.c i x)= chart q (a.c j y) at e
 have h:p= q:=Subtype.ext (C.sep _ p.property _ q.property _ (a.inside i x) _ (a.inside j y) e)
 subst q
 exact Prod.ext rfl (a.sep (chart_injective p e))
def distributed (C:Sites) (u:C.T→ Line):=paste (a.apart C) (fun k => u k.1)
def within (v:Line):=paste a.sep (fun _ => v)
lemma within_support (v:Line):SuppIn I₀ (a.within v):=by
 intro x hx
 apply paste_off
 rintro ⟨i,y,rfl⟩
 exact hx (a.inside i y)
lemma distribution (C:Sites) (u:C.T→ Line) :
   Uses C (fun p => a.within (u p)) (a.distributed C u):=by
 constructor
 · intro p x hx
   by_cases h:Hit a.c x
   · obtain ⟨i,y,rfl⟩:=h
     exact (paste_on (a.apart C) (fun k => u k.1) (p,i) y).trans
       (congrArg (chart p) (paste_on a.sep (fun _ => u p) i y).symm)
   change _= chart p (paste a.sep (fun _ => u p) x)
   rw [paste_off a.sep _ h]
   apply paste_off
   rintro ⟨⟨q,j⟩,y,e⟩
   change chart q (a.c j y)= chart p x at e
   have eq:q= p:=Subtype.ext (C.sep _ q.property _ p.property _ (a.inside j y) _ hx e)
   subst q
   exact h ⟨j,y,chart_injective p e⟩
 · intro x hx
   apply paste_off
   rintro ⟨⟨q,j⟩,y,e⟩
   exact hx ⟨_,q.property,_,a.inside j y,e⟩
lemma local_update {u:C.T→ Line} (h:Regular (C:=C) u):Law (a.distributed C u) :=
 (a.distribution C u).law (h.map a.within) (fun p => a.within_support (u p))
def ports (C:Sites) (a b:Pattern α):Ports.Copies (C.T × α) C.T where
 input:=boxes C a
 output:=boxes C b
 place:=Prod.fst
 ins:=a.apart C
 outs:=b.apart C
lemma change_law {u v:C.T→ Line} {g:Line} (b:Pattern α) (h:Law g)
   (hu:Regular (C:=C) u) (hv:Regular (C:=C) v) :
   Law (Ports.modify (ports C a b) g u v) :=
 (b.local_update (C:=C) (hv.zip hu (fun x y => x * y⁻¹))).mul h
end Pattern
end
end K88.Local
end

section
namespace K88
open Rc Set
structure Register where
 charts:Set Chart
 lines:Set Line
 small:charts.Countable
 few:lines.Countable
def Register.Lifted (G:Register) (L:Cover) :=
 (∀ c∈ G.charts,∃ d:Chart,L.maps c d)∧(∀ f∈ G.lines,∃ g:Line,L.maps f g)
end K88
end

section
namespace K88
open History Local Set Rc
open L88.Recurrence L88.LocalRules
open L88.Localized (Site chart I₀)
section
namespace Arena
variable {A:Base.Alphabet} {C:Sites} {α:Type}
def source (A:Base.Alphabet) (s:Tuple A.d):=Function.update s (Base.extra A) 1
structure Model (A:Base.Alphabet) where
 s:Tuple A.d
 π:ℝ→ ℝ
 grid:∀ p x,π (chart p x)= chart p (π x)
 static:∃ p:Lift (Base.tuple A 1) (source A s),p.π= π
 rules:∀ i,Law (s i)
namespace Model
lemma above_base (m:Model A):Base.Over A m.s m.π:=by
 obtain ⟨p,hp⟩:=m.static
 rw [← hp]
 refine ⟨p.onto,p.mono,?_⟩
 intro i hi x
 simpa only [source,Function.update_of_ne hi] using p.letters i x
def start (A:Base.Alphabet):Model A where
 s:=Base.tuple A 1
 π:=id
 grid _ _:=rfl
 static:=by
   have e:source A (Base.tuple A 1)= Base.tuple A 1:=by
     funext i
     by_cases h:i= Base.extra A
     · subst i; simp [source,Base.aux]
     simp [source,h]
   rw [e]
   exact ⟨⟨⟨id,Function.surjective_id,monotone_id,fun _ _ => rfl⟩,fun _ _ _ _ h => h⟩,rfl⟩
 rules:=initial A
def patch (m:Model A) (a:Line) (ha:Law a):Model A where
 s:=Function.update m.s (Base.extra A) a
 π:=m.π
 grid:=m.grid
 static:=by
   have e:source A (Function.update m.s (Base.extra A) a)= source A m.s:=by
     funext i
     by_cases h:i= Base.extra A <;> simp [source,h]
   rw [e]
   exact m.static
 rules i:=by
   by_cases h:i= Base.extra A
   · subst i; simpa using ha
   simpa [h] using m.rules i
def lift (m:Model A) (L:Cover) (t:Tuple A.d) (ht:L.Marks m.s t):Model A where
 s:=t
 π:=m.π ∘ L.π
 grid p x:=(congrArg m.π (L.proj (pose_map L p) x)).trans (m.grid p (L.π x))
 rules i:=Cover.rules (f:=m.s i) (f':=t i) (ht i) (m.rules i)
 static:=by
   obtain ⟨p,hp⟩:=m.static
   have hs:L.Marks (source A m.s) (source A t):=by
     intro i
     by_cases h:i= Base.extra A
     · subst i
       simp only [source,Function.update_self]
       exact L.unit
     simp only [source,Function.update_of_ne h]
     exact ht _
   let q:=hs.lift
   refine ⟨⟨⟨p.π ∘ q.π,p.onto.comp q.onto,p.mono.comp q.mono,?_⟩,?_⟩,?_⟩
   · intro i x
     exact (congrArg p.π (q.letters i x)).trans (p.letters i (q.π x))
   · intro w v U hU e
     exact q.germs w v _ (hU.preimage (p.mono.continuous_of_surjective p.onto)) (p.germs _ _ _ hU e)
   · change p.π ∘ q.π= _
     rw [hp]; rfl
end Model
structure State (A:Base.Alphabet) (C:Sites) (α:Type) where
 m:Model A
 a:Pattern α
 b:Pattern α
 port:Chart
 port_range:range port= m.π ⁻¹' Ioo 0 1
 value:C.T→ Line
 regular:Regular (C:=C) value
 carries:Ports.Carries (Pattern.ports C a b) (m.s (Base.extra A)) value
namespace State
def read (z:State A C α) (w:Word A.d):Prop :=
 ∀ p:C.T,∀ x,eval z.m.s w (chart p (z.port x))= chart p (z.port (z.value p x))
def change (z:State A C α) (v:C.T→ Line) (hv:Regular (C:=C) v):State A C α where
 m:=z.m.patch (Ports.modify (Pattern.ports C z.a z.b) (z.m.s (Base.extra A)) z.value v)
   (z.a.change_law z.b (z.m.rules _) z.regular hv)
 a:=z.a
 b:=z.b
 port:=z.port
 port_range:=z.port_range
 value:=v
 regular:=hv
 carries:=by
   simp only [Model.patch,Function.update_self]
   exact z.carries.changed v
structure Above (L:Cover) (z y:State A C α):Prop where
 marks:L.Marks z.m.s y.m.s
 denom:y.m.π= z.m.π ∘ L.π
 input:∀ i,L.maps (z.a.c i) (y.a.c i)
 output:∀ i,L.maps (z.b.c i) (y.b.c i)
 port_map:L.maps z.port y.port
 profile:∀ p,L.maps (z.value p) (y.value p)
lemma Above.read {L:Cover} {z y:State A C α} (e:Above L z y)
   {w:Word A.d} (h:z.read w):y.read w:=by
 intro p x
 have hm:=L.comp (pose_map L p) e.port_map
 exact LiftRel.agree (L.comp (e.marks.eval_map w) hm) (L.comp hm (e.profile p)) (h p) x
def reserve (z:State A C α) [Countable α]:Register where
 charts:=insert z.port (range z.a.c ∪ range z.b.c)
 lines:=range z.m.s ∪ range z.value
 small:=((countable_range _).union (countable_range _)).insert _
 few:=(countable_range _).union (countable_range _)
end State
lemma inside_up {L:Cover} {b:ℝ} (h:L.π b∈ I₀):b∈ I₀:=by
 have h₁:L.π (-2)= -2:=by convert L.half (-4) using 1 <;> norm_num
 have h₂:L.π 2= 2:=by convert L.half 4 using 1 <;> norm_num
 exact ⟨lt_of_not_ge (fun hb => h.1.not_ge ((L.mono hb).trans_eq h₁)),
   lt_of_not_ge (fun hb => h.2.not_ge (h₂.symm.trans_le (L.mono hb)))⟩
def raised {L:Cover} {a:Pattern α} {c:α→ Chart}
   (e:∀ i,L.maps (a.c i) (c i)):Pattern α where
 c:=c
 sep:=LiftRel.sep e a.sep
 inside i x:=inside_up (L:=L) (b:=c i x) (by rw [L.proj (e i)]; exact a.inside _ _)
lemma State.enlarge [Countable α] (z:State A C α) (L:Cover)
   (h:z.reserve.Lifted L):∃ y:State A C α,State.Above L z y:=by
 choose t ht using fun i => h.2 (z.m.s i) (Or.inl ⟨i,rfl⟩)
 choose v hv using fun p => h.2 (z.value p) (Or.inr ⟨p,rfl⟩)
 have marks:L.Marks z.m.s t:=ht
 obtain ⟨ch,hch⟩:=h.1 z.port (mem_insert _ _)
 choose j ej using fun i => h.1 (z.a.c i) (mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
 choose k ek using fun i => h.1 (z.b.c i) (mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))
 let a:=raised (L:=L) (a:=z.a) ej
 let b:=raised (L:=L) (a:=z.b) ek
 have hc:range ch= (z.m.π ∘ L.π) ⁻¹' Ioo 0 1:=by
   ext x
   rw [LiftRel.full hch,z.port_range]
   rfl
 have hr:Regular (C:=C) v:=by
   obtain ⟨r,e⟩:=z.regular
   refine ⟨r,?_⟩
   intro p q hq
   have t₁:=hv p
   rw [e p q hq] at t₁
   exact DFunLike.ext _ _ (congrFun (L.unique t₁ (hv q)))
 have hCarries:Ports.Carries (Pattern.ports C a b) (t (Base.extra A)) v :=
   marks.carries (Base.extra A) (B:=Pattern.ports C z.a z.b)
     (fun i => by have e:=L.comp (pose_map L i.1) (ej i.2); exact e)
     (fun i => by have e:=L.comp (pose_map L i.1) (ek i.2); exact e)
     (fun _ => rfl) hv z.carries
 exact ⟨⟨z.m.lift L t marks,a,b,ch,hc,v,hr,hCarries⟩,marks,rfl,ej,ek,hch,hv⟩
structure Stage (A:Base.Alphabet) where
 C:Sites
 α:Type
 small:Countable α
 access:Word A.d
 states:Set (State A C α)
 live:states.Nonempty
 reads:∀ z∈ states,z.read access
 choose:∀ z∈ states,∀ (v:C.T→ Line) (e:Regular (C:=C) v),z.change v e∈ states
 lifts:∀ z∈ states,∃ G:Register,∀ L:Cover,G.Lifted L →
   ∃ y∈ states,State.Above L z y
namespace Stage
def tuples (B:Stage A):=(fun z:State A B.C B.α => z.m.s) '' B.states
lemma marked (B:Stage A) (s:Tuple A.d) (hs:s∈ B.tuples) :
   s (Base.ref A)≠1:=by
 obtain ⟨z,_,rfl⟩:=hs
 exact Base.over_marked A z.m.above_base
def locationsAt (A:Base.Alphabet):Sites where
 T:=locations ternary (label A.r (0,true))
 nonempty:=⟨(0,true),rfl⟩
 radius:=A.r
 rule:=by
   intro p q e
   change (_= label A.r (0,true))↔(_= label A.r (0,true))
   rw [e]
 sep:=separated_atom A.spaced _
def startPattern:Pattern Unit where
 c _:=Chart.interval 0 1 zero_lt_one
 sep:=fun _ _ _ _ _ => Subsingleton.elim _ _
 inside _ x:=by
   obtain ⟨a,b⟩:=Chart.interval_mem 0 1 zero_lt_one x
   exact ⟨lt_trans (by norm_num:(-2:ℝ) < 0) a,lt_trans b (by norm_num:(1:ℝ) < 2)⟩
def beginAt (A:Base.Alphabet):State A (locationsAt A) Unit where
 m:=Model.start A
 a:=startPattern
 b:=startPattern
 port:=Chart.interval 0 1 zero_lt_one
 port_range:=Chart.interval_range _ _ _
 value _:=1
 regular:=Regular.const _
 carries:=by
   intro i x
   simp only [Model.start,Base.aux]
   rfl
def beginSet (A:Base.Alphabet):={z:State A (locationsAt A) Unit |
 z.a.c ()= z.port∧z.b.c ()= z.port}
def init (A:Base.Alphabet):Stage A where
 C:=locationsAt A
 α:=Unit
 small:=inferInstance
 access:=[(Base.extra A,true)]
 states:=beginSet A
 live:=⟨beginAt A,rfl,rfl⟩
 reads:=by
   intro z hz p x
   obtain ⟨ha,hb⟩:=hz
   have h:=z.carries (p,()) x
   change z.m.s _ (chart p (z.a.c () x))= chart p (z.b.c () (z.value p x)) at h
   rw [ha,hb] at h
   simpa only [eval,FreeGroup.lift_mk,Bool.cond_true,List.map_singleton,List.prod_singleton] using h
 choose:=fun _ hz _ _ => hz
 lifts:=by
   intro z hz
   refine ⟨z.reserve,?_⟩
   intro L hL
   obtain ⟨y,hy⟩:=z.enlarge L hL
   refine ⟨y,?_,hy⟩
   obtain ⟨ha,hb⟩:=hz
   have i:=hy.input ()
   have o:=hy.output ()
   rw [ha] at i
   rw [hb] at o
   have ext {a b:Chart} (e:a.fn= b.fn):a= b:=by
     cases a; cases b; cases e; rfl
   exact ⟨ext (L.unique i hy.port_map),ext (L.unique o hy.port_map)⟩
end Stage
open Assembly
def atlas (A:Base.Alphabet):Atlas A where
 places:=range (Stage.tuples (A:=A))
 init:=⟨(Stage.init A).tuples,⟨_,rfl⟩,Stage.beginAt A,⟨rfl,rfl⟩,rfl⟩
 inhabited:=by
   rintro _ ⟨B,rfl⟩
   obtain ⟨z,hz⟩:=B.live
   exact ⟨_,z,hz,rfl⟩
 descends:=by
   rintro _ ⟨B,rfl⟩ _ ⟨z,hz,rfl⟩
   exact ⟨_,z.m.above_base⟩
def Install (A:Base.Alphabet):Prop :=
 ∀ (B:Stage A) (z:State A B.C B.α),z∈ B.states →
   ∀ w:Word A.d,(∃ H:ℝ,0 < H∧L88.Barriers.Witnesses (signed z.m.s) w H) →
       ∃ D:Stage A,Nonempty (Placement B.tuples D.tuples (Base.ref A) w)
lemma answer (doStep:Install A):Question:=by
 apply Assembly.answer_of_placement A (atlas A)
 rintro _ ⟨B,rfl⟩ w _ ⟨z,hz,rfl⟩ hm
 obtain ⟨D,t⟩:=doStep B z hz w (Local.recurring z.m.rules w hm)
 exact ⟨_,⟨D,rfl⟩,t⟩
end Arena
end
end K88
end

section
namespace K88.Local
open Set L88.Recurrence L88.LocalRules L88.Selectors
open L88.Localized (Site chart I₀ shift shift_cancel separated_I₀)
section
variable {r:ℕ}
lemma copied {p:Site} {k:ℤ} (h:Straight ternary r (2*p.1) (2*k)) :
   label r p= label r (k,p.2):=by
 rcases p with ⟨j,b⟩
 cases b
 · refine word_eq.mpr ⟨h.1,?_⟩
   intro i hi
   change (!ternary (2*j-i))= (!ternary (2*k-i))
   simpa only [sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))
 exact straight_iff_frontWord.mp h
lemma copies (r:ℕ) (p:Site) :
   Syndetic (fun k => label r p= label r (k,p.2)):=by
 obtain ⟨B,b,h⟩:=ternary_quasiPeriodic.copies r (2*p.1)
 refine ⟨B,b,?_⟩
 intro a
 obtain ⟨m,hm,km,e⟩:=h (2*a)
 have mp:=e.1
 refine ⟨m/2,by omega,by omega,copied ?_⟩
 rwa [show 2*(m/2)=m by omega]
lemma shifted_label {p q:Site} {k:ℤ} {s:ℕ} (h:label r p= label r q)
   (hk:2*k.natAbs + s ≤ r):label s (shift k p)= label s (shift k q):=by
 unfold label
 rw [doubled_shift,doubled_shift]
 exact word_move h hk
def Wide (T:Set Site) (D:ℤ):Prop :=
 ∀ p∈ T,∀ q∈ T,p≠q→ p.1+D < q.1 ∨ q.1+D < p.1
def shifted (T:Set Site) (k:ℤ):Set Site:={p | shift (-k) p∈ T}
lemma mem_shifted {p:Site} {T:Set Site} (k:ℤ):shift k p∈ shifted T k↔p∈ T:=by
 have h:=shift_cancel p (-k)
 rw [neg_neg] at h
 change shift (-k) (shift k p)∈ T↔_
 rw [h]
lemma shift_bound (p:Site) (k:ℤ) :
   p.1-k.natAbs ≤ (shift k p).1∧(shift k p).1 ≤ p.1+k.natAbs:=by
 unfold shift
 split <;> simp only <;> omega
lemma shifted_rule {T:Set Site} (hr:WindowRule ternary r T) (k:ℤ) :
   WindowRule ternary (2*k.natAbs + r) (shifted T k):=by
 intro p q e
 exact hr _ _ (shifted_label (k:=-k) e (by omega))
lemma shifted_wide {T:Set Site} {D:ℤ} (h:Wide T D) (k:ℤ) :
   Wide (shifted T k) (D-2*k.natAbs):=by
 intro p hp q hq ne
 have nh:shift (-k) p≠shift (-k) q:=fun eq =>
   ne ((shift_cancel p k).symm.trans ((congrArg (shift k) eq).trans (shift_cancel q k)))
 have a:=shift_bound p (-k)
 have b:=shift_bound q (-k)
 rcases h _ hp _ hq nh with u|u <;> omega
lemma far_atom (D:ℤ) (r₀:ℕ) :
   ∃ r ≥ r₀,∀ p,Wide (locations ternary (label r p)) D:=by
 obtain ⟨n,_,_,hn⟩:=basic_partition ternary_quasiPeriodic (2*D.natAbs+1)
 refine ⟨max n r₀,le_max_right _ _,?_⟩
 intro p a ha b hb ne
 have eq:label (max n r₀) a= label (max n r₀) b:=Eq.trans ha (Eq.symm hb)
 by_contra! h
 apply ne
 apply doubled_injective
 apply hn _ _ (word_shrink eq (le_max_left _ _))
 change (2*a.1-2*b.1).natAbs ≤ _
 omega
lemma far_return (C:Sites) (p:C.T) (D:ℤ) :
   ∃ k > D,shift k p∈ C.T:=by
 obtain ⟨B,_,e⟩:=copies C.radius p
 by_cases hp:p.val.2= true
 · obtain ⟨n,h,_,hn⟩:=e (p.val.1+D+1)
   refine ⟨n-p.val.1,by omega,?_⟩
   have eq:shift (n-p.val.1) p= (n,p.val.2):=by simp [shift,hp]
   rw [eq]
   exact (C.rule _ _ hn).mp p.property
 obtain ⟨n,_,h,hn⟩:=e (p.val.1-D-B)
 refine ⟨p.val.1-n,by omega,?_⟩
 have eq:shift (p.val.1-n) p= (n,p.val.2):=by simp [shift,hp]
 rw [eq]
 exact (C.rule _ _ hn).mp p.property
structure Pair (C:Sites) (D:ℤ) (r₀:ℕ) where
 U:Sites
 V:Sites
 k:ℤ
 far:D < k
 offset:V.T= shifted U.T k
 subU:U.T⊆ C.T
 subV:V.T⊆ C.T
 wide:Wide U.T (10*k)
 matchU:∀ p∈ U.T,∀ q∈ U.T,label r₀ p= label r₀ q
 matchV:∀ p∈ V.T,∀ q∈ V.T,label r₀ p= label r₀ q
lemma paired (C:Sites) (D:ℤ) (hD:4 ≤ D) (r₀:ℕ) :
   Nonempty (Pair C D r₀):=by
 obtain ⟨p,hp⟩:=C.nonempty
 obtain ⟨k,hk,kv⟩:=far_return C ⟨p,hp⟩ D
 obtain ⟨r,h₀,hr⟩:=far_atom (10*k) (2*k.natAbs + C.radius + r₀)
 let T:=locations ternary (label r p)
 have hw:Wide T (10*k):=hr p
 have ct:WindowRule ternary r T:=by
   intro q j e
   change (label r q= label r p)↔(label r j= label r p)
   exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩
 have pv:shift k p∈ shifted T k:=(mem_shifted k).mpr (show p∈ T from rfl)
 have wv:=shifted_wide hw k
 have occ {q:Site} (h:q∈ T):label r p= label r q:=Eq.symm h
 have occ' {q:Site} (h:q∈ shifted T k) {s:ℕ} (hs:2*k.natAbs+s ≤ r) :
     label s (shift k p)= label s q:=by
   have e:=shifted_label (occ (q:=shift (-k) q) h) hs
   rwa [shift_cancel] at e
 let U:Sites:=⟨T,⟨p,rfl⟩,r,ct,separated_I₀ (fun a ha b hb e => by
   have:=hw a ha b hb e
   omega)⟩
 let V:Sites:=⟨shifted T k,⟨_,pv⟩,_,shifted_rule ct k,separated_I₀ (fun a ha b hb e => by
   have:=wv a ha b hb e
   omega)⟩
 refine ⟨⟨U,V,k,hk,rfl,?_,?_,hw,?_,?_⟩⟩
 · exact fun _ h => (C.rule _ _ (word_shrink (occ h) (by omega:C.radius ≤ r))).mp hp
 · exact fun _ h => (C.rule _ _ (occ' h (by omega:2*k.natAbs+C.radius ≤ r))).mp kv
 · intro a ha b hb
   exact word_shrink ((occ ha).symm.trans (occ hb)) (by omega)
 · intro a ha b hb
   exact (occ' ha (by omega:2*k.natAbs+r₀ ≤ r)).symm.trans (occ' hb (by omega))
end
end K88.Local
end

section
namespace K88.Trp
open Set
open L88.Localized (SuppIn Site chart Placed Sepd region)
section
abbrev Line:=ℝ ≃o ℝ
section Pasting
variable {ι:Type*} {D:ι→ Set ℝ} {f:ι→ Line}
def action (D:ι→ Set ℝ) (f:ι→ Line) (x:ℝ):ℝ:=by
 classical
 exact if h:∃ i,x∈ D i then f h.choose x else x
lemma action_on (hd:Pairwise (fun i j => Disjoint (D i) (D j)))
   (f:ι→ Line) (i:ι) {x:ℝ} (hx:x∈ D i):action D f x= f i x:=by
 have h:∃ j,x∈ D j:=⟨i,hx⟩
 have hi:h.choose= i:=by
   by_contra ne
   exact Set.disjoint_left.mp (hd ne) h.choose_spec hx
 rw [action,dif_pos h,hi]
lemma action_off (f:ι→ Line) {x:ℝ} (hx:¬ ∃ i,x∈ D i) :
   action D f x= x:=by rw [action,dif_neg hx]
lemma action_strict (hd:Pairwise (fun i j => Disjoint (D i) (D j)))
   (hs:∀ i,SuppIn (D i) (f i)):StrictMono (action D f):=by
 intro x y hxy
 by_cases hx:∃ i,x∈ D i
 · obtain ⟨i,hx⟩:=hx
   rw [action_on hd f i hx]
   by_cases hy:y∈ D i
   · rw [action_on hd f i hy]
     exact (f i).strictMono hxy
   by_cases hz:∃ j,y∈ D j
   · obtain ⟨j,hj⟩:=hz
     have ne:i≠j:=fun e => hy (e.symm ▸ hj)
     have n:f i x ∉ D j:=Set.disjoint_left.mp (hd ne) ((hs i).maps hx)
     have h:f j (f i x) < f j (f i y):=(f j).strictMono ((f i).strictMono hxy)
     rw [hs j _ n,hs i y hy] at h
     rw [action_on hd f j hj]
     exact h
   rw [action_off f hz]
   exact ((f i).strictMono hxy).trans_le (hs i y hy).le
 rw [action_off f hx]
 by_cases hy:∃ j,y∈ D j
 · obtain ⟨j,hy⟩:=hy
   rw [action_on hd f j hy]
   exact (hs j x (fun h => hx ⟨j,h⟩)).symm.le.trans_lt ((f j).strictMono hxy)
 rw [action_off f hy]
 exact hxy
lemma action_onto (hd:Pairwise (fun i j => Disjoint (D i) (D j)))
   (hs:∀ i,SuppIn (D i) (f i)):Function.Surjective (action D f):=by
 intro y
 by_cases hy:∃ i,y∈ D i
 · obtain ⟨i,hy⟩:=hy
   exact ⟨(f i).symm y,(action_on hd f i ((hs i).inv.maps hy)).trans
     ((f i).apply_symm_apply y)⟩
 exact ⟨y,action_off f hy⟩
def paste (hd:Pairwise (fun i j => Disjoint (D i) (D j)))
   (hs:∀ i,SuppIn (D i) (f i)):Line :=
 StrictMono.orderIsoOfSurjective _ (action_strict hd hs) (action_onto hd hs)
lemma paste_on (hd:Pairwise (fun i j => Disjoint (D i) (D j)))
   (hs:∀ i,SuppIn (D i) (f i)) (i:ι) {x:ℝ} (hx:x∈ D i) :
   paste hd hs x= f i x:=action_on hd f i hx
lemma paste_off (hd:Pairwise (fun i j => Disjoint (D i) (D j)))
   (hs:∀ i,SuppIn (D i) (f i)) {x:ℝ} (hx:¬ ∃ i,x∈ D i) :
   paste hd hs x= x:=action_off f hx
end Pasting
variable {Z I L:Set ℝ} {S h W C R:Line}
lemma supported_mono (hh:SuppIn I h) (hi:I⊆ L):SuppIn L h :=
 fun x hx => hh x (fun e => hx (hi e))
lemma supported_conj (hh:SuppIn I h) (hc:MapsTo C I Z) :
   SuppIn Z (C * h * C⁻¹):=by
 intro x hx
 have hn:C.symm x ∉ I:=fun e => hx (by simpa using hc e)
 change C (h (C.symm x))= x
 rw [hh _ hn,C.apply_symm_apply]
def level (S:Line) (Z:Set ℝ) (n:ℕ):=(S ^ n) '' Z
def Wanders (S:Line) (Z:Set ℝ):Prop :=
 Pairwise fun n m => Disjoint (level S Z n) (level S Z m)
lemma pow_next (S:Line) (n:ℕ) (x:ℝ) :
   (S ^ (n+1)) x= S ((S ^ n) x):=by rw [pow_succ']; rfl
lemma level_supp (S:Line) (hh:SuppIn Z h) (n:ℕ) :
   SuppIn (level S Z n) ((S ^ n) * h * (S ^ n)⁻¹) :=
 supported_conj hh (fun x hx => ⟨x,hx,rfl⟩)
def stack (hw:Wanders S Z) (hh:SuppIn Z h):Line :=
 paste hw (level_supp S hh)
lemma stack_on (hw:Wanders S Z) (hh:SuppIn Z h) (n:ℕ)
   {x:ℝ} (hx:x∈ Z):stack hw hh ((S ^ n) x)= (S ^ n) (h x):=by
 rw [stack,paste_on hw (level_supp S hh) n ⟨x,hx,rfl⟩]
 change (S ^ n) (h ((S ^ n).symm ((S ^ n) x)))= _
 rw [OrderIso.symm_apply_apply]
lemma stack_off (hw:Wanders S Z) (hh:SuppIn Z h)
   {x:ℝ} (hx:¬ ∃ n,x∈ level S Z n):stack hw hh x= x :=
 paste_off hw (level_supp S hh) hx
lemma stack_supported (hw:Wanders S Z) (hh:SuppIn Z h)
   (hz:Z⊆ I) (hs:SuppIn I S):SuppIn I (stack hw hh):=by
 intro x hx
 apply stack_off
 rintro ⟨n,y,hy,rfl⟩
 apply hx
 clear hx
 induction n with
 | zero => rw [pow_zero]; exact hz hy
 | succ n ih => rw [pow_next]; exact hs.maps ih
lemma stack_equation (hw:Wanders S Z) (hh:SuppIn Z h) :
   stack hw hh * S= h * S * stack hw hh:=by
 apply DFunLike.ext
 intro x
 change stack hw hh (S x)= h (S (stack hw hh x))
 by_cases hx:∃ n,x∈ level S Z n
 · obtain ⟨n,y,hy,rfl⟩:=hx
   rw [stack_on hw hh n hy,← pow_next,← pow_next,stack_on hw hh (n+1) hy]
   apply Eq.symm
   apply hh
   intro e
   have hzero:level S Z 0= Z:=by simp [level]
   exact Set.disjoint_left.mp (hw (Nat.succ_ne_zero n))
     ⟨h y,hh.maps hy,rfl⟩ (by rw [hzero]; exact e)
 rw [stack_off hw hh hx]
 by_cases hz:S x∈ Z
 · simpa using stack_on hw hh 0 hz
 rw [hh _ hz]
 apply stack_off
 rintro ⟨n,y,hy,eq⟩
 cases n with
 | zero => exact hz (by simpa using (eq ▸ hy:S x∈ Z))
 | succ n =>
   rw [pow_next] at eq
   exact hx ⟨n,y,hy,S.injective eq⟩
lemma stack_comm (hw:Wanders S Z) (hh:SuppIn Z h) :
   stack hw hh * S * (stack hw hh)⁻¹ * S⁻¹= h:=by
 rw [stack_equation hw hh]; group
def read {G:Type*} [Group G] (W R S C:G):G :=
 C⁻¹ * (W * S * W⁻¹ * (R * S * R⁻¹)⁻¹) * C
lemma map_read {G E:Type*} [Group G] [Group E] (F:G →* E) (W R S C:G) :
   F (read W R S C)= read (F W) (F R) (F S) (F C):=by simp [read]
lemma conjugate_agree {V:Line} (hS:SuppIn I S) (he:EqOn W V I) :
   W * S * W⁻¹= V * S * V⁻¹:=by
 have aux:∀ x,W (S x)= V (S (V.symm (W x))):=by
   intro x
   by_cases hx:x∈ I
   · rw [he (hS.maps hx),he hx,V.symm_apply_apply]
   have hn:V.symm (W x) ∉ I:=by
     intro h
     have e:W (V.symm (W x))= W x:=(he h).trans (V.apply_symm_apply _)
     exact hx (W.injective e ▸ h)
   rw [hS x hx,hS _ hn,V.apply_symm_apply]
 apply DFunLike.ext
 intro x
 change W (S (W.symm x))= V (S (V.symm x))
 rw [aux,W.apply_symm_apply]
section Lifts
variable {G:Type*} [Group G] {a b c:G →* Line} {π σ:ℝ→ ℝ}
structure Lift (π:ℝ→ ℝ) (a b:G →* Line):Prop where
 mono:Monotone π
 onto:Function.Surjective π
 semi:∀ u x,π (b u x)= a u (π x)
 germ:∀ u U,IsOpen U→ (∀ x∈ U,a u x= x)→ ∀ x,π x∈ U→ b u x= x
lemma Lift.comp (h₁:Lift π a b) (h₂:Lift σ b c) (hp:Continuous π) :
   Lift (π ∘ σ) a c where
 mono:=h₁.mono.comp h₂.mono
 onto:=h₁.onto.comp h₂.onto
 semi u x:=by simp only [Function.comp_apply,h₂.semi,h₁.semi]
 germ u U ho h:=h₂.germ u _ (ho.preimage hp) (h₁.germ u U ho h)
lemma Lift.agree (hl:Lift π a b) {u v:G} {D:Set ℝ}
   (ho:IsOpen D) (he:EqOn (a u) (a v) D) :
   EqOn (b u) (b v) (π ⁻¹' D):=by
 intro x hx
 have e:∀ y∈ D,a (v⁻¹ * u) y= y:=by
   intro y hy
   rw [map_mul,map_inv]
   change (a v).symm (a u y)= y
   rw [he hy,OrderIso.symm_apply_apply]
 have k:=hl.germ _ _ ho e x hx
 rw [map_mul,map_inv] at k
 change (b v).symm (b u x)= x at k
 rw [← k,OrderIso.apply_symm_apply,k]
lemma Lift.eq (hl:Lift π a b) {u v:G} (h:a u= a v):b u= b v:=by
 apply DFunLike.ext
 intro x
 exact hl.agree (u:=u) (v:=v) isOpen_univ (by rw [h]; exact fun _ _ => rfl)
   (show x∈ π ⁻¹' univ from trivial)
lemma Lift.support (hl:Lift π a b) {s:G} (hI:IsClosed I)
   (hs:SuppIn I (a s)):SuppIn (π ⁻¹' I) (b s) :=
 fun x hx => hl.germ s Iᶜ hI.isOpen_compl (fun y hy => hs y hy) x hx
end Lifts
def fetch {G:Type*} [Group G] (W R S C:G):G :=
 read W R (R⁻¹ * S * R) C
lemma map_fetch {G E:Type*} [Group G] [Group E] (F:G →* E) (w r s c:G) :
   F (fetch w r s c)= fetch (F w) (F r) (F s) (F c):=by
 simp only [fetch,map_read,map_mul,map_inv]
lemma fetch_eq (W R S C:Line) :
   fetch W R S C= C⁻¹ * ((W * R⁻¹) * S * (W * R⁻¹)⁻¹ * S⁻¹) * C:=by
 unfold fetch read
 group
lemma fetch_stack (hh:SuppIn L h) (hc:MapsTo C L Z)
   (hw:Wanders S Z) (hS:SuppIn I S)
   (he:∀ x∈ I,W (R.symm x)= stack hw (supported_conj hh hc) x) :
   fetch W R S C= h:=by
 have e:EqOn (W * R⁻¹:Line) (stack hw (supported_conj hh hc)) I :=
   fun x hx => he x hx
 rw [fetch_eq,conjugate_agree hS e,stack_comm]
 group
open L88.Charts (dyad)
open L88.DyadicPL (Chart)
open L88.Charts (small_dyadic)
structure Box where
 lo:ℝ
 hi:ℝ
 left:lo∈ dyad
 right:hi∈ dyad
 proper:lo < hi
namespace Box
def closed (A:Box):=Icc A.lo A.hi
def inner (A:Box):=Ioo A.lo A.hi
def In (A:Box) (l r:ℝ):=l < A.lo∧A.hi < r
variable {A B:Box} {l r:ℝ}
lemma In.sub (h:A.In l r):A.closed⊆ Ioo l r :=
 fun _ hx => ⟨h.1.trans_le hx.1,hx.2.trans_lt h.2⟩
lemma In.sub' (h:A.In l r):A.inner⊆ Ioo l r :=
 fun _ hx => ⟨h.1.trans hx.1,hx.2.trans h.2⟩
lemma In.trans (h:A.In B.lo B.hi) (k:B.In l r):A.In l r :=
 ⟨k.1.trans h.1,h.2.trans k.2⟩
lemma split (A:Box) :
   ∃ U V:Box,U.In A.lo A.hi∧V.In A.lo A.hi∧U.hi < V.lo:=by
 obtain ⟨δ,hd,hp,he⟩:=small_dyadic (show 0 < (A.hi - A.lo)/6 by linarith [A.proper])
 exact ⟨⟨A.lo+δ,A.lo+δ+δ,dyad.add_mem A.left hd,dyad.add_mem (dyad.add_mem A.left hd) hd,
   by linarith⟩,⟨A.hi-δ-δ,A.hi-δ,dyad.sub_mem (dyad.sub_mem A.right hd) hd,
   dyad.sub_mem A.right hd,by linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩,
   ⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith⟩
lemma slots (A:Box) (n:ℕ) :
   ∃ T:Fin n→ Box,(∀ i,(T i).In A.lo A.hi) ∧
     Pairwise (fun i j => Disjoint (T i).closed (T j).closed):=by
 induction n generalizing A with
 | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
 | succ n ih =>
   obtain ⟨U,V,hU,hV,h⟩:=split A
   obtain ⟨T,hT,hd⟩:=ih V
   have dis (i:Fin n):Disjoint U.closed (T i).closed :=
     Set.disjoint_left.mpr fun _ hx hy =>
       (not_lt_of_ge hx.2) ((h.trans (hT i).1).trans_le hy.1)
   refine ⟨Fin.cons U T,?_,?_⟩
   · intro i
     cases i using Fin.cases with
     | zero => exact hU
     | succ i => exact (hT i).trans hV
   intro i j ne
   cases i using Fin.cases <;> cases j using Fin.cases
   · exact (ne rfl).elim
   · exact dis _
   · exact (dis _).symm
   · exact hd (fun e => ne (congrArg Fin.succ e))
end Box
variable {T:Set Site} {l r:ℝ}
lemma region_mono (T:Set Site) {D E:Set ℝ} (h:D⊆ E):region T D⊆ region T E:=by
 rintro _ ⟨p,hp,t,ht,rfl⟩
 exact ⟨p,hp,t,h ht,rfl⟩
lemma region_disjoint (sep:Sepd T (Ioo l r)) {D E:Set ℝ}
   (hd:D⊆ Ioo l r) (he:E⊆ Ioo l r) (h:Disjoint D E) :
   Disjoint (region T D) (region T E):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,x,hx,rfl⟩ ⟨q,hq,y,hy,eq⟩
 have pq:=sep q hq p hp _ (he hy) _ (hd hx) eq
 subst q
 exact Set.disjoint_left.mp h hx (L88.Localized.chart_injective p eq ▸ hy)
lemma closure_inside (T:Set Site) {A:Box} (h:A.In l r) :
   closure (region T A.inner)⊆ region T (Ioo l r):=by
 intro x hx
 have hδ:0 < min (A.lo - l) (r - A.hi):=lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)
 obtain ⟨y,⟨p,hp,t,ht,rfl⟩,he⟩:=Metric.mem_closure_iff.mp hx _ hδ
 rw [Real.dist_eq,abs_lt] at he
 rcases p with ⟨m,s⟩
 have h1:=min_le_left (A.lo-l) (r-A.hi)
 have h2:=min_le_right (A.lo-l) (r-A.hi)
 cases s with
 | false =>
   refine ⟨(m,false),hp,(m:ℝ)-x,?_,by simp [chart]⟩
   simp [chart] at he
   constructor <;> linarith [ht.1,ht.2]
 | true =>
   refine ⟨(m,true),hp,x-(m:ℝ),?_,by simp [chart]⟩
   simp [chart] at he
   constructor <;> linarith [ht.1,ht.2]
lemma placed_pow {D:Set ℝ} {f g:Line} (h:Placed T D f g) (n:ℕ) :
   Placed T D (f^n) (g^n):=by
 induction n with
 | zero => rw [pow_zero,pow_zero]; exact L88.Localized.Placed.one _ _
 | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma wanders_placed {D:Set ℝ} {f g:Line} (pl:Placed T D f g)
   (sep:Sepd T D) (hz:Z⊆ D) (hm:∀ x∈ Z,∀ y∈ Z,x < f y) :
   Wanders g (region T Z):=by
 have less (n m:ℕ) (e:n < m) (x:ℝ) (hx:x∈ Z) (y:ℝ) (hy:y∈ Z) :
     (f ^ n) x < (f ^ m) y:=by
   have hinc:StrictMono (fun i:ℕ => (f ^ i) y):=by
     apply strictMono_nat_of_lt_succ
     intro i
     rw [pow_succ]
     exact (f ^ i).strictMono (hm y hy y hy)
   have hle:(f ^ (n+1)) y ≤ (f ^ m) y:=hinc.monotone e
   apply lt_of_lt_of_le _ hle
   rw [pow_succ]
   exact (f ^ n).strictMono (hm _ hx _ hy)
 intro n m hn
 apply Set.disjoint_left.mpr
 rintro _ ⟨_,⟨p,hp,x,hx,rfl⟩,rfl⟩ ⟨_,⟨q,hq,y,hy,rfl⟩,eq⟩
 rw [(placed_pow pl m).inside q hq y (hz hy),(placed_pow pl n).inside p hp x (hz hx)] at eq
 have pq:=sep q hq p hp _ ((placed_pow pl m).supp.maps (hz hy))
   _ ((placed_pow pl n).supp.maps (hz hx)) eq
 subst q
 have he:=L88.Localized.chart_injective p eq
 rcases hn.lt_or_gt with h | h
 · exact (less n m h _ hx _ hy).ne he.symm
 · exact (less m n h _ hy _ hx).ne he
lemma Lift.wanders {G:Type*} [Group G] {π:ℝ→ ℝ} {a b:G →* Line}
   (hl:Lift π a b) {s:G} (hw:Wanders (a s) Z):Wanders (b s) (π ⁻¹' Z):=by
 have level_map (n:ℕ):MapsTo π (level (b s) (π ⁻¹' Z) n) (level (a s) Z n):=by
   rintro _ ⟨x,hx,rfl⟩
   refine ⟨π x,hx,?_⟩
   simpa only [map_pow] using (hl.semi (s ^ n) x).symm
 intro n m ne
 exact Set.disjoint_left.mpr fun _ hx hy =>
   Set.disjoint_left.mp (hw ne) (level_map n hx) (level_map m hy)
section Window
variable {G:Type*} [Group G] {a b:G →* Line} {π:ℝ→ ℝ}
variable {D E A B:Box}
structure Window (a:G →* Line) (T:Set Site) (l r:ℝ):Prop where
 sep:Sepd T (Ioo l r)
 place:∀ (D E:Box) (u v:ℝ),l ≤ u→ v ≤ r→ D.In u v→ E.In u v →
   ∃ (w:G) (f:Line),Placed T (Ioo l r) f (a w)∧Chart f D.lo D.hi E.lo E.hi∧SuppIn (Ioo u v) f
def atSite (π:ℝ→ ℝ) (p:Site) (A:Box):Set ℝ:=π ⁻¹' (chart p '' A.inner)
def band (π:ℝ→ ℝ) (T:Set Site) (A:Box):Set ℝ:=π ⁻¹' region T A.inner
def target (π:ℝ→ ℝ) (T:Set Site) (A:Box):Set ℝ:=π ⁻¹' region T A.closed
def Carries (π:ℝ→ ℝ) (T:Set Site) (D E:Box) (R:Line):Prop :=
 ∀ p∈ T,∀ x,R x∈ atSite π p E↔x∈ atSite π p D
lemma mem_band {x:ℝ} :
   x∈ band π T A↔∃ p∈ T,x∈ atSite π p A:=Iff.rfl
lemma Carries.back (h:Carries π T D E R) :
   MapsTo R.symm (band π T E) (band π T D):=by
 intro x hx
 obtain ⟨p,hp,hx⟩:=mem_band.mp hx
 exact mem_band.mpr ⟨p,hp,(h p hp _).mp (by rw [R.apply_symm_apply]; exact hx)⟩
lemma Window.chart (w:Window a T l r) (hD:D.In l r) (hE:E.In l r) :
   ∃ (v:G) (f:Line),Placed T (Ioo l r) f (a v)∧Chart f D.lo D.hi E.lo E.hi:=by
 obtain ⟨v,f,hv,h,_⟩:=w.place D E l r le_rfl le_rfl hD hE
 exact ⟨v,f,hv,h⟩
lemma Lift.site {v:G} {f:Line} (hl:Lift π a b)
   (hD:D.In l r) (hv:Placed T (Ioo l r) f (a v)) (hf:Chart f D.lo D.hi E.lo E.hi)
   {p:Site} (hp:p∈ T):MapsTo (b v) (atSite π p D) (atSite π p E):=by
 rintro x ⟨t,ht,eq⟩
 have ht':f t∈ E.inner:=by
   change E.lo < f t∧f t < E.hi
   rw [← hf.left,← hf.right]
   exact ⟨f.strictMono ht.1,f.strictMono ht.2⟩
 exact ⟨f t,ht',by rw [hl.semi,← eq,hv.inside _ hp _ (hD.sub' ht)]⟩
lemma Lift.carries {v:G} {f:Line} (hl:Lift π a b)
   (hD:D.In l r) (hE:E.In l r) (hv:Placed T (Ioo l r) f (a v))
   (hf:Chart f D.lo D.hi E.lo E.hi):Carries π T D E (b v):=by
 intro p hp x
 refine ⟨?_,fun hx => hl.site hD hv hf hp hx⟩
 intro hx
 have hi:Placed T (Ioo l r) f.symm (a v⁻¹):=by rw [map_inv]; exact hv.inv
 have hy:=hl.site hE hi hf.symm hp hx
 rw [map_inv] at hy
 change (b v).symm (b v x)∈ _ at hy
 rwa [OrderIso.symm_apply_apply] at hy
lemma Lift.target_map {v:G} {f:Line} (hl:Lift π a b)
   (hD:D.In l r) (hv:Placed T (Ioo l r) f (a v))
   (hf:Chart f D.lo D.hi E.lo E.hi):MapsTo (b v) (target π T D) (target π T E):=by
 rintro x ⟨p,hp,t,ht,eq⟩
 exact ⟨p,hp,f t,hf.maps ht,by rw [hl.semi,← eq,hv.inside _ hp _ (hD.sub ht)]⟩
end Window
variable {π:ℝ→ ℝ}
lemma preserve_sides (hπ:Monotone π) (honto:Function.Surjective π)
   {P:Line} {z:ℝ} (h:∀ y,π y= z→ P y= y) (x:ℝ) :
   (π x < z→ π (P x) < z)∧(z < π x→ z < π (P x)):=by
 obtain ⟨y,hy⟩:=honto z
 have he:π (P y)= z:=by rw [h y hy,hy]
 have same (k:π (P x)= z):π x= z:=by
   have u:P x= x:=P.injective (h (P x) k)
   rwa [u] at k
 constructor
 · intro hx
   have less:=hπ.reflect_lt (hx.trans_eq hy.symm)
   exact lt_of_le_of_ne ((hπ (P.monotone less.le)).trans he.le) (fun k => hx.ne (same k))
 · intro hx
   have less:=hπ.reflect_lt (hy.trans_lt hx)
   exact lt_of_le_of_ne (he.symm.le.trans (hπ (P.monotone less.le)))
     (fun k => hx.ne (same k.symm).symm)
lemma preserve_site (hπ:Monotone π) (honto:Function.Surjective π)
   {P:Line} {A:Box} (sep:Sepd T (Ioo l r)) (ha:A.In l r)
   (hP:SuppIn (band π T A) P) {p:Site} (hp:p∈ T) :
   MapsTo P (atSite π p A) (atSite π p A):=by
 have guard (z:ℝ) (hz:z∈ A.closed) (hn:z ∉ A.inner) :
     ∀ y,π y= chart p z→ P y= y:=by
   intro y hy
   apply hP
   rintro ⟨q,hq,t,ht,e⟩
   have eq:=e.trans hy
   have pq:=sep q hq p hp _ (ha.sub' ht) _ (ha.sub hz) eq
   subst q
   exact hn (L88.Localized.chart_injective p eq ▸ ht)
 have h₁:=guard A.lo ⟨le_rfl,A.proper.le⟩ (fun h => lt_irrefl _ h.1)
 have h₂:=guard A.hi ⟨A.proper.le,le_rfl⟩ (fun h => lt_irrefl _ h.2)
 rintro x ⟨t,ht,hx⟩
 have lo:=preserve_sides hπ honto h₁ x
 have hi:=preserve_sides hπ honto h₂ x
 rcases p with ⟨m,s⟩
 cases s with
 | false =>
   simp only [chart,Bool.false_eq_true,ite_false] at hx lo hi
   have u:=lo.1 (by linarith [ht.1])
   have v:=hi.2 (by linarith [ht.2])
   exact ⟨(m:ℝ)-π (P x),⟨by linarith,by linarith⟩,by simp [chart]⟩
 | true =>
   simp only [chart,ite_true] at hx lo hi
   have u:=lo.2 (by linarith [ht.1])
   have v:=hi.1 (by linarith [ht.2])
   exact ⟨π (P x)-(m:ℝ),⟨by linarith,by linarith⟩,by simp [chart]⟩
lemma Carries.post {P:Line} {D E:Box} (h:Carries π T D E R)
   (hπ:Monotone π) (honto:Function.Surjective π)
   (sep:Sepd T (Ioo l r)) (he:E.In l r) (hP:SuppIn (band π T E) P) :
   Carries π T D E (P * R):=by
 intro p hp x
 change P (R x)∈ _↔_
 rw [← h p hp x]
 refine ⟨fun hx => ?_,fun hx => preserve_site hπ honto sep he hP hp hx⟩
 have hy:=preserve_site hπ honto sep he hP.inv hp hx
 change P.symm (P (R x))∈ _ at hy
 rwa [P.symm_apply_apply] at hy
end
end K88.Trp
end

section
namespace K88.Trp
open Set
open L88.Localized (SuppIn Site chart Placed Sepd region)
section
variable {Z I L:Set ℝ} {S h W C R:Line}
variable {T:Set Site} {l r:ℝ} {π:ℝ→ ℝ}
section Access
variable {D E:Box} {U:Line}
def Carries.iso (h:Carries π T D E U) (p:T) :
   atSite π p D ≃o atSite π p E where
 toFun x:=⟨U x,(h p p.property _).mpr x.property⟩
 invFun y:=⟨U.symm y,(h p p.property _).mp (by rw [U.apply_symm_apply]; exact y.property)⟩
 left_inv x:=Subtype.ext (U.symm_apply_apply x)
 right_inv y:=Subtype.ext (U.apply_symm_apply y)
 map_rel_iff':=by intro x y; exact U.le_iff_le
structure Access (π:ℝ→ ℝ) (T:Set Site) (D E:Box) where
 input:∀ p:T,ℝ ≃o atSite π p D
 output:∀ p:T,ℝ ≃o atSite π p E
namespace Access
variable (A:Access π T D E)
def Reads (W:Line) (q:T→ Line):Prop :=
 ∀ p x,W (A.input p x)= (A.output p (q p x):ℝ)
def program (h:Carries π T D E U):T→ Line :=
 fun p => ((A.input p).trans (h.iso p)).trans (A.output p).symm
lemma prescribed (h:Carries π T D E U):A.Reads U (A.program h):=by
 intro p x
 change U (A.input p x) =
   (A.output p ((A.output p).symm (h.iso p (A.input p x))):ℝ)
 rw [OrderIso.apply_symm_apply]
 rfl
lemma agree {q:T→ Line} (hw:A.Reads W q) (hu:A.Reads U q) :
   EqOn W U (band π T D):=by
 intro x hx
 obtain ⟨p,hp,hx⟩:=mem_band.mp hx
 let j:T:=⟨p,hp⟩
 let y:atSite π j D:=⟨x,hx⟩
 obtain ⟨z,hz⟩:=(A.input j).surjective y
 have h:W (A.input j z)= U (A.input j z):=(hw j z).trans (hu j z).symm
 rw [hz] at h
 exact h
end Access
end Access
variable {d:ℕ}
lemma lift_history {s t:History.Tuple d} (p:History.Lift s t) :
   Lift p.π (FreeGroup.lift s) (FreeGroup.lift t) where
 mono:=p.mono
 onto:=p.onto
 semi u x:=by
   obtain ⟨w,rfl⟩:∃ w,FreeGroup.mk w= u:=⟨u.toWord,by rw [FreeGroup.mk_toWord]⟩
   change p.π (eval t w x)= eval s w (p.π x)
   rw [History.apply_eval,History.apply_eval]
   induction w with
   | nil => rfl
   | cons i w ih =>
     simp only [Correction.run,List.map_cons,List.prod_cons] at ih ⊢
     change p.π (History.signed t i ((w.map (History.signed t)).prod x)) =
       History.signed s i ((w.map (History.signed s)).prod (p.π x))
     rw [p.toCollapse.signed_map,ih]
 germ u D ho h x hx:=by
   obtain ⟨w,rfl⟩:∃ w,FreeGroup.mk w= u:=⟨u.toWord,by rw [FreeGroup.mk_toWord]⟩
   have hn (s:History.Tuple d):eval s []= 1:=by simp [eval]
   have he:EqOn (fun y => eval s w y) (fun y => eval s [] y) D:=by
     rw [hn]; exact fun _ hy => h _ hy
   have he':eval t w x= eval t [] x:=p.germs w [] D ho he (show x∈ p.π ⁻¹' D from hx)
   rw [hn] at he'
   exact he'
lemma Lift.restrict {G H:Type*} [Group G] [Group H] {a b:G →* Line}
   (h:Lift π a b) (k:H →* G):Lift π (a.comp k) (b.comp k) :=
 ⟨h.mono,h.onto,fun u => h.semi (k u),fun u => h.germ (k u)⟩
lemma extend_open {a b c d l r:ℝ} (h:Ioo a b ≃o Ioo c d)
   (hab:a < b) (hcd:c < d) (ha:l < a) (hb:b < r) (hc:l < c) (hd:d < r) :
   ∃ H:Line,SuppIn (Icc l r) H∧∀ x:Ioo a b,H x= (h x:ℝ):=by
 classical
 obtain ⟨L,hL,eL⟩:=L88.Barriers.two_points ha hc
 obtain ⟨R,eR,hR⟩:=L88.Barriers.two_points hb hd
 let f (x:ℝ):ℝ:=if hx:x∈ Ioo a b then h ⟨x,hx⟩ else if x ≤ a then L x else R x
 have left (x:ℝ) (hx:x ≤ a):f x= L x:=by
   have hn:x ∉ Ioo a b:=fun k => (not_lt_of_ge hx) k.1
   dsimp only [f]
   rw [dif_neg hn,if_pos hx]
 have right (x:ℝ) (hx:b ≤ x):f x= R x:=by
   have hn:x ∉ Ioo a b:=fun k => (not_lt_of_ge hx) k.2
   dsimp only [f]
   rw [dif_neg hn,if_neg (hab.trans_le hx).not_ge]
 have mid (x:ℝ) (hx:x∈ Ioo a b):f x= h ⟨x,hx⟩:=by
   dsimp only [f]
   rw [dif_pos hx]
 have lower (x:ℝ) (hx:a < x):c < f x:=by
   rcases lt_or_ge x b with k|k
   · rw [mid _ ⟨hx,k⟩]
     exact (h _).property.1
   rw [right _ k]
   exact hcd.trans_le (eR.symm.le.trans (R.monotone k))
 have upper (x:ℝ) (hx:x < b):f x < d:=by
   rcases lt_or_ge a x with k|k
   · rw [mid _ ⟨k,hx⟩]
     exact (h _).property.2
   rw [left _ k]
   exact ((L.monotone k).trans eL.le).trans_lt hcd
 have mono:StrictMono f:=by
   intro x y hxy
   rcases le_or_gt y a with hy|hy
   · rw [left _ hy,left _ (hxy.le.trans hy)]
     exact L.strictMono hxy
   rcases le_or_gt b x with hx|hx
   · rw [right _ hx,right _ (hx.trans hxy.le)]
     exact R.strictMono hxy
   rcases le_or_gt x a with hxa|hxa
   · rw [left _ hxa]
     exact ((L.monotone hxa).trans eL.le).trans_lt (lower _ hy)
   rcases le_or_gt b y with hyb|hyb
   · rw [right _ hyb]
     exact (upper _ hx).trans_le (eR.symm.le.trans (R.monotone hyb))
   rw [mid x ⟨hxa,hx⟩,mid y ⟨hy,hyb⟩]
   exact h.strictMono (show (⟨x,hxa,hx⟩:Ioo a b) < ⟨y,hy,hyb⟩ from hxy)
 have onto:Function.Surjective f:=by
   intro y
   rcases le_or_gt y c with hle|hlt
   · have he:L.symm y ≤ a:=L.symm_apply_le.mpr (hle.trans eL.symm.le)
     exact ⟨_,(left _ he).trans (L.apply_symm_apply _)⟩
   rcases le_or_gt d y with hle'|hlt'
   · have he:b ≤ R.symm y:=R.le_symm_apply.mpr (eR.le.trans hle')
     exact ⟨_,(right _ he).trans (R.apply_symm_apply _)⟩
   obtain ⟨z,hz⟩:=h.surjective ⟨y,hlt,hlt'⟩
   exact ⟨z,(mid _ z.property).trans (congrArg Subtype.val hz)⟩
 let F:Line:=StrictMono.orderIsoOfSurjective f mono onto
 let t:L88.Barriers.Tile:=⟨l,r,(ha.trans (hab.trans hb)).le⟩
 obtain ⟨H,hin,hout⟩:=L88.Barriers.fragment (f:=F) (t:=t)
     ((left _ ha.le).trans hL) ((right _ hb.le).trans hR)
 refine ⟨H,hout,fun x => (hin _ ?_).trans (mid x x.property)⟩
 exact ⟨(ha.trans x.property.1).le,(x.property.2.trans hb).le⟩
structure Partial (J:Set ℝ) where
 a:ℝ
 b:ℝ
 c:ℝ
 d:ℝ
 l:ℝ
 r:ℝ
 iso:Ioo a b ≃o Ioo c d
 pos:a < b
 pos':c < d
 la:l < a
 br:b < r
 lc:l < c
 dr:d < r
 enclosed:Icc l r⊆ J
lemma Partial.extend {J:Set ℝ} (D:Partial J) :
   ∃ H:Line,SuppIn J H∧∀ x:Ioo D.a D.b,H x= (D.iso x:ℝ):=by
 obtain ⟨H,hH,h⟩:=extend_open D.iso D.pos D.pos' D.la D.br D.lc D.dr
 exact ⟨H,supported_mono hH D.enclosed,h⟩
section Marked
variable {ι:Type} {initial:ι→ Line} {D E B:Box}
lemma lift_map (s:History.Tuple d) (k:ι→ Fin d) :
   (FreeGroup.lift s).comp (FreeGroup.map k)= FreeGroup.lift (s ∘ k):=by
 apply FreeGroup.ext_hom
 intro x
 simp [FreeGroup.map.of]
lemma lift_static {s t:History.Tuple d} (p:History.Lift s t) (k:ι→ Fin d) :
   Lift p.π (FreeGroup.lift (s ∘ k)) (FreeGroup.lift (t ∘ k)):=by
 rw [← lift_map,← lift_map]
 exact (lift_history p).restrict _
def compile (k:ι→ Fin d) (w:Word d) (r s c:FreeGroup ι):Word d :=
 (fetch (FreeGroup.mk w) (FreeGroup.map k r) (FreeGroup.map k s) (FreeGroup.map k c)).toWord
lemma eval_compile (k:ι→ Fin d) (w:Word d) (r s c:FreeGroup ι)
   (u:History.Tuple d) :
   eval u (compile k w r s c)= fetch (eval u w) (FreeGroup.lift (u ∘ k) r)
     (FreeGroup.lift (u ∘ k) s) (FreeGroup.lift (u ∘ k) c):=by
 simp only [eval,compile,FreeGroup.mk_toWord,map_fetch,← lift_map,MonoidHom.comp_apply]
lemma Window.ternary (A:Base.Alphabet)
   {n:ℕ} (hw:L88.LocalRules.WindowRule L88.Recurrence.ternary n T)
   (sep:Sepd T (Ioo l r)) :
   Window (FreeGroup.lift A.B) T l r:=by
 refine ⟨sep,?_⟩
 intro D E u v lu vr du eu
 have sub:Ioo u v⊆ Ioo l r:=Ioo_subset_Ioo lu vr
 have sep':Sepd T (Ioo u v):=fun p hp q hq x hx y hy => sep p hp q hq x (sub hx) y (sub hy)
 have h:=((OMA.R_Kourovka_8_8_kourovka_8_8a_R3.transfers _).choose_spec _).mp A.shifts
 have hw':∀ p q:Site,(∀ i:ℤ,i.natAbs ≤ n →
     L88.Selectors.sign L88.Recurrence.ternary (L88.LocalRules.doubled p) i =
     L88.Selectors.sign L88.Recurrence.ternary (L88.LocalRules.doubled q) i)→ (p∈ T↔q∈ T):=by
   intro p q e
   exact hw _ _ (L88.Selectors.word_eq.mpr ⟨by simp [L88.LocalRules.doubled],e⟩)
 obtain ⟨f,F,hF,ha,hb,hs,hi,ho⟩:=h T n hw' u v sep' _ D.left _ D.right _ E.left _ E.right
   D.proper E.proper du.1 du.2 eu.1 eu.2
 have le:Subgroup.closure (range A.B) ≤ (FreeGroup.lift A.B).range:=by
   rw [Subgroup.closure_le]
   rintro _ ⟨i,rfl⟩
   exact ⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩
 obtain ⟨w,rfl⟩:=le hF
 have pl:Placed T (Ioo u v) f (FreeGroup.lift A.B w):=⟨hs,hi,ho⟩
 exact ⟨w,f,pl.enlarge sub sep,⟨ha,hb⟩,hs⟩
end Marked
section Transfer
def Compatible (ρ:ℝ→ ℝ→ Prop) (f:Line):Prop :=
 ∀ ⦃x y:ℝ⦄,ρ x y→ ρ (f x) (f y)
def Matches (ρ:ℝ→ ℝ→ Prop) (U:Set ℝ):Prop :=
 ∀ ⦃x y:ℝ⦄,ρ x y→ (x∈ U↔y∈ U)
variable {ρ:ℝ→ ℝ→ Prop} {f g:Line}
lemma Compatible.mul (h:Compatible ρ f) (k:Compatible ρ g) :
   Compatible ρ (f * g):=fun _ _ e => h (k e)
lemma Compatible.pow (h:Compatible ρ f) (n:ℕ):Compatible ρ (f ^ n):=by
 induction n with
 | zero => rw [pow_zero]; exact fun _ _ e => e
 | succ n ih => rw [pow_succ]; exact ih.mul h
lemma Compatible.paste {ι:Type*} {D:ι→ Set ℝ} {f:ι→ Line}
   (hd:Pairwise fun i j => Disjoint (D i) (D j))
   (hs:∀ i,SuppIn (D i) (f i)) (hf:∀ i,Compatible ρ (f i))
   (hm:∀ i,Matches ρ (D i)):Compatible ρ (Trp.paste hd hs):=by
 intro x y e
 by_cases h:∃ i,x∈ D i
 · obtain ⟨i,hi⟩:=h
   rw [paste_on hd hs i hi,paste_on hd hs i ((hm i e).mp hi)]
   exact hf i e
 have h':¬∃ i,y∈ D i:=fun ⟨i,hi⟩ => h ⟨i,(hm i e).mpr hi⟩
 rw [paste_off hd hs h,paste_off hd hs h']
 exact e
lemma Compatible.stack (hw:Wanders S Z) (hh:SuppIn Z h)
   (hs:Compatible ρ S) (ht:Compatible ρ S⁻¹)
   (hh':Compatible ρ h) (hz:Matches ρ Z) :
   Compatible ρ (Trp.stack hw hh):=by
 refine Compatible.paste (ρ:=ρ) hw (level_supp S hh) ?_ ?_
 · intro n
   have hi:Compatible ρ (S ^ n)⁻¹:=by rw [← inv_pow]; exact ht.pow n
   exact ((hs.pow n).mul hh').mul hi
 intro n x y e
 have hi:Compatible ρ (S ^ n)⁻¹:=by rw [← inv_pow]; exact ht.pow n
 have eq (z:ℝ):z∈ level S Z n↔(S ^ n).symm z∈ Z:=by
   constructor
   · rintro ⟨t,ht,rfl⟩
     rwa [OrderIso.symm_apply_apply]
   exact fun k => ⟨_,k,OrderIso.apply_symm_apply _ _⟩
 rw [eq x,eq y]
 exact hz (hi e)
lemma Access.transfer {D E:Box} (A:Access π T D E) {p q:T} {U:Line}
   (h:Carries π T D E U) (hU:Compatible ρ U) (σ:ℝ→ ℝ)
   (hin:∀ x,ρ (A.input p x) (A.input q (σ x)))
   (hout:∀ x y,ρ (A.output p x) (A.output q y)→ σ x= y) (x:ℝ) :
   σ (A.program h p x)= A.program h q (σ x):=by
 have he:=hU (hin x)
 rw [A.prescribed h p x,A.prescribed h q (σ x)] at he
 exact hout _ _ he
end Transfer
section LocalControllers
structure LocalData {ι:Type*} (ρ:ℝ→ ℝ→ Prop)
   (I Z:ι→ Set ℝ) (R:Line) (S C H:ι→ Line):Prop where
 slots:∀ i,Matches ρ (I i)
 strip:∀ i,Matches ρ (Z i)
 transfer:Compatible ρ R
 shift:∀ i,Compatible ρ (S i)
 back:∀ i,Compatible ρ (S i)⁻¹
 chart:∀ i,Compatible ρ (C i)
 inverse:∀ i,Compatible ρ (C i)⁻¹
 target:∀ i,Compatible ρ (H i)
lemma local_simultaneous {ι:Type*} {J D:Set ℝ} {I Z L:ι→ Set ℝ}
   {S C H:ι→ Line}
   (hR:MapsTo R.symm J D)
   (hd:Pairwise fun i j => Disjoint (I i) (I j))
   (hi:∀ i,I i⊆ J) (hz:∀ i,Z i⊆ I i)
   (hs:∀ i,SuppIn (I i) (S i)) (hw:∀ i,Wanders (S i) (Z i))
   (hc:∀ i,MapsTo (C i) (L i) (Z i)) (hh:∀ i,SuppIn (L i) (H i)) :
   ∃ P:Line,SuppIn J P ∧
     (∀ W:Line,EqOn W (P * R:Line) D→ ∀ i,fetch W R (S i) (C i)= H i) ∧
     ∀ ρ,LocalData ρ I Z R S C H→ Compatible ρ (P * R):=by
 let V:=fun i => stack (hw i) (supported_conj (hh i) (hc i))
 have hV:∀ i,SuppIn (I i) (V i) :=
   fun i => stack_supported _ _ (hz i) (hs i)
 refine ⟨paste hd hV,?_,?_,?_⟩
 · intro x hx
   exact paste_off hd hV (fun ⟨i,hx'⟩ => hx (hi i hx'))
 · intro W he i
   apply fetch_stack (hh i) (hc i) (hw i) (hs i)
   intro x hx
   rw [he (hR (hi i hx))]
   change paste hd hV (R (R.symm x))= _
   rw [R.apply_symm_apply]
   exact paste_on hd hV i hx
 intro ρ t
 apply Compatible.mul _ t.transfer
 apply Compatible.paste hd hV _ t.slots
 intro i
 exact Compatible.stack (hw i) (supported_conj (hh i) (hc i)) (t.shift i) (t.back i)
   (((t.chart i).mul (t.target i)).mul (t.inverse i)) (t.strip i)
end LocalControllers
section Layers
variable {ι:Type} {u:History.Tuple d} {F:ι→ Line} {D:ι→ Set ℝ} {w:ι→ Word d}
def combine (w:ι→ Word d) (L:List ι):Word d:=L.flatMap w
lemma combine_outside (hw:∀ i,eval u (w i)= F i)
   (hs:∀ i,SuppIn (D i) (F i)) (L:List ι) (x:ℝ) (hx:∀ i∈ L,x ∉ D i) :
   eval u (combine w L) x= x:=by
 induction L with
 | nil => simp [combine,eval]
 | cons i L ih =>
   have h:combine w (i::L)= w i ++ combine w L:=by simp [combine]
   rw [h,History.append,hw]
   change F i (eval u (combine w L) x)= x
   rw [ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)),hs _ x (hx i (by simp))]
lemma combine_inside (hw:∀ i,eval u (w i)= F i)
   (hd:Pairwise fun i j => Disjoint (D i) (D j))
   (hs:∀ i,SuppIn (D i) (F i))
   {L:List ι} (hn:L.Nodup) {i:ι} (hi:i∈ L) {x:ℝ} (hx:x∈ D i) :
   eval u (combine w L) x= F i x:=by
 induction L with
 | nil => simp at hi
 | cons j L ih =>
   have h:combine w (j::L)= w j ++ combine w L:=by simp [combine]
   rw [h,History.append,hw]
   change F j (eval u (combine w L) x)= F i x
   obtain ⟨hne,hn⟩:=List.nodup_cons.mp hn
   rcases List.mem_cons.mp hi with e|e
   · subst j
     apply congrArg (F i)
     apply combine_outside hw hs
     intro k hk
     have ne:i≠k:=fun eq => hne (eq.symm ▸ hk)
     exact Set.disjoint_left.mp (hd ne) hx
   rw [ih hn e]
   have ne:i≠j:=fun eq => hne (eq ▸ e)
   exact hs j _ (Set.disjoint_left.mp (hd ne) ((hs i).maps hx))
lemma combine_eq (hw:∀ i,eval u (w i)= F i)
   (hd:Pairwise fun i j => Disjoint (D i) (D j))
   (hs:∀ i,SuppIn (D i) (F i))
   (L:List ι) (hn:L.Nodup) (all:∀ i,i∈ L) :
   eval u (combine w L)= paste hd hs:=by
 apply DFunLike.ext
 intro x
 by_cases hx:∃ i,x∈ D i
 · obtain ⟨i,hi⟩:=hx
   exact (combine_inside hw hd hs hn (all i) hi).trans (paste_on hd hs i hi).symm
 rw [paste_off hd hs hx]
 exact combine_outside hw hs L x (fun i _ hi => hx ⟨i,hi⟩)
end Layers
section Invariant
variable {ι:Type} {initial:ι→ Line} {k:ι→ Fin d} {u v:History.Tuple d}
def Static (initial:ι→ Line) (k:ι→ Fin d) (u:History.Tuple d) (π:ℝ→ ℝ):Prop :=
 Lift π (FreeGroup.lift initial) (FreeGroup.lift (u ∘ k))
lemma Static.start (hs:u ∘ k= initial):Static initial k u id:=by
 unfold Static
 rw [hs]
 exact ⟨monotone_id,Function.surjective_id,fun _ _ => rfl,fun _ _ _ h x hx => h x hx⟩
lemma Static.patch (h:Static initial k u π) (hs:v ∘ k= u ∘ k) :
   Static initial k v π:=by
 unfold Static
 rw [hs]
 exact h
lemma Static.lift (h:Static initial k u π) (p:History.Lift u v) :
   Static initial k v (π ∘ p.π):=by
 unfold Static at h
 exact h.comp (lift_static p k) (h.mono.continuous_of_surjective h.onto)
end Invariant
end
end K88.Trp
end

section
namespace K88.Trp
open Set
open L88.Localized (SuppIn Site)
section
variable {π:ℝ→ ℝ} {T:Set Site} {D E B:Box}
variable {W U:Line}
def Aligned (i o:Rc.Chart):Prop :=
 (StrictMono i∧StrictMono o) ∨ (StrictAnti i∧StrictAnti o)
lemma matches_sign {i o:Rc.Chart} {q:Line}
   (h:∀ x,W (i x)= o (q x)):Aligned i o:=by
 rcases i.sign with hi|hi
 · left
   refine ⟨hi,?_⟩
   intro x y xy
   have e:=W.strictMono (hi (q.symm.strictMono xy))
   rwa [h,h,q.apply_symm_apply,q.apply_symm_apply] at e
 right
 refine ⟨hi,?_⟩
 intro x y xy
 have e:=W.strictMono (hi (q.symm.strictMono xy))
 rwa [h,h,q.apply_symm_apply,q.apply_symm_apply] at e
lemma signed_restriction {i o:Rc.Chart} (ha:Aligned i o)
   (h:∀ x,U x∈ range o↔x∈ range i) :
   ∃ q:Line,∀ x,U (i x)= o (q x):=by
 have step (x:ℝ):∃ y,o y= U (i x):=(h _).mpr ⟨x,rfl⟩
 choose f hf using step
 have mono:StrictMono f:=by
   intro x y xy
   rcases ha with ⟨hi,ho⟩|⟨hi,ho⟩
   · apply ho.lt_iff_lt.mp
     rw [hf,hf]
     exact U.strictMono (hi xy)
   apply ho.lt_iff_gt.mp
   rw [hf,hf]
   exact U.strictMono (hi xy)
 have onto:Function.Surjective f:=by
   intro y
   have hy:U.symm (o y)∈ range i :=
     (h _).mp (by rw [U.apply_symm_apply]; exact ⟨y,rfl⟩)
   obtain ⟨x,hx⟩:=hy
   refine ⟨x,o.inj ?_⟩
   rw [hf,hx,U.apply_symm_apply]
 exact ⟨StrictMono.orderIsoOfSurjective f mono onto,fun x => (hf x).symm⟩
structure Signed (π:ℝ→ ℝ) (T:Set Site) (D E:Box) where
 input:T→ Rc.Chart
 output:T→ Rc.Chart
 range_input:∀ p:T,range (input p)= atSite π p D
 range_output:∀ p:T,range (output p)= atSite π p E
 aligned:∀ p,Aligned (input p) (output p)
namespace Signed
variable (A:Signed π T D E)
def Reads (W:Line) (q:T→ Line):Prop :=
 ∀ p x,W (A.input p x)= A.output p (q p x)
lemma prescribe (hU:Carries π T D E U):∃ q:T→ Line,A.Reads U q:=by
 have h (p:T) (x:ℝ):U x∈ range (A.output p)↔x∈ range (A.input p):=by
   rw [A.range_input,A.range_output]
   exact hU p p.property _
 choose q hq using fun p => signed_restriction (A.aligned p) (h p)
 exact ⟨q,hq⟩
lemma agree {q:T→ Line} (hw:A.Reads W q) (hu:A.Reads U q) :
   EqOn W U (band π T D):=by
 intro x hx
 obtain ⟨p,hp,hx⟩:=mem_band.mp hx
 let j:T:=⟨p,hp⟩
 have hx':x∈ range (A.input j):=by rw [A.range_input]; exact hx
 obtain ⟨z,rfl⟩:=hx'
 exact (hw j z).trans (hu j z).symm
lemma transfer {ρ:ℝ→ ℝ→ Prop} {j j':T} {q:T→ Line}
   (h:A.Reads U q) (hU:Compatible ρ U) (σ:ℝ→ ℝ)
   (hin:∀ x,ρ (A.input j x) (A.input j' (σ x)))
   (hout:∀ x y,ρ (A.output j x) (A.output j' y)→ σ x= y) (x:ℝ) :
   σ (q j x)= q j' (σ x):=by
 have e:=hU (hin x)
 rw [h,h] at e
 exact hout _ _ e
end Signed
variable {d:ℕ} {ι:Type} {initial:ι→ Line} {l r:ℝ}
end
end K88.Trp
end

section
namespace K88.Windows
open Local Arena Set
open L88.Localized (Site chart Sepd Placed SuppIn region chart_injective)
open L88.Recurrence L88.Selectors L88.LocalRules
open L88.Baseline (RuleAt)
section
variable {A:Base.Alphabet} {p q:Site} {r:ℕ} {f:Line} {M:ℝ}
def coord (p:Site) (x:ℝ):=if p.2 then x - p.1 else p.1 - x
@[simp] lemma in_out (p:Site) (x:ℝ):chart p (coord p x)= x:=by
 rcases p with ⟨j,_|_⟩ <;> simp [chart,coord]
@[simp] lemma out_in (p:Site) (x:ℝ):coord p (chart p x)= x:=by
 rcases p with ⟨j,_|_⟩ <;> simp [chart,coord]
lemma copy (h:RuleAt ternary f M r) (e:label r p= label r q)
   (t:ℝ) (ht:|t| ≤ M) :
   coord p (f (chart p t))= coord q (f (chart q t)):=by
 rcases p with ⟨i,_|_⟩
 all_goals rcases q with ⟨j,_|_⟩
 all_goals
   have h₀:∀ x:ℝ,|x - (i:ℝ)| ≤ M →
       (Straight ternary r (2*i) (2*j)→ f (x + ((j:ℝ) - i))= f x + ((j:ℝ) - i)) ∧
       (Reversed ternary r (2*i) (2*j)→ f ((j:ℝ) + i - x)= (j:ℝ) + i - f x):=by
     intro x hx
     have hh:=h (2*i) (2*j) x
     push_cast at hh
     rw [show 2*(i:ℝ)/2=i by ring,show (2*(j:ℝ)-2*i)/2=(j:ℝ)-i by ring,
       show (2*(j:ℝ)+2*i)/2=(j:ℝ)+i by ring] at hh
     exact hh hx
   simp only [coord,chart,Bool.false_eq_true,ite_false,ite_true]
 · have he:Straight ternary r (2*i) (2*j):=by
     refine ⟨(word_eq.mp e).1,?_⟩
     intro z hz
     simpa [sign,doubled] using (word_eq.mp e).2 (-z) (by omega)
   have a:=(h₀ (i + -t) (by simpa using ht)).1 he
   rw [show (i:ℝ) + -t + (j - i)= j + -t by ring] at a
   linarith
 · have he:Reversed ternary r (2*j) (2*i):=reversed_iff_backWord.mpr e.symm
   have hk:Reversed ternary r (2*i) (2*j):=by
     refine ⟨he.1.symm,?_⟩
     intro z hz
     have a:=he.2 (-z) (by omega)
     simpa [sub_eq_add_neg] using (congrArg Bool.not a).symm
   have a:=(h₀ (i + -t) (by simpa using ht)).2 hk
   rw [show (j:ℝ)+i-(i + -t)= j + t by ring] at a
   linarith
 · have he:Reversed ternary r (2*i) (2*j):=reversed_iff_backWord.mpr e
   have a:=(h₀ (i + t) (by simpa using ht)).2 he
   rw [show (j:ℝ)+i-(i+t)= j + -t by ring] at a
   linarith
 · have he:Straight ternary r (2*i) (2*j):=straight_iff_frontWord.mpr e
   have a:=(h₀ (i + t) (by simpa using ht)).1 he
   rw [show (i:ℝ)+t+(j-i)= j + t by ring] at a
   linarith
lemma wide_separated {T:Set Site} {D:ℤ} (h:Wide T D) (u:2*M ≤ (D:ℝ)) :
   Sepd T (Ioo (-M) M):=by
 intro p hp q hq x hx y hy e
 by_contra ne
 rcases h _ hp _ hq ne with h|h
 · have k:(p.1:ℝ) + D < q.1:=by exact_mod_cast h
   unfold chart at e
   split_ifs at e <;> linarith [hx.1,hx.2,hy.1,hy.2]
 · have k:(q.1:ℝ) + D < p.1:=by exact_mod_cast h
   unfold chart at e
   split_ifs at e <;> linarith [hx.1,hx.2,hy.1,hy.2]
structure Partition (V:Sites) (D:ℤ) where
 ι:Type
 finite:Finite ι
 cells:ι→ Sites
 sub:∀ i,(cells i).T⊆ V.T
 tag:V.T→ ι
 belongs:∀ p,p.val∈ (cells (tag p)).T
 unique:∀ p:V.T,∀ i,p.val∈ (cells i).T→ tag p= i
 spaced:∀ i,Wide (cells i).T D
lemma split_sites (V:Sites) (D:ℤ) (r₀:ℕ) :
   ∃ P:Partition V D,∀ i,∀ p∈ (P.cells i).T,∀ q∈ (P.cells i).T,
     label r₀ p= label r₀ q:=by
 obtain ⟨r,hr,h⟩:=far_atom D r₀
 let T:=range (fun p:V.T => label r p)
 let C (i:T):={p:Site | p∈ V.T∧label r p= i.val}
 have sub (i:T):C i⊆ V.T:=fun _ hp => hp.1
 have rule (i:T):WindowRule ternary (max V.radius r) (C i):=by
   intro a b e
   change (_∧label r a= i.val)↔(_∧label r b= i.val)
   rw [V.rule a b (word_shrink e (le_max_left _ _)),
     show label r a= label r b from word_shrink e (le_max_right _ _)]
 have ne (i:T):(C i).Nonempty:=by
   obtain ⟨p,hp⟩:=i.property
   exact ⟨p,p.property,hp⟩
 let cells (i:T):Sites:=⟨C i,ne i,_,rule i,V.sep.mono (sub i)⟩
 let tag (p:V.T):T:=⟨_,p,rfl⟩
 have hw (i:T):Wide (cells i).T D:=by
   intro p hp q hq e
   exact h p _ rfl _ (Eq.trans hq.2 (Eq.symm hp.2)) e
 refine ⟨⟨T,inferInstance,cells,sub,tag,fun p => ⟨p.property,rfl⟩,
   fun _ _ he => Subtype.ext he.2,hw⟩,?_⟩
 intro i p hp q hq
 exact word_shrink (Eq.trans hp.2 (Eq.symm hq.2)) hr
def staticIndex (A:Base.Alphabet) (i:Fin A.m):=A.index (some i)
lemma static_ne (A:Base.Alphabet) (i:Fin A.m) :
   staticIndex A i≠Base.extra A:=fun h => by cases A.index.injective h
lemma static (m:Model A):Trp.Static A.B (staticIndex A) m.s m.π:=by
 obtain ⟨p,hp⟩:=m.static
 have h₁:Base.tuple A 1 ∘ staticIndex A= A.B:=funext (Base.static A 1)
 have h₂:source A m.s ∘ staticIndex A= m.s ∘ staticIndex A:=by
   funext i
   exact Function.update_of_ne (static_ne A i) _ _
 have h:=Trp.lift_static p (staticIndex A)
 rw [h₁,h₂,hp] at h
 exact h
lemma law (m:Model A) (v:FreeGroup (Fin A.m)) :
   Local.Law (FreeGroup.lift (m.s ∘ staticIndex A) v):=by
 have h:=Local.eval_rule m.rules (FreeGroup.map (staticIndex A) v).toWord
 rw [eval,FreeGroup.mk_toWord,← MonoidHom.comp_apply,Trp.lift_map] at h
 exact h
end
end K88.Windows
end

section
namespace K88.Trp
open Set
open L88.Localized (Site Sepd Placed SuppIn region chart)

section
variable {G:Type*} [Group G] {a:G →* Line} {D E A B:Box} {T:Set Site} {l r:ℝ}
def Stays (a:G →* Line) (T:Set Site) (l r:ℝ) (u:G) :=
 ∃ f,Placed T (Ioo l r) f (a u)
lemma Stays.inv {u:G} (h:Stays a T l r u):Stays a T l r u⁻¹:=by
 obtain ⟨f,hf⟩:=h
 exact ⟨f.symm,by rw [map_inv]; exact hf.inv⟩
lemma Window.scopedShift (w:Window a T l r) (hA:A.In l r) (hB:B.In l r) :
   ∃ (s c:G) (Z:Box) (F:Set ℝ),Z.In A.lo A.hi∧IsClosed F ∧
     F⊆ region T A.inner∧SuppIn F (a s)∧Stays a T l r s∧Stays a T l r c ∧
     ∀ {b:G →* Line} {π:ℝ→ ℝ},Lift π a b →
       Wanders (b s) (target π T Z)∧MapsTo (b c) (target π T B) (target π T Z):=by
 obtain ⟨U,_,hu,_,_⟩:=A.split
 obtain ⟨Z,V,hz,hv,hgap⟩:=U.split
 have hu':=hu.trans hA
 have hz':=hz.trans hu'
 obtain ⟨s,f,pl,h,hs⟩:=w.place Z V _ _ hu'.1.le hu'.2.le hz hv
 obtain ⟨c,g,pg,hg⟩:=w.chart hB hz'
 have hmove:Wanders (a s) (region T Z.closed):=by
   apply wanders_placed pl w.sep hz'.sub
   intro x hx y hy
   have hlow:V.lo ≤ f y:=(h.maps hy).1
   exact (hx.2.trans_lt hgap).trans_le hlow
 refine ⟨s,c,Z,closure (region T U.inner),hz.trans hu,isClosed_closure,
   closure_inside T hu,supported_mono (pl.shrink hu'.sub' hs).outside subset_closure,⟨f,pl⟩,⟨g,pg⟩,?_⟩
 intro b π hl
 exact ⟨hl.wanders hmove,hl.target_map hB pg hg⟩
lemma Window.scopedPrepare (w:Window a T l r) (hD:D.In l r) (hE:E.In l r)
   (hB:B.In l r) (n:ℕ) :
   ∃ (v:G) (s c:Fin n→ G) (I Z:Fin n→ Box),
     Stays a T l r v∧(∀ i,Stays a T l r (s i))∧(∀ i,Stays a T l r (c i)) ∧
     (∀ i,(I i).In l r)∧(∀ i,(Z i).In l r) ∧
     ∀ {b:G →* Line} {π:ℝ→ ℝ},Lift π a b →
     ∀ H:Fin n→ Line,(∀ i,SuppIn (target π T B) (H i)) →
       ∃ U:Line,Carries π T D E U∧(∀ W:Line,EqOn W U (band π T D) →
         ∀ i,fetch W (b v) (b (s i)) (b (c i))= H i) ∧
         (∀ i,∃ F:Set ℝ,IsClosed F∧SuppIn F (b (s i)) ∧
           MapsTo (b v).symm F (band π T D)) ∧
         ∀ ρ,LocalData ρ (fun i => band π T (I i)) (fun i => target π T (Z i))
           (b v) (fun i => b (s i)) (fun i => b (c i)) H→ Compatible ρ U:=by
 obtain ⟨v,f,hv,hf⟩:=w.chart hD hE
 obtain ⟨A,hA,hd⟩:=E.slots n
 choose s c Z F hZ hclosed hsmall hs ss cs hu using fun i => w.scopedShift ((hA i).trans hE) hB
 refine ⟨v,s,c,A,Z,⟨f,hv⟩,ss,cs,fun i => (hA i).trans hE,
   fun i => (hZ i).trans ((hA i).trans hE),?_⟩
 intro b π hl H hh
 have hR:=hl.carries hD hE hv hf
 have ds:Pairwise (fun i j => Disjoint (band π T (A i)) (band π T (A j))):=by
   intro i j ne
   have hsub (k:Fin n):(A k).inner⊆ (A k).closed:=Ioo_subset_Icc_self
   have h:=region_disjoint w.sep ((hA i).trans hE).sub' ((hA j).trans hE).sub'
     ((hd ne).mono (hsub i) (hsub j))
   exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h hx hy
 have small (i:Fin n):band π T (A i)⊆ band π T E :=
   preimage_mono (region_mono T (hA i).sub')
 have small' (i:Fin n):target π T (Z i)⊆ band π T (A i) :=
   preimage_mono (region_mono T (hZ i).sub)
 have supp (i:Fin n):SuppIn (band π T (A i)) (b (s i)) :=
   supported_mono (hl.support (hclosed i) (hs i)) (preimage_mono (hsmall i))
 obtain ⟨P,hP,he,hlocal⟩:=local_simultaneous hR.back ds small small' supp
   (fun i => (hu i hl).1) (fun i => (hu i hl).2) hh
 refine ⟨P * b v,hR.post hl.mono hl.onto w.sep hE hP,he,?_,hlocal⟩
 intro i
 refine ⟨π ⁻¹' F i,(hclosed i).preimage (hl.mono.continuous_of_surjective hl.onto),
   hl.support (hclosed i) (hs i),?_⟩
 exact fun x hx => hR.back (small i (show x∈ band π T (A i) from hsmall i hx))
end
end K88.Trp
end

section
namespace K88.Arena
open Local Rc History Ports Set L88.Selectors
open L88.Localized (Site)
open scoped Classical
section
variable {A:Base.Alphabet} {C U V:Sites} {α:Type}
def restrict (sub:U.T⊆ C.T) (v:C.T→ Line):U.T→ Line :=
 fun p => v ⟨p,sub p.property⟩
def put (sub:U.T⊆ C.T) (v:C.T→ Line) (r:U.T→ Line) (i:C.T) :=
 if h:i.val∈ U.T then r ⟨i,h⟩ else v i
lemma put_selected (sub:U.T⊆ C.T) (v:C.T→ Line) (r:U.T→ Line) :
   restrict sub (put sub v r)= r:=by
 funext p
 simp [restrict,put,p.property]
lemma put_elsewhere (s:U.T⊆ C.T) (t:V.T⊆ C.T) (h:Disjoint U.T V.T)
   (v:C.T→ Line) (r:U.T→ Line) :
   restrict t (put s v r)= restrict t v:=by
 funext p
 have hn:p.val ∉ U.T:=fun hp => disjoint_left.mp h hp p.property
 simp [restrict,put,hn]
lemma put_regular (s:U.T⊆ C.T) {v:C.T→ Line} {r:U.T→ Line}
   (hv:Regular (C:=C) v) (hr:Regular (C:=U) r) :
   Regular (C:=C) (put s v r):=by
 obtain ⟨m,hm⟩:=hv
 obtain ⟨n,hn⟩:=hr
 refine ⟨m+n+U.radius,?_⟩
 intro i j e
 have he:=U.rule i j (word_shrink e (by omega:U.radius ≤ m+n+U.radius))
 by_cases h:i.val∈ U.T
 · rw [put,put,dif_pos h,dif_pos (he.mp h)]
   exact hn _ _ (word_shrink e (by omega:n ≤ m+n+U.radius))
 rw [put,put,dif_neg h,dif_neg (mt he.mpr h)]
 exact hm _ _ (word_shrink e (by omega:m ≤ m+n+U.radius))
lemma selected (z:State A C α) (s:U.T⊆ C.T) :
   Carries (Pattern.ports U z.a z.b) (z.m.s (Base.extra A)) (restrict s z.value) :=
 fun i => z.carries (⟨i.1.val,s i.1.property⟩,i.2)
lemma sub_modify (z:State A C α) (s:U.T⊆ C.T) (v:U.T→ Line) :
   modify (Pattern.ports C z.a z.b) (z.m.s (Base.extra A)) z.value (put s z.value v) =
   modify (Pattern.ports U z.a z.b) (z.m.s (Base.extra A)) (restrict s z.value) v:=by
 ext x
 by_cases hx:Hit (Pattern.boxes U z.a) x
 · obtain ⟨⟨p,i⟩,t,rfl⟩:=hx
   refine Eq.trans ?_ ((selected z s).changed v (p,i) t).symm
   have eq:=z.carries.changed (put s z.value v) (⟨p.val,s p.property⟩,i) t
   have he:put s z.value v ⟨p.val,s p.property⟩= v p:=congrFun (put_selected s z.value v) p
   change _= Pattern.boxes C z.b (⟨p.val,s p.property⟩,i) (put s z.value v ⟨p.val,s p.property⟩ t) at eq
   rw [he] at eq
   exact eq
 rw [(selected z s).off v hx]
 by_cases h:Hit (Pattern.boxes C z.a) x
 · obtain ⟨⟨p,i⟩,t,rfl⟩:=h
   have hn:p.val ∉ U.T:=fun hp => hx ⟨(⟨p.val,hp⟩,i),t,rfl⟩
   refine (z.carries.changed (put s z.value v) (p,i) t).trans (Eq.trans ?_ (z.carries (p,i) t).symm)
   have he:put s z.value v p= z.value p:=dif_neg hn
   exact congrArg (Pattern.boxes C z.b (p,i)) (DFunLike.congr_fun he t)
 exact z.carries.off _ h
def alter (z:State A C α) (s:U.T⊆ C.T) (v:U.T→ Line) (h:Regular (C:=U) v) :=
 z.change (put s z.value v) (put_regular s z.regular h)
lemma alter_tuple (z:State A C α) (s:U.T⊆ C.T) (v:U.T→ Line)
   (h:Regular (C:=U) v) :
   (alter z s v h).m.s= Function.update z.m.s (Base.extra A)
     (modify (Pattern.ports U z.a z.b) (z.m.s (Base.extra A)) (restrict s z.value) v):=by
 rw [← sub_modify]; rfl
lemma inside (B:Stage A) {z:State A B.C B.α} (hz:z∈ B.states)
   (s:U.T⊆ B.C.T) (v:U.T→ Line) (h:Regular (C:=U) v) :
   alter z s v h∈ B.states:=B.choose z hz _ _
lemma Pair_const {D:ℤ} {r:ℕ} (P:Pair C D r)
   (v:C.T→ Line) (e:∀ p q:C.T,label r p= label r q→ v p= v q) :
   ∃ a b,restrict P.subU v= (fun _ => a)∧restrict P.subV v= (fun _ => b):=by
 obtain ⟨u,hu⟩:=P.U.nonempty
 obtain ⟨w,hw⟩:=P.V.nonempty
 exact ⟨v ⟨u,P.subU hu⟩,v ⟨w,P.subV hw⟩,
   funext fun p => e _ _ (P.matchU p p.property u hu),
   funext fun p => e _ _ (P.matchV p p.property w hw)⟩
end
end K88.Arena
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (Site chart Placed SuppIn region chart_injective Sepd)
open L88.Recurrence L88.Selectors
section
variable {A:Base.Alphabet} {T C:Sites} {p q:Site} {l r:ℝ}
lemma bounded (m:Model A) (x:ℝ):|m.π x - x| ≤ 1:=by
 have z:=m.grid (0,false) 0
 simp [chart] at z
 have fix (n:ℤ):m.π n= n:=by
   have h:=m.grid (n,true) 0
   simp only [chart,ite_true,add_zero] at h
   linarith
 have h:=m.above_base.2.1 (Int.floor_le x)
 have h':=m.above_base.2.1 (Int.lt_floor_add_one x).le
 rw [fix] at h
 have t:=fix (⌊x⌋+1)
 push_cast at t
 rw [t] at h'
 exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],by linarith [Int.floor_le x]⟩
def Correspond (m:Model A) (l r:ℝ) (p q:Site) (x y:ℝ):Prop :=
 ∃ t:ℝ,m.π t∈ Ioo l r∧chart p t= x∧chart q t= y
variable {m:Model A}
lemma exact_region (sep:Sepd T.T (Ioo l r)) {J:Set ℝ} (sub:J⊆ Ioo l r)
   (hp:p∈ T.T) {x:ℝ} (hx:m.π x∈ Ioo l r) :
   m.π (chart p x)∈ region T.T J↔m.π x∈ J:=by
 rw [m.grid]
 constructor
 · rintro ⟨q,hq,y,hy,e⟩
   have he:=sep q hq p hp y (sub hy) _ hx e
   subst q
   exact chart_injective p e ▸ hy
 exact fun h => ⟨p,hp,_,h,rfl⟩
lemma coincide (sep:Sepd T.T (Ioo l r)) {J:Set ℝ} (sub:J⊆ Ioo l r)
   (hp:p∈ T.T) (hq:q∈ T.T) :
   Matches (Correspond m l r p q) (m.π ⁻¹' region T.T J):=by
 rintro _ _ ⟨t,ht,rfl,rfl⟩
 exact (exact_region sep sub hp ht).trans (exact_region sep sub hq ht).symm
abbrev Code (A:Base.Alphabet):=FreeGroup (Fin A.m)
def Repeat (m:Model A) (T:Sites) (l r:ℝ) (F:Line) :=
 ∃ n:ℕ,∀ p q:T.T,label n p= label n q→ Compatible (Correspond m l r p q) F
lemma repeat_code {u:Code A} (h:Stays (FreeGroup.lift A.B) T.T l r u) :
   Repeat m T l r (FreeGroup.lift (m.s ∘ staticIndex A) u):=by
 obtain ⟨f,hf⟩:=h
 obtain ⟨n,hn⟩:=(law m u).windows (|l| + |r| + 2)
 let F:=FreeGroup.lift (m.s ∘ staticIndex A) u
 refine ⟨n,?_⟩
 intro p q he
 rintro _ _ ⟨t,ht,rfl,rfl⟩
 have hb:|t| ≤ |l| + |r| + 2:=by
   obtain ⟨h₁,h₂⟩:=abs_le.mp (bounded m t)
   exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs l,abs_nonneg r],
     by linarith [ht.2,le_abs_self r,abs_nonneg l]⟩
 have hc:m.π (coord p (F (chart p t)))= f (m.π t):=by
   apply chart_injective p
   rw [← m.grid,in_out]
   exact ((static m).semi u _).trans (by rw [m.grid,hf.inside _ p.property _ ht])
 refine ⟨coord p (F (chart p t)),hc.symm ▸ hf.supp.maps ht,in_out _ _,?_⟩
 exact (congrArg (chart q) (copy hn he t hb)).trans (in_out _ _)
lemma repeat_inv {u:Code A} (h:Stays (FreeGroup.lift A.B) T.T l r u) :
   Repeat m T l r (FreeGroup.lift (m.s ∘ staticIndex A) u)⁻¹:=by
 rw [← map_inv]
 exact repeat_code h.inv
lemma repeat_finite {ι:Type} [Finite ι] {F:ι→ Line}
   (h:∀ i,Repeat m T l r (F i)) :
   ∃ n:ℕ,∀ p q:T.T,label n p= label n q →
     ∀ i,Compatible (Correspond m l r p q) (F i):=by
 unfold Repeat at h
 choose n hn using h
 obtain ⟨k,hk⟩:=(finite_range n).bddAbove
 exact ⟨k,fun p q e i => hn i p q (word_shrink e (hk (mem_range_self i)))⟩
end
end K88.Windows
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (Site chart Placed SuppIn region chart_injective Sepd)
open L88.Recurrence L88.Selectors
open L88.Charts (dyad)
section
variable {A:Base.Alphabet} {T C:Sites} {α:Type} {l r:ℝ} {n:ℕ}
def unitBox:Box:=⟨0,1,dyad.zero_mem,dyad.one_mem,by norm_num⟩
def gate (z:State A C α) (p:Site):=(pose p).comp z.port
lemma gate_range (z:State A C α) (p:Site) :
   range (gate z p)= atSite z.m.π p unitBox:=by
 ext y
 constructor
 · rintro ⟨x,rfl⟩
   refine ⟨z.m.π (z.port x),?_,(z.m.grid p (z.port x)).symm⟩
   exact (show z.port x∈ z.m.π ⁻¹' Ioo 0 1 by
     rw [← z.port_range]; exact mem_range_self x)
 rintro ⟨x,hx,he⟩
 have h:z.m.π (coord p y)= x:=chart_injective p (by rw [← z.m.grid,in_out,he])
 have mem:coord p y∈ range z.port:=by rw [z.port_range]; exact show z.m.π _∈ _ from h.symm ▸ hx
 obtain ⟨a,ha⟩:=mem
 exact ⟨a,(congrArg (chart p) ha).trans (in_out _ _)⟩
def gates (z:State A C α) (T:Sites):Signed z.m.π T.T unitBox unitBox where
 input p:=gate z p
 output p:=gate z p
 range_input _:=gate_range _ _
 range_output _:=gate_range _ _
 aligned p:=matches_sign (W:=1) (q:=1) (fun _ => rfl)
def Frozen (T:Sites) (w out:Word A.d) :=
 ∀ (m:Model A) (s:History.Tuple A.d),s ∘ staticIndex A= m.s ∘ staticIndex A →
   EqOn (K88.eval s w:Line) (K88.eval m.s w:Line) (band m.π T.T unitBox)→ K88.eval s out= K88.eval m.s out
lemma frozen_compile (w:Word A.d) (v s c:Code A)
   (h:∀ m:Model A,∃ F:Set ℝ,
     SuppIn F (FreeGroup.lift (m.s ∘ staticIndex A) s) ∧
     MapsTo (FreeGroup.lift (m.s ∘ staticIndex A) v).symm F (band m.π T.T unitBox)) :
   Frozen (A:=A) T w (compile (staticIndex A) w v s c):=by
 intro m a ha he
 obtain ⟨F,hs,hv⟩:=h m
 let R:=FreeGroup.lift (m.s ∘ staticIndex A) v
 have hR:EqOn (K88.eval a w * R⁻¹:Line) (K88.eval m.s w * R⁻¹:Line) F :=
   fun _ hx => he (hv hx)
 rw [eval_compile,eval_compile,ha,fetch_eq,fetch_eq,conjugate_agree hs hR]
lemma regular_read (z:State A C α) (hd:unitBox.In l r)
   {q:T.T→ Line} {U:Line} (hu:(gates z T).Reads U q)
   (hr:Repeat z.m T l r U):Regular (C:=T) q:=by
 obtain ⟨k,hk⟩:=hr
 refine ⟨k,?_⟩
 intro p p' e
 ext x
 apply (gates z T).transfer hu (hk p p' e) id _ _ x
 · intro y
   refine ⟨z.port y,hd.sub' ?_,rfl,rfl⟩
   exact (show z.port y∈ z.m.π ⁻¹' Ioo 0 1 by
     rw [← z.port_range]; exact mem_range_self y)
 · rintro y y' ⟨t,_,h₁,h₂⟩
   exact z.port.inj ((chart_injective p h₁).symm.trans (chart_injective p' h₂))
lemma issue (z:State A C α) (w:Word A.d) {B:Box}
   (W:Trp.Window (FreeGroup.lift A.B) T.T l r) (hd:unitBox.In l r)
   (hb:B.In l r) (H:Fin n→ Line) (hh:∀ i,SuppIn (target z.m.π T.T B) (H i))
   (hr:∀ i,Repeat z.m T l r (H i)) :
   ∃ (q:T.T→ Line) (out:Fin n→ Word A.d),
     Regular (C:=T) q∧(∀ i,Frozen (A:=A) T w (out i)) ∧
     ∀ s:History.Tuple A.d,s ∘ staticIndex A= z.m.s ∘ staticIndex A →
       (gates z T).Reads (K88.eval s w) q→ ∀ i,K88.eval s (out i)= H i:=by
 obtain ⟨v,s,c,I,Z,hv,hs,hc,hI,hZ,h⟩:=W.scopedPrepare hd hd hb n
 obtain ⟨U,hU,fetch,_,tr⟩:=h (static z.m) H hh
 obtain ⟨q,hq⟩:=(gates z T).prescribe hU
 refine ⟨q,fun i => compile (staticIndex A) w v (s i) (c i),regular_read z hd hq ?_,?_,?_⟩
 · obtain ⟨a,ha⟩:=repeat_code (m:=z.m) hv
   obtain ⟨b,hb⟩:=repeat_finite (m:=z.m) (fun i => repeat_code (hs i))
   obtain ⟨d,hd⟩:=repeat_finite (m:=z.m) (fun i => repeat_inv (hs i))
   obtain ⟨e,he⟩:=repeat_finite (m:=z.m) (fun i => repeat_code (hc i))
   obtain ⟨f,hf⟩:=repeat_finite (m:=z.m) (fun i => repeat_inv (hc i))
   obtain ⟨g,hg⟩:=repeat_finite hr
   refine ⟨a+b+d+e+f+g,?_⟩
   intro p p' k
   apply tr
   exact ⟨fun i => coincide W.sep (hI i).sub' p.property p'.property,
     fun i => coincide W.sep (hZ i).sub p.property p'.property,
     ha p p' (word_shrink k (by omega)),hb p p' (word_shrink k (by omega)),
     hd p p' (word_shrink k (by omega)),he p p' (word_shrink k (by omega)),
     hf p p' (word_shrink k (by omega)),hg p p' (word_shrink k (by omega))⟩
 · intro i
   apply frozen_compile
   intro m
   obtain ⟨_,_,_,guard,_⟩:=h (static m) (fun _ => 1) (fun _ => SuppIn.one _)
   obtain ⟨F,_,hF,hR⟩:=guard i
   exact ⟨F,hF,hR⟩
 · intro u hu he i
   rw [eval_compile,hu]
   exact fetch _ ((gates z T).agree he hq) i
end
end K88.Windows
end

section
namespace K88.Trp
def GapMatch (f g:ℝ ≃o ℝ) (a b c d:ℝ):Prop :=
 ∃ F:Set.Icc a b ≃o Set.Icc c d,∀ x:Set.Icc a b,
   ∃ y:Set.Icc a b,f x= (y:ℝ)∧g (F x)= (F y:ℝ)
end K88.Trp
end

section
namespace K88.Trp
open Set
open L88.Localized (SuppIn)
section
abbrev Gap (a:ℤ→ ℝ) (i:ℤ):=Icc (a i) (a (i+1))
abbrev OpenGap (a:ℤ→ ℝ) (i:ℤ):=Ioo (a i) (a (i+1))
structure Chain (a:ℤ→ ℝ):Prop where
 strict:StrictMono a
 cover:∀ x,∃ i,x∈ Gap a i
variable {a b t:ℤ→ ℝ} {f g C:Line}
lemma Chain.of_bounds (h:StrictMono a) (lo:∀ x,∃ i,a i ≤ x)
   (hi:∀ x,∃ i,x ≤ a i):Chain a:=by
 refine ⟨h,?_⟩
 intro x
 obtain ⟨i,hi'⟩:=lo x
 obtain ⟨j,hj⟩:=hi x
 have hle:i ≤ j:=h.le_iff_le.mp (hi'.trans hj)
 have hfin (n:ℕ) (e:x ≤ a (i + (n:ℤ))):∃ k,x∈ Gap a k:=by
   induction n with
   | zero =>
     rw [Nat.cast_zero,add_zero] at e
     exact ⟨i,hi',e.trans (h.monotone (by omega))⟩
   | succ n ih =>
     by_cases k:x ≤ a (i + (n:ℤ))
     · exact ih k
     exact ⟨i + n,(not_le.mp k).le,by simpa only [Nat.cast_succ,add_assoc] using e⟩
 exact hfin (j-i).toNat (by rwa [show i + ((j-i).toNat:ℤ)= j by omega])
lemma Chain.step (h:Chain a) (i:ℤ):a i < a (i+1):=h.strict (by omega)
lemma Chain.separate (h:Chain a) :
   Pairwise fun i j => Disjoint (OpenGap a i) (OpenGap a j):=by
 intro i j ne
 apply Set.disjoint_left.mpr
 intro x hx hy
 rcases ne.lt_or_gt with e|e
 · exact (h.strict.monotone (show i+1 ≤ j by omega)).not_gt (hy.1.trans hx.2)
 exact (h.strict.monotone (show j+1 ≤ i by omega)).not_gt (hx.1.trans hy.2)
structure Pieces (a b:ℤ→ ℝ) where
 source:Chain a
 dest:Chain b
 localIso:∀ i,Gap a i ≃o Gap b i
namespace Pieces
variable (P:Pieces a b)
lemma lower (i:ℤ) (x:Gap a i) (hx:(x:ℝ)= a i) :
   (P.localIso i x:ℝ)= b i:=by
 let y:Gap b i:=⟨b i,le_rfl,(P.dest.step i).le⟩
 obtain ⟨z,hz⟩:=(P.localIso i).surjective y
 have h:x ≤ z:=hx.le.trans z.property.1
 have e:=(P.localIso i).monotone h
 rw [hz] at e
 exact le_antisymm e (P.localIso i x).property.1
lemma upper (i:ℤ) (x:Gap a i) (hx:(x:ℝ)= a (i+1)) :
   (P.localIso i x:ℝ)= b (i+1):=by
 let y:Gap b i:=⟨b (i+1),(P.dest.step i).le,le_rfl⟩
 obtain ⟨z,hz⟩:=(P.localIso i).surjective y
 have h:z ≤ x:=z.property.2.trans hx.symm.le
 have e:=(P.localIso i).monotone h
 rw [hz] at e
 exact le_antisymm (P.localIso i x).property.2 e
lemma joint {i j:ℤ} {x:ℝ} (hx:x∈ Gap a i) (hy:x∈ Gap a j) (h:i < j) :
   (P.localIso i ⟨x,hx⟩:ℝ)= (P.localIso j ⟨x,hy⟩:ℝ):=by
 have he:=P.source.strict.monotone (show i+1 ≤ j by omega)
 have hi:x= a (i+1):=le_antisymm hx.2 (he.trans hy.1)
 have hj:x= a j:=le_antisymm (hx.2.trans he) hy.1
 rw [P.upper i ⟨x,hx⟩ hi,P.lower j ⟨x,hy⟩ hj,P.source.strict.injective (hi.symm.trans hj)]
lemma coherent {i j:ℤ} {x:ℝ} (hx:x∈ Gap a i) (hy:x∈ Gap a j) :
   (P.localIso i ⟨x,hx⟩:ℝ)= (P.localIso j ⟨x,hy⟩:ℝ):=by
 rcases lt_trichotomy i j with h|h|h
 · exact P.joint hx hy h
 · subst j; rfl
 exact (P.joint hy hx h).symm
def value (x:ℝ):ℝ :=
 P.localIso (P.source.cover x).choose ⟨x,(P.source.cover x).choose_spec⟩
lemma on_gap {i:ℤ} {x:ℝ} (hx:x∈ Gap a i) :
   P.value x= (P.localIso i ⟨x,hx⟩:ℝ) :=
 P.coherent (P.source.cover x).choose_spec hx
lemma maps (i:ℤ):MapsTo P.value (Gap a i) (Gap b i):=by
 intro x hx
 rw [P.on_gap hx]
 exact (P.localIso i ⟨x,hx⟩).property
lemma left (i:ℤ):P.value (a i)= b i:=by
 have h:a i∈ Gap a i:=⟨le_rfl,(P.source.step i).le⟩
 rw [P.on_gap h]
 exact P.lower i _ rfl
lemma on_strict (i:ℤ):StrictMonoOn P.value (Gap a i):=by
 intro x hx y hy h
 rw [P.on_gap hx,P.on_gap hy]
 exact (P.localIso i).strictMono (show (⟨x,hx⟩:Gap a i) < ⟨y,hy⟩ from h)
end Pieces
namespace Pieces
variable (P:Pieces a b)
lemma inc:StrictMono P.value:=by
 intro x y h
 obtain ⟨i,hx⟩:=P.source.cover x
 obtain ⟨j,hy⟩:=P.source.cover y
 rcases lt_trichotomy i j with e|e|e
 · have le:=P.dest.strict.monotone (show i+1 ≤ j by omega)
   rcases hx.2.eq_or_lt with hx'|hx'
   · rcases hy.1.eq_or_lt with hy'|hy'
     · have ij:i+1 < j:=P.source.strict.lt_iff_lt.mp (hx'.symm.trans_lt (h.trans_eq hy'.symm))
       rw [hx',← hy',P.left,P.left]
       exact P.dest.strict ij
     have hlt:=P.on_strict j (show a j∈ Gap a j from ⟨le_rfl,(P.source.step j).le⟩) hy hy'
     rw [P.left] at hlt
     exact ((P.maps i hx).2.trans le).trans_lt hlt
   have hlt:=P.on_strict i hx (show a (i+1)∈ Gap a i from ⟨(P.source.step i).le,le_rfl⟩) hx'
   rw [P.left] at hlt
   exact hlt.trans_le (le.trans (P.maps j hy).1)
 · subst j; exact P.on_strict i hx hy h
 exact (not_lt_of_ge (hy.2.trans ((P.source.strict.monotone (show j+1 ≤ i by omega)).trans hx.1)) h).elim
lemma onto:Function.Surjective P.value:=by
 intro y
 obtain ⟨i,hy⟩:=P.dest.cover y
 obtain ⟨x,hx⟩:=(P.localIso i).surjective ⟨y,hy⟩
 exact ⟨x,(P.on_gap x.property).trans (congrArg Subtype.val hx)⟩
def glue:Line:=StrictMono.orderIsoOfSurjective P.value P.inc P.onto
lemma glue_on (i:ℤ) (x:Gap a i) :
   P.glue x= (P.localIso i x:ℝ):=P.on_gap x.property
lemma cuts (i:ℤ):P.glue (a i)= b i:=P.left i
lemma conj (hp:∀ i (x:Gap a i),∃ y:Gap a i,
   f x= (y:ℝ)∧g (P.localIso i x)= (P.localIso i y:ℝ)) :
   P.glue * f * P.glue⁻¹= g:=by
 apply DFunLike.ext
 intro y
 obtain ⟨x,rfl⟩:=P.glue.surjective y
 change P.glue (f (P.glue.symm (P.glue x)))= g (P.glue x)
 rw [P.glue.symm_apply_apply]
 obtain ⟨i,hi⟩:=P.source.cover x
 obtain ⟨z,hz,he⟩:=hp i ⟨x,hi⟩
 change P.glue (f (⟨x,hi⟩:Gap a i))= g (P.glue (⟨x,hi⟩:Gap a i))
 rw [hz,P.glue_on i z,P.glue_on i ⟨x,hi⟩,he]
end Pieces
abbrev Collar (t:ℤ→ ℝ) (R:ℝ) (i:ℤ):=Icc (t i - 2*R) (t i + 2*R)
def AgreesNear (f g:Line) (x:ℝ):Prop :=
 ∃ u v,u < x∧x < v∧EqOn f g (Icc u v)
lemma AgreesNear.at_point {x:ℝ} (h:AgreesNear f g x):f x= g x:=by
 obtain ⟨u,v,hu,hv,e⟩:=h
 exact e ⟨hu.le,hv.le⟩
lemma interpolate_cut {l r x:ℝ} (hx:x∈ Ioo l r) (hc:C x∈ Ioo l r) :
   ∃ J:Line,SuppIn (Icc l r) J ∧
     ∃ u v,l < u∧v < r∧u < x∧x < v∧EqOn J C (Icc u v):=by
 have h₁:C.symm l < x:=C.lt_iff_lt.mp (by rw [C.apply_symm_apply]; exact hc.1)
 have h₂:x < C.symm r:=C.lt_iff_lt.mp (by rw [C.apply_symm_apply]; exact hc.2)
 obtain ⟨u,hlu,hux⟩:=exists_between (max_lt hx.1 h₁)
 obtain ⟨v,hxv,hvr⟩:=exists_between (lt_min hx.2 h₂)
 have left:l < C u:=by
   have e:=C.strictMono ((le_max_right _ _).trans_lt hlu)
   rwa [C.apply_symm_apply] at e
 have right:C v < r:=by
   have e:=C.strictMono (hvr.trans_le (min_le_right _ _))
   rwa [C.apply_symm_apply] at e
 have hl:=(le_max_left _ _).trans_lt hlu
 have hr:=hvr.trans_le (min_le_left _ _)
 obtain ⟨L,ll,lu⟩:=L88.Barriers.two_points hl left
 obtain ⟨R,rv,rr⟩:=L88.Barriers.two_points hr right
 obtain ⟨A,aL,aC⟩:=L88.Barriers.splice lu
 obtain ⟨B,bA,bR⟩:=L88.Barriers.splice ((aC v (hux.trans hxv).le).trans rv.symm)
 have lb:B l= l:=by rw [bA _ (by linarith),aL _ hl.le,ll]
 have rb:B r= r:=by rw [bR _ hr.le,rr]
 let tile:L88.Barriers.Tile:=⟨l,r,(hx.1.trans hx.2).le⟩
 obtain ⟨J,hJ,hout⟩:=L88.Barriers.fragment (f:=B) (t:=tile) lb rb
 refine ⟨J,hout,u,v,hl,hr,hux,hxv,?_⟩
 intro y hy
 exact (hJ y ⟨hl.le.trans hy.1,hy.2.trans hr.le⟩).trans
   ((bA _ hy.2).trans (aC _ hy.1))
lemma gap_piece (ha:Chain a) {F:Line} (hF:∀ i,F (a i)= a i) (i:ℤ) :
   ∃ V:Line,SuppIn (OpenGap a i) V∧EqOn V F (Gap a i):=by
 let tile:L88.Barriers.Tile:=⟨a i,a (i+1),(ha.step i).le⟩
 obtain ⟨V,hV,hout⟩:=L88.Barriers.fragment (f:=F) (t:=tile) (hF i) (hF _)
 refine ⟨V,?_,fun x hx => hV x hx⟩
 intro x hx
 by_cases hy:x∈ Gap a i
 · rw [hV _ hy]
   rcases hy.1.eq_or_lt with e|e
   · rw [← e,hF]
   rcases hy.2.eq_or_lt with h|h
   · rw [h,hF]
   exact (hx ⟨e,h⟩).elim
 exact hout _ hy
lemma paste_gaps (ha:Chain a) {F:Line} (hF:∀ i,F (a i)= a i)
   {V:ℤ→ Line} (hv:∀ i,SuppIn (OpenGap a i) (V i))
   (he:∀ i,EqOn (V i) F (Gap a i)):paste ha.separate hv= F:=by
 apply DFunLike.ext
 intro x
 by_cases hx:∃ i,x∈ OpenGap a i
 · obtain ⟨i,hi⟩:=hx
   exact (paste_on ha.separate hv i hi).trans (he i ⟨hi.1.le,hi.2.le⟩)
 rw [paste_off ha.separate hv hx]
 obtain ⟨i,hi⟩:=ha.cover x
 rcases hi.1.eq_or_lt with e|e
 · rw [← e,hF]
 rcases hi.2.eq_or_lt with h|h
 · rw [h,hF]
 exact (hx ⟨i,e,h⟩).elim
variable {R M:ℝ}
lemma collars_apart (ht:Chain t) (wide:∀ i,4*R < t (i+1) - t i) :
   Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j):=by
 intro i j ne
 apply Set.disjoint_left.mpr
 intro x hx hy
 rcases ne.lt_or_gt with e|e
 · linarith [hx.2,hy.1,wide i,ht.strict.monotone (show i+1 ≤ j by omega)]
 linarith [hx.1,hy.2,wide j,ht.strict.monotone (show j+1 ≤ i by omega)]
structure Layers (t a:ℤ→ ℝ) (R:ℝ) (C:Line) where
 source:Chain a
 apart:Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j)
 wall:ℤ→ Line
 core:ℤ→ Line
 walls:∀ i,SuppIn (Collar t R i) (wall i)
 cores:∀ i,SuppIn (OpenGap a i) (core i)
 near:∀ i,AgreesNear (paste apart walls) C (a i)
 factor:paste apart walls * paste source.separate cores= C
lemma fragment_with (ha:Chain a)
   (hd:Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j))
   (J:ℤ→ Line) (hs:∀ i,SuppIn (Collar t R i) (J i))
   (hne:∀ i,AgreesNear (paste hd hs) C (a i)):Nonempty (Layers t a R C):=by
 let F:Line:=(paste hd hs)⁻¹ * C
 have hF:∀ i,F (a i)= a i:=by
   intro i
   change (paste hd hs).symm (C (a i))= a i
   rw [← (hne i).at_point,OrderIso.symm_apply_apply]
 choose V hv he using gap_piece ha hF
 refine ⟨⟨ha,hd,J,V,hs,hv,hne,?_⟩⟩
 rw [paste_gaps ha hF hv he]
 exact mul_inv_cancel_left _ _
lemma fragment (ha:Chain a) (ht:Chain t)
   (wide:∀ i,4*R < t (i+1) - t i) (pos:0 < R)
   (ea:∀ i,|a i - t i| ≤ R) (eb:∀ i,|C (a i) - t i| ≤ R) :
   Nonempty (Layers t a R C):=by
 have sub (i:ℤ):a i∈ Ioo (t i - 2*R) (t i + 2*R) :=
   ⟨by linarith [(abs_le.mp (ea i)).1],by linarith [(abs_le.mp (ea i)).2]⟩
 have sub' (i:ℤ):C (a i)∈ Ioo (t i - 2*R) (t i + 2*R) :=
   ⟨by linarith [(abs_le.mp (eb i)).1],by linarith [(abs_le.mp (eb i)).2]⟩
 choose J hs u v hlu hvr hux hxv he using fun i => interpolate_cut (sub i) (sub' i)
 have hd:=collars_apart ht wide
 refine fragment_with ha hd J hs ?_
 intro i
 refine ⟨u i,v i,hux i,hxv i,?_⟩
 intro x hx
 have hx':x∈ Collar t R i:=⟨(hlu i).le.trans hx.1,hx.2.trans (hvr i).le⟩
 exact (paste_on hd hs i hx').trans (he i hx)
structure Strip where
 box:ℤ→ Set ℝ
 disjoint:Pairwise fun i j => Disjoint (box i) (box j)
 entry:ℤ→ Line
 supp:∀ i,SuppIn (box i) (entry i)
namespace Strip
def total (S:Strip):Line:=paste S.disjoint S.supp
lemma on_box (S:Strip) {i:ℤ} {x:ℝ} (hx:x∈ S.box i) :
   S.total x= S.entry i x:=paste_on S.disjoint S.supp i hx
lemma off (S:Strip) {x:ℝ} (hx:¬∃ i,x∈ S.box i):S.total x= x :=
 paste_off S.disjoint S.supp hx
lemma keeps (S:Strip) {i:ℤ} {x:ℝ} (hx:x∈ S.box i):S.total x∈ S.box i:=by
 rw [S.on_box hx]
 exact (S.supp i).maps hx
def restrict {ι:Type} (S:Strip) (e:ι ↪ ℤ):Line :=
 paste (D:=fun p => S.box (e p)) (fun _ _ ne => S.disjoint (e.injective.ne ne))
   (fun p => S.supp (e p))
lemma restrict_on {ι:Type} (S:Strip) (e:ι ↪ ℤ) {p:ι} {x:ℝ}
   (hx:x∈ S.box (e p)):S.restrict e x= S.entry (e p) x :=
 paste_on (D:=fun q => S.box (e q)) (fun _ _ ne => S.disjoint (e.injective.ne ne))
   (fun q => S.supp (e q)) p hx
lemma restrict_off {ι:Type} (S:Strip) (e:ι ↪ ℤ) {x:ℝ}
   (hx:¬∃ p,x∈ S.box (e p)):S.restrict e x= x :=
 paste_off (D:=fun q => S.box (e q)) (fun _ _ ne => S.disjoint (e.injective.ne ne))
   (fun q => S.supp (e q)) hx
end Strip
abbrev Envelope (t:ℤ→ ℝ) (R:ℝ) (i:ℤ):Set ℝ :=
 Icc (t i - 3*R) (t (i+1) + 3*R)
namespace Layers
variable (L:Layers t a R C)
def nearLeft (tag:ℤ→ Bool):Strip where
 box:=Collar t R
 disjoint:=L.apart
 entry i:=if tag i then L.wall i else 1
 supp i:=by split <;> first | exact L.walls i | exact L88.Localized.SuppIn.one _
def nearRight (tag:ℤ→ Bool):Strip where
 box i:=Collar t R (i+1)
 disjoint:=fun i j ne => L.apart (show i+1≠j+1 by omega)
 entry i:=if tag (i+1) then 1 else L.wall (i+1)
 supp i:=by split <;> first | exact L.walls (i+1) | exact L88.Localized.SuppIn.one _
def middle:Strip:=⟨OpenGap a,L.source.separate,L.core,L.cores⟩
end Layers
namespace Layers
variable (L:Layers t a R C)
def strips (tag:ℤ→ Bool):Fin 3→ Strip:=![L.nearLeft tag,L.nearRight tag,L.middle]
lemma fits (tag:ℤ→ Bool) (ht:Chain t) (pos:0 < R)
   (ea:∀ i,|a i - t i| ≤ R) (j:Fin 3) (i:ℤ) :
   (L.strips tag j).box i⊆ Envelope t R i:=by
 intro x hx
 have ht':=ht.step i
 fin_cases j
 · change x∈ Collar t R i at hx
   exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
 · change x∈ Collar t R (i+1) at hx
   exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
 · change x∈ OpenGap a i at hx
   exact ⟨by linarith [hx.1,(abs_le.mp (ea i)).1],
     by linarith [hx.2,(abs_le.mp (ea (i+1))).2]⟩
end Layers
end
end K88.Trp
end

section
namespace K88.Trp
open Set
open L88.Localized (Site SuppIn)
section
variable {d:ℕ} {τ:Type} {T:τ→ Set Site} {π:ℝ→ ℝ}
variable {a b t:ℤ→ ℝ} {C f g:Line} {R M:ℝ}
structure Assignment (T:τ→ Set Site) where
 number:∀ j,T j ↪ ℤ
 unique:∀ i j,i≠j→ ∀ p q,number i p≠number j q
 cover:∀ n,∃ j p,number j p= n
 order:List τ
 nodup:order.Nodup
 full:∀ j,j∈ order
namespace Assignment
variable (P:Assignment T)
def zone (S:Strip) (j:τ):Set ℝ :=
 {x | ∃ p,x∈ S.box (P.number j p)}
lemma zones (S:Strip) :
   Pairwise fun j k => Disjoint (P.zone S j) (P.zone S k):=by
 intro i j ne
 apply Set.disjoint_left.mpr
 rintro x ⟨p,hp⟩ ⟨q,hq⟩
 exact Set.disjoint_left.mp (S.disjoint (P.unique i j ne p q)) hp hq
lemma support (S:Strip) (j:τ):SuppIn (P.zone S j) (S.restrict (P.number j)) :=
 fun _ hx => S.restrict_off (P.number j) hx
lemma combine_total (S:Strip) (u:History.Tuple d) (w:τ→ Word d)
   (hw:∀ j,eval u (w j)= S.restrict (P.number j)) :
   eval u (combine w P.order)= S.total:=by
 rw [combine_eq hw (P.zones S) (P.support S) P.order P.nodup P.full]
 apply DFunLike.ext
 intro x
 by_cases hx:∃ n,x∈ S.box n
 · obtain ⟨n,hn⟩:=hx
   obtain ⟨j,p,rfl⟩:=P.cover n
   have hj:x∈ P.zone S j:=⟨p,hn⟩
   rw [paste_on (P.zones S) (P.support S) j hj,S.restrict_on (P.number j) hn,S.on_box hn]
 rw [S.off hx]
 apply paste_off
 rintro ⟨j,p,hp⟩
 exact hx ⟨_,hp⟩
def phase (w:τ→ Fin 3→ Word d) (i:Fin 3):Word d:=combine (fun j => w j i) P.order
def join (w:τ→ Fin 3→ Word d):Word d :=
 (P.phase w 0 ++ P.phase w 1) ++ P.phase w 2
end Assignment
variable {ι:Type} {initial:ι→ Line}
end
end K88.Trp
end

section
namespace K88.Trp
open Set Local L88.Recurrence
open L88.Localized (Site shift shift_cancel chart)
section
structure GuardBand (t:ℤ→ ℝ) (R:ℝ) (a:ℤ→ ℝ):Prop where
 left:∀ i,t i - R ≤ a (2*i)
 right:∀ i,a (2*i+1) ≤ t i + R
 inner:∀ i,t i∈ Ioo (a (2*i)) (a (2*i+1))
lemma int_index {Q:ℤ→ Prop} (h:Syndetic Q):Nonempty (ℤ ≃o Subtype Q):=by
 classical
 have ex:Nonempty (Subtype Q):=by
   obtain ⟨i,hi⟩:=h.exists_site
   exact ⟨⟨i,hi⟩⟩
 have top:NoMaxOrder (Subtype Q):=by
   constructor
   intro i
   obtain ⟨j,hj⟩:=h.has_next i.property
   exact ⟨⟨j,hj.2.1⟩,hj.2.2.1⟩
 have bot:NoMinOrder (Subtype Q):=by
   constructor
   intro i
   obtain ⟨j,hj⟩:=h.has_prev i.property
   exact ⟨⟨j,hj.1⟩,hj.2.2.1⟩
 letI:=LinearLocallyFiniteOrder.succOrder (Subtype Q)
 letI:=LinearLocallyFiniteOrder.predOrder (Subtype Q)
 exact ⟨orderIsoIntOfLinearSuccPredArch.symm⟩
lemma int_next {Q:ℤ→ Prop} (e:ℤ ≃o Subtype Q) (i:ℤ) :
   Next Q (e i) (e (i+1)):=by
 refine ⟨(e i).property,(e (i+1)).property,e.strictMono (by omega),?_⟩
 intro y hy hz h
 obtain ⟨j,hj⟩:=e.surjective ⟨y,h⟩
 have l:i < j:=e.lt_iff_lt.mp (by rw [hj]; exact hy)
 have r:j < i+1:=e.lt_iff_lt.mp (by rw [hj]; exact hz)
 omega
variable {C:Sites} {D:ℤ} {r:ℕ} (P:Local.Pair C D r)
def marking:P.U.T→ Site:=fun p => shift (-P.k) p
def grid (n:ℤ):Prop:=∃ p:P.U.T,(marking P p).1= n
lemma grid_frequent:Syndetic (grid P):=by
 obtain ⟨p,hp⟩:=P.U.nonempty
 let z:=shift (-P.k) p
 have h:z∈ shifted P.U.T (-P.k):=(mem_shifted _).mpr hp
 have rule:=shifted_rule P.U.rule (-P.k)
 apply (copies (2*(-P.k).natAbs + P.U.radius) z).mono
 intro i hi
 have h':(i,z.2)∈ shifted P.U.T (-P.k):=(rule _ _ hi).mp h
 refine ⟨⟨shift (-(-P.k)) (i,z.2),h'⟩,?_⟩
 change (shift (-P.k) (shift (-(-P.k)) (i,z.2))).1= i
 rw [shift_cancel]
lemma marking_wide (hk:0 < P.k) (p q:P.U.T) (ne:p≠q) :
   (marking P p).1 + 8*P.k < (marking P q).1 ∨
     (marking P q).1 + 8*P.k < (marking P p).1:=by
 have h:=P.wide _ p.property _ q.property (fun e => ne (Subtype.ext e))
 unfold marking
 have h₁:=shift_bound p (-P.k)
 have h₂:=shift_bound q (-P.k)
 omega
def indexOfMark (hk:0 < P.k):P.U.T ≃ Subtype (grid P) :=
 Equiv.ofBijective (fun p => ⟨(marking P p).1,p,rfl⟩) (by
   constructor
   · intro p q e
     have he:(marking P p).1= (marking P q).1:=congrArg Subtype.val e
     by_contra ne
     have h:=marking_wide P hk p q ne
     omega
   rintro ⟨x,p,hp⟩
   exact ⟨p,Subtype.ext hp⟩)
def controller:P.U.T ≃ P.V.T where
 toFun p:=⟨shift P.k p,by rw [P.offset]; exact (mem_shifted P.k).mpr p.property⟩
 invFun q:=⟨shift (-P.k) q,(Set.ext_iff.mp P.offset q).mp q.property⟩
 left_inv p:=Subtype.ext (by
   change shift (-P.k) (shift P.k p)= p
   simpa using shift_cancel p (-P.k))
 right_inv q:=Subtype.ext (shift_cancel q P.k)
structure Markers where
 u:ℤ ≃ P.U.T
 bound:ℤ
 bound_pos:0 < bound
 positive:0 < P.k
 apart:∀ i,(marking P (u i)).1 + 8*P.k < (marking P (u (i+1))).1
 size:∀ i,(marking P (u (i+1))).1 ≤ (marking P (u i)).1 + bound
lemma markers (hk:0 < P.k):Nonempty (Markers P):=by
 obtain ⟨e⟩:=int_index (grid_frequent P)
 obtain ⟨B,hB,he⟩:=(grid_frequent P).bounded_gaps
 let u:=e.toEquiv.trans (indexOfMark P hk).symm
 have mark (i:ℤ):(marking P (u i)).1= (e i).val :=
   congrArg Subtype.val ((indexOfMark P hk).apply_symm_apply (e i))
 refine ⟨⟨u,B,hB,hk,?_,?_⟩⟩
 · intro i
   have h:=marking_wide P hk (u i) (u (i+1)) (u.injective.ne (by omega))
   have hlt:=(int_next e i).2.2.1
   rw [mark,mark] at h ⊢
   omega
 intro i
 rw [mark,mark]
 exact he _ _ (int_next e i)
namespace Markers
variable {P:Local.Pair C D r} (M:Markers P)
def v:ℤ ≃ P.V.T:=M.u.trans (controller P)
def mark (i:ℤ):Site:=marking P (M.u i)
def pos (i:ℤ):ℤ:=(M.mark i).1
def dir (i:ℤ):Bool:=(M.mark i).2
def t (i:ℤ):ℝ:=M.pos i
def working:ℤ:=20 * (P.k + M.bound + 10)
def tag (i:ℤ):Bool:=ternary (M.pos (i-1) + M.pos i)
lemma at_u (i:ℤ):M.mark i= shift (-P.k) (M.u i):=rfl
lemma at_v (i:ℤ):(M.v i:Site)= shift P.k (M.u i):=rfl
lemma sparse (i:ℤ):M.pos i + 8*P.k < M.pos (i+1):=M.apart i
lemma gap (i:ℤ):M.pos (i+1) ≤ M.pos i + M.bound:=M.size i
lemma work_pos:0 < M.working:=by
 unfold working
 have:=M.positive
 have:=M.bound_pos
 omega
lemma increasing:StrictMono M.pos:=by
 apply strictMono_int_of_lt_succ
 intro i
 have:=M.sparse i
 have:=M.positive
 omega
lemma covers (n:ℤ):grid P n↔∃ i,M.pos i= n:=by
 constructor
 · rintro ⟨p,hp⟩
   obtain ⟨i,rfl⟩:=M.u.surjective p
   exact ⟨i,hp⟩
 exact fun ⟨i,hi⟩ => ⟨M.u i,hi⟩
end Markers
namespace Markers
variable {P:Local.Pair C D r} (M:Markers P)
lemma chain:Chain M.t:=by
 obtain ⟨B,hB,freq⟩:=grid_frequent P
 apply Chain.of_bounds
 · intro i j h
   unfold t
   exact_mod_cast M.increasing h
 · intro x
   obtain ⟨n,_,hn,hs⟩:=freq (⌊x⌋ - B)
   obtain ⟨i,rfl⟩:=(M.covers n).mp hs
   refine ⟨i,le_trans ?_ (Int.floor_le x)⟩
   unfold t
   exact_mod_cast (show M.pos i ≤ ⌊x⌋ by omega)
 intro x
 obtain ⟨n,hn,_,hs⟩:=freq ⌈x⌉
 obtain ⟨i,rfl⟩:=(M.covers n).mp hs
 refine ⟨i,le_trans (Int.le_ceil x) ?_⟩
 unfold t
 exact_mod_cast hn
lemma spacing (i:ℤ):8 * (P.k:ℝ) < M.t (i+1) - M.t i:=by
 apply lt_sub_iff_add_lt.mpr
 rw [add_comm]
 unfold t
 exact_mod_cast M.sparse i
lemma length (i:ℤ):M.t (i+1) - M.t i ≤ (M.bound:ℝ):=by
 apply sub_le_iff_le_add.mpr
 rw [add_comm (M.bound:ℝ)]
 unfold t
 exact_mod_cast M.gap i
end Markers
end
end K88.Trp
end

section
namespace K88.Trp
open Set Local
open L88.Localized (Site chart shift Sepd)
open L88.Charts (dyad)
section
abbrev Nearby (t:ℤ→ ℝ) (i:ℤ):Set ℝ:=Icc (t (i-1)) (t (i+1))
namespace Markers
variable {C:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair C D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
def number (j:F.ι):(F.cells j).T ↪ ℤ where
 toFun p:=M.v.symm ⟨p,F.sub j p.property⟩
 inj':=by
   intro p q h
   exact Subtype.ext (congrArg (fun z:P.V.T => z.val) (M.v.symm.injective h))
lemma numbered (j:F.ι) (p:(F.cells j).T) :
   M.v (M.number F j p)= ⟨p,F.sub j p.property⟩ :=
 M.v.apply_symm_apply _
def assignment:Assignment (fun j => (F.cells j).T):=by
 classical
 have:=F.finite
 letI:=Fintype.ofFinite F.ι
 refine ⟨M.number F,?_,?_,Finset.univ.toList,Finset.nodup_toList _,by simp⟩
 · intro i j ne p q h
   apply ne
   have e:=congrArg M.v h
   rw [M.numbered,M.numbered] at e
   exact (F.unique ⟨p,F.sub i p.property⟩ i p.property).symm.trans
     ((congrArg F.tag e).trans (F.unique ⟨q,F.sub j q.property⟩ j q.property))
 intro n
 refine ⟨F.tag (M.v n),⟨M.v n,F.belongs (M.v n)⟩,?_⟩
 exact M.v.symm_apply_apply n
lemma win (A:Base.Alphabet) (j:F.ι) :
   Window (FreeGroup.lift A.B) (F.cells j).T (-(M.working:ℝ)) M.working:=by
 apply Window.ternary A (F.cells j).rule
 apply Windows.wide_separated (F.spaced j)
 have e:0 < (M.working:ℝ):=by exact_mod_cast M.work_pos
 push_cast
 linarith
end Markers
lemma fixes_integer {π:ℝ→ ℝ} (h:∀ p x,π (chart p x)= chart p (π x)) (n:ℤ) :
   π n= n:=by
 have h₀:=h (0,false) 0
 simp only [chart,Bool.false_eq_true,ite_false,neg_zero,Int.cast_zero,zero_add] at h₀
 have z:π 0= 0:=by linarith
 simpa [chart,z] using h (n,true) 0
namespace Markers
variable {C:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair C D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
def margin:ℤ:=10 * (P.k + M.bound + 10)
lemma margin_pos:0 < M.margin:=by
 unfold margin
 have:=M.positive
 have:=M.bound_pos
 omega
def box:Box where
 lo:=-(M.margin:ℝ)
 hi:=M.margin
 left:=dyad.neg_mem (intCast_mem dyad _)
 right:=intCast_mem dyad _
 proper:=neg_lt_self (by exact_mod_cast M.margin_pos)
lemma fits:M.box.In (-(M.working:ℝ)) M.working:=by
 have h:(M.margin:ℝ) < M.working:=by
   exact_mod_cast (show M.margin < M.working by
     have:=M.margin_pos
     unfold margin working at *
     omega)
 exact ⟨neg_lt_neg h,h⟩
lemma v_bounds (i:ℤ) :
   M.pos i - 2*P.k ≤ (M.v i).val.1∧(M.v i).val.1 ≤ M.pos i + 2*P.k:=by
 have hk:=M.positive
 have l:=shift_bound (M.u i) (-P.k)
 have r:=shift_bound (M.u i) P.k
 unfold pos
 rw [M.at_u,M.at_v]
 omega
end Markers
namespace Markers
variable {C:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair C D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
end Markers
end
end K88.Trp
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (Site chart Placed SuppIn region chart_injective Sepd)
open L88.Recurrence L88.Selectors
section
variable {A:Base.Alphabet} {T C V U:Sites} {α ι:Type}
   {f F:Line} {J:Set ℝ} {l r:ℝ} {D:ℤ}
lemma place (sep:Sepd T.T J) (h:SuppIn J f) :
   ∃ H,Placed T.T J f H:=by
 let D:=fun p:T.T => chart p '' J
 let H:=fun p:T.T => (pose p).put f
 have hd:Pairwise (fun p q => Disjoint (D p) (D q)):=by
   intro p q ne
   apply disjoint_left.mpr
   rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
   exact ne (Subtype.ext (sep _ p.property _ q.property _ hx _ hy he.symm))
 have hs (p:T.T):SuppIn (D p) (H p):=by
   intro x hx
   have e:=in_out p x
   have hn:coord p x ∉ J:=fun h => hx ⟨_,h,e⟩
   change (pose p).put f x= _
   conv_lhs => rw [← e]
   exact ((pose p).put_on f _).trans ((congrArg (chart p) (h _ hn)).trans e)
 refine ⟨Trp.paste hd hs,h,?_,?_⟩
 · intro p hp x hx
   exact (Trp.paste_on hd hs ⟨p,hp⟩ (show chart p x∈ D ⟨p,hp⟩ from ⟨x,hx,rfl⟩)).trans
     ((pose p).put_on f x)
 · intro x hx
   exact Trp.paste_off hd hs (fun ⟨p,hp⟩ => hx ⟨p,p.property,hp⟩)
lemma prescribed {m:Model A} (sep:Sepd T.T (Ioo l r)) {B:Box} (hb:B.In l r)
   (h:Placed T.T J f F) (hj:J⊆ m.π ⁻¹' B.closed) :
   SuppIn (target m.π T.T B) F∧Repeat m T l r F:=by
 have sub:J⊆ m.π ⁻¹' Ioo l r:=hj.trans (preimage_mono hb.sub)
 have sep':Sepd T.T (m.π ⁻¹' Ioo l r):=by
   intro p hp q hq x hx y hy e
   have he:=congrArg m.π e
   rw [m.grid,m.grid] at he
   exact sep _ hp _ hq _ hx _ hy he
 have a:=h.enlarge sub sep'
 constructor
 · intro t ht
   apply h.outside
   rintro ⟨p,hp,x,hx,rfl⟩
   exact ht ⟨p,hp,_,hj hx,(m.grid _ _).symm⟩
 refine ⟨0,?_⟩
 intro p q _
 rintro _ _ ⟨t,ht,rfl,rfl⟩
 exact ⟨f t,a.supp.maps ht,(a.inside p p.property _ ht).symm,
   (a.inside q q.property _ ht).symm⟩
lemma issue_any [Finite ι] (z:State A C α) (w:Word A.d) {B:Box}
   (W:Trp.Window (FreeGroup.lift A.B) T.T l r) (hd:unitBox.In l r)
   (hb:B.In l r) (H:ι→ Line) (hh:∀ i,SuppIn (target z.m.π T.T B) (H i) ∧
     Repeat z.m T l r (H i)) :
   ∃ (q:T.T→ Line) (out:ι→ Word A.d),
     Regular (C:=T) q∧(∀ i,Frozen (A:=A) T w (out i)) ∧
     ∀ s:History.Tuple A.d,s ∘ staticIndex A= z.m.s ∘ staticIndex A →
       (gates z T).Reads (eval s w) q→ ∀ i,eval s (out i)= H i:=by
 letI:=Fintype.ofFinite ι
 let e:=Fintype.equivFin ι
 obtain ⟨q,u,hq,hu,he⟩:=issue z w W hd hb (H ∘ e.symm) (fun i => (hh _).1) (fun i => (hh _).2)
 refine ⟨q,u ∘ e,hq,fun _ => hu _,?_⟩
 intro s hs h i
 simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he s hs h (e i)
namespace Partition
variable (P:Partition V D)
lemma unite (v:∀ i,(P.cells i).T→ Line)
   (hv:∀ i,Regular (C:=P.cells i) (v i)) :
   ∃ q:V.T→ Line,Regular (C:=V) q∧∀ i,restrict (P.sub i) q= v i:=by
 let q:=fun p:V.T => v (P.tag p) ⟨p,P.belongs p⟩
 have eq (i:P.ι) (p:(P.cells i).T):q ⟨p,P.sub i p.property⟩= v i p:=by
   have k:=P.unique ⟨p,P.sub i p.property⟩ i p.property
   unfold q
   generalize_proofs h
   revert h
   intro hh
   rw [show P.tag ⟨p,hh⟩= i from k]
   intro
   rfl
 refine ⟨q,?_,fun i => funext (eq i)⟩
 unfold Regular at hv
 choose n hn using hv
 letI:=P.finite
 obtain ⟨m,hm⟩:=(finite_range fun i => n i + (P.cells i).radius).bddAbove
 refine ⟨m,?_⟩
 intro p r he
 let i:=P.tag p
 have u:n i + (P.cells i).radius ≤ m:=hm (mem_range_self i)
 have hp:p.val∈ (P.cells i).T:=P.belongs p
 have hr:=((P.cells i).rule _ _ (word_shrink he (by omega:(P.cells i).radius ≤ m))).mp hp
 exact (eq i ⟨p,hp⟩).trans ((hn i ⟨p,hp⟩ ⟨r,hr⟩ (word_shrink he (by omega))).trans
   (eq i ⟨r,hr⟩).symm)
end Partition
lemma alter_static (z:State A C α) (sub:V.T⊆ C.T) (v:V.T→ Line)
   (h:Regular (C:=V) v) :
   (alter z sub v h).m.s ∘ staticIndex A= z.m.s ∘ staticIndex A:=by
 funext i
 exact Function.update_of_ne (static_ne A i) _ _
lemma Frozen.mono {w out:Word A.d} (h:Frozen (A:=A) T w out) (sub:T.T⊆ V.T) :
   Frozen (A:=A) V w out :=
 fun m s e eq => h m s e (fun _ ⟨p,hp,hx⟩ => eq ⟨p,sub hp,hx⟩)
lemma Frozen.alter_eq {w out:Word A.d} (h:Frozen (A:=A) V w out)
   (z:State A C α) (sub:U.T⊆ C.T) (v:U.T→ Line)
   (hv:Regular (C:=U) v) (s:V.T⊆ C.T) (d:Disjoint U.T V.T)
   (h₀:z.read w) (h₁:(alter z sub v hv).read w) :
   eval (alter z sub v hv).m.s out= eval z.m.s out:=by
 apply h z.m _ (alter_static z sub v hv)
 intro x hx
 obtain ⟨p,hp,hx⟩:=mem_band.mp hx
 rw [← gate_range z p] at hx
 obtain ⟨t,rfl⟩:=hx
 let i:C.T:=⟨p,s hp⟩
 have e:(alter z sub v hv).value i= z.value i :=
   congrFun (put_elsewhere sub s d z.value v) ⟨p,hp⟩
 exact (h₁ i t).trans (by rw [e]; exact (h₀ i t).symm)
end
end K88.Windows
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (Site chart Placed SuppIn region chart_injective Sepd shift translate)
section
variable {A:Base.Alphabet} {C V:Sites} {ι τ:Type} {D:ℤ} {r:ℕ}
   {B:Stage A} {P:Local.Pair B.C D r} (M:Markers P) (F:Partition P.V (4*M.working))
def zone (P:Local.Pair C D r):Set ℝ:=Ioo (-(P.k:ℝ)) P.k
lemma room:3*(P.k:ℝ)+5 < M.margin:=by
 exact_mod_cast (show 3*P.k+5 < M.margin by
   unfold Markers.margin
   have:=M.bound_pos
   have:=M.positive
   omega)
lemma zone_sep (P:Local.Pair C D r) (hp:0 < P.k):Sepd P.U.T (zone P):=by
 apply wide_separated P.wide
 push_cast
 linarith [(show 0 < (P.k:ℝ) by exact_mod_cast hp)]
lemma separated (j:F.ι):Sepd (F.cells j).T M.box.inner:=by
 intro p hp q hq x hx y hy e
 exact (M.win F A j).sep _ hp _ hq _ (M.fits.sub' hx) _ (M.fits.sub' hy) e
lemma gates_fit:unitBox.In (-(M.working:ℝ)) M.working:=by
 have h:1 < (M.working:ℝ):=by
   exact_mod_cast (show 1 < M.working by
     unfold Markers.working
     have:=M.positive
     have:=M.bound_pos
     omega)
 exact ⟨by change -(M.working:ℝ) < 0; linarith,h⟩
lemma broadcast [Finite ι] (z:State A B.C B.α) (hz:z∈ B.states)
   (h:ι→ Line) (hs:∀ i,SuppIn M.box.inner (h i)) :
   ∃ (v:P.V.T→ Line) (hv:Regular (C:=P.V) v) (w:F.ι→ ι→ Word A.d),
     (∀ j i,Frozen (A:=A) (F.cells j) B.access (w j i)) ∧
     ∀ j i,Placed (F.cells j).T M.box.inner (h i)
       (eval (alter z P.subV v hv).m.s (w j i)):=by
 choose H hH using fun j i => place (separated M F j) (hs i)
 have sub:M.box.inner⊆ z.m.π ⁻¹' M.box.closed:=by
   intro y hy
   have h₁:=z.m.above_base.2.1 hy.1.le
   have h₂:=z.m.above_base.2.1 hy.2.le
   change z.m.π (-(M.margin:ℝ)) ≤ _ at h₁
   change _ ≤ z.m.π (M.margin:ℝ) at h₂
   rw [← Int.cast_neg,fixes_integer z.m.grid,Int.cast_neg] at h₁
   rw [fixes_integer z.m.grid] at h₂
   exact ⟨h₁,h₂⟩
 choose q w hq hw he using fun j => issue_any z B.access (M.win F A j) (gates_fit M)
   M.fits (H j) (fun i => prescribed (M.win F A j).sep M.fits (hH j i) sub)
 obtain ⟨v,hv,eq⟩:=F.unite q hq
 let y:=alter z P.subV v hv
 have hr:=B.reads y (inside B hz P.subV v hv)
 refine ⟨v,hv,w,hw,?_⟩
 intro j i
 have e:(gates z (F.cells j)).Reads (eval y.m.s B.access) (q j):=by
   intro p x
   let a:P.V.T:=⟨p,F.sub j p.property⟩
   have k:y.value ⟨p,P.subV a.property⟩= q j p :=
     (congrFun (put_selected P.subV z.value v) a).trans (congrFun (eq j) p)
   exact (hr ⟨p,P.subV a.property⟩ x).trans (by rw [k]; rfl)
 rw [he j _ (alter_static z P.subV v hv) e i]
 exact hH j i
lemma Frozen.combine {w:Word A.d} {u:τ→ Word A.d}
   (hu:∀ j,Frozen (A:=A) V w (u j)) (L:List τ) :
   Frozen (A:=A) V w (Trp.combine u L):=by
 intro m s h e
 induction L with
 | nil => simp [Trp.combine,eval]
 | cons i l ih =>
   rw [show Trp.combine u (i::l)= u i ++ Trp.combine u l by simp [Trp.combine],
     History.append,History.append,hu i _ _ h e,ih]
def part (j:F.ι):=shift P.k ⁻¹' (F.cells j).T
lemma part_iff (p:Site) (j:F.ι):p∈ part M F j ↔
   ∃ hp:p∈ P.U.T,F.tag (controller P ⟨p,hp⟩)= j:=by
 constructor
 · intro h
   have hp:shift P.k p∈ P.V.T:=F.sub j h
   rw [P.offset] at hp
   exact ⟨(mem_shifted _).mp hp,F.unique _ j h⟩
 rintro ⟨hp,rfl⟩
 exact F.belongs (controller P ⟨p,hp⟩)
lemma all_parts {u:F.ι→ Word A.d} {s:History.Tuple A.d} {f:Line}
   (h:∀ j,Placed (part M F j) (zone P) f (eval s (u j))) (hf:SuppIn (zone P) f) :
   Placed P.U.T (zone P) f (eval s (Trp.combine u (M.assignment F).order)):=by
 let L:=(M.assignment F).order
 have cover (p:Site) (hp:p∈ P.U.T):p∈ part M F (F.tag (controller P ⟨p,hp⟩)) :=
   F.belongs (controller P ⟨p,hp⟩)
 have hd:Pairwise fun j k => Disjoint (region (part M F j) (zone P))
     (region (part M F k) (zone P)):=by
   intro j k ne
   apply disjoint_left.mpr
   rintro x ⟨p,hp,t,ht,rfl⟩ ⟨q,hq,v,hv,eq⟩
   obtain ⟨a,rfl⟩:=(part_iff M F p j).mp hp
   obtain ⟨b,rfl⟩:=(part_iff M F q k).mp hq
   have e:=zone_sep P M.positive _ b _ a _ hv _ ht eq
   subst q
   exact ne rfl
 refine ⟨hf,?_,?_⟩
 · intro p hp t ht
   let i:=F.tag (controller P ⟨p,hp⟩)
   have hi:chart p t∈ region (part M F i) (zone P):=⟨p,cover p hp,t,ht,rfl⟩
   exact (combine_inside (u:=s) (w:=u) (fun _ => rfl) hd
     (fun j => (h j).outside) (M.assignment F).nodup ((M.assignment F).full i) hi).trans
     ((h i).inside p (cover p hp) t ht)
 · intro x hx
   apply combine_outside (u:=s) (w:=u) (fun _ => rfl) (fun j => (h j).outside)
   rintro j _ ⟨p,hp,t,ht,e⟩
   obtain ⟨a,_⟩:=(part_iff M F p j).mp hp
   exact hx ⟨p,a,t,ht,e⟩
end
end K88.Windows
end

section
namespace K88.Trp
open Set
open L88.Localized (SuppIn Site)
section
namespace Seam
def owner (tag:ℤ→ Bool) (i:ℤ):=if tag i then i else i-1
def atEnd (dir:ℤ→ Bool) (slot:Bool) (j:ℤ):=if dir j= slot then j else j+1
lemma distinct (dir:ℤ→ Bool) (j:ℤ) :
   atEnd dir true j≠atEnd dir false j:=by
 cases h:dir j <;> simp [atEnd,h]
lemma allocated (dir tag:ℤ→ Bool) (i:ℤ) :
   atEnd dir true (owner tag i)= i ∨ atEnd dir false (owner tag i)= i:=by
 cases h:tag i
 · cases e:dir (i-1) <;> simp [owner,atEnd,h,e]
 · cases e:dir i <;> simp [owner,atEnd,h,e]
def domain (t:ℤ→ ℝ) (R:ℝ) (dir tag:ℤ→ Bool) (slot:Bool) (j:ℤ):Set ℝ :=
 {x | owner tag (atEnd dir slot j)= j∧x∈ Collar t R (atEnd dir slot j)}
def entry (wall:ℤ→ Line) (dir tag:ℤ→ Bool) (slot:Bool) (j:ℤ):Line :=
 if owner tag (atEnd dir slot j)= j then wall (atEnd dir slot j) else 1
variable {t a:ℤ→ ℝ} {R:ℝ} {C:Line}
lemma disjoint (hd:Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j))
   (dir tag:ℤ→ Bool) (slot:Bool) :
   Pairwise fun i j => Disjoint (domain t R dir tag slot i) (domain t R dir tag slot j):=by
 intro i j ne
 apply Set.disjoint_left.mpr
 rintro x ⟨hi,hx⟩ ⟨hj,hy⟩
 have e:atEnd dir slot i≠atEnd dir slot j:=by
   intro h
   exact ne (hi.symm.trans ((congrArg (owner tag) h).trans hj))
 exact Set.disjoint_left.mp (hd e) hx hy
def strip (L:Layers t a R C) (dir tag:ℤ→ Bool) (slot:Bool):Strip where
 box:=domain t R dir tag slot
 disjoint:=disjoint L.apart dir tag slot
 entry:=entry L.wall dir tag slot
 supp j:=by
   intro x hx
   unfold entry
   split
   · rename_i he
     exact L.walls _ x (fun h => hx ⟨he,h⟩)
   · rfl
lemma enabled (L:Layers t a R C) (dir tag:ℤ→ Bool)
   {i:ℤ} {slot:Bool} (hi:atEnd dir slot (owner tag i)= i)
   {x:ℝ} (hx:x∈ Collar t R i) :
   (strip L dir tag slot).total x= L.wall i x:=by
 have hm:x∈ (strip L dir tag slot).box (owner tag i):=by
   change x∈ domain t R dir tag slot (owner tag i)
   exact ⟨congrArg (owner tag) hi,by rw [hi]; exact hx⟩
 rw [Strip.on_box _ hm]
 change entry L.wall dir tag slot (owner tag i) x= _
 simp [entry,hi]
lemma disabled (L:Layers t a R C) (dir tag:ℤ→ Bool)
   {i:ℤ} {slot:Bool} (hi:atEnd dir slot (owner tag i)≠i)
   {x:ℝ} (hx:x∈ Collar t R i) :
   (strip L dir tag slot).total x= x:=by
 apply Strip.off
 rintro ⟨j,hj,hy⟩
 have eq:atEnd dir slot j= i:=by
   by_contra ne
   exact Set.disjoint_left.mp (L.apart ne) hy hx
 exact hi (by rw [(congrArg (owner tag) eq).symm.trans hj,eq])
end Seam
namespace Seam
variable {t a:ℤ→ ℝ} {R:ℝ} {C:Line}
lemma split_eq (L:Layers t a R C) (dir tag:ℤ→ Bool) :
   (strip L dir tag true).total * (strip L dir tag false).total= paste L.apart L.walls:=by
 apply DFunLike.ext
 intro x
 change (strip L dir tag true).total ((strip L dir tag false).total x)= _
 by_cases hx:∃ i,x∈ Collar t R i
 · obtain ⟨i,hi⟩:=hx
   rw [paste_on L.apart L.walls i hi]
   rcases allocated dir tag i with h|h
   · have other:atEnd dir false (owner tag i)≠i :=
       fun e => distinct dir _ (h.trans e.symm)
     rw [disabled L dir tag other hi,enabled L dir tag h hi]
   have other:atEnd dir true (owner tag i)≠i :=
     fun e => distinct dir _ (e.trans h.symm)
   rw [enabled L dir tag h hi,disabled L dir tag other ((L.walls i).maps hi)]
 have off (slot:Bool):¬∃ j,x∈ (strip L dir tag slot).box j :=
   fun ⟨_,hj⟩ => hx ⟨_,hj.2⟩
 rw [Strip.off _ (off false),Strip.off _ (off true),paste_off L.apart L.walls hx]
lemma fits (L:Layers t a R C) (dir tag:ℤ→ Bool) (slot:Bool)
   (ht:Chain t) (pos:0 < R) (j:ℤ) :
   (strip L dir tag slot).box j⊆ Envelope t R j:=by
 intro x hx
 have e:x∈ Collar t R (atEnd dir slot j):=hx.2
 have h:=ht.step j
 unfold atEnd at e
 split at e <;> exact ⟨by linarith [e.1],by linarith [e.2]⟩
end Seam
variable {t a b:ℤ→ ℝ} {R M:ℝ} {C f g:Line}
namespace Layers
variable (L:Layers t a R C)
end Layers
namespace Assignment
variable {τ:Type} {T:τ→ Set Site} {π:ℝ→ ℝ}
variable (P:Assignment T)
end Assignment
end
end K88.Trp
end

section
namespace K88.Trp
open Set
open L88.Localized (SuppIn Site)
section
variable {a b t:ℤ→ ℝ} {C f g:Line} {R M:ℝ}
lemma GuardBand.chain (h:GuardBand t R a) (ht:Chain t)
   (wide:∀ i,4*R < t (i+1) - t i) (pos:0 < R) :
   Chain a:=by
 apply Chain.of_bounds
 · apply strictMono_int_of_lt_succ
   intro n
   obtain ⟨i,hi⟩:∃ i:ℤ,n= 2*i ∨ n= 2*i+1:=⟨n/2,by omega⟩
   rcases hi with e|e
   · rw [e]; exact (h.inner i).1.trans (h.inner i).2
   rw [e,show 2*i+1+1=2*(i+1) by omega]
   linarith [h.right i,h.left (i+1),wide i]
 · intro x
   obtain ⟨i,hi⟩:=ht.cover x
   exact ⟨2*i,(h.inner i).1.le.trans hi.1⟩
 intro x
 obtain ⟨i,hi⟩:=ht.cover x
 exact ⟨2*(i+1)+1,hi.2.trans (h.inner (i+1)).2.le⟩
lemma GuardBand.bound (ha:GuardBand t R a) (hb:GuardBand t R b) (ht:Chain t)
   (size:∀ i,t (i+1) - t i ≤ M) (hc:∀ i,C (a i)= b i) (x:ℝ) :
   |C x - x| ≤ M + R:=by
 obtain ⟨i,hi⟩:=ht.cover x
 have l:=C.strictMono ((ha.inner i).1.trans_le hi.1)
 have r:=C.strictMono (hi.2.trans_lt (ha.inner (i+1)).2)
 rw [hc] at l r
 exact abs_le.mpr ⟨by linarith [hb.left i,hi.2,size i],
   by linarith [hb.right (i+1),hi.1,size i]⟩
lemma interpolate_band {l r u v:ℝ} (h:u < v)
   (hl:l < u) (hr:v < r) (left:l < C u) (right:C v < r) :
   ∃ J:Line,SuppIn (Icc l r) J∧EqOn J C (Icc u v):=by
 obtain ⟨L,ll,lu⟩:=L88.Barriers.two_points hl left
 obtain ⟨R,rv,rr⟩:=L88.Barriers.two_points hr right
 obtain ⟨A,aL,aC⟩:=L88.Barriers.splice lu
 obtain ⟨B,bA,bR⟩:=L88.Barriers.splice ((aC v h.le).trans rv.symm)
 have lb:B l= l:=by rw [bA _ (hl.trans h).le,aL _ hl.le,ll]
 have rb:B r= r:=by rw [bR _ hr.le,rr]
 let tile:L88.Barriers.Tile:=⟨l,r,(hl.trans (h.trans hr)).le⟩
 obtain ⟨J,hJ,hout⟩:=L88.Barriers.fragment (f:=B) (t:=tile) lb rb
 refine ⟨J,hout,?_⟩
 intro y hy
 exact (hJ y ⟨hl.le.trans hy.1,hy.2.trans hr.le⟩).trans
   ((bA _ hy.2).trans (aC _ hy.1))
structure Guarded (t a:ℤ→ ℝ) (R:ℝ) (C:Line) extends Layers t t R C where
 band:GuardBand t R a
 agree:∀ i,EqOn (paste apart walls) C (Gap a (2*i))
lemma GuardBand.inside (ha:GuardBand t R a) (pos:0 < R) (i:ℤ) :
   Gap a (2*i)⊆ Collar t R i:=by
 intro x hx
 exact ⟨by linarith [ha.left i,hx.1],by linarith [ha.right i,hx.2]⟩
lemma GuardBand.interpolation (ha:GuardBand t R a) (hb:GuardBand t R b)
   (pos:0 < R) (hc:∀ i,C (a i)= b i) (i:ℤ) :
   ∃ J:Line,SuppIn (Collar t R i) J∧EqOn J C (Gap a (2*i)):=by
 apply interpolate_band ((ha.inner i).1.trans (ha.inner i).2)
 · linarith [ha.left i]
 · linarith [ha.right i]
 · rw [hc]
   linarith [hb.left i]
 · rw [hc]
   linarith [hb.right i]
lemma with_walls (ha:GuardBand t R a) (ht:Chain t)
   (wide:∀ i,4*R < t (i+1) - t i) (pos:0 < R)
   (J:ℤ→ Line) (hs:∀ i,SuppIn (Collar t R i) (J i))
   (he:∀ i,EqOn (J i) C (Gap a (2*i))) :
   ∃ L:Guarded t a R C,L.wall= J:=by
 let hd:=collars_apart ht wide
 have ag (i:ℤ):EqOn (paste hd hs) C (Gap a (2*i)):=by
   intro x hx
   exact (paste_on hd hs i (ha.inside pos i hx)).trans (he i hx)
 have near (i:ℤ):AgreesNear (paste hd hs) C (t i) :=
   ⟨_,_,(ha.inner i).1,(ha.inner i).2,ag i⟩
 let H:=(paste hd hs)⁻¹ * C
 have fixed (i:ℤ):H (t i)= t i:=by
   change (paste hd hs).symm (C (t i))= t i
   rw [← (near i).at_point,OrderIso.symm_apply_apply]
 choose V hv eq using gap_piece ht fixed
 refine ⟨⟨⟨ht,hd,J,V,hs,hv,near,?_⟩,ha,ag⟩,rfl⟩
 rw [paste_gaps ht fixed hv eq]
 exact mul_inv_cancel_left _ _
lemma guarded (ha:GuardBand t R a) (hb:GuardBand t R b) (ht:Chain t)
   (wide:∀ i,4*R < t (i+1) - t i) (pos:0 < R)
   (hc:∀ i,C (a i)= b i):Nonempty (Guarded t a R C):=by
 choose J hs he using ha.interpolation hb pos hc
 exact (with_walls ha ht wide pos J hs he).nonempty
namespace Guarded
variable (L:Guarded t a R C)
def J:Line:=paste L.apart L.walls
lemma core_formula (i:ℤ) {x:ℝ} (hx:x∈ OpenGap t i) :
   L.core i x= L.J.symm (C x):=by
 apply L.J.injective
 rw [L.J.apply_symm_apply]
 have e:=DFunLike.congr_fun L.factor x
 change L.J (paste L.source.separate L.cores x)= C x at e
 rw [paste_on L.source.separate L.cores i hx] at e
 exact e
lemma fixed (i:ℤ) {x:ℝ} (hx:x∈ Gap a (2*i)):L.J.symm (C x)= x:=by
 have h:L.J x= C x:=L.agree i hx
 rw [← h,L.J.symm_apply_apply]
end Guarded
namespace Ends
open Seam (owner atEnd entry distinct allocated)
def domain (B:ℤ→ Set ℝ) (dir tag:ℤ→ Bool) (slot:Bool) (j:ℤ):Set ℝ :=
 {x | owner tag (atEnd dir slot j)= j∧x∈ B (atEnd dir slot j)}
lemma disjoint {B:ℤ→ Set ℝ} (hd:Pairwise fun i j => Disjoint (B i) (B j))
   (dir tag:ℤ→ Bool) (slot:Bool) :
   Pairwise fun i j => Disjoint (domain B dir tag slot i) (domain B dir tag slot j):=by
 intro i j ne
 apply Set.disjoint_left.mpr
 rintro x ⟨hi,hx⟩ ⟨hj,hy⟩
 have e:atEnd dir slot i≠atEnd dir slot j:=by
   intro h
   exact ne (hi.symm.trans ((congrArg (owner tag) h).trans hj))
 exact Set.disjoint_left.mp (hd e) hx hy
def strip (S:Strip) (dir tag:ℤ→ Bool) (slot:Bool):Strip where
 box:=domain S.box dir tag slot
 disjoint:=disjoint S.disjoint dir tag slot
 entry:=entry S.entry dir tag slot
 supp j:=by
   intro x hx
   unfold entry
   split
   · rename_i he
     exact S.supp _ x (fun h => hx ⟨he,h⟩)
   · rfl
lemma enabled (S:Strip) (dir tag:ℤ→ Bool)
   {i:ℤ} {slot:Bool} (hi:atEnd dir slot (owner tag i)= i)
   {x:ℝ} (hx:x∈ S.box i) :
   (strip S dir tag slot).total x= S.entry i x:=by
 have hm:x∈ (strip S dir tag slot).box (owner tag i):=by
   change x∈ domain S.box dir tag slot (owner tag i)
   exact ⟨congrArg (owner tag) hi,by rw [hi]; exact hx⟩
 rw [Strip.on_box _ hm]
 change entry S.entry dir tag slot (owner tag i) x= _
 simp [entry,hi]
lemma disabled (S:Strip) (dir tag:ℤ→ Bool)
   {i:ℤ} {slot:Bool} (hi:atEnd dir slot (owner tag i)≠i)
   {x:ℝ} (hx:x∈ S.box i) :
   (strip S dir tag slot).total x= x:=by
 apply Strip.off
 rintro ⟨j,hj,hy⟩
 have eq:atEnd dir slot j= i:=by
   by_contra ne
   exact Set.disjoint_left.mp (S.disjoint ne) hy hx
 exact hi (by rw [(congrArg (owner tag) eq).symm.trans hj,eq])
lemma split_eq (S:Strip) (dir tag:ℤ→ Bool) :
   (strip S dir tag true).total * (strip S dir tag false).total= paste S.disjoint S.supp:=by
 apply DFunLike.ext
 intro x
 change (strip S dir tag true).total ((strip S dir tag false).total x)= _
 by_cases hx:∃ i,x∈ S.box i
 · obtain ⟨i,hi⟩:=hx
   rw [paste_on S.disjoint S.supp i hi]
   rcases allocated dir tag i with h|h
   · have other:atEnd dir false (owner tag i)≠i :=
       fun e => distinct dir _ (h.trans e.symm)
     rw [disabled S dir tag other hi,enabled S dir tag h hi]
   have other:atEnd dir true (owner tag i)≠i :=
     fun e => distinct dir _ (e.trans h.symm)
   rw [enabled S dir tag h hi,disabled S dir tag other ((S.supp i).maps hi)]
 have off (slot:Bool):¬∃ j,x∈ (strip S dir tag slot).box j :=
   fun ⟨_,hj⟩ => hx ⟨_,hj.2⟩
 rw [Strip.off _ (off false),Strip.off _ (off true),paste_off S.disjoint S.supp hx]
end Ends
namespace Guarded
variable (L:Guarded t a R C)
def interiors:Strip where
 box i:=OpenGap t (i-1)
 entry i:=L.core (i-1)
 disjoint:=fun _ _ ne => L.source.separate (by omega)
 supp i:=L.cores (i-1)
def seams:Strip:=⟨Collar t R,L.apart,L.wall,L.walls⟩
lemma interiors_total:L.interiors.total= paste L.source.separate L.cores:=by
 apply DFunLike.ext
 intro x
 by_cases h:∃ i,x∈ OpenGap t i
 · obtain ⟨i,hi⟩:=h
   have he:x∈ L.interiors.box (i+1):=by
     change x∈ OpenGap t (i+1-1)
     rwa [show i+1-1=i by omega]
   rw [Strip.on_box _ he,paste_on L.source.separate L.cores i hi]
   change L.core (i+1-1) x= _
   rw [show i+1-1=i by omega]
 rw [Strip.off _ (show ¬∃ i,x∈ L.interiors.box i from fun ⟨i,hi⟩ => h ⟨i-1,hi⟩),
   paste_off L.source.separate L.cores h]
def slots (dir tag:ℤ→ Bool):Fin 3→ Strip :=
 ![L.seams,Ends.strip L.interiors dir tag true,Ends.strip L.interiors dir tag false]
lemma slots_product (dir tag:ℤ→ Bool) :
   (L.slots dir tag 0).total * (L.slots dir tag 1).total * (L.slots dir tag 2).total= C:=by
 change L.seams.total * (Ends.strip L.interiors dir tag true).total *
   (Ends.strip L.interiors dir tag false).total= C
 rw [mul_assoc,Ends.split_eq]
 change L.seams.total * L.interiors.total= C
 rw [L.interiors_total]
 exact L.factor
end Guarded
namespace Guarded
variable (L:Guarded t a R C)
lemma end_fits (dir tag:ℤ→ Bool) (slot:Bool) (i:ℤ) :
   (Ends.strip L.interiors dir tag slot).box i⊆ Nearby t i:=by
 intro x hx
 have e:x∈ OpenGap t (Seam.atEnd dir slot i - 1):=hx.2
 unfold Seam.atEnd at e
 split at e
 · have r:=e.2
   rw [sub_add_cancel] at r
   exact ⟨e.1.le,(r.trans (L.source.step i)).le⟩
 rw [show i+1-1=i by omega] at e
 exact ⟨((L.source.strict (show i-1 < i by omega)).trans e.1).le,e.2.le⟩
lemma fits (dir tag:ℤ→ Bool) (wide:∀ i,4*R < t (i+1) - t i)
   (pos:0 < R) (j:Fin 3) (i:ℤ) :
   (L.slots dir tag j).box i⊆ Nearby t i:=by
 fin_cases j
 · intro x hx
   change x∈ Collar t R i at hx
   have h:=wide (i-1)
   rw [sub_add_cancel] at h
   exact ⟨by linarith [hx.1],by linarith [hx.2,wide i]⟩
 · exact L.end_fits dir tag true i
 · exact L.end_fits dir tag false i
end Guarded
namespace Assignment
variable {τ:Type} {T:τ→ Set Site} {π:ℝ→ ℝ} {B:τ→ Box}
variable (Q:Assignment T)
def outputs (L:Guarded t a R C) (dir tag:ℤ→ Bool) (j:τ) (i:Fin 3):Line :=
 (L.slots dir tag i).restrict (Q.number j)
lemma read_guarded {d:ℕ} (L:Guarded t a R C) (dir tag:ℤ→ Bool)
   (u:History.Tuple d) (w:τ→ Fin 3→ Word d)
   (hw:∀ j i,eval u (w j i)= Q.outputs L dir tag j i) :
   eval u (Q.join w)= C:=by
 have read (i:Fin 3):eval u (Q.phase w i)= (L.slots dir tag i).total :=
   Q.combine_total _ u _ (fun j => hw j i)
 rw [join,History.append,History.append,read,read,read]
 exact L.slots_product dir tag
end Assignment
end
end K88.Trp
end

section
namespace K88.Rc
open Set
section
variable {α β:Type*} {E:ℕ × α→ Chart} {t:β→ Chart} {S:Line}
 {b:Chart} {c:α→ Chart} {p:β→ Line} {q K M:Line}
structure Frame (α β:Type*) where
 E:ℕ × α→ Chart
 t:β→ Chart
 S:Line
 b:Chart
 c:α→ Chart
 tower:Tower E t S
 sep:Sepd c
 first:∀ i x,E (0,i) x= b (c i x)
namespace Frame
def initial (D:Chart) (hc:Sepd c) (ht:Sepd t)
   (hd:∀ j x,t j x ∉ range D):Frame α β where
 E:=copies (shift D) (D.comp small) c
 t:=t
 S:=shift D
 b:=D.comp small
 c:=c
 tower:=make_tower D hc ht hd
 sep:=hc
 first i x:=layer_zero _ _ _
variable (f:Frame α β)
lemma extract_on (q:Line) (x:ℝ) :
   f.tower.entry q (f.b x)= f.b (paste f.sep (fun _ => q) x):=by
 by_cases hx:Hit f.c x
 · obtain ⟨i,y,rfl⟩:=hx
   rw [paste_on,← f.first,f.tower.entry_on,f.first]
 rw [paste_off f.sep _ hx]
 apply f.tower.entry_off
 rintro ⟨i,y,hy⟩
 rw [f.first] at hy
 exact hx ⟨i,y,f.b.inj hy⟩
def ratio (p p':β→ Line):=solve f.tower.toSetup (fun j => p' j * (p j)⁻¹)
def repair (p p':β→ Line) (M:Line) :=
 paste f.sep (fun _ => f.ratio p p') * M
end Frame
structure Record (α β:Type*) where
 f:Frame α β
 p:β→ Line
 q:Line
 K:Line
 M:Line
namespace Record
def start (f:Frame α β) (p:β→ Line):Record α β :=
 let q:=solve f.tower.toSetup p
 ⟨f,p,q,f.tower.entry q,paste f.sep (fun _ => q)⟩
def assign (a:Record α β) (p':β→ Line):Record α β :=
 ⟨a.f,p',change a.f.tower.toSetup a.p p' a.q,
   a.f.tower.adjust a.p p' a.K,a.f.repair a.p p' a.M⟩
structure Good (a:Record α β):Prop where
 stores:Stored a.f.E a.f.t a.f.S a.p a.q a.K
 readout:∀ x,a.K (a.f.b x)= a.f.b (a.M x)
lemma start_good (f:Frame α β) (p:β→ Line):(start f p).Good :=
 ⟨f.tower.store p,f.extract_on _⟩
variable {a a':Record α β}
lemma Good.copy (h:a.Good) (i:α) (x:ℝ) :
   a.M (a.f.c i x)= a.f.c i (a.q x):=by
 apply a.f.b.inj
 rw [← h.readout,← a.f.first,h.stores.first,a.f.first]
lemma Good.hit (h:a.Good) (x:ℝ):Hit a.f.c (a.M x)↔Hit a.f.c x:=by
 constructor
 · rintro ⟨i,y,hy⟩
   exact ⟨i,a.q.symm y,a.M.injective (by rw [h.copy,OrderIso.apply_symm_apply,hy])⟩
 · rintro ⟨i,y,rfl⟩
   exact ⟨i,_,(h.copy i y).symm⟩
lemma Good.same_off (h:a.Good) (p':β→ Line) {x:ℝ} (hx:¬ Hit a.f.c x) :
   (a.assign p').M x= a.M x :=
 paste_off a.f.sep (fun _ => a.f.ratio a.p p') (mt (h.hit x).mp hx)
lemma Good.terminal_change (h:a.Good) (p':β→ Line):(a.assign p').Good where
 stores:=a.f.tower.revise h.stores p'
 readout x:=by
   change a.f.tower.entry (a.f.ratio a.p p') (a.K (a.f.b x)) =
     a.f.b (paste a.f.sep (fun _ => a.f.ratio a.p p') (a.M x))
   rw [h.readout,a.f.extract_on]
structure Lift (a a':Record α β) (L:LiftRel):Prop where
 calls:∀ i,L.maps (a.f.E i) (a'.f.E i)
 slots:∀ j,L.maps (a.f.t j) (a'.f.t j)
 shift:L.maps a.f.S a'.f.S
 band:L.maps a.f.b a'.f.b
 target:∀ i,L.maps (a.f.c i) (a'.f.c i)
 entries:∀ j,L.maps (a.p j) (a'.p j)
 param:L.maps a.q a'.q
 internal:L.maps a.K a'.K
 external:L.maps a.M a'.M
lemma Good.enlarge (h:a.Good) {L:LiftRel} (l:Lift a a' L):a'.Good where
 stores:=LiftRel.stored l.calls l.slots l.entries l.param l.shift l.internal h.stores
 readout:=LiftRel.agree (L.comp l.internal l.band)
   (L.comp l.band l.external) h.readout
inductive Step:Record α β→ Record α β→ Prop
 | change (a:Record α β) (p':β→ Line):Step a (a.assign p')
 | lift {a a':Record α β} {L:LiftRel} (l:Lift a a' L):Step a a'
lemma Good.steps (h:a.Good) (s:Relation.ReflTransGen Step a a'):a'.Good:=by
 induction s with
 | refl => exact h
 | tail _ e ih =>
   cases e with
   | change p' => exact ih.terminal_change p'
   | lift l => exact ih.enlarge l
lemma stable (f:Frame α β) (p:β→ Line)
   (s:Relation.ReflTransGen Step (start f p) a) :
   (a.q * a.f.S * a.q⁻¹ * a.f.S⁻¹= a.K) ∧
   (∀ x,a.K (a.f.b x)= a.f.b (a.M x)) ∧
   (∀ i x,a.M (a.f.c i x)= a.f.c i (a.q x)) ∧
   (∀ w j x,a.q (slot a.f.E a.f.t (w,j) x) =
     slot a.f.E a.f.t (w,j) (a.p j x)) ∧
   (∀ p' x,¬ Hit a.f.c x→ (a.assign p').M x= a.M x):=by
 have h:=(start_good f p).steps s
 exact ⟨h.stores.extract,h.readout,h.copy,h.stores.at_slot,
   fun p' _ hx => h.same_off p' hx⟩
end Record
end
end K88.Rc
end

section
namespace K88.Rc.Record
open Set
section
variable {α β:Type*} {a:Record α β}
lemma Good.same_off_band (h:a.Good) (p':β→ Line) {x:ℝ}
   (hx:x ∉ range a.f.b):(a.assign p').K x= a.K x:=by
 change a.f.tower.entry (a.f.ratio a.p p') (a.K x)= a.K x
 apply a.f.tower.entry_off
 rintro ⟨i,y,hy⟩
 have hb:a.f.b (a.f.c i y)= a.K x:=(a.f.first i y).symm.trans hy
 refine hx ⟨a.M.symm (a.f.c i y),a.K.injective ?_⟩
 rw [h.readout,OrderIso.apply_symm_apply,hb]
lemma Good.correspond (h:a.Good) (p':β→ Line) :
   (a.assign p').K * a.K⁻¹= a.f.b.put ((a.assign p').M * a.M⁻¹):=by
 ext x
 by_cases hx:x∈ range a.f.b
 · obtain ⟨y,rfl⟩:=hx
   obtain ⟨z,rfl⟩:=a.M.surjective y
   rw [Chart.put_on,← h.readout z]
   change (a.assign p').K (a.K.symm (a.K (a.f.b z))) =
     a.f.b ((a.assign p').M (a.M.symm (a.M z)))
   rw [OrderIso.symm_apply_apply,OrderIso.symm_apply_apply]
   exact (h.terminal_change p').readout z
 rw [Chart.put_off _ _ hx]
 change (a.assign p').K (a.K.symm x)= x
 have ha:a.K.symm x ∉ range a.f.b:=by
   rintro ⟨y,hy⟩
   refine hx ⟨a.M y,?_⟩
   rw [← h.readout,hy,OrderIso.apply_symm_apply]
 rw [h.same_off_band p' ha,OrderIso.apply_symm_apply]
lemma initial_read (f:Frame α β) (p:β→ Line) :
   (start f p).K= f.b.put (start f p).M:=by
 ext x
 by_cases hx:x∈ range f.b
 · obtain ⟨y,rfl⟩:=hx
   rw [Chart.put_on]
   exact (start_good f p).readout y
 rw [Chart.put_off _ _ hx]
 apply f.tower.entry_off
 rintro ⟨i,y,hy⟩
 exact hx ⟨f.c i y,(f.first i y).symm.trans hy⟩
def transport (a:Record α β) (L:LiftRel)
   {e':ℕ × α→ Chart} {t':β→ Chart} {S':Line} {b':Chart} {c':α→ Chart}
   (he:∀ i,L.maps (a.f.E i) (e' i)) (ht:∀ j,L.maps (a.f.t j) (t' j))
   (hs:L.maps a.f.S S') (hb:L.maps a.f.b b') (hc:∀ i,L.maps (a.f.c i) (c' i))
   (p':β→ Line) (q' K' M':Line):Record α β where
 f:=⟨e',t',S',b',c',LiftRel.tower he ht hs a.f.tower,
   LiftRel.sep hc a.f.sep,
   fun i => LiftRel.agree (he (0,i)) (L.comp hb (hc i)) (a.f.first i)⟩
 p:=p'
 q:=q'
 K:=K'
 M:=M'
end
end K88.Rc.Record
end

section
namespace K88.Rc.Access
open Set
section
variable {ι:Type*} {I O Y:ι→ Chart} {W U V C:Line} {q:ι→ Line}
def Reads (W:Line) (I O:ι→ Chart) (q:ι→ Line):Prop :=
 ∀ i x,W (I i x)= O i (q i x)
lemma Reads.hit (h:Reads W I O q) (x:ℝ) :
   Hit O (W x)↔Hit I x:=by
 constructor
 · rintro ⟨i,y,hy⟩
   exact ⟨i,(q i).symm y,W.injective (by rw [h i,OrderIso.apply_symm_apply,hy])⟩
 · rintro ⟨i,y,rfl⟩
   exact ⟨i,_,(h i y).symm⟩
lemma Reads.conj (h:Reads W I O q) (hi:Sepd I) (ho:Sepd O)
   (S:ι→ Line) :
   W * paste hi S * W⁻¹= paste ho (fun i => q i * S i * (q i)⁻¹):=by
 ext x
 obtain ⟨y,rfl⟩:=W.surjective x
 change W (paste hi S (W.symm (W y)))= _
 rw [OrderIso.symm_apply_apply]
 by_cases hy:Hit I y
 · obtain ⟨i,t,rfl⟩:=hy
   rw [paste_on,h i,h i,paste_on]
   change O i (q i (S i t))= O i (q i (S i ((q i).symm (q i t))))
   rw [OrderIso.symm_apply_apply]
 rw [paste_off hi S hy,paste_off ho _ (mt (h.hit y).mp hy)]
lemma paste_quot (hi:Sepd I) (p r:ι→ Line) :
   paste hi p * (paste hi r)⁻¹= paste hi (fun i => p i * (r i)⁻¹):=by
 ext x
 obtain ⟨y,rfl⟩:=(paste hi r).surjective x
 change paste hi p ((paste hi r).symm (paste hi r y))= _
 rw [OrderIso.symm_apply_apply]
 by_cases hy:Hit I y
 · obtain ⟨i,t,rfl⟩:=hy
   rw [paste_on,paste_on,paste_on]
   change I i (p i t)= I i (p i ((r i).symm (r i t)))
   rw [OrderIso.symm_apply_apply]
 rw [paste_off hi p hy,paste_off hi r hy,paste_off hi _ hy]
lemma transfer (ho:Sepd O) (hy:Sepd Y) (b:ι→ Chart)
   (hc:∀ i x,C (Y i x)= O i (b i x)) (p:ι→ Line) :
   C⁻¹ * paste ho (fun i => (b i).put (p i)) * C= paste hy p:=by
 ext x
 apply C.injective
 change C (C.symm (paste ho (fun i => (b i).put (p i)) (C x)))= _
 rw [OrderIso.apply_symm_apply]
 by_cases hx:Hit Y x
 · obtain ⟨i,y,rfl⟩:=hx
   rw [paste_on,hc,hc,paste_on,Chart.put_on]
 rw [paste_off hy p hx]
 by_cases h:Hit O (C x)
 · obtain ⟨i,t,ht⟩:=h
   have hb:t ∉ range (b i):=by
     rintro ⟨z,rfl⟩
     exact hx ⟨i,z,C.injective ((hc i z).trans ht)⟩
   rw [← ht,paste_on,Chart.put_off _ _ hb]
 exact paste_off ho _ h
def read {G:Type*} [Group G] (w u v c:G):G :=
 c⁻¹ * (w * u * w⁻¹ * v⁻¹) * c
lemma map_read {G H:Type*} [Group G] [Group H] (φ:G →* H) (w u v c:G) :
   φ (read w u v c)= read (φ w) (φ u) (φ v) (φ c):=by
 simp only [read,map_mul,map_inv]
lemma read_quot (W W' U V C:Line) :
   read W' U V C * (read W U V C)⁻¹ =
     C⁻¹ * (W' * U * W'⁻¹ * (W * U * W⁻¹)⁻¹) * C:=by
 unfold read
 group
variable {α β:ι→ Type*} {A:∀ i,Record (α i) (β i)}
lemma terminal (h:∀ i,(A i).Good)
   (hw:Reads W I O (fun i => (A i).q)) (j:∀ i,β i) :
   Reads W (fun i => (I i).comp ((A i).f.t (j i)))
     (fun i => (O i).comp ((A i).f.t (j i))) (fun i => (A i).p (j i)):=by
 intro i x
 rw [Chart.comp_apply,hw i,(h i).stores.terminal,Chart.comp_apply]
lemma initial (hi:Sepd I) (ho:Sepd O) (hy:Sepd Y)
   (f:∀ i,Frame (α i) (β i)) (p:∀ i,β i→ Line)
   (hw:Reads W I O (fun i => (Record.start (f i) (p i)).q))
   (hc:∀ i x,C (Y i x)= O i ((f i).b x)) :
   read W (paste hi (fun i => (f i).S)) (paste ho (fun i => (f i).S)) C =
     paste hy (fun i => (Record.start (f i) (p i)).M):=by
 unfold read
 rw [hw.conj hi ho,paste_quot]
 have e (i:ι):=((Record.start_good (f i) (p i)).stores.extract).trans
   (Record.initial_read (f i) (p i))
 exact (congrArg (fun g:ι→ Line => C⁻¹ * paste ho g * C) (funext e)).trans
   (transfer ho hy (fun i => (f i).b) hc _)
lemma update (hi:Sepd I) (ho:Sepd O) (hy:Sepd Y)
   (h:∀ i,(A i).Good) (p':∀ i,β i→ Line)
   (hw:Reads W I O (fun i => (A i).q)) {W':Line}
   (hw':Reads W' I O (fun i => ((A i).assign (p' i)).q))
   (hc:∀ i x,C (Y i x)= O i ((A i).f.b x)) (V:Line) :
   let U:=paste hi (fun i => (A i).f.S)
   read W' U V C * (read W U V C)⁻¹ =
     paste hy (fun i => ((A i).assign (p' i)).M * (A i).M⁻¹):=by
 dsimp only
 rw [read_quot,hw'.conj hi ho,hw.conj hi ho,paste_quot]
 have e (i:ι) :
     ((A i).assign (p' i)).q * (A i).f.S * ((A i).assign (p' i)).q⁻¹ *
     ((A i).q * (A i).f.S * (A i).q⁻¹)⁻¹ =
     (A i).f.b.put (((A i).assign (p' i)).M * (A i).M⁻¹):=by
   rw [← (h i).correspond (p' i),← (h i).stores.extract,
       ← ((h i).terminal_change (p' i)).stores.extract]
   unfold Record.assign
   dsimp only
   group
 exact (congrArg (fun g:ι→ Line => C⁻¹ * paste ho g * C) (funext e)).trans
   (transfer ho hy (fun i => (A i).f.b) hc _)
end
end K88.Rc.Access
end

section
namespace K88.Rc.Access
open Set
section
variable {ι:Type*} {I I' O O' Y Y':ι→ Chart}
variable {U U' V V' C C' W W':Line} {S S' q q':ι→ Line} {L:LiftRel}
structure Held (I:ι→ Chart) (S:ι→ Line) (U:Line):Prop where
 acts:Reads U I I S
 support:∃ F:Set ℝ,IsClosed F∧(∀ x∈ F,Hit I x)∧∀ x ∉ F,U x= x
lemma Held.eq (h:Held I S U) (hi:Sepd I):U= paste hi S:=by
 ext x
 by_cases hx:Hit I x
 · obtain ⟨i,y,rfl⟩:=hx
   rw [h.acts i,paste_on]
 obtain ⟨F,_,inside,off⟩:=h.support
 rw [off x (mt (inside x) hx),paste_off hi _ hx]
lemma guarded (hi:Sepd I) (hl:LocallyFinite (fun i => range (I i)))
   (hS:∀ i x,x ∉ Ioo (0:ℝ) 1→ S i x= x):Held I S (paste hi S) where
 acts i x:=paste_on hi S i x
 support:=by
   let D:=fun i => (I i) '' Icc (0:ℝ) 1
   have lf:LocallyFinite D:=hl.subset fun i => image_subset_range _ _
   refine ⟨⋃ i,D i,lf.isClosed_iUnion (fun i => (isCompact_Icc.image (I i).cont).isClosed),
     ?_,?_⟩
   · intro x hx
     obtain ⟨i,y,_,rfl⟩:=mem_iUnion.mp hx
     exact ⟨i,y,rfl⟩
   · intro x hx
     by_cases ht:Hit I x
     · obtain ⟨i,y,rfl⟩:=ht
       have hy:y ∉ Ioo (0:ℝ) 1 :=
         fun e => hx (mem_iUnion.mpr ⟨i,y,Ioo_subset_Icc_self e,rfl⟩)
       rw [paste_on,hS i y hy]
     exact paste_off hi S ht
lemma Reads.lift (h:Reads W I O q) (hw:L.maps W W')
   (hi:∀ i,L.maps (I i) (I' i)) (ho:∀ i,L.maps (O i) (O' i))
   (hq:∀ i,L.maps (q i) (q' i)):Reads W' I' O' q' :=
 fun i => LiftRel.agree (L.comp hw (hi i)) (L.comp (ho i) (hq i)) (h i)
lemma Held.lift (h:Held I S U) (hu:L.maps U U')
   (hi:∀ i,L.maps (I i) (I' i)) (hs:∀ i,L.maps (S i) (S' i))
   (hg:∀ F,IsOpen F→ EqOn U id F→ EqOn U' id (L.π ⁻¹' F)) :
   Held I' S' U' where
 acts:=h.acts.lift hu hi hi hs
 support:=by
   obtain ⟨F,hF,inside,off⟩:=h.support
   exact ⟨L.π ⁻¹' F,hF.preimage (L.mono.continuous_of_surjective L.onto),
     fun x hx => (LiftRel.hit hi x).mpr (inside _ hx),
     fun x hx => hg _ hF.isOpen_compl (fun y hy => off y hy) hx⟩
variable {α β:ι→ Type*} {A A':∀ i,Record (α i) (β i)}
structure Controller (I O Y:ι→ Chart) (A:∀ i,Record (α i) (β i))
   (W U C:Line):Prop where
 ins:Sepd I
 outs:Sepd O
 targets:Sepd Y
 good:∀ i,(A i).Good
 reads:Reads W I O (fun i => (A i).q)
 shift:Held I (fun i => (A i).f.S) U
 strips:∀ i x,C (Y i x)= O i ((A i).f.b x)
lemma Controller.lift (h:Controller I O Y A W U C)
   (hi:∀ i,L.maps (I i) (I' i)) (ho:∀ i,L.maps (O i) (O' i))
   (hy:∀ i,L.maps (Y i) (Y' i)) (ha:∀ i,Record.Lift (A i) (A' i) L)
   (hw:L.maps W W') (hu:L.maps U U') (hc:L.maps C C')
   (hg:∀ F,IsOpen F→ EqOn U id F→ EqOn U' id (L.π ⁻¹' F)) :
   Controller I' O' Y' A' W' U' C' where
 ins:=LiftRel.sep hi h.ins
 outs:=LiftRel.sep ho h.outs
 targets:=LiftRel.sep hy h.targets
 good i:=(h.good i).enlarge (ha i)
 reads:=h.reads.lift hw hi ho (fun i => (ha i).param)
 shift:=h.shift.lift hu hi (fun i => (ha i).shift) hg
 strips i:=LiftRel.agree (L.comp hc (hy i)) (L.comp (ho i) (ha i).band) (h.strips i)
lemma Controller.revise (h:Controller I O Y A W U C)
   (p':∀ i,β i→ Line) (hw:Reads W' I O (fun i => ((A i).assign (p' i)).q))
   (V:Line) :
   Controller I O Y (fun i => (A i).assign (p' i)) W' U C ∧
   read W' U V C * (read W U V C)⁻¹ =
     paste h.targets (fun i => ((A i).assign (p' i)).M * (A i).M⁻¹):=by
 refine ⟨⟨h.ins,h.outs,h.targets,fun i => (h.good i).terminal_change (p' i),
   hw,h.shift,h.strips⟩,?_⟩
 conv_lhs => rw [h.shift.eq h.ins]
 exact update h.ins h.outs h.targets h.good p' h.reads hw h.strips V
end
end K88.Rc.Access
end

section
namespace K88.Rc.Access
open Set
section
variable {d:ℕ} {ι κ:Type*} {α β:ι→ Type*}
   {I O Y:ι→ Chart} {J:κ→ Chart}
def repair (w u v c:Word d):Word d :=
 (read (FreeGroup.mk w) (FreeGroup.mk u) (FreeGroup.mk v) (FreeGroup.mk c)).toWord
lemma eval_repair (s:History.Tuple d) (w u v c:Word d) :
   eval s (repair w u v c)= read (eval s w) (eval s u) (eval s v) (eval s c):=by
 simp only [eval,repair,FreeGroup.mk_toWord,map_read]
lemma flatten (hy:Sepd Y) (hj:Sepd J)
   {E:∀ i,α i→ Chart} (he:∀ i,Sepd (E i))
   (tag:∀ i,α i→ κ)
   (place:∀ i j x,Y i (E i j x)= J (tag i j) x)
   (f:∀ i,α i→ Line) (g:κ→ Line)
   (same:∀ i j,g (tag i j)= f i j)
   (rest:∀ k,g k≠1→ ∃ i j,tag i j= k) :
   paste hy (fun i => paste (he i) (f i))= paste hj g:=by
 ext x
 by_cases hx:∃ i j t,Y i (E i j t)= x
 · obtain ⟨i,j,t,rfl⟩:=hx
   rw [paste_on,paste_on,place,place,paste_on,same]
 have left:paste hy (fun i => paste (he i) (f i)) x= x:=by
   by_cases ha:Hit Y x
   · obtain ⟨i,t,rfl⟩:=ha
     have hn:¬ Hit (E i) t:=by
       rintro ⟨j,y,rfl⟩
       exact hx ⟨i,j,y,rfl⟩
     rw [paste_on,paste_off (he i) _ hn]
   exact paste_off hy _ ha
 rw [left]
 by_cases h:Hit J x
 · obtain ⟨k,t,rfl⟩:=h
   have hg:g k= 1:=by
     by_contra hn
     obtain ⟨i,j,rfl⟩:=rest k hn
     exact hx ⟨i,j,t,place i j t⟩
   rw [paste_on,hg]
   rfl
 exact (paste_off hj _ h).symm
structure Alignment (Y:ι→ Chart) (E:∀ i,α i→ Chart)
   (J:κ→ Chart) (H:κ→ ℤ) (tag:∀ i,α i→ κ):Prop where
 place:∀ i j x,Y i (E i j x)= J (tag i j) x
 active:∀ i j,H (tag i j)= 1
 cover:∀ k,H k≠0→ ∃ i j,tag i j= k
variable {E:∀ i,α i→ Chart} {H:κ→ ℤ} {tag:∀ i,α i→ κ}
lemma Alignment.enlarge (a:Alignment Y E J H tag)
   {Y':ι→ Chart} {E':∀ i,α i→ Chart} {J':κ→ Chart} {L:LiftRel}
   (hy:∀ i,L.maps (Y i) (Y' i)) (he:∀ i j,L.maps (E i j) (E' i j))
   (hj:∀ k,L.maps (J k) (J' k)):Alignment Y' E' J' H tag where
 place i j:=LiftRel.agree (L.comp (hy i) (he i j)) (hj (tag i j)) (a.place i j)
 active:=a.active
 cover:=a.cover
lemma Alignment.initial (a:Alignment Y E J H tag)
   (hy:Sepd Y) (he:∀ i,Sepd (E i)) (hj:Sepd J)
   {q:ι→ Line} {Q:κ→ Line} (hq:∀ i j,Q (tag i j)= q i) :
   paste hy (fun i => paste (he i) (fun _ => q i)) =
     paste hj (fun k => Q k ^ H k):=by
 apply flatten hy hj he tag a.place
 · intro i j
   rw [a.active,zpow_one,hq]
 · intro k h
   apply a.cover k
   intro hh
   exact h (by rw [hh,zpow_zero])
lemma Alignment.revise (a:Alignment Y E J H tag)
   (hy:Sepd Y) (he:∀ i,Sepd (E i)) (hj:Sepd J)
   {q q':ι→ Line} {Q Q':κ→ Line}
   (hq:∀ i j,Q (tag i j)= q i) (hq':∀ i j,Q' (tag i j)= q' i) :
   paste hy (fun i => paste (he i) (fun _ => q' i * (q i)⁻¹)) =
     paste hj (fun k => Q' k ^ H k * (Q k ^ H k)⁻¹):=by
 apply flatten hy hj he tag a.place
 · intro i j
   rw [a.active,zpow_one,zpow_one,hq,hq']
 · intro k h
   apply a.cover k
   intro hh
   exact h (by simp only [hh,zpow_zero,mul_inv_cancel])
variable {A:∀ i,Record (α i) (β i)} {w u v c:Word d} {s t:History.Tuple d}
lemma ratio (a:Record κ ι) (p':ι→ Line) :
   (a.assign p').M * a.M⁻¹ =
     paste a.f.sep (fun _ => (a.assign p').q * a.q⁻¹):=by
 simp only [Record.assign,Frame.repair,Frame.ratio,change,mul_inv_cancel_right]
end
end K88.Rc.Access
end

section
namespace K88.Rc.Access
open Set
section
variable {ι:Type*} {I O Y X:ι→ Chart} {U V W W' C:Line}
   {α β:ι→ Type*} {A:∀ i,Record (α i) (β i)}
def terminalChart (I:ι→ Chart) (A:∀ i,Record (α i) (β i)) (j:∀ i,β i)
   (i:ι):Chart:=(I i).comp ((A i).f.t (j i))
lemma terminal_sep (h:Sepd I) (A:∀ i,Record (α i) (β i))
   (j:∀ i,β i):Sepd (terminalChart I A j) :=
 fun _ _ _ _ eq => h eq
lemma wanders {S:Line} {b:Chart} (h:Sepd (layer S b)) :
   Trp.Wanders S (range b):=by
 intro n m hnm
 apply Set.disjoint_left.mpr
 rintro z ⟨_,⟨x,rfl⟩,rfl⟩ ⟨_,⟨y,rfl⟩,e⟩
 exact hnm (h (i:=n) (j:=m) (x:=x) (y:=y) e.symm)
lemma shift_lift {S S':Line} {b b':Chart} {L:LiftRel}
   (hs:L.maps S S') (hb:L.maps b b') (h:Sepd (layer S b)) :
   Sepd (layer S' b'):=by
 have e (n:ℕ) (x:ℝ):L.π (layer S' b' n x)= layer S b n (L.π x):=by
   induction n with
   | zero => rw [layer_zero,layer_zero,L.proj hb]
   | succ n ih => rw [← layer_step,← layer_step,L.proj hs,ih]
 intro n m x y eq
 have he:=congrArg L.π eq
 rw [e,e] at he
 exact h he
def program {S:Line} {b:Chart} (h:Sepd (layer S b)) (m:Line):Line :=
 Trp.stack (wanders h) (h:=b.put m) (fun _ hx => b.put_off _ hx)
lemma program_read {S:Line} {b:Chart} (h:Sepd (layer S b)) (m:Line) :
   program h m * S * (program h m)⁻¹ * S⁻¹= b.put m :=
 Trp.stack_comm (wanders h) (h:=b.put m) (fun _ hx => b.put_off _ hx)
lemma fixed_extract (hi:Sepd I) (ho:Sepd O) (hy:Sepd Y)
   (j:∀ i,β i) (S:ι→ Line) (b:ι→ Chart)
   (hs:∀ i,Sepd (layer (S i) (b i))) (m:ι→ Line)
   (h:∀ i,(A i).Good)
   (hw:Reads W I O (fun i => (A i).q))
   (hp:∀ i,(A i).p (j i)= program (hs i) (m i))
   (hc:∀ i x,C (Y i x)= terminalChart O A j i (b i x)) :
   read W (paste (terminal_sep hi A j) S) (paste (terminal_sep ho A j) S) C =
     paste hy m:=by
 have r:Reads W (terminalChart I A j) (terminalChart O A j)
     (fun i => program (hs i) (m i)):=by
   intro i x
   dsimp only
   rw [← hp i]
   exact terminal h hw j i x
 unfold read
 rw [r.conj _ (terminal_sep ho A j),paste_quot]
 have e:=fun i => program_read (hs i) (m i)
 exact (congrArg (fun g:ι→ Line => C⁻¹ * paste (terminal_sep ho A j) g * C)
   (funext e)).trans (transfer (terminal_sep ho A j) hy b hc m)
lemma fixed_held (hi:Sepd I) (ho:Sepd O) (j:∀ i,β i)
   (h:∀ i,(A i).Good) (p':∀ i,β i→ Line)
   (hw:Reads W I O (fun i => (A i).q))
   (hw':Reads W' I O (fun i => ((A i).assign (p' i)).q))
   (hp:∀ i,p' i (j i)= (A i).p (j i))
   {S:ι→ Line} (hu:Held (terminalChart I A j) S U) (V C:Line) :
   read W' U V C= read W U V C:=by
 have r:Reads W (terminalChart I A j) (terminalChart O A j)
     (fun i => (A i).p (j i)):=terminal h hw j
 have r':Reads W' (terminalChart I A j) (terminalChart O A j)
     (fun i => (A i).p (j i)):=by
   intro i x
   dsimp only
   rw [← hp i]
   exact terminal (A:=fun i => (A i).assign (p' i))
     (fun i => (h i).terminal_change (p' i)) hw' j i x
 unfold read
 rw [hu.eq (terminal_sep hi A j),r.conj _ (terminal_sep ho A j),
     r'.conj _ (terminal_sep ho A j)]
variable {d:ℕ}
def exposeWord (w u v:Word d):Word d :=
 ((FreeGroup.mk v)⁻¹ * FreeGroup.mk w * FreeGroup.mk u).toWord
lemma eval_expose (s:History.Tuple d) (w u v:Word d) :
   eval s (exposeWord w u v)= (eval s v)⁻¹ * eval s w * eval s u:=by
 simp only [eval,exposeWord,FreeGroup.mk_toWord,map_mul,map_inv]
end
end K88.Rc.Access
end

section
namespace K88.Rc.Access
open Set
section
variable {ι:Type*} {I O Y:ι→ Chart} {F:Line}
lemma keeps (hy:Sepd Y) (hf:∀ x,¬ Hit Y x→ F x= x)
   (i:ι) {x:ℝ} (hx:x∈ range (Y i)):F x∈ range (Y i):=by
 let V:=⋃ j:{j:ι // i≠j},range (Y j.val)
 have hv:IsOpen V:=isOpen_iUnion (fun j => (Y j.val).open_range)
 have hd:Disjoint (range (Y i)) V:=by
   apply Set.disjoint_left.mpr
   rintro z ⟨y,rfl⟩ hz
   obtain ⟨j,t,ht⟩:=mem_iUnion.mp hz
   exact j.property (hy ht.symm)
 have inc:uIcc x (F x)⊆ range (Y i) ∪ V:=by
   intro y hy'
   have hh:Hit Y y:=by
     by_contra hn
     have he:=hf y hn
     have ne:x≠y:=fun e => hn ⟨i,e ▸ hx⟩
     rcases mem_uIcc.mp hy' with h|h
     · exact h.2.not_gt (by simpa only [he] using F.strictMono (lt_of_le_of_ne h.1 ne))
     · exact h.1.not_gt (by simpa only [he] using F.strictMono (lt_of_le_of_ne h.2 ne.symm))
   obtain ⟨j,t,rfl⟩:=hh
   by_cases e:i= j
   · subst j
     exact Or.inl ⟨t,rfl⟩
   exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,t,rfl⟩)
 exact isPreconnected_uIcc.subset_left_of_subset_union (Y i).open_range hv hd inc
   ⟨x,left_mem_uIcc,hx⟩ right_mem_uIcc
lemma supported_paste (hy:Sepd Y) (hf:∀ x,¬ Hit Y x→ F x= x) :
   ∃ m:ι→ Line,paste hy m= F:=by
 have hinv (x:ℝ) (hx:¬ Hit Y x):F.symm x= x:=by
   apply F.injective
   rw [OrderIso.apply_symm_apply,hf x hx]
 have exists_m (i:ι):∃ m:Line,∀ x,Y i (m x)= F (Y i x):=by
   choose f he using fun x:ℝ => keeps hy hf i (mem_range_self x)
   have mono:StrictMono f:=by
     intro x y h
     rcases (Y i).sign with hi|hi
     · apply hi.lt_iff_lt.mp
       rw [he,he]
       exact F.strictMono (hi h)
     apply hi.lt_iff_gt.mp
     rw [he,he]
     exact F.strictMono (hi h)
   have onto:Function.Surjective f:=by
     intro y
     obtain ⟨x,hx⟩:=keeps hy hinv i (mem_range_self y)
     refine ⟨x,(Y i).inj ?_⟩
     rw [he,hx,OrderIso.apply_symm_apply]
   exact ⟨StrictMono.orderIsoOfSurjective f mono onto,he⟩
 choose m hm using exists_m
 refine ⟨m,?_⟩
 ext x
 by_cases h:Hit Y x
 · obtain ⟨i,t,rfl⟩:=h
   rw [paste_on,hm]
 rw [paste_off hy _ h,hf _ h]
variable {α β:ι→ Type*} {d:ℕ}
end
end K88.Rc.Access
end

section
namespace K88.Trp
open Set Local
open L88.Localized (Site chart shift SuppIn)
open Rc (Chart LiftRel)
section
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
def radius:ℤ:=5 * (P.k + M.bound + 10)
lemma rad_lt:0 < M.radius∧M.radius < M.margin:=by
 have:=M.positive
 have:=M.bound_pos
 unfold radius margin
 omega
lemma rad_lt':-(M.radius:ℝ) < M.radius :=
 neg_lt_self (by exact_mod_cast M.rad_lt.1)
def template (sense:Bool):Chart :=
 let c:=Chart.interval (-(M.radius:ℝ)) M.radius M.rad_lt'
 if sense then c else c.flip
lemma template_range (sense:Bool) :
   range (M.template sense)= Ioo (-(M.radius:ℝ)) M.radius:=by
 let c:=Chart.interval (-(M.radius:ℝ)) M.radius M.rad_lt'
 have he:range c.flip= range c:=by
   ext y
   constructor
   · rintro ⟨x,rfl⟩
     exact ⟨-x,rfl⟩
   rintro ⟨x,rfl⟩
   exact ⟨-x,by simp⟩
 cases sense
 · change range c.flip= _
   rw [he]
   exact Chart.interval_range _ _ M.rad_lt'
 · exact Chart.interval_range _ _ M.rad_lt'
lemma template_positive:StrictMono (M.template true):=by
 intro x y xy
 have h:(orderIsoIooNegOneOne ℝ x:ℝ) < (orderIsoIooNegOneOne ℝ y:ℝ) :=
   (orderIsoIooNegOneOne ℝ).strictMono xy
 exact div_lt_div_of_pos_right (add_lt_add_right
   (mul_lt_mul_of_pos_left h (sub_pos.mpr M.rad_lt')) _) (by norm_num)
lemma template_negative:StrictAnti (M.template false) :=
 fun _ _ h => M.template_positive (neg_lt_neg h)
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
lemma radius_fits (i:ℤ) :
   (M.v i).val.1 - M.radius < M.pos (i-1)∧M.pos (i+1) < (M.v i).val.1 + M.radius:=by
 have h₁:=M.gap (i-1)
 rw [sub_add_cancel] at h₁
 have h₂:=M.gap i
 have e:=M.v_bounds i
 have:=M.positive
 have:=M.bound_pos
 unfold radius
 omega
lemma template_near (i:ℤ) (sense:Bool) :
   Nearby M.t i⊆ range ((pose (M.v i)).comp (M.template sense)):=by
 intro x hx
 have l:((M.v i).val.1:ℝ) - M.radius < M.t (i-1):=by
   unfold t
   exact_mod_cast (M.radius_fits i).1
 have r:M.t (i+1) < ((M.v i).val.1:ℝ) + M.radius:=by
   unfold t
   exact_mod_cast (M.radius_fits i).2
 have h:Windows.coord (M.v i) x∈ range (M.template sense):=by
   rw [M.template_range]
   unfold Windows.coord
   split_ifs <;> constructor <;> linarith [hx.1,hx.2]
 obtain ⟨y,hy⟩:=h
 refine ⟨y,?_⟩
 change chart (M.v i) (M.template sense y)= x
 rw [hy,Windows.in_out]
lemma reaches_lift (i:ℤ) {sense:Bool} {L:Cover} {c:Chart}
   (hc:L.maps (M.template sense) c) :
   Nearby M.t i⊆ range ((pose (M.v i)).comp c):=by
 intro x hx
 have h:L.maps ((pose (M.v i)).comp (M.template sense)) ((pose (M.v i)).comp c) :=
   by have h':=L.comp (pose_map L (M.v i)) hc; exact h'
 apply (LiftRel.full h x).mpr
 apply M.template_near
 have e (k:ℤ):L.π (M.t k)= M.t k :=
   fixes_integer (fun p => L.proj (pose_map L p)) _
 exact ⟨(e _).symm.le.trans (L.mono hx.1),(L.mono hx.2).trans (e _).le⟩
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
lemma sep (j:F.ι) (sense:Bool) :
   Rc.Sepd (fun p:(F.cells j).T => (pose p).comp (M.template sense)):=by
 intro p q x y h
 have sub (u:ℝ):M.template sense u∈ Ioo (-(M.radius:ℝ)) M.radius:=by
   rw [← M.template_range sense]
   exact mem_range_self _
 have hwide:2 * (M.radius:ℝ) ≤ (↑(4*M.working:ℤ):ℝ):=by
   have:=M.margin_pos
   have:=M.rad_lt
   unfold working margin radius at *
   exact_mod_cast (show 2 * M.radius ≤ 4*M.working by unfold working radius; omega)
 exact Subtype.ext (Windows.wide_separated (F.spaced j) hwide _ p.property _ q.property
   _ (sub x) _ (sub y) h)
lemma sep_lift (j:F.ι) {sense:Bool} {L:Cover} {c:Chart}
   (hc:L.maps (M.template sense) c) :
   Rc.Sepd (fun p:(F.cells j).T => (pose p).comp c) :=
 LiftRel.sep (L:=L.toLiftRel) (fun p => by
   have h:=L.comp (pose_map L p) hc
   exact h) (M.sep F j sense)
end Markers
namespace Strip
variable {ι:Type} (S:Strip) (e:ι ↪ ℤ) {Y:ι→ Chart}
lemma on_chart (sep:Rc.Sepd Y) (sub:∀ p,S.box (e p)⊆ range (Y p))
   (p:ι) (x:ℝ):S.restrict e (Y p x)= S.entry (e p) (Y p x):=by
 by_cases h:Y p x∈ S.box (e p)
 · exact S.restrict_on e h
 rw [S.supp _ _ h]
 apply S.restrict_off
 rintro ⟨q,hq⟩
 obtain ⟨y,hy⟩:=sub q hq
 exact h ((sep hy) ▸ hq)
lemma outside (sub:∀ p,S.box (e p)⊆ range (Y p))
   (x:ℝ) (h:¬ Rc.Hit Y x):S.restrict e x= x:=by
 apply S.restrict_off
 rintro ⟨p,hp⟩
 exact h ⟨p,sub p hp⟩
end Strip
def profileAt (p:Site) (f:Line) (x:ℝ):ℝ :=
 Windows.coord p (f (chart p x))
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
variable {a:ℤ→ ℝ} {R:ℝ} {C:Line}
def Repeats (G:Guarded M.t a R C):Prop :=
 ∃ s,∀ i j,label s (M.v i)= label s (M.v j)→ ∀ k:Fin 3,∀ x,
   profileAt (M.v i) ((G.slots M.dir M.tag k).entry i) x =
   profileAt (M.v j) ((G.slots M.dir M.tag k).entry j) x
lemma in_target (G:Guarded M.t a R C)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
   {sense:Bool} {L:Cover} {c:Chart}
   (hc:L.maps (M.template sense) c) (j:F.ι) (k:Fin 3) (p:(F.cells j).T) :
   (G.slots M.dir M.tag k).box (M.number F j p)⊆ range ((pose p).comp c):=by
 have h:=M.reaches_lift (M.number F j p) hc
 rw [M.numbered] at h
 exact (G.fits M.dir M.tag wide pos k _).trans h
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) (F:Windows.Partition P.V (4*M.working))
variable {a:ℤ→ ℝ} {R:ℝ} {C:Line}
lemma terminal (G:Guarded M.t a R C) (repeated:M.Repeats G)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
   {sense:Bool} {L:Cover} {c:Chart}
   (hc:L.maps (M.template sense) c) (j:F.ι) (k:Fin 3) :
   ∃ m:(F.cells j).T→ Line,Rc.paste (M.sep_lift F j hc) m =
     (M.assignment F).outputs G M.dir M.tag j k∧Regular (C:=F.cells j) m:=by
 let Y:=fun p:(F.cells j).T => (pose p).comp c
 let e:=M.number F j
 let S:=G.slots M.dir M.tag k
 have sub:∀ p,S.box (e p)⊆ range (Y p):=M.in_target F G wide pos hc j k
 have sep:Rc.Sepd Y:=M.sep_lift F j hc
 obtain ⟨m,hm⟩:=Rc.Access.supported_paste sep (S.outside e sub)
 obtain ⟨s,hs⟩:=repeated
 refine ⟨m,hm,s,?_⟩
 have act (p:(F.cells j).T) (x:ℝ) :
     profileAt p (S.entry (e p)) (c x)= c (m p x):=by
   have h:=S.on_chart e sep sub p x
   rw [← hm,Rc.paste_on] at h
   unfold profileAt
   change chart p (c (m p x))= S.entry (e p) (chart p (c x)) at h
   rw [← h,Windows.out_in]
 intro p q h
 apply DFunLike.ext
 intro x
 apply c.inj
 rw [← act,← act]
 have he:=hs (M.number F j p) (M.number F j q)
 rw [M.numbered,M.numbered] at he
 exact he h k _
end Markers
end
end K88.Trp
end

section
namespace K88.Rc
open Set
section
variable {α β:Type*}
def inner:Chart:=small.comp (Chart.interval (-2) (-1) (by norm_num))
def spare (n:ℕ):Chart :=
 small.comp (Chart.interval (n:ℝ) (n+1) (by linarith))
lemma spare_sep:Sepd spare:=by
 intro n m x y h
 let d (k:ℕ):=Chart.interval (k:ℝ) (k+1) (by linarith)
 have h':d n x= d m y:=small.inj h
 have hx:(n:ℝ) < d n x∧d n x < n+1:=Chart.interval_mem _ _ _ _
 have hy:(m:ℝ) < d m y∧d m y < m+1:=Chart.interval_mem _ _ _ _
 rcases lt_trichotomy n m with a | a | a
 · have hn:(n:ℝ)+1 ≤ m:=by exact_mod_cast (show n+1 ≤ m by omega)
   linarith
 · exact a
 · have hm:(m:ℝ)+1 ≤ n:=by exact_mod_cast (show m+1 ≤ n by omega)
   linarith
lemma spare_outside (n:ℕ) (x:ℝ):spare n x ∉ range inner:=by
 rintro ⟨y,h⟩
 let d:=Chart.interval (-2) (-1) (by norm_num)
 let e:=Chart.interval (n:ℝ) (n+1) (by linarith)
 have h':d y= e x:=small.inj h
 have ha:-2 < d y∧d y < -1:=Chart.interval_mem _ _ _ _
 have hb:(n:ℝ) < e x∧e x < n+1:=Chart.interval_mem _ _ _ _
 linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma small_mem (x:ℝ):small x∈ Ioo (0:ℝ) 1:=Chart.interval_mem _ _ _ x
lemma inner_mem (x:ℝ):inner x∈ Ioo (0:ℝ) 1:=small_mem _
def pack {c:α→ Chart} (hc:Sepd c) (i:β→ ℕ) (hi:Function.Injective i) :
   Frame α β :=
 Frame.initial inner (t:=fun j => spare (i j)) hc
   (fun _ _ _ _ h => hi (spare_sep h)) (fun _ _ => spare_outside _ _)
lemma paste_id {c:α→ Chart} (hc:Sepd c) :
   paste hc (fun _ => 1)= 1:=by
 ext x
 by_cases hx:Hit c x
 · obtain ⟨i,y,rfl⟩:=hx
   rw [paste_on]
   rfl
 · exact paste_off hc (fun _ => 1) hx
lemma empty_start (f:Frame α β) :
   (Record.start f (fun _ => 1)).q= 1∧(Record.start f (fun _ => 1)).M= 1:=by
 simp only [Record.start,solve_one,paste_id,and_self]
end
end K88.Rc
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (SuppIn)
open Rc (Chart small spare inner)
section
def Inside (I:Set ℝ) (c:Chart):Prop :=
 ∃ a b,Icc a b⊆ I∧∀ x,c x∈ Icc a b
variable {c d:Chart} {l r:ℝ} {I:Set ℝ}
lemma Inside.sub (h:Inside I c) (x:ℝ):c x∈ I:=by
 obtain ⟨_,_,k,h⟩:=h
 exact k (h x)
lemma Inside.comp (h:Inside I c) (d:Chart):Inside I (c.comp d):=by
 obtain ⟨a,b,k,h⟩:=h
 exact ⟨a,b,k,fun x => h (d x)⟩
lemma Inside.interval (h:Inside (Ioo l r) c) :
   ∃ a b,l < a∧a < b∧b < r∧range c= Ioo a b:=by
 obtain ⟨u,v,k,h⟩:=h
 have ub:BddAbove (range c):=⟨v,by rintro _ ⟨x,rfl⟩; exact (h x).2⟩
 have lb:BddBelow (range c):=⟨u,by rintro _ ⟨x,rfl⟩; exact (h x).1⟩
 have ne:=range_nonempty c
 have eq:range c= Ioo (sInf (range c)) (sSup (range c)):=by
   ext t
   constructor
   · rintro ⟨x,rfl⟩
     have aux (y z:ℝ) (hy:c y < c x) (hz:c x < c z) :
         c x∈ Ioo (sInf (range c)) (sSup (range c)) :=
       ⟨(csInf_le lb (mem_range_self y)).trans_lt hy,hz.trans_le (le_csSup ub (mem_range_self z))⟩
     rcases c.sign with m|m
     · exact aux (x-1) (x+1) (m (by linarith)) (m (by linarith))
     exact aux (x+1) (x-1) (m (by linarith)) (m (by linarith))
   intro ht
   obtain ⟨a,ha,he⟩:=exists_lt_of_csInf_lt ne ht.1
   obtain ⟨b,hb,hf⟩:=exists_lt_of_lt_csSup ne ht.2
   exact c.convex.out ha hb ⟨he.le,hf.le⟩
 have uv:u ≤ v:=(h 0).1.trans (h 0).2
 have hw:=ne
 rw [eq] at hw
 obtain ⟨w,h₁,h₂⟩:=hw
 have hw:=h₁.trans h₂
 refine ⟨_,_,(k (left_mem_Icc.mpr uv)).1.trans_le (le_csInf ne ?_),hw,
   (csSup_le ne ?_).trans_lt (k (right_mem_Icc.mpr uv)).2,eq⟩
 · rintro _ ⟨x,rfl⟩; exact (h x).1
 · rintro _ ⟨x,rfl⟩; exact (h x).2
lemma stretch (h:Inside (Ioo l r) c) (k:Inside (Ioo l r) d)
   (a:Aligned c d):∃ f:Line,SuppIn (Ioo l r) f∧∀ x,f (c x)= d x:=by
 obtain ⟨u,v,lu,uv,vr,hc⟩:=h.interval
 obtain ⟨s,t,ls,st,tr,hd⟩:=k.interval
 let i:ℝ ≃ Ioo u v:=Equiv.ofBijective (fun x => ⟨c x,hc ▸ mem_range_self x⟩)
   ⟨fun _ _ e => c.inj (congrArg Subtype.val e),by
     rintro ⟨x,hx⟩
     obtain ⟨y,rfl⟩:x∈ range c:=hc.symm ▸ hx
     exact ⟨y,rfl⟩⟩
 let j:ℝ ≃ Ioo s t:=Equiv.ofBijective (fun x => ⟨d x,hd ▸ mem_range_self x⟩)
   ⟨fun _ _ e => d.inj (congrArg Subtype.val e),by
     rintro ⟨x,hx⟩
     obtain ⟨y,rfl⟩:x∈ range d:=hd.symm ▸ hx
     exact ⟨y,rfl⟩⟩
 let e:Ioo u v ≃o Ioo s t:={ i.symm.trans j with
   map_rel_iff':=by
     intro x y
     obtain ⟨x,rfl⟩:=i.surjective x
     obtain ⟨y,rfl⟩:=i.surjective y
     simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
     change d x ≤ d y↔c x ≤ c y
     rcases a with ⟨a,b⟩|⟨a,b⟩
     · exact b.le_iff_le.trans a.le_iff_le.symm
     exact b.le_iff_ge.trans a.le_iff_ge.symm }
 obtain ⟨l',ll',hl⟩:=exists_between (lt_min lu ls)
 obtain ⟨r',hr,r'r⟩:=exists_between (max_lt vr tr)
 obtain ⟨f,hf,hg⟩:=extend_open e uv st (lt_min_iff.mp hl).1 (max_lt_iff.mp hr).1
   (lt_min_iff.mp hl).2 (max_lt_iff.mp hr).2
 refine ⟨f,supported_mono hf (Icc_subset_Ioo ll' r'r),?_⟩
 intro x
 refine (hg (i x)).trans ?_
 change (j (i.symm (i x))).val= _
 rw [i.symm_apply_apply]
 rfl
lemma interval_mono (a b:ℝ) (h:a < b):StrictMono (Chart.interval a b h):=by
 intro x y xy
 have h₁:(orderIsoIooNegOneOne ℝ x:ℝ) < (orderIsoIooNegOneOne ℝ y:ℝ) :=
   (orderIsoIooNegOneOne ℝ).strictMono xy
 exact div_lt_div_of_pos_right (add_lt_add_right
   (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) _) (by norm_num)
lemma spare_mono (n:ℕ):StrictMono (spare n) :=
 (interval_mono 0 1 (by norm_num)).comp (interval_mono _ _ _)
lemma band_mono:StrictMono (inner.comp small) :=
 ((interval_mono 0 1 (by norm_num)).comp (interval_mono _ _ _)).comp (interval_mono _ _ _)
end
end K88.Windows
end

section
section
namespace K88.Witness
open Set History Local Rc
structure Code (τ:Type) (d:ℕ) where
 input:τ→ Fin 3→ Word d
 output:τ→ Fin 3→ Word d
 transfer:τ→ Fin 3→ Word d
structure Code.Same {τ:Type} {d:ℕ} (c:Code τ d) (s t:Tuple d):Prop where
 input:∀ j i,eval t (c.input j i)= eval s (c.input j i)
 output:∀ j i,eval t (c.output j i)= eval s (c.output j i)
 transfer:∀ j i,eval t (c.transfer j i)= eval s (c.transfer j i)
def target {V:Sites} {D:ℤ} (F:Windows.Partition V D) (Y:Chart)
   (j:F.ι) (p:(F.cells j).T):=(pose p).comp Y
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r}
 (M:Trp.Markers P) (F:Windows.Partition P.V (4*M.working))
 {κ:Type} {d:ℕ} {A:Base.Alphabet}
def index (j:F.ι) (p:(F.cells j).T):P.U.T:=M.u (M.number F j p)
def terminal (I:P.U.T→ Chart) (a:P.U.T→ Record κ (Option (Fin 3)))
   (j:F.ι) (i:Fin 3) (p:(F.cells j).T):Chart :=
 (I (index M F j p)).comp ((a (index M F j p)).f.t (some i))
def bare (I:P.U.T→ Chart) (j:F.ι) (i:Fin 3) (p:(F.cells j).T):Chart :=
 (I (index M F j p)).comp (spare (i.val + 1))
def read (c:Code F.ι d) (w:Word d):Word d :=
 (M.assignment F).join (fun j i => Access.repair w (c.input j i) (c.output j i) (c.transfer j i))
structure Frozen (c:Code F.ι A.d) (w:Word A.d):Prop where
 input:∀ j i,Windows.Frozen (A:=A) (F.cells j) w (c.input j i)
 output:∀ j i,Windows.Frozen (A:=A) (F.cells j) w (c.output j i)
 transfer:∀ j i,Windows.Frozen (A:=A) (F.cells j) w (c.transfer j i)
lemma index_injective (j:F.ι):Function.Injective (index M F j) :=
 M.u.injective.comp (M.number F j).injective
lemma bare_sep {I:P.U.T→ Chart} (hi:Sepd I) (j:F.ι) (i:Fin 3) :
   Sepd (bare M F I j i):=fun _ _ _ _ eq => index_injective M F j (hi eq)
end K88.Witness
end
end

section
namespace K88.Rc
open Set
section
namespace Record
variable {α β:Type*}
def charts (a:Record α β):Set Chart :=
 range a.f.E ∪ range a.f.t ∪ range a.f.c ∪ {a.f.b}
def lines (a:Record α β):Set Line :=
 range a.p ∪ {a.q} ∪ {a.K} ∪ {a.M} ∪ {a.f.S}
lemma charts_small [Countable α] [Countable β] (a:Record α β) :
   a.charts.Countable :=
 (((countable_range _).union (countable_range _)).union (countable_range _)).union
   (countable_singleton _)
lemma lines_small [Countable β] (a:Record α β):a.lines.Countable :=
 ((((countable_range _).union (countable_singleton _)).union (countable_singleton _)).union
   (countable_singleton _)).union (countable_singleton _)
lemma raise (a:Record α β) (L:LiftRel)
   (hc:∀ c∈ a.charts,∃ c':Chart,L.maps c c')
   (hl:∀ f∈ a.lines,∃ f':Line,L.maps f f') :
   ∃ a':Record α β,Lift a a' L:=by
 choose E hE using fun i => hc (a.f.E i) (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))
 choose t ht using fun j => hc (a.f.t j) (Or.inl (Or.inl (Or.inr ⟨j,rfl⟩)))
 choose c hk using fun i => hc (a.f.c i) (Or.inl (Or.inr ⟨i,rfl⟩))
 obtain ⟨b,hb⟩:=hc a.f.b (Or.inr rfl)
 choose p hp using fun j => hl (a.p j) (Or.inl (Or.inl (Or.inl (Or.inl ⟨j,rfl⟩))))
 obtain ⟨q,hq⟩:=hl a.q (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
 obtain ⟨K,hK⟩:=hl a.K (Or.inl (Or.inl (Or.inr rfl)))
 obtain ⟨M,hM⟩:=hl a.M (Or.inl (Or.inr rfl))
 obtain ⟨S,hS⟩:=hl a.f.S (Or.inr rfl)
 exact ⟨a.transport L hE ht hS hb hk p q K M,⟨hE,ht,hS,hb,hk,hp,hq,hK,hM⟩⟩
end Record
namespace Access
variable {ι:Type*} {α β:ι→ Type*} {A:∀ i,Record (α i) (β i)}
   {I O Y:ι→ Chart} {W U C:Line}
def keptCharts (A:∀ i,Record (α i) (β i)) (I O Y:ι→ Chart):Set Chart :=
 range I ∪ range O ∪ range Y ∪ ⋃ i,(A i).charts
def keptLines (A:∀ i,Record (α i) (β i)):Set Line:=⋃ i,(A i).lines
lemma charts_small [Countable ι] [∀ i,Countable (α i)] [∀ i,Countable (β i)]
   (A:∀ i,Record (α i) (β i)) (I O Y:ι→ Chart) :
   (keptCharts A I O Y).Countable :=
 (((countable_range _).union (countable_range _)).union (countable_range _)).union
   (countable_iUnion fun i => (A i).charts_small)
lemma lines_small [Countable ι] [∀ i,Countable (β i)] (A:∀ i,Record (α i) (β i)) :
   (keptLines A).Countable :=
 countable_iUnion fun i => (A i).lines_small
lemma Controller.reserve (h:Controller I O Y A W U C)
   (L:LiftRel) (hc:∀ c∈ keptCharts A I O Y,∃ c':Chart,L.maps c c')
   (hl:∀ f∈ keptLines A,∃ f':Line,L.maps f f')
   {W' U' C':Line} (hw:L.maps W W') (hu:L.maps U U') (hk:L.maps C C')
   (hg:∀ F,IsOpen F→ EqOn U id F→ EqOn U' id (L.π ⁻¹' F)) :
   ∃ (I' O' Y':ι→ Chart) (A':∀ i,Record (α i) (β i)),
     (∀ i,L.maps (I i) (I' i)) ∧
     (∀ i,L.maps (O i) (O' i)) ∧
     (∀ i,L.maps (Y i) (Y' i)) ∧
     (∀ i,Record.Lift (A i) (A' i) L) ∧
     Controller I' O' Y' A' W' U' C':=by
 choose I' hi using fun i => hc (I i) (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))
 choose O' ho using fun i => hc (O i) (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))
 choose Y' hy using fun i => hc (Y i) (Or.inl (Or.inr ⟨i,rfl⟩))
 choose A' ha using fun i => (A i).raise L
   (fun c e => hc c (Or.inr (mem_iUnion.mpr ⟨i,e⟩)))
   (fun f e => hl f (mem_iUnion.mpr ⟨i,e⟩))
 exact ⟨I',O',Y',A',hi,ho,hy,ha,h.lift hi ho hy ha hw hu hk hg⟩
end Access
end
end K88.Rc
end

section
namespace K88.Rc
open Set
section
variable {α γ β:Type*} {e:α→ Chart} {e':γ→ Chart}
   {t t':β→ Chart} {p p':β→ Line} {q q':Line}
lemma Solution.reindex (h:Solution e t p q) (he:range e'⊆ range e) :
   Solution e' t p q where
 call i x:=by
   obtain ⟨j,hj⟩:=he (mem_range_self i)
   rw [← hj]
   exact h.call j x
 terminal:=h.terminal
lemma same_solve (h:Setup e t) (h':Setup e' t) (p:β→ Line)
   (he:range e= range e'):solve h p= solve h' p:=by
 ext x
 by_cases a:Hit (slot e t) x
 · obtain ⟨⟨w,j⟩,y,rfl⟩:=a
   rw [solve_on,((solves h' p).reindex he.le).at_slot]
 by_cases b:Hit (slot e' t) x
 · obtain ⟨⟨w,j⟩,y,rfl⟩:=b
   rw [solve_on,((solves h p).reindex he.ge).at_slot]
 rw [solve_off _ _ a,solve_off _ _ b]
lemma same_change (h:Setup e t) (h':Setup e' t) (p p':β→ Line) (q:Line)
   (he:range e= range e'):change h p p' q= change h' p p' q:=by
 unfold change
 rw [same_solve h h' _ he]
lemma LiftRel.chart_eq {L:LiftRel} {c d d':Chart}
   (h:L.maps c d) (k:L.maps c d'):d= d':=by
 have e:=L.unique h k
 cases d
 cases d'
 cases e
 rfl
lemma LiftRel.same_ranges {L:LiftRel} {f:α→ Chart} {g:γ→ Chart}
   (hf:∀ i,L.maps (e i) (f i)) (hg:∀ j,L.maps (e' j) (g j))
   (a:range e= range e'):range f= range g:=by
 ext c
 constructor
 · rintro ⟨i,rfl⟩
   obtain ⟨j,hj⟩:=a.le (mem_range_self i)
   have h:=hg j
   rw [hj] at h
   exact ⟨j,chart_eq h (hf i)⟩
 · rintro ⟨j,rfl⟩
   obtain ⟨i,hi⟩:=a.ge (mem_range_self j)
   have h:=hf i
   rw [hi] at h
   exact ⟨i,chart_eq h (hg j)⟩
namespace Record
structure Matches (a:Record α β) (b:Record γ β):Prop where
 calls:range a.f.E= range b.f.E
 slots:a.f.t= b.f.t
 values:a.p= b.p
 param:a.q= b.q
lemma Matches.initial (f:Frame α β) (g:Frame γ β) (p:β→ Line)
   (he:range f.E= range g.E) (ht:f.t= g.t) :
   Matches (start f p) (start g p):=by
 refine ⟨he,ht,rfl,?_⟩
 have hs:∀ (e:ℕ × α→ Chart) (e':ℕ × γ→ Chart) (t t':β→ Chart)
     (h:Setup e t) (h':Setup e' t'),range e= range e'→ t= t' →
     solve h p= solve h' p:=by
   rintro e e' t _ h h' a rfl
   exact same_solve h h' p a
 exact hs _ _ _ _ f.tower.toSetup g.tower.toSetup he ht
variable {a a':Record α β} {b b':Record γ β}
lemma Matches.revise (h:Matches a b) (p':β→ Line) :
   Matches (a.assign p') (b.assign p'):=by
 refine ⟨h.calls,h.slots,rfl,?_⟩
 have hc:∀ (e:ℕ × α→ Chart) (e':ℕ × γ→ Chart) (t t':β→ Chart)
     (u:Setup e t) (v:Setup e' t'),range e= range e'→ t= t' →
     change u a.p p' a.q= change v b.p p' b.q:=by
   rintro e e' t _ u v k rfl
   rw [h.values,h.param]
   exact same_change u v _ _ _ k
 exact hc _ _ _ _ a.f.tower.toSetup b.f.tower.toSetup h.calls h.slots
lemma Matches.enlarge (h:Matches a b) {L:LiftRel}
   (ha:Lift a a' L) (hb:Lift b b' L):Matches a' b' where
 calls:=LiftRel.same_ranges ha.calls hb.calls h.calls
 slots:=by
   funext j
   have hj:=ha.slots j
   rw [h.slots] at hj
   exact LiftRel.chart_eq hj (hb.slots j)
 values:=by
   funext j
   have hj:=ha.entries j
   rw [h.values] at hj
   exact DFunLike.ext _ _ (congrFun (L.unique hj (hb.entries j)))
 param:=by
   have hv:=ha.param
   rw [h.param] at hv
   exact DFunLike.ext _ _ (congrFun (L.unique hv hb.param))
end Record
lemma Access.site_finite {T:Set (ℤ × Bool)} {I:T→ Chart} (R:ℝ)
   (h:∀ i x,|I i x - (i.val.1:ℝ)| ≤ R) :
   LocallyFinite (fun i => range (I i)):=by
 intro x
 let a:=⌊x-R-1⌋
 let b:=⌈x+R+1⌉
 have ha:(a:ℝ) ≤ x-R-1:=Int.floor_le _
 have hb:x+R+1 ≤ (b:ℝ):=Int.le_ceil _
 have hf:((Subtype.val:T→ ℤ × Bool) ⁻¹' (Icc a b ×ˢ univ)).Finite :=
   ((finite_Icc a b).prod (finite_univ (α:=Bool))).preimage Subtype.val_injective.injOn
 refine ⟨Ioo (x-1) (x+1),Ioo_mem_nhds (by linarith) (by linarith),hf.subset ?_⟩
 rintro i ⟨_,⟨y,rfl⟩,hl,hr⟩
 obtain ⟨h₁,h₂⟩:=abs_le.mp (h i y)
 refine ⟨⟨?_,?_⟩,mem_univ _⟩
 · exact_mod_cast (show (a:ℝ) ≤ i.val.1 by linarith)
 · exact_mod_cast (show (i.val.1:ℝ) ≤ b by linarith)
end
end K88.Rc
end

section
namespace K88.Rc.Child
open Local Arena History Ports Set
section
variable {A:Base.Alphabet} {C U:Sites} {α δ:Type}
def nested (a:Pattern α) {d:δ→ Chart} (hd:Sepd d):Pattern (α × δ) where
 c k:=(a.c k.1).comp (d k.2)
 sep:=by
   rintro ⟨i,j⟩ ⟨k,l⟩ x y h
   change a.c i (d j x)= a.c k (d l y) at h
   obtain rfl:=a.sep h
   exact Prod.ext rfl (hd ((a.c i).inj h))
 inside:=fun _ _ => a.inside _ _
structure Binding (z:State A C α) (s:U.T⊆ C.T) (δ:Type) where
 input:δ→ Chart
 output:δ→ Chart
 ins:Sepd input
 outs:Sepd output
 value:U.T→ Line
 regular:Regular (C:=U) value
 acts:∀ i j x,restrict s z.value i (input j x)= output j (value i x)
variable {z z':State A C α} {s:U.T⊆ C.T}
namespace Binding
variable (B:Binding z s δ)
def child:State A U (α × δ) where
 m:=z.m
 a:=nested z.a B.ins
 b:=nested z.b B.outs
 port:=z.port
 port_range:=z.port_range
 value:=B.value
 regular:=B.regular
 carries:=by
   rintro ⟨p,i,j⟩ x
   have e:=selected z s (p,i) (B.input j x)
   refine e.trans ?_
   change (Pattern.boxes U z.b (p,i)) (restrict s z.value p (B.input j x)) =
     (Pattern.boxes U z.b (p,i)) (B.output j (B.value p x))
   rw [B.acts]
def program (v:U.T→ Line) (p:U.T):Line :=
 paste B.outs (fun _ => v p * (B.value p)⁻¹) * restrict s z.value p
lemma program_regular {v:U.T→ Line} (hv:Regular (C:=U) v) :
   Regular (C:=U) (B.program v):=by
 have hr:Regular (C:=U) (restrict s z.value):=by
   obtain ⟨r,h⟩:=z.regular
   exact ⟨r,fun p q e => h ⟨p,s p.property⟩ ⟨q,s q.property⟩ e⟩
 exact (hv.zip B.regular (fun a b => paste B.outs (fun _ => a * b⁻¹))).zip hr (· * ·)
lemma program_on (v:U.T→ Line) (i:U.T) (j:δ) (x:ℝ) :
   B.program v i (B.input j x)= B.output j (v i x):=by
 change paste B.outs (fun _ => v i * (B.value i)⁻¹) (restrict s z.value i (B.input j x))= _
 rw [B.acts,paste_on]
 change B.output j (v i ((B.value i).symm (B.value i x)))= _
 rw [OrderIso.symm_apply_apply]
lemma program_off (v:U.T→ Line) (i:U.T) {x:ℝ} (hx:¬ Hit B.input x) :
   B.program v i x= restrict s z.value i x:=by
 change paste B.outs (fun _ => v i * (B.value i)⁻¹) (restrict s z.value i x)= _
 apply paste_off B.outs
 rintro ⟨j,y,hy⟩
 exact hx ⟨j,(B.value i).symm y,(restrict s z.value i).injective
   (by rw [B.acts,OrderIso.apply_symm_apply,hy])⟩
def next (v:U.T→ Line) (hv:Regular (C:=U) v) :=
 alter z s (B.program v) (B.program_regular hv)
def assign (v:U.T→ Line) (hv:Regular (C:=U) v):Binding (B.next v hv) s δ where
 input:=B.input
 output:=B.output
 ins:=B.ins
 outs:=B.outs
 value:=v
 regular:=hv
 acts i j x:=by
   change restrict s (put s z.value (B.program v)) i (B.input j x)= _
   rw [put_selected,B.program_on]
lemma modify_eq (v:U.T→ Line) :
   modify (Pattern.ports U B.child.a B.child.b) (z.m.s (Base.extra A)) B.value v =
     modify (Pattern.ports U z.a z.b) (z.m.s (Base.extra A))
       (restrict s z.value) (B.program v):=by
 ext x
 by_cases hx:Hit (Pattern.boxes U z.a) x
 · obtain ⟨⟨p,i⟩,y,rfl⟩:=hx
   have e:=(selected z s).changed (B.program v) (p,i) y
   refine Eq.trans ?_ e.symm
   by_cases hy:Hit B.input y
   · obtain ⟨j,t,rfl⟩:=hy
     have g:=B.child.carries.changed v (p,i,j) t
     refine g.trans ?_
     change Pattern.boxes U z.b (p,i) (B.output j (v p t)) =
       Pattern.boxes U z.b (p,i) (B.program v p (B.input j t))
     rw [B.program_on]
   have h:¬ Hit (Pattern.boxes U B.child.a) (Pattern.boxes U z.a (p,i) y):=by
     rintro ⟨⟨q,k,j⟩,t,he⟩
     change Pattern.boxes U z.a (q,k) (B.input j t)= _ at he
     have eq:=z.a.apart U he
     obtain rfl:=congrArg Prod.fst eq
     obtain rfl:=congrArg Prod.snd eq
     exact hy ⟨j,t,(Pattern.boxes U z.a _).inj he⟩
   refine (B.child.carries.off v h).trans ((selected z s (p,i) y).trans ?_)
   exact congrArg (Pattern.boxes U z.b (p,i)) (B.program_off v p hy).symm
 have h:¬ Hit (Pattern.boxes U B.child.a) x:=by
   rintro ⟨⟨p,i,j⟩,t,he⟩
   exact hx ⟨(p,i),B.input j t,he⟩
 exact (B.child.carries.off v h).trans ((selected z s).off (B.program v) hx).symm
lemma change_tuple (v:U.T→ Line) (hv:Regular (C:=U) v) :
   (B.child.change v hv).m.s= (B.next v hv).m.s:=by
 unfold next
 rw [alter_tuple,← B.modify_eq]
 rfl
lemma state_ext {y y':State A U δ} (hs:y.m.s= y'.m.s) (hd:y.m.π= y'.m.π)
   (ha:y.a= y'.a) (hb:y.b= y'.b) (hp:y.port= y'.port) (hv:y.value= y'.value) :
   y= y':=by
 rcases y with ⟨⟨s,π,_,_⟩,a,b,p,_,v,_,_⟩
 rcases y' with ⟨⟨t,π',_,_⟩,a',b',p',_,v',_,_⟩
 dsimp only at hs hd ha hb hp hv
 subst t π' a' b' p' v'
 rfl
lemma change_child (v:U.T→ Line) (hv:Regular (C:=U) v) :
   B.child.change v hv= (B.assign v hv).child :=
 state_ext (B.change_tuple v hv) rfl rfl rfl rfl rfl
lemma stage {G:Stage A} {s:U.T⊆ G.C.T} {z:State A G.C G.α}
   (B:Binding z s δ) (hz:z∈ G.states) (v:U.T→ Line) (hv:Regular (C:=U) v) :
   B.next v hv∈ G.states :=
 Arena.inside G hz _ _ _
end Binding
end
end K88.Rc.Child
end

section
namespace K88.Rc.Child.Binding
open Local Arena Set
section
variable {A:Base.Alphabet} {C U:Sites} {α δ:Type}
   {z z':State A C α} {s:U.T⊆ C.T} {L:Cover}
structure Above (B:Binding z s δ) (B':Binding z' s δ) (L:Cover):Prop where
 old:State.Above L z z'
 input:∀ j,L.maps (B.input j) (B'.input j)
 output:∀ j,L.maps (B.output j) (B'.output j)
 values:∀ p,L.maps (B.value p) (B'.value p)
lemma Above.child {B:Binding z s δ} {B':Binding z' s δ}
   (e:Above B B' L):State.Above L B.child B'.child where
 marks:=e.old.marks
 denom:=e.old.denom
 input k:=by
   have h:=L.comp (e.old.input k.1) (e.input k.2)
   exact h
 output k:=by
   have h:=L.comp (e.old.output k.1) (e.output k.2)
   exact h
 port_map:=e.old.port_map
 profile:=e.values
variable (B:Binding z s δ)
def reserve [Countable δ]:Register where
 charts:=range B.input ∪ range B.output
 lines:=range B.value
 small:=(countable_range _).union (countable_range _)
 few:=countable_range _
lemma enlarge [Countable δ] (e:State.Above L z z')
   (hr:B.reserve.Lifted L):∃ B':Binding z' s δ,Above B B' L:=by
 choose i hi using fun j => hr.1 (B.input j) (Or.inl ⟨j,rfl⟩)
 choose o ho using fun j => hr.1 (B.output j) (Or.inr ⟨j,rfl⟩)
 choose v hv using fun p => hr.2 (B.value p) ⟨p,rfl⟩
 have reg:Regular (C:=U) v:=by
   obtain ⟨r,h⟩:=B.regular
   refine ⟨r,?_⟩
   intro p q eq
   have k:=hv p
   rw [h p q eq] at k
   exact DFunLike.ext _ _ (congrFun (L.unique k (hv q)))
 have acts (p:U.T) (j:δ) (x:ℝ) :
     restrict s z'.value p (i j x)= o j (v p x) :=
   LiftRel.agree (L.comp (e.profile ⟨p,s p.property⟩) (hi j))
     (L.comp (ho j) (hv p)) (B.acts p j) x
 exact ⟨⟨i,o,LiftRel.sep hi B.ins,LiftRel.sep ho B.outs,v,reg,acts⟩,
   ⟨e,hi,ho,hv⟩⟩
end
end K88.Rc.Child.Binding
end

section
namespace K88.Rc.Child
open Local Arena History Ports Set
open L88.Localized (Site chart)
section
variable {A:Base.Alphabet} {C U:Sites} {α δ:Type}
 {z z':State A C α} {s:U.T⊆ C.T}
def single (r:Line):Unit→ Line:=fun _ => r
structure Normal (z:State A C α) (s:U.T⊆ C.T) (δ:Type) where
 D:Chart
 F:Chart
 e:δ→ Chart
 ℓ:Chart
 setup:Setup e (fun _:Unit => ℓ)
 q:U.T→ Line
 r:U.T→ Line
 regular:Regular (C:=U) r
 acts:∀ p x,restrict s z.value p (D x)= F (q p x)
 sol:∀ p,Solution e (fun _:Unit => ℓ) (single (r p)) (q p)
namespace Normal
variable (B:Normal z s δ)
def path (w:List δ):Chart:=slot B.e (fun _:Unit => B.ℓ) (w,())
lemma sep:Sepd B.path :=
 fun _ _ _ _ h => congrArg Prod.fst (B.setup.sep h)
lemma sep_box (b:Chart):Sepd (fun w => b.comp (B.path w)) :=
 fun _ _ _ _ h => B.sep (b.inj h)
def binding:Binding z s (List δ) where
 input w:=B.D.comp (B.path w)
 output w:=B.F.comp (B.path w)
 ins:=B.sep_box _
 outs:=B.sep_box _
 value:=B.r
 regular:=B.regular
 acts p w x:=by
   change restrict s z.value p (B.D (slot B.e (fun _:Unit => B.ℓ) (w,()) x))= _
   rw [B.acts,(B.sol p).at_slot]
   rfl
def child:=B.binding.child
def newQ (v:U.T→ Line) (p:U.T):Line :=
 change B.setup (single (B.r p)) (single (v p)) (B.q p)
lemma program_eq (v:U.T→ Line) (p:U.T) :
   B.binding.program v p =
     B.F.put (B.newQ v p * (B.q p)⁻¹) * restrict s z.value p:=by
 unfold Binding.program
 apply congrArg (· * restrict s z.value p)
 have h:B.newQ v p * (B.q p)⁻¹ =
     solve B.setup (fun _ => v p * (B.r p)⁻¹):=by
   simp only [newQ,change,single,mul_inv_cancel_right]
 rw [h]
 ext x
 by_cases hx:x∈ range B.F
 · obtain ⟨y,rfl⟩:=hx
   rw [Chart.put_on]
   by_cases hy:Hit (slot B.e (fun _:Unit => B.ℓ)) y
   · obtain ⟨⟨w,⟨⟩⟩,t,rfl⟩:=hy
     rw [solve_on]
     exact paste_on B.binding.outs (fun _ => v p * (B.r p)⁻¹) w t
   rw [solve_off _ _ hy]
   apply paste_off
   rintro ⟨w,t,ht⟩
   exact hy ⟨(w,()),t,B.F.inj ht⟩
 rw [Chart.put_off _ _ hx]
 apply paste_off
 rintro ⟨w,t,ht⟩
 exact hx ⟨B.path w t,ht⟩
lemma new_on (v:U.T→ Line) (p:U.T) (x:ℝ) :
   B.binding.program v p (B.D x)= B.F (B.newQ v p x):=by
 rw [B.program_eq]
 change B.F.put (B.newQ v p * (B.q p)⁻¹) (restrict s z.value p (B.D x))= _
 rw [B.acts,Chart.put_on]
 change B.F (B.newQ v p ((B.q p).symm (B.q p x)))= _
 rw [OrderIso.symm_apply_apply]
def assign (v:U.T→ Line) (hv:Regular (C:=U) v) :
   Normal (B.binding.next v hv) s δ where
 D:=B.D
 F:=B.F
 e:=B.e
 ℓ:=B.ℓ
 setup:=B.setup
 q:=B.newQ v
 r:=v
 regular:=hv
 acts p x:=by
   change restrict s (put s z.value (B.binding.program v)) p (B.D x)= _
   rw [put_selected,B.new_on]
 sol p:=change_solution B.setup (single (v p)) (B.sol p)
lemma change_child (v:U.T→ Line) (hv:Regular (C:=U) v) :
   B.child.change v hv= (B.assign v hv).child :=
 B.binding.change_child v hv
variable {w u v:Word A.d}
lemma read_child (hw:z.read w)
   (hu:∀ p:U.T,∀ x,eval z.m.s u (chart p (z.port x)) =
     chart p (z.port (B.D (B.ℓ x))))
   (hv:∀ p:U.T,∀ x,eval z.m.s v (chart p (z.port x)) =
     chart p (z.port (B.F (B.ℓ x)))) :
   B.child.read (Access.exposeWord w u v):=by
 intro p x
 change eval z.m.s (Access.exposeWord w u v) (chart p (z.port x)) =
   chart p (z.port (B.r p x))
 rw [Access.eval_expose]
 apply (eval z.m.s v).injective
 change eval z.m.s v ((eval z.m.s v).symm
   (eval z.m.s w (eval z.m.s u (chart p (z.port x)))))= _
 rw [OrderIso.apply_symm_apply,hu,hv]
 refine (hw ⟨p,s p.property⟩ _).trans ?_
 change chart p (z.port (restrict s z.value p (B.D (B.ℓ x))))= _
 rw [B.acts,(B.sol p).terminal ()]
 rfl
lemma access_on (hw:z.read w) (p:U.T) (x:ℝ) :
   eval z.m.s w (chart p (z.port (B.D x)))= chart p (z.port (B.F (B.q p x))):=by
 refine (hw ⟨p,s p.property⟩ _).trans ?_
 exact congrArg (fun y => chart p (z.port y)) (B.acts p x)
end Normal
end
end K88.Rc.Child
end

section
namespace K88.Rc.Child.Normal
open Local Arena Set
section
variable {A:Base.Alphabet} {C U:Sites} {α δ:Type}
 {z z':State A C α} {s:U.T⊆ C.T} {L:Cover}
structure Above (B:Normal z s δ) (B':Normal z' s δ) (L:Cover):Prop where
 old:State.Above L z z'
 entry:L.maps B.D B'.D
 exit:L.maps B.F B'.F
 call:∀ j,L.maps (B.e j) (B'.e j)
 free:L.maps B.ℓ B'.ℓ
 stored:∀ p,L.maps (B.q p) (B'.q p)
 values:∀ p,L.maps (B.r p) (B'.r p)
variable {B:Normal z s δ} {B':Normal z' s δ}
lemma Above.path (e:Above B B' L) (w:List δ):L.maps (B.path w) (B'.path w) :=
 LiftRel.slots (t:=fun _:Unit => B.ℓ) (t':=fun _ => B'.ℓ)
   e.call (fun _ => e.free) w ()
lemma Above.bind (e:Above B B' L):Binding.Above B.binding B'.binding L where
 old:=e.old
 input w:=by have h:=L.comp e.entry (e.path w); exact h
 output w:=by have h:=L.comp e.exit (e.path w); exact h
 values:=e.values
lemma Above.child (e:Above B B' L):State.Above L B.child B'.child :=
 e.bind.child
variable (B)
def reserve [Countable δ]:Register where
 charts:=insert B.D (insert B.F (insert B.ℓ (range B.e)))
 lines:=range B.q ∪ range B.r
 small:=(((countable_range _).insert _).insert _).insert _
 few:=(countable_range _).union (countable_range _)
lemma enlarge [Countable δ] (e:State.Above L z z')
   (hr:B.reserve.Lifted L):∃ B':Normal z' s δ,Above B B' L:=by
 obtain ⟨D,hD⟩:=hr.1 B.D (mem_insert _ _)
 obtain ⟨F,hF⟩:=hr.1 B.F (mem_insert_of_mem _ (mem_insert _ _))
 obtain ⟨ℓ,hℓ⟩:=hr.1 B.ℓ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
 choose i hi using fun j => hr.1 (B.e j)
   (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨j,rfl⟩)))
 choose q hq using fun p => hr.2 (B.q p) (Or.inl ⟨p,rfl⟩)
 choose r hr' using fun p => hr.2 (B.r p) (Or.inr ⟨p,rfl⟩)
 have reg:Regular (C:=U) r:=by
   obtain ⟨m,h⟩:=B.regular
   refine ⟨m,?_⟩
   intro p q eq
   have k:=hr' p
   rw [h p q eq] at k
   exact DFunLike.ext _ _ (congrFun (L.unique k (hr' q)))
 have acts (p:U.T) (x:ℝ) :
     restrict s z'.value p (D x)= F (q p x) :=
   LiftRel.agree (L.comp (e.profile ⟨p,s p.property⟩) hD)
     (L.comp hF (hq p)) (B.acts p) x
 have ht:∀ _:Unit,L.maps B.ℓ ℓ:=fun _ => hℓ
 have setup:Setup i (fun _:Unit => ℓ) :=
   LiftRel.setup (t':=fun _:Unit => ℓ) hi ht B.setup
 have sol (p:U.T):Solution i (fun _:Unit => ℓ) (single (r p)) (q p) :=
   LiftRel.solution (t':=fun _:Unit => ℓ) (p':=single (r p))
     hi ht (fun _ => hr' p) (hq p) (B.sol p)
 exact ⟨⟨D,F,i,ℓ,setup,q,r,reg,acts,sol⟩,⟨e,hD,hF,hi,hℓ,hq,hr'⟩⟩
end
end K88.Rc.Child.Normal
end

section
namespace K88.Rc.Child
open Local Arena Set
open scoped Classical
section
variable {δ γ β:Type} {e:δ→ Chart} {t:β→ Chart} {p:β→ Line}
   {q:Line} {j:β}
lemma freeSetup (h:Setup e t) (j:β):Setup e (fun _:Unit => t j) where
 calls:=h.calls
 terminals:=fun _ _ _ _ _ => Subsingleton.elim _ _
 apart i _:=h.apart i j
lemma free_solution (h:Solution e t p q) (j:β) :
   Solution e (fun _:Unit => t j) (single (p j)) q :=
 ⟨h.call,fun _ => h.terminal j⟩
lemma free_slot (j:β) (w:List δ) (x:ℝ) :
   slot e (fun _:Unit => t j) (w,()) x= slot e t (w,j) x:=by
 induction w with
 | nil => rfl
 | cons i w ih => rw [slot_cons,slot_cons,ih]
def setOne (p:β→ Line) (j:β) (v:Line):β→ Line:=Function.update p j v
@[simp] lemma setOne_here (p:β→ Line) (j:β) (v:Line):setOne p j v j= v :=
 by simp [setOne]
lemma setOne_else (p:β→ Line) (v:Line) {j k:β} (h:k≠j) :
   setOne p j v k= p k :=
 by simp [setOne,h]
lemma free_change (h:Setup e t) (hq:Solution e t p q) (j:β) (v:Line) :
   change (freeSetup h j) (single (p j)) (single v) q =
     change h p (setOne p j v) q:=by
 ext x
 by_cases hx:Hit (slot e (fun _:Unit => t j)) x
 · obtain ⟨⟨w,⟨⟩⟩,y,rfl⟩:=hx
   rw [change_on _ _ (free_solution hq j),free_slot j,free_slot j,change_on _ _ hq,setOne_here]
   rfl
 rw [change_off _ _ (free_solution hq j) hx]
 symm
 apply change_only _ _ hq
 intro w k y he
 by_cases hkj:k= j
 · subst k
   exact False.elim (hx ⟨(w,()),y,(free_slot j w y).trans he⟩)
 exact setOne_else _ _ hkj
lemma record_change {a:Record γ β} (ha:a.Good)
   {ℓ:Chart} (h:Setup e (fun _:Unit => ℓ)) (j:β) (v:Line)
   (he:range e= range a.f.E) (hl:ℓ= a.f.t j) :
   change h (single (a.p j)) (single v) a.q= (a.assign (setOne a.p j v)).q:=by
 subst ℓ
 rw [same_change h (freeSetup a.f.tower.toSetup j) _ _ _ he]
 exact free_change _ ha.stores.toSolution j v
variable {A:Base.Alphabet} {C U:Sites} {α:Type}
   {z z':State A C α} {s:U.T⊆ C.T}
namespace Normal
variable {κ ν:U.T→ Type} {a:∀ p,Record (κ p) (ν p)} {j:∀ p,ν p}
structure Tracks (B:Normal z s δ) (a:∀ p,Record (κ p) (ν p)) (j:∀ p,ν p):Prop where
 good:∀ p,(a p).Good
 calls:∀ p,range B.e= range (a p).f.E
 free:∀ p,B.ℓ= (a p).f.t (j p)
 values:∀ p,B.r p= (a p).p (j p)
 param:∀ p,B.q p= (a p).q
variable {B:Normal z s δ} {B':Normal z' s δ}
def entries (a:∀ p,Record (κ p) (ν p)) (j:∀ p,ν p) (v:U.T→ Line)
   (p:U.T):=setOne (a p).p (j p) (v p)
def revised (a:∀ p,Record (κ p) (ν p)) (j:∀ p,ν p) (v:U.T→ Line)
   (p:U.T):=(a p).assign (entries a j v p)
lemma Tracks.change (h:B.Tracks a j) (v:U.T→ Line) (p:U.T) :
   B.newQ v p= (revised a j v p).q:=by
 unfold newQ
 rw [h.values,h.param]
 exact record_change (h.good p) B.setup (j p) (v p) (h.calls p) (h.free p)
lemma Tracks.assign (h:B.Tracks a j) (v:U.T→ Line) (hv:Regular (C:=U) v) :
   (B.assign v hv).Tracks (revised a j v) j where
 good p:=(h.good p).terminal_change _
 calls:=h.calls
 free:=h.free
 values p:=(setOne_here (a p).p (j p) (v p)).symm
 param:=h.change v
lemma Tracks.program (h:B.Tracks a j) (v:U.T→ Line) (p:U.T) :
   B.binding.program v p =
     B.F.put ((revised a j v p).q * (a p).q⁻¹) * restrict s z.value p:=by
 rw [B.program_eq,h.change,h.param]
lemma Tracks.enlarge (h:B.Tracks a j) {L:Cover} (l:Above B B' L)
   {a':∀ p,Record (κ p) (ν p)} (ha:∀ p,Record.Lift (a p) (a' p) L.toLiftRel) :
   B'.Tracks a' j where
 good p:=(h.good p).enlarge (ha p)
 calls p:=LiftRel.same_ranges l.call (ha p).calls (h.calls p)
 free p:=by
   have e:=l.free
   rw [h.free p] at e
   exact LiftRel.chart_eq e ((ha p).slots (j p))
 values p:=by
   have e:=l.values p
   rw [h.values p] at e
   exact DFunLike.ext _ _ (congrFun (L.unique e ((ha p).entries (j p))))
 param p:=by
   have e:=l.stored p
   rw [h.param p] at e
   exact DFunLike.ext _ _ (congrFun (L.unique e (ha p).param))
end Normal
end
end K88.Rc.Child
end

section
namespace K88.Rc.Child
open Local Arena Set
open L88.Localized (Site chart)
section
variable {A:Base.Alphabet} {C U:Sites} {α δ:Type}
   {z z':State A C α} {s:U.T⊆ C.T}
namespace Normal
variable (B:Normal z s δ)
def input (p:U.T):Chart:=(pose p).comp (z.port.comp B.D)
def output (p:U.T):Chart:=(pose p).comp (z.port.comp B.F)
variable {w:Word A.d}
variable {B} {B':Normal z' s δ} {L:Cover}
lemma Above.input (h:Above B B' L) (p:U.T):L.maps (B.input p) (B'.input p):=by
 have k:=L.comp (pose_map L p) (L.comp h.old.port_map h.entry)
 exact k
lemma Above.output (h:Above B B' L) (p:U.T):L.maps (B.output p) (B'.output p):=by
 have k:=L.comp (pose_map L p) (L.comp h.old.port_map h.exit)
 exact k
end Normal
end
end K88.Rc.Child
end

section
namespace K88.Rc.Child
open Local Arena History Assembly Set
open L88.Localized (Site chart)
section
variable {A:Base.Alphabet} {C U:Sites} {α δ:Type} {u v:Word A.d}
 {z z':State A C α} {s:U.T⊆ C.T} {L:Cover}
namespace Normal
structure Transports (B:Normal z s δ) (u v:Word A.d):Prop where
 incoming:∀ p:U.T,∀ x,eval z.m.s u (chart p (z.port x))= B.input p (B.ℓ x)
 outgoing:∀ p:U.T,∀ x,eval z.m.s v (chart p (z.port x))= B.output p (B.ℓ x)
variable {B:Normal z s δ} {B':Normal z' s δ}
lemma Transports.enlarge (h:B.Transports u v) (e:Above B B' L) :
   B'.Transports u v where
 incoming p:=by
   have hm:=L.comp (pose_map L p) e.old.port_map
   exact LiftRel.agree (L.comp (e.old.marks.eval_map u) hm)
     (L.comp (e.input p) e.free) (h.incoming p)
 outgoing p:=by
   have hm:=L.comp (pose_map L p) e.old.port_map
   exact LiftRel.agree (L.comp (e.old.marks.eval_map v) hm)
     (L.comp (e.output p) e.free) (h.outgoing p)
lemma Transports.assign (h:B.Transports u v) (r:U.T→ Line) (hr:Regular (C:=U) r)
   (hu:eval (B.binding.next r hr).m.s u= eval z.m.s u)
   (hv:eval (B.binding.next r hr).m.s v= eval z.m.s v) :
   (B.assign r hr).Transports u v where
 incoming p x:=by rw [hu]; exact h.incoming p x
 outgoing p x:=by rw [hv]; exact h.outgoing p x
lemma Transports.read {w:Word A.d} (h:B.Transports u v) (hw:z.read w) :
   B.child.read (Access.exposeWord w u v):=B.read_child hw h.incoming h.outgoing
end Normal
def combine (G H:Register):Register where
 charts:=G.charts ∪ H.charts
 lines:=G.lines ∪ H.lines
 small:=G.small.union H.small
 few:=G.few.union H.few
lemma combined {G H:Register} (h:(combine G H).Lifted L) :
   G.Lifted L∧H.Lifted L :=
 ⟨⟨fun i hi => h.1 i (Or.inl hi),fun i hi => h.2 i (Or.inl hi)⟩,
  ⟨fun i hi => h.1 i (Or.inr hi),fun i hi => h.2 i (Or.inr hi)⟩⟩
variable {G:Stage A} {sub:U.T⊆ G.C.T}
structure Family (G:Stage A) (sub:U.T⊆ G.C.T) (δ:Type) (u v:Word A.d) where
 P:∀ z:State A G.C G.α,Normal z sub δ→ Prop
 initial:∃ z∈ G.states,∃ B:Normal z sub δ,B.Transports u v∧P z B
 step:∀ z∈ G.states,∀ B:Normal z sub δ,B.Transports u v→ P z B →
   ∀ (r:U.T→ Line) (hr:Regular (C:=U) r),
     eval (B.binding.next r hr).m.s u= eval z.m.s u ∧
     eval (B.binding.next r hr).m.s v= eval z.m.s v ∧
     P (B.binding.next r hr) (B.assign r hr)
 extend:∀ z∈ G.states,∀ B:Normal z sub δ,B.Transports u v→ P z B →
   ∃ H:Register,∀ (L:Cover),H.Lifted L →
     ∀ y∈ G.states,∀ B':Normal y sub δ,Normal.Above B B' L→ P y B'
namespace Family
variable (F:Family G sub δ u v)
def states:Set (State A U (G.α × List δ)) :=
 {y | ∃ z∈ G.states,∃ B:Normal z sub δ,B.Transports u v∧F.P z B∧y= B.child}
lemma live:F.states.Nonempty:=by
 obtain ⟨z,hz,B,h,p⟩:=F.initial
 exact ⟨B.child,z,hz,B,h,p,rfl⟩
lemma reads (y:State A U (G.α × List δ)) (hy:y∈ F.states) :
   y.read (Access.exposeWord G.access u v):=by
 obtain ⟨z,hz,B,h,_,rfl⟩:=hy
 exact h.read (G.reads z hz)
lemma choose (y:State A U (G.α × List δ)) (hy:y∈ F.states)
   (r:U.T→ Line) (hr:Regular (C:=U) r):y.change r hr∈ F.states:=by
 obtain ⟨z,hz,B,h,p,rfl⟩:=hy
 obtain ⟨hu,hv,k⟩:=F.step z hz B h p r hr
 exact ⟨B.binding.next r hr,B.binding.stage hz r hr,B.assign r hr,
   h.assign r hr hu hv,k,B.change_child r hr⟩
lemma lifts [Countable δ] (y:State A U (G.α × List δ)) (hy:y∈ F.states) :
   ∃ K:Register,∀ L:Cover,K.Lifted L →
     ∃ y'∈ F.states,State.Above L y y':=by
 obtain ⟨z,hz,B,h,p,rfl⟩:=hy
 obtain ⟨R,hr⟩:=G.lifts z hz
 obtain ⟨H,hh⟩:=F.extend z hz B h p
 refine ⟨combine R (combine B.reserve H),?_⟩
 intro L hl
 obtain ⟨a,b⟩:=combined hl
 obtain ⟨c,d⟩:=combined b
 obtain ⟨z',hz',e⟩:=hr L a
 obtain ⟨B',f⟩:=B.enlarge e c
 exact ⟨B'.child,⟨z',hz',B',h.enlarge f,hh L d z' hz' B' f,rfl⟩,f.child⟩
variable [Countable δ]
def stage:Stage A where
 C:=U
 α:=G.α × List δ
 small:=by let _:=G.small; infer_instance
 access:=Access.exposeWord G.access u v
 states:=F.states
 live:=F.live
 reads:=F.reads
 choose:=F.choose
 lifts:=F.lifts
lemma sub_tuples:F.stage.tuples⊆ G.tuples:=by
 rintro _ ⟨y,hy,rfl⟩
 change y∈ F.states at hy
 obtain ⟨z,hz,B,_,_,rfl⟩:=hy
 exact ⟨z,hz,rfl⟩
def placement (w k c:Word A.d) (root:Tuple A.d) (h₀:Line)
   (fixed:h₀= eval root c * root (Base.ref A) * (eval root c)⁻¹)
   (acted:eval root w= eval root k * h₀ * (eval root k)⁻¹)
   (path:∀ z∈ G.states,∀ B:Normal z sub δ,
     B.Transports u v→ F.P z B→ Keeps (Base.ref A) ⟨w,k,c⟩ root z.m.s) :
   Placement G.tuples F.stage.tuples (Base.ref A) w where
 root:=root
 repair:=k
 chart:=c
 h₀:=h₀
 sub:=F.sub_tuples
 fixed:=fixed
 acted:=acted
 path:=by
   rintro _ ⟨y,hy,rfl⟩
   change y∈ F.states at hy
   obtain ⟨z,hz,B,h,p,rfl⟩:=hy
   exact path z hz B h p
end Family
end
end K88.Rc.Child
end

section
namespace K88.Rc
open Set Topology
section
namespace Chart
lemma embedding (Y:Chart):IsEmbedding Y:=by
 rcases Y.sign with h | h
 · exact h.isEmbedding_of_ordConnected Y.convex
 · exact h.dual_left.isEmbedding_of_ordConnected Y.convex
lemma inside_exists (Y J:Chart) (h:range J⊆ range Y) :
   ∃ E:Chart,∀ x,Y (E x)= J x:=by
 choose f hf using fun x:ℝ => h (mem_range_self x)
 have he:(Y ∘ f)= J:=funext hf
 have hc:Continuous f:=Y.embedding.continuous_iff.mpr (by rw [he]; exact J.cont)
 refine ⟨⟨f,?_,hc⟩,hf⟩
 rcases Y.sign with hy | hy <;> rcases J.sign with hj | hj
 · left
   intro x y hxy
   rw [← hy.lt_iff_lt,hf,hf]
   exact hj hxy
 · right
   intro x y hxy
   rw [← hy.lt_iff_lt,hf,hf]
   exact hj hxy
 · right
   intro x y hxy
   exact hy.lt_iff_gt.mp (by rw [hf,hf]; exact hj hxy)
 · left
   intro x y hxy
   exact hy.lt_iff_gt.mp (by rw [hf,hf]; exact hj hxy)
def relative (Y J:Chart) (h:range J⊆ range Y):Chart :=
 (inside_exists Y J h).choose
lemma relative_on (Y J:Chart) (h:range J⊆ range Y) (x:ℝ) :
   Y (Y.relative J h x)= J x :=
 (inside_exists Y J h).choose_spec x
end Chart
namespace Access
variable {ι κ:Type*} {Y:ι→ Chart} {J:κ→ Chart} {H:κ→ ℤ}
abbrev Active (Y:ι→ Chart) (J:κ→ Chart) (H:κ→ ℤ) (i:ι) :=
 {k:κ // H k= 1∧range (J k)⊆ range (Y i)}
def inside (i:ι) (j:Active Y J H i):Chart :=
 (Y i).relative (J j.val) j.property.2
end Access
end
end K88.Rc
end

section
namespace K88.Rc.Child
open Local Arena History Set
section
abbrev Term:=Option (Fin 3)
def number:Term→ ℕ
 | none => 0
 | some i => i.val + 1
lemma number_inj:Function.Injective number:=by
 rintro (_|i) (_|j) h <;> simp [number] at h ⊢
 exact Fin.ext h
variable {κ:Type} {c:κ→ Chart}
def frame (hc:Sepd c):Frame κ Term:=pack hc number number_inj
variable {A:Base.Alphabet} {U C:Sites} {α:Type} {z:State A C α}
   {s:U.T⊆ C.T} {w u v k:Word A.d}
def position (U:Sites) (Y:Chart) (p:U.T):=(pose p).comp Y
structure Control (z:State A C α) (s:U.T⊆ C.T) (κ:Type)
   (w u v k:Word A.d) where
 B:Normal z s (ℕ × κ)
 Y:Chart
 f:Frame κ Term
 a:U.T→ Record κ Term
 common:∀ i,(a i).f= f
 track:B.Tracks a (fun _ => none)
 regular:Regular (C:=U) (fun i => (a i).p)
 ctrl:Access.Controller B.input B.output (position U Y) a
   (eval z.m.s w) (eval z.m.s u) (eval z.m.s k)
namespace Control
variable (D:Control z s κ w u v k)
lemma calls (i:U.T):range D.B.e= range D.f.E:=by
 rw [D.track.calls i,D.common i]
lemma free (i:U.T):D.B.ℓ= D.f.t none:=by
 rw [D.track.free i,D.common i]
lemma acts (i:U.T) (x:ℝ) :
   restrict s z.value i (D.B.D x)= D.B.F ((D.a i).q x):=by
 rw [D.B.acts,D.track.param]
lemma read:Access.Reads (eval z.m.s w) D.B.input D.B.output (fun i => (D.a i).q) :=
 D.ctrl.reads
lemma copy (i:U.T) (j:κ) (x:ℝ) :
   (D.a i).M (D.f.c j x)= D.f.c j ((D.a i).q x):=by
 rw [← D.common i]
 exact (D.ctrl.good i).copy j x
def terminal (p:U.T→ Term→ Line) (i:U.T):=(D.a i).assign (p i)
def ratio (p:U.T→ Term→ Line) (i:U.T):=D.f.ratio (D.a i).p (p i)
lemma ratio_eq (p:U.T→ Term→ Line) (i:U.T) :
   (D.terminal p i).q * (D.a i).q⁻¹= D.ratio p i:=by
 simp only [terminal,Record.assign,change,mul_inv_cancel_right,ratio,Frame.ratio,D.common]
def program (p:U.T→ Term→ Line) (i:U.T):Line :=
 D.B.F.put (D.ratio p i) * restrict s z.value i
lemma program_regular {p:U.T→ Term→ Line} (hp:Regular (C:=U) p) :
   Regular (C:=U) (D.program p):=by
 have hr:Regular (C:=U) (restrict s z.value):=by
   obtain ⟨m,h⟩:=z.regular
   exact ⟨m,fun i j e => h ⟨i,s i.property⟩ ⟨j,s j.property⟩ e⟩
 exact ((D.regular.zip hp D.f.ratio).map D.B.F.put).zip hr (· * ·)
def next (p:U.T→ Term→ Line) (hp:Regular (C:=U) p) :=
 alter z s (D.program p) (D.program_regular hp)
lemma program_on (p:U.T→ Term→ Line) (i:U.T) (x:ℝ) :
   D.program p i (D.B.D x)= D.B.F ((D.terminal p i).q x):=by
 change D.B.F.put (D.ratio p i) (restrict s z.value i (D.B.D x))= _
 rw [D.acts,Chart.put_on,← D.ratio_eq]
 change D.B.F ((D.terminal p i).q ((D.a i).q.symm ((D.a i).q x)))= _
 rw [OrderIso.symm_apply_apply]
lemma program_eq (p:U.T→ Term→ Line) (i:U.T) :
   D.program p i =
     D.B.F.put ((D.terminal p i).q * (D.a i).q⁻¹) * restrict s z.value i:=by
 rw [D.ratio_eq]
 rfl
end Control
end
end K88.Rc.Child
end

section
namespace K88.Rc.Child
open Local Arena Set
open L88.Localized (Site chart)
section
variable {A:Base.Alphabet} {U C:Sites} {α κ:Type} {z:State A C α}
   {s:U.T⊆ C.T} {w u v k:Word A.d} {c:κ→ Chart}
lemma position_sep {K:Set ℝ} {D:Chart} (h:L88.Localized.Sepd U.T K)
   (hd:∀ x,D x∈ K):Sepd (position U D) :=
 fun i j x y he => Subtype.ext (h i i.property j j.property _ (hd x) _ (hd y) he)
lemma position_finite (U:Sites) {D:Chart} (R:ℝ) (hd:∀ x,|D x| ≤ R) :
   LocallyFinite (fun i => range (position U D i)):=by
 apply Access.site_finite R
 intro p x
 change |chart p (D x) - (p.val.1:ℝ)| ≤ R
 cases b:p.val.2 <;> simpa [chart,b] using hd x
namespace Control
def base (hc:Sepd c) (D F:Chart)
   (acts:∀ i x,restrict s z.value i (D x)= F x):Normal z s (ℕ × κ) where
 D:=D
 F:=F
 e:=(frame hc).E
 ℓ:=spare 0
 setup:=freeSetup (frame hc).tower.toSetup none
 q _:=1
 r _:=1
 regular:=Regular.const _
 acts:=acts
 sol _:=⟨fun _ _ => rfl,fun _ _ => rfl⟩
def start (v:Word A.d) (hc:Sepd c) (D F Y:Chart)
   (acts:∀ i x,restrict s z.value i (D x)= F x)
   (hw:z.read w)
   (hi:Sepd (position U (z.port.comp D)))
   (ho:Sepd (position U (z.port.comp F)))
   (hy:Sepd (position U Y))
   (hl:LocallyFinite (fun i => range (position U (z.port.comp D) i)))
   (hu:eval z.m.s u= paste hi (fun _ => shift inner))
   (hk:∀ i x,eval z.m.s k (position U Y i x) =
     position U (z.port.comp F) i ((inner.comp small) x))
:Control z s κ w u v k where
 B:=base hc D F acts
 Y:=Y
 f:=frame hc
 a _:=Record.start (frame hc) (fun _ => 1)
 common _:=rfl
 track:=⟨fun _ => Record.start_good _ _,fun _ => rfl,fun _ => rfl,fun _ => rfl,
   fun _ => (empty_start (frame hc)).1.symm⟩
 regular:=Regular.const _
 ctrl:=by
   refine ⟨hi,ho,hy,fun _ => Record.start_good _ _,?_,?_,hk⟩
   · intro i x
     change eval z.m.s w (chart i (z.port (D x))) =
       chart i (z.port (F ((Record.start (frame hc) (fun _ => 1)).q x)))
     rw [(empty_start _).1]
     exact (base hc D F acts).access_on hw i x
   · rw [hu]
     have h (x:ℝ) (hx:x ∉ Ioo (0:ℝ) 1):shift inner x= x:=by
       apply inner.put_off
       rintro ⟨y,rfl⟩
       exact hx (inner_mem y)
     exact Access.guarded hi hl (S:=fun _ => shift inner) (fun _ => h)
lemma initial (hc:Sepd c) (D F Y:Chart)
   (acts:∀ i x,restrict s z.value i (D x)= F x)
   (hw:z.read w)
   (hi:Sepd (position U (z.port.comp D)))
   (ho:Sepd (position U (z.port.comp F)))
   (hy:Sepd (position U Y))
   (hl:LocallyFinite (fun i => range (position U (z.port.comp D) i)))
   (hu:eval z.m.s u= paste hi (fun _ => shift inner))
   (hv:eval z.m.s v= paste ho (fun _ => shift inner))
   (hk:∀ i x,eval z.m.s k (position U Y i x) =
     position U (z.port.comp F) i ((inner.comp small) x)) :
   eval z.m.s (Access.repair w u v k)= 1:=by
 let a:=start v hc D F Y acts hw hi ho hy hl hu hk
 have e:=Access.initial (I:=position U (z.port.comp D)) (O:=position U (z.port.comp F))
   hi ho hy (fun _ => frame hc) (fun _ _ => 1) a.read hk
 rw [Access.eval_repair,hu,hv]
 refine e.trans ?_
 simp only [(empty_start (frame hc)).2,paste_id]
end Control
end
end K88.Rc.Child
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (Site chart Placed SuppIn region chart_injective Sepd shift translate chart_shift)
open Rc (Chart small spare inner)
open Rc.Child (position)
section
variable {A:Base.Alphabet} {C V:Sites} {ι τ:Type} {D:ℤ} {r:ℕ}
   {B:Stage A} {P:Local.Pair B.C D r} (M:Markers P) (F:Partition P.V (4*M.working))
lemma allow_shift (t:ℝ) (ht:t∈ zone P):t - P.k∈ M.box.inner:=by
 have hp:0 < (P.k:ℝ):=by exact_mod_cast M.positive
 change -(M.margin:ℝ) < _∧_ < (M.margin:ℝ)
 constructor <;> linarith [room M,ht.1,ht.2]
lemma bundle [Finite ι] [Finite τ] (z:State A B.C B.α) (hz:z∈ B.states)
   (g:ι→ Line) (hg:∀ i,SuppIn (zone P) (g i))
   (h:τ→ Line) (hh:∀ i,SuppIn M.box.inner (h i)) :
   ∃ (v:P.V.T→ Line) (hv:Regular (C:=P.V) v) (u:ι→ Word A.d) (w:F.ι→ τ→ Word A.d),
     (∀ i,Frozen (A:=A) P.V B.access (u i)) ∧
     (∀ j i,Frozen (A:=A) (F.cells j) B.access (w j i)) ∧
     (∀ i,Placed P.U.T (zone P) (g i) (eval (alter z P.subV v hv).m.s (u i))) ∧
     ∀ j i,Placed (F.cells j).T M.box.inner (h i)
       (eval (alter z P.subV v hv).m.s (w j i)):=by
 let t:ι ⊕ τ→ Line:=Sum.elim (fun i => translate P.k (g i)) h
 have ht:∀ i,SuppIn M.box.inner (t i):=by
   rintro (i|i)
   · intro x hx
     have hn:x + P.k ∉ zone P:=fun he =>
       hx (by simpa using allow_shift M _ he)
     change g i (x + P.k) - P.k= x
     rw [hg i _ hn,add_sub_cancel_right]
   exact hh i
 obtain ⟨v,hv,w,hw,e⟩:=broadcast M F z hz t ht
 let a:=fun i j => w j (.inl i)
 refine ⟨v,hv,fun i => combine (a i) (M.assignment F).order,fun j i => w j (.inr i),
   fun i => Frozen.combine (u:=a i) (fun j => (hw j _).mono (F.sub j)) _,
   fun j i => hw j _,?_,fun j i => e j (.inr i)⟩
 intro i
 apply all_parts M F _ (hg i)
 intro j
 exact Placed.shifted (e j (.inl i)) (allow_shift M) (hg i)
def move (P:Local.Pair C D r) (c:Chart):Chart :=
 (Chart.whole (OrderIso.addRight (-(P.k:ℝ)))).comp c
lemma move_at (c:Chart) (j:F.ι) (p:(F.cells j).T) (x:ℝ) :
   chart p (move P c x)= chart (Witness.index M F j p) (c x):=by
 have a:shift P.k (Witness.index M F j p)= p.val:=congrArg Subtype.val (M.numbered F j p)
 change chart p (c x + -(P.k:ℝ))= _
 rw [← sub_eq_add_neg,← a,chart_shift]
lemma move_inside {c:Chart} (h:Inside (zone P) c):Inside M.box.inner (move P c):=by
 obtain ⟨a,b,hab,he⟩:=h
 refine ⟨a-P.k,b-P.k,?_,?_⟩
 · intro x hx
   have hx':x + P.k∈ Icc a b:=⟨by linarith [hx.1],by linarith [hx.2]⟩
   simpa using allow_shift M _ (hab hx')
 intro x
 change c x + -(P.k:ℝ)∈ Icc _ _
 constructor <;> linarith [(he x).1,(he x).2]
lemma put_support {J:Set ℝ} {c:Chart} (h:Inside J c) (f:Line) :
   SuppIn J (c.put f):=by
 intro x hx
 apply c.put_off
 rintro ⟨y,rfl⟩
 exact hx (h.sub y)
lemma paste_eq {J:Set ℝ} {T:Sites} {e:T.T→ Chart} {c:Chart}
   (h:Inside J c) (he:∀ i x,e i x= chart i (c x)) (hd:Rc.Sepd e)
   {f H:Line} (hp:Placed T.T J (c.put f) H) :
   H= Rc.paste hd (fun _ => f):=by
 ext x
 by_cases hx:Rc.Hit e x
 · obtain ⟨i,t,rfl⟩:=hx
   rw [Rc.paste_on,he,he,hp.inside _ i.property _ (h.sub _),Chart.put_on]
 rw [Rc.paste_off hd _ hx]
 by_cases hh:x∈ region T.T J
 · obtain ⟨i,hi,y,hy,rfl⟩:=hh
   have hno:y ∉ range c:=by
     rintro ⟨t,rfl⟩
     exact hx ⟨⟨i,hi⟩,t,he _ _⟩
   rw [hp.inside _ hi _ hy,c.put_off _ hno]
 exact hp.outside x hh
lemma near_eq {c:Chart} (h:Inside (zone P) c)
   (hd:Rc.Sepd (position P.U c)) {f H:Line} (hp:Placed P.U.T (zone P) (c.put f) H) :
   H= Rc.paste hd (fun _ => f) :=
 paste_eq h (fun _ _ => rfl) hd hp
lemma far_eq {c:Chart} (h:Inside (zone P) c)
   (hd:Rc.Sepd (position P.U c)) (j:F.ι) (i:Fin 3)
   {f H:Line} (hp:Placed (F.cells j).T M.box.inner
     ((move P (c.comp (spare (i.val+1)))).put f) H) :
   H= Rc.paste (Witness.bare_sep M F hd j i) (fun _ => f) :=
 paste_eq (move_inside M (h.comp _)) (fun p x => (move_at M F (c.comp (spare (i.val+1))) j p x).symm)
   (Witness.bare_sep M F hd j i) hp
end
end K88.Windows
end

section
namespace K88.Windows
open Local Arena Trp Set
open L88.Localized (Site chart Placed SuppIn region chart_injective Sepd shift translate chart_shift)
open Rc (Chart small spare inner)
open Rc.Child (position)
section
variable {A:Base.Alphabet} {C V:Sites} {ι τ:Type} {D:ℤ} {r:ℕ}
   {B:Stage A} {P:Local.Pair B.C D r} (M:Markers P) (F:Partition P.V (4*M.working))
abbrev S:=Rc.shift inner
abbrev bandChart:=inner.comp small
abbrev sChart (i:Fin 3):=spare (i.val+1)
structure Dispatch (z:State A B.C B.α) (X O Y:Chart) where
 v:P.V.T→ Line
 hv:Regular (C:=P.V) v
 u:Fin 5→ Word A.d
 code:Witness.Code F.ι A.d
 sense:Bool
 short:∀ i,Frozen (A:=A) P.V B.access (u i)
 long:Witness.Frozen (A:=A) M F code B.access
 hi:Rc.Sepd (position P.U X)
 ho:Rc.Sepd (position P.U O)
 input:eval (alter z P.subV v hv).m.s (u 0)= Rc.paste hi (fun _ => S)
 output:eval (alter z P.subV v hv).m.s (u 1)= Rc.paste ho (fun _ => S)
 strip:∀ p x,eval (alter z P.subV v hv).m.s (u 2) (position P.U Y p x) =
   position P.U O p (bandChart x)
 freeIn:∀ p:P.U.T,∀ x,eval (alter z P.subV v hv).m.s (u 3) (chart p (z.port x)) =
   position P.U X p (spare 0 x)
 freeOut:∀ p:P.U.T,∀ x,eval (alter z P.subV v hv).m.s (u 4) (chart p (z.port x)) =
   position P.U O p (spare 0 x)
 inShift:∀ j i,eval (alter z P.subV v hv).m.s (code.input j i) =
   Rc.paste (Witness.bare_sep M F hi j i) (fun _ => S)
 outShift:∀ j i,eval (alter z P.subV v hv).m.s (code.output j i) =
   Rc.paste (Witness.bare_sep M F ho j i) (fun _ => S)
 transfer:∀ j i p x,eval (alter z P.subV v hv).m.s (code.transfer j i)
   (Witness.target F (M.template sense) j p x) =
   Witness.bare M F (position P.U O) j i p (bandChart x)
lemma template_inside (b:Bool):Inside M.box.inner (M.template b):=by
 have h:(M.radius:ℝ) < M.margin:=by exact_mod_cast M.rad_lt.2
 refine ⟨-M.radius,M.radius,Icc_subset_Ioo (neg_lt_neg h) h,?_⟩
 intro x
 exact Ioo_subset_Icc_self (by rw [← M.template_range b]; exact mem_range_self _)
lemma far_transfer {O:Chart} (ho:Inside (zone P) O) :
   ∃ b:Bool,∀ i:Fin 3,∃ f:Line,SuppIn M.box.inner f ∧
     ∀ x,f (M.template b x)= move P (O.comp (sChart i)) (bandChart x):=by
 have h (i:Fin 3):=(move_inside M (ho.comp (sChart i))).comp bandChart
 have m:StrictMono (Chart.whole (OrderIso.addRight (-(P.k:ℝ)))) :=
   (OrderIso.addRight (-(P.k:ℝ))).strictMono
 rcases O.sign with e|e
 · exact ⟨true,fun i => stretch (template_inside M true) (h i)
     (Or.inl ⟨M.template_positive,(m.comp (e.comp (spare_mono (i.val+1)))).comp band_mono⟩)⟩
 exact ⟨false,fun i => stretch (template_inside M false) (h i)
   (Or.inr ⟨M.template_negative,
     (m.comp_strictAnti (e.comp_strictMono (spare_mono (i.val+1)))).comp_strictMono band_mono⟩)⟩
lemma dispatch (z:State A B.C B.α) (hz:z∈ B.states)
   {X O Y:Chart} (hx:Inside (zone P) X) (ho:Inside (zone P) O)
   (hy:Inside (zone P) Y) (hz':Inside (zone P) z.port)
   (ax:Aligned z.port (X.comp (spare 0))) (ao:Aligned z.port (O.comp (spare 0)))
   (ay:Aligned Y (O.comp bandChart)):Nonempty (Dispatch M F z X O Y):=by
 obtain ⟨s,hs,es⟩:=stretch hy (ho.comp bandChart) ay
 obtain ⟨a,ha,ea⟩:=stretch hz' (hx.comp (spare 0)) ax
 obtain ⟨b,hb,eb⟩:=stretch hz' (ho.comp (spare 0)) ao
 obtain ⟨sense,t⟩:=far_transfer M ho
 choose f hf ef using t
 let g:Fin 5→ Line:=![X.put S,O.put S,s,a,b]
 let h:(Fin 3 × Fin 3)→ Line:=fun i =>
   ![(move P (X.comp (sChart i.2))).put S,(move P (O.comp (sChart i.2))).put S,f i.2] i.1
 have hg:∀ i,SuppIn (zone P) (g i):=by
   intro i
   fin_cases i
   · exact put_support hx _
   · exact put_support ho _
   · exact hs
   · exact ha
   · exact hb
 have hh:∀ i,SuppIn M.box.inner (h i):=by
   rintro ⟨j,i⟩
   fin_cases j
   · exact put_support (move_inside M (hx.comp (sChart i))) _
   · exact put_support (move_inside M (ho.comp (sChart i))) _
   · exact hf i
 obtain ⟨v,hv,u,w,hu,hw,eg,eh⟩:=bundle M F z hz g hg h hh
 let code:Witness.Code F.ι A.d:=⟨fun j i => w j (0,i),fun j i => w j (1,i),fun j i => w j (2,i)⟩
 have ix:=Rc.Child.position_sep (zone_sep P M.positive) hx.sub
 have io:=Rc.Child.position_sep (zone_sep P M.positive) ho.sub
 refine ⟨⟨v,hv,u,code,sense,hu,⟨fun j i => hw j (0,i),fun j i => hw j (1,i),
   fun j i => hw j (2,i)⟩,ix,io,near_eq hx ix (eg 0),near_eq ho io (eg 1),?_,?_,?_,?_,?_,?_⟩⟩
 · intro p x
   exact ((eg 2).inside p p.property _ (hy.sub x)).trans (congrArg (chart p) (es x))
 · intro p x
   exact ((eg 3).inside p p.property _ (hz'.sub x)).trans (congrArg (chart p) (ea x))
 · intro p x
   exact ((eg 4).inside p p.property _ (hz'.sub x)).trans (congrArg (chart p) (eb x))
 · exact fun j i => far_eq M F hx ix j i (eh j (0,i))
 · exact fun j i => far_eq M F ho io j i (eh j (1,i))
 intro j i p x
 exact ((eh j (2,i)).inside p p.property _ ((template_inside M sense).sub x)).trans
   ((congrArg (chart p) (ef i x)).trans (move_at M F (O.comp (sChart i)) j p (bandChart x)))
end
end K88.Windows
end

section
section
namespace K88.Generic
open Topology Filter Set Function TopologicalSpace
abbrev Line:=ℝ ≃o ℝ
def pairs:Set (C(ℝ,ℝ) × C(ℝ,ℝ)) :=
 {p | LeftInverse p.2 p.1∧RightInverse p.2 p.1∧Monotone p.1}
lemma closed_pairs:IsClosed pairs:=by
 have h₁:IsClosed {p:C(ℝ,ℝ) × C(ℝ,ℝ) | ∀ x:ℝ,p.2 (p.1 x)= x}:=by
   rw [ofPred_forall]
   exact isClosed_iInter fun _ => isClosed_eq (continuous_snd.eval
     (continuous_fst.eval continuous_const)) continuous_const
 have h₂:IsClosed {p:C(ℝ,ℝ) × C(ℝ,ℝ) | ∀ x:ℝ,p.1 (p.2 x)= x}:=by
   rw [ofPred_forall]
   exact isClosed_iInter fun _ => isClosed_eq (continuous_fst.eval
     (continuous_snd.eval continuous_const)) continuous_const
 have h₃:IsClosed {p:C(ℝ,ℝ) × C(ℝ,ℝ) | Monotone p.1} :=
   isClosed_monotone.preimage (continuous_pi fun _ => continuous_fst.eval continuous_const)
 exact h₁.inter (h₂.inter h₃)
abbrev Param:=↥pairs
instance:IsCompletelyMetrizableSpace Param:=closed_pairs.isCompletelyMetrizableSpace
def Param.ofIso (f:Line):Param :=
 ⟨(⟨f,f.continuous⟩,⟨f.symm,f.symm.continuous⟩),
   f.symm_apply_apply,f.apply_symm_apply,f.monotone⟩
instance:Inhabited Param:=⟨Param.ofIso 1⟩
def Param.iso (f:Param):Line where
 toFun:=f.val.1
 invFun:=f.val.2
 left_inv:=f.property.1
 right_inv:=f.property.2.1
 map_rel_iff':=(f.property.2.2.strictMono_of_injective f.property.1.injective).le_iff_le
lemma iso_apply_continuous:Continuous fun p:Param × ℝ => Param.iso p.1 p.2 :=
 continuous_fst.subtype_val.fst.eval continuous_snd
lemma iso_symm_apply_continuous :
   Continuous fun p:Param × ℝ => (Param.iso p.1).symm p.2 :=
 continuous_fst.subtype_val.snd.eval continuous_snd
def bump (x t y:ℝ):ℝ:=y + max 0 (t - |y - x| / 2)
lemma bump_strictMono (x t:ℝ):StrictMono (bump x t):=by
 intro a b hab
 have h:=abs_sub_le b a x
 rw [abs_of_pos (sub_pos.mpr hab)] at h
 unfold bump
 rw [max_def 0 (t - |a - x| / 2)]
 split
 · linarith [le_max_right (0:ℝ) (t - |b - x| / 2)]
 · linarith [le_max_left (0:ℝ) (t - |b - x| / 2)]
lemma bump_bounds (x t y:ℝ):y ≤ bump x t y∧bump x t y ≤ y + max 0 t:=by
 unfold bump
 exact ⟨le_add_of_nonneg_right (le_max_left ..),
   add_le_add_right (max_le_max le_rfl (sub_le_self _ (by positivity))) _⟩
lemma bump_surj (x t:ℝ):Surjective (bump x t):=by
 intro y
 have hc:Continuous (bump x t):=by unfold bump; fun_prop
 exact intermediate_value_univ (y - max 0 t) y hc
   ⟨by linarith [(bump_bounds x t (y - max 0 t)).2],(bump_bounds x t y).1⟩
def slide (x t:ℝ):Line :=
 StrictMono.orderIsoOfSurjective _ (bump_strictMono x t) (bump_surj x t)
lemma slide_moves (x t:ℝ) (ht:0 < t):slide x t x≠x:=by
 change bump x t x≠x
 simp [bump,max_eq_right ht.le,ht.ne']
lemma slide_fixes {x y:ℝ} (hy:y≠x) :
   ∀ᶠ t in 𝓝[>] (0:ℝ),slide x t y= y:=by
 have hp:0 < |y - x| / 2:=half_pos (abs_pos.mpr (sub_ne_zero.mpr hy))
 filter_upwards [eventually_nhdsWithin_of_eventually_nhds
   (gt_mem_nhds hp)] with t ht
 change t < _ at ht
 change bump x t y= y
 rw [bump,max_eq_left (sub_nonpos.mpr ht.le),add_zero]
lemma slide_dist (x t y:ℝ) (ht:0 < t):dist y (slide x t y) ≤ t:=by
 have hb:=bump_bounds x t y
 rw [max_eq_right ht.le] at hb
 change dist y (bump x t y) ≤ t
 rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hb.1)]
 linarith [hb.2]
def asMap (f:Line):C(ℝ,ℝ):=⟨f,f.continuous⟩
lemma tendsto_close (s:ℝ→ Line) (hs:∀ t:ℝ,0 < t→ ∀ y,dist y (s t y) ≤ t) :
   Tendsto (fun t => asMap (s t)) (𝓝[>] (0:ℝ)) (𝓝 (ContinuousMap.id ℝ)):=by
 refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
   Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
 filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
   (gt_mem_nhds hε)] with t ht ht' y _
 exact (hs t ht y).trans_lt ht'
def moved (f:Param) (x t:ℝ):Param :=
 Param.ofIso ((slide x t).trans (Param.iso f))
lemma moved_tendsto (f:Param) (x:ℝ) :
   Tendsto (moved f x) (𝓝[>] (0:ℝ)) (𝓝 f):=by
 have hf:=tendsto_close (slide x) (fun t ht y => slide_dist x t y ht)
 have hg:=tendsto_close (fun t => (slide x t).symm) (by
   intro t ht y
   have h:=slide_dist x t ((slide x t).symm y) ht
   rw [OrderIso.apply_symm_apply,dist_comm] at h
   exact h)
 apply tendsto_subtype_rng.mpr
 exact ((ContinuousMap.continuous_postcomp f.val.1).continuousAt.tendsto.comp hf).prodMk_nhds
   ((ContinuousMap.continuous_precomp f.val.2).continuousAt.tendsto.comp hg)
end K88.Generic
end
end

section
section
namespace K88.Generic
open Topology Filter Set Function TopologicalSpace
open scoped Classical
variable {κ ι:Type}
abbrev Env (ι:Type):=ι→ Param
abbrev Point (ι:Type):=Env ι × ℝ
abbrev Chart:=OpenPartialHomeomorph ℝ ℝ
abbrev Arrow (ι:Type):=OpenPartialHomeomorph (Point ι) (Point ι)
def useVar (i:ι):Point ι ≃ₜ Point ι where
 toFun p:=(p.1,Param.iso (p.1 i) p.2)
 invFun p:=(p.1,(Param.iso (p.1 i)).symm p.2)
 left_inv p:=Prod.ext rfl ((Param.iso (p.1 i)).symm_apply_apply _)
 right_inv p:=Prod.ext rfl ((Param.iso (p.1 i)).apply_symm_apply _)
 continuous_toFun:=by
   have h:Continuous fun p:Point ι => (p.1 i,p.2) :=
     ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
   exact continuous_fst.prodMk (iso_apply_continuous.comp h)
 continuous_invFun:=by
   have h:Continuous fun p:Point ι => (p.1 i,p.2) :=
     ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
   exact continuous_fst.prodMk (iso_symm_apply_continuous.comp h)
inductive Code (κ ι:Type) where
 | nil
 | fixed (a:κ)
 | vary (i:ι)
 | rev (w:Code κ ι)
 | join (v w:Code κ ι)
 deriving Countable
def Code.run (C:κ→ Chart):Code κ ι→ Arrow ι
 | .nil => OpenPartialHomeomorph.refl _
 | .fixed a => (OpenPartialHomeomorph.refl _).prod (C a)
 | .vary i => (useVar i).toOpenPartialHomeomorph
 | .rev w => (w.run C).symm
 | .join v w => (v.run C).trans (w.run C)
def Regular (C:κ→ Chart) (f:Env ι) (x:ℝ):Prop :=
 ∀ w:Code κ ι,(f,x)∈ (w.run C).source→ w.run C (f,x)= (f,x) →
   ∀ᶠ p in 𝓝 (f,x),w.run C p= p
def varyAt (f:Env ι) (i:ι) (x t:ℝ):Env ι :=
 fun j => if j= i then moved (f j) x t else f j
lemma varyAt_tendsto (f:Env ι) (i:ι) (x:ℝ) :
   Tendsto (varyAt f i x) (𝓝[>] (0:ℝ)) (𝓝 f):=by
 apply tendsto_pi_nhds.mpr
 intro j
 by_cases h:j= i
 · simp only [varyAt,if_pos h]
   exact moved_tendsto _ _
 · simp only [varyAt,if_neg h]
   exact tendsto_const_nhds
lemma varyAt_moves (f:Env ι) (i:ι) (x:ℝ) {t:ℝ} (ht:0 < t) :
   Param.iso (varyAt f i x t i) x≠Param.iso (f i) x:=by
 rw [varyAt,if_pos rfl]
 exact (Param.iso (f i)).injective.ne (slide_moves x t ht)
lemma varyAt_fixes (f:Env ι) {i j:ι} {x y:ℝ} (h:j≠i ∨ y≠x) :
   ∀ᶠ t in 𝓝[>] (0:ℝ),Param.iso (varyAt f i x t j) y= Param.iso (f j) y:=by
 by_cases hij:j= i
 · filter_upwards [slide_fixes (h.resolve_left (not_not.mpr hij))] with t ht
   simp only [varyAt,if_pos hij]
   exact congrArg (Param.iso (f j)) ht
 · simp [varyAt,hij]
def Stable (C:κ→ Chart) (f:Env ι) (i:ι) (x y:ℝ):Prop :=
 ∃ w:Code κ ι,(f,x)∈ (w.run C).source∧w.run C (f,x)= (f,y) ∧
   ∀ᶠ t in 𝓝[>] (0:ℝ),(w.run C) (varyAt f i x t,x)= (varyAt f i x t,y) ∧
     (varyAt f i x t,x)∈ (w.run C).source
variable {C:κ→ Chart} {f:Env ι} {i j:ι} {x y z:ℝ}
lemma stable_self (C:κ→ Chart) (f:Env ι) (i:ι) (x:ℝ) :
   Stable C f i x x :=
 ⟨.nil,mem_univ _,rfl,Eventually.of_forall fun _ => ⟨rfl,mem_univ _⟩⟩
lemma not_stable_image (hg:Regular C f x) (i:ι) :
   ¬ Stable C f i x (Param.iso (f i) x):=by
 rintro ⟨w,hw,he,he'⟩
 have hs:(f,x)∈ ((w.run C).trans (useVar i).toOpenPartialHomeomorph.symm).source :=
   ⟨hw,mem_univ _⟩
 have hr:((w.run C).trans (useVar i).toOpenPartialHomeomorph.symm) (f,x)= (f,x):=by
   rw [OpenPartialHomeomorph.trans_apply,he]
   exact (useVar i).symm_apply_apply (f,x)
 have ret:=hg (.join w (.rev (.vary i))) hs hr
 have tend:=(varyAt_tendsto f i x).prodMk_nhds (tendsto_const_nhds (x:=x))
 obtain ⟨t,⟨ht,⟨hwt,_⟩⟩,hp⟩ :=
   (((tend.eventually ret).and he').and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
 change (useVar i).symm (w.run C (varyAt f i x t,x))= _ at ht
 rw [hwt] at ht
 exact varyAt_moves f i x hp (congrArg Prod.snd ((useVar i).symm_apply_eq.mp ht).symm)
lemma stable_step (h:Stable C f i x y) (u:Code κ ι)
   (hs:(f,y)∈ (u.run C).source) (he:u.run C (f,y)= (f,z))
   (hp:∀ᶠ t in 𝓝[>] (0:ℝ),u.run C (varyAt f i x t,y)= (varyAt f i x t,z) ∧
     (varyAt f i x t,y)∈ (u.run C).source) :
   Stable C f i x z:=by
 obtain ⟨w,hw,hw',hwt⟩:=h
 refine ⟨.join w u,⟨hw,?_⟩,?_,?_⟩
 · change w.run C (f,x)∈ (u.run C).source
   rwa [hw']
 · change u.run C (w.run C (f,x))= _
   rwa [hw']
 · filter_upwards [hwt,hp] with t hwt' ht
   refine ⟨?_,hwt'.2,?_⟩
   · change u.run C (w.run C _)= _
     rw [hwt'.1,ht.1]
   · change w.run C _∈ (u.run C).source
     rw [hwt'.1]
     exact ht.2
lemma stable_step_iff (u:Code κ ι)
   (hs:(f,y)∈ (u.run C).source) (he:u.run C (f,y)= (f,z))
   (hp:∀ᶠ t in 𝓝[>] (0:ℝ),u.run C (varyAt f i x t,y)= (varyAt f i x t,z) ∧
     (varyAt f i x t,y)∈ (u.run C).source) :
   Stable C f i x y↔Stable C f i x z:=by
 refine ⟨fun h => stable_step h u hs he hp,fun h => stable_step h (.rev u) ?_ ?_ ?_⟩
 · rw [← he]
   exact (u.run C).map_source hs
 · rw [← he]
   exact (u.run C).left_inv hs
 · filter_upwards [hp] with t ht
   rw [← ht.1]
   exact ⟨(u.run C).left_inv ht.2,(u.run C).map_source ht.2⟩
def height (C:κ→ Chart) (f:Env ι) (i:ι) (x y:ℝ):ℤ:=by
 classical
 exact if Stable C f i x y then 0 else 1
lemma height_binary (C:κ→ Chart) (f:Env ι) (i:ι) (x y:ℝ) :
   height C f i x y= 0 ∨ height C f i x y= 1:=by
 unfold height
 split <;> simp
lemma height_fixed (a:κ) (hy:y∈ (C a).source) :
   height C f i x (C a y)= height C f i x y:=by
 have hs:Stable C f i x y↔Stable C f i x (C a y) :=
   stable_step_iff (.fixed a) ⟨mem_univ _,hy⟩ rfl
     (Eventually.of_forall fun _ => ⟨rfl,mem_univ _,hy⟩)
 simp [height,hs]
lemma height_variable (hg:Regular C f x) (i j:ι) (y:ℝ) :
   height C f i x (Param.iso (f j) y) - height C f i x y =
     if j= i∧y= x then 1 else 0:=by
 classical
 by_cases h:j= i∧y= x
 · obtain ⟨rfl,rfl⟩:=h
   simp [height,stable_self,not_stable_image hg]
 · have hs:Stable C f i x y↔Stable C f i x (Param.iso (f j) y) :=
     stable_step_iff (.vary j) (mem_univ _) rfl
       ((varyAt_fixes f (not_and_or.mp h)).mono fun _ he =>
         ⟨Prod.ext rfl he,mem_univ _⟩)
   simp [height,h,hs]
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set Topology Filter Function TopologicalSpace
variable {κ ι:Type} {X:Type*} [TopologicalSpace X]
lemma partial_regular [T2Space X] (e:OpenPartialHomeomorph X X) :
   ∀ᶠ p in residual X,p∈ e.source→ e p= p→ ∀ᶠ q in 𝓝 p,e q= q:=by
 let U:={p | p∈ e.source∧e p≠p}
 have ho:IsOpen U:=by
   refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
   exact inter_mem (e.open_source.mem_nhds hp.1)
     (((e.continuousAt hp.1).ne_iff_eventually_ne continuousAt_id).mp hp.2)
 filter_upwards [coborder_mem_residual ho.isLocallyClosed] with p hp hsrc hfix
 have hn:p ∉ closure U:=fun h => (show p∈ U from Classical.byContradiction fun n => hp ⟨h,n⟩).2 hfix
 filter_upwards [e.open_source.mem_nhds hsrc,isClosed_closure.isOpen_compl.mem_nhds hn]
   with q hq hu
 exact by_contradiction fun he => hu (subset_closure (show q∈ U from ⟨hq,he⟩))
lemma partial_avoid (e:OpenPartialHomeomorph X X)
   {U:Set X} (ho:IsOpen U) (hd:Dense U) :
   ∀ᶠ p in residual X,p∈ e.source→ e p∈ U:=by
 let V:={p | p∈ e.source∧e p∈ U}
 have hv:IsOpen V:=by
   refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
   exact inter_mem (e.open_source.mem_nhds hp.1) ((e.continuousAt hp.1) (ho.mem_nhds hp.2))
 filter_upwards [coborder_mem_residual hv.isLocallyClosed] with p hp hsrc
 suffices p∈ closure V from (show p∈ V from Classical.byContradiction fun n => hp ⟨this,n⟩).2
 apply mem_closure_iff.mpr
 intro W hw hpw
 have he:=e.isOpen_image_of_subset_source (hw.inter e.open_source) inter_subset_right
 obtain ⟨_,⟨q,⟨hq,hq'⟩,rfl⟩,hu⟩ :=
   dense_iff_inter_open.mp hd _ he ⟨e p,p,⟨hpw,hsrc⟩,rfl⟩
 exact ⟨q,hq,hq',hu⟩
lemma residual_section {U:Set (X × ℝ)} (h:U∈ residual (X × ℝ)) :
   ∀ᶠ f in residual X,∀ᶠ x in residual ℝ,(f,x)∈ U:=by
 obtain ⟨S,ho,hd,hc,hs⟩:=mem_residual_iff.mp h
 have aux:∀ᶠ f in residual X,∀ V∈ S,Dense {x:ℝ | (f,x)∈ V}:=by
   apply (eventually_countable_ball hc).mpr
   intro V hv
   have hb:∀ᶠ f in residual X,∀ B∈ countableBasis ℝ,
       f∈ Prod.fst '' (V ∩ Prod.snd ⁻¹' B):=by
     apply (eventually_countable_ball (countable_countableBasis ℝ)).mpr
     intro B hB
     have op:=isOpen_of_mem_countableBasis hB
     apply residual_of_dense_open
       (isOpenMap_fst _ ((ho V hv).inter (op.preimage continuous_snd)))
     apply dense_iff_inter_open.mpr
     intro T to' tn
     obtain ⟨p,⟨h₁,h₂⟩,h₃⟩:=dense_iff_inter_open.mp (hd V hv) _ (to'.prod op)
       (tn.prod (nonempty_of_mem_countableBasis hB))
     exact ⟨p.1,h₁,p,⟨h₃,h₂⟩,rfl⟩
   filter_upwards [hb] with f hf
   refine (isBasis_countableBasis ℝ).dense_iff.mpr ?_
   intro B hB _
   obtain ⟨⟨g,x⟩,⟨hg,hx⟩,rfl⟩:=hf B hB
   exact ⟨x,hx,hg⟩
 filter_upwards [aux] with f hf
 have hx:∀ᶠ x in residual ℝ,∀ V∈ S,(f,x)∈ V:=by
   apply (eventually_countable_ball hc).mpr
   exact fun V hv => residual_of_dense_open
     ((ho V hv).preimage (continuous_const.prodMk continuous_id)) (hf V hv)
 exact hx.mono fun _ h' => hs (mem_sInter.mpr h')
variable [Countable κ] [Countable ι]
lemma residual_regular (C:κ→ Chart) :
   ∀ᶠ f:Env ι in residual _,∀ᶠ x in residual ℝ,Regular C f x:=by
 apply residual_section (U:={p:Point ι | Regular C p.1 p.2})
 exact eventually_countable_forall.mpr fun w => partial_regular (w.run C)
def Avoids (C:κ→ Chart) (f:Env ι) (x:ℝ) (F:Set ℝ):Prop :=
 ∀ w:Code κ ι,(f,x)∈ (w.run C).source→ (w.run C (f,x)).2 ∉ F
lemma residual_avoids (C:κ→ Chart) {F:Set ℝ} (hF:IsNowhereDense F) :
   ∀ᶠ f:Env ι in residual _,∀ᶠ x in residual ℝ,Avoids C f x F:=by
 apply residual_section (U:={p:Point ι | Avoids C p.1 p.2 F})
 have hd:Dense ((closure F)ᶜ):=interior_eq_empty_iff_dense_compl.mp hF
 apply eventually_countable_forall.mpr
 intro w
 have ha:=partial_avoid (w.run C)
   (isClosed_closure.isOpen_compl.preimage continuous_snd)
   (hd.preimage isOpenMap_snd)
 exact ha.mono fun _ hp hs h => hp hs (subset_closure h)
lemma generic_choices {ν:Type} [Countable ν] (C:κ→ Chart)
   (F:ν→ Set ℝ) (hF:∀ n,IsNowhereDense (F n)) :
   ∀ᶠ f:Env ι in residual _,∀ᶠ x in residual ℝ,
     Regular C f x∧∀ n,Avoids C f x (F n):=by
 have he:∀ᶠ f:Env ι in residual _,∀ n,∀ᶠ x in residual ℝ,Avoids C f x (F n) :=
   eventually_countable_forall.mpr fun n => residual_avoids C (hF n)
 filter_upwards [he,residual_regular (ι:=ι) C] with f hf hg
 exact hg.and (eventually_countable_forall.mpr hf)
lemma generic_exists {ν:Type} [Countable ν] (C:κ→ Chart)
   (F:ν→ Set ℝ) (hF:∀ n,IsNowhereDense (F n)) :
   ∃ f:Env ι,∀ᶠ x in residual ℝ,
     Regular C f x∧∀ n,Avoids C f x (F n) :=
 (dense_of_mem_residual (generic_choices C F hF)).nonempty
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set Topology Filter Function TopologicalSpace
variable {κ ι:Type} {C:κ→ Chart} {f:Env ι} {x y z:ℝ}
lemma Regular.germ (h:Regular C f x) (v w:Code κ ι)
   (hv:(f,x)∈ (v.run C).source) (hw:(f,x)∈ (w.run C).source)
   (he:v.run C (f,x)= w.run C (f,x)) :
   ∀ᶠ p in 𝓝 (f,x),v.run C p= w.run C p:=by
 have hs:(f,x)∈ ((v.run C).trans (w.run C).symm).source :=
   ⟨hv,show v.run C (f,x)∈ (w.run C).target from he.symm ▸ (w.run C).map_source hw⟩
 have hl:(w.run C).symm (v.run C (f,x))= (f,x):=by
   rw [he,(w.run C).left_inv hw]
 have ht:=h (.join v (.rev w)) hs hl
 filter_upwards [ht,((v.run C).continuousAt hv).eventually
   ((w.run C).open_target.eventually_mem (show v.run C (f,x)∈ (w.run C).target
     from he.symm ▸ (w.run C).map_source hw))] with p hp hp'
 change (w.run C).symm (v.run C p)= p at hp
 exact ((w.run C).right_inv hp').symm.trans (congrArg (w.run C) hp)
def Orbit (C:κ→ Chart) (f:Env ι) (x:ℝ):Set ℝ :=
 {y | ∃ w:Code κ ι,(f,x)∈ (w.run C).source∧w.run C (f,x)= (f,y)}
lemma orbit_self (C:κ→ Chart) (f:Env ι) (x:ℝ):x∈ Orbit C f x :=
 ⟨.nil,mem_univ _,rfl⟩
lemma orbit_symm (h:y∈ Orbit C f x):x∈ Orbit C f y:=by
 obtain ⟨w,hw,he⟩:=h
 exact ⟨.rev w,he ▸ (w.run C).map_source hw,
   show (w.run C).symm (f,y)= (f,x) by rw [← he,(w.run C).left_inv hw]⟩
lemma orbit_trans (h:y∈ Orbit C f x) (k:z∈ Orbit C f y):z∈ Orbit C f x:=by
 obtain ⟨w,hw,he⟩:=h
 obtain ⟨v,hv,hv'⟩:=k
 refine ⟨.join w v,⟨hw,?_⟩,?_⟩
 · change w.run C (f,x)∈ (v.run C).source
   rwa [he]
 · change v.run C (w.run C (f,x))= _
   rwa [he]
lemma Regular.propagate (h:Regular C f x) (k:y∈ Orbit C f x):Regular C f y:=by
 obtain ⟨v,hv,he⟩:=k
 intro w hw ht
 have hs:(f,x)∈ ((v.run C).trans (w.run C)).source :=
   ⟨hv,show v.run C (f,x)∈ (w.run C).source from he.symm ▸ hw⟩
 have hl:w.run C (v.run C (f,x))= v.run C (f,x):=by rw [he,ht]
 rw [← he,(v.run C).eventually_nhds _ hv]
 exact h.germ (.join v w) v hs hv hl
lemma Regular.fiber_germ (h:Regular C f x) (k:y∈ Orbit C f x)
   (v w:Code κ ι) (hv:(f,y)∈ (v.run C).source)
   (hw:(f,y)∈ (w.run C).source) (he:v.run C (f,y)= w.run C (f,y)) :
   ∀ᶠ z in 𝓝 y,(v.run C (f,z)).2= (w.run C (f,z)).2:=by
 have hc:Continuous (fun z:ℝ => (f,z)):=continuous_const.prodMk continuous_id
 exact ((hc.tendsto y).eventually ((h.propagate k).germ v w hv hw he)).mono
   fun _ hp => congrArg Prod.snd hp
lemma Avoids.disjoint {F:Set ℝ} (h:Avoids C f x F):Disjoint (Orbit C f x) F:=by
 apply Set.disjoint_left.mpr
 rintro y ⟨w,hw,he⟩ hy
 apply h w hw
 rw [he]
 exact hy
section
variable [Countable κ] [Countable ι]
end
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set Topology Filter Function
open scoped Classical
variable {κ ι:Type} {C:κ→ Chart} {f:Env ι} {i:ι} {x y z:ℝ} {m n:ℤ}
inductive Passage (C:κ→ Chart) (f:Env ι) (i:ι) (x:ℝ):ℝ→ ℝ→ ℤ→ Prop where
 | refl (y:ℝ):Passage C f i x y y 0
 | fixed (a:κ) {y:ℝ} (hy:y∈ (C a).source):Passage C f i x y (C a y) 0
 | vary (j:ι) (y:ℝ):Passage C f i x y (Param.iso (f j) y)
     (if j= i∧y= x then 1 else 0)
 | rev {y z:ℝ} {m:ℤ} (p:Passage C f i x y z m):Passage C f i x z y (-m)
 | join {y z u:ℝ} {m n:ℤ} (p:Passage C f i x y z m)
     (q:Passage C f i x z u n):Passage C f i x y u (m + n)
lemma Passage.orbit (p:Passage C f i x y z m):z∈ Orbit C f y:=by
 induction p with
 | refl y => exact orbit_self _ _ _
 | fixed a hy => exact ⟨.fixed a,⟨mem_univ _,hy⟩,rfl⟩
 | vary j y => exact ⟨.vary j,mem_univ _,rfl⟩
 | rev _ ih => exact orbit_symm ih
 | join _ _ ih ih' => exact orbit_trans ih ih'
lemma Code.first (C:κ→ Chart) (w:Code κ ι) (p:Point ι) :
   (w.run C p).1= p.1∧((w.run C).symm p).1= p.1:=by
 induction w generalizing p with
 | nil | fixed | vary => exact ⟨rfl,rfl⟩
 | rev w ih => exact ⟨(ih p).2,(ih p).1⟩
 | join v w ih ih' =>
   exact ⟨((ih' (v.run C p)).1).trans (ih p).1,
     ((ih ((w.run C).symm p)).2).trans (ih' p).2⟩
lemma Passage.count (p:Passage C f i x y z m) (hg:Regular C f x) :
   m= height C f i x z - height C f i x y:=by
 induction p with
 | refl => simp
 | fixed a hy => rw [height_fixed a hy,sub_self]
 | vary j y => exact (height_variable hg i j y).symm
 | rev _ ih => omega
 | join _ _ ih ih' => omega
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set Topology Filter Function Ports
open scoped Classical
variable {α ι κ:Type}
def openChart (e:Rc.Chart):Chart :=
 IsOpenEmbedding.toOpenPartialHomeomorph e (by
   refine ⟨?_,e.open_range⟩
   rcases e.sign with h | h
   · exact h.isEmbedding_of_ordConnected e.convex
   · exact h.dual_left.isEmbedding_of_ordConnected e.convex)
lemma openChart_source (e:Rc.Chart) (x:ℝ):x∈ (openChart e).source:=mem_univ _
abbrev Labels (α κ:Type):=(κ ⊕ Unit) ⊕ (α ⊕ α)
def portSystem (C:κ→ Chart) (B:Copies α ι) (a:Line):Labels α κ→ Chart
 | .inl (.inl c) => C c
 | .inl (.inr _) => a.toHomeomorph.toOpenPartialHomeomorph
 | .inr (.inl j) => openChart (B.input j)
 | .inr (.inr j) => openChart (B.output j)
def AtCall (B:Copies α ι) (i:ι) (x y:ℝ):Prop :=
 ∃ j,B.place j= i∧B.input j x= y
def weight (B:Copies α ι) (i:ι) (x y:ℝ):ℤ :=
 if AtCall B i x y then 1 else 0
def assigned (f:Env ι):ι→ Line:=fun i => Param.iso (f i)
variable {B:Copies α ι} {a:Line} {p:ι→ Line}
lemma atCall_iff (B:Copies α ι) (i:ι) (x y:ℝ) (j:α) :
   AtCall B i x (B.input j y)↔B.place j= i∧y= x:=by
 constructor
 · rintro ⟨k,hk,he⟩
   have:k= j:=B.ins he
   subst k
   exact ⟨hk,((B.input j).inj he).symm⟩
 · rintro ⟨hi,rfl⟩
   exact ⟨j,hi,rfl⟩
lemma modified_passage (C:κ→ Chart) (h:Carries B a p)
   (f:Env ι) (i:ι) (x y:ℝ) :
   Passage (portSystem C B a) f i x y (modify B a p (assigned f) y) (weight B i x y):=by
 by_cases hy:Rc.Hit B.input y
 · obtain ⟨j,z,rfl⟩:=hy
   rw [h.changed,weight,atCall_iff]
   have din:Passage (portSystem C B a) f i x z (B.input j z) 0 :=
     Passage.fixed (C:=portSystem C B a) (.inr (.inl j)) (y:=z) (openChart_source (B.input j) z)
   have dout:Passage (portSystem C B a) f i x (assigned f (B.place j) z)
       (B.output j (assigned f (B.place j) z)) 0 :=
     Passage.fixed (C:=portSystem C B a) (.inr (.inr j))
       (y:=assigned f (B.place j) z) (openChart_source (B.output j) _)
   by_cases hc:B.place j= i∧z= x <;>
     simpa only [neg_zero,zero_add,add_zero,if_pos,if_neg,hc] using
       ((din.rev.join (.vary (B.place j) z)).join dout)
 · have hn:¬ AtCall B i x y:=fun ⟨j,_,he⟩ => hy ⟨j,x,he⟩
   rw [h.off _ hy,weight,if_neg hn]
   exact Passage.fixed (C:=portSystem C B a) (.inl (.inr ())) (y:=y) (mem_univ _)
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set History Correction
variable {I T:Type} {d:ℕ}
structure Fibers (I:Type) (d:ℕ) where
 box:I→ Rc.Chart
 sep:Rc.Sepd box
 act:Fin d→ Equiv.Perm I
namespace Fibers
variable (L:Fibers I d)
def Coherent (s:Tuple d):Prop :=
 ∀ a i u,s a (L.box i u)= L.box (L.act a i) u
def twist (s:Tuple d) (p:Fin d→ I→ Line):Tuple d :=
 fun a => s a * Rc.paste L.sep (p a)
abbrev Letter (d:ℕ):=Fin d × Bool
def turn (a:Letter d):Equiv.Perm I :=
 if a.2 then L.act a.1 else (L.act a.1)⁻¹
def step (p:Fin d→ I→ Line) (a:Letter d) (i:I):Line :=
 if a.2 then p a.1 i else (p a.1 (L.turn a i))⁻¹
def walk:Word d→ Equiv.Perm I
 | [] => 1
 | a :: w => L.turn a * walk w
def acts (p:Fin d→ I→ Line):Word d→ I→ Line
 | [],_ => 1
 | a :: w,i => L.step p a (L.walk w i) * acts p w i
variable {L} {s:Tuple d} (hs:L.Coherent s)
include hs
lemma twist_pos (p:Fin d→ I→ Line) (a:Fin d) (i:I) (u:ℝ) :
   L.twist s p a (L.box i u)= L.box (L.act a i) (p a i u):=by
 change s a (Rc.paste L.sep (p a) (L.box i u))= _
 rw [Rc.paste_on,hs]
lemma twist_signed (p:Fin d→ I→ Line) (a:Letter d) (i:I) (u:ℝ) :
   signed (L.twist s p) a (L.box i u)= L.box (L.turn a i) (L.step p a i u):=by
 rcases a with ⟨a,_|_⟩
 · change (L.twist s p a).symm (L.box i u) =
     L.box ((L.act a).symm i) ((p a ((L.act a).symm i)).symm u)
   apply (L.twist s p a).injective
   rw [OrderIso.apply_symm_apply,twist_pos hs,Equiv.apply_symm_apply,OrderIso.apply_symm_apply]
 · exact twist_pos hs p a i u
lemma base_signed (a:Letter d) (i:I) (u:ℝ) :
   signed s a (L.box i u)= L.box (L.turn a i) u:=by
 rcases a with ⟨a,_|_⟩
 · change (s a).symm (L.box i u)= L.box ((L.act a).symm i) u
   apply (s a).injective
   rw [OrderIso.apply_symm_apply,hs,Equiv.apply_symm_apply]
 · exact hs a i u
end Fibers
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set Ports History
open scoped Classical
variable {α ι κ:Type} {d:ℕ}
def constants (s:Tuple d) (C:κ→ Chart):(Fin d ⊕ κ)→ Chart
 | .inl a => (s a).toHomeomorph.toOpenPartialHomeomorph
 | .inr j => C j
def system (s:Tuple d) (a:Fin d) (C:κ→ Chart) (B:Copies α ι) :=
 portSystem (constants s C) B (s a)
def cost (B:Copies α ι) (a:Fin d) (i:ι) (x:ℝ) (b:Fin d) (y:ℝ):ℤ :=
 if b= a then weight B i x y else 0
def marked (s:Tuple d) (a:Fin d) (B:Copies α ι) (p:ι→ Line) (f:Env ι):Tuple d :=
 Function.update s a (modify B (s a) p (assigned f))
variable {B:Copies α ι} {s:Tuple d} {a:Fin d} {p:ι→ Line} {f:Env ι}
lemma marked_passage (h:Carries B (s a) p) (C:κ→ Chart)
   (f:Env ι) (i:ι) (x:ℝ) (b:Fin d) (y:ℝ) :
   Passage (system s a C B) f i x y (marked s a B p f b y) (cost B a i x b y):=by
 by_cases hb:b= a
 · subst b
   simp only [marked,Function.update_self,cost]
   exact modified_passage _ h f i x y
 · simp only [marked,Function.update_of_ne hb,cost,if_neg hb]
   exact Passage.fixed (C:=system s a C B) (.inl (.inl (.inl b))) (y:=y) (mem_univ _)
def permOn (O:Set ℝ) (g:Line) (h:∀ y,g y∈ O↔y∈ O):Equiv.Perm O where
 toFun y:=⟨g y.val,(h _).mpr y.property⟩
 invFun y:=⟨g.symm y.val,(h _).mp (by rw [OrderIso.apply_symm_apply]; exact y.property)⟩
 left_inv y:=Subtype.ext (g.symm_apply_apply y.val)
 right_inv y:=Subtype.ext (g.apply_symm_apply y.val)
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set Filter Topology Function Ports History TopologicalSpace Correction
variable {α ι κ:Type} {d:ℕ} {C:κ→ Chart} {f:Env ι} {x y:ℝ}
 {B:Copies α ι} {s:Tuple d} {a:Fin d} {p:ι→ Line} {g k:ℝ→ ℝ}
def Realizes (C:κ→ Chart) (f:Env ι) (x:ℝ) (g:ℝ→ ℝ):Prop :=
 ∃ w:Code κ ι,(f,x)∈ (w.run C).source ∧
   ∀ᶠ y in 𝓝 x,w.run C (f,y)= (f,g y)
lemma Realizes.orbit (h:Realizes C f x g):g x∈ Orbit C f x:=by
 obtain ⟨w,hw,he⟩:=h
 exact ⟨w,hw,he.self_of_nhds⟩
lemma Realizes.congr (h:Realizes C f x g) (e:∀ᶠ y in 𝓝 x,g y= k y) :
   Realizes C f x k:=by
 obtain ⟨w,hw,he⟩:=h
 exact ⟨w,hw,by filter_upwards [he,e] with y hy hy'; rw [hy,hy']⟩
lemma Realizes.comp (hk:Realizes C f (g x) k) (hg:Realizes C f x g)
   (hc:ContinuousAt g x):Realizes C f x (k ∘ g):=by
 obtain ⟨u,hu,he⟩:=hg
 obtain ⟨v,hv,he'⟩:=hk
 refine ⟨.join u v,⟨hu,?_⟩,?_⟩
 · change u.run C (f,x)∈ (v.run C).source
   rwa [he.self_of_nhds]
 · filter_upwards [he,hc.eventually he'] with y hy hy'
   change v.run C (u.run C (f,y))= _
   rw [hy]
   exact hy'
lemma Realizes.symm {u:Line} (h:Realizes C f (u.symm y) u) :
   Realizes C f y u.symm:=by
 obtain ⟨w,hw,he⟩:=h
 have hy:=(w.run C).map_source hw
 rw [he.self_of_nhds,OrderIso.apply_symm_apply] at hy
 refine ⟨.rev w,hy,?_⟩
 have hs:=(w.run C).open_source.eventually_mem hw
 have ht:Continuous (fun z:ℝ => (f,u.symm z)):=continuous_const.prodMk u.symm.continuous
 filter_upwards [(ht.tendsto y).eventually hs,(u.symm.continuous.tendsto y).eventually he]
   with z hz hz'
 rw [OrderIso.apply_symm_apply] at hz'
 exact hz' ▸ (w.run C).left_inv hz
lemma Regular.same (h:Regular C f x) (hg:Realizes C f x g) (hk:Realizes C f x k)
   (e:g x= k x):∀ᶠ y in 𝓝 x,g y= k y:=by
 obtain ⟨u,hu,he⟩:=hg
 obtain ⟨v,hv,he'⟩:=hk
 have h':=h.fiber_germ (orbit_self C f x) u v hu hv
   (by rw [he.self_of_nhds,he'.self_of_nhds,e])
 filter_upwards [he,he',h'] with y hy hy' h''
 rwa [hy,hy'] at h''
def inputSet (B:Copies α ι):Set ℝ:={y | Rc.Hit B.input y}
lemma input_open (B:Copies α ι):IsOpen (inputSet B):=by
 have eq:inputSet B= ⋃ j,range (B.input j):=by
   ext y
   rw [mem_iUnion]
   rfl
 rw [eq]
 exact isOpen_iUnion fun j => (B.input j).open_range
lemma input_thin (B:Copies α ι):IsNowhereDense (frontier (inputSet B)):=by
 apply isClosed_frontier.isNowhereDense_iff.mpr
 rw [← frontier_compl]
 exact interior_frontier (input_open B).isClosed_compl
lemma modified_germ (C:κ→ Chart) {A:Line} (h:Carries B A p)
   (f:Env ι) (hy:y ∉ frontier (inputSet B)) :
   Realizes (portSystem C B A) f y (modify B A p (assigned f)):=by
 by_cases hb:Rc.Hit B.input y
 · obtain ⟨j,z,rfl⟩:=hb
   let u:Code (Labels α κ) ι:=.fixed (.inr (.inl j))
   let v:Code (Labels α κ) ι:=.fixed (.inr (.inr j))
   let D:=portSystem C B A
   have hh (t:ℝ):(f,t)∈ (u.run D).source:=⟨mem_univ _,openChart_source _ _⟩
   have hi (t:ℝ):(u.run D).symm (f,B.input j t)= (f,t) :=
     (u.run D).left_inv (hh t)
   refine ⟨.join (.rev u) (.join (.vary (B.place j)) v),
     ⟨(u.run D).map_source (hh z),?_⟩,?_⟩
   · change (u.run D).symm (f,B.input j z) ∈
       ((Code.join (.vary (B.place j)) v).run D).source
     rw [hi]
     exact ⟨mem_univ _,mem_univ _,openChart_source _ _⟩
   · filter_upwards [(B.input j).open_range.eventually_mem ⟨z,rfl⟩] with t ht
     obtain ⟨r,rfl⟩:=ht
     change v.run D (useVar (B.place j) ((u.run D).symm (f,B.input j r)))= _
     rw [hi,h.changed]
     rfl
 · have hn:y ∉ closure (inputSet B) :=
     fun hy' => hy ⟨hy',fun he => hb (show y∈ inputSet B from interior_subset he)⟩
   refine ⟨.fixed (.inl (.inr ())),⟨mem_univ _,mem_univ _⟩,?_⟩
   filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hn] with t ht
   rw [h.off _ (fun h' => ht (subset_closure h'))]
   rfl
def Good (s:Tuple d) (a:Fin d) (B:Copies α ι) (C:κ→ Chart)
   (f:Env ι) (x:ℝ):Prop :=
 Regular (system s a C B) f x ∧
   Disjoint (Orbit (system s a C B) f x) (frontier (inputSet B))
lemma good_exists [Countable α] [Countable ι] [Countable κ]
   (s:Tuple d) (a:Fin d) (B:Copies α ι) (C:κ→ Chart) :
   ∃ f x,Good s a B C f x:=by
 obtain ⟨f,hf⟩:=generic_exists (ι:=ι) (system s a C B)
   (fun _:Unit => frontier (inputSet B)) (fun _ => input_thin _)
 obtain ⟨x,hx,hx'⟩:=(dense_of_mem_residual hf).nonempty
 exact ⟨f,x,hx,(hx' ()).disjoint⟩
lemma input_germ (s:Tuple d) (a:Fin d) (B:Copies α ι) (C:κ→ Chart)
   (f:Env ι) (x:ℝ) (j:α) :
   Realizes (system s a C B) f x (B.input j) :=
 ⟨.fixed (.inr (.inl j)),⟨mem_univ _,openChart_source _ _⟩,Eventually.of_forall fun _ => rfl⟩
lemma Good.letter (hg:Good s a B C f x) (h:Carries B (s a) p)
   (hy:y∈ Orbit (system s a C B) f x) (b:Fin d) :
   Realizes (system s a C B) f y (marked s a B p f b):=by
 by_cases he:b= a
 · subst b
   rw [marked,Function.update_self]
   exact modified_germ _ h f (disjoint_left.mp hg.2 hy)
 · rw [marked,Function.update_of_ne he]
   exact ⟨.fixed (.inl (.inl (.inl b))),⟨mem_univ _,mem_univ _⟩,Eventually.of_forall fun _ => rfl⟩
lemma Good.signed_letter (i:ι) (hg:Good s a B C f x) (h:Carries B (s a) p)
   (hy:y∈ Orbit (system s a C B) f x) (b:Fin d × Bool) :
   Realizes (system s a C B) f y (signed (marked s a B p f) b):=by
 rcases b with ⟨b,_|_⟩
 · let t:=marked s a B p f b
   have hz:y∈ Orbit (system s a C B) f (t.symm y):=by
     have h':=(marked_passage h C f i x b (t.symm y)).orbit
     change t (t.symm y)∈ Orbit _ _ _ at h'
     rwa [OrderIso.apply_symm_apply] at h'
   exact Realizes.symm (hg.letter h (orbit_trans hy (orbit_symm hz)) b)
 · exact hg.letter h hy b
lemma Good.word (hg:Good s a B C f x) (h:Carries B (s a) p)
   (j:α) (w:Word d):Realizes (system s a C B) f x
     ((eval (marked s a B p f) w:Line) ∘ B.input j):=by
 rw [apply_eval]
 induction w with
 | nil => exact input_germ _ _ _ _ _ _ _
 | cons b w ih =>
   exact (hg.signed_letter (B.place j) h ih.orbit b).comp ih
     (((run (signed (marked s a B p f)) w).continuous.comp (B.input j).cont).continuousAt)
end K88.Generic
end
end

section
section
namespace K88.Generic.Fibers
open Set Correction History
variable {I:Type} {d:ℕ} (L:Fibers I d)
def Along (s:Tuple d) (w:Word d) (W:Set I) (H:I→ ℤ) (q:I→ Line):Prop :=
 ∀ i∈ W,∀ a u v,w= u ++ a :: v→ ∀ y,
   signed s a (L.box (L.walk v i) y) =
     L.box (L.turn a (L.walk v i)) ((q i ^ (H (L.turn a (L.walk v i)) - H (L.walk v i))) y)
def restricted (W:Set I):Family W ℝ where
 chart i:=L.box i.val
 inj i:=(L.box i.val).inj
 disj:=by
   intro i j hij
   exact (Rc.Sepd.iff_disjoint.mp L.sep) (fun he => hij (Subtype.ext he))
 open_box i:=(L.box i.val).open_range
def protectedPerm (w:Word d) (W:Set I) (hinv:∀ i,L.walk w i∈ W↔i∈ W) :
   Equiv.Perm W where
 toFun i:=⟨L.walk w i.val,(hinv _).mpr i.property⟩
 invFun i:=⟨(L.walk w).symm i.val,(hinv _).mp (by rw [Equiv.apply_symm_apply]; exact i.2)⟩
 left_inv _:=Subtype.ext (Equiv.symm_apply_apply ..)
 right_inv _:=Subtype.ext (Equiv.apply_symm_apply ..)
def D (M:Letter d→ Set I) (a:Letter d):Set ℝ :=
 {z | ∃ j∈ M a,∃ t,L.box j t= z}
def Shields (w:Word d) (W:Set I) (M:Letter d→ Set I):Prop :=
 ∀ a u v,w= u ++ a :: v→ ∀ i,L.walk v i∈ M a→ i∈ W
variable {L} {s t:Tuple d} {w:Word d} {H:I→ ℤ} {q:I→ Line}
 {W:Set I} {M:Letter d→ Set I}
lemma Along.suffix (h:L.Along s w W H q) (i:I) (hi:i∈ W)
   (u v:Word d) (he:w= u ++ v) (y:ℝ) :
   run (signed s) v (L.box i y) =
     L.box (L.walk v i) ((q i ^ (H (L.walk v i) - H i)) y):=by
 induction v generalizing u with
 | nil =>
   change L.box i y= L.box i ((q i ^ (H i - H i)) y)
   rw [sub_self,zpow_zero]
   rfl
 | cons a v ih =>
   change signed s a (run (signed s) v (L.box i y))= _
   rw [ih (u ++ [a]) (by simpa using he),h i hi a u v he]
   change L.box (L.turn a (L.walk v i))
     (((q i ^ (H (L.turn a (L.walk v i)) - H (L.walk v i))) *
       q i ^ (H (L.walk v i) - H i)) y)= _
   rw [← zpow_add,sub_add_sub_cancel]
   rfl
lemma read_split (s:Tuple d) (D':Letter d→ Set ℝ) {z:ℝ}
   (hz:z∈ reads (signed s) D' w) :
   ∃ a u v,w= u ++ a :: v∧run (signed s) v z∈ D' a:=by
 induction w with
 | nil => exact False.elim hz
 | cons b w ih =>
   rcases hz with h|h
   · obtain ⟨a,u,v,rfl,hv⟩:=ih h
     exact ⟨a,b::u,v,rfl,hv⟩
   · exact ⟨b,[],w,rfl,h⟩
lemma Along.confined (h:L.Along s w W H q) (hm:L.Shields w W M) :
   reads (signed s) (L.D M) w⊆ (L.restricted W).active:=by
 intro z hz
 obtain ⟨a,u,v,he,j,hj,r,hz'⟩:=read_split s (L.D M) hz
 obtain ⟨i,rfl⟩:=(L.walk v).surjective j
 have hi:=hm a u v he i hj
 obtain ⟨y,rfl⟩:=(q i ^ (H (L.walk v i) - H i)).surjective r
 have eq:=(run (signed s) v).injective
   ((h.suffix i hi (u ++ [a]) v (by simpa using he) y).trans hz')
 rw [← eq]
 exact (L.restricted W).mem ⟨i,hi⟩ y
lemma Along.word (h:L.Along s w W H q)
   (hinv:∀ i,L.walk w i∈ W↔i∈ W) :
   (L.restricted W).Follows (eval s w) (L.protectedPerm w W hinv)
     (fun i => q i.val ^ (H (L.walk w i.val) - H i.val)):=by
 intro i u
 rw [apply_eval]
 exact h.suffix i.1 i.2 [] w rfl u
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set Ports History Correction
variable {I α T:Type} {d:ℕ} {L:Fibers I d} {W:Set I} {H:I→ ℤ}
 {w k c:Word d} {s t:Tuple d} {q q':I→ Line} {M:Letter d→ Set I}
def portSet (B:Copies α T) (a:Fin d) (b:Letter d):Set ℝ :=
 {z | b.1= a∧if b.2 then Rc.Hit B.input z else Rc.Hit B.output z}
def replace (s:Tuple d) (a:Fin d) (B:Copies α T) (p p':T→ Line):Tuple d :=
 Function.update s a (modify B (s a) p p')
lemma replace_fixed {B:Copies α T} {a:Fin d} {p:T→ Line}
   (h:Carries B (s a) p) (p':T→ Line) (b:Letter d) (z:ℝ)
   (hz:z ∉ portSet B a b):signed (replace s a B p p') b z= signed s b z:=by
 rcases b with ⟨b,r⟩
 by_cases hb:b= a
 · subst b
   cases r with
   | false =>
     have hh:¬ Rc.Hit B.output z:=fun h' => hz ⟨rfl,h'⟩
     simpa [signed,replace] using h.inv_off p' hh
   | true =>
     have hh:¬ Rc.Hit B.input z:=fun h' => hz ⟨rfl,h'⟩
     simpa [signed,replace] using h.off p' hh
 · simp [signed,replace,hb]
def write (L:Fibers I d) (W:Set I) (p:W→ Line):Line :=
 Rc.paste (e:=fun i:W => L.box i.1)
   (fun _ _ _ _ e => Subtype.ext (L.sep e)) p
lemma write_on (L:Fibers I d) (W:Set I) (p:W→ Line) (i:W) (y:ℝ) :
   L.write W p (L.box i.val y)= L.box i.val (p i y) :=
 Rc.paste_on (e:=fun i:W => L.box i.1) _ _ i y
lemma write_off (L:Fibers I d) (W:Set I) (p:W→ Line) (z:ℝ)
   (hz:z ∉ (L.restricted W).active):L.write W p z= z:=by
 unfold write
 apply Rc.paste_off
 rintro ⟨i,y,e⟩
 exact hz (mem_iUnion.mpr ⟨i,y,e⟩)
def pow (H:I→ ℤ) (q:I→ Line) (i:W):Line:=q i.val ^ H i.val
def ratio (H:I→ ℤ) (q q':I→ Line) (i:W):Line :=
 pow H q' i * (pow H q i)⁻¹
lemma rewritten {old now:Line}
   (ho:(L.restricted W).Follows old 1 (pow H q))
   (he:now= L.write W (ratio H q q') * old) :
   (L.restricted W).Follows now 1 (pow H q') ∧
   ∀ z,z ∉ (L.restricted W).active→ now z= old z:=by
 subst now
 constructor
 · intro i y
   change L.write W (ratio H q q') (old ((L.restricted W).chart i y))= _
   rw [ho]
   change L.write W (ratio H q q') (L.box i.val (pow H q i y)) =
     L.box i.val (pow H q' i y)
   rw [write_on L W _ i]
   change L.box i.val (pow H q' i ((pow H q i).symm (pow H q i y)))= _
   rw [OrderIso.symm_apply_apply]
 · intro z hz
   exact write_off L W _ _ (mt ((L.restricted W).image_iff ho z).mp hz)
def update {B:Copies α T} {a ref:Fin d} {p p':T→ Line} {s₀:Tuple d}
   (h:Carries B (s a) p) (ht:t= replace s a B p p') (href:ref≠a)
   (mask:∀ b,portSet B a b⊆ L.D M b) (guard:L.Shields w W M)
   (inv:∀ i,L.walk w i∈ W↔i∈ W)
   (aligned:∀ i∈ W,q' (L.walk w i)= q' i)
   (original:L.Along s₀ w W H (fun _ => 1))
   (old:L.Along s w W H q) (new:L.Along t w W H q')
   (anchor:eval s₀ w= eval s c * s ref * (eval s c)⁻¹)
   (controller:eval t c= eval s c)
   (readout:(L.restricted W).Follows (eval s k) 1 (pow H q))
   (revise:eval t k= L.write W (ratio H q q') * eval s k) :
   Update s t ref w k c where
 I:=W
 F:=L.restricted W
 σ:=L.protectedPerm w W inv
 oldP:=pow H q
 newP:=pow H q'
 newQ i:=q' i.val ^ (H (L.walk w i.val) - H i.val)
 D:=L.D M
 fixed b z hz:=by
   rw [ht]
   exact replace_fixed h p' b z (mt (@mask b z) hz)
 traced:=old.confined guard
 reference:=by simp [ht,replace,href]
 background:=controller
 stable:=(rewritten readout revise).2
 base:=by
   rw [← anchor]
   simpa only [one_zpow] using original.word inv
 before:=readout
 after:=(rewritten readout revise).1
 word:=new.word inv
 edges i:=by
   change q' i.1 ^ (H (L.walk w i.1) - H i.1) * q' i.1 ^ H i.1 =
     q' (L.walk w i.1) ^ H (L.walk w i.1)
   rw [aligned i.1 i.2,← zpow_add,sub_add_cancel]
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set History Ports
variable {I T β:Type} {d:ℕ} (L:Fibers I d)
def entry (a:Letter d) (j:I):I:=if a.2 then j else L.turn a j
def Aligned (w:Word d) (W:Set I) (m:Fin d→ I→ ℤ)
   (actual expected:I→ Line):Prop :=
 ∀ i∈ W,∀ a u v,w= u ++ a :: v →
   m a.1 (L.entry a (L.walk v i))≠0 →
     actual (L.entry a (L.walk v i))= expected i
def Powers (m:Fin d→ I→ ℤ) (actual:I→ Line) (a:Fin d) (i:I):Line :=
 actual i ^ m a i
def Away (w:Word d) (W:Set I) (B:Copies β T) (site:Fin d):Prop :=
 ∀ i∈ W,∀ a u v,w= u ++ a :: v→ ∀ y,
   L.box (L.walk v i) y ∉ portSet B site a
variable {L} {s:Tuple d} {W:Set I} {H:I→ ℤ} {w:Word d}
 {actual expected:I→ Line} {m:Fin d→ I→ ℤ}
lemma entry_step (a:Letter d) (j:I)
   (hd:∀ b i,m b i= H (L.act b i) - H i)
   (ha:m a.1 (L.entry a j)≠0→ actual (L.entry a j)= expected j) :
   L.step (Powers m actual) a j= expected j ^ (H (L.turn a j) - H j):=by
 have he:Powers m actual a.1 (L.entry a j) =
     expected j ^ (H (L.act a.1 (L.entry a j)) - H (L.entry a j)):=by
   rw [Powers,← hd]
   by_cases hz:m a.1 (L.entry a j)= 0
   · rw [hz,zpow_zero,zpow_zero]
   · rw [ha hz]
 rcases a with ⟨a,_|_⟩
 · change (Powers m actual a ((L.act a).symm j))⁻¹ =
     expected j ^ (H ((L.act a).symm j) - H j)
   change Powers m actual a ((L.act a).symm j) =
     expected j ^ (H (L.act a ((L.act a).symm j)) - H ((L.act a).symm j)) at he
   rw [he,Equiv.apply_symm_apply,← zpow_neg,neg_sub]
 · exact he
lemma Aligned.along (ha:L.Aligned w W m actual expected) (hs:L.Coherent s)
   (hd:∀ b i,m b i= H (L.act b i) - H i) :
   L.Along (L.twist s (Powers m actual)) w W H expected:=by
 intro i hi a u v he y
 rw [twist_signed hs,entry_step (expected:=fun _ => expected i) a (L.walk v i)
   hd (ha i hi a u v he)]
lemma Along.away {B:Copies β T} {site:Fin d} {p:T→ Line}
   (ha:L.Along s w W H expected) (hh:L.Away w W B site)
   (hc:Carries B (s site) p) (p':T→ Line) :
   L.Along (replace s site B p p') w W H expected:=by
 intro i hi a u v he y
 rw [replace_fixed hc p' a _ (hh i hi a u v he y),ha i hi a u v he y]
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set History Ports
open scoped Classical
variable {I:Type} {d:ℕ} (L:Fibers I d)
def copyPorts (a:Fin d) (S:Set I):Copies S I where
 input i:=L.box i.val
 output i:=L.box (L.act a i.val)
 place i:=i.val
 ins:=fun _ _ _ _ e => Subtype.ext (L.sep e)
 outs:=fun _ _ _ _ e => Subtype.ext ((L.act a).injective (L.sep e))
def calls (a:Fin d) (S:Set I) (b:Letter d):Set I :=
 {j | b.1= a∧L.entry b j∈ S}
def mark (a:Fin d) (S:Set I) (b:Fin d) (j:I):ℤ :=
 if b= a∧j∈ S then 1 else 0
def install (s:Tuple d) (a:Fin d) (S:Set I) (q:I→ Line):Tuple d :=
 replace s a (L.copyPorts a S) (fun _ => 1) q
lemma port_mask (a:Fin d) (S:Set I) (b:Letter d) :
   portSet (L.copyPorts a S) a b⊆ L.D (L.calls a S) b:=by
 rcases b with ⟨b,_|_⟩
 · rintro z ⟨h,hz⟩
   change b= a at h
   subst b
   obtain ⟨i,y,he⟩:Rc.Hit (L.copyPorts a S).output z:=hz
   refine ⟨L.act a i.val,⟨rfl,?_⟩,y,he⟩
   change (L.act a).symm (L.act a i.val)∈ S
   rw [Equiv.symm_apply_apply]
   exact i.property
 · rintro z ⟨h,hz⟩
   change b= a at h
   subst b
   obtain ⟨i,y,he⟩:Rc.Hit (L.copyPorts a S).input z:=hz
   exact ⟨i.val,⟨rfl,i.property⟩,y,he⟩
variable {L} {s:Tuple d}
lemma Coherent.ports (h:L.Coherent s) (a:Fin d) (S:Set I) :
   Carries (L.copyPorts a S) (s a) (fun _ => 1) :=
 fun i y => h a i.val y
end K88.Generic.Fibers
namespace K88.Generic.Fibers
open Set History Ports
open scoped Classical
section
variable {I:Type} {d:ℕ} {L:Fibers I d} {s:Tuple d} {a:Fin d} {S W:Set I}
 {actual actual' expected expected':I→ Line} {H:I→ ℤ} {w:Word d}
lemma port_iff (b:Letter d) (j:I) (y:ℝ) :
   L.box j y∈ portSet (L.copyPorts a S) a b↔j∈ L.calls a S b:=by
 refine ⟨fun h => ?_,?_⟩
 · obtain ⟨i,hi,u,e⟩:=L.port_mask a S b h
   exact (show i= j from L.sep e) ▸ hi
 · rcases b with ⟨b,_|_⟩
   · rintro ⟨he,hi⟩
     change b= a at he
     subst b
     change (L.act a).symm j∈ S at hi
     refine ⟨rfl,?_⟩
     change Rc.Hit (L.copyPorts a S).output _
     refine ⟨⟨(L.act a).symm j,hi⟩,y,?_⟩
     change L.box (L.act a ((L.act a).symm j)) y= _
     rw [Equiv.apply_symm_apply]
   · rintro ⟨he,hi⟩
     exact ⟨he,⟨⟨j,hi⟩,y,rfl⟩⟩
lemma marked_step (h:Carries (L.copyPorts a S) (s a) actual)
   (b:Letter d) (j:I) (hj:j∈ L.calls a S b) (y:ℝ) :
   signed s b (L.box j y) =
     L.box (L.turn b j) (L.step (Powers (mark a S) actual) b j y):=by
 rcases b with ⟨b,_|_⟩
 · obtain ⟨he,hi⟩:=hj
   change b= a at he
   subst b
   change (L.act a).symm j∈ S at hi
   have hh:=h.inv ⟨(L.act a).symm j,hi⟩ y
   change (s a)⁻¹ (L.box (L.act a ((L.act a).symm j)) y) =
     L.box ((L.act a).symm j) ((actual ((L.act a).symm j))⁻¹ y) at hh
   rw [Equiv.apply_symm_apply] at hh
   change (s a)⁻¹ (L.box j y) =
     L.box ((L.act a).symm j) ((Powers (mark a S) actual a ((L.act a).symm j))⁻¹ y)
   simp [Powers,mark,hi]
   exact hh
 · obtain ⟨he,hi⟩:=hj
   change b= a at he
   subst b
   change j∈ S at hi
   change s a (L.box j y)= L.box (L.act a j) (Powers (mark a S) actual a j y)
   simp [Powers,mark,hi]
   exact h ⟨j,hi⟩ y
lemma Along.replaced (h:L.Along s w W H expected)
   (hc:Carries (L.copyPorts a S) (s a) actual)
   (ha:L.Aligned w W (mark a S) actual' expected')
   (hd:∀ b i,mark a S b i= H (L.act b i) - H i) :
   L.Along (replace s a (L.copyPorts a S) actual actual') w W H expected':=by
 intro i hi b u v he y
 let j:=L.walk v i
 by_cases hj:j∈ L.calls a S b
 · have hh:Carries (L.copyPorts a S)
       (replace s a (L.copyPorts a S) actual actual' a) actual':=by
     rw [replace,Function.update_self]
     exact hc.changed _
   rw [marked_step hh b j hj,entry_step (expected:=fun _ => expected' i) b j hd
     (ha i hi b u v he)]
 · have off:=mt (port_iff (L:=L) (a:=a) (S:=S) b j y).mp hj
   have hz:H (L.turn b j) - H j= 0:=by
     have hm:mark a S b.1 (L.entry b j)= 0:=if_neg hj
     rw [hd] at hm
     rcases b with ⟨b,_|_⟩
     · change H (L.act b ((L.act b).symm j)) - H ((L.act b).symm j)= 0 at hm
       rw [Equiv.apply_symm_apply] at hm
       exact sub_eq_zero.mpr (sub_eq_zero.mp hm).symm
     · exact hm
   rw [replace_fixed hc actual' b _ off,h i hi b u v he,hz,zpow_zero,zpow_zero]
end
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set History Correction
variable {I T:Type} {d:ℕ} (L:Fibers I d)
def exposed (w:Word d) (M:Letter d→ Set I):Set I :=
 {i | ∃ a u v,w= u ++ a :: v∧L.walk v i∈ M a}
def protectedSet (w:Word d) (M:Letter d→ Set I):Set I :=
 {i | ∃ n:ℤ,(L.walk w ^ n) i∈ L.exposed w M}
lemma protected_shields (w:Word d) (M:Letter d→ Set I) :
   L.Shields w (L.protectedSet w M) M:=by
 intro a u v hw i hi
 refine ⟨0,?_⟩
 rw [zpow_zero]
 exact ⟨a,u,v,hw,hi⟩
lemma protected_iff (w:Word d) (M:Letter d→ Set I) (i:I) :
   L.walk w i∈ L.protectedSet w M↔i∈ L.protectedSet w M:=by
 constructor
 · rintro ⟨n,hn⟩
   refine ⟨n+1,?_⟩
   rw [zpow_add,zpow_one]
   exact hn
 · rintro ⟨n,hn⟩
   refine ⟨n-1,?_⟩
   change (L.walk w ^ (n-1) * L.walk w) i∈ _
   rw [← zpow_add_one,sub_add_cancel]
   exact hn
def Labelled (s:Tuple d) (x:I→ ℝ):Prop :=
 ∀ a i,x (L.act a i)= s a (x i)
variable {L} {s:Tuple d} {x:I→ ℝ} {w:Word d}
 {M:Letter d→ Set I} {l r:ℝ}
lemma Labelled.turn (h:L.Labelled s x) (a:Letter d) (i:I) :
   x (L.turn a i)= signed s a (x i):=by
 rcases a with ⟨j,_|_⟩
 · change x ((L.act j).symm i)= (s j).symm (x i)
   apply (s j).injective
   rw [← h j,Equiv.apply_symm_apply,OrderIso.apply_symm_apply]
 · exact h j i
lemma Labelled.walk (h:L.Labelled s x) (v:Word d) (i:I) :
   x (L.walk v i)= eval s v (x i):=by
 rw [apply_eval]
 induction v with
 | nil => rfl
 | cons a v ih =>
   change x (L.turn a (L.walk v i))= signed s a (run (signed s) v (x i))
   rw [h.turn,ih]
lemma Labelled.guard (h:L.Labelled s x)
   (hl:eval s w l= l) (hr:eval s w r= r) (i:I) (n:ℤ) :
   x ((L.walk w ^ n) i)∈ Ioo l r↔x i∈ Ioo l r:=by
 have hstep (j:I):x (L.walk w j)∈ Ioo l r↔x j∈ Ioo l r:=by
   rw [h.walk]
   have ha:l < eval s w (x j)↔l < x j :=
     by simpa only [hl] using (eval s w).lt_iff_lt (x:=l) (y:=x j)
   have hb:eval s w (x j) < r↔x j < r :=
     by simpa only [hr] using (eval s w).lt_iff_lt (x:=x j) (y:=r)
   exact and_congr ha hb
 have en (j:ℤ):L.walk w ^ (j+1)= L.walk w * L.walk w ^ j:=by
   rw [add_comm j,zpow_add,zpow_one]
 induction n using Int.induction_on with
 | zero => rw [zpow_zero]; rfl
 | succ k ih =>
   rw [en,Equiv.Perm.mul_apply,hstep]
   exact ih
 | pred k ih =>
   rw [← hstep ((L.walk w ^ (-(k:ℤ) - 1)) i),← Equiv.Perm.mul_apply,
     ← en,sub_add_cancel]
   exact ih
lemma Labelled.protected_inside (h:L.Labelled s x)
   (hl:eval s w l= l) (hr:eval s w r= r)
   (i:I) (a:Letter d) (u v:Word d) (_hw:w= u ++ a :: v)
   (n:ℤ) (R:ℝ)
   (bound:∀ z,|eval s v z - z| ≤ R)
   (band:∀ j∈ M a,x j∈ Ioo (l + R) (r - R))
   (hit:L.walk v ((L.walk w ^ n) i)∈ M a):x i∈ Ioo l r:=by
 have hj:=band _ hit
 rw [h.walk] at hj
 apply (h.guard hl hr i n).mp
 obtain ⟨e₁,e₂⟩:=abs_le.mp (bound (x ((L.walk w ^ n) i)))
 exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
lemma Labelled.localize (h:L.Labelled s x)
   (hl:eval s w l= l) (hr:eval s w r= r) (R:ℝ)
   (bound:∀ a u v,w= u ++ a :: v→ ∀ z,|eval s v z - z| ≤ R)
   (band:∀ a j,j∈ M a→ x j∈ Ioo (l + R) (r - R)) :
   L.protectedSet w M⊆ x ⁻¹' Ioo l r:=by
 rintro i ⟨n,a,u,v,hw,hit⟩
 exact h.protected_inside hl hr i a u v hw n R (bound a u v hw) (band a) hit
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic
open Set Filter Topology Function Ports History Fibers Correction
open scoped Classical
variable {α κ:Type} {d:ℕ} {C:κ→ Chart} {B:Copies α Unit}
 {s:Tuple d} {a:Fin d} {p:Unit→ Line}
structure Insertion (s:Tuple d) (a:Fin d) (B:Copies α Unit) (C:κ→ Chart)
   (p:Unit→ Line) where
 carry:Carries B (s a) p
 f:Env Unit
 x:ℝ
 good:Good s a B C f x
 cover:Cover
 lift:Tuple d
 letters:cover.Marks (marked s a B p f) lift
 inputs:α→ Rc.Chart
 hi:∀ j,cover.maps (B.input j) (inputs j)
 root:Rc.Chart
 hroot:∀ z,cover.π (root z)= x
namespace Insertion
variable (D:Insertion s a B C p)
abbrev base:Tuple d:=marked s a B p D.f
def I:Set ℝ:={y | ∃ (w:Word d) (j:α),eval D.base w (B.input j D.x)= y}
def point (w:Word d) (j:α):D.I :=
 ⟨eval D.base w (B.input j D.x),w,j,rfl⟩
def start (j:α):D.I :=
 ⟨B.input j D.x,[],j,by rw [apply_eval]; rfl⟩
lemma countable [Countable α]:D.I.Countable:=by
 apply (countable_range (fun z:Word d × α => (D.point z.1 z.2).val)).mono
 rintro y ⟨w,j,rfl⟩
 exact ⟨(w,j),rfl⟩
lemma action (b:Fin d) (y:ℝ):D.base b y∈ D.I↔y∈ D.I:=by
 constructor
 · rintro ⟨w,j,he⟩
   refine ⟨(b,false)::w,j,?_⟩
   rw [apply_eval] at he ⊢
   change (D.base b).symm (run (signed D.base) w (B.input j D.x))= _
   rw [he,OrderIso.symm_apply_apply]
 · rintro ⟨w,j,rfl⟩
   refine ⟨(b,true)::w,j,?_⟩
   rw [apply_eval,apply_eval]
   rfl
def perm (b:Fin d):=permOn _ (D.base b) (D.action b)
def via (w:Word d) (j:α):Rc.Chart :=
 (Rc.Chart.whole (eval D.lift w)).comp ((D.inputs j).comp D.root)
lemma via_apply (w:Word d) (j:α) (z:ℝ) :
   D.via w j z= eval D.lift w (D.inputs j (D.root z)):=rfl
lemma via_collapse (w:Word d) (j:α) (z:ℝ) :
   D.cover.π (D.via w j z)= eval D.base w (B.input j D.x):=by
 rw [via_apply,D.cover.proj (D.letters.eval_map w),D.cover.proj (D.hi j),D.hroot]
lemma via_eq {u v:Word d} {i j:α}
   (he:eval D.base u (B.input i D.x)= eval D.base v (B.input j D.x)) (z:ℝ) :
   D.via u i z= D.via v j z:=by
 have hg:=D.good.1.same (D.good.word D.carry i u) (D.good.word D.carry j v) he
 obtain ⟨U,hU,ho,hx⟩:=mem_nhds_iff.mp hg
 exact D.cover.germ (D.cover.comp (D.letters.eval_map u) (D.hi i))
   (D.cover.comp (D.letters.eval_map v) (D.hi j)) U ho (fun _ hy => hU hy)
   (show D.cover.π (D.root z)∈ U from (D.hroot z).symm ▸ hx)
def box (i:D.I):Rc.Chart :=
 D.via i.property.choose i.property.choose_spec.choose
lemma box_eq (i:D.I) {w:Word d} {j:α}
   (he:eval D.base w (B.input j D.x)= i.val) (z:ℝ) :
   D.box i z= D.via w j z :=
 D.via_eq (i.property.choose_spec.choose_spec.trans he.symm) z
lemma collapse (i:D.I) (z:ℝ):D.cover.π (D.box i z)= i.val :=
 (D.via_collapse _ _ z).trans i.property.choose_spec.choose_spec
lemma sep:Rc.Sepd D.box:=by
 intro i j y z he
 exact Subtype.ext ((D.collapse i y).symm.trans ((congrArg D.cover.π he).trans (D.collapse j z)))
def fibers:Fibers D.I d:=⟨D.box,D.sep,D.perm⟩
lemma labelled:D.fibers.Labelled D.base (fun y => y.val):=by
 intro b y
 rfl
lemma coherent:D.fibers.Coherent D.lift:=by
 intro b i z
 obtain ⟨w,j,he⟩:=i.property
 have ht:eval D.base ((b,true)::w) (B.input j D.x)= (D.perm b i).val:=by
   rw [apply_eval] at he ⊢
   exact congrArg (D.base b) he
 change D.lift b (D.box i z)= D.box (D.perm b i) z
 rw [D.box_eq i he,D.box_eq _ ht,via_apply,via_apply,apply_eval,apply_eval]
 rfl
lemma box_start (j:α) (z:ℝ):D.box (D.start j) z= D.inputs j (D.root z):=by
 rw [D.box_eq _ (w:=[]) (j:=j) (by rw [apply_eval]; rfl),via_apply,apply_eval]
 rfl
def li (i:D.I):ℤ:=height (system s a C B) D.f () D.x i.val
lemma binary (i:D.I):D.li i= 0 ∨ D.li i= 1:=height_binary _ _ _ _ _
def S:Set D.I:=range D.start
lemma start_inj:Injective D.start:=fun _ _ h => B.ins (congrArg Subtype.val h)
lemma active (i:D.I):i∈ D.S↔AtCall B () D.x i.val:=by
 constructor
 · rintro ⟨j,rfl⟩
   exact ⟨j,Subsingleton.elim _ _,rfl⟩
 · rintro ⟨j,_,he⟩
   exact ⟨j,Subtype.ext he⟩
lemma cost_eq (b:Fin d) (i:D.I) :
   mark a D.S b i= D.li (D.fibers.act b i) - D.li i:=by
 have eq:mark a D.S b i= cost B a () D.x b i.val:=by
   by_cases h:b= a <;> simp [mark,D.active,cost,weight,h]
 exact eq.trans ((marked_passage D.carry C D.f () D.x b i.val).count D.good.1)
end Insertion
end K88.Generic
end
end

section
section
namespace K88.Generic.Fibers
open Set History Ports
open scoped Classical
variable {I T:Type} {d:ℕ} (L:Fibers I d) (w:Word d) (a:Fin d)
 {S:Set I} (site:S→ T)
def slice (t:T):Set I:={i | ∃ hi:i∈ S,site ⟨i,hi⟩= t}
def district (t:T):=L.protectedSet w (L.calls a (slice site t))
def region (S:Set I):=L.protectedSet w (L.calls a S)
def actual (q:T→ Line) (i:I):Line :=
 if hi:i∈ S then q (site ⟨i,hi⟩) else 1
def alongSite (q:T→ Line) (i:I):Line :=
 if h:∃ t,i∈ L.district w a site t then q h.choose else 1
def Distinct:Prop:=Pairwise fun t u =>
 Disjoint (L.district w a site t) (L.district w a site u)
lemma region_iff (i:I) :
   i∈ L.region w a S↔∃ t,i∈ L.district w a site t:=by
 constructor
 · rintro ⟨n,b,u,v,he,ha,hi⟩
   exact ⟨site ⟨_,hi⟩,n,b,u,v,he,ha,hi,rfl⟩
 · rintro ⟨t,n,b,u,v,he,ha,hi,_⟩
   exact ⟨n,b,u,v,he,ha,hi⟩
variable {L w a site}
lemma Distinct.at_site (h:L.Distinct w a site) (q:T→ Line) {i:I} {t:T}
   (hi:i∈ L.district w a site t):L.alongSite w a site q i= q t:=by
 have ex:∃ t,i∈ L.district w a site t:=⟨t,hi⟩
 rw [alongSite,dif_pos ex]
 have e:ex.choose= t:=by
   by_contra hn
   exact disjoint_left.mp (h hn) ex.choose_spec hi
 rw [e]
lemma Distinct.same (h:L.Distinct w a site) (q:T→ Line)
   (i:I) (hi:i∈ L.region w a S) :
   L.alongSite w a site q (L.walk w i)= L.alongSite w a site q i:=by
 obtain ⟨t,ht⟩:=(L.region_iff w a site i).mp hi
 have ht':L.walk w i∈ L.district w a site t:=(L.protected_iff _ _ i).mpr ht
 rw [h.at_site q ht',h.at_site q ht]
lemma Distinct.aligned (h:L.Distinct w a site) (q:T→ Line) :
   L.Aligned w (L.region w a S) (mark a S) (actual site q) (L.alongSite w a site q):=by
 intro i _ b u v he hm
 have hc:L.walk v i∈ L.calls a S b:=by
   by_contra hn
   exact hm (if_neg hn)
 let j:=L.entry b (L.walk v i)
 have hj:j∈ S:=hc.2
 have ht:i∈ L.district w a site (site ⟨j,hj⟩) :=
   L.protected_shields w _ b u v he i ⟨hc.1,hj,rfl⟩
 rw [h.at_site q ht]
 exact dif_pos hj
lemma distinct_of_barriers {s:Tuple d} {x:I→ ℝ} (h:L.Labelled s x)
   {R:ℝ} {l r:T→ ℝ} (hl:∀ t,eval s w (l t)= l t)
   (hr:∀ t,eval s w (r t)= r t)
   (sep:Pairwise fun t u => Disjoint (Ioo (l t) (r t)) (Ioo (l u) (r u)))
   (bound:∀ b u v,w= u ++ b :: v→ ∀ z,|eval s v z - z| ≤ R)
   (band:∀ t b j,j∈ L.calls a (slice site t) b →
     x j∈ Ioo (l t + R) (r t - R)):L.Distinct w a site:=by
 intro t u hne
 exact disjoint_left.mpr fun i hi hj => disjoint_left.mp (sep hne)
   (h.localize (hl t) (hr t) R bound (band t) hi)
   (h.localize (hl u) (hr u) R bound (band u) hj)
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set History Rc
variable {I:Type} {d:ℕ} {L L':Fibers I d} {s t:Tuple d}
 {H:I→ ℤ} {q q':I→ K88.Line} {W:Set I} {w:Word d}
 {E:LiftRel}
lemma step_square (A X Y:K88.Line) (c e:Rc.Chart) :
   (∀ u,A (c u)= e ((Y * X⁻¹) u))↔(∀ u,A (c (X u))= e (Y u)):=by
 constructor
 · intro h u
   rw [h]
   change e (Y (X.symm (X u)))= _
   rw [OrderIso.symm_apply_apply]
 · intro h u
   have he:=h (X.symm u)
   rw [OrderIso.apply_symm_apply] at he
   exact he
lemma Along.squares (h:L.Along s w W H q) (i:I) (hi:i∈ W)
   (a:Letter d) (u v:Word d) (he:w= u ++ a :: v) (z:ℝ) :
   signed s a (L.box (L.walk v i) ((q i ^ H (L.walk v i)) z)) =
     L.box (L.turn a (L.walk v i)) ((q i ^ H (L.turn a (L.walk v i))) z):=by
 apply (step_square _ _ _ _ _).mp
 simpa only [zpow_sub] using h i hi a u v he
lemma maps_height (c e:Rc.Chart) {A A':K88.Line}
   (hc:E.maps c e) (ha:E.maps A A') (n:ℤ) (hn:n= 0 ∨ n= 1) :
   E.maps (fun u => c ((A ^ n) u)) (fun u => e ((A' ^ n) u)):=by
 rcases hn with rfl | rfl
 · simp only [zpow_zero]
   exact hc
 · simp only [zpow_one]
   exact E.comp hc ha
lemma lift_signed_square {b:Letter d} {g k g' k':ℝ→ ℝ}
   (hs:∀ j,E.maps (s j) (t j)) (hg:E.maps g g') (hk:E.maps k k')
   (h:∀ u,signed s b (g u)= k u) :
   ∀ u,signed t b (g' u)= k' u:=by
 rcases b with ⟨j,_|_⟩
 · have h':∀ u,g u= s j (k u):=fun u => (s j).symm_apply_eq.mp (h u)
   exact fun u => (t j).symm_apply_eq.mpr (LiftRel.agree hg (E.comp (hs j) hk) h' u)
 · exact LiftRel.agree (E.comp (hs j) hg) hk h
def enlarged (L:Fibers I d) (box:I→ Rc.Chart)
   (hm:∀ i,E.maps (L.box i) (box i)):Fibers I d where
 box:=box
 sep:=LiftRel.sep hm L.sep
 act:=L.act
lemma enlarged_walk (L:Fibers I d) (box:I→ Rc.Chart)
   (hm:∀ i,E.maps (L.box i) (box i)) (v:Word d) :
   (L.enlarged box hm).walk v= L.walk v:=by
 induction v with
 | nil => rfl
 | cons a v ih =>
   rw [walk,walk,ih]
   rfl
lemma Along.enlarged {box:I→ Rc.Chart}
   (h:L.Along s w W H q) (hb:∀ i,E.maps (L.box i) (box i))
   (hs:∀ a,E.maps (s a) (t a)) (hq:∀ i,E.maps (q i) (q' i))
   (height:∀ i,H i= 0 ∨ H i= 1) :
   (L.enlarged box hb).Along t w W H q':=by
 intro i hi a u v he
 rw [enlarged_walk,zpow_sub]
 apply (step_square _ _ _ _ _).mpr
 exact lift_signed_square (b:=a) hs
   (maps_height _ _ (hb (L.walk v i)) (hq i) _ (height _))
   (maps_height _ _ (hb (L.turn a (L.walk v i))) (hq i) _ (height _))
   (h.squares i hi a u v he)
lemma Shields.enlarged {M:Letter d→ Set I} {box:I→ Rc.Chart}
   (h:L.Shields w W M) (hb:∀ i,E.maps (L.box i) (box i)) :
   (L.enlarged box hb).Shields w W M:=by
 intro a u v he i
 rw [enlarged_walk]
 exact h a u v he i
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set History Ports Function
open scoped Classical
variable {I T α:Type} {d:ℕ} {a ref:Fin d} {L:Fibers I d}
 {S:Set I} {site:S→ T} {B B':Copies α T} {s s₀ t:Tuple d}
 {w k c:Word d} {H:I→ ℤ} {p q:T→ Line}
structure Corresponds (L:Fibers I d) (a:Fin d) {S:Set I} (site:S→ T)
   (B:Copies α T) where
 index:α→ S
 onto:Surjective index
 place:∀ j,site (index j)= B.place j
 input:∀ j z,B.input j z= L.box (index j).val z
 output:∀ j z,B.output j z= L.box (L.act a (index j).val) z
namespace Corresponds
variable (D:L.Corresponds a site B)
lemma actual_index (p:T→ Line) (j:α) :
   actual site p (D.index j).val= p (B.place j):=by
 rw [actual,dif_pos (D.index j).property]
 exact congrArg p (D.place j)
include D
lemma carries (h:Carries B (s a) p):Carries (L.copyPorts a S) (s a) (actual site p):=by
 intro i z
 obtain ⟨j,rfl⟩:=D.onto i
 change s a (L.box (D.index j).val z) =
   L.box (L.act a (D.index j).val) (actual site p (D.index j).val z)
 rw [← D.input,← D.output,D.actual_index,h]
lemma replacement (h:Carries B (s a) p) (q:T→ Line) :
   replace s a B p q= replace s a (L.copyPorts a S) (actual site p) (actual site q):=by
 funext b
 by_cases hb:b= a
 · subst b
   ext z
   rw [replace,replace,Function.update_self,Function.update_self]
   by_cases hz:Rc.Hit B.input z
   · obtain ⟨j,y,rfl⟩:=hz
     rw [h.changed q,D.output,D.input]
     have e:=((D.carries h).changed (actual site q)) (D.index j) y
     change _= L.box (L.act a (D.index j).val) (actual site q (D.index j).val y) at e
     rw [D.actual_index] at e
     exact e.symm
   · rw [h.off _ hz]
     symm
     apply (D.carries h).off
     rintro ⟨i,y,e⟩
     obtain ⟨j,rfl⟩:=D.onto i
     exact hz ⟨j,y,(D.input j y).trans e⟩
 · simp only [replace,Function.update_of_ne hb]
lemma along (h:Carries B (s a) p)
   (sep:L.Distinct w a site) (hd:∀ b i,mark a S b i= H (L.act b i) - H i)
   (old:L.Along s w (L.region w a S) H (L.alongSite w a site p)) (q:T→ Line) :
   L.Along (replace s a B p q) w (L.region w a S) H (L.alongSite w a site q):=by
 rw [D.replacement h]
 exact old.replaced (D.carries h) (sep.aligned q) hd
def update (h:Carries B (s a) p) (ht:t= replace s a B p q) (href:ref≠a)
   (sep:L.Distinct w a site) (hd:∀ b i,mark a S b i= H (L.act b i) - H i)
   (original:L.Along s₀ w (L.region w a S) H (fun _ => 1))
   (old:L.Along s w (L.region w a S) H (L.alongSite w a site p))
   (anchor:eval s₀ w= eval s c * s ref * (eval s c)⁻¹)
   (controller:eval t c= eval s c)
   (readout:(L.restricted (L.region w a S)).Follows (eval s k) 1
     (pow H (L.alongSite w a site p)))
   (revise:eval t k= L.write (L.region w a S) (ratio H
       (L.alongSite w a site p) (L.alongSite w a site q)) * eval s k) :
   Update s t ref w k c :=
 Fibers.update (D.carries h) (ht.trans (D.replacement h q)) href (L.port_mask a S)
   (L.protected_shields _ _) (L.protected_iff _ _) (sep.same q) original old
   (by rw [ht]; exact D.along h sep hd old q) anchor controller readout revise
def enlarged {E:Rc.LiftRel} {box:I→ Rc.Chart}
   (hb:∀ i,E.maps (L.box i) (box i))
   (hi:∀ j,E.maps (B.input j) (B'.input j))
   (ho:∀ j,E.maps (B.output j) (B'.output j))
   (hp:∀ j,B.place j= B'.place j) :
   (L.enlarged box hb).Corresponds a site B' where
 index:=D.index
 onto:=D.onto
 place j:=(D.place j).trans (hp j)
 input j:=Rc.LiftRel.agree (hi j) (hb _) (D.input j)
 output j:=Rc.LiftRel.agree (ho j) (hb _) (D.output j)
end Corresponds
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic
open Set Function History Fibers Ports Local
open scoped Classical
variable {α T κ:Type} {d:ℕ} {s:Tuple d} {a:Fin d} {C:κ→ Chart}
 {p:Unit→ Line}
def common (B:Copies α T):Copies α Unit where
 input:=B.input
 output:=B.output
 place _:=()
 ins:=B.ins
 outs:=B.outs
lemma carries_common {B:Copies α T} {g:Line} {r:Line}
   (h:Carries B g (fun _ => r)):Carries (common B) g (fun _ => r):=h
def fragment (A:Pattern α) (r:Rc.Chart):Pattern α where
 c j:=(A.c j).comp r
 sep:=fun _ _ _ _ e => A.sep e
 inside j z:=A.inside j (r z)
lemma carries_fragment {U:Sites} {A D:Pattern α} {g r:Line}
   (h:Carries (Pattern.ports U A D) g (fun _ => r)) (q:Rc.Chart) :
   Carries (Pattern.ports U (fragment A q)
     (fragment D ((Rc.Chart.whole r).comp q))) g (fun _ => 1) :=
 fun j z => h j (q z)
namespace Insertion
variable {B:Copies α Unit} (D:Insertion s a B C p)
def bySite (P:α→ T) (y:D.S):T:=P y.property.choose
lemma bySite_start (P:α→ T) (j:α) (h:D.start j∈ D.S) :
   D.bySite P ⟨D.start j,h⟩= P j :=
 congrArg P (D.start_inj h.choose_spec)
lemma out_start {A:Copies α T} (carry:Carries A (D.lift a) (fun _ => 1))
   (hi:∀ j z,A.input j z= D.inputs j (D.root z)) (j:α) (z:ℝ) :
   A.output j z= D.fibers.box (D.fibers.act a (D.start j)) z:=by
 rw [← D.coherent a (D.start j) z]
 change A.output j z= D.lift a (D.box (D.start j) z)
 rw [D.box_start,← hi]
 exact (carry j z).symm
def correspondence {A:Copies α T} (carry:Carries A (D.lift a) (fun _ => 1))
   (hi:∀ j z,A.input j z= D.inputs j (D.root z)) :
   D.fibers.Corresponds a (D.bySite A.place) A where
 index j:=⟨D.start j,j,rfl⟩
 onto:=by
   rintro ⟨i,j,rfl⟩
   exact ⟨j,rfl⟩
 place j:=D.bySite_start _ j _
 input j z:=(hi j z).trans (D.box_start j z).symm
 output:=D.out_start carry hi
variable {U:Sites} {A E:Pattern α}
 (G:Insertion s a (common (Pattern.ports U A E)) C p)
end Insertion
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set History Ports Fibers Local
open L88.Localized (chart Site I₀)
open scoped Classical
variable {α β κ:Type} {d:ℕ} {s:Tuple d} {a:Fin d} {C:κ→ Chart}
 {p:Unit→ Line} {U V:Sites} {A E:Pattern α} {w:Word d}
def center (j:Site):=(j.1:ℝ)
lemma in_window (j:Site) (u:ℝ) (hu:u∈ I₀) :
   chart j u∈ Ioo (center j - 2) (center j + 2):=by
 obtain ⟨hl,hr⟩:-2 < u∧u < 2:=hu
 unfold chart center
 split <;> constructor <;> linarith
lemma port_window (A E:Pattern α) (b:Letter d) (y:ℝ)
   (hy:y∈ portSet (common (Pattern.ports U A E)) a b) :
   ∃ j:U.T,y∈ Ioo (center j - 2) (center j + 2):=by
 rcases b with ⟨k,_|_⟩
 · obtain ⟨⟨j,i⟩,u,rfl⟩:Rc.Hit (Pattern.boxes U E) y:=hy.2
   exact ⟨j,in_window j _ (E.inside i u)⟩
 · obtain ⟨⟨j,i⟩,u,rfl⟩:Rc.Hit (Pattern.boxes U A) y:=hy.2
   exact ⟨j,in_window j _ (A.inside i u)⟩
lemma budget_suffix {R:ℝ} (h:L88.Barriers.Budget (signed s) w R)
   (b:Letter d) (u v:Word d) (he:w= u ++ b :: v) (y:ℝ) :
   |eval s v y - y| ≤ R:=by
 rw [apply_eval]
 exact h y (u ++ [b]) v (by simpa using he.symm)
namespace Insertion
variable (D:Insertion s a (common (Pattern.ports U A E)) C p)
abbrev sites:=D.bySite Prod.fst
lemma start_image (j:U.T × α) :
   D.base a (D.start j).val= Pattern.boxes U E j (assigned D.f () D.x):=by
 change marked s a _ p D.f a ((common (Pattern.ports U A E)).input j D.x)= _
 rw [marked,Function.update_self,D.carry.changed]
 rfl
lemma call_window (t:U.T) (b:Letter d) (i:D.I)
   (hi:i∈ D.fibers.calls a (slice D.sites t) b) :
   i.val∈ Ioo (center t - 2) (center t + 2):=by
 obtain ⟨hb,hj,he⟩:=hi
 obtain ⟨j,hj'⟩:=show ∃ j,D.start j= D.fibers.entry b i from hj
 have ht:j.1= t:=by
   have hh:D.start j∈ D.S:=⟨j,rfl⟩
   exact (D.bySite_start Prod.fst j hh).symm.trans
     ((congrArg D.sites (show (⟨D.start j,hh⟩:D.S)= ⟨_,hj⟩ from
       Subtype.ext hj')).trans he)
 rw [← ht]
 rcases b with ⟨b,_|_⟩
 · change b= a at hb
   subst b
   change D.start j= (D.fibers.act a).symm i at hj'
   have ee:D.fibers.act a (D.start j)= i:=(Equiv.eq_symm_apply _).mp hj'
   rw [← ee]
   change D.base a (D.start j).val∈ _
   rw [D.start_image]
   exact in_window j.1 _ (E.inside j.2 _)
 · change D.start j= i at hj'
   rw [← hj']
   exact in_window j.1 _ (A.inside j.2 _)
structure Stops (w:Word d) (R:ℝ) where
 l:U.T→ ℝ
 r:U.T→ ℝ
 budget:L88.Barriers.Budget (signed D.base) w R
 left:∀ j,eval D.base w (l j)= l j
 right:∀ j,eval D.base w (r j)= r j
 apart:Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))
 margin:∀ j,l j + R ≤ center j - 2∧center j + 2 ≤ r j - R
variable {D} {R:ℝ} (F:D.Stops w R)
namespace Stops
include F
lemma band (t:U.T) (b:Letter d) (i:D.I)
   (hi:i∈ D.fibers.calls a (slice D.sites t) b) :
   i.val∈ Ioo (F.l t + R) (F.r t - R):=by
 have h:=D.call_window t b i hi
 exact ⟨lt_of_le_of_lt (F.margin t).1 h.1,lt_of_lt_of_le h.2 (F.margin t).2⟩
lemma distinct:D.fibers.Distinct w a D.sites :=
 distinct_of_barriers D.labelled F.left F.right F.apart (budget_suffix F.budget) F.band
lemma inside (t:U.T) {i:D.I} (hi:i∈ D.fibers.district w a D.sites t) :
   i.val∈ Ioo (F.l t) (F.r t) :=
 D.labelled.localize (F.left t) (F.right t) R (budget_suffix F.budget) (F.band t) hi
lemma trace (t:U.T) {i:D.I} (hi:i∈ D.fibers.district w a D.sites t)
   (b:Letter d) (u v:Word d) (he:w= u ++ b :: v) :
   (D.fibers.walk v i).val∈ Ioo (F.l t - R) (F.r t + R):=by
 have hl:=F.inside t hi
 have ht:=D.labelled.walk v i
 change (D.fibers.walk v i).val= eval D.base v i.val at ht
 rw [ht]
 obtain ⟨l,r⟩:=abs_le.mp (budget_suffix F.budget b u v he i.val)
 exact ⟨by linarith [hl.1],by linarith [hl.2]⟩
lemma away {A' E':Pattern β}
   (far:∀ t:U.T,∀ j:V.T,Disjoint (Ioo (F.l t - R) (F.r t + R))
      (Ioo (center j - 3) (center j + 3))) :
   D.fibers.Away w (D.fibers.region w a D.S) (Pattern.ports V A' E') a:=by
 intro i hi b u v he z hz
 obtain ⟨t,ht⟩:=(D.fibers.region_iff w a D.sites i).mp hi
 obtain ⟨j,hj⟩:=port_window (U:=V) (a:=a) A' E' b _ hz
 have h:=D.cover.bounded (D.fibers.box (D.fibers.walk v i) z)
 change |D.cover.π (D.box (D.fibers.walk v i) z) - D.fibers.box (D.fibers.walk v i) z| ≤ 1 at h
 rw [D.collapse] at h
 obtain ⟨l,r⟩:=abs_le.mp h
 exact disjoint_left.mp (far t j) (F.trace t ht b u v he)
   ⟨by linarith [hj.1],by linarith [hj.2]⟩
end Stops
end Insertion
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set History Ports Fibers Local
open L88.Localized (Site shift)
open scoped Classical
variable {α β κ:Type} {d:ℕ} {s:Tuple d} {a:Fin d} {C:κ→ Chart}
 {p:Unit→ Line} {T U:Sites} {A E:Pattern α} {w:Word d} {H R:ℝ}
 {N:ℤ} {r₀:ℕ}
lemma centers_apart (P:Pair T N r₀) (i j:P.U.T) (h:i≠j) :
   center i + 10 * P.k < center j ∨ center j + 10 * P.k < center i:=by
 rcases P.wide i i.property j j.property (fun e => h (Subtype.ext e)) with e|e
 · left; unfold center; exact_mod_cast e
 · right; unfold center; exact_mod_cast e
lemma controller_gap (P:Pair T N r₀) (hk:0 ≤ (P.k:ℝ)) (i:P.U.T) (j:P.V.T) :
   center i + P.k ≤ center j ∨ center j + P.k ≤ center i:=by
 have hj:shift (-P.k) j∈ P.U.T:=by
   exact (show j.val∈ shifted P.U.T P.k from (Set.ext_iff.mp P.offset j.val).mp j.property)
 let u:P.U.T:=⟨shift (-P.k) j,hj⟩
 have hu:center u= center j - P.k ∨ center u= center j + P.k:=by
   cases e:j.val.2 <;> simp [center,u,shift,e,sub_eq_add_neg]
 by_cases h:i= u
 · subst i
   rcases hu with hu|hu
   · left; linarith
   · right; linarith
 rcases centers_apart P i u h with h'|h'
 · left; rcases hu with hu|hu <;> linarith
 · right; rcases hu with hu|hu <;> linarith
lemma scale (P:Pair T N r₀) (hN:100 * (H + R + 10) < (N:ℝ)) :
   100 * (H + R + 10) < (P.k:ℝ):=lt_trans hN (by exact_mod_cast P.far)
lemma common_budget (hs:∀ b,Law (s b)) (w:Word d) :
   ∃ M:ℝ,4 ≤ M∧∀ b∈ w,∀ y,|signed s b y - y| ≤ M:=by
 induction w with
 | nil => exact ⟨4,le_rfl,by simp⟩
 | cons b w ih =>
   obtain ⟨M,hM,hm⟩:=ih
   obtain ⟨N,_,hn⟩:=(signed_rule hs b).bounded
   refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
   intro j hj y
   rcases List.mem_cons.mp hj with rfl|hj
   · exact (hn y).trans (le_max_right _ _)
   · exact (hm j hj y).trans (le_max_left _ _)
lemma local_displacement {M:ℝ} (hM:4 ≤ M) (t:Site) (x y:ℝ)
   (hx:x∈ Ioo (center t - 2) (center t + 2))
   (hy:y∈ Ioo (center t - 2) (center t + 2)):|x-y| ≤ M :=
 abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
lemma replacement_budget {u v:U.T→ Line} {M:ℝ}
   (h:Carries (Pattern.ports U A E) (s a) u) (hM:4 ≤ M)
   (hm:∀ b∈ w,∀ y,|signed s b y - y| ≤ M) :
   L88.Barriers.Budget (signed (replace s a (Pattern.ports U A E) u v)) w (w.length * M):=by
 refine L88.Barriers.budget_of_letters (by linarith:0 ≤ M) ?_ le_rfl
 intro b hb y
 by_cases hy:y∈ portSet (Pattern.ports U A E) a b
 · rcases b with ⟨b,_|_⟩
   · obtain ⟨he,hh⟩:=hy
     change b= a at he
     subst b
     obtain ⟨⟨t,j⟩,z,rfl⟩:Rc.Hit (Pattern.ports U A E).output y:=hh
     change (|(replace s a (Pattern.ports U A E) u v a)⁻¹ _ - _| ≤ M)
     rw [replace,Function.update_self,(h.changed v).inv]
     exact local_displacement hM t _ _ (in_window t _ (A.inside j _)) (in_window t _ (E.inside j _))
   · obtain ⟨he,hh⟩:=hy
     change b= a at he
     subst b
     obtain ⟨⟨t,j⟩,z,rfl⟩:Rc.Hit (Pattern.ports U A E).input y:=hh
     change (|replace s a (Pattern.ports U A E) u v a _ - _| ≤ M)
     rw [replace,Function.update_self,h.changed]
     exact local_displacement hM t _ _ (in_window t _ (E.inside j _)) (in_window t _ (A.inside j _))
 rw [replace_fixed h v b y hy]
 exact hm b hb y
namespace Insertion
variable (D:Insertion s a (common (Pattern.ports U A E)) C p)
lemma budget {M:ℝ} (hM:4 ≤ M) (hm:∀ b∈ w,∀ y,|signed s b y - y| ≤ M) :
   L88.Barriers.Budget (signed D.base) w (w.length * M) :=
 replacement_budget (a:=a) (s:=s) (U:=U) (A:=A) (E:=E)
   (u:=fun _ => p ()) (v:=fun _ => assigned D.f ()) D.carry hM hm
lemma fixed_near (witness:L88.Barriers.Witnesses (signed s) w H) (z:ℝ)
   (sep:∀ t:U.T,Disjoint (Icc z (z + H)) (Ioo (center t - 2) (center t + 2))) :
   ∃ y∈ Icc z (z + H),eval D.base w y= y:=by
 have hm:L88.Barriers.Matches (signed s) (signed D.base) w (Icc z (z + H)):=by
   intro b _ y hy
   have hn:y ∉ portSet (common (Pattern.ports U A E)) a b:=by
     intro hit
     obtain ⟨t,ht⟩:=port_window A E b y hit
     exact disjoint_left.mp (sep t) hy ht
   exact (replace_fixed D.carry (assigned D.f) b y hn).symm
 obtain ⟨y,hy,he⟩:=witness.fixed z hm
 refine ⟨y,hy,?_⟩
 rw [apply_eval]
 exact he
variable (P:Pair T N r₀) (G:Insertion s a (common (Pattern.ports P.U A E)) C p)
structure Safe (w:Word d) (R H:ℝ) extends G.Stops w R where
 outer:∀ t:P.U.T,center t - (H + R + 3) ≤ l t∧r t ≤ center t + (H + R + 3)
 far:∀ t:P.U.T,∀ j:P.V.T,Disjoint (Ioo (l t - R) (r t + R))
   (Ioo (center j - 3) (center j + 3))
lemma safe_exists (hH:0 ≤ H) (hR:0 ≤ R) (hN:100 * (H + R + 10) < (N:ℝ))
   (witness:L88.Barriers.Witnesses (signed s) w H)
   (budget:L88.Barriers.Budget (signed G.base) w R) :
   Nonempty (Safe P G w R H):=by
 have hk:=scale P hN
 have left (i:P.U.T):∃ y∈ Icc (center i - (H + R + 3))
     (center i - (H + R + 3) + H),eval G.base w y= y:=by
   apply G.fixed_near witness
   intro t
   apply disjoint_left.mpr
   rintro y ⟨yl,yr⟩ ⟨tl,tr⟩
   by_cases he:i= t
   · subst t; linarith
   rcases centers_apart P i t he with h|h <;> linarith
 have right (i:P.U.T):∃ y∈ Icc (center i + R + 3)
     (center i + R + 3 + H),eval G.base w y= y:=by
   apply G.fixed_near witness
   intro t
   apply disjoint_left.mpr
   rintro y ⟨yl,yr⟩ ⟨tl,tr⟩
   by_cases he:i= t
   · subst t; linarith
   rcases centers_apart P i t he with h|h <;> linarith
 choose l hl fl using left
 choose r hr fr using right
 have bounds (i:P.U.T):center i - (H + R + 3) ≤ l i∧r i ≤ center i + (H + R + 3) :=
   ⟨(hl i).1,by linarith [(hr i).2]⟩
 refine ⟨⟨⟨l,r,budget,fl,fr,?_,?_⟩,bounds,?_⟩⟩
 · intro i j h
   apply disjoint_left.mpr
   rintro y ⟨il,ir⟩ ⟨jl,jr⟩
   obtain ⟨i₁,i₂⟩:=bounds i
   obtain ⟨j₁,j₂⟩:=bounds j
   rcases centers_apart P i j h with e|e <;> linarith
 · intro i
   exact ⟨by linarith [(hl i).2],by linarith [(hr i).1]⟩
 · intro i j
   apply disjoint_left.mpr
   rintro y ⟨il,ir⟩ ⟨jl,jr⟩
   obtain ⟨i₁,i₂⟩:=bounds i
   change l i - R < y at il
   change y < r i + R at ir
   rcases controller_gap P (by linarith) i j with e|e <;> linarith
end Insertion
end K88.Generic
end
end

section
section
namespace K88.Generic.Fibers
open History Set
variable {I T:Type} {d:ℕ} (L:Fibers I d)
def Match (g:ℝ→ ℝ) (i j:I):Prop:=∀ z,g (L.box i z)= L.box j z
def Commutes (s:Tuple d) (w:Word d) (W:Set I) (g:ℝ→ ℝ):Prop :=
 ∀ i∈ W,∀ b u v,w= u ++ b :: v→ ∀ z,
   g (signed s b (L.box (L.walk v i) z))= signed s b (g (L.box (L.walk v i) z))
def approach (b:Letter d) (v:Word d):=if b.2 then v else b :: v
lemma approach_eq (b:Letter d) (v:Word d) (i:I) :
   L.walk (approach b v) i= L.entry b (L.walk v i):=by
 rcases b with ⟨b,_|_⟩ <;> rfl
variable {L} {a:Fin d} {s:Tuple d} {w:Word d} {W S:Set I} {g:ℝ→ ℝ}
 {site:S→ T} {t u:T}
lemma district_pow (i:I) (n:ℤ) :
   (L.walk w ^ n) i∈ L.district w a site t↔i∈ L.district w a site t:=by
 constructor
 · rintro ⟨m,hm⟩
   refine ⟨m+n,?_⟩
   rw [zpow_add]
   exact hm
 · rintro ⟨m,hm⟩
   refine ⟨m-n,?_⟩
   change (L.walk w ^ (m-n) * L.walk w ^ n) i∈ _
   rw [← zpow_add,sub_add_cancel]
   exact hm
lemma Commutes.part (hc:L.Commutes s w W g) (h:L.Coherent s) (i:I)
   (hi:i∈ W) (j:I) (u v:Word d) (hw:w= u ++ v) :
   L.Match g (L.walk v i) (L.walk v j)↔L.Match g i j:=by
 induction v generalizing u with
 | nil => rfl
 | cons b v ih =>
   rw [← ih (u ++ [b]) (by simpa using hw)]
   constructor
   · intro e z
     apply (signed s b).injective
     rw [← hc i hi b u v hw z,base_signed h,base_signed h]
     exact e z
   · intro e z
     change g (L.box (L.turn b (L.walk v i)) z)= L.box (L.turn b (L.walk v j)) z
     rw [← base_signed h b,← base_signed h b,hc i hi b u v hw z,e]
lemma Commutes.iterate (hc:L.Commutes s w (L.district w a site t) g) (h:L.Coherent s)
   (i:I) (hi:i∈ L.district w a site t) (j:I) (n:ℤ) :
   L.Match g ((L.walk w ^ n) i) ((L.walk w ^ n) j)↔L.Match g i j:=by
 have step (m:ℤ) :
     L.Match g ((L.walk w ^ (m+1)) i) ((L.walk w ^ (m+1)) j) ↔
     L.Match g ((L.walk w ^ m) i) ((L.walk w ^ m) j):=by
   rw [add_comm m,zpow_add,zpow_one]
   exact hc.part h _ ((district_pow i m).mpr hi) _ [] w rfl
 induction n using Int.induction_on with
 | zero => rw [zpow_zero]; rfl
 | succ k ih => exact (step _).trans ih
 | pred k ih =>
   have e:=step (-(k:ℤ)-1)
   rw [sub_add_cancel] at e
   exact e.symm.trans ih
lemma Commutes.transfer (hc:L.Commutes s w (L.district w a site t) g) (h:L.Coherent s)
   (ports:∀ i∈ slice site t,∃ j∈ slice site u,L.Match g i j)
   (i:I) (hi:i∈ L.district w a site t) :
   ∃ j∈ L.district w a site u,L.Match g i j:=by
 obtain ⟨n,b,r,v,hw,hb,hx⟩:=show ∃ n:ℤ,(L.walk w ^ n) i ∈
   L.exposed w (L.calls a (slice site t)) from hi
 obtain ⟨j,hj,e⟩:=ports _ hx
 obtain ⟨k,rfl⟩:=(L.walk (approach b v)).surjective j
 obtain ⟨l,rfl⟩:=(L.walk w ^ n).surjective k
 have hp:∃ r',w= r' ++ approach b v:=by
   unfold approach
   split
   · exact ⟨r ++ [b],by simpa using hw⟩
   · exact ⟨r,hw⟩
 obtain ⟨r',hr⟩:=hp
 rw [approach_eq] at hj
 refine ⟨l,⟨n,b,r,v,hw,hb,hj⟩,(hc.iterate h i hi l n).mp ?_⟩
 apply (hc.part h _ ((district_pow i n).mpr hi) _ r' _ hr).mp
 rw [L.approach_eq b v ((L.walk w ^ n) i)]
 exact e
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic
open Set History Ports Fibers Local
open L88.Localized (Site chart)
open L88.Recurrence L88.LocalRules L88.Selectors
def opposite (t:Site):Site:=(if t.2 then -t.1 else t.1,t.2)
def grid (t u:Site):=(pose u).comp (pose (opposite t))
def grids (p:Site × Site):=openChart (grid p.1 p.2)
lemma opposite_chart (t:Site) (z:ℝ):chart (opposite t) (chart t z)= z:=by
 cases e:t.2 <;> simp [chart,opposite,e]
lemma chart_opposite (t:Site) (z:ℝ):chart t (chart (opposite t) z)= z:=by
 cases e:t.2 <;> simp [chart,opposite,e]
lemma grid_chart (t u:Site) (z:ℝ):grid t u (chart t z)= chart u z :=
 congrArg (chart u) (opposite_chart t z)
lemma grid_cancel (t u:Site) (z:ℝ):grid u t (grid t u z)= z:=by
 change grid u t (chart u (chart (opposite t) z))= _
 rw [grid_chart,chart_opposite]
lemma grid_maps (L:Cover) (t u:Site):L.maps (grid t u) (grid t u):=by
 have e:=L.comp (pose_map L u) (pose_map L (opposite t))
 exact e
lemma grid_shift {t u:Site} (hs:t.2= u.2) (y:ℝ) :
   grid t u y= y + (((2*u.1:ℤ):ℝ) - ((2*t.1:ℤ):ℝ)) / 2:=by
 change chart u (chart (opposite t) y)= _
 cases e:u.2 <;> simp [opposite,chart,hs,e] <;> ring
lemma grid_flip {t u:Site} (hs:t.2≠u.2) (y:ℝ) :
   grid t u y= (((2*u.1:ℤ):ℝ) + ((2*t.1:ℤ):ℝ)) / 2 - y:=by
 change chart u (chart (opposite t) y)= _
 cases e:t.2 <;> cases e':u.2 <;> simp [e,e'] at hs <;>
   simp [opposite,chart,e,e'] <;> ring
lemma grid_dist (t u:Site) (y:ℝ) :
   |grid t u y - center u|= |y - center t|:=by
 by_cases h:t.2= u.2
 · rw [grid_shift h]
   congr 1
   unfold center
   push_cast
   ring
 · rw [grid_flip h,← abs_neg (y - center t)]
   congr 1
   unfold center
   push_cast
   ring
lemma same_straight {t u:Site} {r:ℕ} (e:label r t= label r u) (h:t.2= u.2) :
   Straight ternary r (2*t.1) (2*u.1):=by
 obtain ⟨hp,he⟩:=word_eq.mp e
 refine ⟨hp,?_⟩
 intro i hi
 cases e':u.2
 · simpa [sign,doubled,h,e'] using he (-i) (by simpa using hi)
 · simpa [sign,doubled,h,e'] using he i hi
lemma same_reversed {t u:Site} {r:ℕ} (e:label r t= label r u) (h:t.2≠u.2) :
   Reversed ternary r (2*t.1) (2*u.1):=by
 obtain ⟨hp,he⟩:=word_eq.mp e
 refine ⟨hp,?_⟩
 intro i hi
 cases e':t.2 <;> cases e'':u.2 <;> simp [e',e''] at h
 · simpa [sign,doubled,e',e'',sub_eq_add_neg] using
     congrArg Bool.not (he (-i) (by simpa using hi))
 · simpa [sign,doubled,e',e''] using he i hi
lemma grid_rule {t u:Site} {r:ℕ} {M y:ℝ} {g:Line}
   (h:L88.Baseline.RuleAt ternary g M r) (e:label r t= label r u)
   (hy:|y - center t| ≤ M):grid t u (g y)= g (grid t u y):=by
 obtain ⟨ht,hf⟩:=h (2*t.1) (2*u.1) y (by simpa [center] using hy)
 by_cases he:t.2= u.2
 · rw [grid_shift he,grid_shift he]
   exact (ht (same_straight e he)).symm
 · rw [grid_flip he,grid_flip he]
   exact (hf (same_reversed e he)).symm
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set History Fibers Ports Local
open L88.Localized (chart Site)
open L88.Recurrence
variable {α κ:Type} {d:ℕ} {s:Tuple d} {a:Fin d} {C:κ→ Chart}
 {p:Unit→ Line} {T:Sites} {A E:Pattern α} {w:Word d} {H R:ℝ}
 {N:ℤ} {r₀:ℕ} (P:Pair T N r₀)
lemma local_occurrence {M y:ℝ} (hM:M + 2 < 10 * P.k)
   (t:P.U.T) (hy:|y - center t| ≤ M) (A:Pattern α)
   (hit:Rc.Hit (Pattern.boxes P.U A) y) :
   ∃ j z,chart t (A.c j z)= y:=by
 obtain ⟨⟨u,j⟩,z,rfl⟩:=hit
 change |chart u (A.c j z) - center t| ≤ M at hy
 have h:t= u:=by
   by_contra he
   obtain ⟨l,r⟩:=abs_le.mp hy
   obtain ⟨hl,hr⟩:=in_window u _ (A.inside j z)
   rcases centers_apart P t u he with hh|hh <;> linarith
 subst t
 exact ⟨j,z,rfl⟩
lemma matching_port {M y:ℝ} (hM:M + 2 < 10 * P.k)
   (t u:P.U.T) (hy:|y - center t| ≤ M) (b:Letter d)
   (hit:y∈ portSet (common (Pattern.ports P.U A E)) a b) :
   grid t u y∈ portSet (common (Pattern.ports P.U A E)) a b:=by
 refine ⟨hit.1,?_⟩
 rcases b with ⟨b,_|_⟩
 · obtain ⟨j,z,rfl⟩:=local_occurrence P hM t hy E hit.2
   exact ⟨(u,j),z,(grid_chart t u _).symm⟩
 · obtain ⟨j,z,rfl⟩:=local_occurrence P hM t hy A hit.2
   exact ⟨(u,j),z,(grid_chart t u _).symm⟩
namespace Insertion
variable {P} (G:Insertion s a (common (Pattern.ports P.U A E)) C p)
lemma input_formula (j:P.U.T × α) (z:ℝ) :
   G.base a (chart j.1 (A.c j.2 z))= chart j.1 (E.c j.2 (assigned G.f () z)):=by
 rw [base,marked,Function.update_self]
 exact G.carry.changed _ j z
lemma output_formula (j:P.U.T × α) (z:ℝ) :
   (G.base a)⁻¹ (chart j.1 (E.c j.2 z)) =
     chart j.1 (A.c j.2 ((assigned G.f ())⁻¹ z)):=by
 rw [base,marked,Function.update_self]
 exact (G.carry.changed _).inv j z
lemma local_rule {M y:ℝ} (hM:M + 2 < 10 * P.k)
   (t u:P.U.T) (hy:|y - center t| ≤ M) (b:Letter d)
   (rule:L88.Baseline.RuleAt ternary (signed s b) M r₀) :
   grid t u (signed G.base b y)= signed G.base b (grid t u y):=by
 by_cases hit:y∈ portSet (common (Pattern.ports P.U A E)) a b
 · rcases b with ⟨b,_|_⟩
   · have he:b= a:=hit.1
     subst b
     obtain ⟨j,z,rfl⟩:=local_occurrence P hM t hy E hit.2
     change grid t u ((G.base a)⁻¹ _)= (G.base a)⁻¹ _
     rw [grid_chart t u (E.c j z),G.output_formula (t,j),G.output_formula (u,j)]
     exact grid_chart _ _ _
   · have he:b= a:=hit.1
     subst b
     obtain ⟨j,z,rfl⟩:=local_occurrence P hM t hy A hit.2
     change grid t u (G.base a _)= G.base a _
     rw [grid_chart t u (A.c j z),G.input_formula (t,j),G.input_formula (u,j)]
     exact grid_chart _ _ _
 · have hn:grid t u y ∉ portSet (common (Pattern.ports P.U A E)) a b:=by
     intro h
     have h':=matching_port P hM u t (by rwa [grid_dist]) b h
     rw [grid_cancel] at h'
     exact hit h'
   have ht:signed G.base b y= signed s b y:=replace_fixed G.carry (assigned G.f) b y hit
   have hu:signed G.base b (grid t u y)= signed s b (grid t u y) :=
     replace_fixed G.carry (assigned G.f) b _ hn
   rw [ht,hu]
   exact grid_rule rule (P.matchU _ t.property _ u.property) hy
lemma grid_start (t u:P.U.T) (j:α) :
   G.fibers.Match (grid t u) (G.start (t,j)) (G.start (u,j)):=by
 have hi:=G.cover.comp (grid_maps G.cover t u) (G.hi (t,j))
 have eq:∀ z,grid t u (chart t (A.c j z))= chart u (A.c j z) :=
   fun _ => grid_chart _ _ _
 intro z
 change grid t u (G.box (G.start (t,j)) z)= G.box (G.start (u,j)) z
 rw [G.box_start,G.box_start]
 exact Rc.LiftRel.agree hi (G.hi (u,j)) eq _
lemma grid_inputs (t u:P.U.T) (i:G.I) (hi:i∈ slice G.sites t) :
   ∃ j∈ slice G.sites u,G.fibers.Match (grid t u) i j:=by
 obtain ⟨hi,he⟩:=hi
 obtain ⟨⟨v,j⟩,rfl⟩:=hi
 have hv:v= t:=(G.bySite_start Prod.fst (v,j) _).symm.trans he
 subst v
 have h:G.start (u,j)∈ G.S:=⟨(u,j),rfl⟩
 exact ⟨G.start (u,j),⟨h,G.bySite_start Prod.fst (u,j) h⟩,G.grid_start t u j⟩
variable {G}
namespace Safe
lemma commutes (F:Safe P G w R H) (sep:H + 2*R + 4 + 2 < 10*P.k)
   (rule:∀ b∈ w,L88.Baseline.RuleAt ternary (signed s b) (H + 2*R + 4) r₀)
   (t u:P.U.T) :
   G.fibers.Commutes G.lift w (G.fibers.district w a G.sites t) (grid t u):=by
 intro i hi b v r hw z
 let M:=H + 2*R + 4
 have hb:b∈ w:=by rw [hw]; simp
 have h:=G.cover.comp (grid_maps G.cover t u) (G.letters.signed_map b)
 have k:=G.cover.comp (G.letters.signed_map b) (grid_maps G.cover t u)
 have e:=G.cover.germ h k (Ioo (center t - M) (center t + M)) isOpen_Ioo
   (fun y hy => G.local_rule sep t u (abs_le.mpr
     ⟨by linarith [hy.1],by linarith [hy.2]⟩) b (rule b hb))
 apply e
 change G.cover.π (G.box (G.fibers.walk r i) z)∈ Ioo (center t - M) (center t + M)
 rw [G.collapse]
 have hy:=F.trace t hi b v r hw
 have h₀:=F.outer t
 unfold M
 exact ⟨by linarith [hy.1,h₀.1],by linarith [hy.2,h₀.2]⟩
end Safe
end Insertion
end K88.Generic
end
end

section
section
namespace K88.Generic
open Set History Ports Fibers Local
open L88.Localized (chart Site)
open L88.Recurrence
lemma opposite_abs (t:Site) (z:ℝ) :
   |chart (opposite t) z|= |z - center t|:=by
 cases e:t.2
 · have h:chart (opposite t) z= -(z - center t):=by
     simp [chart,opposite,center,e]
     ring
   rw [h,abs_neg]
 · have h:chart (opposite t) z= z - center t:=by
     simp [chart,opposite,center,e]
     ring
   rw [h]
lemma chart_same {c d:Rc.Chart} (he:c.fn= d.fn):c= d:=by
 cases c
 cases d
 cases he
 rfl
namespace Insertion
variable {α:Type} {d:ℕ} {s:Tuple d} {a:Fin d}
 {p:Unit→ Line} {T U:Sites} {A E:Pattern α} {H R:ℝ}
 {N:ℤ} {r₀:ℕ}
 (G:Insertion s a (common (Pattern.ports U A E)) grids p) (w:Word d)
def positive (t:U.T):Set G.I :=
 {i | i∈ G.fibers.district w a G.sites t∧G.li i= 1}
def piece (t:U.T) (i:G.positive w t):Rc.Chart :=
 (pose (opposite t)).comp (G.box i.val)
lemma piece_eq (t:U.T) (i:G.positive w t) (z:ℝ) :
   chart t (G.piece w t i z)= G.box i.val z:=chart_opposite _ _
lemma piece_sep (t:U.T):Rc.Sepd (G.piece w t) :=
 fun _ _ _ _ h => Subtype.ext (G.sep ((pose (opposite t)).inj h))
lemma positive_countable [Countable α] (t:U.T):Countable (G.positive w t):=by
 have:Countable G.I:=G.countable.to_subtype
 infer_instance
lemma grid_level {t u:Site} {i j:G.I} (hm:G.fibers.Match (grid t u) i j) :
   G.li j= G.li i:=by
 have hy:=congrArg G.cover.π (hm 0)
 change G.cover.π (grid t u (G.box i 0))= G.cover.π (G.box j 0) at hy
 rw [G.cover.proj (grid_maps G.cover t u),G.collapse,G.collapse] at hy
 let D:=system s a grids (common (Pattern.ports U A E))
 let k:Labels (U.T × α) (Fin d ⊕ (Site × Site)):=.inl (.inl (.inr (t,u)))
 have ht:i.val∈ (D k).source:=openChart_source _ _
 have e:=height_fixed (C:=D) (f:=G.f) (i:=()) (x:=G.x) k ht
 change height D G.f () G.x (grid t u i.val)= _ at e
 rw [hy] at e
 exact e
variable {w}
namespace Safe
variable {P:Pair T N r₀}
 {G:Insertion s a (common (Pattern.ports P.U A E)) grids p}
 (F:Safe P G w R H)
include F
lemma piece_bound (t:P.U.T) (i:G.positive w t) (z:ℝ) :
   |G.piece w t i z| ≤ H + R + 4:=by
 change |chart (opposite t) (G.box i.val z)| ≤ _
 rw [opposite_abs]
 have h:=G.cover.bounded (G.box i.val z)
 rw [G.collapse] at h
 obtain ⟨l,r⟩:=abs_le.mp h
 have ht:=F.inside t i.property.1
 obtain ⟨hl,hr⟩:=F.outer t
 exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
lemma piece_subset (sep:H + 2*R + 4 + 2 < 10*P.k)
   (rule:∀ b∈ w,L88.Baseline.RuleAt ternary (signed s b) (H + 2*R + 4) r₀)
   (t u:P.U.T):range (G.piece w t)⊆ range (G.piece w u):=by
 rintro _ ⟨i,rfl⟩
 obtain ⟨j,hj,he⟩:=(F.commutes sep rule t u).transfer G.coherent (G.grid_inputs t u)
   i.val i.property.1
 have hj':j∈ G.positive w u:=⟨hj,(G.grid_level he).trans i.property.2⟩
 refine ⟨⟨j,hj'⟩,?_⟩
 have eq:(G.piece w u ⟨j,hj'⟩).fn= (G.piece w t i).fn:=by
   funext z
   apply (pose u).inj
   change chart u (G.piece w u _ z)= chart u (G.piece w t i z)
   rw [G.piece_eq]
   exact (he z).symm
 exact chart_same eq
lemma piece_range (sep:H + 2*R + 4 + 2 < 10*P.k)
   (rule:∀ b∈ w,L88.Baseline.RuleAt ternary (signed s b) (H + 2*R + 4) r₀)
   (t u:P.U.T):range (G.piece w t)= range (G.piece w u) :=
 Subset.antisymm (F.piece_subset sep rule t u) (F.piece_subset sep rule u t)
end Safe
end Insertion
end K88.Generic
end
end

section
section
namespace K88.Inflation
open Set Filter Topology OMA.R_Kourovka_8_8_kourovka_8_8a_R3
variable {X Y:Type} [LinearOrder X] [LinearOrder Y]
lemma cmp_mono {u:X→ Y} (h:StrictMono u) (x y:X) :
   cmp (u x) (u y)= cmp x y:=by
 rcases lt_trichotomy x y with a|a|a
 · exact ((cmp_eq_lt_iff _ _).mpr (h a)).trans ((cmp_eq_lt_iff _ _).mpr a).symm
 · rw [a]; simp
 · exact ((cmp_eq_gt_iff _ _).mpr (h a)).trans ((cmp_eq_gt_iff _ _).mpr a).symm
abbrev Perm:=Equiv.Perm ℝ
def Signed (f:ℝ→ ℝ):=StrictMono f ∨ StrictAnti f
lemma Signed.cont {f:Perm} (s:Signed f):Continuous f:=by
 rcases s with a|a
 · exact a.monotone.continuous_of_surjective f.surjective
 · have hm:Monotone (fun t => -f t):=fun _ _ k => neg_le_neg (a.antitone k)
   have hu:=hm.continuous_of_surjective (fun x => ⟨f.symm (-x),by simp⟩)
   simpa only [neg_neg] using (show Continuous (fun t => - - f t) from hu.neg)
def shift (n:ℤ):Perm where
 toFun x:=x + n/2
 invFun x:=x - n/2
 left_inv _:=add_sub_cancel_right _ _
 right_inv _:=sub_add_cancel _ _
def flip (n:ℤ):Perm where
 toFun x:=n/2 - x
 invFun x:=n/2 - x
 left_inv x:=sub_sub_cancel _ x
 right_inv x:=sub_sub_cancel _ x
lemma shift_val (n:ℤ) (x:ℝ):shift n x= x + n/2:=rfl
lemma flip_val (n:ℤ) (x:ℝ):flip n x= n/2 - x:=rfl
lemma Signed.inv {a:Perm} (h:Signed a):Signed (a⁻¹:Perm):=by
 rcases h with m | m
 · left; intro x y k
   apply m.lt_iff_lt.mp
   change a (a.symm x) < a (a.symm y)
   simpa using k
 · right; intro x y k
   apply m.lt_iff_gt.mp
   change a (a.symm x) < a (a.symm y)
   simpa using k
def Shade (f:ℝ ≃o ℝ) (x:ℝ) (c:Ordering):Prop :=
 ∀ᶠ y in 𝓝 x,cmp (f y) y= c
structure Admissible (f:ℝ ≃o ℝ) (x:ℝ):Prop where
 fixed:f x= x
 left:∀ y < x,∀ c,∃ t∈ Ioo y x,Shade f t c
 right:∀ y > x,∀ c,∃ t∈ Ioo x y,Shade f t c
lemma cut_of_sides {f:ℝ ≃o ℝ} {x:ℝ}
   (l:∀ y < x,∀ c,∃ t∈ Ioo y x,Shade f t c)
   (r:∀ y > x,∀ c,∃ t∈ Ioo x y,Shade f t c):Admissible f x:=by
 refine ⟨?_,l,r⟩
 rcases lt_trichotomy (f x) x with a|a|a
 · obtain ⟨t,⟨u,v⟩,k⟩:=l (f x) a .eq
   have he:=Filter.Eventually.self_of_nhds (show ∀ᶠ y in 𝓝 t,cmp (f y) y= .eq from k)
   have h:f t= t:=(cmp_eq_eq_iff _ _).mp he
   have e:=f.strictMono v
   rw [h] at e
   exact False.elim (u.asymm e)
 · exact a
 · obtain ⟨t,⟨u,v⟩,k⟩:=r (f x) a .eq
   have he:=Filter.Eventually.self_of_nhds (show ∀ᶠ y in 𝓝 t,cmp (f y) y= .eq from k)
   have h:f t= t:=(cmp_eq_eq_iff _ _).mp he
   have e:=f.strictMono u
   rw [h] at e
   exact False.elim (v.asymm e)
def Guards (L:Cover) (f g:ℝ ≃o ℝ):Prop :=
 ∀ a b:ℝ,(∃ y∈ Ioo a b,f y < y)→ (∃ y∈ Ioo a b,y < f y) →
   ∃ x,L.π x∈ Ioo a b∧Admissible g x

lemma cut_iff {f:Line} {x:ℝ}:x∈ (cuts f).choose↔Admissible f x:=by
 rw [(cuts f).choose_spec]
 exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.fixed,h.left,h.right⟩⟩
def Display (f:Line):=∃ h:OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H2,f∈ h.choose
variable {f g:Line} {a b c d:ℝ}
lemma gap_match (D:Display f) (E:Display g) (h₁:a < b) (k:c < d)
   (ha:Admissible f a) (hb:Admissible f b)
   (hc:Admissible g c) (hd:Admissible g d):Trp.GapMatch f g a b c d:=by
 obtain ⟨h,hf⟩:=D
 obtain ⟨_,hg⟩:=E
 exact h.choose_spec.1 f hf g hg a (cut_iff.mpr ha) b (cut_iff.mpr hb)
   c (cut_iff.mpr hc) d (cut_iff.mpr hd) h₁ k
lemma enrich (h:OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H2) (R:Register) (x:ℝ) :
   ∃ L:Cover,R.Lifted L∧(∃ c:Rc.Chart,StrictMono c.fn∧∀ t,L.π (c t)= x) ∧
     ∀ f∈ R.lines,∃ g:Line,L.maps f g∧Display g∧Guards L f g:=by
 let C:=Rc.Chart.fn '' R.charts
 have ok:∀ c∈ C,(StrictMono c ∨ StrictAnti c)∧Continuous c:=by
   rintro _ ⟨c,_,rfl⟩
   exact ⟨c.sign,c.cont⟩
 obtain ⟨p,M,mem,⟨z,mz,cz,hz⟩,rich⟩:=h.choose_spec.2 C (R.small.image _) ok R.lines R.few x
 obtain ⟨mo,on,pr,co,un,id',ge,sh,fl,inv,up⟩:=((covers C).choose_spec _ _).mp mem
 let L:Cover:=⟨⟨p,mo,on,M,fun {_ _} => pr _ _,fun {_ _ _ _} => co _ _ _ _,
   fun {_ _ _} => un _ _ _⟩,id',fun {_ _ _ _} => ge _ _ _ _,sh,fl,fun {_ _} => inv _ _⟩
 refine ⟨L,⟨?_,?_⟩,⟨⟨z,.inl mz,cz⟩,mz,hz⟩,?_⟩
 · intro c hc
   obtain ⟨d,hd,ct,e⟩:=up c.fn ⟨c,hc,rfl⟩
   exact ⟨⟨d,hd,ct⟩,e⟩
 · intro f hf
   obtain ⟨g,_,m,_⟩:=rich f hf
   exact ⟨g,m⟩
 intro f hf
 obtain ⟨g,hg,m,gu⟩:=rich f hf
 refine ⟨g,m,⟨h,hg⟩,?_⟩
 intro a b l r
 obtain ⟨y,hy,e⟩:=gu a b l r
 exact ⟨y,hy,cut_iff.mp e⟩
end K88.Inflation
end
section
namespace K88.Arena
open History Set Local Ports Generic
open L88.Recurrence L88.Selectors
open scoped Classical
variable {A:Base.Alphabet} {U C:Sites} {α:Type} {L:Cover}
 {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
structure Entrance (B:Stage A) (z:State A B.C B.α) (w:Word A.d) where
 H:ℝ
 hH:0 < H
 witness:L88.Barriers.Witnesses (signed z.m.s) w H
 witnessRef:L88.Barriers.Witnesses (signed z.m.s) [(Base.ref A,true)] H
 M:ℝ
 hM:4 ≤ M
 budget:∀ b∈ w,∀ x,|signed z.m.s b x - x| ≤ M
 R:ℝ
 hR:0 ≤ R
 total:R= w.length * M
 N:ℤ
 large:100 * (H + R + 10) < (N:ℝ)
 r₀:ℕ
 rules:∀ b∈ w,L88.Baseline.RuleAt ternary (signed z.m.s b) (H + 2*R + 4) r₀
 P:Pair B.C N r₀
 disjoint:Disjoint P.U.T P.V.T
 u₀:Line
 v₀:Line
 oldU:restrict P.subU z.value= (fun _ => u₀)
 oldV:restrict P.subV z.value= (fun _ => v₀)
 G:Insertion z.m.s (Base.extra A) (common (Pattern.ports P.U z.a z.b)) grids (fun _ => u₀)
 y:State A B.C B.α
 hy:y∈ B.states
 letters:y.m.s= G.lift
 inputs:G.inputs= Pattern.boxes P.U y.a
 root_mono:StrictMono G.root.fn
 above:State.Above G.cover (alter z P.subU (fun _ => assigned G.f ())
   (Local.Regular.const _)) y
 u:Line
 v:Line
 constU:restrict P.subU y.value= (fun _ => u)
 constV:restrict P.subV y.value= (fun _ => v)
 liftU:G.cover.maps (assigned G.f ()) u
 liftV:G.cover.maps v₀ v
 safe:Insertion.Safe P G w R H
namespace Entrance
lemma witnessed_larger {d:ℕ} {w:Word d} {s:Tuple d} {H R:ℝ}
   (h:L88.Barriers.Witnesses (signed s) w H) (le:H ≤ R) :
   L88.Barriers.Witnesses (signed s) w R:=by
 intro a
 obtain ⟨x,y,hx,hy,hl,hr⟩:=h a
 have sub:Icc a (a + H)⊆ Icc a (a + R):=Icc_subset_Icc_right (by linarith)
 exact ⟨x,y,fun i j e => sub (hx i j e),fun i j e => sub (hy i j e),hl,hr⟩
lemma lift_constant {s t:State A C α} (e:State.Above L s t)
   (sub:U.T⊆ C.T) {v:Line} (hv:restrict sub s.value= (fun _ => v)) :
   ∃ u:Line,restrict sub t.value= (fun _ => u)∧L.maps v u:=by
 have maps (i:U.T):L.maps v (restrict sub t.value i):=by
   have h:L.maps (restrict sub s.value i) (restrict sub t.value i) :=
     e.profile ⟨i,sub i.property⟩
   rw [hv] at h
   exact h
 obtain ⟨p,hp⟩:=U.nonempty
 refine ⟨_,?_,maps ⟨p,hp⟩⟩
 funext j
 exact DFunLike.ext _ _ (congrFun (L.unique (maps j) (maps ⟨p,hp⟩)))
lemma separate {N:ℤ} {r:ℕ} (P:Pair C N r) (hk:0 < (P.k:ℝ)) :
   Disjoint P.U.T P.V.T:=by
 apply disjoint_left.mpr
 intro t hu hv
 rcases controller_gap P hk.le ⟨t,hu⟩ ⟨t,hv⟩ with e|e <;>
   change center t + P.k ≤ center t at e <;> linarith
variable (D:Entrance B z w)
lemma copied (t u:D.P.U.T):range (D.G.piece w t)= range (D.G.piece w u):=by
 apply D.safe.piece_range _ D.rules
 linarith [scale D.P D.large,D.hH,D.hR]
lemma bound (t:D.P.U.T) (i:D.G.positive w t) (x:ℝ) :
   |D.G.piece w t i x| ≤ D.H + D.R + 4:=D.safe.piece_bound t i x
lemma carrier:Carries (Pattern.ports D.P.U D.y.a D.y.b) (D.G.lift (Base.extra A))
   (fun _ => D.u):=by
 rw [← D.letters,← D.constU]
 exact selected _ _
def correspondence:D.G.fibers.Corresponds (Base.extra A) D.G.sites
   (Pattern.ports D.P.U (fragment D.y.a D.G.root)
     (fragment D.y.b ((Rc.Chart.whole D.u).comp D.G.root))) :=
 D.G.correspondence (carries_fragment D.carrier D.G.root)
   (by intro j x; rw [D.inputs]; rfl)
lemma exists_of_witnesses (B:Stage A) (z:State A B.C B.α) (hz:z∈ B.states)
   (w:Word A.d) (hw:∃ H:ℝ,0 < H∧L88.Barriers.Witnesses (signed z.m.s) w H) :
   Nonempty (Entrance B z w):=by
 have:Countable B.α:=B.small
 obtain ⟨h₁,hpos,h₁w⟩:=hw
 have hne:eval z.m.s [(Base.ref A,true)]≠1:=by
   rw [apply_eval]
   change z.m.s (Base.ref A) * 1≠1
   rw [mul_one]
   exact B.marked _ ⟨z,hz,rfl⟩
 obtain ⟨h₂,_,h₂w⟩:=Local.recurring z.m.rules _ hne
 let H:=max h₁ h₂
 have hH:0 < H:=hpos.trans_le (le_max_left _ _)
 have witness:=witnessed_larger h₁w (le_max_left h₁ h₂)
 have witnessRef:=witnessed_larger h₂w (le_max_right h₁ h₂)
 obtain ⟨M,hM,hm⟩:=common_budget z.m.rules w
 let R:=(w.length:ℝ) * M
 have hR:0 ≤ R:=mul_nonneg (Nat.cast_nonneg _) (by linarith)
 obtain ⟨r,hr⟩:=L88.Baseline.word_windows (signed_rule z.m.rules) w (H + 2*R + 4)
 obtain ⟨r',hr'⟩:=z.regular
 let r₀:=max r r'
 have rules:∀ b∈ w,L88.Baseline.RuleAt ternary (signed z.m.s b) (H + 2*R + 4) r₀ :=
   fun b hb => (hr b hb).enlarge (le_max_left _ _)
 obtain ⟨N,hN⟩:=exists_int_gt (100 * (H + R + 10))
 have big:4 ≤ N:=by exact_mod_cast (show 4 ≤ (N:ℝ) by linarith)
 obtain ⟨P⟩:=paired B.C N big r₀
 have disj:=separate P (by linarith [scale P hN])
 obtain ⟨u₀,v₀,oldU,oldV⟩:=Pair_const P z.value
   (fun t u h => hr' t u (word_shrink h (le_max_right r r')))
 let F:=common (Pattern.ports P.U z.a z.b)
 have carry:Carries F (z.m.s (Base.extra A)) (fun _ => u₀):=by
   have hc:=selected z P.subU
   rw [oldU] at hc
   exact carries_common hc
 obtain ⟨f,x,hfx⟩:=good_exists z.m.s (Base.extra A) F grids
 let z':=alter z P.subU (fun _ => assigned f ()) (Local.Regular.const _)
 have hz':z'∈ B.states:=inside B hz P.subU _ (Local.Regular.const _)
 have mark:z'.m.s= Generic.marked z.m.s (Base.extra A) F (fun _ => u₀) f:=by
   dsimp only [z']
   rw [alter_tuple,oldU]
   rfl
 obtain ⟨R₀,lifts⟩:=B.lifts z' hz'
 obtain ⟨L,hL,⟨root,mono,down⟩,_⟩:=Inflation.enrich A.supply R₀ x
 obtain ⟨y,hy,above⟩:=lifts L hL
 have letters:L.Marks (Generic.marked z.m.s (Base.extra A) F (fun _ => u₀) f) y.m.s:=by
   rw [← mark]
   exact above.marks
 have hi:∀ j,L.maps (F.input j) (Pattern.boxes P.U y.a j):=by
   intro j
   have e:=L.comp (pose_map L j.1) (above.input j.2)
   exact e
 let G:Insertion z.m.s (Base.extra A) F grids (fun _ => u₀) :=
   ⟨carry,f,x,hfx,L,y.m.s,letters,Pattern.boxes P.U y.a,hi,root,down⟩
 obtain ⟨u,hu,elu⟩:=lift_constant above P.subU
   (show restrict P.subU z'.value= (fun _ => assigned f ()) from put_selected P.subU z.value (fun _ => assigned f ()))
 obtain ⟨v,hv,elv⟩:=lift_constant above P.subV
   (show restrict P.subV z'.value= (fun _ => v₀) from
     (put_elsewhere P.subU P.subV disj z.value (fun _ => assigned f ())).trans oldV)
 obtain ⟨safe⟩:=Insertion.safe_exists P G hH.le hR hN witness (G.budget hM hm)
 exact ⟨⟨H,hH,witness,witnessRef,M,hM,hm,R,hR,rfl,N,hN,r₀,rules,P,disj,
   u₀,v₀,oldU,oldV,G,y,hy,rfl,rfl,mono,above,u,v,hu,hv,elu,elv,safe⟩⟩
end Entrance
end K88.Arena
end
end

section
section
namespace K88.Generic.Fibers
open Set History
open scoped Classical
variable {I T:Type} {J:T→ Type} {d:ℕ} (L:Fibers I d)
 (w:Word d) (a:Fin d) {S:Set I} (site:S→ T) (H:I→ ℤ)
def Over (t:T):Set I:={i | i∈ L.district w a site t∧H i= 1}
def Target (Y:T→ Rc.Chart) (c:∀ t,J t→ Rc.Chart):Prop :=
 ∀ t,range (fun j => (Y t).comp (c t j)) =
   range (fun i:L.Over w a site H t => L.box i.val)
variable {L w a site H} {Y:T→ Rc.Chart} {c:∀ t,J t→ Rc.Chart}
 {M:T→ Line}
namespace Target
variable (h:L.Target w a site H Y c)
include h
lemma off (hy:Rc.Sepd Y) (ho:∀ t y,¬ Rc.Hit (c t) y→ M t y= y)
   {z:ℝ} (hz:∀ i∈ L.region w a S,H i= 1→ ∀ y,L.box i y≠z) :
   Rc.paste hy M z= z:=by
 by_cases ht:Rc.Hit Y z
 · obtain ⟨t,x,rfl⟩:=ht
   rw [Rc.paste_on,ho]
   rintro ⟨j,y,rfl⟩
   obtain ⟨i,hi⟩:=(h t).le (mem_range_self j)
   have hg:=(L.region_iff w a site i.val).mpr ⟨t,i.property.1⟩
   exact hz i.val hg i.property.2 y (congrArg (fun e:Rc.Chart => e y) hi)
 exact Rc.paste_off hy _ ht
lemma read (hy:Rc.Sepd Y) (hd:L.Distinct w a site)
   (hb:∀ i,H i= 0 ∨ H i= 1) (q:T→ Line)
   (hi:∀ t j x,M t (c t j x)= c t j (q t x))
   (ho:∀ t y,¬ Rc.Hit (c t) y→ M t y= y) :
   Rc.paste hy M= L.write (L.region w a S) (pow H (L.alongSite w a site q)):=by
 ext z
 by_cases hz:z∈ (L.restricted (L.region w a S)).active
 · obtain ⟨i,y,rfl⟩:=mem_iUnion.mp hz
   change Rc.paste hy M (L.box i.val y) =
     L.write (L.region w a S) _ (L.box i.val y)
   rw [write_on L _ _ i,pow]
   obtain ⟨t,ht⟩:=(L.region_iff w a site _).mp i.property
   rw [hd.at_site q ht]
   rcases hb i.val with he|he
   · rw [he,zpow_zero]
     apply h.off hy ho
     intro j _ hj x eq
     have e:=L.sep eq
     rw [e,he] at hj
     contradiction
   · rw [he,zpow_one]
     let k:L.Over w a site H t:=⟨i.val,ht,he⟩
     obtain ⟨j,hj⟩:=(h t).ge (mem_range_self k)
     change (Y t).comp (c t j)= L.box i.val at hj
     rw [← hj,Rc.Chart.comp_apply,Rc.Chart.comp_apply,
       Rc.paste_on,hi]
 · rw [L.write_off _ _ z hz]
   apply h.off hy ho
   intro i hi _ x eq
   exact hz (mem_iUnion.mpr ⟨⟨i,hi⟩,x,eq⟩)
lemma revise (hy:Rc.Sepd Y) (hd:L.Distinct w a site)
   (hb:∀ i,H i= 0 ∨ H i= 1) (q q':T→ Line)
   (hi:∀ t j x,M t (c t j x)= c t j ((q' t * (q t)⁻¹) x))
   (ho:∀ t y,¬ Rc.Hit (c t) y→ M t y= y) :
   Rc.paste hy M= L.write (L.region w a S)
     (ratio H (L.alongSite w a site q) (L.alongSite w a site q')):=by
 rw [h.read hy hd hb (fun t => q' t * (q t)⁻¹) hi ho]
 apply congrArg (L.write (L.region w a S))
 funext i
 obtain ⟨t,ht⟩:=(L.region_iff w a site _).mp i.property
 rcases hb i.val with he|he <;> simp [ratio,pow,he,hd.at_site _ ht]
end Target
end K88.Generic.Fibers
end
end

section
section
namespace K88.Generic.Fibers
open Set History
open scoped Classical
variable {I T:Type} {J:T→ Type} {d:ℕ} {L:Fibers I d}
 {w:Word d} {a:Fin d} {S W:Set I} {site:S→ T} {H:I→ ℤ}
 {Y Y':T→ Rc.Chart} {c c':∀ t,J t→ Rc.Chart} {box:I→ Rc.Chart}
 {E:Rc.LiftRel} {s s':Tuple d} {q q':T→ Line}
lemma Coherent.along_one (h:L.Coherent s):L.Along s w W H (fun _ => 1):=by
 intro i _ b _ _ _ z
 rw [base_signed h,one_zpow]
 rfl
lemma enlarged_protected (hb:∀ i,E.maps (L.box i) (box i)) (w:Word d)
   (a:Fin d) (S:Set I) :
   (L.enlarged box hb).protectedSet w ((L.enlarged box hb).calls a S) =
     L.protectedSet w (L.calls a S):=by
 ext i
 simp only [protectedSet,exposed,mem_ofPred_eq,enlarged_walk]
 rfl
lemma enlarged_region (hb:∀ i,E.maps (L.box i) (box i)) (w:Word d)
   (a:Fin d) (S:Set I):(L.enlarged box hb).region w a S= L.region w a S :=
 enlarged_protected hb w a S
lemma enlarged_district (hb:∀ i,E.maps (L.box i) (box i)) (w:Word d)
   (a:Fin d) (site:S→ T) (t:T) :
   (L.enlarged box hb).district w a site t= L.district w a site t :=
 enlarged_protected hb w a (slice site t)
lemma enlarged_site (hb:∀ i,E.maps (L.box i) (box i)) (w:Word d)
   (a:Fin d) (site:S→ T) (q:T→ Line) :
   (L.enlarged box hb).alongSite w a site q= L.alongSite w a site q:=by
 have hd:=funext (enlarged_district hb w a site)
 funext i
 unfold alongSite
 rw [hd]
lemma Distinct.enlarged (h:L.Distinct w a site) (hb:∀ i,E.maps (L.box i) (box i)) :
   (L.enlarged box hb).Distinct w a site:=by
 intro t u hne
 rw [enlarged_district,enlarged_district]
 exact h hne
lemma Target.enlarged (h:L.Target w a site H Y c)
   (hb:∀ i,E.maps (L.box i) (box i))
   (hy:∀ t,E.maps (Y t) (Y' t)) (hc:∀ t j,E.maps (c t j) (c' t j)) :
   (L.enlarged box hb).Target w a site H Y' c':=by
 intro t
 have hover:(L.enlarged box hb).Over w a site H t= L.Over w a site H t:=by
   unfold Over
   rw [enlarged_district]
 rw [hover]
 apply Rc.LiftRel.same_ranges (L:=E) _ _ (h t)
 · intro j
   have e:=E.comp (hy t) (hc t j)
   exact e
 · intro j
   exact hb j.val
lemma along_site_maps (L:Fibers I d) (w:Word d) (a:Fin d) (site:S→ T)
   (hq:∀ t,E.maps (q t) (q' t)) (hu:E.maps id id) (i:I) :
   E.maps (L.alongSite w a site q i) (L.alongSite w a site q' i):=by
 unfold alongSite
 split
 · exact hq _
 · exact hu
lemma Along.enlarged_site (h:L.Along s w (L.region w a S) H (L.alongSite w a site q))
   (hb:∀ i,E.maps (L.box i) (box i))
   (hs:∀ b,E.maps (s b) (s' b)) (hq:∀ t,E.maps (q t) (q' t)) (hu:E.maps id id)
   (binary:∀ i,H i= 0 ∨ H i= 1) :
   (L.enlarged box hb).Along s' w ((L.enlarged box hb).region w a S) H
     ((L.enlarged box hb).alongSite w a site q'):=by
 rw [enlarged_region,Fibers.enlarged_site]
 exact h.enlarged hb hs (along_site_maps _ _ _ _ hq hu) binary
lemma read_lift {k k':Line}
   (h:(L.restricted (L.region w a S)).Follows k 1 (pow H (L.alongSite w a site q)))
   (hb:∀ i,E.maps (L.box i) (box i)) (hk:E.maps k k')
   (hq:∀ t,E.maps (q t) (q' t)) (hu:E.maps id id)
   (binary:∀ i,H i= 0 ∨ H i= 1) :
   ((L.enlarged box hb).restricted ((L.enlarged box hb).region w a S)).Follows k' 1
     (pow H ((L.enlarged box hb).alongSite w a site q')):=by
 rw [enlarged_region,enlarged_site]
 intro i z
 have e:=maps_height _ _ (hb i.val) (along_site_maps L w a site hq hu i.val)
   (H i.val) (binary i.val)
 exact Rc.LiftRel.agree (E.comp hk (hb i.val)) e (h i) z
end K88.Generic.Fibers
end
end

section
section
namespace K88.Arena.Entrance
open Set History Local Ports Generic Generic.Fibers
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w)
abbrev size:=D.H + D.R + 4
def Covers (Y:Rc.Chart):Prop:=Icc (-D.size) D.size⊆ range Y
variable (t₀:D.P.U.T) (Y:Rc.Chart) (h:D.Covers Y)
include h in
lemma inside_cell (i:D.G.positive w t₀):range (D.G.piece w t₀ i)⊆ range Y:=by
 rintro _ ⟨x,rfl⟩
 exact h (abs_le.mp (D.bound t₀ i x))
def cells (i:D.G.positive w t₀):Rc.Chart :=
 Y.relative (D.G.piece w t₀ i) (D.inside_cell t₀ Y h i)
lemma cells_on (i:D.G.positive w t₀) (x:ℝ) :
   Y (D.cells t₀ Y h i x)= D.G.piece w t₀ i x :=
 Y.relative_on _ _ _
lemma cells_sep:Rc.Sepd (D.cells t₀ Y h):=by
 intro i j x y e
 have he:=congrArg Y e
 rw [D.cells_on,D.cells_on] at he
 exact D.G.piece_sep w t₀ he
def targets (t:D.P.U.T):=(pose t).comp Y
lemma target_cells :
   D.G.fibers.Target w (Base.extra A) D.G.sites D.G.li (D.targets Y)
     (fun _ => D.cells t₀ Y h):=by
 intro t
 ext e
 constructor
 · rintro ⟨i,rfl⟩
   obtain ⟨j,hj⟩:=(D.copied t₀ t).le (mem_range_self i)
   refine ⟨j,chart_same (funext fun x => ?_)⟩
   change D.G.box j.val x= L88.Localized.chart t (Y (D.cells t₀ Y h i x))
   rw [D.cells_on,← hj,D.G.piece_eq]
 · rintro ⟨i,rfl⟩
   let j:D.G.positive w t:=i
   obtain ⟨k,hk⟩:=(D.copied t₀ t).ge (mem_range_self j)
   refine ⟨k,chart_same (funext fun x => ?_)⟩
   change L88.Localized.chart t (Y (D.cells t₀ Y h k x))= D.G.box j.val x
   rw [D.cells_on,hk,D.G.piece_eq]
abbrev afterV (v:D.P.V.T→ Line) (hv:Local.Regular (C:=D.P.V) v) :=
 alter D.y D.P.subV v hv
variable (v:D.P.V.T→ Line) (hv:Local.Regular (C:=D.P.V) v)
lemma afterV_mem:D.afterV v hv∈ B.states:=inside B D.hy _ _ hv
lemma afterV_tuple:(D.afterV v hv).m.s= replace D.G.lift (Base.extra A)
   (Pattern.ports D.P.V D.y.a D.y.b) (restrict D.P.subV D.y.value) v:=by
 rw [afterV,alter_tuple,D.letters]
 rfl
lemma afterV_U:restrict D.P.subU (D.afterV v hv).value= (fun _ => D.u) :=
 (put_elsewhere D.P.subV D.P.subU D.disjoint.symm D.y.value v).trans D.constU
abbrev ports:=Pattern.ports D.P.U (fragment D.y.a D.G.root)
 (fragment D.y.b ((Rc.Chart.whole D.u).comp D.G.root))
lemma afterV_along :
   D.G.fibers.Along (D.afterV v hv).m.s w (D.G.fibers.region w (Base.extra A) D.G.S)
     D.G.li (fun _ => 1):=by
 rw [D.afterV_tuple]
 apply D.G.coherent.along_one.away (D.safe.away D.safe.far)
 rw [← D.letters]
 exact selected _ _
end K88.Arena.Entrance
end
end

section
section
namespace K88.Witness
open Set History
open L88.Barriers (Witnesses Inside Matches)
variable {d:ℕ} {s t:Tuple d} {w:Word d} {H:ℝ} {S T:Set ℝ} {L:Cover}
def Moves (s:Tuple d) (w:Word d) (S:Set ℝ):Prop :=
 ∃ x y,Inside (signed s) w x S∧Inside (signed s) w y S ∧
   eval s w x < x∧y < eval s w y
lemma recurrent (h:Witnesses (signed s) w H) (a:ℝ):Moves s w (Icc a (a + H)):=by
 unfold Moves
 rw [apply_eval]
 exact h a
lemma Moves.mono (h:Moves s w S) (e:S⊆ T):Moves s w T:=by
 obtain ⟨x,y,hx,hy,l,r⟩:=h
 exact ⟨x,y,fun p q hq => e (hx p q hq),fun p q hq => e (hy p q hq),l,r⟩
lemma Moves.change (h:Moves s w S) (e:Matches (signed s) (signed t) w S) :
   Moves t w S:=by
 have pass {x:ℝ} (inside:Inside (signed s) w x S):Inside (signed t) w x S:=by
   intro p q hpq
   rw [← inside.transfer_suffix e p q hpq]
   exact inside p q hpq
 have same {x:ℝ} (inside:Inside (signed s) w x S):eval s w x= eval t w x:=by
   rw [apply_eval,apply_eval]
   exact inside.transfer e
 obtain ⟨x,y,hx,hy,l,r⟩:=h
 exact ⟨x,y,pass hx,pass hy,(same hx).symm.trans_lt l,r.trans_eq (same hy)⟩
lemma Moves.above (h:Moves s w S) (e:L.Marks s t):Moves t w (L.π ⁻¹' S):=by
 have pass {x:ℝ} (inside:Inside (signed s) w (L.π x) S) :
     Inside (signed t) w x (L.π ⁻¹' S):=by
   intro p q hpq
   have k:=L.proj (e.eval_map q) x
   rw [apply_eval,apply_eval] at k
   change L.π (Correction.run (signed t) q x)∈ S
   rw [k]
   exact inside p q hpq
 obtain ⟨x,y,hx,hy,l,r⟩:=h
 obtain ⟨a,rfl⟩:=L.onto x
 obtain ⟨b,rfl⟩:=L.onto y
 refine ⟨a,b,pass hx,pass hy,?_,?_⟩
 · exact lt_of_not_ge fun he => l.not_ge ((L.mono he).trans_eq (L.proj (e.eval_map w) a))
 · exact lt_of_not_ge fun he => r.not_ge ((L.proj (e.eval_map w) b).symm.trans_le (L.mono he))
end K88.Witness
end
end

section
section
namespace K88.Witness
open Set History Local Arena Generic Generic.Fibers
open L88.Localized (Site shift)
variable {C U:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r} (M:Trp.Markers P)
lemma offsets (i:ℤ) :
   (M.pos i + P.k= (M.u i).val.1∧M.pos i + 2*P.k= (M.v i).val.1) ∨
   ((M.u i).val.1 + P.k= M.pos i∧(M.v i).val.1 + 2*P.k= M.pos i):=by
 unfold Trp.Markers.pos
 rw [M.at_u,M.at_v]
 unfold shift
 split_ifs <;> omega
lemma source_gap (i:ℤ) (j:P.U.T) :
   M.t i + P.k ≤ center j ∨ center j + P.k ≤ M.t i:=by
 have e:M.pos i + P.k ≤ j.val.1 ∨ j.val.1 + P.k ≤ M.pos i:=by
   have h:=offsets M i
   have hk:=M.positive
   by_cases he:M.u i= j
   · subst j; omega
   have hw:=P.wide _ (M.u i).property _ j.property (fun eq => he (Subtype.ext eq))
   omega
 unfold Trp.Markers.t Generic.center
 exact_mod_cast e
lemma control_gap (i:ℤ) (j:P.V.T) :
   M.t i + P.k ≤ center j ∨ center j + P.k ≤ M.t i:=by
 obtain ⟨m,rfl⟩:=M.v.surjective j
 have e:M.pos i + P.k ≤ (M.v m).val.1 ∨ (M.v m).val.1 + P.k ≤ M.pos i:=by
   have h:=offsets M i
   have hk:=M.positive
   by_cases he:i= m
   · subst m; omega
   have h':=offsets M m
   have hw:=P.wide _ (M.u i).property _ (M.u m).property
     (fun eq => he (M.u.injective (Subtype.ext eq)))
   omega
 unfold Trp.Markers.t Generic.center
 exact_mod_cast e
variable {A:Base.Alphabet} {α:Type} {w:Word A.d} {S:Set ℝ}
 {z:State A C α} {L:Cover} {R:ℝ}
lemma alter_moves {sub:U.T⊆ C.T} {u:U.T→ Line} (hu:Regular (C:=U) u)
   (h:Moves z.m.s w S)
   (sep:∀ j:U.T,Disjoint S (Ioo (center j - 2) (center j + 2))) :
   Moves (alter z sub u hu).m.s w S:=by
 rw [alter_tuple]
 apply h.change
 intro b _ y hy
 symm
 apply replace_fixed (s:=z.m.s) (a:=Base.extra A) (selected z sub) u
 intro hit
 obtain ⟨j,hj⟩:=port_window (U:=U) (a:=Base.extra A) z.a z.b b y hit
 exact disjoint_left.mp (sep j) hy hj
lemma protected_moves (i:ℤ) (far:R + 5 ≤ (P.k:ℝ))
   (band:S⊆ Ioo (M.t i - R) (M.t i + R)) (h:Moves z.m.s w S)
   {u:P.U.T→ Line} {hu:Regular (C:=P.U) u}
   {y:State A C α} (above:L.Marks (alter z P.subU u hu).m.s y.m.s)
   {v:P.V.T→ Line} (hv:Regular (C:=P.V) v) :
   Moves (alter y P.subV v hv).m.s w (L.π ⁻¹' S):=by
 have sep:∀ j:P.U.T,Disjoint S (Ioo (center j - 2) (center j + 2)):=by
   intro j
   apply disjoint_left.mpr
   rintro x hx ⟨l,r⟩
   obtain ⟨a,b⟩:=band hx
   rcases source_gap M i j with e|e <;> linarith
 apply alter_moves hv ((alter_moves (sub:=P.subU) hu h sep).above above)
 intro j
 apply disjoint_left.mpr
 rintro x hx ⟨l,r⟩
 obtain ⟨a,b⟩:=band (show L.π x∈ S from hx)
 obtain ⟨a',b'⟩:=abs_le.mp (L.bounded x)
 rcases control_gap M i j with e|e <;> linarith
end K88.Witness
end
end

section
section
namespace K88.Witness
open Set History Local Arena
open Inflation (Admissible Guards)
def Sides (t:ℤ→ ℝ) (R:ℝ) (g:Line):Prop :=
 ∀ i,(∃ x∈ Ioo (t i - R) (t i),Admissible g x) ∧
   ∃ x∈ Ioo (t i) (t i + R),Admissible g x
variable {L L':Cover} {g:Line}
lemma Moves.cut {d:ℕ} {s:Tuple d} {w:Word d} {a b:ℝ}
   (h:Moves s w (Ioo (a + 1) (b - 1)))
   (e:Guards L' (eval s w) g):∃ x∈ Ioo a b,Admissible g x:=by
 obtain ⟨u,v,hu,hv,l,r⟩:=h
 obtain ⟨x,⟨p,q⟩,hx⟩:=e (a+1) (b-1) ⟨u,hu.start,l⟩ ⟨v,hv.start,r⟩
 obtain ⟨m,n⟩:=abs_le.mp (L'.bounded x)
 exact ⟨x,⟨by linarith,by linarith⟩,hx⟩
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r} (M:Trp.Markers P)
 {A:Base.Alphabet} {α:Type} {w:Word A.d} {H R:ℝ} {z y:State A C α}
 {u:P.U.T→ Line} {hu:Regular (C:=P.U) u} {v:P.V.T→ Line}
lemma near (pos:0 < H) (size:H + 10 ≤ R) (far:R + 5 ≤ (P.k:ℝ))
   (witness:L88.Barriers.Witnesses (signed z.m.s) w H)
   (above:L.Marks (alter z P.subU u hu).m.s y.m.s)
   (hv:Regular (C:=P.V) v)
   (e:Guards L' (eval (alter y P.subV v hv).m.s w) g):Sides M.t R g:=by
 intro i
 have side (a b:ℝ) (lo:M.t i - R ≤ a) (hi:b ≤ M.t i + R)
     (room:H + 10 ≤ b - a):∃ x∈ Ioo a b,Admissible g x:=by
   have band:Icc (a + 4) (a + 4 + H)⊆ Ioo (M.t i - R) (M.t i + R):=by
     rintro x ⟨l,r⟩
     exact ⟨by linarith,by linarith⟩
   have h:=protected_moves M i far band (recurrent witness (a+4)) above hv
   apply Moves.cut _ e
   apply h.mono
   intro x hx
   obtain ⟨l,r⟩:=show L.π x∈ Icc (a+4) (a+4+H) from hx
   obtain ⟨m,n⟩:=abs_le.mp (L.bounded x)
   exact ⟨by linarith,by linarith⟩
 exact ⟨side _ _ le_rfl (by linarith) (by linarith),
   side _ _ (by linarith) le_rfl (by linarith)⟩
end K88.Witness
end
end

section
section
namespace K88.Witness
open Set History Local Arena
open Inflation (Guards)
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w) (M:Trp.Markers D.P) {v:D.P.V.T→ Line}
 {L:Cover} {f g:Line}
def radius:ℝ:=(D.P.k:ℝ) / 2
lemma pos:0 < radius D:=by
 unfold radius
 linarith [Generic.scale D.P D.large,D.hR,D.hH]
lemma wide (i:ℤ):4 * radius D < M.t (i+1) - M.t i:=by
 have a:=pos D
 unfold radius at *
 linarith [M.spacing i]
lemma both (hv:Regular (C:=D.P.V) v)
   (hf:Guards L ((alter D.y D.P.subV v hv).m.s (Base.ref A)) f)
   (hg:Guards L (eval (alter D.y D.P.subV v hv).m.s w) g) :
   Sides M.t (radius D) f∧Sides M.t (radius D) g:=by
 have room:D.H + 10 ≤ radius D:=by
   unfold radius
   linarith [Generic.scale D.P D.large,D.hR,D.hH]
 have far:radius D + 5 ≤ (D.P.k:ℝ):=by
   unfold radius
   linarith [Generic.scale D.P D.large,D.hR,D.hH]
 have h:Guards L (eval (alter D.y D.P.subV v hv).m.s [(Base.ref A,true)]) f:=by
   rw [apply_eval]
   exact hf
 exact ⟨near M D.hH room far D.witnessRef D.above.marks hv h,
   near M D.hH room far D.witness D.above.marks hv hg⟩
end K88.Witness
end
end

section
namespace K88.Arena.Entrance
open Local Windows Rc Rc.Child Set
open Trp (Aligned Markers)
section
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w) (M:Markers D.P) (F:Partition D.P.V (4*M.working))
abbrev exitChart:=(Chart.whole D.u).comp D.G.root
abbrev X:=D.y.port.comp D.G.root
abbrev O:=D.y.port.comp D.exitChart
lemma k_large:2 < (D.P.k:ℝ):=by
 linarith [Generic.scale D.P D.large,D.hH,D.hR]
lemma k_pos:0 < D.P.k:=by
 exact_mod_cast (show 0 < (D.P.k:ℝ) by linarith [D.k_large])
lemma port_bound (x:ℝ):D.y.port x∈ Icc (-2:ℝ) 2:=by
 have hx:D.y.port x∈ D.y.m.π ⁻¹' Ioo 0 1:=by
   rw [← D.y.port_range]; exact mem_range_self x
 obtain ⟨a,b⟩:=abs_le.mp (Windows.bounded D.y.m (D.y.port x))
 constructor <;> linarith [hx.1,hx.2]
lemma port_inside:Inside (zone D.P) D.y.port :=
 ⟨-2,2,Icc_subset_Ioo (neg_lt_neg D.k_large) D.k_large,D.port_bound⟩
lemma input_finite:LocallyFinite fun p => range (position D.P.U D.X p) :=
 position_finite _ 2 (fun x => abs_le.mpr (D.port_bound _))
lemma output_finite:LocallyFinite fun p => range (position D.P.U D.O p) :=
 position_finite _ 2 (fun x => abs_le.mpr (D.port_bound _))
lemma facing {c:Chart} (h:StrictMono c) :
   Aligned D.y.port ((D.y.port.comp c).comp (spare 0)):=by
 rcases D.y.port.sign with a|a
 · exact Or.inl ⟨a,(a.comp h).comp (spare_mono 0)⟩
 exact Or.inr ⟨a,(a.comp_strictMono h).comp_strictMono (spare_mono 0)⟩
lemma envelope :
   ∃ Y:Chart,D.Covers Y∧Inside (zone D.P) Y∧Aligned Y (D.O.comp bandChart):=by
 let a:=Witness.radius D
 have ha:0 < a:=Witness.pos D
 have k:a < (D.P.k:ℝ):=by unfold a Witness.radius; linarith [D.k_large]
 have b:D.size < a:=by
   unfold a Witness.radius size
   linarith [Generic.scale D.P D.large,D.hH,D.hR]
 let c:=Chart.interval (-a) a (neg_lt_self ha)
 have e:range c= Ioo (-a) a:=Chart.interval_range _ _ _
 have h:D.Covers c:=by unfold Covers; rw [e]; exact Icc_subset_Ioo (neg_lt_neg b) b
 have l:∀ x,c x∈ Icc (-a) a:=fun x => Ioo_subset_Icc_self (Chart.interval_mem _ _ _ x)
 have s:Icc (-a) a⊆ zone D.P:=Icc_subset_Ioo (neg_lt_neg k) k
 have m:StrictMono c:=interval_mono _ _ _
 rcases (D.O.comp bandChart).sign with f|f
 · exact ⟨c,h,⟨-a,a,s,l⟩,Or.inl ⟨m,f⟩⟩
 refine ⟨c.flip,?_,⟨-a,a,s,fun x => l (-x)⟩,Or.inr ⟨fun _ _ e => m (neg_lt_neg e),f⟩⟩
 intro x hx
 obtain ⟨y,hy⟩:=h hx
 exact ⟨-y,by simpa using hy⟩
lemma route:∃ Y:Chart,D.Covers Y∧Sepd (position D.P.U Y) ∧
   Nonempty (Dispatch M F D.y D.X D.O Y):=by
 obtain ⟨Y,h,hY,a⟩:=D.envelope
 exact ⟨Y,h,position_sep (zone_sep _ D.k_pos) hY.sub,
   dispatch M F D.y D.hy (D.port_inside.comp _) (D.port_inside.comp _) hY D.port_inside
     (D.facing D.root_mono) (D.facing (D.u.strictMono.comp D.root_mono)) a⟩
end
end K88.Arena.Entrance
end

section
section
namespace K88.Witness
open Set History Local Rc
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r}
 (M:Trp.Markers P) (F:Windows.Partition P.V (4*M.working))
 {κ:Type} {d:ℕ}
def shifts (a:P.U.T→ Record κ (Option (Fin 3))) (j:F.ι) (p:(F.cells j).T) :=
 (a (index M F j p)).f.S
def Held (c:Code F.ι d) (s:Tuple d) (I:P.U.T→ Chart)
   (a:P.U.T→ Record κ (Option (Fin 3))):Prop :=
 ∀ j i,Access.Held (terminal M F I a j i) (shifts M F a j) (eval s (c.input j i))
structure Ready (c:Code F.ι d) (s:Tuple d) (I O:P.U.T→ Chart)
   (a:P.U.T→ Record κ (Option (Fin 3))) (Y:Chart):Prop where
 input:Held M F c s I a
 output:∀ j i,Access.Held (terminal M F O a j i) (shifts M F a j) (eval s (c.output j i))
 transfer:∀ j i p x,eval s (c.transfer j i) (target F Y j p x) =
   terminal M F O a j i p ((a (index M F j p)).f.b x)
 spaced:∀ x,Sepd (layer (a x).f.S (a x).f.b)
lemma index_sep {I:P.U.T→ Chart} (h:Sepd I) (j:F.ι) :
   Sepd (fun p => I (index M F j p)) :=
 fun _ _ _ _ he => index_injective M F j (h he)
lemma index_lf {I:P.U.T→ Chart} (h:LocallyFinite fun i => range (I i)) (j:F.ι) :
   LocallyFinite fun p => range (I (index M F j p)):=by
 intro x
 obtain ⟨V,hV,hf⟩:=h x
 exact ⟨V,hV,hf.preimage (f:=index M F j) (index_injective M F j).injOn⟩
variable {M F} {a:P.U.T→ Record κ (Option (Fin 3))} {I O:P.U.T→ Chart}
 {s:Tuple d} {c:Code F.ι d} {Y:Chart}
lemma held_bare
   (hs:∀ x,(a x).f.S= shift inner)
   (ht:∀ x i,(a x).f.t (some i)= spare (i.val + 1))
   (hi:Sepd I) (hl:LocallyFinite fun i => range (I i))
   {j:F.ι} {i:Fin 3} {U:Line}
   (hu:U= paste (bare_sep M F hi j i) (fun _ => shift inner)) :
   Access.Held (terminal M F I a j i) (shifts M F a j) U:=by
 have et:terminal M F I a j i= bare M F I j i:=by
   funext p
   rw [terminal,ht]
   rfl
 have es:shifts M F a j= fun _ => shift inner:=funext fun _ => hs _
 rw [et,es,hu]
 have lf:LocallyFinite fun p => range (bare M F I j i p) :=
   (index_lf M F hl j).subset (fun p _ ⟨x,e⟩ => ⟨spare (i.val+1) x,e⟩)
 apply Access.guarded _ lf
 intro p x hx
 apply inner.put_off
 rintro ⟨y,rfl⟩
 exact hx (inner_mem y)
lemma Ready.of_bare
   (hs:∀ x,(a x).f.S= shift inner) (hb:∀ x,(a x).f.b= inner.comp small)
   (ht:∀ x i,(a x).f.t (some i)= spare (i.val + 1))
   (hi:Sepd I) (ho:Sepd O)
   (li:LocallyFinite fun i => range (I i)) (lo:LocallyFinite fun i => range (O i))
   (hu:∀ j i,eval s (c.input j i)= paste (bare_sep M F hi j i) (fun _ => shift inner))
   (hv:∀ j i,eval s (c.output j i)= paste (bare_sep M F ho j i) (fun _ => shift inner))
   (hc:∀ j i p x,eval s (c.transfer j i) (target F Y j p x) =
     bare M F O j i p ((inner.comp small) x)) :
   Ready M F c s I O a Y where
 input j i:=held_bare hs ht hi li (hu j i)
 output j i:=held_bare hs ht ho lo (hv j i)
 transfer j i p x:=by rw [terminal,ht,hb]; exact hc j i p x
 spaced x:=by rw [hs,hb]; exact shift_separated inner
end K88.Witness
end
end

section
namespace K88.Arena.Entrance
open Local Windows Rc Rc.Child Set
open Trp (Aligned Markers)
section
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w) (M:Markers D.P) (F:Partition D.P.V (4*M.working))
variable (t₀:D.P.U.T) (Y:Chart) (h:D.Covers Y)
   (hy:Sepd (position D.P.U Y)) (E:Dispatch M F D.y D.X D.O Y)
lemma starts:∀ p x,restrict D.P.subU (D.afterV E.v E.hv).value p (D.G.root x) =
   D.exitChart x:=by
 rw [D.afterV_U]
 exact fun _ _ => rfl
def build:Control (D.afterV E.v E.hv) D.P.subU (D.G.positive w t₀)
   B.access (E.u 0) (E.u 1) (E.u 2) :=
 Control.start (E.u 1) (D.cells_sep t₀ Y h) D.G.root D.exitChart Y
   (D.starts M F Y E) (B.reads _ (D.afterV_mem E.v E.hv))
   E.hi E.ho hy D.input_finite E.input E.strip
include t₀ h hy in
lemma no_correction:eval (D.afterV E.v E.hv).m.s
   (Access.repair B.access (E.u 0) (E.u 1) (E.u 2))= 1 :=
 Control.initial (D.cells_sep t₀ Y h) D.G.root D.exitChart Y
   (D.starts M F Y E) (B.reads _ (D.afterV_mem E.v E.hv))
   E.hi E.ho hy D.input_finite E.input E.output E.strip
lemma transports:(D.build M F t₀ Y h hy E).B.Transports (E.u 3) (E.u 4) :=
 ⟨E.freeIn,E.freeOut⟩
lemma ready:let d:=D.build M F t₀ Y h hy E
   Witness.Ready M F E.code (D.afterV E.v E.hv).m.s d.B.input d.B.output d.a (M.template E.sense) :=
 Witness.Ready.of_bare (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
   E.hi E.ho D.input_finite D.output_finite E.inShift E.outShift E.transfer
lemma countable_calls:Countable (D.G.positive w t₀):=by
 have:=B.small
 exact D.G.positive_countable w t₀
end
end K88.Arena.Entrance
end

section
namespace K88.Rc.Child.Control
open Local Arena Set
section
variable {A:Base.Alphabet} {U C:Sites} {α κ:Type} {z z':State A C α}
   {s:U.T⊆ C.T} {w u v k:Word A.d} {L:Cover}
structure Above (D:Control z s κ w u v k) (D':Control z' s κ w u v k)
   (L:Cover):Prop where
 normal:Normal.Above D.B D'.B L
 data:∀ i,Record.Lift (D.a i) (D'.a i) L.toLiftRel
 target:L.maps D.Y D'.Y
variable {D:Control z s κ w u v k} {D':Control z' s κ w u v k}
lemma Above.position_map (h:D.Above D' L) (p:U.T) :
   L.maps (position U D.Y p) (position U D'.Y p):=by
 have e:=L.comp (pose_map L p) h.target
 exact e
lemma Above.c (h:D.Above D' L) (j:κ):L.maps (D.f.c j) (D'.f.c j):=by
 obtain ⟨p,hp⟩:=U.nonempty
 have e:=(h.data ⟨p,hp⟩).target j
 rw [D.common,D'.common] at e
 exact e
lemma Above.slots (h:D.Above D' L) (j:Term) :
   L.maps (D.f.t j) (D'.f.t j):=by
 obtain ⟨p,hp⟩:=U.nonempty
 have e:=(h.data ⟨p,hp⟩).slots j
 rw [D.common,D'.common] at e
 exact e
lemma frame_ext {f g:Frame κ Term} (e:f.E= g.E) (t:f.t= g.t) (s:f.S= g.S)
   (b:f.b= g.b) (c:f.c= g.c):f= g:=by
 cases f
 cases g
 dsimp only at e t s b c
 cases e
 cases t
 cases s
 cases b
 cases c
 rfl
lemma same_frame {a a' b b':Record κ Term} {M:LiftRel}
   (ha:Record.Lift a a' M) (hb:Record.Lift b b' M) (eq:a.f= b.f) :
   a'.f= b'.f:=by
 apply frame_ext
 · funext i
   have e:=ha.calls i
   rw [eq] at e
   exact LiftRel.chart_eq e (hb.calls i)
 · funext j
   have e:=ha.slots j
   rw [eq] at e
   exact LiftRel.chart_eq e (hb.slots j)
 · have e:=ha.shift
   rw [eq] at e
   exact DFunLike.ext _ _ (congrFun (M.unique e hb.shift))
 · have e:=ha.band
   rw [eq] at e
   exact LiftRel.chart_eq e hb.band
 · funext i
   have e:=ha.target i
   rw [eq] at e
   exact LiftRel.chart_eq e (hb.target i)
variable (D)
def reserve [Countable κ]:Register:=combine D.B.reserve
 ⟨insert D.Y (⋃ i,(D.a i).charts),⋃ i,(D.a i).lines,
   (countable_iUnion fun i => (D.a i).charts_small).insert _,
   countable_iUnion fun i => (D.a i).lines_small⟩
lemma moved {B':Normal z' s (ℕ × κ)} (n:Normal.Above D.B B' L)
   {a':U.T→ Record κ Term} (ha:∀ i,Record.Lift (D.a i) (a' i) L.toLiftRel)
   {Y':Chart} (hy:L.maps D.Y Y') :
   ∃ D':Control z' s κ w u v k,D'.B= B'∧D'.a= a'∧D'.Y= Y'∧D.Above D' L:=by
 obtain ⟨p,hp⟩:=U.nonempty
 let j:U.T:=⟨p,hp⟩
 have common (i:U.T):(a' i).f= (a' j).f :=
   same_frame (ha i) (ha j) ((D.common i).trans (D.common j).symm)
 have reg:Regular (C:=U) (fun i => (a' i).p):=by
   obtain ⟨m,h⟩:=D.regular
   refine ⟨m,?_⟩
   intro i k he
   funext t
   have e:=(ha i).entries t
   rw [show (D.a i).p= (D.a k).p from h i k he] at e
   exact DFunLike.ext _ _ (congrFun (L.unique e ((ha k).entries t)))
 have target (i:U.T):L.maps (position U D.Y i) (position U Y' i):=by
   have e:=L.comp (pose_map L i) hy
   exact e
 have ctl:=D.ctrl.lift n.input n.output target ha (n.old.marks.eval_map w)
   (n.old.marks.eval_map u) (n.old.marks.eval_map k) (L.germ (n.old.marks.eval_map u) L.unit)
 exact ⟨⟨B',Y',(a' j).f,a',common,D.track.enlarge n ha,reg,ctl⟩,rfl,rfl,rfl,⟨n,ha,hy⟩⟩
lemma enlarge [Countable κ] (e:State.Above L z z') (h:D.reserve.Lifted L) :
   ∃ D':Control z' s κ w u v k,D.Above D' L:=by
 obtain ⟨hb,hk⟩:=combined h
 obtain ⟨B',n⟩:=D.B.enlarge e hb
 obtain ⟨Y',hy⟩:=hk.1 D.Y (mem_insert _ _)
 choose a' ha using fun i => (D.a i).raise L.toLiftRel
   (fun c hc => hk.1 c (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hc⟩)))
   (fun f hf => hk.2 f (mem_iUnion.mpr ⟨i,hf⟩))
 obtain ⟨D',_,_,_,h'⟩:=D.moved n ha hy
 exact ⟨D',h'⟩
end
end K88.Rc.Child.Control
end

section
section
namespace K88.Rc.Child
open Set Local Arena Ports History
open Generic.Fibers (replace)
variable {A:Base.Alphabet} {U C:Sites} {α κ δ:Type} {z y:State A C α}
 {s:U.T⊆ C.T} {w u v k:Word A.d}
namespace Normal
variable (B:Normal z s δ)
def occurrences:=Pattern.ports U (Generic.fragment z.a B.D) (Generic.fragment z.b B.F)
lemma occurrence_carries:Carries B.occurrences (z.m.s (Base.extra A)) B.q:=by
 rintro ⟨t,i⟩ x
 refine (selected z s (t,i) (B.D x)).trans ?_
 exact congrArg (Pattern.boxes U z.b (t,i)) (B.acts t x)
lemma tuple_of_program (p q:U.T→ Line) (hr:Local.Regular (C:=U) p)
   (he:∀ t,p t= B.F.put (q t * (B.q t)⁻¹) * restrict s z.value t) :
   (alter z s p hr).m.s= replace z.m.s (Base.extra A) B.occurrences B.q q:=by
 rw [alter_tuple,replace]
 apply congrArg (Function.update z.m.s (Base.extra A))
 ext x
 by_cases hx:Hit (Pattern.boxes U z.a) x
 · obtain ⟨⟨t,i⟩,b,rfl⟩:=hx
   refine ((selected z s).changed p (t,i) b).trans ?_
   change Pattern.boxes U z.b (t,i) (p t b)= _
   rw [he]
   change Pattern.boxes U z.b (t,i) (B.F.put (q t * (B.q t)⁻¹) (restrict s z.value t b))= _
   by_cases ha:b∈ range B.D
   · obtain ⟨r,rfl⟩:=ha
     rw [B.acts,Chart.put_on]
     change Pattern.boxes U z.b (t,i) (B.F (q t ((B.q t).symm (B.q t r))))= _
     rw [OrderIso.symm_apply_apply]
     exact ((B.occurrence_carries.changed q) (t,i) r).symm
   have hn:restrict s z.value t b ∉ range B.F:=by
     rintro ⟨r,er⟩
     apply ha
     refine ⟨(B.q t).symm r,(restrict s z.value t).injective ?_⟩
     rw [B.acts,OrderIso.apply_symm_apply,er]
   have hoff:¬ Hit B.occurrences.input (Pattern.boxes U z.a (t,i) b):=by
     rintro ⟨j,r,e⟩
     change Pattern.boxes U z.a j (B.D r)= _ at e
     have h:=z.a.apart U e
     subst j
     exact ha ⟨r,(Pattern.boxes U z.a _).inj e⟩
   rw [Chart.put_off _ _ hn,B.occurrence_carries.off q hoff]
   exact (selected z s (t,i) b).symm
 rw [(selected z s).off p hx]
 symm
 apply B.occurrence_carries.off
 rintro ⟨j,r,he'⟩
 exact hx ⟨j,B.D r,he'⟩
lemma free_tuple (r:U.T→ Line) (hr:Local.Regular (C:=U) r) :
   (B.binding.next r hr).m.s= replace z.m.s (Base.extra A) B.occurrences B.q (B.newQ r) :=
 B.tuple_of_program (B.binding.program r) _ (B.binding.program_regular hr) (B.program_eq r)
lemma Above.occ_input {L:Cover} {B:Normal z s δ} {B':Normal y s δ}
   (h:B.Above B' L) (j:U.T × α):L.maps (B.occurrences.input j) (B'.occurrences.input j):=by
 have e:=L.comp (L.comp (pose_map L j.1) (h.old.input j.2)) h.entry
 exact e
lemma Above.occ_output {L:Cover} {B:Normal z s δ} {B':Normal y s δ}
   (h:B.Above B' L) (j:U.T × α):L.maps (B.occurrences.output j) (B'.occurrences.output j):=by
 have e:=L.comp (L.comp (pose_map L j.1) (h.old.output j.2)) h.exit
 exact e
end Normal
namespace Control
variable (D:Control z s κ w u v k)
lemma terminal_tuple (p:U.T→ Term→ Line) (hp:Local.Regular (C:=U) p) :
   (D.next p hp).m.s= replace z.m.s (Base.extra A) D.B.occurrences D.B.q
     (fun i => (D.terminal p i).q):=by
 apply D.B.tuple_of_program (D.program p) _ (D.program_regular hp)
 intro i
 rw [D.track.param]
 exact D.program_eq p i
end Control
end K88.Rc.Child
end
end

section
section
namespace K88.Rc.Child.Control
open Arena Local History Set
open Generic (Fibers)
open Generic.Fibers
variable {A:Base.Alphabet} {C U:Sites} {α κ:Type} {z y:State A C α}
 {sub:U.T⊆ C.T} {access u v k w:Word A.d}
structure Trace (D:Control z sub κ access u v k) (w:Word A.d) where
 I:Type
 small:Countable I
 F:Fibers I A.d
 S:Set I
 site:S→ U.T
 H:I→ ℤ
 initial:Tuple A.d
 reference:initial (Base.ref A)= z.m.s (Base.ref A)
 acted:eval z.m.s w= eval z.m.s (Access.repair access u v k) * eval initial w *
   (eval z.m.s (Access.repair access u v k))⁻¹
 correspondence:F.Corresponds (Base.extra A) site D.B.occurrences
 target:F.Target (J:=fun _ => κ) w (Base.extra A) site H (position U D.Y) (fun _ => D.f.c)
 distinct:F.Distinct w (Base.extra A) site
 binary:∀ i,H i= 0 ∨ H i= 1
 cost:∀ b i,mark (Base.extra A) S b i= H (F.act b i) - H i
 original:F.Along initial w (F.region w (Base.extra A) S) H (fun _ => 1)
 current:F.Along z.m.s w (F.region w (Base.extra A) S) H
   (F.alongSite w (Base.extra A) site D.B.q)
 readout:(F.restricted (F.region w (Base.extra A) S)).Follows
   (eval z.m.s (Access.repair access u v k)) 1
   (pow H (F.alongSite w (Base.extra A) site D.B.q))
namespace Trace
variable {D:Control z sub κ access u v k} {D':Control y sub κ access u v k}
 (T:D.Trace w)
abbrev W:=T.F.region w (Base.extra A) T.S
abbrev Q (q:U.T→ Line):=T.F.alongSite w (Base.extra A) T.site q
def reserve:Register where
 charts:=range T.F.box
 lines:=range T.initial
 small:=by have:=T.small; exact countable_range _
 few:=countable_range _
lemma enlarged {L:Cover} (h:D.Above D' L) (hr:T.reserve.Lifted L) :
   ∃ T':D'.Trace w,L.Marks T.initial T'.initial:=by
 choose box hb using fun i => hr.1 (T.F.box i) (mem_range_self i)
 choose init hi using fun i => hr.2 (T.initial i) (mem_range_self i)
 have ei:L.Marks T.initial init:=hi
 have es:=h.normal.old.marks
 have er:init (Base.ref A)= y.m.s (Base.ref A):=by
   have e:=ei (Base.ref A)
   rw [T.reference] at e
   exact DFunLike.ext _ _ (congrFun (L.unique e (es _)))
 have act:eval y.m.s w= eval y.m.s (Access.repair access u v k) * eval init w *
     (eval y.m.s (Access.repair access u v k))⁻¹:=by
   have ek:=es.eval_map (Access.repair access u v k)
   have prod:=L.comp (L.comp ek (ei.eval_map w)) (L.inverse ek)
   exact DFunLike.ext _ _ (LiftRel.agree (es.eval_map w) prod (DFunLike.congr_fun T.acted))
 refine ⟨⟨T.I,T.small,T.F.enlarged box hb,T.S,T.site,T.H,init,er,act,
   T.correspondence.enlarged hb h.normal.occ_input h.normal.occ_output (fun _ => rfl),
   T.target.enlarged hb h.position_map (fun _ => h.c),T.distinct.enlarged hb,T.binary,T.cost,?_,
   T.current.enlarged_site hb es h.normal.stored L.unit T.binary,
   read_lift T.readout hb (es.eval_map _) h.normal.stored L.unit T.binary⟩,ei⟩
 rw [enlarged_region]
 exact T.original.enlarged hb hi (fun _ => L.unit) T.binary
end Trace
end K88.Rc.Child.Control
end
end

section
section
namespace K88.Rc.Child.Control.Trace
open Arena Local History Set Generic.Fibers
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w access u v k:Word A.d}
def start (E:Entrance B z w) (t₀:E.P.U.T) (Y:Chart) (h:E.Covers Y)
   (r:E.P.V.T→ Line) (hr:Local.Regular (C:=E.P.V) r)
   (D:Control (E.afterV r hr) E.P.subU (E.G.positive w t₀) access u v k)
   (hD:D.B.D= E.G.root) (hF:D.B.F= (Chart.whole E.u).comp E.G.root)
   (hY:D.Y= Y) (hc:D.f.c= E.cells t₀ Y h) (hq:D.B.q= fun _ => 1)
   (hk:eval (E.afterV r hr).m.s (Access.repair access u v k)= 1):D.Trace w:=by
 have:Countable B.α:=B.small
 have he:D.B.occurrences= E.ports:=by
   rw [Normal.occurrences,hD,hF]
   rfl
 have hq':E.G.fibers.alongSite w (Base.extra A) E.G.sites D.B.q= (fun _ => 1):=by
   rw [hq]
   funext i
   simp [alongSite]
 refine ⟨E.G.I,E.G.countable.to_subtype,E.G.fibers,E.G.S,E.G.sites,E.G.li,
   (E.afterV r hr).m.s,rfl,?_,?_,?_,E.safe.distinct,E.G.binary,E.G.cost_eq,
   E.afterV_along r hr,?_,?_⟩
 · simp [hk]
 · rw [he]
   exact E.correspondence
 · rw [hc,hY]
   exact E.target_cells t₀ Y h
 · rw [hq']
   exact E.afterV_along r hr
 · rw [hk,hq']
   intro i x
   simp only [pow,one_zpow]
   rfl
end K88.Rc.Child.Control.Trace
end
end

section
section
namespace K88.Witness
open Set History Local Rc
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r}
 {M:Trp.Markers P} {F:Windows.Partition P.V (4*M.working)}
 {κ:Type} {d:ℕ} {a a':P.U.T→ Record κ (Option (Fin 3))}
 {I I' O O':P.U.T→ Chart} {s t:Tuple d} {c:Code F.ι d} {Y Y':Chart} {L:Cover}
lemma terminal_lift (ha:∀ x,Record.Lift (a x) (a' x) L.toLiftRel)
   (hi:∀ x,L.maps (I x) (I' x)) (j:F.ι) (i:Fin 3) (p:(F.cells j).T) :
   L.maps (terminal M F I a j i p) (terminal M F I' a' j i p):=by
 have k:=L.comp (hi (index M F j p)) ((ha (index M F j p)).slots (some i))
 exact k
lemma Held.lift (h:Held M F c s I a)
   (ha:∀ x,Record.Lift (a x) (a' x) L.toLiftRel)
   (hi:∀ x,L.maps (I x) (I' x)) (marks:L.Marks s t):Held M F c t I' a' :=
 fun j i => (h j i).lift (marks.eval_map (c.input j i))
   (terminal_lift (M:=M) (F:=F) ha hi j i) (fun p => (ha (index M F j p)).shift)
   (L.germ (marks.eval_map (c.input j i)) L.unit)
lemma Ready.lift (h:Ready M F c s I O a Y)
   (ha:∀ x,Record.Lift (a x) (a' x) L.toLiftRel)
   (hi:∀ x,L.maps (I x) (I' x)) (ho:∀ x,L.maps (O x) (O' x))
   (marks:L.Marks s t) (hy:L.maps Y Y'):Ready M F c t I' O' a' Y' where
 input:=h.input.lift ha hi marks
 output j i:=(h.output j i).lift (marks.eval_map (c.output j i))
   (terminal_lift (M:=M) (F:=F) ha ho j i) (fun p => (ha (index M F j p)).shift)
   (L.germ (marks.eval_map (c.output j i)) L.unit)
 transfer j i p:=by
   have e₁:=L.comp (marks.eval_map (c.transfer j i)) (L.comp (pose_map L p) hy)
   have e₂:=L.comp (terminal_lift (M:=M) (F:=F) ha ho j i p) (ha (index M F j p)).band
   exact LiftRel.agree e₁ e₂ (h.transfer j i p)
 spaced x:=Access.shift_lift (ha x).shift (ha x).band (h.spaced x)
lemma Held.assign (h:Held M F c s I a) (p:P.U.T→ Option (Fin 3)→ Line)
   (same:c.Same s t):Held M F c t I (fun x => (a x).assign (p x)):=by
 intro j i
 rw [same.input]
 exact h j i
lemma Frozen.same {A:Base.Alphabet} {code:Code F.ι A.d} {w:Word A.d}
   {m:Arena.Model A} {v:Tuple A.d} (h:Frozen (A:=A) M F code w)
   (static:v ∘ Windows.staticIndex A= m.s ∘ Windows.staticIndex A)
   (e:EqOn (eval v w:Line) (eval m.s w:Line) (Trp.band m.π P.V.T Windows.unitBox)) :
   code.Same m.s v:=by
 have sub (j:F.ι):Trp.band m.π (F.cells j).T Windows.unitBox ⊆
     Trp.band m.π P.V.T Windows.unitBox:=by
   rintro x ⟨p,hp,hy⟩
   exact ⟨p,F.sub j hp,hy⟩
 exact ⟨fun j i => h.input j i m v static (e.mono (sub j)),
   fun j i => h.output j i m v static (e.mono (sub j)),
   fun j i => h.transfer j i m v static (e.mono (sub j))⟩
end K88.Witness
end
end

section
namespace K88.Arena.Entrance
open Local Windows Rc Rc.Child Set
open Trp (Aligned Markers)
section
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w) (M:Markers D.P) (F:Partition D.P.V (4*M.working))
variable (t₀:D.P.U.T) (Y:Chart) (h:D.Covers Y)
   (hy:Sepd (position D.P.U Y)) (E:Dispatch M F D.y D.X D.O Y)
def trace:(D.build M F t₀ Y h hy E).Trace w :=
 Control.Trace.start D t₀ Y h E.v E.hv (D.build M F t₀ Y h hy E)
   rfl rfl rfl rfl rfl (D.no_correction M F t₀ Y h hy E)
structure Blank (L:Cover) (y:State A B.C B.α) where
 d:Control y D.P.subU (D.G.positive w t₀) B.access (E.u 0) (E.u 1) (E.u 2)
 t:d.Trace w
 init:t.initial= y.m.s
 ports:d.B.Transports (E.u 3) (E.u 4)
 c:Chart
 chart:L.maps (M.template E.sense) c
 terminals:Witness.Ready M F E.code y.m.s d.B.input d.B.output d.a c
include h hy in
lemma keep_blank :
   ∃ R:Register,∀ L:Cover,R.Lifted L →
     ∀ y:State A B.C B.α,State.Above L (D.afterV E.v E.hv) y →
       Nonempty (D.Blank M F t₀ Y E L y):=by
 have:=D.countable_calls t₀
 let d:=D.build M F t₀ Y h hy E
 let t:=D.trace M F t₀ Y h hy E
 let g:Register:=⟨{M.template E.sense},∅,countable_singleton _,countable_empty⟩
 refine ⟨combine d.reserve (combine t.reserve g),?_⟩
 intro L hL y e
 obtain ⟨a,b⟩:=combined hL
 obtain ⟨b,hc⟩:=combined b
 obtain ⟨c,ec⟩:=hc.1 (M.template E.sense) (mem_singleton _)
 obtain ⟨d',ed⟩:=d.enlarge e a
 obtain ⟨t',et⟩:=t.enlarged ed b
 have eq:t'.initial= y.m.s:=by
   funext i
   exact DFunLike.ext _ _ (congrFun (L.unique (et i) (e.marks i)))
 have hr:=D.ready M F t₀ Y h hy E
 exact ⟨⟨d',t',eq,(D.transports M F t₀ Y h hy E).enlarge ed.normal,c,ec,
   hr.lift ed.data ed.normal.input ed.normal.output e.marks ec⟩⟩
end
end K88.Arena.Entrance
end

section
section
namespace K88.Inflation
open Set Topology Filter Function
open scoped Classical
variable {j p q:Perm} {f g:ℝ ≃o ℝ} {U U' V V':Set ℝ}
def Sends (j:Perm) (U U':Set ℝ):Prop:=∀ x,x∈ U↔j x∈ U'
def Copies (j:Perm) (f:ℝ ≃o ℝ) (U:Set ℝ):Prop:=∀ x∈ U,f (j x)= j (f x)
def Aligned (j p q:Perm):Prop:=∀ x,q x= j (p x)
lemma Sends.symm (h:Sends j U U'):Sends j.symm U' U :=
 fun x => by simpa using (h (j.symm x)).symm
lemma Copies.symm (h:Copies j f U) (k:Sends j U U'):Copies j.symm f U':=by
 intro x hx
 apply j.injective
 rw [← h _ ((k.symm x).mp hx),Equiv.apply_symm_apply,Equiv.apply_symm_apply]
lemma Aligned.symm (h:Aligned j p q):Aligned j.symm q p:=by
 intro x; rw [h,Equiv.symm_apply_apply]
lemma anti_cmp (h:StrictAnti j) (x y:ℝ) :
   cmp (j x) (j y)= (cmp x y).swap:=by
 rcases lt_trichotomy x y with a|a|a
 · rw [(cmp_eq_lt_iff _ _).mpr a,(cmp_eq_gt_iff _ _).mpr (h a)]; rfl
 · rw [a]; simp
 · rw [(cmp_eq_gt_iff _ _).mpr a,(cmp_eq_lt_iff _ _).mpr (h a)]; rfl
lemma Shade.transfer {x:ℝ} (hx:x∈ U) (ho:IsOpen U) (hj:Signed j)
   (hf:Copies j f U) {c d:Ordering} (h:Shade f x c)
   (k:∀ y z,cmp y z= c→ cmp (j y) (j z)= d):Shade f (j x) d:=by
 have ht:Tendsto j.symm (𝓝 (j x)) (𝓝 x):=by
   simpa using (Signed.cont (f:=j.symm) hj.inv).tendsto (j x)
 filter_upwards [ht (ho.mem_nhds hx),ht.eventually h] with y hy he
 have t:=k _ _ he
 rw [← hf _ hy,Equiv.apply_symm_apply] at t
 exact t
lemma Admissible.in_left {x:ℝ} (h:Admissible f x) (ho:IsOpen U) (hx:x∈ U)
   (c:Ordering):∃ t∈ U,t < x∧Shade f t c:=by
 obtain ⟨a,b,⟨ha,hb⟩,k⟩:=mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
 obtain ⟨z,⟨l,r⟩,hz⟩:=h.left _ ha c
 exact ⟨z,k ⟨l,r.trans hb⟩,r,hz⟩
lemma Admissible.in_right {x:ℝ} (h:Admissible f x) (ho:IsOpen U) (hx:x∈ U)
   (c:Ordering):∃ t∈ U,x < t∧Shade f t c:=by
 obtain ⟨a,b,⟨ha,hb⟩,k⟩:=mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
 obtain ⟨z,⟨l,r⟩,hz⟩:=h.right _ hb c
 exact ⟨z,k ⟨ha.trans l,r⟩,l,hz⟩
lemma Admissible.transfer {x:ℝ} (h:Admissible f x) (hx:x∈ U)
   (ho:IsOpen U) (hj:Signed j) (hf:Copies j f U):Admissible f (j x):=by
 apply cut_of_sides
 · intro y hy c
   have o:IsOpen (U ∩ j ⁻¹' Ioi y):=ho.inter (isOpen_Ioi.preimage (Signed.cont (f:=j) hj))
   rcases hj with m|m
   · obtain ⟨z,⟨u,v⟩,l,hz⟩:=h.in_left o ⟨hx,hy⟩ c
     exact ⟨j z,⟨v,m l⟩,hz.transfer u ho (.inl m) hf
       (fun _ _ h => (cmp_mono m _ _).trans h)⟩
   · obtain ⟨z,⟨u,v⟩,l,hz⟩:=h.in_right o ⟨hx,hy⟩ c.swap
     exact ⟨j z,⟨v,m l⟩,hz.transfer u ho (.inr m) hf
       (fun _ _ h => by rw [anti_cmp m,h]; cases c <;> rfl)⟩
 · intro y hy c
   have o:IsOpen (U ∩ j ⁻¹' Iio y):=ho.inter (isOpen_Iio.preimage (Signed.cont (f:=j) hj))
   rcases hj with m|m
   · obtain ⟨z,⟨u,v⟩,l,hz⟩:=h.in_right o ⟨hx,hy⟩ c
     exact ⟨j z,⟨m l,v⟩,hz.transfer u ho (.inl m) hf
       (fun _ _ h => (cmp_mono m _ _).trans h)⟩
   · obtain ⟨z,⟨u,v⟩,l,hz⟩:=h.in_left o ⟨hx,hy⟩ c.swap
     exact ⟨j z,⟨m l,v⟩,hz.transfer u ho (.inr m) hf
       (fun _ _ h => by rw [anti_cmp m,h]; cases c <;> rfl)⟩
def pick {T:Type} (S:Set T) (h:S.Nonempty):=Classical.choose h
lemma picked {T:Type} (S:Set T) (h:S.Nonempty):pick S h∈ S :=
 Classical.choose_spec h
lemma pick_same {T:Type} {S S':Set T} (h:S.Nonempty) (h':S'.Nonempty)
   (e:S= S'):pick S h= pick S' h':=by subst S'; rfl
def HasCut (f:ℝ ≃o ℝ) (U:Set ℝ):=∃ x∈ U,Admissible f x
def feasible (f:ℝ ≃o ℝ) (U:Set ℝ) (p:Perm) :=
 {x:ℝ | p x∈ U∧Admissible f (p x)}
lemma possible (h:HasCut f U) (p:Perm):(feasible f U p).Nonempty:=by
 obtain ⟨x,hx,k⟩:=h
 exact ⟨p.symm x,by simpa only [feasible,mem_setOf_eq,Equiv.apply_symm_apply] using And.intro hx k⟩
def cut (h:HasCut f U) (p:Perm):ℝ:=p (pick _ (possible h p))
lemma cut_spec (h:HasCut f U) (p:Perm):cut h p∈ U∧Admissible f (cut h p) :=
 picked _ (possible h p)
lemma cut_eq (h:HasCut f U) (h':HasCut f U') (a:Aligned j p q)
   (m:Sends j U U') (o:IsOpen U) (o':IsOpen U') (s:Signed j)
   (e:Copies j f U):cut h' q= j (cut h p):=by
 have hs:feasible f U p= feasible f U' q:=by
   ext x
   change p x∈ U∧Admissible f (p x)↔q x∈ U'∧Admissible f (q x)
   rw [a]
   constructor
   · rintro ⟨hx,k⟩
     exact ⟨(m _).mp hx,k.transfer hx o s e⟩
   rintro ⟨hx,k⟩
   have t:=k.transfer hx o' (j:=j.symm) s.inv (e.symm m)
   rw [Equiv.symm_apply_apply] at t
   exact ⟨(m _).mpr hx,t⟩
 unfold cut
 rw [a,pick_same (possible h p) (possible h' q) hs]
end K88.Inflation
end
end

section
section
namespace K88.Inflation
open Set Function
open scoped Classical
variable {j p q:Perm} {f g:ℝ ≃o ℝ} {U U' V V':Set ℝ} {H K:ℝ→ ℝ}
structure Works (f g:ℝ ≃o ℝ) (U V:Set ℝ) (H:ℝ→ ℝ):Prop where
 maps:MapsTo H U V
 onto:∀ y∈ V,∃ x∈ U,H x= y
 strict:StrictMonoOn H U
 conj:∀ x∈ U,f x∈ U∧H (f x)= g (H x)
namespace Works
lemma transfer (h:Works f g U V H) (e:∀ x,K (j x)= j (H x))
   (s:Signed j) (hu:Sends j U U') (hv:Sends j V V')
   (cf:Copies j f U) (cg:Copies j g V):Works f g U' V' K:=by
 constructor
 · intro t ht
   obtain ⟨x,rfl⟩:=j.surjective t
   rw [e]
   exact (hv _).mp (h.maps ((hu _).mpr ht))
 · intro t ht
   obtain ⟨y,rfl⟩:=j.surjective t
   obtain ⟨x,hx,k⟩:=h.onto y ((hv _).mpr ht)
   exact ⟨j x,(hu _).mp hx,by rw [e,k]⟩
 · intro t ht u hu' m
   obtain ⟨x,rfl⟩:=j.surjective t
   obtain ⟨y,rfl⟩:=j.surjective u
   have hx:=(hu _).mpr ht
   have hy:=(hu _).mpr hu'
   rw [e,e]
   rcases s with a | a
   · exact a (h.strict hx hy (a.lt_iff_lt.mp m))
   · exact a (h.strict hy hx (a.lt_iff_gt.mp m))
 · intro t ht
   obtain ⟨x,rfl⟩:=j.surjective t
   have hx:=(hu _).mpr ht
   obtain ⟨m,k⟩:=h.conj x hx
   rw [cf _ hx,e,e,k,cg _ (h.maps hx)]
   exact ⟨(hu _).mp m,rfl⟩
def iso (h:Works f g U V H):U ≃o V :=
 StrictMono.orderIsoOfSurjective (fun x => (⟨H x.val,h.maps x.property⟩:V))
   (fun a b l => h.strict a.property b.property l) (by
     intro y
     obtain ⟨x,hx,k⟩:=h.onto y y.property
     exact ⟨⟨x,hx⟩,Subtype.ext k⟩)
lemma realize {a b c d:ℝ} (m:Trp.GapMatch f g a b c d) :
   ∃ F,Works f g (Icc a b) (Icc c d) F:=by
 obtain ⟨F,hF⟩:=m
 let H:ℝ→ ℝ:=fun x => if h:x∈ Icc a b then (F ⟨x,h⟩).val else x
 have onI (x:ℝ) (hx:x∈ Icc a b):H x= (F ⟨x,hx⟩).val:=dif_pos hx
 refine ⟨H,⟨?_,?_,?_,?_⟩⟩
 · intro x hx
   rw [onI x hx]
   exact (F _).property
 · intro y hy
   obtain ⟨x,k⟩:=F.surjective ⟨y,hy⟩
   exact ⟨x,x.property,(onI _ x.property).trans (congrArg Subtype.val k)⟩
 · intro x hx y hy h
   rw [onI x hx,onI y hy]
   exact F.strictMono (show (⟨x,hx⟩:Icc a b) < ⟨y,hy⟩ from h)
 · intro x hx
   obtain ⟨z,ez,kz⟩:=hF ⟨x,hx⟩
   change f x= z.val at ez
   rw [ez,onI x hx,onI _ z.property]
   exact ⟨z.property,kz.symm⟩
end Works
def framed (p:Perm) (h:ℝ→ ℝ):ℝ→ ℝ:=fun t => p (h (p.symm t))
lemma frame_eq (a:Aligned j p q) (h:ℝ→ ℝ) (x:ℝ) :
   framed q h (j x)= j (framed p h x):=by
 have k:q.symm (j x)= p.symm x:=q.symm_apply_eq.mpr (by rw [a,Equiv.apply_symm_apply])
 unfold framed
 rw [k,a]
def answers (f g:ℝ ≃o ℝ) (U V:Set ℝ) (p:Perm) :=
 {h:ℝ→ ℝ | Works f g U V (framed p h)}
lemma attainable (h:∃ F,Works f g U V F) (p:Perm):(answers f g U V p).Nonempty:=by
 obtain ⟨F,hF⟩:=h
 have e:framed p (framed p.symm F)= F:=by
   funext x
   simp [framed]
 refine ⟨framed p.symm F,?_⟩
 change Works _ _ _ _ (framed p (framed p.symm F))
 rw [e]; exact hF
def best (h:∃ F,Works f g U V F) (p:Perm):ℝ→ ℝ:=framed p (pick _ (attainable h p))
lemma best_works (h:∃ F,Works f g U V F) (p:Perm):Works f g U V (best h p) :=
 picked _ (attainable h p)
lemma best_eq (h:∃ F,Works f g U V F) (h':∃ F,Works f g U' V' F)
   (a:Aligned j p q) (s:Signed j) (hu:Sends j U U') (hv:Sends j V V')
   (cf:Copies j f U) (cg:Copies j g V) (x:ℝ) :
   best h' q (j x)= j (best h p x):=by
 have e:answers f g U V p= answers f g U' V' q:=by
   ext k
   change Works f g U V (framed p k)↔Works f g U' V' (framed q k)
   exact ⟨fun t => t.transfer (frame_eq a k) s hu hv cf cg,
     fun t => t.transfer (frame_eq a.symm k) s.inv hu.symm hv.symm (cf.symm hu) (cg.symm hv)⟩
 unfold best
 rw [pick_same (attainable h p) (attainable h' q) e,frame_eq a]
end K88.Inflation
end
end

section
section
namespace K88.Inflation
open L88.Recurrence Set
open scoped Classical
def tr (k:ℤ):=shift (2*k)
def rf (k:ℤ):=flip (2*k)
def frame (m:ℤ):Perm:=if ternary m then shift m else flip m
lemma tr_val (k:ℤ) (x:ℝ):tr k x= x + k:=by rw [tr,shift_val]; push_cast; ring
lemma rf_val (k:ℤ) (x:ℝ):rf k x= k - x:=by rw [rf,flip_val]; push_cast; ring
lemma tr_inv (k:ℤ):(tr k).symm= tr (-k):=by
 apply Equiv.ext
 intro x
 apply (tr k).injective
 rw [Equiv.apply_symm_apply,tr_val,tr_val]; push_cast; ring
lemma rf_inv (k:ℤ):(rf k).symm= rf k:=by
 apply Equiv.ext
 intro x
 apply (rf k).injective
 rw [Equiv.apply_symm_apply,rf_val,rf_val]; ring
lemma tr_mono (k:ℤ):StrictMono (tr k):=by
 intro a b h; rw [tr_val,tr_val]; linarith
lemma rf_anti (k:ℤ):StrictAnti (rf k):=by
 intro a b h; rw [rf_val,rf_val]; linarith
lemma aligned_tr {m n k:ℤ} (he:n= m + 2*k) (h:ternary m= ternary n) :
   Aligned (tr k) (frame m) (frame n):=by
 intro x
 unfold frame; rw [h,tr_val]
 split <;> simp only [shift_val,flip_val,he] <;> push_cast <;> ring
lemma aligned_rf {m n k:ℤ} (he:n= 2*k - m) (h:ternary m= !ternary n) :
   Aligned (rf k) (frame m) (frame n):=by
 intro x
 unfold frame; rw [h,rf_val]
 cases ternary n <;> simp only [Bool.not_true,Bool.not_false,ite_true,ite_false,
   Bool.false_eq_true,↓reduceIte,shift_val,flip_val,he] <;> push_cast <;> ring
def center (a b:ℝ):=⌊a⌋ + ⌈b⌉
lemma center_tr (k:ℤ) (a b:ℝ) :
   center (tr k a) (tr k b)= center a b + 2*k:=by
 rw [tr_val,tr_val,center,center,Int.floor_add_intCast,Int.ceil_add_intCast]; omega
lemma center_rf (k:ℤ) (a b:ℝ) :
   center (rf k b) (rf k a)= 2*k - center a b:=by
 rw [rf_val,rf_val,center,center,sub_eq_add_neg,sub_eq_add_neg,add_comm (k:ℝ),
   add_comm (k:ℝ),Int.floor_add_intCast,Int.ceil_add_intCast,Int.floor_neg,Int.ceil_neg]
 omega
lemma close_center {a b x M:ℝ} (ha:|a-x| ≤ M) (hb:|b-x| ≤ M) :
   |(center a b:ℝ)/2 - x| ≤ M + 1:=by
 obtain ⟨al,ar⟩:=abs_le.mp ha
 obtain ⟨bl,br⟩:=abs_le.mp hb
 unfold center; push_cast
 exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one a,Int.le_ceil b],
   by linarith [Int.floor_le a,Int.ceil_lt_add_one b]⟩
lemma straight_back {r:ℕ} {a b:ℤ} (h:Straight ternary r a b) :
   Straight ternary r b a:=⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩
lemma reverse_back {r:ℕ} {a b:ℤ} (h:Reversed ternary r a b) :
   Reversed ternary r b a:=by
 refine ⟨h.1.symm,fun i hi => ?_⟩
 have e:=h.2 (-i) (by omega)
 rw [show a + -i= a-i by omega,show b - -i= b+i by omega] at e
 rw [e,Bool.not_not]
lemma straight_near {r s:ℕ} {a b m k:ℤ} (e:Straight ternary r a b)
   (hk:b= a+2*k) (h:(m-a).natAbs + s ≤ r) :
   Straight ternary s m (m+2*k):=by
 refine ⟨by omega,fun i hi => ?_⟩
 have t:=e.2 (m-a+i) (by omega)
 rw [show a+(m-a+i)= m+i by omega,show b+(m-a+i)= m+2*k+i by omega] at t
 exact t
lemma reverse_near {r s:ℕ} {a b m k:ℤ} (e:Reversed ternary r a b)
   (hk:b= 2*k-a) (h:(m-a).natAbs + s ≤ r) :
   Reversed ternary s m (2*k-m):=by
 refine ⟨by omega,fun i hi => ?_⟩
 have t:=e.2 (m-a+i) (by omega)
 rw [show a+(m-a+i)= m+i by omega,show b-(m-a+i)= 2*k-m-i by omega] at t
 exact t
lemma close_grid {a m:ℤ} {N:ℕ} {M:ℝ} (h:|(m:ℝ)/2 - a/2| ≤ M)
   (u:2*M ≤ (N:ℝ)):(m-a).natAbs ≤ N:=by
 obtain ⟨l,k⟩:=abs_le.mp h
 have p:-(N:ℤ) ≤ m-a:=by exact_mod_cast (show -(N:ℝ) ≤ m-a by linarith)
 have q:m-a ≤ (N:ℤ):=by exact_mod_cast (show (m:ℝ)-a ≤ N by linarith)
 omega
end K88.Inflation
end
end

section
section
namespace K88.Inflation
open Set L88.Recurrence L88.Baseline
open L88.Localized (Site chart)
open L88.Selectors (word_eq word_shrink)
open Trp (Markers GuardBand)
open Local (Sites Law label)
variable {C:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair C D r} {M:Markers P}
variable {f g:ℝ ≃o ℝ} {R:ℝ}
def Bands (M:Markers P) (R:ℝ) (f:ℝ ≃o ℝ):Prop :=
 ∀ i,(∃ x∈ Ioo (M.t i - R) (M.t i),Admissible f x) ∧
      (∃ x∈ Ioo (M.t i) (M.t i + R),Admissible f x)
def RegularBand (M:Markers P) (a:ℤ→ ℝ):Prop :=
 ∃ r,∀ i j,label r (M.mark i)= label r (M.mark j)→ ∀ x,
   chart (M.mark i) x∈ Icc (a (2*i)) (a (2*i+1)) ↔
   chart (M.mark j) x∈ Icc (a (2*j)) (a (2*j+1))
lemma label_iff (n:ℕ) (p q:Site) :
   label n p= label n q ↔
     (if p.2= q.2 then Straight ternary n (2*p.1) (2*q.1)
      else Reversed ternary n (2*p.1) (2*q.1)):=by
 rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
 cases a <;> cases b <;> simp only [label,L88.LocalRules.doubled,↓reduceIte,
   Bool.false_eq_true,Bool.true_eq_false]
 · rw [word_eq]
   constructor
   · rintro ⟨e,h⟩
     refine ⟨e,fun i hi => ?_⟩
     have t:=h (-i) (by omega)
     simpa [L88.Selectors.sign] using t
   · rintro ⟨e,h⟩
     refine ⟨e,fun i hi => ?_⟩
     simpa [L88.Selectors.sign,sub_eq_add_neg] using congrArg Bool.not (h (-i) (by omega))
 · exact ⟨fun h => reverse_back (reversed_iff_backWord.mpr h.symm),
     fun h => (reversed_iff_backWord.mp (reverse_back h)).symm⟩
 · exact ⟨fun h => reversed_iff_backWord.mpr h,fun h => reversed_iff_backWord.mp h⟩
 · exact ⟨fun h => straight_iff_frontWord.mpr h,fun h => straight_iff_frontWord.mp h⟩
namespace Bands
variable (h:Bands M R f)
def left (i:ℤ):=cut (f:=f) (U:=Ioo (M.t i-R) (M.t i))
 (h i).1 (frame (2*M.pos i))
def right (i:ℤ):=cut (f:=f) (U:=Ioo (M.t i) (M.t i+R))
 (h i).2 (frame (2*M.pos i))
lemma lo (i:ℤ):h.left i∈ Ioo (M.t i-R) (M.t i)∧Admissible f (h.left i) :=
 cut_spec (h i).1 _
lemma hi (i:ℤ):h.right i∈ Ioo (M.t i) (M.t i+R)∧Admissible f (h.right i) :=
 cut_spec (h i).2 _
def values (n:ℤ):=if n%2= 0 then h.left (n/2) else h.right (n/2)
lemma even (i:ℤ):h.values (2*i)= h.left i:=by
 rw [values,if_pos (show 2*i%2= 0 by omega),show 2*i/2=i by omega]
lemma odd (i:ℤ):h.values (2*i+1)= h.right i:=by
 rw [values,if_neg (show ¬(2*i+1)%2= 0 by omega),show (2*i+1)/2=i by omega]
lemma guard:GuardBand M.t R h.values:=by
 constructor
 · intro i; rw [h.even]; exact (h.lo i).1.1.le
 · intro i; rw [h.odd]; exact (h.hi i).1.2.le
 · intro i; rw [h.even,h.odd]; exact ⟨(h.lo i).1.2,(h.hi i).1.1⟩
lemma live (i:ℤ):Admissible f (h.values i):=by
 unfold values; split
 · exact (h.lo _).2
 exact (h.hi _).2
lemma straight {n:ℕ} (hr:RuleAt ternary f R n) {i j:ℤ}
   (e:Straight ternary n (2*M.pos i) (2*M.pos j)) :
   h.left j= tr (M.pos j - M.pos i) (h.left i) ∧
   h.right j= tr (M.pos j - M.pos i) (h.right i):=by
 let k:=M.pos j - M.pos i
 have kdef:(k:ℝ)= M.t j - M.t i:=by unfold k Markers.t; push_cast; rfl
 have align:=aligned_tr (k:=k) (by unfold k; omega) e.center
 have eq (x:ℝ) (a:M.t i-R ≤ x) (b:x ≤ M.t i+R) :
     f (tr k x)= tr k (f x):=by
   have hx:|x - (↑(2*M.pos i:ℤ):ℝ)/2| ≤ R:=by
     unfold Markers.t at a b
     push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩
   have hh:=(hr _ _ _ hx).1 e
   rw [tr_val,tr_val,kdef]
   push_cast at hh
   simpa only [Markers.t,show ((2:ℝ)*M.pos j-2*M.pos i)/2= M.pos j-M.pos i by ring] using hh
 constructor
 · refine cut_eq (h i).1 (h j).1 align ?_ isOpen_Ioo isOpen_Ioo (.inl (tr_mono _)) ?_
   · intro x; rw [tr_val,kdef]
     simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
   · rintro x ⟨u,v⟩; exact eq x u.le (by linarith)
 · refine cut_eq (h i).2 (h j).2 align ?_ isOpen_Ioo isOpen_Ioo (.inl (tr_mono _)) ?_
   · intro x; rw [tr_val,kdef]
     simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
   · rintro x ⟨u,v⟩; exact eq x (by linarith) v.le
lemma reversed {n:ℕ} (hr:RuleAt ternary f R n) {i j:ℤ}
   (e:Reversed ternary n (2*M.pos i) (2*M.pos j)) :
   h.left j= rf (M.pos j + M.pos i) (h.right i) ∧
   h.right j= rf (M.pos j + M.pos i) (h.left i):=by
 let k:=M.pos j + M.pos i
 have kdef:(k:ℝ)= M.t j + M.t i:=by unfold k Markers.t; push_cast; rfl
 have align:=aligned_rf (k:=k) (by unfold k; omega) e.center
 have eq (x:ℝ) (a:M.t i-R ≤ x) (b:x ≤ M.t i+R) :
     f (rf k x)= rf k (f x):=by
   have hx:|x - (↑(2*M.pos i:ℤ):ℝ)/2| ≤ R:=by
     unfold Markers.t at a b
     push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩
   have hh:=(hr _ _ _ hx).2 e
   rw [rf_val,rf_val,kdef]
   push_cast at hh
   simpa only [Markers.t,show ((2:ℝ)*M.pos j+2*M.pos i)/2= M.pos j+M.pos i by ring] using hh
 constructor
 · refine cut_eq (h i).2 (h j).1 align ?_ isOpen_Ioo isOpen_Ioo (.inr (rf_anti _)) ?_
   · intro x; rw [rf_val,kdef]
     simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
   · rintro x ⟨u,v⟩; exact eq x (by linarith) v.le
 · refine cut_eq (h i).1 (h j).2 align ?_ isOpen_Ioo isOpen_Ioo (.inr (rf_anti _)) ?_
   · intro x; rw [rf_val,kdef]
     simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
   · rintro x ⟨u,v⟩; exact eq x u.le (by linarith)
lemma regular (hf:Law f):RegularBand M h.values:=by
 obtain ⟨n,hn⟩:=hf.windows R
 refine ⟨n,fun i j e x => ?_⟩
 rw [h.even,h.odd,h.even,h.odd]
 have w:=(label_iff _ _ _).mp e
 split at w
 · rename_i u
   obtain ⟨a,b⟩:=h.straight hn (i:=i) (j:=j) w
   rw [a,b,tr_val,tr_val,Int.cast_sub]
   simp only [mem_Icc,Markers.pos,chart,u]
   split <;> constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
 · rename_i u
   obtain ⟨a,b⟩:=h.reversed hn (i:=i) (j:=j) w
   rw [a,b,rf_val,rf_val,Int.cast_add]
   simp only [mem_Icc,Markers.pos,chart]
   cases hi:(M.mark i).2 <;> cases hj:(M.mark j).2 <;>
     simp [hi,hj] at u ⊢ <;>
     constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
end Bands
end K88.Inflation
end
end

section
section
namespace K88.Inflation
open Set L88.Recurrence L88.Baseline
open L88.Localized (Site shift_cancel)
open L88.Selectors (word_shrink)
open Trp (Markers)
open Local (Sites Law label shifted_rule shifted mem_shifted)
variable {C:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair C D r} {M:Markers P}
variable {f g:ℝ ≃o ℝ} {R:ℝ}
def markerRadius (P:Local.Pair C D r):=2 * (-P.k).natAbs + P.U.radius
lemma marker_at {n:ℕ} (hs:markerRadius P ≤ n) (i:ℤ) {p:Site}
   (h:label n (M.mark i)= label n p):∃ j,M.pos j= p.1:=by
 have e:=(shifted_rule P.U.rule (-P.k)) (M.mark i) p (word_shrink h hs)
 have hm:M.mark i∈ shifted P.U.T (-P.k):=(mem_shifted _).mpr (M.u i).property
 have hp:p∈ shifted P.U.T (-P.k):=e.mp hm
 apply (M.covers _).mp
 refine ⟨⟨L88.Localized.shift (-(-P.k)) p,hp⟩,?_⟩
 change (L88.Localized.shift (-P.k) (L88.Localized.shift (-(-P.k)) p)).1= p.1
 rw [shift_cancel]
lemma straight_marker {n:ℕ} (hs:markerRadius P ≤ n) (i:ℤ) {k:ℤ}
   (h:Straight ternary n (2*M.pos i) (2*k)):∃ j,M.pos j= k:=by
 apply marker_at (M:=M) hs i (p:=(k,(M.mark i).2))
 rw [label_iff]
 simpa only [Markers.pos,↓reduceIte] using h
lemma reverse_marker {n:ℕ} (hs:markerRadius P ≤ n) (i:ℤ) {k:ℤ}
   (h:Reversed ternary n (2*M.pos i) (2*k)):∃ j,M.pos j= k:=by
 apply marker_at (M:=M) hs i (p:=(k,!(M.mark i).2))
 rw [label_iff]
 have ne:(M.mark i).2≠!(M.mark i).2:=by cases (M.mark i).2 <;> decide
 rw [if_neg ne]
 exact h
def Tracks (a b:ℤ→ ℝ) (j:Perm) (x K:ℝ) :=
 ∀ n,|a n - x| ≤ K→ ∃ m,a m= j (a n)∧b m= j (b n)
namespace Bands
variable (a:Bands M R f) (b:Bands M R g)
lemma near (i n:ℤ) (e:n= 2*i ∨ n= 2*i+1) :
   |M.t i - a.values n| ≤ R:=by
 rcases e with rfl|rfl
 · rw [a.even]
   obtain ⟨l,h⟩:=(a.lo i).1
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 · rw [a.odd]
   obtain ⟨l,h⟩:=(a.hi i).1
   exact abs_le.mpr ⟨by linarith,by linarith⟩
variable {n N:ℕ} {K:ℝ} {p q k:ℤ}
lemma close (hN:2*(R+K) ≤ (N:ℝ)) (i m:ℤ) (e:m= 2*i ∨ m= 2*i+1)
   (hx:|a.values m - (p:ℝ)/2| ≤ K):(2*M.pos i-p).natAbs ≤ N:=by
 apply close_grid _ hN
 rw [Int.cast_mul,Int.cast_ofNat,mul_comm (2:ℝ),mul_div_cancel_right₀ _ (by norm_num)]
 exact (abs_sub_le _ _ _).trans (add_le_add (a.near i m e) hx)
lemma track_tr (hf:RuleAt ternary f R n) (hg:RuleAt ternary g R n)
   (hs:markerRadius P ≤ n) (hN:2*(R+K) ≤ (N:ℝ))
   (e:Straight ternary (N+n) p q) (hk:q= p+2*k) :
   Tracks a.values b.values (tr k) (p/2) K:=by
 intro m hm
 obtain ⟨i,hi⟩:∃ i:ℤ,m= 2*i ∨ m= 2*i+1:=⟨m/2,by omega⟩
 have l:=a.close hN _ _ hi hm
 have t:=straight_near e hk (Nat.add_le_add_right l n)
 rw [show 2*M.pos i+2*k= 2*(M.pos i+k) by omega] at t
 obtain ⟨j,hj⟩:=straight_marker hs i t
 have w:Straight ternary n (2*M.pos i) (2*M.pos j):=by rw [hj]; exact t
 have u:=a.straight hf w
 have v:=b.straight hg w
 rw [show M.pos j-M.pos i= k by omega] at u v
 rcases hi with rfl|rfl
 · refine ⟨2*j,?_⟩
   rw [a.even,b.even,a.even,b.even]
   exact ⟨u.1,v.1⟩
 · refine ⟨2*j+1,?_⟩
   rw [a.odd,b.odd,a.odd,b.odd]
   exact ⟨u.2,v.2⟩
lemma track_rf (hf:RuleAt ternary f R n) (hg:RuleAt ternary g R n)
   (hs:markerRadius P ≤ n) (hN:2*(R+K) ≤ (N:ℝ))
   (e:Reversed ternary (N+n) p q) (hk:q= 2*k-p) :
   Tracks a.values b.values (rf k) (p/2) K:=by
 intro m hm
 obtain ⟨i,hi⟩:∃ i:ℤ,m= 2*i ∨ m= 2*i+1:=⟨m/2,by omega⟩
 have l:=a.close hN _ _ hi hm
 have t:=reverse_near e hk (Nat.add_le_add_right l n)
 rw [show 2*k-2*M.pos i= 2*(k-M.pos i) by omega] at t
 obtain ⟨j,hj⟩:=reverse_marker hs i t
 have w:Reversed ternary n (2*M.pos i) (2*M.pos j):=by rw [hj]; exact t
 have u:=a.reversed hf w
 have v:=b.reversed hg w
 rw [show M.pos j+M.pos i= k by omega] at u v
 rcases hi with rfl|rfl
 · refine ⟨2*j+1,?_⟩
   rw [a.odd,b.odd,a.even,b.even]
   exact ⟨u.2,v.2⟩
 · refine ⟨2*j,?_⟩
   rw [a.even,b.even,a.odd,b.odd]
   exact ⟨u.1,v.1⟩
end Bands
end K88.Inflation
end
end

section
section
namespace K88.Inflation
open Set L88.Recurrence
open Trp (Gap Chain Markers GuardBand Pieces)
variable {f g:ℝ ≃o ℝ} {a b:ℤ→ ℝ} {i:ℤ}
structure Joint (f g:ℝ ≃o ℝ) (a b:ℤ→ ℝ):Prop where
 A:Chain a
 B:Chain b
 gaps:∀ i:ℤ,∃ F,Works f g (Gap a i) (Gap b i) F
namespace Joint
variable (H:Joint f g a b)
def anchor (a:ℤ→ ℝ) (i:ℤ):=frame (center (a i) (a (i+1)))
def pieces:Pieces a b where
 source:=H.A
 dest:=H.B
 localIso i:=(best_works (H.gaps i) (anchor a i)).iso
def glue:=H.pieces.glue
lemma cuts (i:ℤ):H.glue (a i)= b i:=H.pieces.cuts i
lemma conjugates:H.glue * f * H.glue⁻¹= g:=by
 apply H.pieces.conj
 intro i x
 obtain ⟨y,e⟩:=(best_works (H.gaps i) (anchor a i)).conj x x.property
 exact ⟨⟨f x,y⟩,rfl,e.symm⟩
lemma on_gap {x:ℝ} (hx:x∈ Gap a i) :
   H.glue x= best (H.gaps i) (anchor a i) x :=
 H.pieces.glue_on i ⟨x,hx⟩
lemma transports {m:ℤ} {x:ℝ} (hx:x∈ Gap a i) {j:Perm}
   (align:Aligned j (anchor a i) (anchor a m)) (sj:Signed j)
   (hu:Sends j (Gap a i) (Gap a m)) (hv:Sends j (Gap b i) (Gap b m))
   (hf:Copies j f (Gap a i)) (hg:Copies j g (Gap b i)) :
   H.glue (j x)= j (H.glue x):=by
 rw [H.on_gap ((hu _).mp hx),H.on_gap hx]
 exact best_eq _ _ align sj hu hv hf hg x
end Joint
variable {j:Perm} {u v K:ℝ}
structure Near (a b:ℤ→ ℝ) (j:Perm) (i:ℤ) (u v K:ℝ):Prop where
 forward:Tracks a b j u K
 back:Tracks a b j.symm v K
 near:∀ x∈ Gap a i,|x-u| ≤ K
 isom:∀ x,|j x - v|= |x-u|
namespace Near
variable (h:Near a b j i u v K) (ha:Chain a)
include h ha in
lemma boundary (n:ℤ) (e:n= i ∨ n= i+1) :
   ∃ m,a m= j (a n)∧b m= j (b n):=by
 refine h.forward _ (h.near _ ?_)
 rcases e with rfl|rfl
 · exact ⟨le_rfl,(ha.step _).le⟩
 exact ⟨(ha.step _).le,le_rfl⟩
include h ha in
lemma adjacent {m n:ℤ} (l:a m < a n)
   (inside:∀ x∈ Ioo (a m) (a n),j.symm x∈ Ioo (a i) (a (i+1))) :
   n= m+1:=by
 have mn:=ha.strict.lt_iff_lt.mp l
 by_contra ne
 have bnd:a (m+1)∈ Ioo (a m) (a n):=⟨ha.step _,ha.strict (by omega)⟩
 have hi:=inside _ bnd
 have e:=h.isom (j.symm (a (m+1)))
 rw [Equiv.apply_symm_apply] at e
 obtain ⟨k,hk,_⟩:=h.back (m+1) (e.trans_le (h.near _ ⟨hi.1.le,hi.2.le⟩))
 rw [← hk] at hi
 have:=ha.strict.lt_iff_lt.mp hi.1
 have:=ha.strict.lt_iff_lt.mp hi.2
 omega
include h ha in
lemma increasing (s:StrictMono j) :
   ∃ m,a m= j (a i)∧b m= j (b i) ∧
     a (m+1)= j (a (i+1))∧b (m+1)= j (b (i+1)):=by
 obtain ⟨m,am,bm⟩:=h.boundary ha i (.inl rfl)
 obtain ⟨n,an,bn⟩:=h.boundary ha (i+1) (.inr rfl)
 have l:a m < a n:=by rw [am,an]; exact s (ha.step _)
 have k:=h.adjacent ha l (by
   rintro x ⟨l,r⟩
   rw [am] at l
   rw [an] at r
   exact ⟨s.lt_iff_lt.mp (by rwa [Equiv.apply_symm_apply]),
     s.lt_iff_lt.mp (by rwa [Equiv.apply_symm_apply])⟩)
 subst n
 exact ⟨m,am,bm,an,bn⟩
include h ha in
lemma decreasing (s:StrictAnti j) :
   ∃ m,a m= j (a (i+1))∧b m= j (b (i+1)) ∧
     a (m+1)= j (a i)∧b (m+1)= j (b i):=by
 obtain ⟨n,an,bn⟩:=h.boundary ha i (.inl rfl)
 obtain ⟨m,am,bm⟩:=h.boundary ha (i+1) (.inr rfl)
 have l:a m < a n:=by rw [am,an]; exact s (ha.step _)
 have k:=h.adjacent ha l (by
   rintro x ⟨l,r⟩
   rw [am] at l
   rw [an] at r
   exact ⟨s.lt_iff_gt.mp (by rwa [Equiv.apply_symm_apply]),
     s.lt_iff_gt.mp (by rwa [Equiv.apply_symm_apply])⟩)
 subst n
 exact ⟨m,am,bm,an,bn⟩
end Near
lemma sends_mono (s:StrictMono j) {m:ℤ} (l:a m= j (a i))
   (r:a (m+1)= j (a (i+1))):Sends j (Gap a i) (Gap a m):=by
 intro x
 simp only [Gap,mem_Icc,l,r,s.le_iff_le]
lemma sends_anti (s:StrictAnti j) {m:ℤ} (l:a m= j (a (i+1)))
   (r:a (m+1)= j (a i)):Sends j (Gap a i) (Gap a m):=by
 intro x
 simp only [Gap,mem_Icc,l,r,s.le_iff_ge,and_comm]
namespace Joint
variable (H:Joint f g a b)
lemma tr_copy {x:ℝ} (hx:x∈ Gap a i) {k:ℤ}
   (h:Near a b (tr k) i u v K)
   (hf:Copies (tr k) f (Gap a i)) (hg:Copies (tr k) g (Gap b i))
   (e:ternary (center (a i) (a (i+1)))= ternary (center (a i) (a (i+1))+2*k)) :
   H.glue (tr k x)= tr k (H.glue x):=by
 obtain ⟨m,l,l',r,r'⟩:=h.increasing H.A (tr_mono k)
 refine H.transports hx (m:=m) ?_ (.inl (tr_mono k))
   (sends_mono (tr_mono k) l r) (sends_mono (tr_mono k) l' r') hf hg
 rw [anchor,anchor,l,r,center_tr]
 exact aligned_tr rfl e
lemma rf_copy {x:ℝ} (hx:x∈ Gap a i) {k:ℤ}
   (h:Near a b (rf k) i u v K)
   (hf:Copies (rf k) f (Gap a i)) (hg:Copies (rf k) g (Gap b i))
   (e:ternary (center (a i) (a (i+1)))= !ternary (2*k-center (a i) (a (i+1)))) :
   H.glue (rf k x)= rf k (H.glue x):=by
 obtain ⟨m,l,l',r,r'⟩:=h.decreasing H.A (rf_anti k)
 refine H.transports hx (m:=m) ?_ (.inr (rf_anti k))
   (sends_anti (rf_anti k) l r) (sends_anti (rf_anti k) l' r') hf hg
 rw [anchor,anchor,l,r,center_rf]
 exact aligned_rf rfl e
end Joint
end K88.Inflation
end
end

section
section
namespace K88.Inflation
open Set L88.Recurrence L88.Baseline
open Trp (Markers GuardBand Gap Chain)
open Local (Sites Law)
variable {C:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair C D r} {M:Markers P}
variable {f g:ℝ ≃o ℝ} {R:ℝ}
lemma around {s:ℤ→ ℝ} (h:GuardBand M.t R s) {x:ℝ} {n:ℤ} (hx:x∈ Gap s n) :
   M.t (n/2)-R ≤ x∧x ≤ M.t (n/2+1)+R:=by
 obtain ⟨i,hi⟩:∃ i:ℤ,n= 2*i ∨ n= 2*i+1:=⟨n/2,by omega⟩
 rcases hi with rfl|rfl
 · rw [show 2*i/2= i by omega]
   exact ⟨(h.left _).trans hx.1,hx.2.trans ((h.right _).trans
     (add_le_add_left (M.chain.step i).le _))⟩
 · rw [show (2*i+1)/2= i by omega]
   obtain ⟨l,u⟩:=hx
   rw [show 2*i+1+1=2*(i+1) by omega] at u
   exact ⟨(h.left _).trans (((h.inner _).1.trans (h.inner _).2).le.trans l),
     u.trans (((h.inner _).1.trans (h.inner _).2).le.trans (h.right _))⟩
lemma around₂ {s t:ℤ→ ℝ} (a:GuardBand M.t R s) (b:GuardBand M.t R t)
   {x y z W:ℝ} {n:ℤ} (hx:x∈ Gap s n) (hy:y∈ Gap t n) (h:|x-z| ≤ W) :
   |y-z| ≤ W + M.bound + 2*R:=by
 obtain ⟨l,u⟩:=around a hx
 obtain ⟨l',u'⟩:=around b hy
 obtain ⟨v,w⟩:=abs_le.mp h
 exact abs_le.mpr ⟨by linarith [M.length (n/2)],by linarith [M.length (n/2)]⟩
variable {p q k:ℤ} {n N:ℕ} {K:ℝ}
lemma copy_tr {U:Set ℝ} (h:RuleAt ternary f K n) (e:Straight ternary n p q)
   (hk:q= p+2*k) (u:∀ x∈ U,|x-(p:ℝ)/2| ≤ K):Copies (tr k) f U:=by
 intro x hx
 have h':=(h p q x (u x hx)).1 e
 have d:((q:ℝ)-p)/2= k:=by rw [hk]; push_cast; ring
 rw [d] at h'
 rw [tr_val,tr_val]; exact h'
lemma copy_rf {U:Set ℝ} (h:RuleAt ternary f K n) (e:Reversed ternary n p q)
   (hk:q= 2*k-p) (u:∀ x∈ U,|x-(p:ℝ)/2| ≤ K):Copies (rf k) f U:=by
 intro x hx
 have h':=(h p q x (u x hx)).2 e
 have d:((q:ℝ)+p)/2= k:=by rw [hk]; push_cast; ring
 rw [d] at h'
 rw [rf_val,rf_val]; exact h'
namespace Bands
variable (a:Bands M R f) (b:Bands M R g)
lemma tr_patch (hf:RuleAt ternary f R n) (hg:RuleAt ternary g R n)
   (hs:markerRadius P ≤ n) (hN:2*(R+K) ≤ (N:ℝ))
   (e:Straight ternary (N+n) p q) (hk:q= p+2*k) {i:ℤ}
   (u:∀ x∈ Gap a.values i,|x-(p:ℝ)/2| ≤ K) :
   Near a.values b.values (tr k) i (p/2) (q/2) K:=by
 refine ⟨a.track_tr b hf hg hs hN e hk,?_,u,?_⟩
 · rw [tr_inv]
   exact a.track_tr b hf hg hs hN (straight_back e) (by omega)
 · intro x
   rw [tr_val,hk]; push_cast
   congr 1; ring
lemma rf_patch (hf:RuleAt ternary f R n) (hg:RuleAt ternary g R n)
   (hs:markerRadius P ≤ n) (hN:2*(R+K) ≤ (N:ℝ))
   (e:Reversed ternary (N+n) p q) (hk:q= 2*k-p) {i:ℤ}
   (u:∀ x∈ Gap a.values i,|x-(p:ℝ)/2| ≤ K) :
   Near a.values b.values (rf k) i (p/2) (q/2) K:=by
 refine ⟨a.track_rf b hf hg hs hN e hk,?_,u,?_⟩
 · rw [rf_inv]
   exact a.track_rf b hf hg hs hN (reverse_back e) (by omega)
 · intro x
   rw [rf_val,hk]; push_cast
   rw [show (k:ℝ)-x-(2*k-p)/2= -(x-p/2) by ring,abs_neg]
lemma joint (df:Display f) (dg:Display g) (pos:0 < R)
   (wide:∀ i,4*R < M.t (i+1) - M.t i):Joint f g a.values b.values:=by
 have ha:=a.guard.chain M.chain wide pos
 have hb:=b.guard.chain M.chain wide pos
 exact ⟨ha,hb,fun i => Works.realize (gap_match df dg (ha.step i) (hb.step i)
   (a.live _) (a.live _) (b.live _) (b.live _))⟩
lemma local_glue (H:Joint f g a.values b.values) (hf:Law f) (hg:Law g) (pos:0 < R) :
   Law H.glue:=by
 have hb:0 < (M.bound:ℝ):=by exact_mod_cast M.bound_pos
 refine ⟨⟨M.bound+R,by linarith,a.guard.bound b.guard M.chain M.length H.cuts⟩,?_⟩
 intro W
 let K:=W + M.bound + 2*R
 obtain ⟨n₁,h₁⟩:=hf.windows R
 obtain ⟨n₂,h₂⟩:=hg.windows R
 obtain ⟨n₃,h₃⟩:=hf.windows K
 obtain ⟨n₄,h₄⟩:=hg.windows K
 let n:=n₁+n₂+n₃+n₄+markerRadius P
 obtain ⟨N,hN⟩:=exists_nat_gt (2*(R+K+1))
 have nk:2*(R+K) ≤ (N:ℝ):=by linarith
 have hs:markerRadius P ≤ n:=by unfold n; omega
 have fr:RuleAt ternary f R n:=h₁.enlarge (by unfold n; omega)
 have gr:RuleAt ternary g R n:=h₂.enlarge (by unfold n; omega)
 have fk:RuleAt ternary f K (N+n):=h₃.enlarge (by unfold n; omega)
 have gk:RuleAt ternary g K (N+n):=h₄.enlarge (by unfold n; omega)
 refine ⟨N+n,?_⟩
 intro p q x hx
 obtain ⟨i,hi⟩:=H.A.cover x
 have u (y) (hy:y∈ Gap a.values i):|y-(p:ℝ)/2| ≤ K :=
   around₂ a.guard a.guard hi hy hx
 have v (y) (hy:y∈ Gap b.values i):|y-(p:ℝ)/2| ≤ K :=
   around₂ a.guard b.guard hi hy hx
 have hcenter:(center (a.values i) (a.values (i+1))-p).natAbs ≤ N :=
   close_grid (close_center (u _ ⟨le_rfl,(H.A.step _).le⟩)
     (u _ ⟨(H.A.step _).le,le_rfl⟩)) (by linarith)
 constructor
 · intro e
   let k:=(q-p)/2
   have hk:q= p+2*k:=by unfold k; have:=e.1; omega
   have patch:=a.tr_patch b fr gr hs nk e hk u
   have s:=straight_near e hk (Nat.add_le_add_right hcenter n)
   have out:=H.tr_copy hi patch (copy_tr fk e hk u) (copy_tr gk e hk v) s.center
   rw [tr_val,tr_val] at out
   rw [show ((q:ℝ)-p)/2= k by rw [hk]; push_cast; ring]
   exact out
 · intro e
   let k:=(q+p)/2
   have hk:q= 2*k-p:=by unfold k; have:=e.1; omega
   have patch:=a.rf_patch b fr gr hs nk e hk u
   have s:=reverse_near e hk (Nat.add_le_add_right hcenter n)
   have out:=H.rf_copy hi patch (copy_rf fk e hk u) (copy_rf gk e hk v) s.center
   rw [rf_val,rf_val] at out
   rw [show ((q:ℝ)+p)/2= k by rw [hk]; push_cast; ring]
   exact out
end Bands
lemma match_markers (df:Display f) (dg:Display g) (hf:Law f) (hg:Law g)
   (a:Bands M R f) (b:Bands M R g) (pos:0 < R)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) :
   ∃ (s t:ℤ→ ℝ) (H:ℝ ≃o ℝ),GuardBand M.t R s∧GuardBand M.t R t ∧
     RegularBand M s∧RegularBand M t∧(∀ i,H (s i)= t i) ∧
     H * f * H⁻¹= g∧Law H:=by
 have h:=a.joint b df dg pos wide
 exact ⟨a.values,b.values,h.glue,a.guard,b.guard,a.regular hf,b.regular hg,
   h.cuts,h.conjugates,a.local_glue b h hf hg pos⟩
end K88.Inflation
end
end

section
namespace K88.Trp
open Set Local L88.Recurrence L88.Selectors
open L88.Localized (Site shift chart)
open L88.LocalRules (doubled)
section
def opposite (p:Site):Site:=(p.1,!p.2)
lemma opposite_label {p q:Site} {s:ℕ} (h:label s p= label s q) :
   label s (opposite p)= label s (opposite q):=by
 have hf (p:Site) (k:ℤ) :
     sign ternary (doubled (opposite p)) k= !sign ternary (doubled p) (-k):=by
   rcases p with ⟨n,_|_⟩ <;> simp [opposite,sign,doubled,sub_eq_add_neg]
 refine word_eq.mpr ⟨(word_eq.mp h).1,?_⟩
 intro k hk
 rw [hf,hf,(word_eq.mp h).2 (-k) (by omega)]
def offset (p q:Site):ℤ:=if p.2 then q.1 - p.1 else p.1 - q.1
lemma offset_shift (p:Site) (k:ℤ):offset p (shift k p)= k:=by
 rcases p with ⟨n,_|_⟩ <;> simp [offset,shift]
lemma shift_offset (p q:Site) :
   (shift (offset p q) p).1= q.1:=by
 rcases p with ⟨n,_|_⟩ <;> simp [offset,shift]
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P)
lemma marker_mem (p:Site) :
   p∈ shifted P.U.T (-P.k)↔∃ i,M.mark i= p:=by
 constructor
 · intro h
   obtain ⟨i,hi⟩:=M.u.surjective ⟨shift (-(-P.k)) p,h⟩
   exact ⟨i,by rw [M.at_u,hi]; exact L88.Localized.shift_cancel p (-P.k)⟩
 rintro ⟨i,rfl⟩
 exact (mem_shifted (-P.k)).mpr (M.u i).property
def look (s:ℕ):ℕ:=2*M.bound.natAbs + (2*(-P.k).natAbs + P.U.radius + s)
lemma seen {i j:ℤ} {s:ℕ} (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j))
   (u:ℤ) (hu:(offset (M.mark i) (M.mark u)).natAbs ≤ M.bound.natAbs) :
   ∃ v,offset (M.mark i) (M.mark u)= offset (M.mark j) (M.mark v) ∧
     (M.dir i= M.dir u↔M.dir j= M.dir v)∧label s (M.mark u)= label s (M.mark v):=by
 let k:=offset (M.mark i) (M.mark u)
 let b:=2*(-P.k).natAbs + P.U.radius
 have h':=shifted_label (k:=k) (s:=b+s) h (by unfold look; dsimp only [b,k]; omega)
 have transfer (p:Site) (e:label (b+s) (M.mark u)= label (b+s) p) :
     ∃ v,M.mark v= p∧label s (M.mark u)= label s (M.mark v):=by
   have inU:=(M.marker_mem (M.mark u)).mpr ⟨u,rfl⟩
   have inP:=(shifted_rule P.U.rule (-P.k) _ _ (word_shrink e (by unfold b; omega))).mp inU
   obtain ⟨v,hv⟩:=(M.marker_mem p).mp inP
   exact ⟨v,hv,by rw [hv]; exact word_shrink e (by omega)⟩
 by_cases eq:M.dir i= M.dir u
 · have hu':shift k (M.mark i)= M.mark u:=Prod.ext (shift_offset _ _) eq
   rw [hu'] at h'
   obtain ⟨v,hv,e⟩:=transfer _ h'
   refine ⟨v,?_,?_,e⟩
   · rw [hv,offset_shift]
   exact iff_of_true eq (congrArg Prod.snd hv).symm
 have ne:(!(M.mark i).2)= (M.mark u).2:=by
   unfold dir at eq
   cases hi:(M.mark i).2 <;> cases hu:(M.mark u).2 <;> simp [hi,hu] at eq ⊢
 have hu':opposite (shift k (M.mark i))= M.mark u:=Prod.ext (shift_offset _ _) ne
 have e':=opposite_label h'
 rw [hu'] at e'
 obtain ⟨v,hv,e⟩:=transfer _ e'
 refine ⟨v,?_,?_,e⟩
 · rw [hv]
   exact (offset_shift _ _).symm
 refine iff_of_false eq ?_
 unfold dir
 rw [hv]
 change (M.mark j).2≠!(M.mark j).2
 cases (M.mark j).2 <;> decide
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P)
def neighbor (slot:Bool) (i:ℤ):ℤ:=if M.dir i= slot then i-1 else i+1
def step (slot:Bool) (i:ℤ):ℤ:=offset (M.mark i) (M.mark (M.neighbor slot i))
lemma step_signed (slot:Bool) (i:ℤ) :
   (if slot then M.step slot i < 0 else 0 < M.step slot i) ∧
     (M.step slot i).natAbs ≤ M.bound.natAbs:=by
 have a:=M.gap (i-1)
 rw [sub_add_cancel] at a
 have b:=M.gap i
 have c:=M.increasing (show i-1 < i by omega)
 have d:=M.increasing (show i < i+1 by omega)
 unfold step offset neighbor dir
 unfold pos at a b c d
 cases slot <;> cases h:(M.mark i).2 <;> simp <;> omega
lemma nearest (slot:Bool) (i u:ℤ)
   (h:if slot then offset (M.mark i) (M.mark u) < 0 else 0 < offset (M.mark i) (M.mark u)) :
   (M.step slot i).natAbs ≤ (offset (M.mark i) (M.mark u)).natAbs:=by
 have left (e:M.pos u < M.pos i):M.pos u ≤ M.pos (i-1) :=
   M.increasing.monotone (by have:=M.increasing.lt_iff_lt.mp e; omega)
 have right (e:M.pos i < M.pos u):M.pos (i+1) ≤ M.pos u :=
   M.increasing.monotone (by have:=M.increasing.lt_iff_lt.mp e; omega)
 have a:=M.increasing (show i-1 < i by omega)
 have b:=M.increasing (show i < i+1 by omega)
 unfold pos at left right a b
 unfold step neighbor dir
 unfold offset at h ⊢
 cases slot <;> cases hd:(M.mark i).2 <;> simp [hd] at h ⊢ <;> omega
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {i j:ℤ} {s:ℕ}
lemma step_le (slot:Bool) (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   (M.step slot j).natAbs ≤ (M.step slot i).natAbs:=by
 obtain ⟨v,hv,_⟩:=M.seen h (M.neighbor slot i) (M.step_signed slot i).2
 have he:M.step slot i= offset (M.mark j) (M.mark v):=hv
 rw [he]
 apply M.nearest
 rw [← he]
 exact (M.step_signed slot i).1
lemma step_eq (slot:Bool) (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   M.step slot i= M.step slot j:=by
 have a:=M.step_le slot h
 have b:=M.step_le slot h.symm
 have c:=(M.step_signed slot i).1
 have d:=(M.step_signed slot j).1
 cases slot <;> simp at c d <;> omega
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {i j:ℤ} {s:ℕ}
lemma adjacent (slot:Bool) (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   (M.dir i= M.dir (M.neighbor slot i)↔M.dir j= M.dir (M.neighbor slot j)) ∧
   label s (M.mark (M.neighbor slot i))= label s (M.mark (M.neighbor slot j)):=by
 obtain ⟨v,hv,z⟩:=M.seen h (M.neighbor slot i) (M.step_signed slot i).2
 have e:offset (M.mark j) (M.mark v)= offset (M.mark j) (M.mark (M.neighbor slot j)) :=
   hv.symm.trans (M.step_eq slot h)
 have eq:v= M.neighbor slot j:=by
   apply M.increasing.injective
   unfold pos
   unfold offset at e
   split at e <;> omega
 exact eq ▸ z
lemma own_iff (slot:Bool) (i:ℤ) :
   Seam.owner M.tag (Seam.atEnd M.dir slot i)= i ↔
     sign ternary (doubled (M.mark i)) (M.step slot i)= slot:=by
 unfold Seam.owner Seam.atEnd tag step neighbor dir offset pos
 cases slot <;> cases h:(M.mark i).2 <;> simp [h,sign,doubled] <;>
   ring_nf
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {i j:ℤ} {s:ℕ}
lemma owns (slot:Bool) (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   Seam.owner M.tag (Seam.atEnd M.dir slot i)= i ↔
   Seam.owner M.tag (Seam.atEnd M.dir slot j)= j:=by
 rw [M.own_iff,M.own_iff,M.step_eq slot h]
 have bound:(M.step slot j).natAbs ≤ M.look s:=by
   have:=(M.step_signed slot j).2
   unfold look
   omega
 rw [(word_eq.mp h).2 _ bound]
lemma shrink (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   label s (M.mark i)= label s (M.mark j) :=
 word_shrink h (by unfold look; omega)
end Markers
end
end K88.Trp
end

section
namespace K88.Trp
open Set Local Windows
open L88.Localized (Site shift chart chart_injective SuppIn)
open L88.Selectors (word_shrink)
open Rc (Chart)
section
def unpose (p:Site):Chart where
 fn:=coord p
 sign:=by
   cases h:p.2
   · right
     intro x y xy
     simp [coord,h,xy]
   · left
     intro x y xy
     simp [coord,h,xy]
 cont:=by
   unfold coord
   cases h:p.2 <;> simp <;> fun_prop
lemma coord_inj (p:Site):Function.Injective (coord p) :=
 (unpose p).inj
lemma profile_inj (p:Site) (f:Line):Function.Injective (profileAt p f) :=
 (coord_inj p).comp (f.injective.comp (chart_injective p))
lemma profile_at (p:Site) (f:Line) (x:ℝ) :
   (unpose p).put f x= profileAt p f x:=by
 have h:=(unpose p).put_on f (chart p x)
 change (unpose p).put f (coord p (chart p x))= profileAt p f x at h
 rwa [out_in] at h
lemma profile_put (p:Site) (f:Line) (x:ℝ) :
   profileAt p ((pose p).put f) x= f x:=by
 change coord p ((pose p).put f (pose p x))= f x
 rw [Chart.put_on]
 exact out_in _ _
lemma choice_eq {U V:Line→ Prop} (u:∃ f,U f) (v:∃ f,V f)
   (h:∀ f,U f↔V f):u.choose= v.choose:=by
 have e:U= V:=funext (fun f => propext (h f))
 subst V
 rfl
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a b:ℤ→ ℝ} {C:Line} {R:ℝ}
lemma local_collar (i:ℤ) (R x:ℝ) :
   chart (M.mark i) x∈ Collar M.t R i↔|x| ≤ 2*R:=by
 unfold Collar t pos chart
 rw [abs_le]
 split <;> constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
def choices (a:ℤ→ ℝ) (C:Line) (R:ℝ) (i:ℤ) (f:Line):Prop :=
 SuppIn {x | |x| ≤ 2*R} f∧∀ x,chart (M.mark i) x∈ Gap a (2*i) →
   f x= profileAt (M.mark i) C x
lemma inhabited_choices (ha:GuardBand M.t R a) (hb:GuardBand M.t R b)
   (hc:∀ i,C (a i)= b i) (pos:0 < R) (i:ℤ):∃ f,M.choices a C R i f:=by
 obtain ⟨J,hJ,h⟩:=ha.interpolation hb pos hc i
 refine ⟨(unpose (M.mark i)).put J,?_,?_⟩
 · intro x hx
   rw [profile_at,profileAt,hJ _ (mt (M.local_collar i R x).mp hx),out_in]
 intro x hx
 rw [profile_at,profileAt,h hx]
 rfl
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a b:ℤ→ ℝ} {C:Line} {R:ℝ}
def SameWalls (G:Guarded M.t a R C) (s:ℕ):Prop :=
 ∀ i j,label s (M.mark i)= label s (M.mark j) →
   profileAt (M.mark i) (G.wall i)= profileAt (M.mark j) (G.wall j)
lemma install (ha:GuardBand M.t R a) (pos:0 < R) (f:ℤ→ Line)
   (hf:∀ i,M.choices a C R i (f i))
   (wide:∀ i,4*R < M.t (i+1) - M.t i) :
   ∃ G:Guarded M.t a R C,∀ i,profileAt (M.mark i) (G.wall i)= f i:=by
 let J i:=(pose (M.mark i)).put (f i)
 have h (i:ℤ) (x:ℝ):J i (chart (M.mark i) x)= chart (M.mark i) (f i x) :=
   (pose _).put_on _ _
 have hs (i:ℤ):SuppIn (Collar M.t R i) (J i):=by
   intro x hx
   obtain ⟨y,rfl⟩:∃ y,chart (M.mark i) y= x:=⟨_,in_out _ _⟩
   rw [h,(hf i).1 y (mt (M.local_collar i _ _).mpr hx)]
 have he (i:ℤ):EqOn (J i) C (Gap a (2*i)):=by
   intro x hx
   obtain ⟨y,rfl⟩:∃ y,chart (M.mark i) y= x:=⟨_,in_out _ _⟩
   rw [h,(hf i).2 y hx,profileAt,in_out]
 obtain ⟨G,hG⟩:=with_walls ha M.chain wide pos J hs he
 refine ⟨G,fun i => ?_⟩
 rw [hG]
 exact funext (profile_put _ _)
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a b:ℤ→ ℝ} {C:Line} {R:ℝ}
lemma coherent_walls (ha:GuardBand M.t R a) (hb:GuardBand M.t R b)
   (hra:Inflation.RegularBand M a) (law:Local.Law C) (hc:∀ i,C (a i)= b i)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R) :
   ∃ G:Guarded M.t a R C,∃ s,M.SameWalls G s:=by
 obtain ⟨r,hr⟩:=hra
 obtain ⟨s,hs⟩:=law.windows (2*R)
 let h:=M.inhabited_choices ha hb hc pos
 let f (i:ℤ):=(h i).choose
 obtain ⟨G,e⟩:=M.install ha pos f (fun i => (h i).choose_spec) wide
 refine ⟨G,max r s,?_⟩
 intro i j he
 rw [e,e]
 refine congrArg (fun F:Line => (F:ℝ→ ℝ)) (choice_eq (h i) (h j) ?_)
 intro F
 unfold choices
 apply and_congr Iff.rfl
 apply forall_congr'
 intro x
 have same:chart (M.mark i) x∈ Gap a (2*i)↔chart (M.mark j) x∈ Gap a (2*j) :=
   hr i j (word_shrink he (le_max_left r s)) x
 rw [← same]
 by_cases hx:chart (M.mark i) x∈ Gap a (2*i)
 · have bound:=(M.local_collar i R x).mp (ha.inside pos i hx)
   have eq:profileAt (M.mark i) C x= profileAt (M.mark j) C x :=
     Windows.copy hs (word_shrink he (le_max_right r s)) x bound
   rw [eq]
 simp [hx]
end Markers
def rebase (p q:Site) (x:ℝ):ℝ:=coord p (chart q x)
lemma rebase_eq (p q:Site) (x:ℝ) :
   rebase p q x= if p.2= q.2 then (offset p q:ℝ) + x else (offset p q:ℝ) - x:=by
 rcases p with ⟨m,_|_⟩ <;> rcases q with ⟨n,_|_⟩ <;>
   simp [rebase,coord,chart,offset] <;> ring
lemma rebase_onto (p q:Site):Function.Surjective (rebase p q):=by
 intro x
 exact ⟨rebase q p x,by simp [rebase]⟩
lemma profile_change {p q u v:Site} {f g:Line} (ho:offset p u= offset q v)
   (hd:p.2= u.2↔q.2= v.2) (hf:profileAt u f= profileAt v g) :
   profileAt p f= profileAt q g:=by
 have e:rebase p u= rebase q v:=by
   ext x
   simp only [rebase_eq,hd,ho]
 have value (p u:Site) (f:Line) (x:ℝ) :
     profileAt p f (rebase p u x)= rebase p u (profileAt u f x):=by
   simp only [rebase,profileAt,in_out]
 ext x
 obtain ⟨y,rfl⟩:=rebase_onto p u x
 rw [value,e,value,hf]
namespace Guarded
variable {t a:ℤ→ ℝ} {R:ℝ} {C:Line}
variable (G:Guarded t a R C) (wide:∀ i,4*R < t (i+1) - t i) (pos:0 < R)
include wide pos
lemma endpoints {i u v:ℤ} (e:(u= i∧v= i+1) ∨ (u= i+1∧v= i))
   {x:ℝ} (hx:x∈ OpenGap t i):G.wall u (G.wall v x)= G.J x:=by
 have ne:u≠v:=by omega
 by_cases hv:x∈ Collar t R v
 · rw [G.walls u _ (Set.disjoint_left.mp (G.apart ne.symm) ((G.walls v).maps hv))]
   exact (paste_on G.apart G.walls v hv).symm
 rw [G.walls v _ hv]
 by_cases hu:x∈ Collar t R u
 · exact (paste_on G.apart G.walls u hu).symm
 rw [G.walls u _ hu]
 symm
 apply paste_off
 rintro ⟨m,hm⟩
 have ml:i ≤ m:=by
   by_contra h
   have k:=G.source.strict.monotone (show m+1 ≤ i by omega)
   linarith [wide m,hm.2,hx.1]
 have mr:m ≤ i+1:=by
   by_contra h
   have k:=G.source.strict.monotone (show i+1+1 ≤ m by omega)
   linarith [wide (i+1),hm.1,hx.2]
 rcases (show m= u ∨ m= v by omega) with rfl|rfl
 · exact hu hm
 exact hv hm
end Guarded
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P)
def first (slot:Bool) (i:ℤ):ℤ:=Seam.atEnd M.dir slot i - 1
lemma pair (slot:Bool) (i:ℤ) :
   (i= M.first slot i∧M.neighbor slot i= M.first slot i + 1) ∨
   (i= M.first slot i + 1∧M.neighbor slot i= M.first slot i):=by
 unfold first Seam.atEnd neighbor
 split <;> omega
lemma in_gap (slot:Bool) (i:ℤ) (x:ℝ) :
   chart (M.mark i) x∈ OpenGap M.t (M.first slot i) ↔
     (if slot then (M.step slot i:ℝ) < x∧x < 0 else 0 < x∧x < (M.step slot i:ℝ)):=by
 unfold OpenGap t pos first Seam.atEnd step neighbor offset chart dir
 cases slot <;> cases h:(M.mark i).2 <;> simp
 all_goals first
   | (intro h; constructor <;> intro k <;> linarith)
   | (constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith)
lemma in_bound {slot:Bool} {i:ℤ} {x:ℝ}
   (hx:chart (M.mark i) x∈ OpenGap M.t (M.first slot i)):|x| ≤ (M.bound:ℝ):=by
 have h:=(M.step_signed slot i).2
 have b:=M.bound_pos
 have hl:-(M.bound:ℝ) ≤ M.step slot i:=by
   exact_mod_cast (show -M.bound ≤ M.step slot i by omega)
 have hr:(M.step slot i:ℝ) ≤ M.bound:=by
   exact_mod_cast (show M.step slot i ≤ M.bound by omega)
 rw [M.in_gap] at hx
 rw [abs_le]
 split at hx <;> constructor <;> linarith [hx.1,hx.2]
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a:ℤ→ ℝ} {R:ℝ} {C:Line} (G:Guarded M.t a R C)
lemma local_identity (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
   (slot:Bool) (i:ℤ) {x:ℝ} (hx:chart (M.mark i) x∈ OpenGap M.t (M.first slot i)) :
   profileAt (M.mark i) (G.wall i)
     (profileAt (M.mark i) (G.wall (M.neighbor slot i))
       (profileAt (M.mark i) (G.core (M.first slot i)) x)) =
   profileAt (M.mark i) C x:=by
 have h:=G.endpoints wide pos (M.pair slot i) ((G.cores (M.first slot i)).maps hx)
 have hc:G.J (G.core (M.first slot i) (chart (M.mark i) x))= C (chart (M.mark i) x):=by
   rw [G.core_formula _ hx,G.J.apply_symm_apply]
 simp only [profileAt,in_out,h,hc]
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a:ℤ→ ℝ} {R:ℝ} {C:Line} (G:Guarded M.t a R C)
variable (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
variable {s:ℕ} (walls:M.SameWalls G s)
variable (law:L88.Baseline.RuleAt L88.Recurrence.ternary C M.bound s)
include wide pos walls law
lemma core_eq (slot:Bool) {i j:ℤ}
   (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   profileAt (M.mark i) (G.core (M.first slot i)) =
   profileAt (M.mark j) (G.core (M.first slot j)):=by
 have e:=M.shrink h
 obtain ⟨hd,hn⟩:=M.adjacent slot h
 have near:=walls i j e
 have far:=profile_change (p:=M.mark i) (q:=M.mark j) (M.step_eq slot h) hd (walls _ _ hn)
 ext x
 have gap:chart (M.mark i) x∈ OpenGap M.t (M.first slot i) ↔
     chart (M.mark j) x∈ OpenGap M.t (M.first slot j):=by
   rw [M.in_gap,M.in_gap,M.step_eq slot h]
 by_cases hx:chart (M.mark i) x∈ OpenGap M.t (M.first slot i)
 · have hl:=M.local_identity G wide pos slot i hx
   rw [near,far] at hl
   apply profile_inj (M.mark j) (G.wall (M.neighbor slot j))
   apply profile_inj (M.mark j) (G.wall j)
   rw [hl,M.local_identity G wide pos slot j (gap.mp hx)]
   exact Windows.copy law e _ (M.in_bound hx)
 unfold profileAt
 rw [G.cores _ _ hx,G.cores _ _ (mt gap.mpr hx),out_in,out_in]
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a:ℤ→ ℝ} {R:ℝ} {C:Line} (G:Guarded M.t a R C)
variable (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
variable {s:ℕ} (walls:M.SameWalls G s)
variable (law:L88.Baseline.RuleAt L88.Recurrence.ternary C M.bound s)
include wide pos walls law
lemma end_eq (slot:Bool) {i j:ℤ}
   (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) :
   profileAt (M.mark i) ((Ends.strip G.interiors M.dir M.tag slot).entry i) =
   profileAt (M.mark j) ((Ends.strip G.interiors M.dir M.tag slot).entry j):=by
 change profileAt _ (Seam.entry G.interiors.entry M.dir M.tag slot i) =
   profileAt _ (Seam.entry G.interiors.entry M.dir M.tag slot j)
 unfold Seam.entry
 by_cases hi:Seam.owner M.tag (Seam.atEnd M.dir slot i)= i
 · rw [if_pos hi,if_pos ((M.owns slot h).mp hi)]
   exact M.core_eq G wide pos walls law slot h
 rw [if_neg hi,if_neg (mt (M.owns slot h).mpr hi)]
 ext x
 simp [profileAt]
lemma outputs_eq {i j:ℤ}
   (h:label (M.look s) (M.mark i)= label (M.look s) (M.mark j)) (k:Fin 3) :
   profileAt (M.mark i) ((G.slots M.dir M.tag k).entry i) =
   profileAt (M.mark j) ((G.slots M.dir M.tag k).entry j):=by
 fin_cases k
 · exact walls i j (M.shrink h)
 · exact M.end_eq G wide pos walls law true h
 · exact M.end_eq G wide pos walls law false h
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a b:ℤ→ ℝ} {R:ℝ} {C:Line}
lemma from_controller (i:ℤ):shift (-2*P.k) (M.v i)= M.mark i:=by
 rw [M.at_v,M.at_u]
 unfold shift
 split_ifs <;> refine Prod.ext ?_ rfl <;> dsimp <;> omega
lemma repeated (G:Guarded M.t a R C)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
   {s:ℕ} (walls:M.SameWalls G s)
   (law:L88.Baseline.RuleAt L88.Recurrence.ternary C M.bound s):M.Repeats G:=by
 refine ⟨2*(-2*P.k).natAbs + M.look s,?_⟩
 intro i j h k x
 have e:=shifted_label (k:=-2*P.k) (s:=M.look s) h le_rfl
 rw [M.from_controller,M.from_controller] at e
 have eq:offset (M.v i) (M.mark i)= offset (M.v j) (M.mark j):=by
   rw [← M.from_controller i,← M.from_controller j,offset_shift,offset_shift]
 exact congrFun (profile_change eq (iff_of_true rfl rfl)
   (M.outputs_eq G wide pos walls law e k)) x
end Markers
namespace Markers
variable {U:Sites} {D:ℤ} {r:ℕ} {P:Local.Pair U D r}
variable (M:Markers P) {a b:ℤ→ ℝ} {R:ℝ} {C:Line}
lemma regular (ha:GuardBand M.t R a) (hb:GuardBand M.t R b)
   (hra:Inflation.RegularBand M a) (law:Local.Law C) (hc:∀ i,C (a i)= b i)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R) :
   ∃ G:Guarded M.t a R C,M.Repeats G:=by
 obtain ⟨G,s,hs⟩:=M.coherent_walls ha hb hra law hc wide pos
 obtain ⟨n,hn⟩:=law.windows M.bound
 have hw:M.SameWalls G (max s n) :=
   fun i j he => hs i j (word_shrink he (le_max_left _ _))
 exact ⟨G,M.repeated G wide pos hw (hn.enlarge (le_max_right _ _))⟩
end Markers
end
end K88.Trp
end

section
section
namespace K88.Arena.Entrance
open Set History Local
open Trp (Markers GuardBand Guarded)
open Inflation (Display RegularBand)
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w) (M:Markers D.P)
 (v:D.P.V.T→ Line) (hv:Regular (C:=D.P.V) v) (R:Register)
lemma realize_bands :
   ∃ L:Cover,R.Lifted L∧∃ y∈ B.states,State.Above L (D.afterV v hv) y ∧
     ∃ C:Line,C * y.m.s (Base.ref A) * C⁻¹= eval y.m.s w ∧
       ∃ a b:ℤ→ ℝ,GuardBand M.t (Witness.radius D) a ∧
         GuardBand M.t (Witness.radius D) b∧RegularBand M a∧RegularBand M b ∧
         (∀ i,C (a i)= b i)∧Law C:=by
 obtain ⟨Q,hQ⟩:=B.lifts (D.afterV v hv) (D.afterV_mem v hv)
 let s:=(D.afterV v hv).m.s
 let T:Register:={
   charts:=R.charts ∪ Q.charts
   lines:=insert (s (Base.ref A)) (insert (eval s w) (R.lines ∪ Q.lines))
   small:=R.small.union Q.small
   few:=((R.few.union Q.few).insert _).insert _ }
 obtain ⟨L,hL,_,rich⟩:=Inflation.enrich A.supply T 0
 have keep:R.Lifted L:=⟨fun c hc => hL.1 c (Or.inl hc),
   fun f hf => hL.2 f (Or.inr (Or.inr (Or.inl hf)))⟩
 obtain ⟨y,hy,ey⟩:=hQ L ⟨fun c hc => hL.1 c (Or.inr hc),
   fun f hf => hL.2 f (Or.inr (Or.inr (Or.inr hf)))⟩
 obtain ⟨f,mf,df,gf⟩:=rich (s (Base.ref A)) (Or.inl rfl)
 obtain ⟨g,mg,dg,gg⟩:=rich (eval s w) (Or.inr (Or.inl rfl))
 have ef:f= y.m.s (Base.ref A):=DFunLike.ext _ _
   (congrFun (L.unique mf (ey.marks (Base.ref A))))
 have eg:g= eval y.m.s w:=DFunLike.ext _ _
   (congrFun (L.unique mg (ey.marks.eval_map w)))
 subst f; subst g
 obtain ⟨a,b⟩:=Witness.both D M hv gf gg
 obtain ⟨u,t,C,gu,gt,ru,rt,he,hc,law⟩ :=
   Inflation.match_markers (M:=M) (R:=Witness.radius D)
     df dg
     (y.m.rules (Base.ref A)) (eval_rule y.m.rules w) a b (Witness.pos D) (Witness.wide D M)
 exact ⟨L,keep,y,hy,ey,C,hc,u,t,gu,gt,ru,rt,he,law⟩
lemma realize :
   ∃ L:Cover,R.Lifted L∧∃ y∈ B.states,State.Above L (D.afterV v hv) y ∧
     ∃ C:Line,C * y.m.s (Base.ref A) * C⁻¹= eval y.m.s w ∧
       ∃ a:ℤ→ ℝ,∃ G:Guarded M.t a (Witness.radius D) C,M.Repeats G:=by
 obtain ⟨L,hL,y,hy,ey,C,hC,a,b,ha,hb,ra,_,hc,law⟩:=D.realize_bands M v hv R
 exact ⟨L,hL,y,hy,ey,C,hC,a,M.regular ha hb ra law hc (Witness.wide D M) (Witness.pos D)⟩
end K88.Arena.Entrance
end
end

section
namespace K88.Rc.Child.Control
open Local Arena History Set
section
variable {A:Base.Alphabet} {U C:Sites} {α κ:Type} {z z':State A C α}
   {s:U.T⊆ C.T} {w u v k:Word A.d}
   (D:Control z s κ w u v k)
def normal (p:U.T→ Term→ Line) (hp:Regular (C:=U) p) :
   Normal (D.next p hp) s (ℕ × κ) where
 D:=D.B.D
 F:=D.B.F
 e:=D.B.e
 ℓ:=D.B.ℓ
 setup:=D.B.setup
 q i:=(D.terminal p i).q
 r i:=p i none
 regular:=hp.map (fun x => x none)
 acts i x:=by
   change restrict s (put s z.value (D.program p)) i (D.B.D x)= _
   rw [put_selected,D.program_on]
 sol i:=by
   rw [D.track.free i]
   exact (free_solution ((D.ctrl.good i).terminal_change (p i)).stores.toSolution none).reindex
     (D.track.calls i).le
lemma normal_tracks (p:U.T→ Term→ Line) (hp:Regular (C:=U) p) :
   (D.normal p hp).Tracks (D.terminal p) (fun _ => none) :=
 ⟨fun i => (D.ctrl.good i).terminal_change _,D.track.calls,D.track.free,fun _ => rfl,fun _ => rfl⟩
lemma revised_reads {p:U.T→ Term→ Line} {B:Normal z' s (ℕ × κ)}
   (h:B.Tracks (D.terminal p) (fun _ => none))
   (hi:D.B.input= B.input) (ho:D.B.output= B.output)
   (hw:z'.read w) :
   Access.Reads (eval z'.m.s w) D.B.input D.B.output (fun i => (D.terminal p i).q):=by
 rw [hi,ho]
 intro i x
 refine (B.access_on hw i x).trans ?_
 exact congrArg (B.output i) (congrArg (fun g:Line => g x) (h.param i))
def rebuilt (p:U.T→ Term→ Line) (hp:Regular (C:=U) p)
   (B:Normal z' s (ℕ × κ)) (h:B.Tracks (D.terminal p) (fun _ => none))
   (hi:D.B.input= B.input) (ho:D.B.output= B.output)
   (hw:z'.read w) (hu:eval z'.m.s u= eval z.m.s u) (hk:eval z'.m.s k= eval z.m.s k) :
   Control z' s κ w u v k where
 B:=B
 f:=D.f
 a:=D.terminal p
 common:=D.common
 track:=h
 regular:=hp
 Y:=D.Y
 ctrl:=by
   have ht:=(D.ctrl.revise p (D.revised_reads h hi ho hw) (eval z.m.s v)).1
   rw [hi,ho,← hu,← hk] at ht
   exact ht
def assign (p:U.T→ Term→ Line) (hp:Regular (C:=U) p)
   (hw:(D.next p hp).read w)
   (hu:eval (D.next p hp).m.s u= eval z.m.s u)
   (hk:eval (D.next p hp).m.s k= eval z.m.s k) :
   Control (D.next p hp) s κ w u v k :=
 D.rebuilt p hp (D.normal p hp) (D.normal_tracks p hp) rfl rfl hw hu hk
def freeEntries (r:U.T→ Line):U.T→ Term→ Line :=
 Normal.entries D.a (fun _ => none) r
lemma free_regular {r:U.T→ Line} (hr:Regular (C:=U) r) :
   Regular (C:=U) (D.freeEntries r) :=
 D.regular.zip hr (fun p v => setOne p none v)
def freeAssign (r:U.T→ Line) (hr:Regular (C:=U) r)
   (hw:(D.B.binding.next r hr).read w)
   (hu:eval (D.B.binding.next r hr).m.s u= eval z.m.s u)
   (hk:eval (D.B.binding.next r hr).m.s k= eval z.m.s k) :
   Control (D.B.binding.next r hr) s κ w u v k :=
 D.rebuilt (D.freeEntries r) (D.free_regular hr) (D.B.assign r hr)
   (D.track.assign r hr) rfl rfl hw hu hk
lemma rewrite {p:U.T→ Term→ Line}
   (hw:Access.Reads (eval z'.m.s w) D.B.input D.B.output (fun i => (D.terminal p i).q))
   (hu:eval z'.m.s u= eval z.m.s u)
   (hv:eval z'.m.s v= eval z.m.s v)
   (hk:eval z'.m.s k= eval z.m.s k) :
   eval z'.m.s (Access.repair w u v k) =
     paste D.ctrl.targets (fun i => paste D.f.sep
       (fun _ => (D.terminal p i).q * (D.a i).q⁻¹)) * eval z.m.s (Access.repair w u v k):=by
 have hr:=(D.ctrl.revise p hw (eval z.m.s v)).2
 rw [← mul_inv_eq_iff_eq_mul,Access.eval_repair,Access.eval_repair,hu,hv,hk,hr]
 apply congrArg (paste D.ctrl.targets)
 funext i
 rw [Access.ratio]
 exact congrArg (fun f:Frame κ Term => paste f.sep
   (fun _ => (D.terminal p i).q * (D.a i).q⁻¹)) (D.common i)
lemma assign_eval (p:U.T→ Term→ Line) (hp:Regular (C:=U) p)
   (hw:(D.next p hp).read w)
   (hu:eval (D.next p hp).m.s u= eval z.m.s u)
   (hv:eval (D.next p hp).m.s v= eval z.m.s v)
   (hk:eval (D.next p hp).m.s k= eval z.m.s k) :
   eval (D.next p hp).m.s (Access.repair w u v k) =
     paste D.ctrl.targets (fun i => paste D.f.sep
       (fun _ => ((D.assign p hp hw hu hk).a i).q * (D.a i).q⁻¹)) *
       eval z.m.s (Access.repair w u v k) :=
 D.rewrite (p:=p) (z':=D.next p hp)
   (D.revised_reads (D.normal_tracks p hp) rfl rfl hw) hu hv hk
lemma free_eval (r:U.T→ Line) (hr:Regular (C:=U) r)
   (hw:(D.B.binding.next r hr).read w)
   (hu:eval (D.B.binding.next r hr).m.s u= eval z.m.s u)
   (hv:eval (D.B.binding.next r hr).m.s v= eval z.m.s v)
   (hk:eval (D.B.binding.next r hr).m.s k= eval z.m.s k) :
   eval (D.B.binding.next r hr).m.s (Access.repair w u v k) =
     paste D.ctrl.targets (fun i => paste D.f.sep
       (fun _ => ((D.freeAssign r hr hw hu hk).a i).q * (D.a i).q⁻¹)) *
       eval z.m.s (Access.repair w u v k) :=
 D.rewrite (p:=D.freeEntries r) (z':=D.B.binding.next r hr)
   (D.revised_reads (p:=D.freeEntries r) (D.track.assign r hr) rfl rfl hw) hu hv hk
end
end K88.Rc.Child.Control
end

section
namespace K88.Rc.Child.Control
open Local Arena History Set
open L88.Selectors
section
variable {A:Base.Alphabet} {U C V:Sites} {α κ:Type} {z z':State A C α}
   {s:U.T⊆ C.T} {w u v k:Word A.d}
   (D:Control z s κ w u v k)
lemma over_normal [Countable κ] {L:Cover} {B':Normal z' s (ℕ × κ)}
   (e:Normal.Above D.B B' L) (h:D.reserve.Lifted L) :
   ∃ D':Control z' s κ w u v k,D'.B= B'∧D.Above D' L:=by
 obtain ⟨_,hk⟩:=combined h
 obtain ⟨Y',hy⟩:=hk.1 D.Y (mem_insert _ _)
 choose a' ha using fun i => (D.a i).raise L.toLiftRel
   (fun c hc => hk.1 c (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hc⟩)))
   (fun f hf => hk.2 f (mem_iUnion.mpr ⟨i,hf⟩))
 obtain ⟨D',eq,_,_,h'⟩:=D.moved e ha hy
 exact ⟨D',eq,h'⟩
lemma transports {i o:Word A.d} (t:D.B.Transports i o) (p:U.T→ Term→ Line)
   (hp:Regular (C:=U) p)
   (hi:eval (D.next p hp).m.s i= eval z.m.s i)
   (ho:eval (D.next p hp).m.s o= eval z.m.s o) :
   (D.normal p hp).Transports i o where
 incoming j x:=by rw [hi]; exact t.incoming j x
 outgoing j x:=by rw [ho]; exact t.outgoing j x
end
end K88.Rc.Child.Control
end

section
namespace K88.Rc.Child
open Local Arena History Assembly Set
section
variable {A:Base.Alphabet} {N:ℤ} {r:ℕ} {κ:Type}
 {G:Stage A} {P:Pair G.C N r}
 {M:Trp.Markers P} {F:Windows.Partition P.V (4*M.working)}
 {d:Witness.Code F.ι A.d} {u v k i o w:Word A.d}
 {z y:State A G.C G.α}
structure Locked (G:Stage A) {N:ℤ} {r:ℕ} {P:Pair G.C N r}
   (M:Trp.Markers P) (F:Windows.Partition P.V (4*M.working))
   (d:Witness.Code F.ι A.d) (u v k i o:Word A.d):Prop where
 apart:Disjoint P.U.T P.V.T
 shift:Windows.Frozen (A:=A) P.V G.access u
 undo:Windows.Frozen (A:=A) P.V G.access v
 strip:Windows.Frozen (A:=A) P.V G.access k
 incoming:Windows.Frozen (A:=A) P.V G.access i
 outgoing:Windows.Frozen (A:=A) P.V G.access o
 code:Witness.Frozen (A:=A) M F d G.access
namespace Locked
structure Same {τ:Type} (d:Witness.Code τ A.d) (u v k i o:Word A.d)
   (x y:Tuple A.d):Prop where
 shift:eval y u= eval x u
 undo:eval y v= eval x v
 strip:eval y k= eval x k
 incoming:eval y i= eval x i
 outgoing:eval y o= eval x o
 code:d.Same x y
variable (h:Locked G M F d u v k i o)
include h in
lemma unchanged (hz:z∈ G.states) (p:P.U.T→ Line) (hp:Regular (C:=P.U) p) :
   Same (A:=A) d u v k i o z.m.s (alter z P.subU p hp).m.s:=by
 have keep (w:Word A.d) (e:Windows.Frozen (A:=A) P.V G.access w) :=
   e.alter_eq z P.subU p hp P.subV h.apart (G.reads z hz)
     (G.reads _ (Arena.inside G hz P.subU p hp))
 exact ⟨keep _ h.shift,keep _ h.undo,keep _ h.strip,keep _ h.incoming,keep _ h.outgoing,
   ⟨fun j l => keep _ ((h.code.input j l).mono (F.sub j)),
     fun j l => keep _ ((h.code.output j l).mono (F.sub j)),
     fun j l => keep _ ((h.code.transfer j l).mono (F.sub j))⟩⟩
include h in
lemma assign_same (hz:z∈ G.states) (D:Control z P.subU κ G.access u v k)
   (p:P.U.T→ Term→ Line) (hp:Regular (C:=P.U) p) :
   Same (A:=A) d u v k i o z.m.s (D.next p hp).m.s :=
 h.unchanged hz (D.program p) (D.program_regular hp)
include h in
lemma free_same (hz:z∈ G.states) (D:Control z P.subU κ G.access u v k)
   (x:P.U.T→ Line) (hx:Regular (C:=P.U) x) :
   Same (A:=A) d u v k i o z.m.s (D.B.binding.next x hx).m.s :=
 h.unchanged hz (D.B.binding.program x) (D.B.binding.program_regular hx)
lemma lift_anchor {L:Cover} {s t:Tuple A.d} {c:Word A.d}
   (hm:L.Marks z.m.s y.m.s) (hs:L.Marks s t)
   (anchor:eval s w= eval z.m.s c * z.m.s (Base.ref A) * (eval z.m.s c)⁻¹) :
   eval t w= eval y.m.s c * y.m.s (Base.ref A) * (eval y.m.s c)⁻¹:=by
 have hc:=hm.eval_map c
 have prod:=L.comp (L.comp hc (hm (Base.ref A))) (L.inverse hc)
 exact DFunLike.ext _ _ (LiftRel.agree (hs.eval_map w) prod (DFunLike.congr_fun anchor))
def invariant (G:Stage A) {N:ℤ} {r:ℕ} {P:Pair G.C N r}
   (M:Trp.Markers P) (F:Windows.Partition P.V (4*M.working))
   (d:Witness.Code F.ι A.d) (u v k w:Word A.d) (root:Tuple A.d)
   (z:State A G.C G.α) (B:Normal z P.subU (ℕ × κ)):Prop :=
 ∃ D:Control z P.subU κ G.access u v k,D.B= B ∧
   ∃ T:D.Trace w,Witness.Held M F d z.m.s D.B.input D.a ∧
   (eval T.initial w= eval z.m.s (Witness.read M F d G.access) * z.m.s (Base.ref A) *
     (eval z.m.s (Witness.read M F d G.access))⁻¹) ∧
   Keeps (Base.ref A) ⟨w,Access.repair G.access u v k,Witness.read M F d G.access⟩ root z.m.s
end Locked
end
end K88.Rc.Child
end

section
section
namespace K88.Rc.Child.Control.Trace
open Arena Local History Set Generic.Fibers
variable {A:Base.Alphabet} {C U:Sites} {α κ:Type} {z y:State A C α}
 {sub:U.T⊆ C.T} {access u v k w:Word A.d}
 {D:Control z sub κ access u v k} (T:D.Trace w)
 (D':Control y sub κ access u v k)
lemma ratio_eval
   (e:eval y.m.s (Access.repair access u v k) =
     paste D.ctrl.targets (fun i => paste D.f.sep (fun _ => (D'.a i).q * (D.a i).q⁻¹)) *
       eval z.m.s (Access.repair access u v k)) :
   eval y.m.s (Access.repair access u v k) =
     T.F.write T.W (Generic.Fibers.ratio T.H (T.Q D.B.q) (T.Q D'.B.q)) *
       eval z.m.s (Access.repair access u v k):=by
 rw [e]
 refine congrArg (· * eval z.m.s (Access.repair access u v k)) ?_
 apply T.target.revise D.ctrl.targets T.distinct T.binary D.B.q D'.B.q
 · intro t j x
   rw [paste_on,D.track.param,D'.track.param]
 · intro t x hx
   exact paste_off _ _ hx
def revise (he:D'.B.occurrences= D.B.occurrences)
   (hy:D'.Y= D.Y) (hc:D'.f.c= D.f.c)
   (ht:y.m.s= replace z.m.s (Base.extra A) D.B.occurrences D.B.q D'.B.q)
   (hr:eval y.m.s (Access.repair access u v k) =
     T.F.write T.W (Generic.Fibers.ratio T.H (T.Q D.B.q) (T.Q D'.B.q)) *
       eval z.m.s (Access.repair access u v k)):D'.Trace w:=by
 have new:T.F.Along y.m.s w T.W T.H (T.Q D'.B.q):=by
   rw [ht]
   exact T.correspondence.along D.B.occurrence_carries T.distinct T.cost T.current _
 have read:=rewritten T.readout hr
 refine ⟨T.I,T.small,T.F,T.S,T.site,T.H,T.initial,?_,?_,?_,?_,T.distinct,
   T.binary,T.cost,T.original,new,read.1⟩
 · rw [T.reference,ht,replace,Function.update_of_ne (Base.different A).symm]
 · have inv:∀ i,T.F.walk w i∈ T.W↔i∈ T.W:=T.F.protected_iff _ _
   have base:=T.original.word inv
   simp only [one_zpow] at base
   have ht':=ht.trans (T.correspondence.replacement D.B.occurrence_carries D'.B.q)
   have guard:=T.current.confined (T.F.protected_shields w (T.F.calls (Base.extra A) T.S))
   apply (T.F.restricted T.W).update (T.F.protectedPerm w T.W inv)
     (pow T.H (T.Q D.B.q)) (pow T.H (T.Q D'.B.q))
     (fun i => T.Q D'.B.q i.val ^ (T.H (T.F.walk w i.val) - T.H i.val))
     base T.acted T.readout (new.word inv) read.1 _ _ read.2
   · intro i
     change T.Q D'.B.q i.val ^ (T.H (T.F.walk w i.val) - T.H i.val) *
       T.Q D'.B.q i.val ^ T.H i.val= T.Q D'.B.q (T.F.walk w i.val) ^ T.H (T.F.walk w i.val)
     rw [show T.Q D'.B.q (T.F.walk w i.val)= T.Q D'.B.q i.val from
       T.distinct.same D'.B.q i.val i.property,← zpow_add,sub_add_cancel]
   · intro x hx
     rw [ht',apply_eval,apply_eval]
     refine Correction.first_visit _ _ (T.F.D (T.F.calls (Base.extra A) T.S)) ?_ _ _
       (mt (@guard x) hx)
     intro b y hy
     exact replace_fixed (T.correspondence.carries D.B.occurrence_carries) _ b y
       (mt (fun hh => T.F.port_mask (Base.extra A) T.S b hh) hy)
 · rw [he]
   exact T.correspondence
 · rw [hy,hc]
   exact T.target
section Assign
variable (p:U.T→ Term→ Line) (hp:Regular (C:=U) p)
   (hw:(D.next p hp).read access)
   (hu:eval (D.next p hp).m.s u= eval z.m.s u)
   (hv:eval (D.next p hp).m.s v= eval z.m.s v)
   (hk:eval (D.next p hp).m.s k= eval z.m.s k)
def assign:(D.assign p hp hw hu hk).Trace w :=
 T.revise (D.assign p hp hw hu hk) rfl rfl rfl (D.terminal_tuple p hp)
   (T.ratio_eval _ (D.assign_eval p hp hw hu hv hk))
end Assign
section Free
variable (r:U.T→ Line) (hr:Regular (C:=U) r)
   (hw:(D.B.binding.next r hr).read access)
   (hu:eval (D.B.binding.next r hr).m.s u= eval z.m.s u)
   (hv:eval (D.B.binding.next r hr).m.s v= eval z.m.s v)
   (hk:eval (D.B.binding.next r hr).m.s k= eval z.m.s k)
def freeAssign:(D.freeAssign r hr hw hu hk).Trace w :=
 T.revise (D.freeAssign r hr hw hu hk) rfl rfl rfl (D.B.free_tuple r hr)
   (T.ratio_eval _ (D.free_eval r hr hw hu hv hk))
def free_update (c:Word A.d) (hc:eval (D.B.binding.next r hr).m.s c= eval z.m.s c)
   (anchor:eval T.initial w= eval z.m.s c * z.m.s (Base.ref A) * (eval z.m.s c)⁻¹) :
   History.Update z.m.s (D.B.binding.next r hr).m.s (Base.ref A) w (Access.repair access u v k) c :=
 T.correspondence.update D.B.occurrence_carries (D.B.free_tuple r hr)
   (Base.different A).symm T.distinct T.cost T.original T.current anchor hc T.readout
   (T.ratio_eval (D.freeAssign r hr hw hu hk) (D.free_eval r hr hw hu hv hk))
end Free
end K88.Rc.Child.Control.Trace
end
end

section
namespace K88.Arena.Entrance
open Local Windows Rc Rc.Child Set
open Trp (Aligned Markers)
section
variable {A:Base.Alphabet} {B:Stage A} {z:State A B.C B.α} {w:Word A.d}
 (D:Entrance B z w) (M:Markers D.P) (F:Partition D.P.V (4*M.working))
variable {t₀:D.P.U.T} {Y:Chart} {E:Dispatch M F D.y D.X D.O Y}
 {L:Cover} {y:State A B.C B.α}
def Filled (d:Control y D.P.subU (D.G.positive w t₀) B.access (E.u 0) (E.u 1) (E.u 2))
   (C:Line):Prop :=
 ∃ p:D.P.U.T→ Term→ Line,Regular (C:=D.P.U) p ∧
   ∀ s:History.Tuple A.d,E.code.Same y.m.s s →
     Access.Reads (eval s B.access) d.B.input d.B.output (fun i => (d.terminal p i).q) →
       eval s (Witness.read M F E.code B.access)= C
lemma equipped (E:Dispatch M F D.y D.X D.O Y) :
   Locked B M F E.code (E.u 0) (E.u 1) (E.u 2) (E.u 3) (E.u 4) :=
 ⟨D.disjoint,E.short _,E.short _,E.short _,E.short _,E.short _,E.long⟩
lemma commit (hy:y∈ B.states) (b:D.Blank M F t₀ Y E L y) {C:Line}
   (hc:C * y.m.s (Base.ref A) * C⁻¹= eval y.m.s w)
   (fill:D.Filled M F (E:=E) b.d C) :
   ∃ s∈ B.states,∃ d:Control s D.P.subU (D.G.positive w t₀) B.access (E.u 0) (E.u 1) (E.u 2),
     ∃ t:d.Trace w,d.B.Transports (E.u 3) (E.u 4) ∧
       Witness.Held M F E.code s.m.s d.B.input d.a ∧
       eval t.initial w= eval s.m.s (Witness.read M F E.code B.access) * s.m.s (Base.ref A) *
         (eval s.m.s (Witness.read M F E.code B.access))⁻¹:=by
 obtain ⟨p,hp,read⟩:=fill
 have keep:=(D.equipped M F E).assign_same hy b.d p hp
 have hn:b.d.next p hp∈ B.states :=
   Arena.inside B hy _ (b.d.program p) (b.d.program_regular hp)
 have hw:=B.reads _ hn
 let d:=b.d.assign p hp hw keep.shift keep.strip
 let t:=b.t.assign p hp hw keep.shift keep.undo keep.strip
 have acted:=read _ keep.code d.read
 have tr:=b.d.transports b.ports p hp keep.incoming keep.outgoing
 have held:=b.terminals.input.assign p keep.code
 refine ⟨_,hn,d,t,tr,held,?_⟩
 have e:t.initial= y.m.s:=b.init
 have mark:(b.d.next p hp).m.s (Base.ref A)= y.m.s (Base.ref A) :=
   Function.update_of_ne (Base.different A).symm _ _
 rw [e,acted,mark,hc]
include D in
lemma before:∃ M:Markers D.P,∃ F:Partition D.P.V (4*M.working),
   ∃ t₀:D.P.U.T,∃ Y:Chart,∃ E:Dispatch M F D.y D.X D.O Y,
   ∃ (L:Cover) (y:State A B.C B.α),y∈ B.states ∧
     ∃ b:D.Blank M F t₀ Y E L y,∃ C:Line,
       C * y.m.s (Base.ref A) * C⁻¹= eval y.m.s w ∧
       ∃ a:ℤ→ ℝ,∃ G:Trp.Guarded M.t a (Witness.radius D) C,M.Repeats G:=by
 obtain ⟨M⟩:=Trp.markers D.P D.k_pos
 obtain ⟨F,_⟩:=split_sites D.P.V (4*M.working) 0
 obtain ⟨p,hp⟩:=D.P.U.nonempty
 let t₀:D.P.U.T:=⟨p,hp⟩
 obtain ⟨Y,h,hy,⟨E⟩⟩:=D.route M F
 obtain ⟨R,hR⟩:=D.keep_blank M F t₀ Y h hy E
 obtain ⟨L,hL,y,h₁,e,C,hc,g⟩:=D.realize M E.v E.hv R
 obtain ⟨b⟩:=hR L hL y e
 exact ⟨M,F,t₀,Y,E,L,y,h₁,b,C,hc,g⟩
end
end K88.Arena.Entrance
end

section
section
namespace K88.Witness
open Set History Local Rc
open L88.Selectors (word_shrink)
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r}
 (M:Trp.Markers P) (F:Windows.Partition P.V (4*M.working))
 {β:Type}
lemma controller_index (j:F.ι) (p:(F.cells j).T) :
   Trp.controller P (index M F j p)= ⟨p,F.sub j p.property⟩ :=
 M.numbered F j p
lemma collect (m:∀ j:F.ι,(F.cells j).T→ β)
   (hm:∀ j,Regular (C:=F.cells j) (m j)) :
   ∃ p:P.U.T→ β,Regular (C:=P.U) p ∧
     ∀ j x,p (index M F j x)= m j x:=by
 let v (p:P.V.T):=m (F.tag p) ⟨p,F.belongs p⟩
 have at_cell (j:F.ι) (p:P.V.T) (hp:p.val∈ (F.cells j).T) :
     v p= m j ⟨p,hp⟩:=by
   have he:=F.unique p j hp
   subst j
   rfl
 choose n h using hm
 have:=F.finite
 obtain ⟨R,hR⟩:=(finite_range (fun j => (F.cells j).radius + n j)).bddAbove
 have same (p q:P.V.T) (e:label R p= label R q):v p= v q:=by
   let j:=F.tag p
   have b:(F.cells j).radius + n j ≤ R:=hR (mem_range_self j)
   have hp:p.val∈ (F.cells j).T:=F.belongs p
   have hq:q.val∈ (F.cells j).T :=
     ((F.cells j).rule _ _ (word_shrink e (by omega:(F.cells j).radius ≤ R))).mp hp
   rw [at_cell j p hp,at_cell j q hq]
   exact h j _ _ (word_shrink e (by omega:n j ≤ R))
 refine ⟨fun x => v (Trp.controller P x),⟨2*P.k.natAbs + R,?_⟩,?_⟩
 · intro x y e
   exact same _ _ (shifted_label (k:=P.k) e le_rfl)
 intro j p
 exact (congrArg v (controller_index M F j p)).trans (at_cell _ _ p.property)
set_option maxHeartbeats 3000000 in
lemma programs {S:Line} {b:Chart} (hs:Sepd (layer S b))
   (m:∀ j:F.ι,Fin 3→ (F.cells j).T→ Line)
   (hm:∀ j i,Regular (C:=F.cells j) (m j i)) :
   ∃ p:P.U.T→ Option (Fin 3)→ Line,Regular (C:=P.U) p ∧
     (∀ x,p x none= 1) ∧
     ∀ j i x,p (index M F j x) (some i)= Access.program hs (m j i x):=by
 let v (j:F.ι) (x:(F.cells j).T) (o:Option (Fin 3)) :=
   o.elim (1:Line) (fun i => Access.program hs (m j i x))
 have regular (j:F.ι):Regular (C:=F.cells j) (v j):=by
   choose n hn using hm j
   obtain ⟨R,hR⟩:=(finite_range n).bddAbove
   refine ⟨R,?_⟩
   intro p q e
   funext o
   cases o with
   | none => rfl
   | some i =>
     have he:=hn i p q (word_shrink e (hR (mem_range_self i)))
     exact congrArg (Access.program hs) he
 obtain ⟨p,hp,he⟩:=collect M F v regular
 refine ⟨p,hp,?_,fun j i x => congrFun (he j x) (some i)⟩
 intro x
 obtain ⟨n,rfl⟩:=M.u.surjective x
 obtain ⟨j,y,hy⟩:=(M.assignment F).cover n
 change M.number F j y= n at hy
 rw [← hy]
 exact congrFun (he j y) none
end K88.Witness
end
end

section
section
namespace K88.Witness
open Set History Local Rc
open L88.Localized (Site)
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r}
 {M:Trp.Markers P} {F:Windows.Partition P.V (4*M.working)}
 {κ:Type} {d:ℕ} {a a':P.U.T→ Record κ (Option (Fin 3))}
 {I I' O O':P.U.T→ Chart} {s t:Tuple d} {c:Code F.ι d} {Y Y':Chart} {L:Cover}
lemma same_combine {τ:Type} (l:List τ) {k:τ→ Word d}
   (hk:∀ j,eval t (k j)= eval s (k j)) :
   eval t (Trp.combine k l)= eval s (Trp.combine k l):=by
 induction l with
 | nil => simp [Trp.combine,eval]
 | cons i l ih =>
   have e:Trp.combine k (i::l)= k i ++ Trp.combine k l:=by simp [Trp.combine]
   rw [e,History.append,History.append,hk,ih]
lemma same_join {τ:Type} {T:τ→ Set Site} (Q:Trp.Assignment T)
   (w:τ→ Fin 3→ Word d) (hw:∀ j i,eval t (w j i)= eval s (w j i)) :
   eval t (Q.join w)= eval s (Q.join w):=by
 have phase (i:Fin 3):eval t (Q.phase w i)= eval s (Q.phase w i) :=
   same_combine (k:=fun j => w j i) Q.order (fun j => hw j i)
 rw [Trp.Assignment.join,History.append,History.append,History.append,History.append,
   phase,phase,phase]
lemma Held.stable {w:Word d} (h:Held M F c s I a)
   (hi:Sepd I) (ho:Sepd O) (good:∀ x,(a x).Good)
   (hw:Access.Reads (eval s w) I O (fun x => (a x).q))
   (p:P.U.T→ Option (Fin 3)→ Line)
   (hw':Access.Reads (eval t w) I O (fun x => ((a x).assign (p x)).q))
   (same:c.Same s t) (hp:∀ x i,p x (some i)= (a x).p (some i)) :
   eval t (read M F c w)= eval s (read M F c w):=by
 unfold read
 apply same_join
 intro j i
 rw [Access.eval_repair,Access.eval_repair,same.input,same.output,same.transfer]
 exact Access.fixed_held (α:=fun _ => κ) (β:=fun _ => Option (Fin 3))
   (A:=fun x => a (index M F j x)) (index_sep M F hi j) (index_sep M F ho j)
   (fun _ => some i) (fun x => good (index M F j x)) (fun x => p (index M F j x))
   (fun x => hw (index M F j x)) (fun x => hw' (index M F j x))
   (fun x => hp (index M F j x) i) (h j i) _ _
end K88.Witness
end
end

section
section
namespace K88.Witness
open Set History Local Rc
variable {C:Sites} {N:ℤ} {r:ℕ} {P:Pair C N r}
 {M:Trp.Markers P} {F:Windows.Partition P.V (4*M.working)}
 {κ:Type} {d:ℕ} {a a':P.U.T→ Record κ (Option (Fin 3))}
 {I I' O O':P.U.T→ Chart} {s t:Tuple d} {c:Code F.ι d} {Y Y':Chart} {L:Cover}
lemma Ready.extract (h:Ready M F c s I O a Y)
   (hi:Sepd I) (ho:Sepd O) (good:∀ x,(a x).Good)
   {f:Frame κ (Option (Fin 3))} (common:∀ x,(a x).f= f)
   (hs:Sepd (layer f.S f.b)) {w:Word d}
   {p:P.U.T→ Option (Fin 3)→ Line} (same:c.Same s t)
   (hw:Access.Reads (eval t w) I O (fun x => ((a x).assign (p x)).q))
   (j:F.ι) (i:Fin 3) (sep:Sepd (target F Y j)) (m:(F.cells j).T→ Line)
   (hp:∀ x,p (index M F j x) (some i)= Access.program hs (m x)) :
   eval t (Access.repair w (c.input j i) (c.output j i) (c.transfer j i))= paste sep m:=by
 have es:shifts M F a j= fun _ => f.S :=
   funext fun x => congrArg Frame.S (common (index M F j x))
 have ti:Sepd (terminal M F I a j i) :=
   fun _ _ _ _ e => index_injective M F j (hi e)
 have to':Sepd (terminal M F O a j i) :=
   fun _ _ _ _ e => index_injective M F j (ho e)
 have hc (x:(F.cells j).T) (z:ℝ) :
     eval s (c.transfer j i) (target F Y j x z)= terminal M F O a j i x (f.b z):=by
   have e:=h.transfer j i x z
   rw [common] at e
   exact e
 rw [Access.eval_repair,same.input,same.output,same.transfer,
   (h.input j i).eq ti,(h.output j i).eq to',es]
 exact Access.fixed_extract (α:=fun _ => κ) (β:=fun _ => Option (Fin 3))
   (A:=fun x => (a (index M F j x)).assign (p (index M F j x)))
   (index_sep M F hi j) (index_sep M F ho j) sep (fun _ => some i)
   (fun _ => f.S) (fun _ => f.b) (fun _ => hs) m
   (fun x => (good (index M F j x)).terminal_change _) (fun x => hw (index M F j x)) hp hc
lemma Ready.store (h:Ready M F c s I O a Y)
   (hi:Sepd I) (ho:Sepd O) (good:∀ x,(a x).Good)
   {f:Frame κ (Option (Fin 3))} (common:∀ x,(a x).f= f)
   {cut:ℤ→ ℝ} {R:ℝ} {K:Line} {sense:Bool}
   (G:Trp.Guarded M.t cut R K) (repeated:M.Repeats G)
   (wide:∀ i,4*R < M.t (i+1) - M.t i) (pos:0 < R)
   (hy:L.maps (M.template sense) Y) (w:Word d) :
   ∃ p:P.U.T→ Option (Fin 3)→ Line,Regular (C:=P.U) p∧(∀ x,p x none= 1) ∧
     ∀ t:Tuple d,c.Same s t →
       Access.Reads (eval t w) I O (fun x => ((a x).assign (p x)).q) →
       eval t (read M F c w)= K:=by
 obtain ⟨x,hx⟩:=P.U.nonempty
 have hs:Sepd (layer f.S f.b):=by
   rw [← common ⟨x,hx⟩]
   exact h.spaced _
 choose m hm hr using M.terminal F G repeated wide pos hy
 obtain ⟨p,hp,hn,he⟩:=programs M F hs m hr
 refine ⟨p,hp,hn,?_⟩
 intro t same hw
 unfold read
 apply (M.assignment F).read_guarded G M.dir M.tag
 intro j i
 exact (h.extract hi ho good common hs same hw j i (M.sep_lift F j hy) (m j i) (he j i)).trans
   (hm j i)
end K88.Witness
end
end

section
namespace K88.Rc.Child
open Local Arena History Assembly Set
section
variable {A:Base.Alphabet} {N:ℤ} {r:ℕ} {κ:Type}
 {G:Stage A} {P:Pair G.C N r}
 {M:Trp.Markers P} {F:Windows.Partition P.V (4*M.working)}
 {d:Witness.Code F.ι A.d} {u v k i o w:Word A.d}
 {z y:State A G.C G.α}
namespace Locked
variable (h:Locked G M F d u v k i o) {root:Tuple A.d}
lemma more [Countable κ] {B:Normal z P.subU (ℕ × κ)}
   (inv:invariant G M F d u v k w root z B) :
   ∃ H:Register,∀ L:Cover,H.Lifted L →
     ∀ y∈ G.states,∀ B':Normal y P.subU (ℕ × κ),Normal.Above B B' L →
       invariant G M F d u v k w root y B':=by
 obtain ⟨D,rfl,T,held,anchor,path⟩:=inv
 refine ⟨combine D.reserve T.reserve,?_⟩
 intro L hr y _ B' e
 obtain ⟨hd,ht⟩:=combined hr
 obtain ⟨D',eq,hD⟩:=D.over_normal e hd
 obtain ⟨T',marks⟩:=T.enlarged hD ht
 refine ⟨D',eq,T',?_,?_,?_⟩
 · exact held.lift hD.data hD.normal.input e.old.marks
 · exact lift_anchor e.old.marks marks anchor
 · exact Relation.ReflTransGen.tail path (Or.inl ⟨e.old.marks.lift⟩)
include h in
lemma step (hz:z∈ G.states) {B:Normal z P.subU (ℕ × κ)}
   (inv:invariant G M F d u v k w root z B)
   (x:P.U.T→ Line) (hx:Regular (C:=P.U) x) :
   eval (B.binding.next x hx).m.s i= eval z.m.s i ∧
   eval (B.binding.next x hx).m.s o= eval z.m.s o ∧
   invariant G M F d u v k w root (B.binding.next x hx) (B.assign x hx):=by
 obtain ⟨D,rfl,T,held,anchor,path⟩:=inv
 have e:=h.free_same hz D x hx
 have hs:=D.B.binding.stage hz x hx
 have hw:=G.reads _ hs
 let D':=D.freeAssign x hx hw e.shift e.strip
 let T':=T.freeAssign x hx hw e.shift e.undo e.strip
 let c:=Witness.read M F d G.access
 have he:eval (D.B.binding.next x hx).m.s c= eval z.m.s c :=
   held.stable D.ctrl.ins D.ctrl.outs D.ctrl.good D.ctrl.reads (D.freeEntries x)
     D'.ctrl.reads e.code (fun p j => setOne_else _ _ (Option.some_ne_none j))
 have update:=T.free_update x hx hw e.shift e.undo e.strip c he anchor
 refine ⟨e.incoming,e.outgoing,D',rfl,T',?_,?_,?_⟩
 · exact held.assign (D.freeEntries x) e.code
 · change eval T.initial w= eval (D.B.binding.next x hx).m.s c *
     (D.B.binding.next x hx).m.s (Base.ref A) * (eval (D.B.binding.next x hx).m.s c)⁻¹
   rw [he,update.reference]
   exact anchor
 · exact Relation.ReflTransGen.tail path (Or.inr ⟨update⟩)
include h in
lemma place [Countable κ] (hz:z∈ G.states) (D:Control z P.subU κ G.access u v k)
   (T:D.Trace w) (tpt:D.B.Transports i o) (held:Witness.Held M F d z.m.s D.B.input D.a)
   (anchor:eval T.initial w= eval z.m.s (Witness.read M F d G.access) * z.m.s (Base.ref A) *
     (eval z.m.s (Witness.read M F d G.access))⁻¹) :
   ∃ E:Stage A,Nonempty (Placement G.tuples E.tuples (Base.ref A) w):=by
 let K:Family G P.subU (ℕ × κ) i o :=
   { P:=invariant G M F d u v k w z.m.s
     initial:=⟨z,hz,D.B,tpt,D,rfl,T,held,anchor,Relation.ReflTransGen.refl⟩
     step:=fun _ hy _ _ inv x hx => h.step hy inv x hx
     extend:=fun _ _ _ _ inv => more inv }
 refine ⟨K.stage,⟨K.placement w (Access.repair G.access u v k)
   (Witness.read M F d G.access) z.m.s (eval T.initial w) anchor T.acted ?_⟩⟩
 intro y _ B _ hinv
 change invariant G M F d u v k w z.m.s y B at hinv
 obtain ⟨_,_,_,_,_,path⟩:=hinv
 exact path
end Locked
end
end K88.Rc.Child
end

section
namespace K88
lemma install (A:Base.Alphabet):Arena.Install A:=by
 intro B z hz w hw
 obtain ⟨D⟩:=Arena.Entrance.exists_of_witnesses B z hz w hw
 obtain ⟨M,F,t₀,Y,E,L,y,hy,b,C,hC,a,G,repeated⟩:=D.before
 have:Countable (D.G.positive w t₀):=D.countable_calls t₀
 obtain ⟨p,hp,_,read⟩:=b.terminals.store b.d.ctrl.ins b.d.ctrl.outs b.d.ctrl.good
   b.d.common G repeated (Witness.wide D M) (Witness.pos D) b.chart B.access
 obtain ⟨s,hs,d,t,ports,held,anchor⟩:=D.commit M F hy b hC ⟨p,hp,read⟩
 exact (D.equipped M F E).place hs d t ports held anchor
end K88
open K88
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R3.H3 := by
 intro h u
 obtain ⟨A⟩:=Base.available h u
 exact Arena.answer (install A)
end

end
